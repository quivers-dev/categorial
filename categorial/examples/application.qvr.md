# Which directions of application does a grammar need?

In *Kim sleeps*, the expression to the left of *sleeps* already has the category
the verb requires of its subject. In *the dog sleeps*, we need to derive an
expression of that category from *the* and *dog*. We use the two [application
signatures](../../categorial.qvr.md#selecting-the-directions-of-application) to compare these cases.

```qvr
import categorial as C
import std.semiring

object Word : FinSet 4
object Score : Real 1

deduction signature Nominal
    extends C.Categorial
    atoms NP, N

lexicon Words for Nominal
    atoms kim, sleeps, the, dog
    "Kim" : NP = kim
    "sleeps" : Bwd(S, NP) = sleeps
    "the" : Fwd(NP, N) = the
    "dog" : N = dog
```

## Two choices of rules

We compare two deductions that assign the same category to each word. `Subjects`
admits only backward application, while `BothWays` also admits forward
application. Since we interpret both deductions in the counting semiring, the
weight of the goal tells us how many ways each deduction derives the sentence.

```qvr
deduction Subjects[W = std.semiring.Counting] : Word -> Word [start=S, depth=3]
    extends Nominal, C.BackwardApplication
    lexicon Words

deduction BothWays[W = std.semiring.Counting] : Word -> Word [start=S, depth=3]
    extends Nominal, C.Application
    lexicon Words

program leftward : Word -> Score
    let chart = parse(Subjects, sentence)
    score count = chart.goal_weight()
    return count

program both : Word -> Score
    let chart = parse(BothWays, sentence)
    score count = chart.goal_weight()
    return count
```

## Holding the words fixed

We thus expect both deductions to derive *Kim sleeps* exactly once, but only
`BothWays` to derive *the dog sleeps*. Adding forward application should still
leave us unable to derive *sleeps Kim*, since the lexical entry for *sleeps*
requires that the subject precede the verb.

```qvr
test "only the determiner needs forward application" [numbers=float64] =
    expect leftward(sentence=["Kim", "sleeps"]) == 1 within 1e-9
    expect both(sentence=["Kim", "sleeps"]) == 1 within 1e-9
    expect leftward(sentence=["the", "dog", "sleeps"]) == 0 within 1e-9
    expect both(sentence=["the", "dog", "sleeps"]) == 1 within 1e-9
    expect both(sentence=["sleeps", "Kim"]) == 0 within 1e-9
```
