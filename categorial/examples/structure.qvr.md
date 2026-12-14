# DRAFT

```qvr
import std.data as D
import std.semiring
import categorial as C
import categorial.structure as T
import grammar.features as F

define np() : C.Category !{} =
    return C.Atom("NP")

define n() : C.Category !{} =
    return C.Atom("N")

define s() : C.Category !{} =
    return C.Atom("S")

define verb_phrase() : C.Category !{} =
    return C.Under(C.Atom("S"), C.Atom("NP"))

define transitive() : C.Category !{} =
    return C.Over(C.Under(C.Atom("S"), C.Atom("NP")), C.Atom("NP"))

define raised() : C.Category !{} =
    return C.Over(C.Atom("S"), C.Under(C.Atom("S"), C.Atom("NP")))

define relativizer() : C.Category !{} =
    return C.Over(C.Under(C.Atom("N"), C.Atom("N")), C.Over(C.Atom("S"), C.Atom("NP")))

define respine(c : C.Category) : C.Category !{} =
    let t <- T.target(c)
    let spine <- T.arguments(c)
    T.curried(t, spine)

test "a spine determines its category" =
    expect respine(transitive()) == transitive()
    expect respine(relativizer()) == relativizer()
    expect respine(C.Backward(C.Restricted("*"), s(), np())) == C.Backward(C.Restricted("*"), s(), np())
    expect respine(C.Times(np(), verb_phrase())) == C.Times(np(), verb_phrase())
    expect T.arity(C.Times(np(), verb_phrase())) == 0
    expect T.target(relativizer()) == n()
    expect T.arguments(relativizer()) == D.Cons((C.Right, C.Plain, C.Over(s(), np())), D.Cons((C.Left, C.Plain, n()), D.Nil))

test "a plain slash written with a mode is rebuilt in canonical form" =
    let marked = C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), C.Atom("NP"))
    expect not (respine(marked) == marked)
    expect C.canonical(marked) == D.Some(respine(marked))
```

```qvr
define deepest(spine : D.List[C.Direction * C.Mode * C.Category], least : Int) : Int !{} =
    case spine
        D.Nil =>
            return least
        D.Cons((_, _, y), rest) =>
            let k <- T.order(y)
            let others <- deepest(rest, least)
            if others < k + 1 then
                return k + 1
            else
                return others

define order_from_spine(c : C.Category) : Int !{} =
    let t <- T.target(c)
    let least <- T.order(t)
    let spine <- T.arguments(c)
    deepest(spine, least)

test "the order of a functor exceeds the order of each argument" =
    expect T.order(np()) == 0
    expect T.order(verb_phrase()) == 1
    expect T.order(transitive()) == 1
    expect T.order(raised()) == 2
    expect T.order(relativizer()) == 2
    expect T.order(C.Over(s(), raised())) == 3
    expect order_from_spine(transitive()) == T.order(transitive())
    expect order_from_spine(raised()) == T.order(raised())
    expect order_from_spine(relativizer()) == T.order(relativizer())
    expect order_from_spine(C.Over(C.Times(np(), raised()), C.Boxed(C.Plain, verb_phrase()))) == 2
    expect T.order(C.Over(C.Times(np(), raised()), C.Boxed(C.Plain, verb_phrase()))) == 2

test "a modality or a product adds no depth of its own" =
    expect T.order(C.Diamond(C.Restricted("i"), verb_phrase())) == 1
    expect T.order(C.Times(raised(), np())) == 2
    expect T.order(C.Meet(np(), verb_phrase())) == 1
    expect T.order(C.One) == 0
```

```qvr
test "the gap of a relative clause is a positive occurrence" =
    expect T.occurrences(relativizer()) == D.Cons((T.Positive, "N"), D.Cons((T.Negative, "N"), D.Cons((T.Negative, "S"), D.Cons((T.Positive, "NP"), D.Nil))))
    expect T.occurrences(transitive()) == D.Cons((T.Positive, "S"), D.Cons((T.Negative, "NP"), D.Cons((T.Negative, "NP"), D.Nil)))
    expect T.count("NP", relativizer()) == 1
    expect T.count("NP", transitive()) == 0 - 2
    expect T.count("N", relativizer()) == 0
    expect T.opposite(T.opposite(T.Negative)) == T.Negative
```

```qvr
define pair(a : C.Category, b : C.Category) : D.List[C.Category] !{} =
    return D.Cons(a, D.Cons(b, D.Nil))

define one(a : C.Category) : D.List[C.Category] !{} =
    return D.Cons(a, D.Nil)

test "application, composition, raising, and currying preserve every count" =
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    expect T.balanced(D.Cons(np(), pair(transitive(), np())), s())
    expect T.balanced(pair(C.Over(x, y), C.Over(y, z)), C.Over(x, z))
    expect T.balanced(pair(C.Under(y, z), C.Under(x, y)), C.Under(x, z))
    expect T.balanced(one(np()), raised())
    expect T.balanced(pair(x, y), C.Times(x, y))
    expect T.balanced(one(C.Over(z, C.Times(x, y))), C.Over(C.Over(z, y), x))
    expect T.balanced(one(C.Under(z, C.Times(x, y))), C.Under(C.Under(z, x), y))
    expect T.balanced(D.Nil, C.One)
    expect T.balanced(one(C.Diamond(C.Plain, C.Boxed(C.Plain, x))), x)

test "an unbalanced sequent has a surplus or a deficit of some atom" =
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    expect not T.balanced(pair(C.Over(np(), n()), verb_phrase()), s())
    expect T.counts(C.Times(C.Over(np(), n()), verb_phrase())) == D.MapCons("N", 0 - 1, D.MapCons("S", 1, D.MapNil))
    expect not T.balanced(pair(np(), np()), np())
    expect not T.balanced(pair(C.Over(x, y), C.Over(z, y)), C.Over(x, z))
    expect not T.balanced(one(raised()), verb_phrase())
    expect not T.balanced(D.Nil, np())

test "features and modes do not affect a count" =
    let plural = C.Featured("NP", F.Feature("number", "pl", F.Empty))
    expect T.balanced(pair(plural, C.Backward(C.Restricted("*"), s(), np())), s())
    expect T.counts(plural) == T.counts(np())

test "an additive connective falls outside the invariant" =
    let either = C.Meet(np(), C.Atom("PP"))
    expect not T.balanced(one(either), np())
    expect not T.multiplicative(either)
    expect T.multiplicative(relativizer())
    expect not T.multiplicative(C.Boxed(C.Plain, C.Over(s(), C.Join(np(), n()))))
```

```qvr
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

deduction English[W = std.semiring.Counting] : Word -> Word [start=S, depth=3]
    extends Nominal, C.Application
    lexicon Words

program derivations : Word -> Score
    let chart = parse(English, sentence)
    score count = chart.goal_weight()
    return count

test "balance is necessary for a derivation but not sufficient" [numbers=float64] =
    expect T.balanced(pair(np(), verb_phrase()), s())
    expect derivations(sentence=["Kim", "sleeps"]) == 1 within 1e-9
    expect T.balanced(pair(verb_phrase(), np()), s())
    expect derivations(sentence=["sleeps", "Kim"]) == 0 within 1e-9
    expect not T.balanced(pair(C.Over(np(), n()), verb_phrase()), s())
    expect derivations(sentence=["the", "sleeps"]) == 0 within 1e-9
```
