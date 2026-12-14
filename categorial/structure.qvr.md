# The argument structure of a category

DRAFT

```qvr
import std.data as D
import categorial as C
import grammar.features as F

export family Shape : Type deriving (Eq, Show)
    constructor Basic : String -> Shape
    constructor Unit : Shape
    constructor Modal : C.Category -> Shape
    constructor Residual : C.Category * C.Category -> Shape
    constructor Multiplicative : C.Category * C.Category -> Shape
    constructor Additive : C.Category * C.Category -> Shape

#! Classify the outermost connective of a category, disregarding its direction
#! and mode. A residual lists its result before its argument.
#! example "the six shapes":
#!     expect shape(C.Featured("NP", F.Feature("n", "sg", F.Empty))) == Basic("NP")
#!     expect shape(C.One) == Unit
#!     expect shape(C.Boxed(C.Restricted("i"), C.Atom("N"))) == Modal(C.Atom("N"))
#!     expect shape(C.Backward(C.Restricted("i"), C.Atom("S"), C.Atom("NP"))) == Residual(C.Atom("S"), C.Atom("NP"))
#!     expect shape(C.Tensor(C.Restricted("i"), C.Atom("A"), C.Atom("B"))) == Multiplicative(C.Atom("A"), C.Atom("B"))
#!     expect shape(C.Join(C.Atom("A"), C.Atom("B"))) == Additive(C.Atom("A"), C.Atom("B"))
export define shape(c : C.Category) : Shape !{} =
    case c
        C.Atom(x) =>
            return Basic(x)
        C.Featured(x, _) =>
            return Basic(x)
        C.One =>
            return Unit
        C.Diamond(_, x) =>
            return Modal(x)
        C.Boxed(_, x) =>
            return Modal(x)
        C.Over(x, y) =>
            return Residual(x, y)
        C.Under(x, y) =>
            return Residual(x, y)
        C.Forward(_, x, y) =>
            return Residual(x, y)
        C.Backward(_, x, y) =>
            return Residual(x, y)
        C.Times(x, y) =>
            return Multiplicative(x, y)
        C.Tensor(_, x, y) =>
            return Multiplicative(x, y)
        C.Meet(x, y) =>
            return Additive(x, y)
        C.Join(x, y) =>
            return Additive(x, y)
```

## The spine

```qvr
#! Return the category that remains once every argument on the spine has been
#! supplied.
#! example "a transitive verb yields a sentence":
#!     expect target(C.Over(C.Under(C.Atom("S"), C.Atom("NP")), C.Atom("NP"))) == C.Atom("S")
#!     expect target(C.Times(C.Atom("NP"), C.Atom("NP"))) == C.Times(C.Atom("NP"), C.Atom("NP"))
export define target(c : C.Category) : C.Category !{} =
    let division <- C.unslash(c)
    case division
        D.Some((_, _, x, _)) =>
            let t <- target(x)
            return t
        D.None =>
            return c

#! List the arguments on the spine in the order in which the functor combines
#! with them, each with the direction and mode of its slash.
#! example "the object precedes the subject":
#!     expect arguments(C.Over(C.Under(C.Atom("S"), C.Atom("NP")), C.Atom("PP"))) == D.Cons((C.Right, C.Plain, C.Atom("PP")), D.Cons((C.Left, C.Plain, C.Atom("NP")), D.Nil))
#!     expect arguments(C.Atom("NP")) == D.Nil
export define arguments(c : C.Category) : D.List[C.Direction * C.Mode * C.Category] !{} =
    let division <- C.unslash(c)
    case division
        D.Some((d, m, x, y)) =>
            let rest <- arguments(x)
            return D.Cons((d, m, y), rest)
        D.None =>
            return D.Nil

#! Count the arguments on the spine.
#! example "valence":
#!     expect arity(C.Atom("NP")) == 0
#!     expect arity(C.Over(C.Under(C.Atom("S"), C.Atom("NP")), C.Atom("NP"))) == 2
#!     expect arity(C.Over(C.Atom("S"), C.Under(C.Atom("S"), C.Atom("NP")))) == 1
export define arity(c : C.Category) : Int !{} =
    let spine <- arguments(c)
    let n <- D.length[C.Direction * C.Mode * C.Category](spine)
    return n

#! Build the category that seeks the listed arguments in order and then yields
#! the target.
#! example "rebuilding a transitive verb":
#!     expect curried(C.Atom("S"), D.Cons((C.Right, C.Plain, C.Atom("NP")), D.Cons((C.Left, C.Plain, C.Atom("NP")), D.Nil))) == C.Over(C.Under(C.Atom("S"), C.Atom("NP")), C.Atom("NP"))
#!     expect curried(C.Atom("S"), D.Nil) == C.Atom("S")
export define curried(result : C.Category, spine : D.List[C.Direction * C.Mode * C.Category]) : C.Category !{} =
    case spine
        D.Nil =>
            return result
        D.Cons((d, m, y), rest) =>
            let x <- curried(result, rest)
            let c <- C.slash(d, m, x, y)
            return c
```

## Order

```qvr
define larger(a : Int, b : Int) : Int !{} =
    if a < b then
        return b
    else
        return a

#! Return the depth to which arguments are nested inside arguments.
#! example "raising a subject increases its order":
#!     expect order(C.Atom("NP")) == 0
#!     expect order(C.Over(C.Under(C.Atom("S"), C.Atom("NP")), C.Atom("NP"))) == 1
#!     expect order(C.Over(C.Atom("S"), C.Under(C.Atom("S"), C.Atom("NP")))) == 2
#!     expect order(C.Times(C.Atom("NP"), C.Over(C.Atom("S"), C.Atom("NP")))) == 1
export define order(c : C.Category) : Int !{} =
    let s <- shape(c)
    case s
        Basic(_) =>
            return 0
        Unit =>
            return 0
        Modal(x) =>
            let n <- order(x)
            return n
        Residual(x, y) =>
            let n <- order(x)
            let k <- order(y)
            let deeper <- larger(n, k + 1)
            return deeper
        Multiplicative(x, y) =>
            let n <- order(x)
            let k <- order(y)
            let deeper <- larger(n, k)
            return deeper
        Additive(x, y) =>
            let n <- order(x)
            let k <- order(y)
            let deeper <- larger(n, k)
            return deeper
```

## Polarity

```qvr
export family Polarity : Type deriving (Eq, Ord, Show)
    constructor Positive : Polarity
    constructor Negative : Polarity

#! Exchange the two polarities.
export define opposite(p : Polarity) : Polarity !{} =
    case p
        Positive =>
            return Negative
        Negative =>
            return Positive

define signed(c : C.Category, p : Polarity) : D.List[Polarity * String] !{} =
    let s <- shape(c)
    case s
        Basic(x) =>
            return D.Cons((p, x), D.Nil)
        Unit =>
            return D.Nil
        Modal(x) =>
            let inner <- signed(x, p)
            return inner
        Residual(x, y) =>
            let q <- opposite(p)
            let produced <- signed(x, p)
            let consumed <- signed(y, q)
            let both <- D.append[Polarity * String](produced, consumed)
            return both
        Multiplicative(x, y) =>
            let first <- signed(x, p)
            let second <- signed(y, p)
            let both <- D.append[Polarity * String](first, second)
            return both
        Additive(x, y) =>
            let first <- signed(x, p)
            let second <- signed(y, p)
            let both <- D.append[Polarity * String](first, second)
            return both

#! List the occurrences of atomic categories with their polarities, visiting
#! the operands of each connective in the order of its constructor.
#! example "an argument of an argument is positive":
#!     expect occurrences(C.Under(C.Atom("S"), C.Atom("NP"))) == D.Cons((Positive, "S"), D.Cons((Negative, "NP"), D.Nil))
#!     expect occurrences(C.Over(C.Atom("S"), C.Under(C.Atom("S"), C.Atom("NP")))) == D.Cons((Positive, "S"), D.Cons((Negative, "S"), D.Cons((Positive, "NP"), D.Nil)))
#!     expect occurrences(C.One) == D.Nil
export define occurrences(c : C.Category) : D.List[Polarity * String] !{} =
    signed(c, Positive)
```

## Counting atoms

```qvr
define weight(p : Polarity) : Int !{} =
    case p
        Positive =>
            return 1
        Negative =>
            return 0 - 1

#! Subtract the number of negative occurrences of an atomic category from the
#! number of its positive occurrences.
#! example "a raised subject still counts as one noun phrase":
#!     expect count("NP", C.Over(C.Atom("S"), C.Under(C.Atom("S"), C.Atom("NP")))) == 1
#!     expect count("S", C.Over(C.Atom("S"), C.Under(C.Atom("S"), C.Atom("NP")))) == 0
#!     expect count("NP", C.Under(C.Atom("S"), C.Atom("NP"))) == 0 - 1
#!     expect count("PP", C.Under(C.Atom("S"), C.Atom("NP"))) == 0
export define count(atom : String, c : C.Category) : Int !{} =
    let found <- occurrences(c)
    let total <- D.fold_left[Polarity * String, Int](add, 0, found)
    return total
where
    define add(sum : Int, occurrence : Polarity * String) : Int !{} =
        if occurrence[1] == atom then
            let w <- weight(occurrence[0])
            return sum + w
        else
            return sum

define nonzero(atom : String, n : Int) : Bool !{} =
    return n != 0

define tally(found : D.List[Polarity * String]) : D.FiniteMap[String, Int] !{} =
    let sums <- D.fold_left[Polarity * String, D.FiniteMap[String, Int]](add, D.MapNil, found)
    let kept <- D.map_filter[String, Int](nonzero, sums)
    return kept
where
    define add(m : D.FiniteMap[String, Int], occurrence : Polarity * String) : D.FiniteMap[String, Int] !{} =
        let w <- weight(occurrence[0])
        let next <- D.map_insert_with[String, Int](D.ord_string, D.add_int, occurrence[1], w, m)
        return next

#! Map each atomic category whose count is nonzero to that count.
#! example "the count vector of a verb phrase":
#!     expect counts(C.Under(C.Atom("S"), C.Atom("NP"))) == D.MapCons("NP", 0 - 1, D.MapCons("S", 1, D.MapNil))
#!     expect counts(C.Over(C.Atom("N"), C.Atom("N"))) == D.MapNil
export define counts(c : C.Category) : D.FiniteMap[String, Int] !{} =
    let found <- occurrences(c)
    let m <- tally(found)
    return m

define all_occurrences(cs : D.List[C.Category]) : D.List[Polarity * String] !{} =
    case cs
        D.Nil =>
            return D.Nil
        D.Cons(c, rest) =>
            let first <- occurrences(c)
            let others <- all_occurrences(rest)
            let both <- D.append[Polarity * String](first, others)
            return both

#! Check that every atomic category has the same count in the antecedents,
#! taken together, as in the succedent.
#! example "application balances and a missing noun does not":
#!     expect balanced(D.Cons(C.Atom("NP"), D.Cons(C.Under(C.Atom("S"), C.Atom("NP")), D.Nil)), C.Atom("S"))
#!     expect balanced(D.Cons(C.Under(C.Atom("S"), C.Atom("NP")), D.Cons(C.Atom("NP"), D.Nil)), C.Atom("S"))
#!     expect not balanced(D.Cons(C.Over(C.Atom("NP"), C.Atom("N")), D.Cons(C.Under(C.Atom("S"), C.Atom("NP")), D.Nil)), C.Atom("S"))
export define balanced(antecedents : D.List[C.Category], succedent : C.Category) : Bool !{} =
    let found <- all_occurrences(antecedents)
    let supplied <- tally(found)
    let required <- counts(succedent)
    let same <- D.FiniteMap.eq[String, Int](D.eq_string, D.eq_int, supplied, required)
    return same

```

## The limits of the invariant

```qvr
#! Check that a category contains neither additive connective.
#! example "a conjunction of categories is additive":
#!     expect multiplicative(C.Over(C.Times(C.Atom("A"), C.One), C.Diamond(C.Plain, C.Atom("B"))))
#!     expect not multiplicative(C.Over(C.Atom("S"), C.Meet(C.Atom("NP"), C.Atom("PP"))))
export define multiplicative(c : C.Category) : Bool !{} =
    let s <- shape(c)
    case s
        Basic(_) =>
            return true
        Unit =>
            return true
        Modal(x) =>
            let ok <- multiplicative(x)
            return ok
        Residual(x, y) =>
            let ok <- both_multiplicative(x, y)
            return ok
        Multiplicative(x, y) =>
            let ok <- both_multiplicative(x, y)
            return ok
        Additive(_, _) =>
            return false

define both_multiplicative(x : C.Category, y : C.Category) : Bool !{} =
    let first <- multiplicative(x)
    if first then
        let second <- multiplicative(y)
        return second
    else
        return false
```
