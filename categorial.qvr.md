# Categorial grammars

The `categorial` package defines categories, connectives, and rule signatures
that can be shared by categorial grammars. A grammar can extend the application
or composition signatures below and add its own atomic categories and lexical
entries. The [application example](categorial/examples/application.qvr.md)
changes the rule inventory while holding the lexicon fixed.

[`categorial.notation`](categorial/notation.qvr.md) provides two conventions for
writing slash categories. [`categorial.unification`](categorial/unification.qvr.md)
uses feature structures to relate the argument and result of a category,
allowing a modifier, for instance, to agree in number with the noun it modifies.

## What do two categorial grammars share?

Consider two grammars that assign *likes* the same category. Both might allow us
to combine *likes* with *Sandy* to form a verb phrase, but only one might allow
us to combine *likes* with an expression that still requires an argument. Where
in the grammar do we state this difference?

We distinguish (i) the categories we can assign to expressions from (ii) the
rules by which we can derive an expression of one category from expressions of
other categories. We first define operations on categories and then use
deduction signatures to specify which rules a grammar can inherit.

For both `X / Y` and `X \ Y`, we give the result `X` first in the constructor.
We can further mark either slash with a mode to distinguish, for instance, a
slash that admits composition from one restricted to application. The [notation
declarations](categorial/notation.qvr.md) allow us to vary the order in which we
write the argument and result.

```qvr
import std.data as D
import grammar as G
import grammar.features as F

#! Use `Plain` for an unmarked connective and `Restricted` to name its mode.
export family Mode : Type deriving (Eq, Ord, Show)
    constructor Plain : Mode
    constructor Restricted : String -> Mode

#! Represent `X / Y` as `Over(X, Y)`, `X \ Y` as `Under(X, Y)`, and the product
#! of `X` and `Y` as `Times(X, Y)`.
#! example "a transitive verb":
#!     expect Over(Under(Atom("S"), Atom("NP")), Atom("NP")) == Over(Under(Atom("S"), Atom("NP")), Atom("NP"))
#!     expect not (Over(Atom("S"), Atom("NP")) == Under(Atom("S"), Atom("NP")))
export family Category : Type deriving (Eq, Ord, Show)
    constructor Atom : String -> Category
    constructor Over : Category * Category -> Category
    constructor Under : Category * Category -> Category
    constructor Times : Category * Category -> Category
    constructor Featured : String * F.Bundle -> Category
    constructor Forward : Mode * Category * Category -> Category
    constructor Backward : Mode * Category * Category -> Category
    constructor Diamond : Mode * Category -> Category
    constructor Boxed : Mode * Category -> Category
    constructor Tensor : Mode * Category * Category -> Category
    constructor One : Category
    constructor Meet : Category * Category -> Category
    constructor Join : Category * Category -> Category
```

## Which argument is sought?

Given a verb phrase, we might ask (i) what category of expression it combines
with, (ii) on which side it takes that expression, and (iii) what category the
resulting expression has. We can recover all three pieces of information, along
with the mode, by applying `unslash` to the category of the verb phrase.

```qvr
#! The direction specifies where the argument occurs relative to the functor.
export family Direction : Type deriving (Eq, Ord, Show)
    constructor Right : Direction
    constructor Left : Direction

#! Pass the result before the argument in either direction. For a plain slash,
#! `slash` returns `Over` or `Under`.
#! example "direction and mode":
#!     expect slash(Left, Plain, Atom("S"), Atom("N")) == Under(Atom("S"), Atom("N"))
#!     expect unslash(Over(Atom("S"), Atom("N"))) == D.Some((Right, Plain, Atom("S"), Atom("N")))
#!     expect unslash(Backward(Restricted("i"), Atom("S"), Atom("N"))) == D.Some((Left, Restricted("i"), Atom("S"), Atom("N")))
export define slash(direction : Direction, mode : Mode, result : Category, argument : Category) : Category !{} =
    case (direction, mode)
        (Right, Plain) =>
            return Over(result, argument)
        (Left, Plain) =>
            return Under(result, argument)
        (Right, _) =>
            return Forward(mode, result, argument)
        (Left, _) =>
            return Backward(mode, result, argument)

export define unslash(category : Category) : D.Option[Direction * Mode * Category * Category] !{} =
    case category
        Over(x, y) =>
            return D.Some((Right, Plain, x, y))
        Under(x, y) =>
            return D.Some((Left, Plain, x, y))
        Forward(m, x, y) =>
            return D.Some((Right, m, x, y))
        Backward(m, x, y) =>
            return D.Some((Left, m, x, y))
        _ =>
            return D.None
```

## Products

The order of the factors in a product matters even though neither factor takes
the other as its argument. A grammar might, for instance, allow us to exchange
the two factors of a product bearing one mode while requiring that we preserve
their order in a product bearing another.

```qvr
export define product(mode : Mode, left : Category, right : Category) : Category !{} =
    case mode
        Plain =>
            return Times(left, right)
        Restricted(_) =>
            return Tensor(mode, left, right)

export define unproduct(category : Category) : D.Option[Mode * Category * Category] !{} =
    case category
        Times(x, y) =>
            return D.Some((Plain, x, y))
        Tensor(m, x, y) =>
            return D.Some((m, x, y))
        _ =>
            return D.None
```

## Decomposing and rebuilding a category

For two categories headed by a slash to unify, the slashes must agree in
direction and mode. We can then ask independently whether the arguments unify
and whether the results unify. The operations `binary` and `rebuild` allow us to
decompose a category in this way and reconstruct it after unification,
generalizing across the binary connectives.

```qvr
export family Binary : Type deriving (Eq)
    constructor Divide : Direction * Mode -> Binary
    constructor Multiply : Mode -> Binary
    constructor Both : Binary
    constructor Either : Binary

export define binary(c : Category) : D.Option[Binary * Category * Category] !{} =
    let division <- unslash(c)
    case division
        D.Some((d, m, x, y)) =>
            return D.Some((Divide(d, m), x, y))
        D.None =>
            let pair <- unproduct(c)
            case pair
                D.Some((m, x, y)) =>
                    return D.Some((Multiply(m), x, y))
                D.None =>
                    case c
                        Meet(a, b) =>
                            return D.Some((Both, a, b))
                        Join(a, b) =>
                            return D.Some((Either, a, b))
                        _ =>
                            return D.None

export define rebuild(op : Binary, a : Category, b : Category) : Category !{} =
    case op
        Divide(d, m) =>
            let c <- slash(d, m, a, b)
            return c
        Multiply(m) =>
            let c <- product(m, a, b)
            return c
        Both =>
            return Meet(a, b)
        Either =>
            return Join(a, b)
```

## Agreement inside an atomic category

Suppose we unify an `NP` whose number we have left unspecified with a singular
`NP`. The result is a singular `NP`. Now suppose we specify that the argument of
`NP / NP` is singular. Does it follow that the result is singular? The two
occurrences of `NP` are independent here. To require that they agree in number,
we can use [a feature structure in which they share a
value](categorial/unification.qvr.md).

```qvr
define nominal(c : Category) : D.Option[String * F.Bundle] !{} =
    case c
        Atom(x) =>
            return D.Some((x, F.Empty))
        Featured(x, f) =>
            return D.Some((x, f))
        _ =>
            return D.None

#! Unify the feature bundles at corresponding leaves, requiring the modes on
#! corresponding connectives to agree.
#! example "atomic agreement inside a slash":
#!     expect unify(Forward(Plain, Atom("S"), Atom("N")), Over(Atom("S"), Featured("N", F.Feature("case", "acc", F.Empty)))) == D.Some(Over(Atom("S"), Featured("N", F.Feature("case", "acc", F.Empty))))
#!     expect not matches(Under(Atom("A"), Atom("B")), Over(Atom("A"), Atom("B")))
#!     expect not matches(Featured("N", F.Feature("n", "sg", F.Empty)), Featured("N", F.Feature("n", "pl", F.Empty)))
#!     expect not matches(Tensor(Restricted("x"), One, One), Times(One, One))
#!     expect not matches(Meet(One, One), Join(One, One))
#!     expect not matches(Diamond(Plain, One), Boxed(Plain, One))
#!     expect unify(Boxed(Plain, Tensor(Plain, One, Atom("N"))), Boxed(Plain, Times(One, Atom("N")))) == D.Some(Boxed(Plain, Times(One, Atom("N"))))
export define unify(left : Category, right : Category) : D.Option[Category] !{} =
    let result <- explain_unification(left, right)
    D.result_to_option[Mismatch, Category](result)
```

## Explaining a mismatch

`explain_unification` returns the unified category or the first incompatible
pair of components. Its path goes from the root to the mismatched component.
A slash has its result under `FirstChild` and its argument under
`SecondChild`. For a product or additive connective, these indices follow
the order of its operands. The body of a unary modal operator is under
`UnaryChild`.

At a binary connective, we check the operator before its operands and visit the
first operand before the second. This order determines which mismatch we report
when a pair of categories differs in several places. See the
[failed argument examples](categorial/examples/diagnostics.qvr.md).

```qvr
export family Component : Type deriving (Eq, Show)
    constructor FirstChild : Component
    constructor SecondChild : Component
    constructor UnaryChild : Component

export family Incompatibility : Type deriving (Eq, Show)
    constructor ConnectiveMismatch : Category * Category -> Incompatibility
    constructor DirectionMismatch : Direction * Direction -> Incompatibility
    constructor ModeMismatch : Mode * Mode -> Incompatibility
    constructor AtomMismatch : String * String -> Incompatibility
    constructor FeatureConflict : F.Bundle * F.Bundle -> Incompatibility

export family Mismatch : Type deriving (Eq, Show)
    constructor At : D.List[Component] * Incompatibility -> Mismatch

define rejected(backward : D.List[Component], reason : Incompatibility) : D.Result[Mismatch, Category] !{} =
    let path <- D.reverse[Component](backward)
    return D.Err(At(path, reason))

define different_binary(op : Binary, other : Binary, left : Category, right : Category) : Incompatibility !{} =
    case (op, other)
        (Divide(d, m), Divide(e, n)) =>
            let same <- Direction.eq(d, e)
            if same then
                return ModeMismatch(m, n)
            else
                return DirectionMismatch(d, e)
        (Multiply(m), Multiply(n)) =>
            return ModeMismatch(m, n)
        _ =>
            return ConnectiveMismatch(left, right)

define unify_at(left : Category, right : Category, backward : D.List[Component]) : D.Result[Mismatch, Category] !{} =
    case (left, right)
        (One, One) =>
            return D.Ok(One)
        (Diamond(m, x), Diamond(n, y)) =>
            unify_unary(m, n, x, y, true, backward)
        (Boxed(m, x), Boxed(n, y)) =>
            unify_unary(m, n, x, y, false, backward)
        _ =>
            let lhs <- binary(left)
            let rhs <- binary(right)
            case (lhs, rhs)
                (D.Some((op, a, b)), D.Some((other, c, d))) =>
                    let same <- Binary.eq(op, other)
                    if same then
                        let ac <- unify_at(a, c, D.Cons(FirstChild, backward))
                        case ac
                            D.Err(mismatch) =>
                                return D.Err(mismatch)
                            D.Ok(x) =>
                                let bd <- unify_at(b, d, D.Cons(SecondChild, backward))
                                case bd
                                    D.Err(mismatch) =>
                                        return D.Err(mismatch)
                                    D.Ok(y) =>
                                        let combined <- rebuild(op, x, y)
                                        return D.Ok(combined)
                    else
                        let cause <- different_binary(op, other, left, right)
                        rejected(backward, cause)
                _ =>
                    let a <- nominal(left)
                    let b <- nominal(right)
                    case (a, b)
                        (D.Some((x, f)), D.Some((y, g))) =>
                            if x == y then
                                let fields <- F.unify(f, g)
                                case fields
                                    D.Some(F.Empty) =>
                                        return D.Ok(Atom(x))
                                    D.Some(h) =>
                                        return D.Ok(Featured(x, h))
                                    D.None =>
                                        rejected(backward, FeatureConflict(f, g))
                            else
                                rejected(backward, AtomMismatch(x, y))
                        _ =>
                            rejected(backward, ConnectiveMismatch(left, right))

define unify_unary(m : Mode, n : Mode, x : Category, y : Category, diamond : Bool, backward : D.List[Component]) : D.Result[Mismatch, Category] !{} =
    let same <- Mode.eq(m, n)
    if same then
        let inner <- unify_at(x, y, D.Cons(UnaryChild, backward))
        case inner
            D.Ok(c) =>
                if diamond then
                    return D.Ok(Diamond(m, c))
                else
                    return D.Ok(Boxed(m, c))
            D.Err(mismatch) =>
                return D.Err(mismatch)
    else
        rejected(backward, ModeMismatch(m, n))

export define explain_unification(left : Category, right : Category) : D.Result[Mismatch, Category] !{} =
    unify_at(left, right, D.Nil)
```

## Testing compatibility

We can check whether a category imposes incompatible requirements on any of its
features by unifying it with itself. If this succeeds, `canonical` returns the
resulting category. When we need only to know whether two categories unify, we
can use `matches`.

```qvr
#! Check the consistency of the feature bundles and put each plain connective in
#! its canonical form.
export define canonical(c : Category) : D.Option[Category] !{} =
    let result <- unify(c, c)
    return result

export define matches(left : Category, right : Category) : Bool !{} =
    let merged <- unify(left, right)
    let ok <- D.is_some[Category](merged)
    return ok
```

## Quoting a chart item

The chart might contain several noun phrases occupying different intervals. If
we want to compare their categories, we can quote each `span(I, J, X)` as the
value corresponding to `X`. This quotation depends on how we interpret the atoms
and connectives in `X` but is independent of where the noun phrase occurs.

```qvr
export meta define atom(constructor : String, label : String) : MorphClause !{} =
    G.quote_atom("Atom", constructor, label)

export meta define atoms(owner : String, labels : Seq[String]) : Seq[MorphClause] !{} =
    G.quote_atoms("Atom", owner, labels)

#! Quote `S` as an atom, `Fwd` and `Bwd` as slashes, and a span as its category.
meta define categorial_quote : Morph !{} =
    let s <- atom("G.Chart.S", "S")
    let fwd = MorphClause("Categorial.Fwd", ValueCall("Over", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
    let bwd = MorphClause("Categorial.Bwd", ValueCall("Under", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
    let span = MorphClause("G.Chart.span", ValueVar("arg2"))
    return Morph(SeqCons(s, SeqCons(fwd, SeqCons(bwd, SeqCons(span, SeqNil)))))
```

## Building a deduction

We can refer to a particular slash in a rule by writing `Fwd` or `Bwd` in the
pattern. When a rule generalizes across the two directions, we can instead let
an index range over `Dir`. A deduction that extends `Reified` inherits the
quotation clauses above and can add a clause for each atom it introduces.

```qvr
#! A functor headed by `Fwd` takes its argument on the right and one headed by
#! `Bwd` takes its argument on the left.
export index Dir = Fwd | Bwd

#! Add the two slash constructors to the chart signature.
export deduction signature Categorial
    extends G.Chart
    atoms Fwd, Bwd

#! Quote chart items as values of `Category`.
export deduction signature Reified deriving (Quote[Category via categorial_quote])
    extends Categorial
```

## Selecting the directions of application

In *the dog*, the determiner precedes its argument. In *Kim sleeps*, the verb
follows its argument. Both rules require the two expressions to be adjacent, as
indicated by the shared endpoint `K`. We can see what each rule contributes by
[varying which of the two a grammar
inherits](categorial/examples/application.qvr.md).

```qvr
export deduction signature ForwardApplication
    extends Categorial
    rule forward_application : span(I, K, Fwd(X, Y)), span(K, J, Y) |- span(I, J, X)

export deduction signature BackwardApplication
    extends Categorial
    rule backward_application : span(I, K, Y), span(K, J, Bwd(X, Y)) |- span(I, J, X)

export deduction signature Application
    extends ForwardApplication, BackwardApplication
```

## Composition

If an expression of category `X / Y` combines with one of category `Y / Z`, we
obtain an expression of category `X / Z`. More generally, the second expression
might require *n* arguments to yield a `Y`. In forward harmonic composition,
each of those arguments must occur on the right. In backward harmonic
composition, each must occur on the left (see [Eisner 1996,
§2](https://aclanthology.org/P96-1011/)). We include degrees one through three
here.

```qvr
#! To admit harmonic composition only up to degree `k`, write `extends
#! HarmonicComposition[n <= k]`.
export deduction signature HarmonicComposition
    extends Application
    rule forward_harmonic[n : Nat, e : Dir] : span(I, K, Fwd(X, Y)), span(K, J, Y |e Z ... n) |- span(I, J, X |e Z ... n)
    rule backward_harmonic[n : Nat, e : Dir] : span(I, K, Y |e Z ... n), span(K, J, Bwd(X, Y)) |- span(I, J, X |e Z ... n)
    rules forward_harmonic[n <= 3, e in {Fwd}] where n > 0, backward_harmonic[n <= 3, e in {Bwd}] where n > 0
```

## Which argument comes first?

A functor that takes `A * B` on its right encounters `A` first. If it takes the
same product on its left, `B` is adjacent to the functor, and the result of
combining with `B` must still take `A` to its left. This difference accounts for
the order of the arguments in the two currying rules.

```qvr
#! Form a product from adjacent constituents. In result-first notation the two
#! currying rules take `C/(A*B)` to `(C/B)/A` and `C\(A*B)` to `(C\A)\B`,
#! respectively.
export deduction signature Product
    extends Categorial
    atoms Tns
    rule product_introduction : span(I, K, A), span(K, J, B) |- span(I, J, Tns(A, B))
    rule curry_forward : span(I, J, Fwd(X, Tns(A, B))) |- span(I, J, Fwd(Fwd(X, B), A))
    rule curry_backward : span(I, J, Bwd(X, Tns(A, B))) |- span(I, J, Bwd(Bwd(X, A), B))

#! Quote `Tns(A, B)` as `Times(A, B)`.
export meta define product_clause : MorphClause !{} =
    return MorphClause("Product.Tns", ValueCall("Times", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
```

## Marking a structural choice

Two grammars might distinguish the same modes but differ in which of those modes
admit composition. A deduction extending `Modalities` inherits the constructors
for marking categories. The rules of the deduction determine which combinations
each marking licenses.

```qvr
export deduction signature Modalities
    extends Categorial
    atoms Dia, Box, ModeFwd, ModeBwd
```
