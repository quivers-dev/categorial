# A modifier that agrees with its argument

The phrase formed by modifying a noun may differ from that noun in any number of
respects while agreeing with it in number. We assign the noun and the phrase
distinct nodes (1 and 2, respectively), both of whose `agr` arcs lead to node 3.
Any constraint on the number of the noun thus holds of the phrase as well.

In the nested [representation of a functor](../unification.qvr.md), we can
further specify that the modifier is an adjective while requiring that its
argument and result be nominal.

```qvr
import std.data as D
import grammar.structures as G
import grammar.sorts as S
import categorial as C
import categorial.unification as U

# The argument and result share the value of `agr`.
define modifier(layout : U.Layout, dir : String, expected : S.Sort) : G.Graph !{} =
    let links = D.Cons(G.Arc(1, "agr", 3), D.Cons(G.Arc(2, "agr", 3), D.Cons(G.Typed(3, expected), D.Nil)))
    let cats = D.Cons(G.Typed(1, S.Kind("noun")), D.Cons(G.Typed(2, S.Kind("noun")), links))
    let slots = D.Cons(G.Arc(0, "arg", 1), D.Cons(G.Arc(0, "val", 2), cats))
    let fields = D.Cons(G.Arc(0, "dir", 4), D.Cons(G.Typed(4, S.Symbol(dir)), slots))
    case layout
        U.Direct =>
            G.rooted(fields)
        U.Nested =>
            return G.Roots(D.Cons(5, D.Nil), D.Cons(G.Arc(5, "function", 0), D.Cons(G.Typed(5, S.Kind("adj")), fields)))
```

## Recovering number

In the first two applications below, only the noun specifies a value for number.
Checking that application succeeds would thus tell us little about whether the
modifier enforces agreement. We need to check which value we recover from the
result.

```qvr
define noun(number : String) : G.Graph !{} =
    G.rooted(D.Cons(G.Typed(0, S.Kind("noun")), D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, S.Symbol(number)), D.Nil))))

define agrees(result : D.Option[G.Graph], expected : String) : Bool !{} =
    case result
        D.Some(g) =>
            let value <- G.at(g, 0, D.Cons("agr", D.Nil))
            case value
                D.Some(i) =>
                    let t <- G.label(g, i)
                    S.Sort.eq(t, S.Symbol(expected))
                D.None =>
                    return false
        D.None =>
            return false
```

## Varying the direction and agreement requirement

We first place a modifier to the left of a singular noun and then place one to
the right of a plural noun. We expect application to fail if (i) the modifier
seeks its argument on the opposite side, (ii) it requires a singular argument
but combines with a plural noun, or (iii) we look for the argument at the root
of a modifier whose argument occurs under `function`.

```qvr
test "argument information reaches a distinct result through a shared feature" =
    expect agrees(U.apply(S.Flat, U.Direct, C.Right, modifier(U.Direct, "right", S.AnySort), noun("sg")), "sg")
    expect agrees(U.apply(S.Flat, U.Nested, C.Left, noun("pl"), modifier(U.Nested, "left", S.AnySort)), "pl")
    expect U.apply(S.Flat, U.Direct, C.Right, modifier(U.Direct, "left", S.AnySort), noun("pl")) == D.None
    expect U.apply(S.Flat, U.Direct, C.Right, modifier(U.Direct, "right", S.Symbol("sg")), noun("pl")) == D.None
    expect U.apply(S.Flat, U.Direct, C.Right, modifier(U.Nested, "right", S.AnySort), noun("sg")) == D.None
```
