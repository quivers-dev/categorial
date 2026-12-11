# When does information about an argument reach the result?

If a modifier combines with a plural noun, how do we ensure that the resulting
phrase is plural? Following [Uszkoreit (1986,
§§1.2–1.3)](https://aclanthology.org/C86-1045/), we represent the argument and
result of a functor as parts of a single feature structure. We can then identify
their values for number while leaving their other attributes independent.

We consider two ways of representing a functor. In the first, `arg`, `val`, and
`dir` are attributes of the functor itself. In the second, they are attributes
of its `function` value. This latter representation allows us to distinguish the
grammatical properties of a modifier from the properties of the function it
denotes.

```qvr
import std.data as D
import grammar.structures as G
import grammar.sorts as S
import categorial as C

export family Layout : Type deriving (Eq, Show)
    constructor Direct : Layout
    constructor Nested : Layout

define field(layout : Layout, name : String) : D.List[String] !{} =
    case layout
        Direct =>
            return D.Cons(name, D.Nil)
        Nested =>
            return D.Cons("function", D.Cons(name, D.Nil))

define orientation(side : C.Direction) : S.Sort !{} =
    case side
        C.Right =>
            return S.Symbol("right")
        C.Left =>
            return S.Symbol("left")
```

## Application in surface order

The arguments `left` and `right` of `apply` occur in surface order. In *the
dog*, for instance, the functor is the first argument of `apply`, while in *Kim
sleeps* it is the second.

```qvr
#! Given two expressions in surface order, check the direction of application
#! and unify the argument with the functor's `arg` before projecting `val`.
export define apply(h : S.Hierarchy, layout : Layout, side : C.Direction, left : G.Graph, right : G.Graph) : D.Option[G.Graph] !{} =
    case side
        C.Right =>
            combine(h, layout, side, left, right)
        C.Left =>
            combine(h, layout, side, right, left)
```

## Projecting the value

Suppose we were to extract the result from the modifier before unifying the
argument with a plural noun. The two occurrences of the agreement feature would
then belong to distinct graphs, and learning that the noun is plural would tell
us nothing about the number of the phrase. We thus project the subgraph rooted
at `val` only after unification. The [agreement
tests](examples/conformance.qvr.md) check which value survives projection in
each direction of application.

```qvr
define combine(h : S.Hierarchy, layout : Layout, side : C.Direction, functor : G.Graph, argument : G.Graph) : D.Option[G.Graph] !{} =
    let dir <- field(layout, "dir")
    let required <- orientation(side)
    let constraint <- G.rooted(D.Cons(G.Typed(0, required), D.Nil))
    let oriented <- G.unify_path(h, G.Acyclic, functor, 0, dir, constraint)
    case oriented
        D.None =>
            return D.None
        D.Some(g) =>
            let arg <- field(layout, "arg")
            let bound <- G.unify_path(h, G.Acyclic, g, 0, arg, argument)
            case bound
                D.Some(graph) =>
                    let val <- field(layout, "val")
                    let id <- G.at(graph, 0, val)
                    case id
                        D.Some(i) =>
                            G.project(graph, i)
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
```
