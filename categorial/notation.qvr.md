# Which side is the argument on?

In *Kim likes Sandy*, *likes* takes *Sandy* to its right to form a verb phrase,
which in turn takes *Kim* to its left to form a sentence.

In the convention [Eisner (1996, §2)](https://aclanthology.org/P96-1011/) adopts
for combinatory categorial grammar (CCG), we write `(S \ NP) / NP`. In the
convention [Lambek (1958,
§8)](https://www.cs.cmu.edu/~fp/courses/15836-f23/misc/Lambek58.pdf) adopts, we
write `(NP \ S) / NP`. The two conventions differ in where we write the result
of combining the verb phrase with its subject.

We can localize this difference to the interpretation of the backward slash.
Whichever notation we open, the [category](../categorial.qvr.md) we obtain from
the quotation has `S` as the result and `NP` as the argument of that slash.

```qvr
import categorial as C

export syntax Formula
    sorts
        Cat : object
        Name : data
    constructors
        Named : Name -> Cat
        Over : Cat, Cat -> Cat
        Under : Cat, Cat -> Cat
        Pair : Cat, Cat -> Cat
        Both : Cat, Cat -> Cat
        Either : Cat, Cat -> Cat
        Unit : -> Cat
        Box : Name, Cat -> Cat
        Dia : Name, Cat -> Cat
        Forward : Name, Cat, Cat -> Cat
        Backward : Name, Cat, Cat -> Cat
        Product : Name, Cat, Cat -> Cat
```

## Atoms and connectives

Since the names of atomic categories and modes are strings, we can introduce a
new atom or mode in a lexicon without revising the notation. Products bind more
tightly than either additive connective. A mode restricts the occurrence of the
connective on which we write it.

```qvr
export notation Connectives for Formula
    atom : n => Named(n)
    one : "𝟙" => Unit
    product : X " ⊗ " Y [assoc=left] => Pair(X, Y)
    tensor : X " ⊗" "{" i "} " Y [assoc=left] => Product(i, X, Y)
    meet : X " ∧ " Y [assoc=left] => Both(X, Y)
    join : X " ∨ " Y [assoc=left] => Either(X, Y)
    box : "□" "{" i "} " X => Box(i, X)
    diamond : "◇" "{" i "} " X => Dia(i, X)
    box = diamond
    box > product
    product = tensor
    over : X " / " Y [assoc=left] => Over(X, Y)
    fwd : X " /" "{" i "} " Y [assoc=left] => Forward(i, X, Y)
    over = fwd
    product > over
    over > meet
    meet > join
```

## Writing a slash

Open `Connectives` along with either `CCG` or `Lambek`. Both interpret `X / Y`
as the category of an expression that takes a `Y` to its right to yield an `X`.
To require the `Y` on the left, write `X \ Y` with `CCG` and `Y \ X` with
`Lambek`. Enclose the name of a mode in braces immediately after the slash.

```qvr
export notation CCG for Formula
    under : X " \\ " Y [assoc=left] => Under(X, Y)
    bwd : X " \\" "{" i "} " Y [assoc=left] => Backward(i, X, Y)
    Connectives.over = under
    under = bwd

export notation Lambek for Formula
    under : Y " \\ " X [assoc=left] => Under(X, Y)
    bwd : Y " \\" "{" i "} " X [assoc=left] => Backward(i, X, Y)
    Connectives.over = under
    under = bwd
```

## From a quotation to a category

A grammar might allow exactly the same combinations for a slash bearing a
particular mode as for a plain slash. Since changing the rules of that grammar
could distinguish the two, we retain the mode when interpreting the quotation.
The examples illustrate this point for both the [CCG
convention](examples/notation.qvr.md) and the [Lambek
convention](examples/lambek.qvr.md).

```qvr
export define category(t : Formula.Cat) : C.Category !{} =
    case t
        Named(n) =>
            return C.Atom(n)
        Unit =>
            return C.One
        Over(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Over(a, b)
        Under(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Under(a, b)
        Pair(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Times(a, b)
        Both(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Meet(a, b)
        Either(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Join(a, b)
        Box(i, x) =>
            let a <- category(x)
            return C.Boxed(C.Restricted(i), a)
        Dia(i, x) =>
            let a <- category(x)
            return C.Diamond(C.Restricted(i), a)
        Forward(i, x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Forward(C.Restricted(i), a, b)
        Backward(i, x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Backward(C.Restricted(i), a, b)
        Product(i, x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Tensor(C.Restricted(i), a, b)
```
