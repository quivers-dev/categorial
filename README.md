# Categorial grammars

A categorial grammar that generates *Kim sleeps* might fail to generate *the dog
sleeps* even if it assigns `NP / N` to *the* and `N` to *dog*. In the [first
example](categorial/examples/application.qvr.md), we ask which rules we need to
add to such a grammar to derive both sentences while holding the lexicon fixed.

## What can a grammar import?

The [main module](categorial.qvr.md) defines both operations on categories and
deduction signatures. We can thus ask whether two categories unify independently
of which rules we allow in a deduction. In specifying the deduction, we can
inherit application in either or both directions, add rules of our own, and
choose a semiring in which to interpret the derivations.

For instance, to specify that *sleeps* takes its subject on the left, we write
[`S \ NP`](categorial/examples/notation.qvr.md) or
[`NP \ S`](categorial/examples/lambek.qvr.md), depending on which
[notation](categorial/notation.qvr.md) we open. In a rule or a named lexicon,
we write `Bwd(S, NP)` in either case.

In a grammar that distinguishes singular and plural nouns, we might further
require that a noun and the expression formed by modifying it agree in number.
The [modifier example](categorial/examples/conformance.qvr.md) illustrates how
we can impose this requirement by [unification](categorial/unification.qvr.md)
while allowing the two expressions to differ in other respects.

## Checking the examples

The only dependency outside the Quivers standard library is `grammar`. To
resolve it on atproto and run the examples, install Quivers with the `layers`
extra using Python 3.14 or later. Run the following commands in the package
directory.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr lock
qvr fetch
qvr build --offline
qvr test .
```
