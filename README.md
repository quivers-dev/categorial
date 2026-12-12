# Categorial grammars

`categorial` defines the categories and deduction signatures shared by
categorial grammars in QVR. A grammar can use the same category constructors
with different rules for application and composition, and it can choose a
semiring independently of its lexicon.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add categorial
```

Quivers resolves `categorial` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

## Writing a grammar

Start with the [application example](categorial/examples/application.qvr.md).
Both deductions use the same lexicon. Backward application suffices to derive
*Kim sleeps*, and forward application lets the second deduction also combine
*the* and *dog* before applying the verb.

Import [`categorial`](categorial.qvr.md) for category constructors and rule
signatures. In [`categorial.notation`](categorial/notation.qvr.md), the CCG
notation writes `S \ NP` and the Lambek notation writes `NP \ S` for a verb
phrase that takes a subject on its left. Both produce `Bwd(S, NP)`.

Use [`categorial.unification`](categorial/unification.qvr.md) to share feature
values between a functor's argument and result. In the
[modifier example](categorial/examples/conformance.qvr.md), a modified noun
inherits the number of the noun it combines with. For extensions to the rule
signatures, see [`ccg`](https://github.com/quivers-dev/ccg) and
[`tlg`](https://github.com/quivers-dev/tlg).

Use [the unification diagnostic](categorial.qvr.md#explaining-a-mismatch) to find the path to a feature or connective mismatch.

## Run the examples and tests

From this repository's root, run the following commands. Quivers reads the
`.qvr.md` files directly. The examples include the lexical entries they use.

```sh
qvr lock
qvr fetch
qvr build --offline
qvr test categorial/examples/application.qvr.md
qvr test .
```

## License

[MIT](LICENSE)
