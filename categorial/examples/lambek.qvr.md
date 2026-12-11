# Argument first on a leftward slash

In the Lambek convention, `NP \ S` takes a noun phrase to its left to form a
sentence. We should thus obtain the same category for a transitive verb here as
we do in the [result-first convention](notation.qvr.md), where we write `S \ NP`
for the category of the verb phrase. We also check that marking the slash leaves
the interpretation of its two arguments intact.

```qvr
import categorial.notation as N
import categorial as C
open notation N.Connectives
open notation N.Lambek

test "a transitive verb selects an object and then a subject" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    expect N.category(t=[| ("NP" \ "S") / "NP" |]) == C.Over(C.Under(s, np), np)
    expect N.category(t=[| "NP" \{"*"} "S" |]) == C.Backward(C.Restricted("*"), s, np)
```
