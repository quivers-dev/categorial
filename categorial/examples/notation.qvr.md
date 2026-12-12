# Result first on a leftward slash

Once a transitive verb combines with its object, the resulting verb phrase still
requires a subject. Writing the result first, we thus obtain `(S \ NP) / NP` for
the verb and `S \ NP` for the verb phrase. The tests also establish how to group
a slash with a product or a conjunction and which slash bears a given mode.
The [notation module](../notation.qvr.md) also defines the
[argument-first convention](lambek.qvr.md).

```qvr
import categorial.notation as N
import categorial as C
open notation N.Connectives
open notation N.CCG

test "a transitive verb selects an object and then a subject" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    expect N.category(t=[| "S" / "NP" ⊗ "NP" |]) == C.Over(s, C.Times(np, np))
    expect N.category(t=[| "NP" ∧ "S" / "NP" |]) == C.Meet(np, C.Over(s, np))
    expect N.category(t=[| "S" /{"c"} "NP" |]) == C.Forward(C.Restricted("c"), s, np)
    expect N.category(t=[| ("S" \ "NP") / "NP" |]) == C.Over(C.Under(s, np), np)
    expect N.category(t=[| "S" \{"*"} "NP" |]) == C.Backward(C.Restricted("*"), s, np)
```
