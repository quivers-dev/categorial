# Explaining why two categories fail to unify

Suppose two functors take the same argument and return noun phrases with
different number requirements. If these noun phrases occur inside a modal
operator, the failure lies in the result of the boxed category. The
[unifier](../../categorial.qvr.md#explaining-a-mismatch) returns that path
along with both incompatible feature bundles.

```qvr
import categorial as C
import grammar.features as F
import std.data as D

define nested_agreement_failure() : Bool !{} =
    let singular = F.Feature("number", "sg", F.Empty)
    let plural = F.Feature("number", "pl", F.Empty)
    let left = C.Boxed(C.Plain, C.Over(C.Featured("NP", singular), C.Atom("N")))
    let right = C.Boxed(C.Plain, C.Over(C.Featured("NP", plural), C.Atom("N")))
    let diagnostic <- C.explain_unification(left, right)
    case diagnostic
        D.Err(C.At(D.Cons(C.UnaryChild, D.Cons(C.FirstChild, D.Nil)), C.FeatureConflict(_, _))) =>
            return true
        _ =>
            return false

test "feature conflict is located under the box and in the result" =
    expect nested_agreement_failure()
```

Direction and mode failures are visible at the connective itself. Two distinct
atomic categories can also fail to unify inside a pair of otherwise compatible
functors.

```qvr
define category_failures() : Bool !{} =
    let sentence = C.Atom("S")
    let noun = C.Atom("N")
    let phrase = C.Atom("NP")
    let forward = C.Over(sentence, noun)
    let backward = C.Under(sentence, noun)
    let modal = C.Forward(C.Restricted("application"), sentence, noun)
    let other_argument = C.Over(sentence, phrase)
    let direction <- C.explain_unification(forward, backward)
    let mode <- C.explain_unification(forward, modal)
    let argument <- C.explain_unification(forward, other_argument)
    let incompatible <- C.explain_unification(C.Meet(sentence, noun), C.Join(sentence, noun))
    case (direction, mode, argument, incompatible)
        (D.Err(C.At(D.Nil, C.DirectionMismatch(C.Right, C.Left))), D.Err(C.At(D.Nil, C.ModeMismatch(C.Plain, _))), D.Err(C.At(D.Cons(C.SecondChild, D.Nil), C.AtomMismatch("N", "NP"))), D.Err(C.At(D.Nil, C.ConnectiveMismatch(_, _)))) =>
            return true
        _ =>
            return false

test "connectives, directions, modes, and atomic arguments have distinct diagnostics" =
    expect category_failures()

test "ordinary unification still elaborates a plain category" =
    expect C.unify(C.Forward(C.Plain, C.Atom("S"), C.Atom("N")), C.Over(C.Atom("S"), C.Atom("N"))) == D.Some(C.Over(C.Atom("S"), C.Atom("N")))
```
