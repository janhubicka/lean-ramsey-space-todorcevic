import RamseySpace.TwoSorted.AbstractRamsey
import RamseySpace.ClosedTopology

/-! # Source-facing Abstract Ramsey Theorem

The reduction sort is closed in the Tychonoff product of its discrete finite
approximations. The conclusion includes both equivalences and closure under
countable unions and the Souslin operation.
-/

namespace RamseySpace.TwoSorted

universe uR vR uS vS

/-- The full two-sorted Abstract Ramsey theorem with the literal topological
closedness hypothesis, rather than the implementation-side fusion criterion. -/
theorem abstractRamsey_textbook
    {P : System.{uR, vR, uS, vS}} (R : AbstractRamseySystem P)
    (hclosed : P.Red.IsTychonoffClosed) : AbstractRamseyConclusion R :=
  abstractRamsey_full R
    ((P.Red.isTychonoffClosed_iff_isClosedApproximationImage).1 hclosed)

end RamseySpace.TwoSorted
