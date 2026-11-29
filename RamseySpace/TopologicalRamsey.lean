import RamseySpace.TopologyBridge
import RamseySpace.Closed
import RamseySpace.Standard

/-!
# Topological Ramsey-space conclusions

Shared statement layer for the Abstract Ellentuck theorem.  Keeping these
definitions separate lets both the direct proof and the derivation from the
two-sorted Abstract Ramsey Theorem target exactly the same proposition.
-/

namespace RamseySpace

universe u v

/-- Depth-form internal version of the two conclusions of a topological
Ramsey space.  This is equivalent, using A.3, to Todorčević's literal
basic-neighborhood definition below. -/
def IsTopologicalRamseySpace
    {S : ApproximationSystem.{u, v}} (R : AbstractRamseySpace S) : Prop :=
  (∀ target : Set S.Point,
      @BaireMeasurableSet S.Point S.ellentuckTopology target →
        IsRamsey R target) ∧
    (∀ target : Set S.Point,
      @_root_.IsMeagre S.Point S.ellentuckTopology target →
        IsRamseyNull R target)

/-- Literal Chapter 5 definition of a topological Ramsey space: property-of-Baire
sets are Ramsey and meagre sets are Ramsey null, with Ramsey/Ramsey-null
defined by refinements `B ∈ [a,A]`. -/
def IsTopologicalRamseySpaceOnBasicNeighborhoods
    {S : ApproximationSystem.{u, v}} : Prop :=
  (∀ target : Set S.Point,
      @BaireMeasurableSet S.Point S.ellentuckTopology target →
        IsRamseyOnBasicNeighborhoods target) ∧
    (∀ target : Set S.Point,
      @_root_.IsMeagre S.Point S.ellentuckTopology target →
        IsRamseyNullOnBasicNeighborhoods target)


/-- Short source-facing name for the literal Chapter 5 conclusion. -/
abbrev IsTopologicalRamseySpaceTextbook
    {S : ApproximationSystem.{u, v}} : Prop :=
  IsTopologicalRamseySpaceOnBasicNeighborhoods (S := S)

/-- The depth-form implementation and Todorčević's literal
basic-neighborhood formulation are equivalent under A.1--A.4. -/
theorem isTopologicalRamseySpace_iff_textbook
    {S : ApproximationSystem.{u, v}} (R : AbstractRamseySpace S) :
    IsTopologicalRamseySpace R ↔
      IsTopologicalRamseySpaceTextbook (S := S) := by
  constructor
  · rintro ⟨hBaire, hMeagre⟩
    constructor
    · intro target hB
      exact (isRamsey_iff_onBasicNeighborhoods R target).1
        (hBaire target hB)
    · intro target hM
      exact (isRamseyNull_iff_onBasicNeighborhoods R target).1
        (hMeagre target hM)
  · rintro ⟨hBaire, hMeagre⟩
    constructor
    · intro target hB
      exact (isRamsey_iff_onBasicNeighborhoods R target).2
        (hBaire target hB)
    · intro target hM
      exact (isRamseyNull_iff_onBasicNeighborhoods R target).2
        (hMeagre target hM)


/-- The easy direction of the Ellentuck theorem needs only the basic
neighborhoods, not amalgamation, pigeonhole or fusion. -/
theorem isNowhereDense_ellentuck_of_isRamseyNullOnBasicNeighborhoods
    {S : ApproximationSystem.{u, v}} {target : Set S.Point}
    (h : IsRamseyNullOnBasicNeighborhoods (S := S) target) :
    @IsNowhereDense S.Point S.ellentuckTopology target := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  change interior (closure target) = ∅
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  intro x hx
  exfalso
  have ho : IsOpen (interior (closure target)) := isOpen_interior
  rcases (S.isOpen_ellentuck_iff _).1 ho hx with
    ⟨n, a, A, hxA, hsub⟩
  rcases h a A ⟨x, hxA⟩ with ⟨B, hBA, hdis⟩
  have hBB : B ∈ S.neighborhood a B := ⟨S.le_refl B, hBA.2⟩
  have hBcl : B ∈ closure target := interior_subset (hsub hBA)
  rcases mem_closure_iff.1 hBcl _ (S.isOpen_neighborhood a B) hBB with
    ⟨Z, hZ⟩
  exact Set.disjoint_left.1 hdis hZ.1 hZ.2

/-- A Ramsey-null set is meagre in the Ellentuck topology, without fusion. -/
theorem isMeagre_ellentuck_of_isRamseyNullOnBasicNeighborhoods
    {S : ApproximationSystem.{u, v}} {target : Set S.Point}
    (h : IsRamseyNullOnBasicNeighborhoods (S := S) target) :
    @IsMeagre S.Point S.ellentuckTopology target := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  exact (isNowhereDense_ellentuck_of_isRamseyNullOnBasicNeighborhoods h).isMeagre

/-- A Ramsey set differs from its Ellentuck interior by a Ramsey-null set.
This is the other elementary converse in the Ellentuck theorem. -/
theorem isRamseyNullOnBasicNeighborhoods_diff_interior
    {S : ApproximationSystem.{u, v}} {target : Set S.Point}
    (h : IsRamseyOnBasicNeighborhoods (S := S) target) :
    IsRamseyNullOnBasicNeighborhoods (S := S)
      (target \ @interior S.Point S.ellentuckTopology target) := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  intro n a A hne
  rcases h a A hne with ⟨B, hBA, hhom⟩
  refine ⟨B, hBA, ?_⟩
  rw [Set.disjoint_left]
  intro Z hZ hZd
  rcases hhom with hsub | hdis
  · exact hZd.2 (interior_maximal hsub (S.isOpen_neighborhood a B) hZ)
  · exact Set.disjoint_left.1 hdis hZ hZd.1

/-- Every Ramsey set has the Baire property in the Ellentuck topology. -/
theorem baireMeasurableSet_ellentuck_of_isRamseyOnBasicNeighborhoods
    {S : ApproximationSystem.{u, v}} {target : Set S.Point}
    (h : IsRamseyOnBasicNeighborhoods (S := S) target) :
    @BaireMeasurableSet S.Point S.ellentuckTopology target := by
  classical
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  have hm : IsMeagre (target \ interior target) :=
    isMeagre_ellentuck_of_isRamseyNullOnBasicNeighborhoods
      (isRamseyNullOnBasicNeighborhoods_diff_interior h)
  have hb : BaireMeasurableSet (interior target ∪ (target \ interior target)) :=
    isOpen_interior.baireMeasurableSet.union hm.baireMeasurableSet
  have heq : interior target ∪ (target \ interior target) = target := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact interior_subset hx
      · exact hx.1
    · intro hx
      by_cases hi : x ∈ interior target
      · exact Or.inl hi
      · exact Or.inr ⟨hx, hi⟩
  rwa [heq] at hb

/-- Full Ellentuck characterization, using the textbook Ramsey predicates.
The earlier implication-only API remains unchanged. -/
def IsEllentuckCharacterization
    {S : ApproximationSystem.{u, v}} : Prop :=
  (∀ target : Set S.Point,
    IsRamseyOnBasicNeighborhoods (S := S) target ↔
      @BaireMeasurableSet S.Point S.ellentuckTopology target) ∧
  (∀ target : Set S.Point,
    IsRamseyNullOnBasicNeighborhoods (S := S) target ↔
      @IsMeagre S.Point S.ellentuckTopology target)

/-- The full characterization follows from the usual textbook conclusion. -/
theorem isEllentuckCharacterization_of_textbook
    {S : ApproximationSystem.{u, v}}
    (h : IsTopologicalRamseySpaceTextbook (S := S)) :
    IsEllentuckCharacterization (S := S) :=
  ⟨fun target => ⟨baireMeasurableSet_ellentuck_of_isRamseyOnBasicNeighborhoods,
      h.1 target⟩,
    fun target => ⟨isMeagre_ellentuck_of_isRamseyNullOnBasicNeighborhoods,
      h.2 target⟩⟩

/-- In a topological Ramsey space, even the nowhere-dense sets coincide
with the Ramsey-null sets. -/
theorem isRamseyNullOnBasicNeighborhoods_iff_isNowhereDense_ellentuck
    {S : ApproximationSystem.{u, v}}
    (h : IsTopologicalRamseySpaceTextbook (S := S)) (target : Set S.Point) :
    IsRamseyNullOnBasicNeighborhoods (S := S) target ↔
      @IsNowhereDense S.Point S.ellentuckTopology target := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  exact ⟨isNowhereDense_ellentuck_of_isRamseyNullOnBasicNeighborhoods,
    fun hnd => h.2 target hnd.isMeagre⟩

end RamseySpace
