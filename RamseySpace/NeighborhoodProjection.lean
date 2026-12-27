import Mathlib.Topology.Baire.BaireMeasurable

/-! # Projection of basic Ramsey neighbourhoods

This functional lemma is independent of trees and does not recreate
Todorčević's approximation system. It isolates the only additional
argument needed after a continuous open projection is shown to send and
lift basic neighbourhoods exactly.  This independent result applies to any neighborhood families, including
level-indexed approximation systems. Geometric realization of the
hypotheses is a separate obligation in each application.
-/

namespace RamseySpace

universe u v w z

/-- The two Ramsey conclusions for a family of neighbourhoods. -/
def RamseyConclusions {α : Type u} {ι : Type v} [TopologicalSpace α]
    (N : ι → α → Set α) : Prop :=
  (∀ X : Set α, BaireMeasurableSet X → ∀ a B, (N a B).Nonempty →
    ∃ C ∈ N a B, N a C ⊆ X ∨ Disjoint (N a C) X) ∧
  (∀ X : Set α, IsMeagre X → ∀ a B, (N a B).Nonempty →
    ∃ C ∈ N a B, Disjoint (N a C) X)

/-- Transfer along a continuous open map with exact images and lifts of
basic neighbourhoods. The point returned by the Ramsey refinement must
belong to the refined neighbourhood itself, as it does for `[a,B]`.
No A.1--A.4 are assumed at this level. -/
theorem projection_transfer {α : Type u} {β : Type v} {ι : Type w} {κ : Type z}
    [TopologicalSpace α] [TopologicalSpace β]
    (N : ι → α → Set α) (M : κ → β → Set β)
    (π : α → β) (p : ι → κ) (hc : Continuous π) (ho : IsOpenMap π)
    (hself : ∀ a B C, C ∈ N a B → C ∈ N a C)
    (him : ∀ a B, (N a B).Nonempty → π '' N a B = M (p a) (π B))
    (hlift : ∀ b D, (M b D).Nonempty →
      ∃ a B, p a = b ∧ π B = D ∧ (N a B).Nonempty)
    (hR : RamseyConclusions N) : RamseyConclusions M := by
  constructor
  · intro X hX b D hD
    obtain ⟨a, B, ha, hB, hne⟩ := hlift b D hD
    obtain ⟨C, hC, hhom⟩ := hR.1 _ (hX.preimage hc ho) a B hne
    have hCD : π C ∈ M b D := by
      rw [← ha, ← hB, ← him a B hne]
      exact ⟨C, hC, rfl⟩
    refine ⟨π C, hCD, ?_⟩
    rw [← ha, ← him a C ⟨C, hself a B C hC⟩]
    rcases hhom with hs | hd
    · left
      rintro x ⟨y, hy, rfl⟩
      exact hs hy
    · right
      rw [Set.disjoint_left] at hd ⊢
      rintro x ⟨y, hy, rfl⟩ hx
      exact hd hy hx
  · intro X hX b D hD
    obtain ⟨a, B, ha, hB, hne⟩ := hlift b D hD
    obtain ⟨C, hC, hd⟩ := hR.2 _ (hX.preimage_of_isOpenMap hc ho) a B hne
    have hCD : π C ∈ M b D := by
      rw [← ha, ← hB, ← him a B hne]
      exact ⟨C, hC, rfl⟩
    refine ⟨π C, hCD, ?_⟩
    rw [← ha, ← him a C ⟨C, hself a B C hC⟩]
    rw [Set.disjoint_left] at hd ⊢
    rintro x ⟨y, hy, rfl⟩ hx
    exact hd hy hx

end RamseySpace
