import RamseySpace.TopologicalRamsey
import RamseySpace.NeighborhoodProjection

/-! # Projection of topological Ramsey spaces

The full-extension-scheme proof uses this transfer after showing the exact
image of each nonempty basic neighbourhood and lifting every target basic
neighbourhood.  This file proves the abstract transfer, not the concrete
lifting property of boring schemes.  It is independent of tree geometry.
-/

namespace RamseySpace


universe u v u' v'

/-- A level-preserving projection with exact basic-neighbourhood images.
The cover condition concerns nonempty target neighbourhoods, not just
surjectivity on individual points. -/
structure NeighborhoodProjection (S : ApproximationSystem.{u,v})
    (T : ApproximationSystem.{u',v'}) where
  point : S.Point → T.Point
  approx : ∀ n, S.Approx n → T.Approx n
  commutes : ∀ n X, approx n (S.approx n X) = T.approx n (point X)
  image_eq : ∀ {n} (a : S.Approx n) (B : S.Point),
    (S.neighborhood a B).Nonempty →
      point '' S.neighborhood a B = T.neighborhood (approx n a) (point B)
  cover : ∀ {n} (a : T.Approx n) (B : T.Point),
    (T.neighborhood a B).Nonempty →
      ∃ (b : S.Approx n) (C : S.Point), approx n b = a ∧ point C = B ∧
        (S.neighborhood b C).Nonempty

namespace NeighborhoodProjection

variable {S : ApproximationSystem.{u,v}} {T : ApproximationSystem.{u',v'}}
    (P : NeighborhoodProjection S T)

/-- Exact images of basic neighbourhoods imply openness. -/
theorem isOpenMap : @IsOpenMap S.Point T.Point S.ellentuckTopology T.ellentuckTopology P.point := by
  intro U hU
  rw [T.isOpen_ellentuck_iff]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨n, a, B, hyB, hsub⟩ := (S.isOpen_ellentuck_iff U).1 hU hy
  have him := P.image_eq a B ⟨y, hyB⟩
  refine ⟨n, P.approx n a, P.point B, ?_, ?_⟩
  · rw [← him]; exact ⟨y, hyB, rfl⟩
  · rw [← him]; exact Set.image_mono hsub

/-- Exact images and commuting approximations imply continuity. -/
theorem continuous : @Continuous S.Point T.Point S.ellentuckTopology T.ellentuckTopology P.point := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace T.Point := T.ellentuckTopology
  rw [continuous_def]
  intro U hU
  rw [S.isOpen_ellentuck_iff]
  intro y hy
  obtain ⟨n, a, B, hyB, hsub⟩ := (T.isOpen_ellentuck_iff U).1 hU hy
  let b := S.approx n y
  have hyy : y ∈ S.neighborhood b y := ⟨S.le_refl y, rfl⟩
  refine ⟨n, b, y, hyy, ?_⟩
  intro z hz
  apply hsub
  have hm : P.point z ∈ P.point '' S.neighborhood b y := ⟨z, hz, rfl⟩
  rw [P.image_eq b y ⟨y, hyy⟩, P.commutes n y, hyB.2] at hm
  exact T.neighborhood_mono hyB.1 hm

/-- Surjectivity follows from lifting nonempty neighbourhoods. -/
theorem surjective : Function.Surjective P.point := by
  intro B
  obtain ⟨b, C, _, hC, _⟩ := P.cover (T.approx 0 B) B
    ⟨B, T.le_refl B, rfl⟩
  exact ⟨C, hC⟩

/-- The generic topological projection transfer is provided by the checked
`NeighborhoodProjection`. The concrete geometry of an application must
provide the exact image and covering properties. -/
theorem topologicalRamseySpace (P : NeighborhoodProjection S T)
    (h : IsTopologicalRamseySpaceTextbook (S := S)) :
    IsTopologicalRamseySpaceTextbook (S := T) := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace T.Point := T.ellentuckTopology
  let N := fun (a : S.FiniteApprox) B => S.neighborhood a.2 B
  let M := fun (a : T.FiniteApprox) B => T.neighborhood a.2 B
  let p := fun (a : S.FiniteApprox) => (⟨a.1, P.approx a.1 a.2⟩ : T.FiniteApprox)
  have hR : RamseyConclusions N := by
    constructor
    · intro X hX a B hne; exact h.1 X hX a.2 B hne
    · intro X hX a B hne; exact h.2 X hX a.2 B hne
  have him : ∀ a B, (N a B).Nonempty → P.point '' N a B = M (p a) (P.point B) :=
    fun a B hn => P.image_eq a.2 B hn
  have hlift : ∀ b D, (M b D).Nonempty →
      ∃ a B, p a = b ∧ P.point B = D ∧ (N a B).Nonempty := by
    rintro ⟨n, b⟩ D hne
    obtain ⟨a, B, ha, hB, hn⟩ := P.cover b D hne
    refine ⟨⟨n, a⟩, B, ?_, hB, hn⟩
    change (⟨n, P.approx n a⟩ : T.FiniteApprox) = ⟨n, b⟩
    rw [ha]
  have ht := projection_transfer N M P.point p P.continuous P.isOpenMap
    (fun a B C hC => ⟨S.le_refl C, hC.2⟩) him hlift hR
  constructor
  · intro X hX n a B hne; exact ht.1 X hX ⟨n, a⟩ B hne
  · intro X hX n a B hne; exact ht.2 X hX ⟨n, a⟩ B hne

end NeighborhoodProjection
end RamseySpace
