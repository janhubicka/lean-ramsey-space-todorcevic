import RamseySpace.ApproximationProjection

#print axioms RamseySpace.NeighborhoodProjection.isOpenMap
#print axioms RamseySpace.NeighborhoodProjection.continuous
#print axioms RamseySpace.NeighborhoodProjection.surjective
#print axioms RamseySpace.NeighborhoodProjection.topologicalRamseySpace

namespace RamseySpace

/-- The identity projection is a concrete API smoke test. -/
def testIdentityProjection (S : ApproximationSystem) : NeighborhoodProjection S S where
  point := id
  approx := fun _ a => a
  commutes := by intro n X; rfl
  image_eq := by intro n a B h; simp
  cover := by intro n a B h; exact ⟨a, B, rfl, rfl, h⟩

example (S : ApproximationSystem) (h : IsTopologicalRamseySpaceTextbook (S := S)) :
    IsTopologicalRamseySpaceTextbook (S := S) :=
  (testIdentityProjection S).topologicalRamseySpace h

end RamseySpace
