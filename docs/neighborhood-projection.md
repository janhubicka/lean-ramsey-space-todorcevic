# Projection of Ramsey neighborhoods

`RamseySpace.NeighborhoodProjection` isolates the transfer used when a
space of richer objects projects onto a space of simpler ones. It assumes
continuous openness, exact images of nonempty basic neighborhoods, the
ability to lift each nonempty target neighborhood with the same finite
approximation, and that each refinement belongs to its own neighborhood.
The theorem transfers both the Baire-to-Ramsey and meagre-to-Ramsey-null
conclusions. Surjectivity follows from the lifting condition when target
neighborhoods cover the space, but is not separately assumed.

This is independent of A.1--A.4, trees, and the coding of finite
approximations. The hypotheses are deliberately explicit: an application
must establish continuity and openness, plus exact images and lifts.
In particular this theorem does not prove that the projection from boring
full extension schemes to boring strong product subtrees has those
properties. Mathlib supplies the preservation of Baire and meagre sets
under preimages of continuous open maps.

The module was locally compiled with Lean 4.35.0-rc3 and the Mathlib
revision pinned in `lakefile.toml`. The direct axiom report for
`RamseyConclusions` and `projection_transfer` accepts only `propext`,
`Classical.choice`, and `Quot.sound`.

## Approximation-system interface

`RamseySpace.ApproximationProjection` builds on this general theorem. A
`NeighborhoodProjection S T` consists of a point map and a level-preserving
map of approximations that commute, send each nonempty basic neighborhood
onto the corresponding target neighborhood, and lift each nonempty target
neighborhood with its center and approximation. The module proves
`isOpenMap`, `continuous`, `surjective`, and `topologicalRamseySpace`.
The latter derives the exact textbook Ramsey-space conclusion on `T` from
the one on `S`; it does not assert A.2--A.4 or closedness for `T`.

The module and its identity-projection example passed Lean locally against
the specified dependency versions. The four named results were audited for
transitive axioms; only `propext`, `Classical.choice`, and `Quot.sound`
occur. Concrete boring-tree geometry remains a separate proof obligation.
