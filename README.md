# lean-ramsey-space-todorcevic

Lean 4 formalization of the two main abstract Ramsey-space theorems from
Todorčević's *Introduction to Ramsey Spaces*:

- the **Abstract Ramsey Theorem** for two-sorted systems
  `(R, S, ≤, ≤⁰, r, s)` satisfying the six-axiom interface
  (book A.1--A.4);
- the **Abstract Ellentuck Theorem** for a closed one-sorted
  approximation space satisfying A.1--A.4, with closedness stated in the
  book's Tychonoff-product form.

The repository also proves in Lean that the Abstract Ellentuck theorem is the
diagonal specialization of the Abstract Ramsey theorem, and independently
validates the framework on the classical Ellentuck space `[ℕ]^ω`.

The general development is application-independent. Three existing downstream integrations—`lean-successors`, `lean-milliken`,
and `lean-dualtree`—serve as regression tests. Future projects can depend on
this repository and prove the abstract axioms for their own Ramsey spaces.

## Install and verify

The repository pins Lean 4.35.0-rc3, Mathlib and all of Mathlib's transitive
dependencies. From a clean checkout, using the toolchain selected by
`lean-toolchain`:

```sh
lake exe cache get
bash scripts/audit_all_axioms_local.sh
```

For a downstream Lake package, pin this repository by an immutable commit
SHA, not a moving branch. Use `import RamseySpace` for the whole library,
or import one of the specific modules below. Do not use `lake update` when
reproducing a recorded release.

## Main theorem entry points

- `RamseySpace.TwoSorted.abstractRamsey_textbook` — full Chapter 4 conclusion with Tychonoff closedness
- `RamseySpace.TwoSorted.abstractRamsey`
- `RamseySpace.TwoSorted.abstractRamsey_iff`
- `RamseySpace.abstractEllentuck_textbook` — literal Theorem 5.4 statement
- `RamseySpace.abstractEllentuck` — equivalent depth-form implementation
- `RamseySpace.abstractEllentuck_characterization` — Ramsey iff Ellentuck Baire; Ramsey null iff Ellentuck meagre
- `RamseySpace.isEllentuckCharacterization_of_textbook` — upgrade any established textbook topological Ramsey-space result
- `RamseySpace.isRamseyNullOnBasicNeighborhoods_iff_isNowhereDense_ellentuck` — Ramsey null iff nowhere dense
- `RamseySpace.baireMeasurableSet_ellentuck_of_isRamseyOnBasicNeighborhoods`, `RamseySpace.isNowhereDense_ellentuck_of_isRamseyNullOnBasicNeighborhoods` — elementary converses, no A.2–A.4 or closedness
- `RamseySpace.TwoSorted.abstractEllentuck_textbook_via_abstractRamsey`
- `RamseySpace.TwoSorted.abstractEllentuck_via_abstractRamsey`
- `RamseySpace.Examples.Ellentuck.classicalEllentuck`
- `RamseySpace.fusionComplete_of_closed_of_realizesOrder` — minimal shared fusion theorem; only order recovery and code closedness, no finite-cone or pigeonhole hypotheses


## Published Chapter 5 interface

The source-facing one-sorted API follows Chapter 5 of Todorčević, with the following explicitly documented representation choices:

- A.1 is represented by `ApproximationSystem`; levels of finite
  approximations are indexed in the type, so the "equal approximations have
  equal length" part of A.1(3) is enforced by typing.
- A.2 is `Finitization`. The book uses non-strict initial segments in
  A.2(3) (pp. 93–94); the interface matches it.
  `Finitization.ofProperPrefix` accepts a stronger sufficient criterion,
  and `Finitization.HasProperPrefixA2` records it independently.
- A.3(1) and A.4 are stored directly.  The internal A.3(2) field omits only
  the redundant printed conclusion `[a,A'] ≠ ∅`; A.3(1) derives it.
  `amalgamation_refine_published` restores the exact printed statement.
- `AbstractRamseySpace.ofPublishedAxioms` is the literal constructor.
  The derived lemma `amalgamation_refine_onBasicMember` covers the useful
  special case where the intermediate reduction itself lies in `[a,B]`;
  this is not mistaken for the printed A.3(2).
- `abstractEllentuck_textbook` states Theorem 5.4 using the book's
  literal closedness hypothesis: the approximation-code image is closed in
  the Tychonoff product of discrete approximation levels, together with the
  book's basic-neighborhood definitions of Ramsey and Ramsey null.
  `isTychonoffClosed_iff_isClosedApproximationImage` proves this equivalent
  to the finite-prefix criterion used internally by fusion. The older
  `abstractEllentuck` endpoint keeps that implementation-friendly form.

See `docs/published-ellentuck-audit.md` for the line-by-line Chapter 5 audit.
The corresponding Chapter 4 audit is
`docs/published-abstract-ramsey-audit.md`; in particular, the two-sorted
finitization interface also works without the reflexivity and transitivity
assumptions of the book's A.2.

## Reference

Stevo Todorčević, *Introduction to Ramsey Spaces*, Annals of Mathematics
Studies 174, Princeton University Press, 2010.  The two-sorted abstract Ramsey
theory is developed in Chapter 4 and the topological / Ellentuck theory in
Chapter 5.

## Generic finite-colour corollaries

Import `RamseySpace.FiniteColouring` (or `RamseySpace`) for theorem statements
valid in **any** topological Ramsey space. This is the canonical home of
`RamseySpace.finiteBaireColouring`,
`RamseySpace.finiteApproximationColouring`, and
`RamseySpace.ApproximationSystem.isOpen_approxColourFibre`.
The former application-local implementation in `lean-milliken` is retired.

For mathematical proofs, a published-statement index, auxiliary lemmas and
adversarial-audit records, see [the researcher wiki source](docs/wiki/README.md)
and the live [GitHub Wiki](https://github.com/janhubicka/lean-ramsey-space-todorcevic/wiki).

### Projection of Ramsey neighbourhoods

`RamseySpace.NeighborhoodProjection` provides the abstract Baire/Ramsey
transfer for continuous open maps with exact images and lifts of basic
neighborhoods. It is independent of tree geometry; applications must prove
those image and lifting hypotheses for their own approximation spaces.
`RamseySpace.ApproximationProjection` adds a level-indexed approximation-
system interface, proves that its projection is continuous, open and
surjective, and transfers the textbook topological Ramsey conclusions.
Both modules can be imported directly or through `RamseySpace`; existing APIs are unchanged.

See [release audit](docs/release-audit.md) for proof assurance and remaining release checks.

## Licence

The project-owned Lean formalisation and software scripts are licensed under [Apache-2.0](LICENSE). Third-party material retains its existing notices and licence terms.
