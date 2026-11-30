# Finiteness of planar Coulomb equilibria for charges of either sign

Paper: *Finiteness of planar Coulomb equilibria for charges of either sign* ([doi:10.5281/zenodo.24700004](https://doi.org/10.5281/zenodo.24700004)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proof that the Coulomb field of a nonempty finite set of distinct planar sites with nonzero real strengths of either sign has finitely many zeros off the sites, and that with at least two sites it agrees with any prescribed real affine field at only finitely many nonsource points.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. To replay the proofs in the Lean kernel after the build, run `lake env leanchecker -v Planar`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

The plane is modelled as `ℂ` with its real norm and real gradient. Declarations are in the namespace `Smale6.FixedSources` except `Smale6.ValuationExtension.extend_with_pole`. The namespace `Smale6` is shared with the companion formalisation of generic finiteness for planar central configurations (Smale's sixth problem for generic masses), [generic-planar-central-configurations](https://github.com/xttglobal/generic-planar-central-configurations), whose inverse-distance valuation method this proof applies to fixed sources; this repository does not depend on it.

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 (affine background), equation (1) | `finite_affine_equilibria` | `Planar/Applications.lean` |
| Corollary 2 (planar Coulomb field) | `finite_planar_zero_field` | `Planar/FixedSources.lean` |
| Sharpness of n ≥ 2 in Theorem 1: one unit charge gives E(p) = p on the unit circle (§1) | `unit_charge_identity_iff` | `Planar/Applications.lean` |
| Corollary 3 (Newtonian masses in a quadratic potential), potential (2) | `finite_newtonian_critical_points`, `newtonianPotential` | `Planar/Applications.lean` |
| Corollary 3, critical points as solutions of E(p) = p | `finite_newtonian_equilibria` | `Planar/Applications.lean` |
| ∇F(p) = p − E(p) (§1), with zero masses discarded | `gradient_newtonianPotential`, `gradient_newtonian_nonnegative` | `Planar/Applications.lean` |
| Theorem 4 (signed complex equilibria), system (3)–(4) | `finite_signed_equilibria`, `Equilibrium` | `Planar/FixedSources.lean` |
| Proof of Theorem 4: each inverse distance has finite range | `finite_inverse` | `Planar/FixedSources.lean` |
| Proof of Theorem 4: a valuation giving the inverse distance a pole | `Smale6.ValuationExtension.extend_with_pole` | `Planar/Pole.lean` |
| Proof of Theorem 1 (§3): reduction to Theorem 4 for a real-affine field | `finite_planar_field` | `Planar/FixedSources.lean` |

The written proof of Theorem 4 argues through the function field of an irreducible component. The Lean proof of `finite_inverse` reaches the same finite-range conclusion through a residue field of the ring of functions on the solution set.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
