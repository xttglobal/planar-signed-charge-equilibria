# Verification record

Checked on 30 November 2026 from a clean checkout of this repository (no project build cache), with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `4edc416c14d5f49bb1542b1eec3807a2205dd6a81bb9a3fe82bbe9dedc9e0f60`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (2941 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 11 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'Smale6.ValuationExtension.extend_with_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.finite_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.finite_signed_equilibria' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.finite_planar_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.finite_affine_equilibria' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.finite_planar_zero_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.gradient_newtonianPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.gradient_newtonian_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.finite_newtonian_equilibria' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.finite_newtonian_critical_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'Smale6.FixedSources.unit_charge_identity_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v Planar` replayed all 4 project modules in the Lean kernel, exit code 0.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.
