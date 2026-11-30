/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Planar.FixedSources
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NthRewrite

namespace Smale6.FixedSources

open scoped BigOperators
open InnerProductSpace

/-- Theorem 1 of the paper: for at least two distinct sites with nonzero real strengths,
the Coulomb field equals a prescribed real-affine field `L z + c` at only finitely many
nonsource points. -/
theorem finite_affine_equilibria {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℂ)
    (hq : Function.Injective q) (m : Fin n → ℝ) (hm : ∀ i, m i ≠ 0)
    (L : ℂ →ₗ[ℝ] ℂ) (c : ℂ) :
    {z : ℂ | (∀ i, z ≠ q i) ∧
      ∑ i, (m i : ℂ) * (z - q i) / (‖z - q i‖ ^ 3 : ℝ) = L z + c}.Finite := by
  let a := (L 1 - Complex.I * L Complex.I) / 2
  let b := (L 1 + Complex.I * L Complex.I) / 2
  have repr (z : ℂ) : L z = a * z + b * star z := by
    have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      simp [Complex.real_smul]
    calc
      L z = z.re • L 1 + z.im • L Complex.I := by rw [← map_smul, ← map_smul, ← map_add, h]
      _ = a * z + b * star z := by
        dsimp [a, b]
        nth_rw 3 [← Complex.re_add_im z]
        rw [show (starRingEnd ℂ) z = (z.re : ℂ) - z.im * Complex.I by
          apply Complex.ext <;> simp]
        linear_combination ((z.im : ℂ) * L Complex.I) * (Complex.I_sq)
  simpa [repr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using
    finite_planar_field hn q hq m hm ![a, b, c]

/-- The potential (2) of the paper, `‖z‖ ^ 2 / 2 + Σ m_i / ‖z - q_i‖`, normalized as in
Problem 1 of Arustamyan, Cox, Lundberg, Perry and Rosen. -/
noncomputable def newtonianPotential {ι : Type*} [Fintype ι] (q : ι → ℂ) (m : ι → ℝ)
    (z : ℂ) : ℝ := ‖z‖ ^ 2 / 2 + ∑ i, m i / ‖z - q i‖

private theorem inverseDistance_derivative (p z : ℂ) (m : ℝ) (h : z ≠ p) :
    HasFDerivAt (fun x : ℂ ↦ m / ‖x - p‖)
      ((-(m / ‖z - p‖ ^ 3)) • innerSL ℝ (z - p)) z := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs := ((hasFDerivAt_id z).sub_const p).norm_sq
  have hr := hs.sqrt (pow_ne_zero 2 hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at hr
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt z hr).const_smul m
  convert! hi using 1
  ext x
  simp [innerSL_apply_apply]
  field_simp [hn]

/-- The real gradient of the normalized potential, away from its sources. -/
theorem gradient_newtonianPotential {ι : Type*} [Fintype ι] (q : ι → ℂ) (m : ι → ℝ)
    (z : ℂ) (hz : ∀ i, z ≠ q i) :
    gradient (newtonianPotential q m) z =
      z - ∑ i, (m i : ℂ) * (z - q i) / (‖z - q i‖ ^ 3 : ℝ) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_smul (1 / 2 : ℝ)
  have ht := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ inverseDistance_derivative (q i) z (m i) (hz i))
  convert! hq.add ht using 1
  · ext x
    simp [newtonianPotential, div_eq_mul_inv, mul_comm]
  · ext x
    have hterm (i : ι) : (m i : ℂ) * (z - q i) / (‖z - q i‖ ^ 3 : ℝ) =
        (m i / ‖z - q i‖ ^ 3) • (z - q i) := by
      simp [Complex.real_smul, div_eq_mul_inv, mul_right_comm]
    rw [toDual_apply_apply, inner_sub_left, sum_inner]
    simp_rw [hterm, real_inner_smul_left]
    simp only [add_apply, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, neg_mul, Finset.sum_neg_distrib]
    ring

/-- Retain precisely the labels at which a nonnegative mass is positive. -/
abbrev PositiveSites {n : ℕ} (m : Fin n → ℝ) := {i : Fin n // 0 < m i}

private theorem sum_positive_sites {n : ℕ} {G : Type*} [AddCommMonoid G]
    (m : Fin n → ℝ) (hm : ∀ i, 0 ≤ m i) (f : Fin n → G) (hf : ∀ i, m i = 0 → f i = 0) :
    ∑ i : PositiveSites m, f i = ∑ i, f i := by
  have hz (i : {i : Fin n // ¬0 < m i}) : f i = 0 :=
    hf i (le_antisymm (le_of_not_gt i.property) (hm i))
  simpa only [hz, Finset.sum_const_zero, add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < m i) f

/-- The gradient on the complement of the positive support, including any zero-mass labels. -/
theorem gradient_newtonian_nonnegative {n : ℕ} (q : Fin n → ℂ) (m : Fin n → ℝ)
    (hm : ∀ i, 0 ≤ m i) (z : ℂ) (hz : ∀ i : PositiveSites m, z ≠ q i) :
    gradient (newtonianPotential q m) z =
      z - ∑ i, (m i : ℂ) * (z - q i) / (‖z - q i‖ ^ 3 : ℝ) := by
  have agree : newtonianPotential q m =
      newtonianPotential (fun i : PositiveSites m ↦ q i) (fun i ↦ m i) := by
    funext x
    unfold newtonianPotential
    apply congrArg (fun t : ℝ ↦ ‖x‖ ^ 2 / 2 + t)
    exact (sum_positive_sites m hm _ (fun i hi ↦ by simp [hi])).symm
  rw [agree, gradient_newtonianPotential _ _ _ hz]
  apply congrArg (z - ·)
  exact sum_positive_sites m hm (fun i ↦ (m i : ℂ) * (z - q i) / (‖z - q i‖ ^ 3 : ℝ))
    (fun i hi ↦ by simp [hi])

/-- The mass-weighted force equation with the identity background. -/
theorem finite_newtonian_equilibria {n : ℕ} (q : Fin n → ℂ) (m : Fin n → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hn : 2 ≤ Fintype.card (PositiveSites m))
    (hq : Function.Injective (fun i : PositiveSites m ↦ q i)) :
    {z : ℂ | (∀ i : PositiveSites m, z ≠ q i) ∧
      ∑ i, (m i : ℂ) * (z - q i) / (‖z - q i‖ ^ 3 : ℝ) = z}.Finite := by
  classical
  let e := (Fintype.equivFin (PositiveSites m)).symm
  have ht := finite_planar_field hn (fun k ↦ q (e k)) (hq.comp e.injective)
    (fun k ↦ m (e k)) (fun k ↦ (e k).property.ne') ![1, 0, 0]
  apply ht.subset
  rintro z ⟨hz, heq⟩
  refine ⟨fun k ↦ hz (e k), ?_⟩
  let f (i : Fin n) := (m i : ℂ) * (z - q i) / (‖z - q i‖ ^ 3 : ℝ)
  calc
    ∑ k, f (e k) = ∑ i : PositiveSites m, f i := e.sum_comp (fun i ↦ f i)
    _ = ∑ i, f i := sum_positive_sites m hm f (fun i hi ↦ by simp [f, hi])
    _ = _ := by simpa [f] using heq

/-- Corollary 3 of the paper: the normalized Newtonian potential has finitely many critical
points off its sites, for nonnegative masses with at least two distinct positive-mass sites. -/
theorem finite_newtonian_critical_points {n : ℕ} (q : Fin n → ℂ) (m : Fin n → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hn : 2 ≤ Fintype.card (PositiveSites m))
    (hq : Function.Injective (fun i : PositiveSites m ↦ q i)) :
    {z : ℂ | (∀ i : PositiveSites m, z ≠ q i) ∧
      gradient (newtonianPotential q m) z = 0}.Finite := by
  apply (finite_newtonian_equilibria q m hm hn hq).subset
  rintro z ⟨hz, h⟩
  rw [gradient_newtonian_nonnegative q m hm z hz, sub_eq_zero] at h
  exact ⟨hz, h.symm⟩

/-- The one-site obstruction for the identity background. -/
theorem unit_charge_identity_iff (z : ℂ) (hz : z ≠ 0) :
    z / (‖z‖ ^ 3 : ℝ) = z ↔ ‖z‖ = 1 := by
  constructor
  · intro h
    have hn := norm_ne_zero_iff.mpr hz
    have he := (div_eq_iff (Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 hn))).mp h
    have hc : (1 : ℂ) = ((‖z‖ ^ 3 : ℝ) : ℂ) := mul_left_cancel₀ hz (by simpa using he)
    have hr : (1 : ℝ) = ‖z‖ ^ 3 := Complex.ofReal_injective (by simpa using hc)
    have hf : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = 0 := by nlinarith only [hr]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))
  · intro h
    simp [h]

end Smale6.FixedSources
