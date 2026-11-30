/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Basic

namespace Smale6.ValuationExtension


open scoped BigOperators

/-- A valuation subring `V` of `F` extends to a valuation subring `W` of `K` in which
the transcendental element `y` has larger value than every element of `F`, while an
element of `F` has value less than one for `W` exactly when it does for `V`. -/
theorem extend_with_pole {F K : Type*} [Field F] [Field K] [Algebra F K]
    (V : ValuationSubring F) {y : K} (hy : Transcendental F y) :
    ∃ W : ValuationSubring K,
      (∀ c : F, W.valuation (algebraMap F K c) < 1 ↔ V.valuation c < 1) ∧
      (∀ c : F, W.valuation (algebraMap F K c) < W.valuation y) := by
  classical
  let A := V.toSubring.comap (Polynomial.evalRingHom (0 : F))
  let ev : Polynomial F →+* K := (Polynomial.aeval y⁻¹).toRingHom
  have hyi : Transcendental F y⁻¹ := fun h ↦ hy (IsAlgebraic.inv_iff.mp h)
  let e := A.equivMapOfInjective ev (transcendental_iff_injective.mp hyi)
  let constant : A →+* V.toSubring :=
    ((Polynomial.evalRingHom (0 : F)).comp A.subtype).codRestrict _ (fun a ↦ a.property)
  let P := (IsLocalRing.maximalIdeal V).comap (constant.comp e.symm.toRingHom)
  obtain ⟨W, hle, hlt⟩ := P.image_subset_nonunits_valuationSubring
    (show P ≠ ⊤ from Ideal.IsPrime.ne_top inferInstance)
  have small (a : A) (ha : constant a ∈ IsLocalRing.maximalIdeal V) :
      W.valuation (ev a.val) < 1 := by
    apply W.mem_nonunits_iff.mp
    apply hlt
    refine ⟨e a, ?_, rfl⟩
    change constant (e.symm (e a)) ∈ IsLocalRing.maximalIdeal V
    simpa using ha
  have bounded (c : F) (hc : c ∈ V) : W.valuation (algebraMap F K c) ≤ 1 := by
    apply (W.valuation_le_one_iff _).2
    apply hle
    exact ⟨Polynomial.C c, by simpa [A], by simp [ev]⟩
  refine ⟨W, fun c ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun c ↦ ?_⟩
  · by_contra! hc
    have hn : c ≠ 0 := fun he ↦ by simp [he] at hc
    have hin : c⁻¹ ∈ V := (V.valuation_le_one_iff _).mp (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hc)
    have hh := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h (bounded _ hin)
      zero_le (by simp)
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hn, map_one, map_one, one_mul] at hh
    exact hh.false
  · let a : A := ⟨Polynomial.C c, by simpa [A] using (V.valuation_le_one_iff _).mp h.le⟩
    have ha : constant a ∈ IsLocalRing.maximalIdeal V :=
      (V.valuation_lt_one_iff _).mpr (by simpa [constant, a] using h)
    simpa [ev, a] using small a ha
  · let a : A := ⟨Polynomial.C c * Polynomial.X, by simp [A]⟩
    have ha : constant a = 0 := by ext; simp [a, constant]
    have h := small a (ha ▸ Ideal.zero_mem _)
    have h0 : y ≠ 0 := fun he ↦ hy (he ▸ isAlgebraic_zero)
    have hpos := zero_lt_iff.mpr (W.valuation.ne_zero_iff.mpr h0)
    simpa [ev, a, ← div_eq_mul_inv, div_lt_iff₀ hpos] using h

end Smale6.ValuationExtension
