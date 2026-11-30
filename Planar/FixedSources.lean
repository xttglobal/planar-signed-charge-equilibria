/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Planar.Pole
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Smale6.FixedSources

open scoped BigOperators

/-- A signed inverse-distance equilibrium in the two isotropic coordinates.
Each force row has its own affine background field. -/
structure Equilibrium {n : ℕ} (u v m : Fin n → ℂ) (A B : Fin 3 → ℂ) where
  z : ℂ
  w : ℂ
  d : Fin n → ℂ
  dist : ∀ i, (z-u i)*(w-v i)*d i^2 = 1
  rowZ : ∑ i, m i*(z-u i)*d i^3 = A 0*z + A 1*w + A 2
  rowW : ∑ i, m i*(w-v i)*d i^3 = B 0*w + B 1*z + B 2

private theorem finite_range_of_algebraic {S : Type} (x : S → ℂ)
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] (ψ : (S → ℂ) →ₐ[ℂ] K), IsAlgebraic ℂ (ψ x)) :
    (Set.range x).Finite := by
  classical
  by_contra hi
  let T := S → ℂ
  let φ : Polynomial ℂ →+* T := (Polynomial.aeval x).toRingHom
  have hφ : (⊥ : Ideal T).comap φ ≤ ⊥ := by
    intro p hp
    change φ p = 0 at hp
    by_contra hn
    apply hi
    apply p.roots.toFinset.finite_toSet.subset
    rintro _ ⟨s, rfl⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    have he := congrArg (Pi.evalAlgHom ℂ (fun _ : S ↦ ℂ) s) hp
    change (Pi.evalAlgHom ℂ (fun _ : S ↦ ℂ) s) (Polynomial.aeval x p) = 0 at he
    rwa [← Polynomial.aeval_algHom_apply] at he
  obtain ⟨P, _, hP, hres⟩ := Ideal.exists_ideal_comap_le_prime (f := φ) ⊥ ⊥ hφ
  letI := hP
  let ρ := algebraMap T P.ResidueField
  letI : Algebra ℂ P.ResidueField := (ρ.comp (algebraMap ℂ T)).toAlgebra
  letI : IsScalarTower ℂ T P.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  let ψ := IsScalarTower.toAlgHom ℂ T P.ResidueField
  obtain ⟨p, hp, he⟩ := h _ ψ
  apply hp
  apply hres
  apply (Ideal.algebraMap_residueField_eq_zero (I := P)).mp
  change ψ (Polynomial.aeval x p) = 0
  rwa [← Polynomial.aeval_algHom_apply]

private theorem close_source {n : ℕ} {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (u v m d : Fin n → K) (z w a b c : K)
    (hd : ∀ j, (z-u j)*(w-v j)*d j^2 = 1)
    (hrow : ∑ j, m j*(w-v j)*d j^3 = a*w+b*z+c)
    (i : Fin n) (hi : 1 < V (d i)) (hmax : ∀ j, V (d j) ≤ V (d i))
    (hclose : V (z-u i) < 1) (hgap : ∀ j, i ≠ j → V (u i - u j) = 1)
    (hm : ∀ j, V (m j) = 1) (hu : V (u i) ≤ 1) (hv : V (v i) ≤ 1)
    (ha : V a ≤ 1) (hb : V b ≤ 1) (hc : V c ≤ 1) : False := by
  classical
  let term := fun j ↦ m j*(w-v j)*d j^3
  have hprod (j) : term j * (z-u j) = m j * d j := by
    dsimp [term]
    linear_combination m j * d j * hd j
  have hmul (j) : V (term j) * V (z-u j) = V (d j) := by
    simpa only [map_mul, hm, one_mul] using congrArg V (hprod j)
  have hterm : V (d i) < V (term i) := by
    have hpos : 0 < V (term i) := by
      have h := (zero_lt_one.trans hi)
      rw [← hmul] at h
      exact pos_of_mul_pos_left h zero_le
    rw [← hmul]
    simpa using mul_lt_mul_of_pos_left hclose hpos
  have hout (j) (hij : i ≠ j) : V (term j) ≤ V (d i) := by
    have he : z-u j = (z-u i)+(u i-u j) := by abel
    have hu' : V (z-u j) = 1 := by
      rw [he, V.map_add_eq_of_lt_right (by simpa [hgap j hij] using hclose), hgap j hij]
    have hj := hmul j
    rw [hu', mul_one] at hj
    exact hj.trans_le (hmax j)
  have hs : V (∑ j, term j) = V (term i) := V.map_sum_eq_of_lt (Finset.mem_univ i)
    (fun j hj ↦ (hout j (Ne.symm (by simpa using (Finset.mem_sdiff.mp hj).2))).trans_lt hterm)
  have ht := hi.trans hterm
  have hz : V z < V (term i) := by
    calc
      V z = V ((z-u i)+u i) := by rw [sub_add_cancel]
      _ ≤ max (V (z-u i)) (V (u i)) := V.map_add _ _
      _ < _ := max_lt (hclose.trans ht) (hu.trans_lt ht)
  have hw' : V (w-v i) < V (term i) := by
    have hne : w - v i ≠ 0 := fun h ↦ by simpa [h] using hd i
    have hpow : 1 < V (d i)^3 := one_lt_pow₀ hi (by decide)
    simpa [term, hm] using (mul_lt_mul_of_pos_left hpow (zero_lt_iff.mpr (V.ne_zero_iff.mpr hne)))
  have hw : V w < V (term i) := by
    calc
      V w = V ((w-v i)+v i) := by rw [sub_add_cancel]
      _ ≤ max (V (w-v i)) (V (v i)) := V.map_add _ _
      _ < _ := max_lt hw' (hv.trans_lt ht)
  have hbg : V (a*w+b*z+c) < V (term i) := by
    apply V.map_add_lt _ (hc.trans_lt ht)
    apply V.map_add_lt
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le ha).trans_lt hw
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le hb).trans_lt hz
  change V (∑ j, m j*(w-v j)*d j^3) = V (term i) at hs
  rw [hrow] at hs
  exact hbg.ne hs

private theorem algebraic_distance {n : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    (u v m : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (hm : ∀ j, m j ≠ 0) (A B : Fin 3 → ℂ) (z w : K) (d : Fin n → K)
    (hd : ∀ j, (z-algebraMap ℂ K (u j))*(w-algebraMap ℂ K (v j))*d j^2 = 1)
    (hZ : ∑ j, algebraMap ℂ K (m j)*(z-algebraMap ℂ K (u j))*d j^3 =
      algebraMap ℂ K (A 0)*z+algebraMap ℂ K (A 1)*w+algebraMap ℂ K (A 2))
    (hW : ∑ j, algebraMap ℂ K (m j)*(w-algebraMap ℂ K (v j))*d j^3 =
      algebraMap ℂ K (B 0)*w+algebraMap ℂ K (B 1)*z+algebraMap ℂ K (B 2))
    (k : Fin n) : IsAlgebraic ℂ (d k) := by
  classical
  by_contra h
  let T : ValuationSubring ℂ := ⊤
  obtain ⟨W, hres, hp⟩ := ValuationExtension.extend_with_pole T h
  let V := W.valuation
  have triv (t : ℂ) (ht : t ≠ 0) : T.valuation t = 1 := by
    let x : T := ⟨t, trivial⟩
    apply (T.valuation_eq_one_iff x).mp
    exact isUnit_iff_exists_inv.mpr ⟨⟨t⁻¹, trivial⟩, Subtype.ext (mul_inv_cancel₀ ht)⟩
  have ge (t : ℂ) (ht : t ≠ 0) : 1 ≤ V (algebraMap ℂ K t) := by
    apply not_lt.mp
    simpa [triv t ht] using (hres t).mp
  have unit (t : ℂ) (ht : t ≠ 0) : V (algebraMap ℂ K t) = 1 := by
    apply le_antisymm _ (ge t ht)
    have hi := ge t⁻¹ (inv_ne_zero ht)
    rw [map_inv₀, map_inv₀] at hi
    exact (one_le_inv_iff₀.mp hi).2
  have bound (t : ℂ) : V (algebraMap ℂ K t) ≤ 1 := by
    rcases eq_or_ne t 0 with rfl | hn
    · simp
    · exact (unit t hn).le
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ V (d j))
    ⟨k, Finset.mem_univ _⟩
  have hmax (j) := hi j (Finset.mem_univ _)
  have hbig : 1 < V (d i) := (by simpa [V] using hp 1 : 1 < V (d k)).trans_le (hmax k)
  have gap (f : Fin n → ℂ) (hf : Function.Injective f) (j) (hne : i ≠ j) :
      V (algebraMap ℂ K (f i) - algebraMap ℂ K (f j)) = 1 := by
    rw [← map_sub, unit _ (sub_ne_zero.mpr (hf.ne hne))]
  by_cases hc : V (z - algebraMap ℂ K (u i)) < 1
  · exact close_source V _ _ _ d z w _ _ _ hd hW i hbig hmax hc (gap u hu)
      (fun j ↦ unit _ (hm j)) (bound _) (bound _) (bound _) (bound _) (bound _)
  have hc' : V (w - algebraMap ℂ K (v i)) < 1 := by
    by_contra! hge
    have eqv := congrArg V (hd i)
    simp only [map_mul, map_pow, map_one] at eqv
    have hle := one_le_mul_of_one_le_of_one_le (not_lt.mp hc) hge
    exact (one_lt_mul_of_le_of_lt hle (one_lt_pow₀ hbig (by decide : 2 ≠ 0))).ne' eqv
  exact close_source V _ _ _ d w z _ _ _ (fun j ↦ by simpa only [mul_comm (w-_) (z-_)] using hd j)
    hZ i hbig hmax hc' (gap v hv) (fun j ↦ unit _ (hm j))
    (bound _) (bound _) (bound _) (bound _) (bound _)

/-- Each signed inverse distance has finite range at fixed sources under
an arbitrary fixed affine force. -/
theorem finite_inverse {n : ℕ} (u v m : Fin n → ℂ) (hu : Function.Injective u)
    (hv : Function.Injective v) (hm : ∀ j, m j ≠ 0) (A B : Fin 3 → ℂ) (k : Fin n) :
    (Set.range (fun s : Equilibrium u v m A B ↦ s.d k)).Finite := by
  apply finite_range_of_algebraic
  intro K _ _ ψ
  let S := Equilibrium u v m A B
  let z : S → ℂ := fun s ↦ s.z
  let w : S → ℂ := fun s ↦ s.w
  let d (j : Fin n) : S → ℂ := fun s ↦ s.d j
  let C := algebraMap ℂ (S → ℂ)
  have hc (t : ℂ) : ψ (C t) = algebraMap ℂ K t := ψ.commutes t
  have dist (j) : (z-C (u j))*(w-C (v j))*d j^2 = 1 := funext (fun s ↦ s.dist j)
  have rz : ∑ j, C (m j)*(z-C (u j))*d j^3 = C (A 0)*z+C (A 1)*w+C (A 2) := by
    funext s
    simpa [S, C, z, w, d, Finset.sum_apply] using s.rowZ
  have rw' : ∑ j, C (m j)*(w-C (v j))*d j^3 = C (B 0)*w+C (B 1)*z+C (B 2) := by
    funext s
    simpa [S, C, z, w, d, Finset.sum_apply] using s.rowW
  apply algebraic_distance u v m hu hv hm A B (ψ z) (ψ w) (fun j ↦ ψ (d j)) _ _ _ k
  · intro j
    simpa only [map_mul, map_sub, map_pow, hc, map_one] using congrArg ψ (dist j)
  · simpa only [map_sum, map_mul, map_sub, map_pow, map_add, hc] using congrArg ψ rz
  · simpa only [map_sum, map_mul, map_sub, map_pow, map_add, hc] using congrArg ψ rw'

private theorem distance {n : ℕ} {u v m : Fin n → ℂ} {A B : Fin 3 → ℂ}
    (s : Equilibrium u v m A B) (j : Fin n) :
    (s.z-u j)*(s.w-v j) = (s.d j^2)⁻¹ := by
  have hn : s.d j ≠ 0 := fun h ↦ by simpa [h] using s.dist j
  field_simp [hn]
  exact s.dist j

/-- Theorem 4 of the paper: finiteness of the signed complex system, including all
inverse-distance lifts. -/
theorem finite_signed_equilibria {n : ℕ} (hn : 2 ≤ n) (u v m : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hm : ∀ j, m j ≠ 0) (A B : Fin 3 → ℂ) : Finite (Equilibrium u v m A B) := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let L := v a-v b
  have hL : L ≠ 0 := sub_ne_zero.mpr (hv.ne hab)
  let P (e f : ℂ) : Polynomial ℂ :=
    Polynomial.C L * Polynomial.X^2 +
    Polynomial.C (-L*(u a+u b)+e-f) * Polynomial.X +
    Polynomial.C (L*u a*u b-u b*e+u a*f)
  have hP (e f : ℂ) : P e f ≠ 0 := by
    intro he
    have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) he
    apply hL
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_X] using h
  let S := Equilibrium u v m A B
  let R (e f : ℂ) := ((P (e^2)⁻¹ (f^2)⁻¹).roots.toFinset : Set ℂ)
  have hz : (Set.range (fun s : S ↦ s.z)).Finite := by
    apply ((finite_inverse u v m hu hv hm A B a).biUnion (fun e _ ↦
      (finite_inverse u v m hu hv hm A B b).biUnion
        (fun f _ ↦ (show (R e f).Finite from Finset.finite_toSet _)))).subset
    rintro _ ⟨s, rfl⟩
    apply Set.mem_iUnion₂.mpr ⟨s.d a, ⟨s, rfl⟩, ?_⟩
    apply Set.mem_iUnion₂.mpr ⟨s.d b, ⟨s, rfl⟩, ?_⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hP _ _)).mpr
    change Polynomial.eval s.z _ = 0
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    dsimp [L]
    linear_combination -(s.z-u b) * distance s a + (s.z-u a) * distance s b
  letI : Finite (Set.range (fun s : S ↦ s.z)) := hz.to_subtype
  letI (i : Fin n) : Finite (Set.range (fun s : S ↦ s.d i)) :=
    (finite_inverse u v m hu hv hm A B i).to_subtype
  let code (s : S) : Set.range (fun s : S ↦ s.z) ×
      ((i : Fin n) → Set.range (fun s : S ↦ s.d i)) :=
    (⟨s.z, s, rfl⟩, fun i ↦ ⟨s.d i, s, rfl⟩)
  apply Finite.of_injective code
  intro s t h
  have hzt : s.z = t.z := congrArg (fun x ↦ x.1.val) h
  have hdt : s.d = t.d := funext (fun i ↦ congrArg (fun x ↦ (x.2 i).val) h)
  have he := distance s a
  rw [hzt, hdt, ← distance t a] at he
  have hne : t.z - u a ≠ 0 := fun ha ↦ by simpa [ha] using t.dist a
  have hwt : s.w = t.w := sub_left_injective (mul_left_cancel₀ hne he)
  cases s
  cases t
  simp_all

/-- For distinct fixed planar sites of arbitrary nonzero real strengths, their Coulomb
field equals any prescribed real-affine field at only finitely many nonsource points.
The zero background includes signed charges of total charge zero. -/
theorem finite_planar_field {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℂ) (hq : Function.Injective q)
    (m : Fin n → ℝ) (hm : ∀ j, m j ≠ 0) (A : Fin 3 → ℂ) :
    {z : ℂ | (∀ j, z ≠ q j) ∧
      ∑ j, (m j : ℂ)*(z-q j)/((‖z-q j‖^3 : ℝ) : ℂ) =
      A 0*z + A 1*star z + A 2}.Finite := by
  let v (j : Fin n) := star (q j)
  let B (i : Fin 3) := star (A i)
  let S := Equilibrium q v (fun j ↦ (m j : ℂ)) A B
  haveI : Finite S := finite_signed_equilibria hn _ _ _ hq
    (fun _ _ h ↦ hq (star_injective h)) (fun j ↦ Complex.ofReal_ne_zero.mpr (hm j)) _ _
  apply (Set.finite_range (fun s : S ↦ s.z)).subset
  rintro z ⟨sep, eqn⟩
  have row : ∑ j, (m j : ℂ)*(z-q j)*((‖z-q j‖⁻¹ : ℝ) : ℂ)^3 =
      A 0*z + A 1*star z + A 2 := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv, inv_pow] using eqn
  refine ⟨⟨z, star z, fun j ↦ ((‖z-q j‖⁻¹ : ℝ) : ℂ), ?_, row, ?_⟩, rfl⟩
  · intro j
    have hnz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (sep j))
    change (z-q j)*((starRingEnd ℂ) z-(starRingEnd ℂ) (q j))*_ = _
    rw [← map_sub,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hnz]
  · have e := congrArg (starRingEnd ℂ) row
    simpa [v, B, map_sum] using e

/-- Planar finiteness for the zero set of a nonempty finite signed Coulomb field. -/
theorem finite_planar_zero_field {n : ℕ} (hn : 0 < n) (q : Fin n → ℂ)
    (hq : Function.Injective q) (m : Fin n → ℝ) (hm : ∀ j, m j ≠ 0) :
    {z : ℂ | (∀ j, z ≠ q j) ∧
      ∑ j, (m j : ℂ)*(z-q j)/((‖z-q j‖^3 : ℝ) : ℂ) = 0}.Finite := by
  by_cases h : 2 ≤ n
  · simpa using finite_planar_field h q hq m hm 0
  have he : n = 1 := by omega
  subst n
  apply Set.finite_empty.subset
  rintro z ⟨sep, eqn⟩
  have hqz := sub_ne_zero.mpr (sep 0)
  have hnorm := norm_ne_zero_iff.mpr hqz
  simp [Complex.ofReal_ne_zero.mpr (hm 0), hqz, hnorm] at eqn

end Smale6.FixedSources
