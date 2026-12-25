module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import DirichletHalfOrder.Constants

/-!
# Dimension one (`lem:interval`, `lem:oned`)

This module provides:
* The orthonormal sine basis `sinFun ℓ j t = √(2/ℓ) sin((j+1) π t / ℓ)` on `(0, ℓ)`
  with eigenvalues `sinEig ℓ j = ((j+1) π / ℓ)²` (0-indexed `j : ℕ`, matching `j + 1 ≥ 1`).
* The strict 1D Riesz sum inequality on any interval of length `ℓ > 0`:
  `∑_{j ≥ 0} √((L - ((j+1) π / ℓ)²)_+) < ℓ L / 4` (`lem:oned`).
* Countable connected-component decomposition of any nonempty open set `O ⊂ ℝ` of finite
  measure into pairwise disjoint nonempty bounded open intervals.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Topology

namespace DirichletHalfOrder

/-- `j`-th Dirichlet eigenvalue `((j + 1) π / ℓ)²` on an interval of length `ℓ`. -/
noncomputable def sinEig (ℓ : ℝ) (j : ℕ) : ℝ :=
  (Real.pi * ((j : ℝ) + 1) / ℓ) ^ 2

/-- `j`-th normalized Dirichlet eigenfunction `√(2/ℓ) sin((j + 1) π t / ℓ)` on `(0, ℓ)`. -/
noncomputable def sinFun (ℓ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / ℓ) * Real.sin (Real.pi * ((j : ℝ) + 1) * t / ℓ)

theorem sinEig_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 0 < sinEig ℓ j := by
  unfold sinEig; positivity

theorem sinFun_zero (ℓ : ℝ) (j : ℕ) : sinFun ℓ j 0 = 0 := by
  simp [sinFun]

theorem sinFun_self {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : sinFun ℓ j ℓ = 0 := by
  unfold sinFun
  rw [show Real.pi * ((j : ℝ) + 1) * ℓ / ℓ = ((j + 1 : ℕ) : ℝ) * Real.pi by
    push_cast; field_simp [hℓ.ne'],
    Real.sin_nat_mul_pi, mul_zero]

theorem sinFun_contDiff (ℓ : ℝ) (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sinFun ℓ j) :=
  contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_const.mul contDiff_id).div_const ℓ))

theorem hasDerivAt_sinFun (ℓ : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (sinFun ℓ j)
      (Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ) *
        Real.cos (Real.pi * ((j : ℝ) + 1) * t / ℓ)) t := by
  unfold sinFun
  have hlin : HasDerivAt (fun s : ℝ => Real.pi * ((j : ℝ) + 1) * s / ℓ)
      (Real.pi * ((j : ℝ) + 1) / ℓ) t := by
    have h := ((hasDerivAt_id t).const_mul (Real.pi * ((j : ℝ) + 1))).div_const ℓ
    simpa only [id_eq, mul_one] using h
  have hs := (Real.hasDerivAt_sin _).comp t hlin
  have hs' := hs.const_mul (Real.sqrt (2 / ℓ))
  simpa only [Function.comp_def, mul_assoc, mul_comm (Real.cos _)] using hs'

/-- Orthonormality of the sine functions on `(0, ℓ)`. -/
theorem integral_sinFun_mul_sinFun {ℓ : ℝ} (hℓ : 0 < ℓ) (i j : ℕ) :
    ∫ t in Set.Ioo 0 ℓ, sinFun ℓ i t * sinFun ℓ j t = if i = j then 1 else 0 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hℓ.le]
  have hnorm : Real.sqrt (2 / ℓ) * Real.sqrt (2 / ℓ) = 2 / ℓ :=
    Real.mul_self_sqrt (by positivity)
  have hprod : ∀ t : ℝ, sinFun ℓ i t * sinFun ℓ j t =
      (1 / ℓ) * (Real.cos (Real.pi * ((i : ℝ) - (j : ℝ)) * t / ℓ) -
        Real.cos (Real.pi * (((i : ℝ) + 1) + ((j : ℝ) + 1)) * t / ℓ)) := fun t => by
    unfold sinFun
    have hsin : Real.sin (Real.pi * ((i : ℝ) + 1) * t / ℓ) *
        Real.sin (Real.pi * ((j : ℝ) + 1) * t / ℓ) =
        (Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ - Real.pi * ((j : ℝ) + 1) * t / ℓ) -
         Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ + Real.pi * ((j : ℝ) + 1) * t / ℓ)) / 2 := by
      have := Real.cos_sub (Real.pi * ((i : ℝ) + 1) * t / ℓ) (Real.pi * ((j : ℝ) + 1) * t / ℓ)
      have := Real.cos_add (Real.pi * ((i : ℝ) + 1) * t / ℓ) (Real.pi * ((j : ℝ) + 1) * t / ℓ)
      linarith
    calc Real.sqrt (2 / ℓ) * Real.sin (Real.pi * ((i : ℝ) + 1) * t / ℓ) *
          (Real.sqrt (2 / ℓ) * Real.sin (Real.pi * ((j : ℝ) + 1) * t / ℓ))
        = (Real.sqrt (2 / ℓ) * Real.sqrt (2 / ℓ)) *
            (Real.sin (Real.pi * ((i : ℝ) + 1) * t / ℓ) *
             Real.sin (Real.pi * ((j : ℝ) + 1) * t / ℓ)) := by ring
      _ = (2 / ℓ) * ((Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ - Real.pi * ((j : ℝ) + 1) * t / ℓ) -
            Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ + Real.pi * ((j : ℝ) + 1) * t / ℓ)) / 2) := by
            rw [hnorm, hsin]
      _ = _ := by
            rw [show (2 / ℓ) * ((Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ - Real.pi * ((j : ℝ) + 1) * t / ℓ) -
                  Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ + Real.pi * ((j : ℝ) + 1) * t / ℓ)) / 2) =
                (1 / ℓ) * (Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ - Real.pi * ((j : ℝ) + 1) * t / ℓ) -
                  Real.cos (Real.pi * ((i : ℝ) + 1) * t / ℓ + Real.pi * ((j : ℝ) + 1) * t / ℓ)) by ring]
            congr 2
            · congr 1; ring
            · congr 1; ring
  have hcos_int : ∀ (k : ℤ), k ≠ 0 →
      ∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * (k : ℝ) * t / ℓ) = 0 := fun k hk => by
    have hc : Real.pi * (k : ℝ) / ℓ ≠ 0 := by
      have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      positivity
    have hd : ∀ t : ℝ,
        HasDerivAt (fun s => Real.sin (Real.pi * (k : ℝ) * s / ℓ) / (Real.pi * (k : ℝ) / ℓ))
          (Real.cos (Real.pi * (k : ℝ) * t / ℓ)) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => Real.pi * (k : ℝ) * s / ℓ) (Real.pi * (k : ℝ) / ℓ) t := by
        have h := ((hasDerivAt_id t).const_mul (Real.pi * (k : ℝ))).div_const ℓ
        simpa only [id_eq, mul_one] using h
      have h := ((Real.hasDerivAt_sin _).comp t hlin).div_const (Real.pi * (k : ℝ) / ℓ)
      simpa only [Function.comp_def, mul_div_cancel_right₀ _ hc] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const ℓ)).intervalIntegrable _ _)]
    have h1 : Real.pi * (k : ℝ) * ℓ / ℓ = (k : ℝ) * Real.pi := by field_simp [hℓ.ne']
    rw [h1, Real.sin_int_mul_pi]; simp
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul]
  have hI1 : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * ((i : ℝ) - (j : ℝ)) * t / ℓ)) volume 0 ℓ :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const ℓ)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * (((i : ℝ) + 1) + ((j : ℝ) + 1)) * t / ℓ)) volume 0 ℓ :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const ℓ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hI1 hI2]
  have hsum_zero : ∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * (((i : ℝ) + 1) + ((j : ℝ) + 1)) * t / ℓ) = 0 := by
    have h0 := hcos_int ((i + j + 2 : ℕ) : ℤ) (by omega)
    have heq : (fun t : ℝ => Real.cos (Real.pi * (((i : ℝ) + 1) + ((j : ℝ) + 1)) * t / ℓ)) =
        fun t : ℝ => Real.cos (Real.pi * (((i + j + 2 : ℕ) : ℤ) : ℝ) * t / ℓ) := by
      ext t; congr 1; push_cast; ring
    rw [heq]; exact h0
  rw [hsum_zero, sub_zero]
  by_cases hij : i = j
  · subst hij; simp [hℓ.ne']
  · rw [ite_eq_right hij]
    have hdiff_zero : ∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * ((i : ℝ) - (j : ℝ)) * t / ℓ) = 0 := by
      have h0 := hcos_int ((i : ℤ) - (j : ℤ)) (by omega)
      have heq : (fun t : ℝ => Real.cos (Real.pi * ((i : ℝ) - (j : ℝ)) * t / ℓ)) =
          fun t : ℝ => Real.cos (Real.pi * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * t / ℓ) := by
        ext t; congr 1; push_cast; ring
      rw [heq]; exact h0
    rw [hdiff_zero, mul_zero]

/-- Strict 1D Dirichlet Riesz sum inequality on an interval of length `ℓ > 0` (`lem:oned`):
`∑_{j ≥ 0} √((L - ((j + 1) π / ℓ)²)_+) < ℓ L / 4`. -/
theorem interval_dirichlet_riesz_lt {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) :
    ∑' j : ℕ, Real.sqrt (max (L - sinEig ℓ j) 0) < ℓ * L / 4 := by
  set h : ℝ → ℝ := fun t => Real.sqrt (max (L - (Real.pi * t / ℓ) ^ 2) 0)
  have hh_cont : Continuous h :=
    Real.continuous_sqrt.comp
      ((continuous_const.sub (((continuous_const.mul continuous_id).div_const ℓ).pow 2)).max continuous_const)
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    intro a ha b hb hab
    refine Real.sqrt_le_sqrt (max_le_max_right 0 ?_)
    have h1 : 0 ≤ Real.pi * a / ℓ := div_nonneg (mul_nonneg Real.pi_pos.le ha) hℓ.le
    have h2 : Real.pi * a / ℓ ≤ Real.pi * b / ℓ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) hℓ.le
    nlinarith
  set T : ℝ := ℓ * Real.sqrt L / Real.pi
  have hT_pos : 0 < T := by positivity
  set N : ℕ := Nat.ceil T
  have hN_pos : 0 < N := Nat.ceil_pos.mpr hT_pos
  have hzero : ∀ j : ℕ, N ≤ j → h ((j : ℝ) + 1) = 0 := by
    intro j hj
    have h1 : T ≤ (j : ℝ) + 1 := (Nat.le_ceil T).trans (by
      have : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith)
    have h2 : Real.sqrt L ≤ Real.pi * ((j : ℝ) + 1) / ℓ := by
      have := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      rw [show Real.pi * T = ℓ * Real.sqrt L by
        simp only [T]; field_simp [Real.pi_pos.ne']] at this
      exact (le_div_iff₀ hℓ).mpr (by linarith)
    have h3 : L ≤ (Real.pi * ((j : ℝ) + 1) / ℓ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg L) h2 2
      rwa [Real.sq_sqrt hL.le] at this
    simp [h, max_eq_right (sub_nonpos.mpr h3)]
  have htsum : ∑' j : ℕ, Real.sqrt (max (L - sinEig ℓ j) 0) =
      ∑ j ∈ Finset.range N, h ((j : ℝ) + 1) := by
    have heq : (fun j : ℕ => Real.sqrt (max (L - sinEig ℓ j) 0)) =
        fun j : ℕ => h ((j : ℝ) + 1) := rfl
    rw [heq]
    exact tsum_eq_sum fun j hj => hzero j (by simpa [Finset.mem_range] using hj)
  rw [htsum]
  have hstep : ∀ j : ℕ, h ((j : ℝ) + 1) ≤ ∫ t in (j : ℝ)..((j : ℝ) + 1), h t := fun j => by
    calc h ((j : ℝ) + 1)
        = ∫ _t in (j : ℝ)..((j : ℝ) + 1), h ((j : ℝ) + 1) := by simp
      _ ≤ ∫ t in (j : ℝ)..((j : ℝ) + 1), h t :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hh_cont.intervalIntegrable _ _) fun t ht =>
              hh_anti (le_trans (Nat.cast_nonneg j) ht.1) (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity) ht.2
  have hstep_zero : h 1 < ∫ t in (0 : ℝ)..1, h t := by
    set δ := min (1 / 2 : ℝ) (T / 2)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδT : δ < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hδ_pos : 0 < h δ := by
      have : (Real.pi * δ / ℓ) ^ 2 < L := by
        have h1 : Real.pi * δ / ℓ < Real.sqrt L := by
          rw [div_lt_iff₀ hℓ]
          have := mul_lt_mul_of_pos_left hδT Real.pi_pos
          rw [show Real.pi * T = ℓ * Real.sqrt L by
            simp only [T]; field_simp [Real.pi_pos.ne']] at this
          linarith
        have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
        rwa [Real.sq_sqrt hL.le] at h2
      exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sub_pos.mpr this) (le_max_left _ _))
    have hδ_gt : h 1 < h δ := by
      by_cases h1 : L ≤ (Real.pi * 1 / ℓ) ^ 2
      · have h0 : h 1 = 0 := by
          change Real.sqrt (max (L - (Real.pi * 1 / ℓ) ^ 2) 0) = 0
          rw [max_eq_right (sub_nonpos.mpr h1), Real.sqrt_zero]
        rw [h0]; exact hδ_pos
      · push Not at h1
        have hlt : (Real.pi * δ / ℓ) ^ 2 < (Real.pi * 1 / ℓ) ^ 2 := by
          have : 0 < Real.pi / ℓ := by positivity
          have : Real.pi * δ / ℓ < Real.pi * 1 / ℓ := by
            gcongr
          exact pow_lt_pow_left₀ this (by positivity) two_ne_zero
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    have hadd : ∫ t in (0 : ℝ)..1, h t =
        (∫ t in (0 : ℝ)..δ, h t) + ∫ t in δ..(1 : ℝ), h t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)).symm
    have hA : δ * h δ ≤ ∫ t in (0 : ℝ)..δ, h t := by
      calc δ * h δ = ∫ _t in (0 : ℝ)..δ, h δ := by simp
        _ ≤ ∫ t in (0 : ℝ)..δ, h t := intervalIntegral.integral_mono_on hδ0.le
            intervalIntegrable_const (hh_cont.intervalIntegrable _ _)
            fun t ht => hh_anti ht.1 hδ0.le ht.2
    have hB : (1 - δ) * h 1 ≤ ∫ t in δ..(1 : ℝ), h t := by
      calc (1 - δ) * h 1 = ∫ _t in δ..(1 : ℝ), h 1 := by simp
        _ ≤ ∫ t in δ..(1 : ℝ), h t := intervalIntegral.integral_mono_on hδ1.le
            intervalIntegrable_const (hh_cont.intervalIntegrable _ _)
            fun t ht => hh_anti (hδ0.le.trans ht.1) zero_le_one ht.2
    rw [hadd]; nlinarith
  have hsum_lt : ∑ j ∈ Finset.range N, h ((j : ℝ) + 1) < ∫ t in (0 : ℝ)..(N : ℝ), h t := by
    have hadd : ∫ t in (0 : ℝ)..(N : ℝ), h t =
        ∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ) + 1), h t := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hh_cont.intervalIntegrable (0 : ℝ) (k : ℝ))
            (hh_cont.intervalIntegrable (k : ℝ) ((k : ℝ) + 1)), ih]
    rw [hadd]
    exact Finset.sum_lt_sum (fun j _ => hstep j)
      ⟨0, Finset.mem_range.mpr hN_pos, by simpa using hstep_zero⟩
  have hint_eq : ∫ t in (0 : ℝ)..(N : ℝ), h t = ℓ * L / 4 := by
    have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
    have htail : ∫ t in T..(N : ℝ), h t = 0 := by
      have hcongr : ∫ t in T..(N : ℝ), h t = ∫ _t in T..(N : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hTN] at ht
          have h2 : Real.sqrt L ≤ Real.pi * t / ℓ := by
            have := mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le
            rw [show Real.pi * T = ℓ * Real.sqrt L by
              simp only [T]; field_simp [Real.pi_pos.ne']] at this
            exact (le_div_iff₀ hℓ).mpr (by linarith)
          have h3 : L ≤ (Real.pi * t / ℓ) ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg L) h2 2
            rwa [Real.sq_sqrt hL.le] at this
          simp [h, max_eq_right (sub_nonpos.mpr h3)]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 T) (hh_cont.intervalIntegrable T (N : ℝ)), htail, add_zero]
    have hcongr : ∫ t in (0 : ℝ)..T, h t =
        ∫ t in (0 : ℝ)..T, Real.sqrt (L - (Real.pi / ℓ * t) ^ 2) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hT_pos.le] at ht
        have h1 : Real.pi * t / ℓ ≤ Real.sqrt L := by
          have := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
          rw [show Real.pi * T = ℓ * Real.sqrt L by
            simp only [T]; field_simp [Real.pi_pos.ne']] at this
          exact (div_le_iff₀ hℓ).mpr (by linarith)
        have h2 : (Real.pi * t / ℓ) ^ 2 ≤ L := by
          have := pow_le_pow_left₀ (div_nonneg (mul_nonneg Real.pi_pos.le ht.1) hℓ.le) h1 2
          rwa [Real.sq_sqrt hL.le] at this
        simp only [h, max_eq_left (sub_nonneg.mpr h2)]
        congr 2; ring
    rw [hcongr]
    set c : ℝ := Real.pi / ℓ
    have hc : 0 < c := by positivity
    rw [show ∫ t in (0 : ℝ)..T, Real.sqrt (L - (c * t) ^ 2) =
        c⁻¹ * ∫ u in (c * 0)..(c * T), Real.sqrt (L - u ^ 2) by
      have := intervalIntegral.integral_comp_mul_left (fun u => Real.sqrt (L - u ^ 2))
        (a := 0) (b := T) hc.ne'
      rw [smul_eq_mul] at this; exact this]
    have hcT : c * T = Real.sqrt L := by simp only [c, T]; field_simp [Real.pi_pos.ne', hℓ.ne']
    rw [mul_zero, hcT]
    set r : ℝ := Real.sqrt L
    have hr : 0 < r := Real.sqrt_pos.mpr hL
    have hq : ∫ u in (0 : ℝ)..r, Real.sqrt (L - u ^ 2) = Real.pi * L / 4 := by
      have hsubst : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sqrt (L - (r * Real.sin θ) ^ 2) * (r * Real.cos θ) =
          ∫ u in (r * Real.sin 0)..(r * Real.sin (Real.pi / 2)), Real.sqrt (L - u ^ 2) :=
        intervalIntegral.integral_comp_mul_deriv
          (fun θ _ => (Real.hasDerivAt_sin θ).const_mul r)
          (Real.continuous_cos.const_mul r).continuousOn
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      rw [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsubst
      rw [← hsubst]
      have hsimp : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sqrt (L - (r * Real.sin θ) ^ 2) * (r * Real.cos θ) =
          L * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by positivity)] at hθ
        have hcos_nn : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hr2 : r ^ 2 = L := Real.sq_sqrt hL.le
        have h1 : L - (r * Real.sin θ) ^ 2 = (r * Real.cos θ) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, Real.sqrt_sq (mul_nonneg hr.le hcos_nn)]
        nlinarith
      rw [hsimp]
      have hcos2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 4 := by
        have htrig : ∀ θ : ℝ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := fun θ => by
          rw [Real.cos_two_mul]; ring
        simp_rw [htrig]
        have hd : ∀ θ : ℝ, HasDerivAt (fun x => x / 2 + Real.sin (2 * x) / 4)
            ((1 + Real.cos (2 * θ)) / 2) θ := fun θ => by
          have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
          have h2 : HasDerivAt (fun x => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
            have hs : HasDerivAt (fun x => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
              (Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))
            convert hs.div_const 4 using 1; ring
          convert h1.add h2 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
          (((continuous_const.add (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).div_const 2).intervalIntegrable _ _)]
        simp [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sin_pi, Real.sin_zero]; ring
      rw [hcos2]; ring
    rw [hq]; simp only [c]; field_simp [Real.pi_pos.ne', hℓ.ne']
  linarith

end DirichletHalfOrder
