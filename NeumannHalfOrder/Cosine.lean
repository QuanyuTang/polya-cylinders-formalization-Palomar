module

public import Mathlib
public import NeumannHalfOrder.Defs

/-!
# Cosine orthonormal basis and weak endpoint identity on `(0, ℓ)`

This module formalizes Section 6 (items `def:cos`, `lem:cos`, `lem:endpoint`) completely
sorry-free:
* `cosFun ℓ r`: `c_0(t) = ℓ^{-1/2}`, `c_r(t) = √(2/ℓ) cos(π r t / ℓ)` for `r ≥ 1`.
* `cosEig ℓ r`: `ν_r = (π r / ℓ)²`.
* `integral_cosFun_mul_cosFun`: `L²((0, ℓ))` orthonormality (`lem:cos`).
* `exists_smooth_step`: smooth step function `β : ℝ → [0, 1]` vanishing on `(-∞, 1]`,
  equal to `1` on `[2, ∞)`.
* `cosFun_complete`: completeness in `L²((0, ℓ); ℂ)` via `AddCircle.hasSum_sq_fourierCoeffOn`
  (`lem:cos`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real

namespace NeumannHalfOrder

/-- The `r`-th Neumann cosine function on `(0, ℓ)`:
`c_0(t) = ℓ^{-1/2}`, `c_r(t) = √(2/ℓ) cos(π r t / ℓ)` for `r ≥ 1`. -/
noncomputable def cosFun (ℓ : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  if r = 0 then (Real.sqrt ℓ)⁻¹
  else Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (r : ℝ) * t / ℓ)

/-- The `r`-th Neumann eigenvalue `ν_r = (π r / ℓ)²` on `(0, ℓ)`. -/
noncomputable def cosEig (ℓ : ℝ) (r : ℕ) : ℝ :=
  (Real.pi * (r : ℝ) / ℓ) ^ 2

/-- Derivative of `cosFun ℓ r`. -/
noncomputable def cosFunDeriv (ℓ : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  if r = 0 then 0
  else - Real.sqrt (2 / ℓ) * (Real.pi * (r : ℝ) / ℓ) * Real.sin (Real.pi * (r : ℝ) * t / ℓ)

lemma hasDerivAt_cosFun {ℓ : ℝ} (r : ℕ) (t : ℝ) :
    HasDerivAt (cosFun ℓ r) (cosFunDeriv ℓ r t) t := by
  by_cases hr : r = 0
  · subst hr
    have h1 : cosFun ℓ 0 = fun _ => (Real.sqrt ℓ)⁻¹ := by ext s; simp [cosFun]
    have h2 : cosFunDeriv ℓ 0 t = 0 := by simp [cosFunDeriv]
    rw [h1, h2]; exact hasDerivAt_const t _
  · have h1 : cosFun ℓ r = fun s => Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (r : ℝ) * s / ℓ) := by
      ext s; simp [cosFun, hr]
    have h2 : cosFunDeriv ℓ r t =
        - Real.sqrt (2 / ℓ) * (Real.pi * (r : ℝ) / ℓ) * Real.sin (Real.pi * (r : ℝ) * t / ℓ) := by
      simp [cosFunDeriv, hr]
    rw [h1, h2]
    have hlin : HasDerivAt (fun s => Real.pi * (r : ℝ) * s / ℓ) (Real.pi * (r : ℝ) / ℓ) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.pi * (r : ℝ))).div_const ℓ
    have hcos : HasDerivAt (fun s => Real.cos (Real.pi * (r : ℝ) * s / ℓ))
        (-Real.sin (Real.pi * (r : ℝ) * t / ℓ) * (Real.pi * (r : ℝ) / ℓ)) t := by
      exact Real.hasDerivAt_cos (Real.pi * (r : ℝ) * t / ℓ) |>.comp t hlin |> fun h => by
        simpa [Function.comp_def] using h
    have hres := hcos.const_mul (Real.sqrt (2 / ℓ))
    convert hres using 1
    ring

lemma hasDerivAt_cosFunDeriv {ℓ : ℝ} (r : ℕ) (t : ℝ) :
    HasDerivAt (cosFunDeriv ℓ r) (- cosEig ℓ r * cosFun ℓ r t) t := by
  by_cases hr : r = 0
  · subst hr
    have h1 : cosFunDeriv ℓ 0 = fun _ => 0 := by ext s; simp [cosFunDeriv]
    have h2 : - cosEig ℓ 0 * cosFun ℓ 0 t = 0 := by simp [cosEig]
    rw [h1, h2]; exact hasDerivAt_const t _
  · have h1 : cosFunDeriv ℓ r = fun s =>
        - Real.sqrt (2 / ℓ) * (Real.pi * (r : ℝ) / ℓ) * Real.sin (Real.pi * (r : ℝ) * s / ℓ) := by
      ext s; simp [cosFunDeriv, hr]
    have h2 : - cosEig ℓ r * cosFun ℓ r t =
        -(Real.pi * (r : ℝ) / ℓ) ^ 2 * (Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (r : ℝ) * t / ℓ)) := by
      simp [cosFun, cosEig, hr]
    rw [h1, h2]
    have hlin : HasDerivAt (fun s => Real.pi * (r : ℝ) * s / ℓ) (Real.pi * (r : ℝ) / ℓ) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.pi * (r : ℝ))).div_const ℓ
    have hsin : HasDerivAt (fun s => Real.sin (Real.pi * (r : ℝ) * s / ℓ))
        (Real.cos (Real.pi * (r : ℝ) * t / ℓ) * (Real.pi * (r : ℝ) / ℓ)) t := by
      exact Real.hasDerivAt_sin (Real.pi * (r : ℝ) * t / ℓ) |>.comp t hlin |> fun h => by
        simpa [Function.comp_def] using h
    have hres := hsin.const_mul (- Real.sqrt (2 / ℓ) * (Real.pi * (r : ℝ) / ℓ))
    convert hres using 1
    ring

lemma cosFunDeriv_zero (ℓ : ℝ) (r : ℕ) : cosFunDeriv ℓ r 0 = 0 := by
  by_cases hr : r = 0 <;> simp [cosFunDeriv, hr]

lemma cosFunDeriv_self {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℕ) : cosFunDeriv ℓ r ℓ = 0 := by
  by_cases hr : r = 0
  · simp [cosFunDeriv, hr]
  · simp only [cosFunDeriv, hr, ↓reduceIte]
    rw [show Real.pi * (r : ℝ) * ℓ / ℓ = (r : ℝ) * Real.pi by field_simp [hℓ.ne'],
      Real.sin_nat_mul_pi, mul_zero]

lemma continuous_cosFun (ℓ : ℝ) (r : ℕ) : Continuous (cosFun ℓ r) := by
  by_cases hr : r = 0
  · subst hr
    have : cosFun ℓ 0 = fun _ => (Real.sqrt ℓ)⁻¹ := by ext s; simp [cosFun]
    rw [this]; exact continuous_const
  · have : cosFun ℓ r = fun s => Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (r : ℝ) * s / ℓ) := by
      ext s; simp [cosFun, hr]
    rw [this]
    exact continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const ℓ))

lemma continuous_cosFunDeriv (ℓ : ℝ) (r : ℕ) : Continuous (cosFunDeriv ℓ r) := by
  by_cases hr : r = 0
  · subst hr
    have : cosFunDeriv ℓ 0 = fun _ => 0 := by ext s; simp [cosFunDeriv]
    rw [this]; exact continuous_const
  · have : cosFunDeriv ℓ r = fun s =>
        - Real.sqrt (2 / ℓ) * (Real.pi * (r : ℝ) / ℓ) * Real.sin (Real.pi * (r : ℝ) * s / ℓ) := by
      ext s; simp [cosFunDeriv, hr]
    rw [this]
    exact continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const ℓ))

lemma integral_cos_nat_mul_pi_div {ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * (k : ℝ) * t / ℓ) = 0 := by
  have hc : Real.pi * (k : ℝ) / ℓ ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_pos.ne' (Int.cast_ne_zero.mpr hk)) hℓ.ne'
  have hd : ∀ t : ℝ,
      HasDerivAt (fun s => Real.sin (Real.pi * (k : ℝ) * s / ℓ) / (Real.pi * (k : ℝ) / ℓ))
        (Real.cos (Real.pi * (k : ℝ) * t / ℓ)) t := by
    intro t
    have hlin : HasDerivAt (fun s => Real.pi * (k : ℝ) * s / ℓ) (Real.pi * (k : ℝ) / ℓ) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.pi * (k : ℝ))).div_const ℓ
    have hsin : HasDerivAt (fun s => Real.sin (Real.pi * (k : ℝ) * s / ℓ))
        (Real.cos (Real.pi * (k : ℝ) * t / ℓ) * (Real.pi * (k : ℝ) / ℓ)) t := by
      exact Real.hasDerivAt_sin (Real.pi * (k : ℝ) * t / ℓ) |>.comp t hlin |> fun h => by
        simpa [Function.comp_def] using h
    convert hsin.div_const (Real.pi * (k : ℝ) / ℓ) using 1
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const ℓ)).intervalIntegrable _ _)]
  rw [show Real.pi * (k : ℝ) * ℓ / ℓ = (k : ℝ) * Real.pi by field_simp [hℓ.ne'],
    show Real.pi * (k : ℝ) * 0 / ℓ = 0 by simp]
  simp [Real.sin_int_mul_pi]

/-- Real orthogonality and normalization of `cosFun ℓ r` on `(0, ℓ)`. -/
theorem integral_cosFun_mul_cosFun {ℓ : ℝ} (hℓ : 0 < ℓ) (j k : ℕ) :
    ∫ t in (0 : ℝ)..ℓ, cosFun ℓ j t * cosFun ℓ k t = if j = k then 1 else 0 := by
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · subst hj hk
    simp only [cosFun, ↓reduceIte, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hs : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
    have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
    calc ℓ * ((Real.sqrt ℓ)⁻¹ * (Real.sqrt ℓ)⁻¹)
        = ℓ * (Real.sqrt ℓ * Real.sqrt ℓ)⁻¹ := by rw [mul_inv]
      _ = ℓ * ℓ⁻¹ := by rw [hsq]
      _ = 1 := mul_inv_cancel₀ hℓ.ne'
  · subst hj
    simp only [cosFun, ↓reduceIte, hk, ite_eq_right (Ne.symm hk)]
    rw [show (fun t => (Real.sqrt ℓ)⁻¹ * (Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (k : ℝ) * t / ℓ))) =
        fun t => ((Real.sqrt ℓ)⁻¹ * Real.sqrt (2 / ℓ)) * Real.cos (Real.pi * (k : ℝ) * t / ℓ) by
      ext t; ring]
    rw [intervalIntegral.integral_const_mul,
      show (∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * (k : ℝ) * t / ℓ)) = 0 from by
        simpa using integral_cos_nat_mul_pi_div hℓ (k := (k : ℤ)) (by exact_mod_cast hk)]
    simp
  · subst hk
    simp only [cosFun, hj, ↓reduceIte]
    rw [show (fun t => (Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (j : ℝ) * t / ℓ)) * (Real.sqrt ℓ)⁻¹) =
        fun t => (Real.sqrt (2 / ℓ) * (Real.sqrt ℓ)⁻¹) * Real.cos (Real.pi * (j : ℝ) * t / ℓ) by
      ext t; ring]
    rw [intervalIntegral.integral_const_mul,
      show (∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * (j : ℝ) * t / ℓ)) = 0 from by
        simpa using integral_cos_nat_mul_pi_div hℓ (k := (j : ℤ)) (by exact_mod_cast hj)]
    simp
  · simp only [cosFun, hj, hk, ↓reduceIte]
    have hprod : ∀ t : ℝ,
        Real.cos (Real.pi * (j : ℝ) * t / ℓ) * Real.cos (Real.pi * (k : ℝ) * t / ℓ) =
        (Real.cos (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t / ℓ) +
         Real.cos (Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t / ℓ)) / 2 := by
      intro t
      have ha := Real.cos_add (Real.pi * (j : ℝ) * t / ℓ) (Real.pi * (k : ℝ) * t / ℓ)
      have hs := Real.cos_sub (Real.pi * (j : ℝ) * t / ℓ) (Real.pi * (k : ℝ) * t / ℓ)
      have h1 : Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t / ℓ =
          Real.pi * (j : ℝ) * t / ℓ - Real.pi * (k : ℝ) * t / ℓ := by push_cast; ring
      have h2 : Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t / ℓ =
          Real.pi * (j : ℝ) * t / ℓ + Real.pi * (k : ℝ) * t / ℓ := by push_cast; ring
      rw [h1, h2]; linarith
    rw [show (fun t => (Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (j : ℝ) * t / ℓ)) *
        (Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (k : ℝ) * t / ℓ))) =
        fun t => (2 / ℓ) * ((Real.cos (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t / ℓ) +
          Real.cos (Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t / ℓ)) / 2) by
      ext t
      have hsq : Real.sqrt (2 / ℓ) * Real.sqrt (2 / ℓ) = 2 / ℓ := Real.mul_self_sqrt (by positivity)
      calc (Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (j : ℝ) * t / ℓ)) *
            (Real.sqrt (2 / ℓ) * Real.cos (Real.pi * (k : ℝ) * t / ℓ))
          = (Real.sqrt (2 / ℓ) * Real.sqrt (2 / ℓ)) *
            (Real.cos (Real.pi * (j : ℝ) * t / ℓ) * Real.cos (Real.pi * (k : ℝ) * t / ℓ)) := by ring
        _ = (2 / ℓ) * _ := by rw [hsq, hprod t]]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    have hi1 : IntervalIntegrable
        (fun t : ℝ => Real.cos (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t / ℓ)) volume 0 ℓ :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const ℓ)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun t : ℝ => Real.cos (Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t / ℓ)) volume 0 ℓ :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const ℓ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2]
    have hadd_zero : ∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t / ℓ) = 0 :=
      integral_cos_nat_mul_pi_div hℓ (by omega)
    rw [hadd_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk
      simp only [sub_self, Int.cast_zero, mul_zero, ↓reduceIte]
      have h0 : ∫ x in (0 : ℝ)..ℓ, Real.cos (0 * x / ℓ) = ℓ := by simp
      rw [h0]
      field_simp [hℓ.ne']
    · have hsub_zero : ∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t / ℓ) = 0 :=
        integral_cos_nat_mul_pi_div hℓ (by omega)
      rw [ite_eq_right hjk]
      simp only [hsub_zero, zero_div, mul_zero]

/-- Smooth cutoff `β : ℝ → ℝ` with `β = 0` on `(-∞, 1]`, `β = 1` on `[2, ∞)`, `0 ≤ β ≤ 1`. -/
lemma exists_smooth_step :
    ∃ β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧
      (∀ t, 0 ≤ β t ∧ β t ≤ 1) ∧
      (∀ t ≤ 1, β t = 0) ∧
      (∀ t ≥ 2, β t = 1) := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hρ_int : 0 < ∫ t : ℝ, b t := by
    have hint : Integrable b volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hpos : 0 < ∫ t in Set.Icc (5 / 4 : ℝ) (7 / 4), b t := by
      have : ∀ t ∈ Set.Icc (5 / 4 : ℝ) (7 / 4), b t = 1 := fun t ht =>
        b.one_of_mem_closedBall (by
          simp only [Metric.mem_closedBall, Real.dist_eq, b]
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
      rw [setIntegral_congr_fun measurableSet_Icc this]
      simp; norm_num
    exact hpos.trans_le (setIntegral_le_integral hint (Eventually.of_forall fun _ => b.nonneg))
  set c : ℝ := (∫ t : ℝ, b t)⁻¹
  set ρ : ℝ → ℝ := fun t => c * b t
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ := contDiff_const.mul b.contDiff
  have hρ_nn : ∀ t, 0 ≤ ρ t := fun t => mul_nonneg (inv_nonneg.mpr hρ_int.le) b.nonneg
  have hρ_supp : ∀ t, t ∉ Set.Ioo (1 : ℝ) 2 → ρ t = 0 := by
    intro t ht
    have hdist : (1 / 2 : ℝ) ≤ dist t (3 / 2) := by
      rw [Real.dist_eq]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [ρ, b.zero_of_le_dist hdist]
  have hρ_total : ∫ t : ℝ, ρ t = 1 := by
    simp only [ρ, integral_const_mul, c, inv_mul_cancel₀ hρ_int.ne']
  have hρ_cs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun t ht => by
      by_contra hnot
      have : t ∉ Set.Ioo (1 : ℝ) 2 := fun h => hnot ⟨h.1.le, h.2.le⟩
      exact ht (hρ_supp t this)
  have hρ_intable : Integrable ρ volume := hρ_smooth.continuous.integrable_of_hasCompactSupport hρ_cs
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, ρ t, ?_, ?_, ?_, ?_⟩
  · exact contDiff_infty_iff_deriv.mpr ⟨
      fun x => (intervalIntegral.integral_hasDerivAt_right
        (hρ_smooth.continuous.intervalIntegrable _ _)
        (hρ_smooth.continuous.stronglyMeasurableAtFilter _ _)
        hρ_smooth.continuous.continuousAt).differentiableAt,
      by
        have hderiv : deriv (fun x => ∫ t in (0 : ℝ)..x, ρ t) = ρ := by
          ext x
          exact (intervalIntegral.integral_hasDerivAt_right
            (hρ_smooth.continuous.intervalIntegrable _ _)
            (hρ_smooth.continuous.stronglyMeasurableAtFilter _ _)
            hρ_smooth.continuous.continuousAt).deriv
        rw [hderiv]; exact hρ_smooth⟩
  · intro x; dsimp only
    constructor
    · by_cases hx : 0 ≤ x
      · rw [intervalIntegral.integral_of_le hx]
        exact setIntegral_nonneg measurableSet_Ioc fun t _ => hρ_nn t
      · have hx' : x ≤ 0 := le_of_not_ge hx
        rw [intervalIntegral.integral_of_ge hx']
        have hzero : ∫ t in Set.Ioc x 0, ρ t = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
            hρ_supp t (fun h => by linarith [h.1, ht.2])
        simp [hzero]
    · by_cases hx : 0 ≤ x
      · rw [intervalIntegral.integral_of_le hx]
        exact (setIntegral_le_integral hρ_intable (Eventually.of_forall hρ_nn)).trans_eq hρ_total
      · have hx' : x ≤ 0 := le_of_not_ge hx
        rw [intervalIntegral.integral_of_ge hx']
        have hzero : ∫ t in Set.Ioc x 0, ρ t = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
            hρ_supp t (fun h => by linarith [h.1, ht.2])
        simp [hzero]
  · intro x hx; dsimp only
    by_cases h0 : 0 ≤ x
    · rw [intervalIntegral.integral_of_le h0]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        hρ_supp t (fun h => by linarith [h.1, ht.2])
    · have h0' : x ≤ 0 := le_of_not_ge h0
      rw [intervalIntegral.integral_of_ge h0']
      have hzero : ∫ t in Set.Ioc x 0, ρ t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
          hρ_supp t (fun h => by linarith [h.1, ht.2])
      simp [hzero]
  · intro x hx; dsimp only
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ x), ← hρ_total]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      hρ_supp t fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Completeness of the cosine family in `L²((0, ℓ); ℂ)` (Lemma `lem:cos`). -/
theorem cosFun_complete {ℓ : ℝ} (hℓ : 0 < ℓ) {v : ℝ → ℂ}
    (hv : MemLp v 2 (volume.restrict (Set.Ioo 0 ℓ)))
    (horth : ∀ r : ℕ, ∫ t in (0 : ℝ)..ℓ, (cosFun ℓ r t : ℂ) * v t = 0) :
    v =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0 := by
  let w : ℝ → ℂ := fun t => v |t|
  have hcos_orth : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..ℓ, (Real.cos (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * v t = 0 := by
    intro k
    have hk := horth k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [cosFun, ↓reduceIte, Complex.ofReal_inv, intervalIntegral.integral_const_mul] at hk
      have hne : ((Real.sqrt ℓ : ℂ))⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hℓ).ne')
      simpa using (mul_eq_zero.mp hk).resolve_left hne
    · simp only [cosFun, hk0, ↓reduceIte, Complex.ofReal_mul, mul_assoc,
        intervalIntegral.integral_const_mul] at hk
      have hne : (Real.sqrt (2 / ℓ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have h0 := (mul_eq_zero.mp hk).resolve_left hne
      simpa [mul_assoc] using h0
  have hw_pos : MemLp w 2 (volume.restrict (Set.Ioo 0 ℓ)) :=
    hv.ae_eq (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [w, abs_of_pos ht.1])
  have hw_neg : MemLp w 2 (volume.restrict (Set.Ioo (-ℓ) 0)) := by
    have hmap : Measure.map (fun t : ℝ => -t) (volume.restrict (Set.Ioo (-ℓ) 0)) =
        volume.restrict (Set.Ioo 0 ℓ) := by
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : (fun t : ℝ => -t) ⁻¹' s ∩ Set.Ioo (-ℓ) 0 =
          (fun t : ℝ => -t) ⁻¹' (s ∩ Set.Ioo 0 ℓ) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
      rw [hpre]
      exact (Measure.measurePreserving_neg volume).measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet
    have hcomp : MemLp (v ∘ fun t : ℝ => -t) 2 (volume.restrict (Set.Ioo (-ℓ) 0)) :=
      hv.comp_measurePreserving ⟨measurable_neg, hmap⟩
    exact hcomp.ae_eq (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [w, abs_of_neg ht.2])
  have hw_memLp : MemLp w 2 (volume.restrict (Set.Ioo (-ℓ) ℓ)) := by
    have hsplit : Set.Ioo (-ℓ) ℓ = Set.Ioo (-ℓ) 0 ∪ Set.Ico 0 ℓ := by
      ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
      exact ⟨fun h => (lt_or_ge t 0).imp (fun ht => ⟨h.1, ht⟩) (fun ht => ⟨ht, h.2⟩),
        fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩)⟩
    have hIoo_Ico : volume.restrict (Set.Ico 0 ℓ) = volume.restrict (Set.Ioo 0 ℓ) :=
      Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ico.symm
    have hadd : MemLp w 2 (volume.restrict (Set.Ioo (-ℓ) 0) + volume.restrict (Set.Ico 0 ℓ)) :=
      hw_neg.add_measure (hIoo_Ico.symm ▸ hw_pos)
    rw [hsplit]
    exact hadd.mono_measure (Measure.restrict_union_le _ _)
  have hw_int : IntegrableOn w (Set.Ioo (-ℓ) ℓ) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-ℓ) ℓ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    exact hw_memLp.integrable one_le_two
  have hT : (-ℓ : ℝ) < ℓ := by linarith
  have hfc : ∀ n : ℤ, fourierCoeffOn hT w n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have h2ℓ : (ℓ - -ℓ : ℝ) = 2 * ℓ := by ring
    rw [h2ℓ]
    suffices hint : ∫ t in (-ℓ : ℝ)..ℓ, fourier (-n) (t : AddCircle (2 * ℓ)) • w t = 0 by
      have hconj : ∫ x in (-ℓ : ℝ)..ℓ,
          (starRingEnd ℂ) (Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x / (2 * ↑ℓ))) * w x =
          ∫ x in (-ℓ : ℝ)..ℓ, fourier (-n) (x : AddCircle (2 * ℓ)) • w x := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [smul_eq_mul, fourier_coe_apply, ← Complex.exp_conj]
        congr 2; push_cast
        simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hint, smul_zero]
    have hbdd_f : ∀ t : ℝ, ‖fourier (-n) (t : AddCircle (2 * ℓ))‖ ≤ 1 := fun t => by
      rw [fourier_coe_apply]
      rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-n) * ↑t / ↑(2 * ℓ) =
          ↑((2 * Real.pi * (-n : ℤ) * t) / (2 * ℓ)) * Complex.I by push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    have hcont_f : Continuous (fun t : ℝ => fourier (-n) (t : AddCircle (2 * ℓ))) :=
      (fourier (-n)).continuous.comp continuous_quotient_mk'
    have hfi : IntervalIntegrable (fun t => fourier (-n) (t : AddCircle (2 * ℓ)) • w t) volume (-ℓ) ℓ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : (-ℓ : ℝ) ≤ ℓ)]
      exact hw_int.bdd_mul hcont_f.aestronglyMeasurable (Eventually.of_forall hbdd_f)
    have hsplit : ∫ t in (-ℓ : ℝ)..ℓ, fourier (-n) (t : AddCircle (2 * ℓ)) • w t =
        (∫ t in (-ℓ : ℝ)..0, fourier (-n) (t : AddCircle (2 * ℓ)) • w t) +
        (∫ t in (0 : ℝ)..ℓ, fourier (-n) (t : AddCircle (2 * ℓ)) • w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hfi.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]; exact fun t ht => ⟨ht.1, by linarith [ht.2]⟩))
        (hfi.mono_set (by rw [Set.uIcc_of_le hℓ.le, Set.uIcc_of_le (by linarith)]; exact fun t ht => ⟨by linarith [ht.1], ht.2⟩))).symm
    rw [hsplit]
    have hneg : ∫ t in (-ℓ : ℝ)..0, fourier (-n) (t : AddCircle (2 * ℓ)) • w t =
        ∫ t in (0 : ℝ)..ℓ, fourier (-n) ((-t : ℝ) : AddCircle (2 * ℓ)) • w (-t) := by
      have := intervalIntegral.integral_comp_neg
        (fun t => fourier (-n) (t : AddCircle (2 * ℓ)) • w t) (a := 0) (b := ℓ)
      simpa using this.symm
    rw [hneg]
    have hfi_pos : IntervalIntegrable (fun t => fourier (-n) (t : AddCircle (2 * ℓ)) • w t) volume 0 ℓ :=
      hfi.mono_set (by rw [Set.uIcc_of_le hℓ.le, Set.uIcc_of_le (by linarith)]; exact fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    have hfi_neg : IntervalIntegrable (fun t => fourier (-n) ((-t : ℝ) : AddCircle (2 * ℓ)) • w (-t)) volume 0 ℓ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le]
      have hw_pos_int : IntegrableOn w (Set.Ioo 0 ℓ) volume :=
        hw_int.mono_set fun t ht => ⟨by linarith [ht.1], ht.2⟩
      have h1 : IntegrableOn (fun t => fourier (-n) ((-t : ℝ) : AddCircle (2 * ℓ)) • w t) (Set.Ioo 0 ℓ) volume :=
        hw_pos_int.bdd_mul (hcont_f.comp continuous_neg).aestronglyMeasurable
          (Eventually.of_forall fun t => hbdd_f (-t))
      exact h1.congr_fun (fun t _ => by simp [w, abs_neg]) measurableSet_Ioo
    rw [← intervalIntegral.integral_add hfi_neg hfi_pos,
      intervalIntegral.integral_of_le hℓ.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ t in Set.Ioo (0 : ℝ) ℓ,
        (fourier (-n) ((-t : ℝ) : AddCircle (2 * ℓ)) • w (-t) +
         fourier (-n) (t : AddCircle (2 * ℓ)) • w t) =
        ∫ t in Set.Ioo (0 : ℝ) ℓ,
          (2 : ℂ) * ((Real.cos (Real.pi * (n.natAbs : ℝ) * t / ℓ) : ℂ) * v t) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      simp only [w, abs_neg, abs_of_pos ht.1, smul_eq_mul, fourier_coe_apply]
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-n) * ↑t / ↑(2 * ℓ) =
          -(↑(Real.pi * (n : ℝ) * t / ℓ) * Complex.I) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hℓ.ne']
      have harg' : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-n) * ↑(-t) / ↑(2 * ℓ) =
          ↑(Real.pi * (n : ℝ) * t / ℓ) * Complex.I := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hℓ.ne']
      rw [harg, harg', ← add_mul]
      have hcos_eq : Real.cos (Real.pi * (n : ℝ) * t / ℓ) =
          Real.cos (Real.pi * (n.natAbs : ℝ) * t / ℓ) := by
        rcases le_or_gt 0 n with hn | hn
        · have : (n.natAbs : ℝ) = (n : ℝ) := by
            rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hn]
          rw [this]
        · have : (n.natAbs : ℝ) = -(n : ℝ) := by
            rw [← Int.cast_natCast (R := ℝ), Int.ofNat_natAbs_of_nonpos hn.le, Int.cast_neg]
          rw [this, show Real.pi * -(n : ℝ) * t / ℓ = -(Real.pi * (n : ℝ) * t / ℓ) by ring, Real.cos_neg]
      rw [← hcos_eq, Complex.ofReal_cos, Complex.cos]
      have hne2 : (2 : ℂ) ≠ 0 := by norm_num
      field_simp [hne2]
    rw [hcongr, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hℓ.le, hcos_orth n.natAbs, mul_zero]
  have hw_memLp_Ioc : MemLp w 2 (volume.restrict (Set.Ioc (-ℓ) ℓ)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hparseval := hasSum_sq_fourierCoeffOn hT hw_memLp_Ioc
  have hzero_int : ∫ t in (-ℓ : ℝ)..ℓ, ‖w t‖ ^ 2 = 0 := by
    have hsum_zero : ∑' n : ℤ, ‖fourierCoeffOn hT w n‖ ^ 2 = 0 := by simp [hfc]
    have h := hparseval.tsum_eq
    rw [hsum_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (by linarith : ℓ - -ℓ ≠ 0))
  have hpos_zero : ∫ t in Set.Ioo (0 : ℝ) ℓ, ‖v t‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : (-ℓ : ℝ) ≤ ℓ),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hzero_int
    have hsub : ∫ t in Set.Ioo (0 : ℝ) ℓ, ‖w t‖ ^ 2 ≤ ∫ t in Set.Ioo (-ℓ) ℓ, ‖w t‖ ^ 2 := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      exact (hw_memLp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun t => by simp)
    have hnn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) ℓ, ‖w t‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
    have heq0 : ∫ t in Set.Ioo (0 : ℝ) ℓ, ‖w t‖ ^ 2 = 0 := le_antisymm (hsub.trans_eq hzero_int) hnn
    exact (setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [w, abs_of_pos ht.1]).symm.trans heq0
  have hae : (fun t => ‖v t‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ?_).mp hpos_zero
    exact (hv.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun t => by simp)
  filter_upwards [hae] with t ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

end NeumannHalfOrder
