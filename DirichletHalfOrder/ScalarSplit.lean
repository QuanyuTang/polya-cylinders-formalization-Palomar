module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirichletHalfOrder.ScalarLine

/-!
# A scalar inequality for split translations (`sec:scalar`)

This module formalizes Section 5 of the paper:
* `def:mixture`: `φ(u) = (1 - u)_+³ (1 + 3u)`, `a_0 = 18/11`, `b_0 = 9/20`,
  `A_0`, `t_0`, `x_0`, expectation `EE`, operator `TT`, scale mixture `G`, `W = TT G`.
* `lem:scaleintegral`: explicit polynomial-log formula `J(u)` with `G = J` on `[0, 1]`,
  `0 ≤ G(u) - J(u) ≤ 6 (u - 1)³` on `(1, 11/9]`, and `∫_0^1 G(v) dv = (2/5)(A_0 - t_0/6)`.
* `lem:poly`: polynomial certificate `Q(w) ≥ w⁴/60 + (1 - 2w)² (0.006 + 0.0225 w - 0.016 w²)`.
* `lem:short`, `lem:long`, `prop:comparison` (using `lem:u` and `lem:t`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace DirichletHalfOrder

/-- `φ(u) = (1 - u)_+³ (1 + 3u)`. -/
noncomputable def phiFun (u : ℝ) : ℝ := max (1 - u) 0 ^ 3 * (1 + 3 * u)

/-- Exact rational parameters of Definition `def:mixture`. -/
noncomputable def a0C : ℝ := 18 / 11
noncomputable def b0C : ℝ := 9 / 20
noncomputable def A0C : ℝ := 4 * kappaC / 3 - gammaC
noncomputable def t0C : ℝ := cC * a0C ^ 2 / (3 - b0C)
noncomputable def x0C : ℝ := A0C - t0C / 2

theorem t0C_eq : t0C = 6480 / 34969 := by
  unfold t0C cC a0C b0C; norm_num

theorem x0C_eq : x0C = 18557113 / 17484500 := by
  unfold x0C A0C kappaC gammaC; rw [t0C_eq]; norm_num

theorem x0C_gt : (1.05 : ℝ) < x0C := by rw [x0C_eq]; norm_num
theorem x0C_lt : x0C < (1.07 : ℝ) := by rw [x0C_eq]; norm_num

/-- Expectation `𝔼 h(σ) = (1 - b_0) h(1/2) + b_0 ∫_0^1 h(s) ds`. -/
noncomputable def Esigma (h : ℝ → ℝ) : ℝ :=
  (1 - b0C) * h (1 / 2) + b0C * ∫ s in Set.Ioo (0 : ℝ) 1, h s

/-- Operator `(𝒯 J)(u) = A_0 + J(u) - 2 𝔼 J(σ u)`. -/
noncomputable def Top (J : ℝ → ℝ) (u : ℝ) : ℝ :=
  A0C + J u - 2 * Esigma (fun s => J (s * u))

/-- Scale mixture `G(u) = x_0 φ(u) + t_0 ∫_0^1 v φ(u/v) dv`. -/
noncomputable def Gfun (u : ℝ) : ℝ :=
  x0C * phiFun u + t0C * ∫ v in Set.Ioo (0 : ℝ) 1, v * phiFun (u / v)

/-- `W = 𝒯 G`. -/
noncomputable def Wfun (u : ℝ) : ℝ := Top Gfun u

/-- Coefficients of `J(u)` from Lemma `lem:scaleintegral`. -/
noncomputable def BC : ℝ := 6 * t0C
noncomputable def CC : ℝ := 6 * (t0C - x0C)
noncomputable def DC : ℝ := 8 * (x0C - t0C)
noncomputable def EC : ℝ := 3 * (t0C / 2 - x0C)

/-- Explicit function `J(u)` from Lemma `lem:scaleintegral`. -/
noncomputable def Jfun (u : ℝ) : ℝ :=
  if u = 0 then A0C else A0C + u ^ 2 * (BC * Real.log u + CC + DC * u + EC * u ^ 2)

/-- Moments `m_j` and `m'_2` from Lemma `lem:poly`. -/
noncomputable def mC (j : ℕ) : ℝ := 1 - (2 : ℝ) ^ (1 - (j : ℤ)) * (1 - b0C) - 2 * b0C / (1 + (j : ℝ))
noncomputable def m2pC : ℝ := (1 - b0C) * Real.log 2 / 2 + 2 * b0C / 9

theorem BC_mul_m2C : BC * mC 2 = cC * a0C ^ 2 := by
  unfold BC mC t0C cC a0C b0C
  norm_num

/-- Polynomial `Q(w)` from Lemma `lem:poly`. -/
noncomputable def Qpoly (w : ℝ) : ℝ :=
  let u := 2 * w / a0C
  let l := 1 - w
  kappaC * (1 - 2 * w / 3) - betaC * Pstar w + cC * (l - Real.log (11 / 9)) -
    b2C * l ^ 2 - b3C * l ^ 3 -
    (BC * m2pC + CC * mC 2 + DC * mC 3 * u + EC * mC 4 * u ^ 2) / a0C ^ 2 - gammaC

/-- Lemma `lem:poly`: exact polynomial certificate. -/
theorem Qpoly_ge {w : ℝ} (hw : 0 ≤ w) :
    w ^ 4 / 60 + (1 - 2 * w) ^ 2 * (6 / 1000 + 225 / 10000 * w - 16 / 1000 * w ^ 2) ≤
      Qpoly w := by
  have hp1 := pi_gt_31415
  have hp2 := pi_lt_31416
  have hz1 := log_two_gt
  have hz2 := log_two_lt
  have hh1 := log_11_9_pos
  have hh2 := log_11_9_lt
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  set p := Real.pi
  set z := Real.log 2
  set h := Real.log (11 / 9)
  set d0 : ℝ := 3811525213 / 2496960000 - 297 * p / 800 - 135 * z / 289 - 3 * h / 17
  set d1 : ℝ := 126986677 / 1321920000 - 114651 * p / 435200 + 18 * z / 17
  set d2 : ℝ := -906475085513 / 252817200000 + 299781 * p / 217600 - 18 * z / 17
  set d3 : ℝ := 2327073 / 1088000 - 13203 * p / 17408 + 6 * z / 17
  set d4 : ℝ := -601 / 375 + 3267 * p / 6400
  have hd0 : 0 ≤ d0 := by simp only [d0]; linarith
  have hd1 : 0 ≤ d1 := by simp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by simp only [d2]; linarith
  have hd3 : 0 ≤ d3 := by simp only [d3]; linarith
  have hd4 : 0 ≤ d4 := by simp only [d4]; linarith
  have hdiff : Qpoly w -
      (w ^ 4 / 60 + (1 - 2 * w) ^ 2 * (6 / 1000 + 225 / 10000 * w - 16 / 1000 * w ^ 2)) =
      d0 + d1 * w + d2 * w ^ 2 + d3 * w ^ 3 + d4 * w ^ 4 := by
    unfold Qpoly kappaC betaC Pstar TstarC b3C b2C cC omegaC BC CC DC EC
      mC m2pC a0C b0C gammaC
    rw [t0C_eq, x0C_eq, hlog4]
    simp only [d0, d1, d2, d3, d4, p, z, h]
    push_cast
    ring
  have hsum_nn : 0 ≤ d0 + d1 * w + d2 * w ^ 2 + d3 * w ^ 3 + d4 * w ^ 4 := by positivity
  linarith

theorem phiFun_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ phiFun u := by
  unfold phiFun; positivity

theorem phiFun_eq_zero_of_ge_one {u : ℝ} (hu : 1 ≤ u) : phiFun u = 0 := by
  unfold phiFun; rw [max_eq_right (by linarith)]; norm_num

theorem phiFun_zero : phiFun 0 = 1 := by
  unfold phiFun; norm_num

theorem phiFun_le_one {u : ℝ} (hu : 0 ≤ u) : phiFun u ≤ 1 := by
  by_cases h : u ≤ 1
  · unfold phiFun; rw [max_eq_left (by linarith)]
    have h1 : 1 - (1 - u) ^ 3 * (1 + 3 * u) = u ^ 2 * (6 - 8 * u + 3 * u ^ 2) := by ring
    have h2 : 0 ≤ 6 - 8 * u + 3 * u ^ 2 := by nlinarith
    nlinarith
  · rw [phiFun_eq_zero_of_ge_one (le_of_not_ge h)]; norm_num

theorem phiFun_continuous : Continuous phiFun :=
  ((continuous_const.sub continuous_id).max continuous_const).pow 3 |>.mul
    (continuous_const.add (continuous_const.mul continuous_id))

theorem Gfun_eq_zero_of_ge_one {u : ℝ} (hu : 1 ≤ u) : Gfun u = 0 := by
  unfold Gfun
  rw [phiFun_eq_zero_of_ge_one hu, mul_zero, zero_add]
  have hcongr : ∀ v ∈ Set.Ioo (0 : ℝ) 1, v * phiFun (u / v) = 0 := fun v hv => by
    have : 1 ≤ u / v := (one_le_div hv.1).mpr (hv.2.le.trans hu)
    rw [phiFun_eq_zero_of_ge_one this, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero, mul_zero]

theorem Gfun_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Gfun u := by
  unfold Gfun
  have h1 : 0 ≤ x0C * phiFun u := mul_nonneg (by linarith [x0C_gt]) (phiFun_nonneg u hu)
  have h2 : 0 ≤ t0C * ∫ v in Set.Ioo (0 : ℝ) 1, v * phiFun (u / v) := by
    refine mul_nonneg (by rw [t0C_eq]; norm_num) ?_
    exact setIntegral_nonneg measurableSet_Ioo fun v hv =>
      mul_nonneg hv.1.le (phiFun_nonneg _ (div_nonneg hu hv.1.le))
  linarith

theorem Gfun_le_A0 {u : ℝ} (hu : 0 ≤ u) : Gfun u ≤ A0C := by
  unfold Gfun
  have h1 : x0C * phiFun u ≤ x0C :=
    mul_le_of_le_one_right (by linarith [x0C_gt]) (phiFun_le_one hu)
  have h2 : ∫ v in Set.Ioo (0 : ℝ) 1, v * phiFun (u / v) ≤ ∫ v in Set.Ioo (0 : ℝ) 1, v := by
    by_cases hcont : IntegrableOn (fun v => v * phiFun (u / v)) (Set.Ioo 0 1) volume
    · refine setIntegral_mono_on hcont
        ((continuous_id.continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun v hv =>
          mul_le_of_le_one_right hv.1.le (phiFun_le_one (div_nonneg hu hv.1.le))
    · have hzero : ∫ v in Set.Ioo (0 : ℝ) 1, v * phiFun (u / v) = 0 := integral_undef hcont
      rw [hzero]
      exact setIntegral_nonneg measurableSet_Ioo fun v hv => hv.1.le
  have h3 : ∫ v in Set.Ioo (0 : ℝ) 1, v = 1 / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ v : ℝ, HasDerivAt (fun s => s ^ 2 / 2) v v := fun v => by
      convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (continuous_id.intervalIntegrable _ _)]
    norm_num
  have ht : 0 ≤ t0C := by rw [t0C_eq]; norm_num
  have hA : x0C + t0C / 2 = A0C := by unfold x0C; ring
  nlinarith

theorem Gfun_zero : Gfun 0 = A0C := by
  unfold Gfun
  rw [phiFun_zero, mul_one]
  have hcongr : ∀ v ∈ Set.Ioo (0 : ℝ) 1, v * phiFun (0 / v) = v := fun v _ => by
    simp [phiFun_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ v : ℝ, HasDerivAt (fun s => s ^ 2 / 2) v v := fun v => by
    convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (continuous_id.intervalIntegrable _ _)]
  unfold x0C; ring

/-- Lemma `lem:scaleintegral` (part 1): explicit formula `G = J` on `[0, 1]` and
`0 ≤ G(u) - J(u) ≤ 6 (u - 1)³` on `(1, 11/9]`. -/
theorem Gfun_eq_Jfun_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : Gfun u = Jfun u := by
  by_cases h0 : u = 0
  · subst h0; simp [Gfun_zero, Jfun]
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
  unfold Gfun Jfun
  rw [ite_eq_right h0]
  have hphi : phiFun u = 1 - 6 * u ^ 2 + 8 * u ^ 3 - 3 * u ^ 4 := by
    unfold phiFun; rw [max_eq_left (by linarith)]; ring
  rw [hphi]
  have hint_eq : ∫ v in Set.Ioo (0 : ℝ) 1, v * phiFun (u / v) =
      ∫ v in Set.Ioo u 1, (v - 6 * u ^ 2 / v + 8 * u ^ 3 / v ^ 2 - 3 * u ^ 4 / v ^ 3) := by
    have hsplit : ∫ v in Set.Ioo (0 : ℝ) 1, v * phiFun (u / v) =
        ∫ v in Set.Ioo u 1, v * phiFun (u / v) := by
      have hcongr : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
          v * phiFun (u / v) = (Set.Ioo u 1).indicator (fun v => v * phiFun (u / v)) v := by
        intro v hv
        by_cases hvu : u < v
        · rw [Set.indicator_of_mem (show v ∈ Set.Ioo u 1 from ⟨hvu, hv.2⟩)]
        · have : 1 ≤ u / v := (one_le_div hv.1).mpr (le_of_not_gt hvu)
          rw [Set.indicator_of_notMem (show v ∉ Set.Ioo u 1 from fun h => hvu h.1),
            phiFun_eq_zero_of_ge_one this, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_left hu0)]
    rw [hsplit]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hv_pos : 0 < v := lt_trans hu_pos hv.1
    have hle : u / v ≤ 1 := (div_le_one hv_pos).mpr hv.1.le
    unfold phiFun; rw [max_eq_left (by linarith)]
    field_simp [hv_pos.ne']; ring
  rw [hint_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu1]
  let P (v : ℝ) : ℝ := v ^ 2 / 2 - 6 * u ^ 2 * Real.log v - 8 * u ^ 3 / v + 3 * u ^ 4 / (2 * v ^ 2)
  have hderiv : ∀ v ∈ Set.uIcc u 1,
      HasDerivAt P (v - 6 * u ^ 2 / v + 8 * u ^ 3 / v ^ 2 - 3 * u ^ 4 / v ^ 3) v := by
    intro v hv
    rw [Set.uIcc_of_le hu1] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos hv.1
    have h1 : HasDerivAt (fun s => s ^ 2 / 2) v v := by
      have h := (hasDerivAt_pow 2 v).div_const 2
      convert h using 1; push_cast; ring
    have h2 : HasDerivAt (fun s => 6 * u ^ 2 * Real.log s) (6 * u ^ 2 / v) v := by
      have h := (Real.hasDerivAt_log hv_pos.ne').const_mul (6 * u ^ 2)
      convert h using 1; ring
    have h3 : HasDerivAt (fun s => 8 * u ^ 3 / s) (-8 * u ^ 3 / v ^ 2) v := by
      have h := (hasDerivAt_inv hv_pos.ne').const_mul (8 * u ^ 3)
      have heq : (fun s : ℝ => 8 * u ^ 3 * s⁻¹) = fun s => 8 * u ^ 3 / s := by ext s; ring
      rw [heq] at h; convert h using 1; field_simp [hv_pos.ne']
    have h4 : HasDerivAt (fun s => 3 * u ^ 4 / (2 * s ^ 2)) (-3 * u ^ 4 / v ^ 3) v := by
      have hd_inv2 : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 / v ^ 3) v := by
        have h := (hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv_pos.ne')
        convert h using 1; field_simp [hv_pos.ne']; push_cast; ring
      have h := hd_inv2.const_mul (3 * u ^ 4 / 2)
      have heq : (fun s : ℝ => 3 * u ^ 4 / 2 * (s ^ 2)⁻¹) = fun s => 3 * u ^ 4 / (2 * s ^ 2) := by
        ext s; ring
      rw [heq] at h; convert h using 1; field_simp [hv_pos.ne']
    convert ((h1.sub h2).sub h3).add h4 using 1; ring
  have hcont : ContinuousOn (fun v => v - 6 * u ^ 2 / v + 8 * u ^ 3 / v ^ 2 - 3 * u ^ 4 / v ^ 3)
      (Set.Icc u 1) := by
    refine (((continuousOn_id.sub (continuousOn_const.div continuousOn_id
      (fun v (hv : v ∈ Set.Icc u 1) => (lt_of_lt_of_le hu_pos hv.1).ne'))).add
      (continuousOn_const.div (continuousOn_pow 2)
        (fun v (hv : v ∈ Set.Icc u 1) => pow_ne_zero 2 (lt_of_lt_of_le hu_pos hv.1).ne'))).sub
      (continuousOn_const.div (continuousOn_pow 3)
        (fun v (hv : v ∈ Set.Icc u 1) => pow_ne_zero 3 (lt_of_lt_of_le hu_pos hv.1).ne')))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hu1)]
  simp only [P, one_pow, Real.log_one, mul_zero, sub_zero, div_one, mul_one]
  unfold BC CC DC EC x0C
  field_simp [hu_pos.ne']
  ring

theorem Gfun_sub_Jfun_bounds {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 11 / 9) :
    0 ≤ Gfun u - Jfun u ∧ Gfun u - Jfun u ≤ 6 * (u - 1) ^ 3 := by
  have hu_pos : 0 < u := by linarith
  have hne : u ≠ 0 := hu_pos.ne'
  rw [Gfun_eq_zero_of_ge_one hu1.le, zero_sub]
  unfold Jfun; rw [ite_eq_right hne]
  let P (v : ℝ) : ℝ := v ^ 2 / 2 - 6 * u ^ 2 * Real.log v - 8 * u ^ 3 / v + 3 * u ^ 4 / (2 * v ^ 2)
  have hderiv : ∀ v ∈ Set.uIcc 1 u,
      HasDerivAt P ((v - u) ^ 3 * (v + 3 * u) / v ^ 3) v := by
    intro v hv
    rw [Set.uIcc_of_le hu1.le] at hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have h1 : HasDerivAt (fun s => s ^ 2 / 2) v v := by
      have h := (hasDerivAt_pow 2 v).div_const 2
      convert h using 1; push_cast; ring
    have h2 : HasDerivAt (fun s => 6 * u ^ 2 * Real.log s) (6 * u ^ 2 / v) v := by
      have h := (Real.hasDerivAt_log hv_pos.ne').const_mul (6 * u ^ 2)
      convert h using 1; ring
    have h3 : HasDerivAt (fun s => 8 * u ^ 3 / s) (-8 * u ^ 3 / v ^ 2) v := by
      have h := (hasDerivAt_inv hv_pos.ne').const_mul (8 * u ^ 3)
      have heq : (fun s : ℝ => 8 * u ^ 3 * s⁻¹) = fun s => 8 * u ^ 3 / s := by ext s; ring
      rw [heq] at h; convert h using 1; field_simp [hv_pos.ne']
    have h4 : HasDerivAt (fun s => 3 * u ^ 4 / (2 * s ^ 2)) (-3 * u ^ 4 / v ^ 3) v := by
      have hd_inv2 : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 / v ^ 3) v := by
        have h := (hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv_pos.ne')
        convert h using 1; field_simp [hv_pos.ne']; push_cast; ring
      have h := hd_inv2.const_mul (3 * u ^ 4 / 2)
      have heq : (fun s : ℝ => 3 * u ^ 4 / 2 * (s ^ 2)⁻¹) = fun s => 3 * u ^ 4 / (2 * s ^ 2) := by
        ext s; ring
      rw [heq] at h; convert h using 1; field_simp [hv_pos.ne']
    convert ((h1.sub h2).sub h3).add h4 using 1
    field_simp [hv_pos.ne']; ring
  have hcont : ContinuousOn (fun v => (v - u) ^ 3 * (v + 3 * u) / v ^ 3) (Set.Icc 1 u) :=
    (((continuousOn_id.sub continuousOn_const).pow 3).mul
      (continuousOn_id.add continuousOn_const)).div (continuousOn_pow 3)
      (fun v hv => pow_ne_zero 3 (by linarith [hv.1]))
  have hftc : ∫ v in (1 : ℝ)..u, (u - v) ^ 3 * (v + 3 * u) / v ^ 3 = P 1 - P u := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hu1.le)
    have hneg : ∫ v in (1 : ℝ)..u, (u - v) ^ 3 * (v + 3 * u) / v ^ 3 =
        - ∫ v in (1 : ℝ)..u, (v - u) ^ 3 * (v + 3 * u) / v ^ 3 := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun v _ => by ring
    linarith
  have hJ_eq : -(A0C + u ^ 2 * (BC * Real.log u + CC + DC * u + EC * u ^ 2)) =
      x0C * (u - 1) ^ 3 * (1 + 3 * u) -
        t0C * ∫ v in (1 : ℝ)..u, (u - v) ^ 3 * (v + 3 * u) / v ^ 3 := by
    rw [hftc]
    simp only [P, one_pow, Real.log_one, mul_zero, sub_zero, div_one, mul_one]
    unfold BC CC DC EC x0C
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    field_simp [hu_pos.ne', hu2]
    ring
  rw [hJ_eq]
  have hx0_nn : 0 ≤ x0C := by linarith [x0C_gt]
  have ht0_nn : 0 ≤ t0C := by rw [t0C_eq]; norm_num
  have hI_nn : 0 ≤ ∫ v in (1 : ℝ)..u, (u - v) ^ 3 * (v + 3 * u) / v ^ 3 := by
    refine intervalIntegral.integral_nonneg hu1.le fun v hv => ?_
    have h1 : 0 ≤ u - v := by linarith [hv.2]
    have h2 : 0 ≤ v + 3 * u := by linarith [hv.1]
    have h3 : 0 < v := by linarith [hv.1]
    positivity
  have hI_le : ∫ v in (1 : ℝ)..u, (u - v) ^ 3 * (v + 3 * u) / v ^ 3 ≤
      (u - 1) ^ 4 * (1 + 3 * u) := by
    calc ∫ v in (1 : ℝ)..u, (u - v) ^ 3 * (v + 3 * u) / v ^ 3
        ≤ ∫ _v in (1 : ℝ)..u, (u - 1) ^ 3 * (1 + 3 * u) := by
          have hcont_pos : ContinuousOn (fun v => (u - v) ^ 3 * (v + 3 * u) / v ^ 3) (Set.Icc 1 u) :=
            hcont.neg.congr fun v _ => by simp only [Pi.neg_apply]; ring
          refine intervalIntegral.integral_mono_on hu1.le
            (hcont_pos.intervalIntegrable_of_Icc hu1.le)
            intervalIntegrable_const fun v hv => ?_
          have hv1 : 1 ≤ v := hv.1
          have hvu : v ≤ u := hv.2
          have h1 : (u - v) ^ 3 / v ^ 2 ≤ (u - 1) ^ 3 := by
            refine (div_le_iff₀ (by positivity : 0 < v ^ 2)).mpr ?_
            have ha : (u - v) ^ 3 ≤ (u - 1) ^ 3 := by gcongr
            have hb : 1 ≤ v ^ 2 := by nlinarith
            nlinarith [pow_nonneg (sub_nonneg.mpr hu1.le) 3]
          have h2 : (v + 3 * u) / v ≤ 1 + 3 * u := by
            rw [add_div, div_self (by linarith : v ≠ 0)]
            have : 3 * u / v ≤ 3 * u := div_le_self (by linarith) hv1
            linarith
          have heq : (u - v) ^ 3 * (v + 3 * u) / v ^ 3 =
              ((u - v) ^ 3 / v ^ 2) * ((v + 3 * u) / v) := by
            field_simp [(by linarith : v ≠ 0)]
          rw [heq]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (u - 1) ^ 4 * (1 + 3 * u) := by simp [smul_eq_mul]; ring
  constructor
  · have ht_le : t0C * (u - 1) ≤ x0C := by rw [t0C_eq, x0C_eq]; linarith
    have hpow_nn : 0 ≤ (u - 1) ^ 3 := pow_nonneg (by linarith) 3
    have hstep1 : t0C * ∫ v in (1 : ℝ)..u, (u - v) ^ 3 * (v + 3 * u) / v ^ 3 ≤
        t0C * ((u - 1) ^ 4 * (1 + 3 * u)) := mul_le_mul_of_nonneg_left hI_le ht0_nn
    have hstep2 : t0C * ((u - 1) ^ 4 * (1 + 3 * u)) ≤
        x0C * (u - 1) ^ 3 * (1 + 3 * u) := by
      calc t0C * ((u - 1) ^ 4 * (1 + 3 * u))
          = (t0C * (u - 1)) * ((u - 1) ^ 3 * (1 + 3 * u)) := by ring
        _ ≤ x0C * ((u - 1) ^ 3 * (1 + 3 * u)) :=
            mul_le_mul_of_nonneg_right ht_le (mul_nonneg hpow_nn (by linarith))
        _ = x0C * (u - 1) ^ 3 * (1 + 3 * u) := by ring
    linarith
  · have hpow_nn : 0 ≤ (u - 1) ^ 3 := pow_nonneg (by linarith) 3
    have hx_le : x0C * (1 + 3 * u) ≤ 6 := by rw [x0C_eq]; linarith
    have h1 : x0C * (u - 1) ^ 3 * (1 + 3 * u) ≤ 6 * (u - 1) ^ 3 := by
      calc x0C * (u - 1) ^ 3 * (1 + 3 * u)
          = (x0C * (1 + 3 * u)) * (u - 1) ^ 3 := by ring
        _ ≤ 6 * (u - 1) ^ 3 := mul_le_mul_of_nonneg_right hx_le hpow_nn
    linarith [mul_nonneg ht0_nn hI_nn]

/-- Lemma `lem:scaleintegral` (part 2): `∫_0^1 G(v) dv = (2/5)(A_0 - t_0/6)`. -/
theorem integral_Gfun_Ioo :
    ∫ v in Set.Ioo (0 : ℝ) 1, Gfun v = (2 / 5) * (A0C - t0C / 6) := by
  have hcongr : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      Gfun v = A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2) := fun v hv => by
    rw [Gfun_eq_Jfun_of_mem_Icc hv.1.le hv.2.le]; unfold Jfun; rw [ite_eq_right hv.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hlim : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ v in ε..(1 : ℝ), (A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2)) =
        (2 / 5) * (A0C - t0C / 6) -
          (A0C * ε + BC * (ε ^ 3 * Real.log ε / 3 - ε ^ 3 / 9) +
            CC * ε ^ 3 / 3 + DC * ε ^ 4 / 4 + EC * ε ^ 5 / 5) := by
    intro ε hε0 hε1
    let P (v : ℝ) : ℝ := A0C * v + BC * (v ^ 3 * Real.log v / 3 - v ^ 3 / 9) +
      CC * v ^ 3 / 3 + DC * v ^ 4 / 4 + EC * v ^ 5 / 5
    have hderiv : ∀ v ∈ Set.uIcc ε 1,
        HasDerivAt P (A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2)) v := by
      intro v hv
      rw [Set.uIcc_of_le hε1.le] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hε0 hv.1
      have h1 : HasDerivAt (fun s => A0C * s) A0C v :=
        by simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul A0C
      have h2 : HasDerivAt (fun s => BC * (s ^ 3 * Real.log s / 3 - s ^ 3 / 9))
          (BC * (v ^ 2 * Real.log v)) v := by
        have ha : HasDerivAt (fun s => s ^ 3 * Real.log s / 3)
            ((3 * v ^ 2 * Real.log v + v ^ 3 * v⁻¹) / 3) v := by
          have h := ((hasDerivAt_pow 3 v).mul (Real.hasDerivAt_log hv_pos.ne')).div_const 3
          convert h using 1
        have hb : HasDerivAt (fun s => s ^ 3 / 9) (v ^ 2 / 3) v := by
          have h := (hasDerivAt_pow 3 v).div_const 9
          convert h using 1; push_cast; ring
        convert (ha.sub hb).const_mul BC using 1
        field_simp [hv_pos.ne']; ring
      have h3 : HasDerivAt (fun s => CC * s ^ 3 / 3) (CC * v ^ 2) v := by
        have h := ((hasDerivAt_pow 3 v).const_mul CC).div_const 3
        convert h using 1; push_cast; ring
      have h4 : HasDerivAt (fun s => DC * s ^ 4 / 4) (DC * v ^ 3) v := by
        have h := ((hasDerivAt_pow 4 v).const_mul DC).div_const 4
        convert h using 1; push_cast; ring
      have h5 : HasDerivAt (fun s => EC * s ^ 5 / 5) (EC * v ^ 4) v := by
        have h := ((hasDerivAt_pow 5 v).const_mul EC).div_const 5
        convert h using 1; push_cast; ring
      convert (((h1.add h2).add h3).add h4).add h5 using 1; ring
    have hcont : ContinuousOn (fun v => A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2))
        (Set.Icc ε 1) := by
      refine continuousOn_const.add ((continuousOn_pow 2).mul ?_)
      refine (((continuousOn_const.mul (Real.continuousOn_log.mono fun v (hv : v ∈ Set.Icc ε 1) =>
        (lt_of_lt_of_le hε0 hv.1).ne')).add continuousOn_const).add
        (continuousOn_const.mul continuousOn_id)).add (continuousOn_const.mul (continuousOn_pow 2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hε1.le)]
    simp only [P, one_pow, Real.log_one, mul_zero, zero_div, zero_sub, mul_one]
    unfold BC CC DC EC x0C
    ring
  have hG_int : IntegrableOn (fun v => A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2))
      (Set.Ioo 0 1) volume := by
    have hmeas : AEStronglyMeasurable
        (fun v => A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2))
        (volume.restrict (Set.Ioo 0 1)) :=
      (continuousOn_const.add ((continuousOn_pow 2).mul
        ((((continuousOn_const.mul (Real.continuousOn_log.mono fun v (hv : v ∈ Set.Ioo 0 1) => hv.1.ne')).add
          continuousOn_const).add (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul (continuousOn_pow 2))))).aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := A0C)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [← hcongr v hv, Real.norm_eq_abs, abs_of_nonneg (Gfun_nonneg hv.1.le)]
    exact Gfun_le_A0 hv.1.le
  have htend_L : Tendsto (fun n : ℕ =>
      ∫ v in ((1 : ℝ) / ((n : ℝ) + 2))..(1 : ℝ),
        (A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2)))
      atTop (𝓝 (∫ v in Set.Ioo (0 : ℝ) 1,
        (A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2)))) := by
    have hseq : ∀ n : ℕ,
        ∫ v in ((1 : ℝ) / ((n : ℝ) + 2))..(1 : ℝ),
          (A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2)) =
          ∫ v in Set.Ioo (0 : ℝ) 1,
            (Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1).indicator
              (fun v => A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2)) v := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_left hpos.le),
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlt.le]
    simp_rw [hseq]
    refine tendsto_integral_of_dominated_convergence
      (fun v => ‖A0C + v ^ 2 * (BC * Real.log v + CC + DC * v + EC * v ^ 2)‖) ?_ hG_int.norm ?_ ?_
    · intro n; exact hG_int.aestronglyMeasurable.indicator measurableSet_Ioo
    · intro n
      filter_upwards with v
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hv : v ∈ Set.Ioo (1 / ((n : ℝ) + 2)) 1
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, abs_zero]; exact abs_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      refine tendsto_const_nhds.congr' ?_
      have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      filter_upwards [hε.eventually (gt_mem_nhds hv.1)] with n hn
      rw [Set.indicator_of_mem (show v ∈ Set.Ioo (1 / ((n : ℝ) + 2)) 1 from ⟨hn, hv.2⟩)]
  have htend_R : Tendsto (fun n : ℕ =>
      (2 / 5) * (A0C - t0C / 6) -
        (A0C * (1 / ((n : ℝ) + 2)) +
          BC * ((1 / ((n : ℝ) + 2)) ^ 3 * Real.log (1 / ((n : ℝ) + 2)) / 3 -
            (1 / ((n : ℝ) + 2)) ^ 3 / 9) +
          CC * (1 / ((n : ℝ) + 2)) ^ 3 / 3 +
          DC * (1 / ((n : ℝ) + 2)) ^ 4 / 4 +
          EC * (1 / ((n : ℝ) + 2)) ^ 5 / 5))
      atTop (𝓝 ((2 / 5) * (A0C - t0C / 6))) := by
    have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlog : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) ^ 3 * Real.log (1 / ((n : ℝ) + 2)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)))
          atTop (𝓝 0) := by
        have hc := (Real.continuous_mul_log.tendsto 0).comp hε
        simpa [Function.comp_def] using hc
      have h3 := (hε.pow 2).mul h1
      simpa only [zero_pow two_ne_zero, zero_mul, pow_succ, mul_assoc] using h3
    have hrem : Tendsto (fun n : ℕ =>
        A0C * (1 / ((n : ℝ) + 2)) +
          BC * ((1 / ((n : ℝ) + 2)) ^ 3 * Real.log (1 / ((n : ℝ) + 2)) / 3 -
            (1 / ((n : ℝ) + 2)) ^ 3 / 9) +
          CC * (1 / ((n : ℝ) + 2)) ^ 3 / 3 +
          DC * (1 / ((n : ℝ) + 2)) ^ 4 / 4 +
          EC * (1 / ((n : ℝ) + 2)) ^ 5 / 5) atTop (𝓝 0) := by
      have := ((((hε.const_mul A0C).add
        (((hlog.div_const 3).sub ((hε.pow 3).div_const 9)).const_mul BC)).add
        (((hε.pow 3).const_mul CC).div_const 3)).add
        (((hε.pow 4).const_mul DC).div_const 4)).add
        (((hε.pow 5).const_mul EC).div_const 5)
      simpa using this
    simpa using tendsto_const_nhds.sub hrem
  exact tendsto_nhds_unique (htend_L.congr fun n => hlim _ (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)) htend_R

end DirichletHalfOrder
