module

public import DirichletHalfOrder.SectionRad

/-!
# Radial `phi`–`psi` mixture and `Wfun` / `Fint` lower bounds (`lem:midpoint`, `prop:section`)

This module proves:
* `phi_rad_eq_psi_rad_mix`: for all `m ≥ 1` and `u ≥ 0`,
  `phiRad m u = (4 / 5) * (psiRad m u + m * ∫ s in Ioo 0 1, s ^ 3 * psiRad m (u / s))`.
* `indicator_phiRad_Esigma_nonneg`: for all `m ≥ 1`, `c > 0`,
  `0 ≤ ∫ δ, ‖chiHat D δ‖² * (phiRad m 0 + phiRad m (c * ‖δ‖) - 2 * Esigma (fun s => phiRad m (s * c * ‖δ‖)))`.
* `indicator_Wfun_nonneg`:
  `0 ≤ ∫ δ, ‖chiHat D δ‖² * ∫_{‖y‖ < 1} √(1 - ‖y‖²)³ * Wfun (‖δ‖ / (a0C * √(1 - ‖y‖²)))`.
* `indicator_Fint_ge_sectionRem`:
  `gammaC * sectionRem m D ≤ ((2π)^m)⁻¹ * ∫ δ, ‖chiHat D δ‖² * ∫_{‖y‖ < 1} √(1 - ‖y‖²)³ * Fint (‖δ‖ / √(1 - ‖y‖²))`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Topology InnerProductSpace

namespace DirichletHalfOrder

private lemma ae_prod_of_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ z ∂(μ.prod ν), p z.1 :=
  Measure.quasiMeasurePreserving_fst.ae hp

private lemma ae_prod_of_ae_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : β → Prop}
    (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ z ∂(μ.prod ν), p z.2 :=
  Measure.quasiMeasurePreserving_snd.ae hp

/-- Common nonnegative kernel `(1 - x)_+² (1 + 2 x)` appearing in both `(4 - θ) φ` and `(5 - θ) ψ`. -/
def thetaH (x : ℝ) : ℝ := max (1 - x) 0 ^ 2 * (1 + 2 * x)

theorem thetaH_nonneg {x : ℝ} (_hx : 0 ≤ x) : 0 ≤ thetaH x :=
  mul_nonneg (sq_nonneg _) (by linarith)

theorem thetaH_eq_zero_of_ge_one {x : ℝ} (hx : 1 ≤ x) : thetaH x = 0 := by
  unfold thetaH; rw [max_eq_right (by linarith)]; simp

theorem thetaH_le_one {x : ℝ} (hx : 0 ≤ x) : thetaH x ≤ 1 := by
  by_cases h1 : 1 ≤ x
  · rw [thetaH_eq_zero_of_ge_one h1]; norm_num
  · push Not at h1; unfold thetaH
    rw [max_eq_left (by linarith)]
    have : (1 - x) ^ 2 * (1 + 2 * x) = 1 - 3 * x ^ 2 + 2 * x ^ 3 := by ring
    rw [this]; nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - 2 * x by linarith)]

theorem thetaH_continuous : Continuous thetaH := by
  unfold thetaH; fun_prop

/-- 1D FTC identity 1: `φ(x) = 4 ∫_0^1 w³ θH(x / w) dw` for all `x ≥ 0`. -/
theorem phiFun_eq_thetaH_int {x : ℝ} (hx : 0 ≤ x) :
    phiFun x = 4 * ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * thetaH (x / w) := by
  by_cases hx1 : 1 ≤ x
  · rw [phiFun_eq_zero_of_ge_one hx1]
    have hz : ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * thetaH (x / w) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun w hw => by
        rw [thetaH_eq_zero_of_ge_one ((one_le_div hw.1).mpr (hw.2.le.trans hx1)), mul_zero]
    rw [hz, mul_zero]
  · push Not at hx1
    have hlo : ∫ w in Set.Ioo (0 : ℝ) x, w ^ 3 * thetaH (x / w) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun w hw => by
        rw [thetaH_eq_zero_of_ge_one ((one_le_div hw.1).mpr hw.2.le), mul_zero]
    have hsplit : ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * thetaH (x / w) =
        ∫ w in Set.Ioc x 1, w ^ 3 * thetaH (x / w) := by
      have hae : ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * thetaH (x / w) =
          ∫ w in Set.Ioc (0 : ℝ) 1, w ^ 3 * thetaH (x / w) := setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [hae, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          (a := 0) (b := x) (c := 1)
          (by
            have h0 : ∫ w in Set.Ioc (0 : ℝ) x, ‖w ^ 3 * thetaH (x / w)‖ = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun w hw => by
                rw [thetaH_eq_zero_of_ge_one ((one_le_div hw.1).mpr hw.2), mul_zero, norm_zero]
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
              ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (0 : ℝ)) (hC := eNorm_ne_top)).congr_fun
                (fun w hw => by rw [thetaH_eq_zero_of_ge_one ((one_le_div hw.1).mpr hw.2), mul_zero])
                measurableSet_Ioc))
          (by
            refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx1.le).mpr ?_
            have hcont : ContinuousOn (fun w : ℝ => (w - x) ^ 2 * (w + 2 * x)) (Set.Icc x 1) :=
              by fun_prop
            refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
              (fun w hw => ?_) measurableSet_Ioc
            have hw_pos : 0 < w := lt_of_le_of_lt hx hw.1
            unfold thetaH; rw [max_eq_left (by rw [sub_nonneg]; exact (div_le_one hw_pos).mpr hw.1.le)]
            field_simp [hw_pos.ne'])]
      have h0 : ∫ w in (0 : ℝ)..x, w ^ 3 * thetaH (x / w) = 0 := by
        rw [intervalIntegral.integral_of_le hx, ← setIntegral_congr_set Ioo_ae_eq_Ioc, hlo]
      rw [h0, zero_add, intervalIntegral.integral_of_le hx1.le]
    rw [hsplit]
    have hcongr : ∫ w in Set.Ioc x 1, w ^ 3 * thetaH (x / w) =
        ∫ w in Set.Ioc x 1, (w - x) ^ 2 * (w + 2 * x) :=
      setIntegral_congr_fun measurableSet_Ioc fun w hw => by
        have hw_pos : 0 < w := lt_of_le_of_lt hx hw.1
        unfold thetaH; rw [max_eq_left (by rw [sub_nonneg]; exact (div_le_one hw_pos).mpr hw.1.le)]
        field_simp [hw_pos.ne']
    rw [hcongr, ← intervalIntegral.integral_of_le hx1.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ => (w - x) ^ 3 * (w + 3 * x) / 4)
      (f' := fun w : ℝ => (w - x) ^ 2 * (w + 2 * x))
      (a := x) (b := 1)
      (fun w _ => by
        have h1 : HasDerivAt (fun w : ℝ => (w - x) ^ 3) (3 * (w - x) ^ 2) w := by
          have ha : HasDerivAt (fun w : ℝ => w - x) 1 w := (hasDerivAt_id w).sub_const x
          have hp := ha.pow 3
          exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun w : ℝ => w + 3 * x) 1 w := (hasDerivAt_id w).add_const _
        exact ((h1.mul h2).div_const 4).congr_deriv (by ring))
      ((by fun_prop : Continuous fun w : ℝ => (w - x) ^ 2 * (w + 2 * x)).intervalIntegrable x 1)
    rw [hftc]; unfold phiFun; rw [max_eq_left (by linarith)]; ring

/-- 1D FTC identity 2: for `0 ≤ r < 1` and `u ≥ 0`,
`√(1 - r²)⁵ * ψ(u / √(1 - r²)) = 5 ∫_r^1 s * √(s² - r²)³ * θH(u / √(s² - r²)) ds`. -/
theorem psiFun_eq_thetaH_int {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : 0 ≤ u) :
    Real.sqrt (1 - r ^ 2) ^ 5 * psiFun (u / Real.sqrt (1 - r ^ 2)) =
    5 * ∫ s in Set.Ioo r 1, s * Real.sqrt (s ^ 2 - r ^ 2) ^ 3 *
      thetaH (u / Real.sqrt (s ^ 2 - r ^ 2)) := by
  have hk_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  by_cases hge : Real.sqrt (1 - r ^ 2) ≤ u
  · rw [psiFun_eq_zero_of_ge_one ((one_le_div hk_pos).mpr hge), mul_zero]
    have hz : ∫ s in Set.Ioo r 1, s * Real.sqrt (s ^ 2 - r ^ 2) ^ 3 *
        thetaH (u / Real.sqrt (s ^ 2 - r ^ 2)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        have hks : 0 < Real.sqrt (s ^ 2 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hr0])
        have hle : Real.sqrt (s ^ 2 - r ^ 2) ≤ u :=
          (Real.sqrt_le_sqrt (by nlinarith [hs.2, hs.1, hr0])).trans hge
        rw [thetaH_eq_zero_of_ge_one ((one_le_div hks).mpr hle), mul_zero]
    rw [hz, mul_zero]
  · push Not at hge
    set s0 : ℝ := Real.sqrt (r ^ 2 + u ^ 2)
    have hs0_ge : r ≤ s0 := by
      have := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := r ^ 2) (sq_nonneg u))
      rwa [Real.sqrt_sq hr0] at this
    have hs0_lt : s0 < 1 := by
      have hsq : u ^ 2 < 1 - r ^ 2 := by
        have := pow_lt_pow_left₀ hge hu (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by nlinarith)] at this
      calc Real.sqrt (r ^ 2 + u ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
        _ = 1 := Real.sqrt_one
    have hsplit : ∫ s in Set.Ioo r 1, s * Real.sqrt (s ^ 2 - r ^ 2) ^ 3 *
          thetaH (u / Real.sqrt (s ^ 2 - r ^ 2)) =
        ∫ s in Set.Ioc s0 1, s * (Real.sqrt (s ^ 2 - r ^ 2) - u) ^ 2 *
          (Real.sqrt (s ^ 2 - r ^ 2) + 2 * u) := by
      have hae : ∫ s in Set.Ioo r 1, s * Real.sqrt (s ^ 2 - r ^ 2) ^ 3 *
            thetaH (u / Real.sqrt (s ^ 2 - r ^ 2)) =
          ∫ s in Set.Ioc r 1, s * Real.sqrt (s ^ 2 - r ^ 2) ^ 3 *
            thetaH (u / Real.sqrt (s ^ 2 - r ^ 2)) := setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [hae, ← intervalIntegral.integral_of_le hr1.le,
        ← intervalIntegral.integral_add_adjacent_intervals (a := r) (b := s0) (c := 1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0_ge).mpr
            ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (0 : ℝ)) (hC := eNorm_ne_top)).congr_fun
              (fun s hs => by
                have hks : 0 < Real.sqrt (s ^ 2 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hr0])
                have hle : Real.sqrt (s ^ 2 - r ^ 2) ≤ u := by
                  have hsq : s ^ 2 - r ^ 2 ≤ u ^ 2 := by
                    have h1 : s ^ 2 ≤ r ^ 2 + u ^ 2 := by
                      have := pow_le_pow_left₀ (by linarith [hs.1]) hs.2 2
                      rwa [Real.sq_sqrt (by positivity)] at this
                    linarith
                  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hu)
                rw [thetaH_eq_zero_of_ge_one ((one_le_div hks).mpr hle), mul_zero])
              measurableSet_Ioc))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0_lt.le).mpr
            (((by fun_prop : Continuous fun s : ℝ =>
              s * (Real.sqrt (s ^ 2 - r ^ 2) - u) ^ 2 *
                (Real.sqrt (s ^ 2 - r ^ 2) + 2 * u)).continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self).congr_fun (fun s hs => by
                have hgt : u < Real.sqrt (s ^ 2 - r ^ 2) := by
                  have h1 : r ^ 2 + u ^ 2 < s ^ 2 := by
                    have := pow_lt_pow_left₀ hs.1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
                    rwa [Real.sq_sqrt (by positivity)] at this
                  exact (Real.sqrt_sq hu).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith))
                have hks : 0 < Real.sqrt (s ^ 2 - r ^ 2) := lt_of_le_of_lt hu hgt
                unfold thetaH; rw [max_eq_left (by rw [sub_nonneg]; exact (div_le_one hks).mpr hgt.le)]
                field_simp [hks.ne']) measurableSet_Ioc))]
      have h0 : ∫ s in r..s0, s * Real.sqrt (s ^ 2 - r ^ 2) ^ 3 *
          thetaH (u / Real.sqrt (s ^ 2 - r ^ 2)) = 0 := by
        rw [intervalIntegral.integral_of_le hs0_ge]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hks : 0 < Real.sqrt (s ^ 2 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hr0])
        have hle : Real.sqrt (s ^ 2 - r ^ 2) ≤ u := by
          have h1 : s ^ 2 ≤ r ^ 2 + u ^ 2 := by
            have := pow_le_pow_left₀ (by linarith [hs.1]) hs.2 2
            rwa [Real.sq_sqrt (by positivity)] at this
          exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hu)
        rw [thetaH_eq_zero_of_ge_one ((one_le_div hks).mpr hle), mul_zero]
      rw [h0, zero_add, intervalIntegral.integral_of_le hs0_lt.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hgt : u < Real.sqrt (s ^ 2 - r ^ 2) := by
        have h1 : r ^ 2 + u ^ 2 < s ^ 2 := by
          have := pow_lt_pow_left₀ hs.1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (by positivity)] at this
        exact (Real.sqrt_sq hu).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith))
      have hks : 0 < Real.sqrt (s ^ 2 - r ^ 2) := lt_of_le_of_lt hu hgt
      unfold thetaH; rw [max_eq_left (by rw [sub_nonneg]; exact (div_le_one hks).mpr hgt.le)]
      field_simp [hks.ne']
    rw [hsplit, ← intervalIntegral.integral_of_le hs0_lt.le]
    let K (s : ℝ) : ℝ := Real.sqrt (s ^ 2 - r ^ 2)
    have hK_val0 : K s0 = u := by
      simp only [K, s0, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r ^ 2 + u ^ 2),
        add_sub_cancel_left, Real.sqrt_sq hu]
    let F (s : ℝ) : ℝ := (K s - u) ^ 3 * (K s ^ 2 + 3 * u * K s + u ^ 2) / 5
    have hF_cont : ContinuousOn F (Set.Icc s0 1) := by unfold F K; fun_prop
    have hF_deriv : ∀ s ∈ Set.Ioo s0 1,
        HasDerivAt F (s * (K s - u) ^ 2 * (K s + 2 * u)) s := fun s hs => by
      have hs_gt : r < s := lt_of_le_of_lt hs0_ge hs.1
      have hpos : 0 < s ^ 2 - r ^ 2 := by nlinarith [hr0]
      have hK_pos' : 0 < K s := Real.sqrt_pos.mpr hpos
      have hdK : HasDerivAt K (s / K s) s := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - r ^ 2) (2 * s) s :=
          ((hasDerivAt_pow 2 s).sub_const _).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sqrt hpos.ne').comp s h1).congr_deriv (by
          dsimp only [K]; field_simp [hK_pos'.ne'])
      have hpoly : HasDerivAt (fun t : ℝ => (t - u) ^ 3 * (t ^ 2 + 3 * u * t + u ^ 2) / 5)
          (K s * (K s - u) ^ 2 * (K s + 2 * u)) (K s) := by
        have h1 : HasDerivAt (fun t : ℝ => (t - u) ^ 3) (3 * (K s - u) ^ 2) (K s) := by
          have ha : HasDerivAt (fun t : ℝ => t - u) 1 (K s) := (hasDerivAt_id (K s)).sub_const u
          exact ((ha.pow 3).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + 3 * u * t + u ^ 2) (2 * K s + 3 * u) (K s) :=
          (((hasDerivAt_pow 2 (K s)).add ((hasDerivAt_id (K s)).const_mul (3 * u))).add_const _).congr_deriv
            (by ring)
        exact ((h1.mul h2).div_const 5).congr_deriv (by ring)
      exact (hpoly.comp s hdK).congr_deriv (by field_simp [hK_pos'.ne'])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0_lt.le hF_cont hF_deriv
      ((by unfold K; fun_prop : Continuous fun s : ℝ =>
        s * (K s - u) ^ 2 * (K s + 2 * u)).intervalIntegrable s0 1)
    rw [hftc]
    have hF0 : F s0 = 0 := by simp [F, hK_val0]
    rw [hF0, sub_zero]
    unfold F K psiFun
    rw [show 1 ^ 2 - r ^ 2 = 1 - r ^ 2 by ring,
      max_eq_left (by rw [sub_nonneg]; exact (div_le_one hk_pos).mpr hge.le)]
    field_simp [hk_pos.ne']

/-- Auxiliary radial kernel `H_m(v) = ∫_{‖w‖ < 1} √(1 - ‖w‖²)³ θH(v / √(1 - ‖w‖²)) dw`. -/
noncomputable def hRad (m : ℕ) (v : ℝ) : ℝ :=
  ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
    Real.sqrt (1 - ‖w‖ ^ 2) ^ 3 * thetaH (v / Real.sqrt (1 - ‖w‖ ^ 2))

theorem hRad_nonneg (m : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ hRad m v :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun w _ =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (thetaH_nonneg (div_nonneg hv (Real.sqrt_nonneg _)))

theorem hRad_eq_zero_of_ge_one (m : ℕ) {v : ℝ} (hv : 1 ≤ v) : hRad m v = 0 := by
  unfold hRad
  refine setIntegral_eq_zero_of_forall_eq_zero fun w _ => ?_
  have hs_le : Real.sqrt (1 - ‖w‖ ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖w‖])).trans_eq Real.sqrt_one
  by_cases hs0 : Real.sqrt (1 - ‖w‖ ^ 2) = 0
  · simp [hs0]
  · have hs_pos : 0 < Real.sqrt (1 - ‖w‖ ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    rw [thetaH_eq_zero_of_ge_one ((one_le_div hs_pos).mpr (hs_le.trans hv)), mul_zero]

theorem hRad_le_vol (m : ℕ) {v : ℝ} (hv : 0 ≤ v) : hRad m v ≤ unitBallVolume (m - 1) := by
  unfold hRad
  have hint : IntegrableOn (fun w : EuclideanSpace ℝ (Fin (m - 1)) =>
      Real.sqrt (1 - ‖w‖ ^ 2) ^ 3 * thetaH (v / Real.sqrt (1 - ‖w‖ ^ 2))) (Metric.ball 0 1) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := eNorm_ne_top)).mono'
      (by
        have hsqrt : Measurable (fun w : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖w‖ ^ 2)) :=
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
        exact ((hsqrt.pow_const 3).mul (thetaH_continuous.measurable.comp
          (measurable_const.div hsqrt))).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)
          (thetaH_nonneg (div_nonneg hv (Real.sqrt_nonneg _))))]
        have h1 : Real.sqrt (1 - ‖w‖ ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖w‖])).trans_eq Real.sqrt_one
        exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
          (thetaH_le_one (div_nonneg hv (Real.sqrt_nonneg _)))).trans
          (pow_le_one₀ (Real.sqrt_nonneg _) h1))
  have hmono := setIntegral_mono_on hint
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := eNorm_ne_top))
    Metric.isOpen_ball.measurableSet fun w _ => by
      have h1 : Real.sqrt (1 - ‖w‖ ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖w‖])).trans_eq Real.sqrt_one
      exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
        (thetaH_le_one (div_nonneg hv (Real.sqrt_nonneg _)))).trans
        (pow_le_one₀ (Real.sqrt_nonneg _) h1)
  simpa [unitBallVolume, Measure.real_def] using hmono

private theorem psiFun_le_one' {x : ℝ} (hx : 0 ≤ x) : psiFun x ≤ 1 := by
  by_cases h : 1 ≤ x
  · exact (psiFun_eq_zero_of_ge_one h).le.trans zero_le_one
  · push Not at h; unfold psiFun; rw [max_eq_left (by linarith)]
    have heq : 1 - (1 - x) ^ 3 * (1 + 3 * x + x ^ 2) = x ^ 2 * (5 * (1 - x) + x ^ 3) := by ring
    linarith [mul_nonneg (sq_nonneg x) (by positivity [show 0 ≤ 1 - x by linarith] : 0 ≤ 5 * (1 - x) + x ^ 3)]

private theorem psiRad_le_vol (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    psiRad m v ≤ unitBallVolume (m - 1) := by
  unfold psiRad
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (m - 1)),
      Real.sqrt (1 - ‖y‖ ^ 2) ^ 5 * psiFun (v / Real.sqrt (1 - ‖y‖ ^ 2)) ≤ 1 := fun y =>
    (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 5)
      (psiFun_le_one' (div_nonneg hv (Real.sqrt_nonneg _)))).trans
      (pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
      Real.sqrt (1 - ‖y‖ ^ 2) ^ 5 * psiFun (v / Real.sqrt (1 - ‖y‖ ^ 2)))
      (Metric.ball 0 1) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := eNorm_ne_top)).mono'
      (by
        have hsqrt : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
        have hpc : Continuous psiFun := by unfold psiFun; fun_prop
        exact ((hsqrt.pow_const 5).mul (hpc.measurable.comp (measurable_const.div hsqrt))).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 5)
          (psiFun_nonneg (div_nonneg hv (Real.sqrt_nonneg _))))]
        exact hpt y)
  simpa [unitBallVolume, Measure.real_def] using
    setIntegral_mono_on hint (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := eNorm_ne_top))
      Metric.isOpen_ball.measurableSet fun y _ => hpt y
theorem phiRad_eq_hRad_int (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    phiRad m u = 4 * ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * hRad m (u / w) := by
  unfold phiRad hRad
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin (m - 1)) × ℝ =>
      Real.sqrt (1 - ‖p.1‖ ^ 2) ^ 3 * (p.2 ^ 3 * thetaH (u / p.2 / Real.sqrt (1 - ‖p.1‖ ^ 2))))
      ((volume.restrict (Metric.ball 0 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hi1 : Integrable (fun _ : EuclideanSpace ℝ (Fin (m - 1)) => (1 : ℝ))
        (volume.restrict (Metric.ball 0 1)) :=
      integrableOn_const (hs := measure_ball_lt_top.ne) (hC := eNorm_ne_top)
    have hi2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := eNorm_ne_top)
    refine (hi1.mul_prod hi2).mono' ?_ ?_
    · have hsq : Measurable (fun p : EuclideanSpace ℝ (Fin (m - 1)) × ℝ => Real.sqrt (1 - ‖p.1‖ ^ 2)) :=
        (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2))).measurable
      exact ((hsq.pow_const 3).mul ((measurable_snd.pow_const 3).mul
        (thetaH_continuous.measurable.comp ((measurable_const.div measurable_snd).div hsq)))).aestronglyMeasurable
    · filter_upwards [ae_prod_of_ae_fst (ae_restrict_mem Metric.isOpen_ball.measurableSet),
        ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)] with p _ hp2
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)
        (mul_nonneg (pow_nonneg hp2.1.le 3) (thetaH_nonneg (div_nonneg (div_nonneg hu hp2.1.le) (Real.sqrt_nonneg _))))),
        one_mul]
      have h1 : Real.sqrt (1 - ‖p.1‖ ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖p.1‖])).trans_eq Real.sqrt_one
      have h2 : p.2 ^ 3 ≤ 1 := pow_le_one₀ hp2.1.le hp2.2.le
      have h3 := thetaH_le_one (div_nonneg (div_nonneg hu hp2.1.le) (Real.sqrt_nonneg (1 - ‖p.1‖ ^ 2)))
      exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
        ((mul_le_of_le_one_right (pow_nonneg hp2.1.le 3) h3).trans h2)).trans
        (pow_le_one₀ (Real.sqrt_nonneg _) h1)
  calc ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (u / Real.sqrt (1 - ‖y‖ ^ 2))
      = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          4 * ∫ w in Set.Ioo (0 : ℝ) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (w ^ 3 * thetaH (u / w / Real.sqrt (1 - ‖y‖ ^ 2))) :=
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => by
          have h := phiFun_eq_thetaH_int (div_nonneg hu (Real.sqrt_nonneg (1 - ‖y‖ ^ 2)))
          change Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFun (u / Real.sqrt (1 - ‖y‖ ^ 2)) = _
          rw [h, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, ← integral_const_mul]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun w _ => ?_
          rw [div_div, div_div, mul_comm w]
    _ = 4 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          ∫ w in Set.Ioo (0 : ℝ) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (w ^ 3 * thetaH (u / w / Real.sqrt (1 - ‖y‖ ^ 2))) :=
        integral_const_mul _ _
    _ = 4 * ∫ w in Set.Ioo (0 : ℝ) 1,
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (w ^ 3 * thetaH (u / w / Real.sqrt (1 - ‖y‖ ^ 2))) := by
        rw [MeasureTheory.integral_integral_swap hprod]
    _ = 4 * ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * hRad m (u / w) := by
        congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun w _ => ?_
        rw [show (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (w ^ 3 * thetaH (u / w / Real.sqrt (1 - ‖y‖ ^ 2)))) =
          fun y => w ^ 3 * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * thetaH (u / w / Real.sqrt (1 - ‖y‖ ^ 2))) by
            ext y; ring, integral_const_mul]; rfl

theorem psiRad_eq_hRad_int {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    psiRad m u = 5 * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (m + 3) * hRad m (u / s) := by
  unfold psiRad hRad
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin (m - 1)) × ℝ =>
      if ‖p.1‖ < p.2 then
        p.2 * Real.sqrt (p.2 ^ 2 - ‖p.1‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (p.2 ^ 2 - ‖p.1‖ ^ 2))
      else 0)
      ((volume.restrict (Metric.ball 0 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hi1 : Integrable (fun _ : EuclideanSpace ℝ (Fin (m - 1)) => (1 : ℝ))
        (volume.restrict (Metric.ball 0 1)) :=
      integrableOn_const (hs := measure_ball_lt_top.ne) (hC := eNorm_ne_top)
    have hi2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := eNorm_ne_top)
    refine (hi1.mul_prod hi2).mono' ?_ ?_
    · have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin (m - 1)) × ℝ =>
          if ‖p.1‖ < p.2 then
            p.2 * Real.sqrt (p.2 ^ 2 - ‖p.1‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (p.2 ^ 2 - ‖p.1‖ ^ 2))
          else 0) := by
        have hsqrt : Measurable (fun p : EuclideanSpace ℝ (Fin (m - 1)) × ℝ =>
            Real.sqrt (p.2 ^ 2 - ‖p.1‖ ^ 2)) :=
          (Real.continuous_sqrt.comp ((continuous_snd.pow 2).sub
            ((continuous_norm.comp continuous_fst).pow 2))).measurable
        exact Measurable.ite (measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd)
          ((measurable_snd.mul (hsqrt.pow_const 3)).mul (thetaH_continuous.measurable.comp (measurable_const.div hsqrt)))
          measurable_const
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_prod_of_ae_fst (ae_restrict_mem Metric.isOpen_ball.measurableSet),
        ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)] with p _ hp2
      split_ifs with hlt
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp2.1.le (pow_nonneg (Real.sqrt_nonneg _) 3))
          (thetaH_nonneg (div_nonneg hu (Real.sqrt_nonneg _)))), one_mul]
        have hs1 : p.2 ≤ 1 := hp2.2.le
        have hsq1 : Real.sqrt (p.2 ^ 2 - ‖p.1‖ ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖p.1‖, hp2.1])).trans_eq Real.sqrt_one
        have ht1 := thetaH_le_one (div_nonneg hu (Real.sqrt_nonneg (p.2 ^ 2 - ‖p.1‖ ^ 2)))
        exact (mul_le_of_le_one_right (mul_nonneg hp2.1.le (pow_nonneg (Real.sqrt_nonneg _) 3)) ht1).trans
          ((mul_le_of_le_one_right hp2.1.le (pow_le_one₀ (Real.sqrt_nonneg _) hsq1)).trans hs1)
      · simp
  calc ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 5 * psiFun (u / Real.sqrt (1 - ‖y‖ ^ 2))
      = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          5 * ∫ s in Set.Ioo (0 : ℝ) 1,
            if ‖y‖ < s then
              s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))
            else 0 :=
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => by
          have hyn : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          rw [psiFun_eq_thetaH_int (norm_nonneg y) hyn hu]
          congr 1
          rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          by_cases hs : s ∈ Set.Ioo ‖y‖ 1
          · have hs0 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (norm_nonneg y) hs.1, hs.2⟩
            simp [Set.indicator_of_mem hs, Set.indicator_of_mem hs0, hs.1]
          · by_cases hs0 : s ∈ Set.Ioo (0 : ℝ) 1
            · have hnot : ¬‖y‖ < s := fun h => hs ⟨h, hs0.2⟩
              simp [Set.indicator_of_notMem hs, Set.indicator_of_mem hs0, hnot]
            · simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs0]
    _ = 5 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          ∫ s in Set.Ioo (0 : ℝ) 1,
            if ‖y‖ < s then
              s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))
            else 0 := integral_const_mul _ _
    _ = 5 * ∫ s in Set.Ioo (0 : ℝ) 1,
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
            if ‖y‖ < s then
              s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))
            else 0 := by rw [MeasureTheory.integral_integral_swap hprod]
    _ = 5 * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (m + 3) *
          ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
            Real.sqrt (1 - ‖w‖ ^ 2) ^ 3 * thetaH (u / s / Real.sqrt (1 - ‖w‖ ^ 2)) := by
        congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hs_pos : 0 < s := hs.1
        have hball : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
            (if ‖y‖ < s then
              s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))
            else 0) =
            ∫ y : EuclideanSpace ℝ (Fin (m - 1)),
              (Metric.ball 0 s).indicator (fun y =>
                s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))) y := by
          rw [← integral_indicator Metric.isOpen_ball.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : ‖y‖ < s
          · have h1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1 := by
              rw [Metric.mem_ball, dist_zero_right]; exact hy.trans hs.2
            have h2 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) s := by
              rwa [Metric.mem_ball, dist_zero_right]
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hy]
          · have h2 : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) s := by
              rwa [Metric.mem_ball, dist_zero_right]
            simp [Set.indicator_of_notMem h2, hy]
        rw [hball]
        have hsc := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m - 1)))))
          (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
            (Metric.ball 0 s).indicator (fun y =>
              s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))) y) s
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m - 1))) = m - 1 :=
          finrank_euclideanSpace_fin
        rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hs_pos (m - 1))), smul_eq_mul] at hsc
        have hchg : ∫ y : EuclideanSpace ℝ (Fin (m - 1)),
            (Metric.ball 0 s).indicator (fun y =>
              s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))) y =
            s ^ (m - 1) * ∫ w : EuclideanSpace ℝ (Fin (m - 1)),
              (Metric.ball 0 s).indicator (fun y =>
                s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))) (s • w) := by
          rw [hsc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs_pos.ne'), one_mul]
        rw [hchg]
        have heq_w : ∫ w : EuclideanSpace ℝ (Fin (m - 1)),
            (Metric.ball 0 s).indicator (fun y =>
              s * Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ^ 3 * thetaH (u / Real.sqrt (s ^ 2 - ‖y‖ ^ 2))) (s • w) =
            ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
              s ^ 4 * (Real.sqrt (1 - ‖w‖ ^ 2) ^ 3 * thetaH (u / s / Real.sqrt (1 - ‖w‖ ^ 2))) := by
          rw [← integral_indicator Metric.isOpen_ball.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          have hmem : s • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) s ↔
              w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1 := by
            simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
            exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
          by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1
          · dsimp only
            rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw,
              norm_smul, Real.norm_of_nonneg hs_pos.le,
              show s ^ 2 - (s * ‖w‖) ^ 2 = s ^ 2 * (1 - ‖w‖ ^ 2) by ring,
              Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le,
              div_div, show s * Real.sqrt (1 - ‖w‖ ^ 2) = s * Real.sqrt (1 - ‖w‖ ^ 2) from rfl]
            ring
          · dsimp only
            rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
        rw [heq_w, integral_const_mul, ← mul_assoc, ← pow_add,
          show (m - 1) + 4 = m + 3 by omega]

/-- **Exact radial mixture identity (`lem:midpoint`):**
`Φ_m(u) = (4 / 5) * (Ψ_m(u) + m * ∫_0^1 s³ Ψ_m(u / s) ds)` for all `m ≥ 1` and `u ≥ 0`. -/
theorem phi_rad_eq_psi_rad_mix {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    phiRad m u = (4 / 5 : ℝ) * (psiRad m u +
      (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiRad m (u / t)) := by
  have hswap : (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiRad m (u / t) =
      5 * ∫ w in Set.Ioo (0 : ℝ) 1, (w ^ 3 - w ^ (m + 3)) * hRad m (u / w) := by
    have hstep1 : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiRad m (u / t) =
        5 * ∫ t in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
          if w < t then t ^ (-(m : ℤ) - 1) * (w ^ (m + 3) * hRad m (u / w)) else 0 := by
      have heq_t : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiRad m (u / t) =
          ∫ t in Set.Ioo (0 : ℝ) 1, 5 * ∫ w in Set.Ioo (0 : ℝ) 1,
            if w < t then t ^ (-(m : ℤ) - 1) * (w ^ (m + 3) * hRad m (u / w)) else 0 :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht => by
          have ht_pos : 0 < t := ht.1
          rw [psiRad_eq_hRad_int hm (div_nonneg hu ht_pos.le), ← mul_assoc,
            mul_comm (t ^ 3) 5, mul_assoc]
          congr 1
          rw [← integral_const_mul]
          have hsc := Measure.integral_comp_mul_left
            (fun w : ℝ => (Set.Ioo (0 : ℝ) t).indicator
              (fun w => (w / t) ^ (m + 3) * hRad m (u / w)) w) t
          rw [abs_of_pos (inv_pos.mpr ht_pos), smul_eq_mul] at hsc
          have hlhs : ∫ s in Set.Ioo (0 : ℝ) 1, t ^ 3 * (s ^ (m + 3) * hRad m (u / t / s)) =
              t ^ 3 * ∫ s : ℝ, (Set.Ioo (0 : ℝ) t).indicator
                (fun w => (w / t) ^ (m + 3) * hRad m (u / w)) (t * s) := by
            rw [integral_const_mul]; congr 1
            rw [← integral_indicator measurableSet_Ioo]
            refine integral_congr_ae (Eventually.of_forall fun s => ?_)
            have hmem : t * s ∈ Set.Ioo (0 : ℝ) t ↔ s ∈ Set.Ioo (0 : ℝ) 1 := by
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
            by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
            · dsimp only; rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hmem.mpr hs),
                mul_div_cancel_left₀ s ht_pos.ne', div_div]
            · dsimp only; rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hmem.mp hs)]
          rw [hlhs, hsc, ← mul_assoc,
            show t ^ 3 * t⁻¹ = t ^ 2 by field_simp [ht_pos.ne'],
            ← integral_indicator measurableSet_Ioo, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          dsimp only
          by_cases hw : w ∈ Set.Ioo (0 : ℝ) 1
          · rw [Set.indicator_of_mem hw]
            by_cases hwt : w < t
            · have hwm : w ∈ Set.Ioo (0 : ℝ) t := ⟨hw.1, hwt⟩
              rw [Set.indicator_of_mem hwm, ite_eq_left hwt, div_pow, zpow_sub₀ ht_pos.ne',
                zpow_neg, zpow_natCast, zpow_one]
              have hne : t ^ (m + 3) ≠ 0 := pow_ne_zero _ ht_pos.ne'
              have hne' : t ^ m ≠ 0 := pow_ne_zero _ ht_pos.ne'
              field_simp [ht_pos.ne', hne, hne']; ring
            · have hwm : w ∉ Set.Ioo (0 : ℝ) t := fun h => hwt h.2
              rw [Set.indicator_of_notMem hwm, ite_eq_right hwt, mul_zero]
          · have hwm : w ∉ Set.Ioo (0 : ℝ) t := fun h => hw ⟨h.1, h.2.trans ht.2⟩
            rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hwm, mul_zero]
      rw [heq_t, integral_const_mul]
    rw [hstep1, ← mul_assoc, mul_comm (m : ℝ) 5, mul_assoc]; congr 1
    have hprod : Integrable (fun p : ℝ × ℝ =>
        if p.2 < p.1 then p.1 ^ (-(m : ℤ) - 1) * (p.2 ^ (m + 3) * hRad m (u / p.2)) else 0)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      have hi : Integrable (fun _ : ℝ => unitBallVolume (m - 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := eNorm_ne_top)
      have hi2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := eNorm_ne_top)
      refine (hi.mul_prod hi2).mono' ?_ ?_
      · have hmeas_h : Measurable (fun w : ℝ => hRad m (u / w)) := by
          unfold hRad
          have hsqrt : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) =>
              Real.sqrt (1 - ‖q.2‖ ^ 2)) :=
            (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).measurable
          exact (Measurable.stronglyMeasurable ((hsqrt.pow_const 3).mul
            (thetaH_continuous.measurable.comp ((measurable_const.div measurable_fst).div hsqrt)))).integral_prod_right.measurable
        exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          ((measurable_fst.pow_const (-(m : ℤ) - 1)).mul
            ((measurable_snd.pow_const (m + 3)).mul (hmeas_h.comp measurable_snd)))
          measurable_const).aestronglyMeasurable
      · filter_upwards [ae_prod_of_ae_fst (ae_restrict_mem measurableSet_Ioo),
          ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)] with p hp1 hp2
        split_ifs with hlt
        · have hnn : 0 ≤ p.1 ^ (-(m : ℤ) - 1) * (p.2 ^ (m + 3) * hRad m (u / p.2)) :=
            mul_nonneg (zpow_nonneg hp1.1.le _)
              (mul_nonneg (pow_nonneg hp2.1.le _) (hRad_nonneg m (div_nonneg hu hp2.1.le)))
          rw [Real.norm_of_nonneg hnn, mul_one]
          have hpow_le : p.1 ^ (-(m : ℤ) - 1) * p.2 ^ (m + 3) ≤ p.2 ^ 2 := by
            rw [zpow_sub₀ hp1.1.ne', zpow_neg, zpow_natCast, zpow_one]
            have h1 : p.2 ^ (m + 1) ≤ p.1 ^ (m + 1) := pow_le_pow_left₀ hp2.1.le hlt.le (m + 1)
            calc (p.1 ^ m)⁻¹ / p.1 * p.2 ^ (m + 3)
                = p.2 ^ 2 * (p.2 ^ (m + 1) / p.1 ^ (m + 1)) := by
                  have hne1 : p.1 ^ m ≠ 0 := pow_ne_zero _ hp1.1.ne'
                  field_simp [hp1.1.ne', hne1]; ring
              _ ≤ p.2 ^ 2 * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (pow_pos hp1.1 _)).mpr h1) (sq_nonneg _)
              _ = p.2 ^ 2 := mul_one _
          calc p.1 ^ (-(m : ℤ) - 1) * (p.2 ^ (m + 3) * hRad m (u / p.2))
              = (p.1 ^ (-(m : ℤ) - 1) * p.2 ^ (m + 3)) * hRad m (u / p.2) := by ring
            _ ≤ p.2 ^ 2 * unitBallVolume (m - 1) := mul_le_mul hpow_le
                (hRad_le_vol m (div_nonneg hu hp2.1.le))
                (hRad_nonneg m (div_nonneg hu hp2.1.le)) (sq_nonneg _)
            _ ≤ 1 * unitBallVolume (m - 1) := mul_le_mul_of_nonneg_right
                (pow_le_one₀ hp2.1.le hp2.2.le) (by unfold unitBallVolume; exact ENNReal.toReal_nonneg)
            _ = unitBallVolume (m - 1) := one_mul _
        · rw [norm_zero, mul_one]; unfold unitBallVolume; exact ENNReal.toReal_nonneg
    rw [MeasureTheory.integral_integral_swap hprod, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
    have hw_pos : 0 < w := hw.1
    have hint_t' : ∫ t in Set.Ioo (0 : ℝ) 1,
        (if w < t then t ^ (-(m : ℤ) - 1) * (w ^ (m + 3) * hRad m (u / w)) else 0) =
        (w ^ (m + 3) * hRad m (u / w)) * ∫ t in Set.Ioc w 1, t ^ (-(m : ℤ) - 1) := by
      have hae1 : ∫ t in Set.Ioo (0 : ℝ) 1,
          (if w < t then t ^ (-(m : ℤ) - 1) * (w ^ (m + 3) * hRad m (u / w)) else 0) =
          ∫ t in Set.Ioc (0 : ℝ) 1,
          (if w < t then t ^ (-(m : ℤ) - 1) * (w ^ (m + 3) * hRad m (u / w)) else 0) :=
        setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [hae1, ← integral_const_mul, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
      · by_cases hwt : w < t
        · simp [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Set.Ioc w 1 from ⟨hwt, ht.2⟩),
            hwt, mul_comm]
        · simp [Set.indicator_of_mem ht, Set.indicator_of_notMem (show t ∉ Set.Ioc w 1 from fun h => hwt h.1), hwt]
      · simp [Set.indicator_of_notMem ht,
          Set.indicator_of_notMem (show t ∉ Set.Ioc w 1 from fun h => ht ⟨hw_pos.trans h.1, h.2⟩)]
    rw [hint_t', ← intervalIntegral.integral_of_le hw.2.le]
    have hftc : ∫ t in w..1, t ^ (-(m : ℤ) - 1) = (w ^ m)⁻¹ / (m : ℝ) - 1 / (m : ℝ) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -((t ^ m)⁻¹) / (m : ℝ))
        (f' := fun t : ℝ => t ^ (-(m : ℤ) - 1))
        (a := w) (b := 1)
        (fun t ht => by
          have ht_pos : 0 < t := by
            rw [Set.uIcc_of_le hw.2.le] at ht; exact lt_of_lt_of_le hw_pos ht.1
          have h1 : HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * t ^ (m - 1)) t := hasDerivAt_pow m t
          have h2 := ((h1.inv (pow_ne_zero m ht_pos.ne')).neg).div_const (m : ℝ)
          refine h2.congr_deriv ?_
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          rw [zpow_sub₀ ht_pos.ne', zpow_neg, zpow_natCast, zpow_one]
          have hpow : t ^ m = t ^ (m - 1) * t := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]; rw [pow_succ]
          field_simp [hm_ne, ht_pos.ne', pow_ne_zero (m - 1) ht_pos.ne']
          rw [hpow])
        ((by
          have hc : ContinuousOn (fun t : ℝ => t ^ (-(m : ℤ) - 1)) (Set.Icc w 1) :=
            ContinuousOn.zpow₀ continuousOn_id (-(m : ℤ) - 1) fun t ht =>
              Or.inl (lt_of_lt_of_le hw_pos ht.1).ne'
          exact hc : ContinuousOn (fun t : ℝ => t ^ (-(m : ℤ) - 1)) (Set.Icc w 1)).intervalIntegrable_of_Icc hw.2.le)
      rw [h]; simp; ring
    rw [hftc]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hwm_ne : w ^ m ≠ 0 := pow_ne_zero m hw_pos.ne'
    have hpow : w ^ (m + 3) = w ^ m * w ^ 3 := pow_add w m 3
    field_simp [hm_ne, hwm_ne]; rw [hpow]; ring
  rw [hswap, psiRad_eq_hRad_int hm hu]
  have hi_h : ∀ (f : ℝ → ℝ), Continuous f → (∀ w ∈ Set.Ioo (0 : ℝ) 1, ‖f w‖ ≤ 1) →
      IntegrableOn (fun w : ℝ => f w * hRad m (u / w)) (Set.Ioo (0 : ℝ) 1) volume :=
    fun f hf hbd =>
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := unitBallVolume (m - 1)) (hC := eNorm_ne_top)).mono'
        (by
          have hmeas_h : Measurable (fun w : ℝ => hRad m (u / w)) := by
            unfold hRad
            have hsqrt : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) =>
                Real.sqrt (1 - ‖q.2‖ ^ 2)) :=
              (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).measurable
            exact (Measurable.stronglyMeasurable ((hsqrt.pow_const 3).mul
              (thetaH_continuous.measurable.comp ((measurable_const.div measurable_fst).div hsqrt)))).integral_prod_right.measurable
          exact (hf.measurable.mul hmeas_h).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun w hw => by
          rw [norm_mul, Real.norm_of_nonneg (hRad_nonneg m (div_nonneg hu hw.1.le))]
          exact (mul_le_of_le_one_left (hRad_nonneg m (div_nonneg hu hw.1.le)) (hbd w hw)).trans
            (hRad_le_vol m (div_nonneg hu hw.1.le)))
  have h1 := hi_h (fun w => w ^ (m + 3)) (continuous_pow _) fun w hw => by
    rw [Real.norm_of_nonneg (pow_nonneg hw.1.le _)]; exact pow_le_one₀ hw.1.le hw.2.le
  have h2 := hi_h (fun w => w ^ 3 - w ^ (m + 3)) ((continuous_pow _).sub (continuous_pow _)) fun w hw => by
    have ha : 0 ≤ w ^ (m + 3) := pow_nonneg hw.1.le _
    have hb : w ^ (m + 3) ≤ w ^ 3 := pow_le_pow_of_le_one hw.1.le hw.2.le (by omega)
    have hc : w ^ 3 ≤ 1 := pow_le_one₀ hw.1.le hw.2.le
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  rw [← mul_add, ← integral_add h1 h2,
    show (fun w : ℝ => w ^ (m + 3) * hRad m (u / w) + (w ^ 3 - w ^ (m + 3)) * hRad m (u / w)) =
      fun w => w ^ 3 * hRad m (u / w) by ext w; ring,
    show (4 / 5 : ℝ) * (5 * ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * hRad m (u / w)) =
      4 * ∫ w in Set.Ioo (0 : ℝ) 1, w ^ 3 * hRad m (u / w) by ring,
    ← phiRad_eq_hRad_int m hu]

/-! ### 3. Shared bounds and measurability helpers -/

private theorem phiRad_le_vol (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    phiRad m v ≤ unitBallVolume (m - 1) := by
  unfold phiRad
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (m - 1)),
      Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (v / Real.sqrt (1 - ‖y‖ ^ 2)) ≤ 1 := fun y =>
    (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
      (phiFun_le_one (div_nonneg hv (Real.sqrt_nonneg _)))).trans
      (pow_le_one₀ (Real.sqrt_nonneg _)
        ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
      Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (v / Real.sqrt (1 - ‖y‖ ^ 2)))
      (Metric.ball 0 1) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mono'
      (by
        have hsqrt : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
        have hpc : Continuous phiFunR := by unfold phiFunR; fun_prop
        exact ((hsqrt.pow_const 3).mul (hpc.measurable.comp (measurable_const.div hsqrt))).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        have hnn : 0 ≤ Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (v / Real.sqrt (1 - ‖y‖ ^ 2)) := by
          unfold phiFunR; positivity
        rw [Real.norm_of_nonneg hnn]
        exact hpt y)
  simpa [unitBallVolume, Measure.real_def] using
    setIntegral_mono_on hint (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))
      Metric.isOpen_ball.measurableSet fun y _ => hpt y

private theorem psiRad_measurable (m : ℕ) : Measurable (psiRad m) := by
  unfold psiRad
  have hsqrt : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖q.2‖ ^ 2)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).measurable
  have hpc : Continuous psiFun := by unfold psiFun; fun_prop
  exact (Measurable.stronglyMeasurable ((hsqrt.pow_const 5).mul
    (hpc.measurable.comp (measurable_fst.div hsqrt)))).integral_prod_right.measurable

private theorem phiRad_measurable (m : ℕ) : Measurable (phiRad m) := by
  unfold phiRad
  have hsqrt : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖q.2‖ ^ 2)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).measurable
  have hpc : Continuous phiFunR := by unfold phiFunR; fun_prop
  exact (Measurable.stronglyMeasurable ((hsqrt.pow_const 3).mul
    (hpc.measurable.comp (measurable_fst.div hsqrt)))).integral_prod_right.measurable

private theorem rad_Esigma_abs_le {f : ℝ → ℝ} {V : ℝ} (_hV : 0 ≤ V)
    (hnn : ∀ v, 0 ≤ v → 0 ≤ f v) (hle : ∀ v, 0 ≤ v → f v ≤ V)
    (hfm : Measurable f) {u : ℝ} (hu : 0 ≤ u) :
    |f 0 + f u - 2 * Esigma (fun s => f (s * u))| ≤ 4 * V := by
  have h0_nn := hnn 0 le_rfl; have h0_le := hle 0 le_rfl
  have h1_nn := hnn u hu; have h1_le := hle u hu
  have hh_nn := hnn ((1 / 2 : ℝ) * u) (by positivity)
  have hh_le := hle ((1 / 2 : ℝ) * u) (by positivity)
  have hi_nn : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) 1, f (s * u) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs => hnn _ (mul_nonneg hs.1.le hu)
  have hi_le : ∫ s in Set.Ioo (0 : ℝ) 1, f (s * u) ≤ V := by
    calc ∫ s in Set.Ioo (0 : ℝ) 1, f (s * u)
        ≤ ∫ _s in Set.Ioo (0 : ℝ) 1, V :=
          setIntegral_mono_on
            ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := V) (hC := eNorm_ne_top)).mono'
              (hfm.comp (measurable_id.mul measurable_const)).aestronglyMeasurable
              ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
                rw [Real.norm_of_nonneg (hnn _ (mul_nonneg hs.1.le hu))]
                exact hle _ (mul_nonneg hs.1.le hu)))
            (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := V) (hC := eNorm_ne_top))
            measurableSet_Ioo fun s hs => hle _ (mul_nonneg hs.1.le hu)
      _ = V := by simp [Measure.real_def, Real.volume_Ioo]
  have hb0 : 0 ≤ b0C := by unfold b0C; norm_num
  have hb1 : 0 ≤ 1 - b0C := by unfold b0C; norm_num
  unfold Esigma; rw [abs_le]; constructor <;> nlinarith

/-- Helper: swap `∫_{t ∈ (0,1)} t³ Esigma_t(g) dt` with `Esigma` for bounded measurable `g : ℝ → ℝ`. -/
private theorem t3_Esigma_mix {m : ℕ} {g h : ℝ → ℝ} {V : ℝ} (_hV : 0 ≤ V)
    (hgnn : ∀ v, 0 ≤ v → 0 ≤ g v) (hgle : ∀ v, 0 ≤ v → g v ≤ V) (hgm : Measurable g)
    (hmix : ∀ v : ℝ, 0 ≤ v → h v = (4 / 5 : ℝ) * (g v + (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (v / t)))
    {u : ℝ} (hu : 0 ≤ u) :
    (4 / 5 : ℝ) * ((g 0 + g u - 2 * Esigma (fun s => g (s * u))) +
      (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * (g 0 + g (u / t) - 2 * Esigma (fun s => g (s * (u / t))))) =
    h 0 + h u - 2 * Esigma (fun s => h (s * u)) := by
  have hgt_int : ∀ v : ℝ, 0 ≤ v → IntegrableOn (fun t : ℝ => t ^ 3 * g (v / t)) (Set.Ioo (0 : ℝ) 1) volume :=
    fun v hv => (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := V) (hC := eNorm_ne_top)).mono'
      ((measurable_id.pow_const 3).mul (hgm.comp (measurable_const.div measurable_id))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le 3) (hgnn _ (div_nonneg hv ht.1.le)))]
        exact (mul_le_of_le_one_left (hgnn _ (div_nonneg hv ht.1.le)) (pow_le_one₀ ht.1.le ht.2.le)).trans
          (hgle _ (div_nonneg hv ht.1.le)))
  have hp_st : Integrable (fun p : ℝ × ℝ => p.1 ^ 3 * g (p.2 * (u / p.1)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := V) (hC := eNorm_ne_top)).mul_prod
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))).mono'
      (((measurable_fst.pow_const 3).mul (hgm.comp (measurable_snd.mul (measurable_const.div measurable_fst)))).aestronglyMeasurable)
      ((ae_prod_of_ae_fst (ae_restrict_mem measurableSet_Ioo) |>.and
        (ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo))).mono fun ⟨t, s⟩ ⟨ht, hs⟩ => by
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le 3)
            (hgnn _ (mul_nonneg hs.1.le (div_nonneg hu ht.1.le)))), mul_one]
          exact (mul_le_of_le_one_left (hgnn _ (mul_nonneg hs.1.le (div_nonneg hu ht.1.le)))
            (pow_le_one₀ ht.1.le ht.2.le)).trans
            (hgle _ (mul_nonneg hs.1.le (div_nonneg hu ht.1.le))))
  have hswap : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * ∫ s in Set.Ioo (0 : ℝ) 1, g (s * (u / t)) =
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (s * u / t) := by
    simp_rw [← integral_const_mul (_ ^ 3)]
    rw [MeasureTheory.integral_integral_swap hp_st]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ =>
      setIntegral_congr_fun measurableSet_Ioo fun t _ => by congr 2; ring
  have hs_int : IntegrableOn (fun t : ℝ => t ^ 3 * ∫ s in Set.Ioo (0 : ℝ) 1, g (s * (u / t)))
      (Set.Ioo (0 : ℝ) 1) volume :=
    hp_st.integral_prod_left.congr (Eventually.of_forall fun t => by dsimp only; rw [integral_const_mul])
  have h0i := hgt_int 0 le_rfl
  have h1i := hgt_int u hu
  have hhi : IntegrableOn (fun t : ℝ => t ^ 3 * g ((1 / 2 : ℝ) * (u / t))) (Set.Ioo (0 : ℝ) 1) volume :=
    (hgt_int ((1 / 2 : ℝ) * u) (by positivity)).congr_fun
      (fun t _ => by congr 2; ring) measurableSet_Ioo
  have h01 : IntegrableOn (fun t : ℝ => t ^ 3 * g 0 + t ^ 3 * g (u / t)) (Set.Ioo (0 : ℝ) 1) volume :=
    (h0i.add h1i).congr (Eventually.of_forall fun _ => by simp)
  have h01h : IntegrableOn (fun t : ℝ => (t ^ 3 * g 0 + t ^ 3 * g (u / t)) -
      2 * (1 - b0C) * (t ^ 3 * g ((1 / 2 : ℝ) * (u / t)))) (Set.Ioo (0 : ℝ) 1) volume :=
    (h01.sub (hhi.const_mul _)).congr (Eventually.of_forall fun _ => rfl)
  have hsplit : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * (g 0 + g (u / t) - 2 * Esigma (fun s => g (s * (u / t)))) =
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (0 / t)) +
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (u / t)) -
      2 * (1 - b0C) * (∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g ((1 / 2 : ℝ) * u / t)) -
      2 * b0C * (∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (s * u / t)) := by
    have heq : (fun t : ℝ => t ^ 3 * (g 0 + g (u / t) - 2 * Esigma (fun s => g (s * (u / t))))) =
        fun t => ((t ^ 3 * g 0 + t ^ 3 * g (u / t)) - 2 * (1 - b0C) * (t ^ 3 * g ((1 / 2 : ℝ) * (u / t)))) -
          2 * b0C * (t ^ 3 * ∫ s in Set.Ioo (0 : ℝ) 1, g (s * (u / t))) := by
      ext t; unfold Esigma; ring
    have h0i' : IntegrableOn (fun t : ℝ => t ^ 3 * g 0) (Set.Ioo (0 : ℝ) 1) volume :=
      h0i.congr (Eventually.of_forall fun _ => by simp)
    rw [heq, integral_sub h01h (hs_int.const_mul _), integral_sub h01 (hhi.const_mul _),
      integral_add h0i' h1i, integral_const_mul, integral_const_mul, hswap]
    have h0eq : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g 0 = ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (0 / t) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ => by simp
    have hheq : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g ((1 / 2 : ℝ) * (u / t)) =
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g ((1 / 2 : ℝ) * u / t) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ => by congr 2; ring
    rw [h0eq, hheq]
  have havg_h : ∫ s in Set.Ioo (0 : ℝ) 1, h (s * u) =
      (4 / 5 : ℝ) * ((∫ s in Set.Ioo (0 : ℝ) 1, g (s * u)) +
        (m : ℝ) * ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (s * u / t)) := by
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1, h (s * u) =
        ∫ s in Set.Ioo (0 : ℝ) 1, (4 / 5 : ℝ) * (g (s * u) +
          (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (s * u / t)) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => hmix (s * u) (mul_nonneg hs.1.le hu)
    have hgi : IntegrableOn (fun s : ℝ => g (s * u)) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := V) (hC := eNorm_ne_top)).mono'
        (hgm.comp (measurable_id.mul measurable_const)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
          rw [Real.norm_of_nonneg (hgnn _ (mul_nonneg hs.1.le hu))]
          exact hgle _ (mul_nonneg hs.1.le hu))
    have hti : IntegrableOn (fun s : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g (s * u / t))
        (Set.Ioo (0 : ℝ) 1) volume :=
      hp_st.integral_prod_right.congr (Eventually.of_forall fun s =>
        setIntegral_congr_fun measurableSet_Ioo fun t _ => by congr 2; ring)
    rw [hcongr, integral_const_mul, integral_add hgi (hti.const_mul _), integral_const_mul]
  rw [hsplit, hmix 0 le_rfl, hmix u hu]
  unfold Esigma
  have hhalf : h ((1 / 2 : ℝ) * u) =
      4 / 5 * (g ((1 / 2 : ℝ) * u) + (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * g ((1 / 2 : ℝ) * u / t)) :=
    hmix ((1 / 2 : ℝ) * u) (by positivity)
  dsimp only
  rw [hhalf, havg_h]; simp only [zero_div]; ring

private lemma measurable_avg_scale {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun u : ℝ => ∫ s in Set.Ioo (0 : ℝ) 1, g (s * u)) :=
  (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (f := fun u s => g (s * u))
    ((hg.comp (measurable_snd.mul measurable_fst)).stronglyMeasurable)).measurable

/-- For every `c > 0`, `∫ ‖chiHat D δ‖² (Φ_m(0) + Φ_m(c ‖δ‖) - 2 Esigma (Φ_m(s c ‖δ‖))) ≥ 0`. -/
theorem indicator_phiRad_Esigma_nonneg {m : ℕ} (hm : 1 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {c : ℝ} (hc : 0 < c) :
    0 ≤ ∫ δ : EuclideanSpace ℝ (Fin m),
      ‖chiHat D δ‖ ^ 2 * (phiRad m 0 + phiRad m (c * ‖δ‖) -
        2 * Esigma (fun s => phiRad m (s * c * ‖δ‖))) := by
  let ψE (r : ℝ) (δ : EuclideanSpace ℝ (Fin m)) : ℝ :=
    psiRad m 0 + psiRad m (r * ‖δ‖) - 2 * Esigma (fun s => psiRad m (s * (r * ‖δ‖)))
  have hV_nn : 0 ≤ unitBallVolume (m - 1) := ENNReal.toReal_nonneg
  have hpsi_bd : ∀ (r : ℝ) (δ : EuclideanSpace ℝ (Fin m)), 0 ≤ r →
      |ψE r δ| ≤ 4 * unitBallVolume (m - 1) := fun r δ hr =>
    rad_Esigma_abs_le hV_nn (fun _ => psiRad_nonneg m) (fun _ => psiRad_le_vol m)
      (psiRad_measurable m) (mul_nonneg hr (norm_nonneg δ))
  have h1_nn : 0 ≤ ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 * ψE c δ := by
    simpa [ψE, mul_assoc] using indicator_psiRad_Esigma_nonneg hm hD hD_fin hc
  have h2_nn : 0 ≤ (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 *
      ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 * ψE (c / t) δ :=
    mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le 3) (by
        simpa [ψE, mul_assoc] using indicator_psiRad_Esigma_nonneg hm hD hD_fin (div_pos hc ht.1)))
  have hcomb : 0 ≤ (4 / 5 : ℝ) * ((∫ δ, ‖chiHat D δ‖ ^ 2 * ψE c δ) +
      (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * ∫ δ, ‖chiHat D δ‖ ^ 2 * ψE (c / t) δ) :=
    mul_nonneg (by norm_num) (add_nonneg h1_nn h2_nn)
  refine hcomb.trans_eq ?_
  have hψE_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => ψE (c / p.1) p.2) := by
    have hpm := psiRad_measurable m
    have harg : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => c / p.1 * ‖p.2‖) :=
      (measurable_const.div measurable_fst).mul (continuous_norm.measurable.comp measurable_snd)
    have havg : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        ∫ s in Set.Ioo (0 : ℝ) 1, psiRad m (s * (c / p.1 * ‖p.2‖))) :=
      (measurable_avg_scale hpm).comp harg
    unfold ψE Esigma
    exact (measurable_const.add (hpm.comp ((measurable_const.div measurable_fst).mul
      (continuous_norm.measurable.comp measurable_snd)))).sub
      (measurable_const.mul ((measurable_const.mul (hpm.comp (measurable_const.mul
        ((measurable_const.div measurable_fst).mul (continuous_norm.measurable.comp measurable_snd))))).add
        (measurable_const.mul havg)))
  have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      p.1 ^ 3 * (‖chiHat D p.2‖ ^ 2 * ψE (c / p.1) p.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 4 * unitBallVolume (m - 1))
      (hC := eNorm_ne_top)).mul_prod (chiHat_norm_sq_integrable hD hD_fin)).mono'
      (((measurable_fst.pow_const 3).mul ((((chiHat_continuous hD hD_fin).norm.pow 2).measurable.comp
        measurable_snd).mul hψE_meas)).aestronglyMeasurable)
      ((ae_prod_of_ae_fst (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨t, δ⟩ ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le 3), abs_mul,
          abs_of_nonneg (sq_nonneg _)]
        calc t ^ 3 * (‖chiHat D δ‖ ^ 2 * |ψE (c / t) δ|)
            ≤ 1 * (‖chiHat D δ‖ ^ 2 * (4 * unitBallVolume (m - 1))) :=
              mul_le_mul (pow_le_one₀ ht.1.le ht.2.le)
                (mul_le_mul_of_nonneg_left (hpsi_bd (c / t) δ (div_pos hc ht.1).le) (sq_nonneg _))
                (by positivity) zero_le_one
          _ = 4 * unitBallVolume (m - 1) * ‖chiHat D δ‖ ^ 2 := by ring)
  have hsw : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * ∫ δ, ‖chiHat D δ‖ ^ 2 * ψE (c / t) δ =
      ∫ δ, ‖chiHat D δ‖ ^ 2 * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * ψE (c / t) δ := by
    simp_rw [← integral_const_mul (_ ^ 3)]
    rw [MeasureTheory.integral_integral_swap hprod]
    refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
    dsimp only
    rw [show (fun t : ℝ => t ^ 3 * (‖chiHat D δ‖ ^ 2 * ψE (c / t) δ)) =
      fun t => ‖chiHat D δ‖ ^ 2 * (t ^ 3 * ψE (c / t) δ) by ext t; ring, integral_const_mul]
  have hi1 : Integrable (fun δ : EuclideanSpace ℝ (Fin m) => ‖chiHat D δ‖ ^ 2 * ψE c δ) volume :=
    ((chiHat_norm_sq_integrable hD hD_fin).mul_const (4 * unitBallVolume (m - 1))).mono'
      ((((chiHat_continuous hD hD_fin).norm.pow 2).measurable.mul
        (by
          have h := hψE_meas.comp (measurable_const.prodMk measurable_id :
            Measurable fun δ : EuclideanSpace ℝ (Fin m) => ((1 : ℝ), δ))
          simpa [Function.comp_def] using h)).aestronglyMeasurable)
      (Eventually.of_forall fun δ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hpsi_bd c δ hc.le) (sq_nonneg _))
  have hi2 : Integrable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ‖chiHat D δ‖ ^ 2 * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * ψE (c / t) δ) volume :=
    hprod.integral_prod_right.congr (Eventually.of_forall fun δ => by
      dsimp only
      rw [show (fun t : ℝ => t ^ 3 * (‖chiHat D δ‖ ^ 2 * ψE (c / t) δ)) =
        fun t => ‖chiHat D δ‖ ^ 2 * (t ^ 3 * ψE (c / t) δ) by ext t; ring, integral_const_mul])
  rw [hsw, ← integral_const_mul (m : ℝ), ← integral_add hi1 (hi2.const_mul _),
    ← integral_const_mul (4 / 5 : ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
  dsimp only
  have hm_eq := t3_Esigma_mix (m := m) (g := psiRad m) (h := phiRad m) hV_nn
    (fun _ => psiRad_nonneg m) (fun _ => psiRad_le_vol m) (psiRad_measurable m)
    (fun v hv => phi_rad_eq_psi_rad_mix hm hv) (mul_nonneg hc.le (norm_nonneg δ))
  have hrew : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * ψE (c / t) δ =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * (psiRad m 0 + psiRad m (c * ‖δ‖ / t) -
        2 * Esigma (fun s => psiRad m (s * (c * ‖δ‖ / t)))) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ => by
      dsimp only [ψE]; congr 2; congr 1
      · rw [div_mul_eq_mul_div]
      · congr 1; exact congrArg Esigma (funext fun s => by rw [div_mul_eq_mul_div])
  rw [hrew]
  calc (4 / 5 : ℝ) * (‖chiHat D δ‖ ^ 2 * ψE c δ +
        (m : ℝ) * (‖chiHat D δ‖ ^ 2 * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 *
          (psiRad m 0 + psiRad m (c * ‖δ‖ / t) - 2 * Esigma (fun s => psiRad m (s * (c * ‖δ‖ / t))))))
      = ‖chiHat D δ‖ ^ 2 * ((4 / 5 : ℝ) * (ψE c δ +
        (m : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 *
          (psiRad m 0 + psiRad m (c * ‖δ‖ / t) - 2 * Esigma (fun s => psiRad m (s * (c * ‖δ‖ / t)))))) := by ring
    _ = ‖chiHat D δ‖ ^ 2 * (phiRad m 0 + phiRad m (c * ‖δ‖) -
          2 * Esigma (fun s => phiRad m (s * (c * ‖δ‖)))) := by rw [hm_eq]
    _ = ‖chiHat D δ‖ ^ 2 * (phiRad m 0 + phiRad m (c * ‖δ‖) -
          2 * Esigma (fun s => phiRad m (s * c * ‖δ‖))) := by
        simp_rw [mul_assoc]

/-- **Nonnegativity of `Wfun` against `‖chiHat D δ‖²` (`prop:section`).** -/
theorem indicator_Wfun_nonneg {m : ℕ} (hm : 1 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    0 ≤ ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 *
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Wfun (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) := by
  let φE (r : ℝ) (δ : EuclideanSpace ℝ (Fin m)) : ℝ :=
    phiRad m 0 + phiRad m (r * ‖δ‖) - 2 * Esigma (fun s => phiRad m (s * (r * ‖δ‖)))
  have hV_nn : 0 ≤ unitBallVolume (m - 1) := ENNReal.toReal_nonneg
  have hφE_bd : ∀ (r : ℝ) (δ : EuclideanSpace ℝ (Fin m)), 0 ≤ r →
      |φE r δ| ≤ 4 * unitBallVolume (m - 1) := fun r δ hr =>
    rad_Esigma_abs_le hV_nn (fun _ => phiRad_nonneg m) (fun _ => phiRad_le_vol m)
      (phiRad_measurable m) (mul_nonneg hr (norm_nonneg δ))
  have ha0_pos : 0 < a0C := by unfold a0C; norm_num
  have hx0_nn : 0 ≤ x0C := by linarith [x0C_gt]
  have ht0_nn : 0 ≤ t0C := by rw [t0C_eq]; norm_num
  have hφE_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => φE p.1 p.2) := by
    have hpm := phiRad_measurable m
    have harg : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => p.1 * ‖p.2‖) :=
      measurable_fst.mul (continuous_norm.measurable.comp measurable_snd)
    have havg : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        ∫ s in Set.Ioo (0 : ℝ) 1, phiRad m (s * (p.1 * ‖p.2‖))) :=
      (measurable_avg_scale hpm).comp harg
    unfold φE Esigma
    exact (measurable_const.add (hpm.comp (measurable_fst.mul
      (continuous_norm.measurable.comp measurable_snd)))).sub
      (measurable_const.mul ((measurable_const.mul (hpm.comp (measurable_const.mul
        (measurable_fst.mul (continuous_norm.measurable.comp measurable_snd))))).add
        (measurable_const.mul havg)))
  have hA_eq : A0C = x0C + t0C / 2 := by unfold x0C; ring
  have hterm1 : 0 ≤ x0C * ∫ δ, ‖chiHat D δ‖ ^ 2 * φE a0C⁻¹ δ :=
    mul_nonneg hx0_nn (by
      simpa [φE, mul_assoc] using indicator_phiRad_Esigma_nonneg hm hD hD_fin (inv_pos.mpr ha0_pos))
  have hterm2 : 0 ≤ t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * ∫ δ, ‖chiHat D δ‖ ^ 2 * φE (a0C⁻¹ / w) δ :=
    mul_nonneg ht0_nn (setIntegral_nonneg measurableSet_Ioo fun w hw =>
      mul_nonneg hw.1.le (by
        simpa [φE, mul_assoc] using
          indicator_phiRad_Esigma_nonneg hm hD hD_fin (div_pos (inv_pos.mpr ha0_pos) hw.1)))
  have hcomb : 0 ≤ x0C * (∫ δ, ‖chiHat D δ‖ ^ 2 * φE a0C⁻¹ δ) +
      t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * ∫ δ, ‖chiHat D δ‖ ^ 2 * φE (a0C⁻¹ / w) δ :=
    add_nonneg hterm1 hterm2
  refine hcomb.trans_eq ?_
  have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      p.1 * (‖chiHat D p.2‖ ^ 2 * φE (a0C⁻¹ / p.1) p.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 4 * unitBallVolume (m - 1))
      (hC := eNorm_ne_top)).mul_prod (chiHat_norm_sq_integrable hD hD_fin)).mono'
      ((measurable_fst.mul ((((chiHat_continuous hD hD_fin).norm.pow 2).measurable.comp
        measurable_snd).mul (hφE_meas.comp ((measurable_const.div measurable_fst).prodMk measurable_snd)))).aestronglyMeasurable)
      ((ae_prod_of_ae_fst (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨w, δ⟩ hw => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1.le, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc w * (‖chiHat D δ‖ ^ 2 * |φE (a0C⁻¹ / w) δ|)
            ≤ 1 * (‖chiHat D δ‖ ^ 2 * (4 * unitBallVolume (m - 1))) :=
              mul_le_mul hw.2.le (mul_le_mul_of_nonneg_left
                (hφE_bd _ δ (div_pos (inv_pos.mpr ha0_pos) hw.1).le) (sq_nonneg _))
                (by positivity) zero_le_one
          _ = 4 * unitBallVolume (m - 1) * ‖chiHat D δ‖ ^ 2 := by ring)
  have hsw : ∫ w in Set.Ioo (0 : ℝ) 1, w * ∫ δ, ‖chiHat D δ‖ ^ 2 * φE (a0C⁻¹ / w) δ =
      ∫ δ, ‖chiHat D δ‖ ^ 2 * ∫ w in Set.Ioo (0 : ℝ) 1, w * φE (a0C⁻¹ / w) δ := by
    simp_rw [← integral_const_mul]
    rw [MeasureTheory.integral_integral_swap hprod]
    refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
    dsimp only
    rw [show (fun w : ℝ => w * (‖chiHat D δ‖ ^ 2 * φE (a0C⁻¹ / w) δ)) =
      fun w => ‖chiHat D δ‖ ^ 2 * (w * φE (a0C⁻¹ / w) δ) by ext w; ring, integral_const_mul]
  have hi1 : Integrable (fun δ : EuclideanSpace ℝ (Fin m) => ‖chiHat D δ‖ ^ 2 * φE a0C⁻¹ δ) volume :=
    ((chiHat_norm_sq_integrable hD hD_fin).mul_const (4 * unitBallVolume (m - 1))).mono'
      ((((chiHat_continuous hD hD_fin).norm.pow 2).measurable.mul
        (hφE_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun δ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hφE_bd _ δ (inv_pos.mpr ha0_pos).le) (sq_nonneg _))
  have hi2 : Integrable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ‖chiHat D δ‖ ^ 2 * ∫ w in Set.Ioo (0 : ℝ) 1, w * φE (a0C⁻¹ / w) δ) volume :=
    hprod.integral_prod_right.congr (Eventually.of_forall fun δ => by
      dsimp only
      rw [show (fun w : ℝ => w * (‖chiHat D δ‖ ^ 2 * φE (a0C⁻¹ / w) δ)) =
        fun w => ‖chiHat D δ‖ ^ 2 * (w * φE (a0C⁻¹ / w) δ) by ext w; ring, integral_const_mul])
  rw [hsw, ← integral_const_mul x0C, ← integral_const_mul t0C,
    ← integral_add (hi1.const_mul x0C) (hi2.const_mul t0C)]
  refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
  dsimp only
  have hphi_bd : ∀ u : ℝ, 0 ≤ u → |phiFun 0 + phiFun u - 2 * Esigma (fun s => phiFun (s * u))| ≤ 4 :=
    fun u hu => by
      simpa using rad_Esigma_abs_le (V := 1) (f := phiFun) zero_le_one
        (fun v hv => phiFun_nonneg v hv) (fun _ hv => phiFun_le_one hv)
        phiFun_continuous.measurable hu
  have hphi_E_int : ∀ r : ℝ, 0 ≤ r →
      φE r δ = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (phiFun 0 + phiFun (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) -
          2 * Esigma (fun s => phiFun (s * (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))))) := by
    intro r hr
    have hpm : Continuous phiFunR := by unfold phiFunR; fun_prop
    have hsq : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
    have hi_p : ∀ v : ℝ, 0 ≤ v → IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (v / Real.sqrt (1 - ‖y‖ ^ 2))) (Metric.ball 0 1) volume :=
      fun v hv => (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mono'
        ((hsq.pow_const 3).mul (hpm.measurable.comp (measurable_const.div hsq))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          have hnn : 0 ≤ Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (v / Real.sqrt (1 - ‖y‖ ^ 2)) := by
            unfold phiFunR; positivity
          rw [Real.norm_of_nonneg hnn]
          exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
            (phiFun_le_one (div_nonneg hv (Real.sqrt_nonneg _)))).trans
            (pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one)))
    have hp_sy : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) =>
        Real.sqrt (1 - ‖q.2‖ ^ 2) ^ 3 * phiFunR (q.1 * (r * ‖δ‖) / Real.sqrt (1 - ‖q.2‖ ^ 2)))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball 0 1))) :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mul_prod
        (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))).mono'
        (((hsq.comp measurable_snd).pow_const 3 |>.mul
          (hpm.measurable.comp ((measurable_fst.mul measurable_const).div (hsq.comp measurable_snd)))).aestronglyMeasurable)
        ((ae_prod_of_ae_fst (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨s, y⟩ hs => by
          have hs0 : 0 ≤ s := hs.1.le
          have hnn : 0 ≤ Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (s * (r * ‖δ‖) / Real.sqrt (1 - ‖y‖ ^ 2)) := by
            unfold phiFunR; positivity
          change ‖Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (s * (r * ‖δ‖) / Real.sqrt (1 - ‖y‖ ^ 2))‖ ≤ 1 * 1
          rw [Real.norm_of_nonneg hnn, mul_one]
          exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
            (phiFun_le_one (div_nonneg (mul_nonneg hs0 (mul_nonneg hr (norm_nonneg δ))) (Real.sqrt_nonneg _)))).trans
            (pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one)))
    have havg : ∫ s in Set.Ioo (0 : ℝ) 1, phiRad m (s * (r * ‖δ‖)) =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * ∫ s in Set.Ioo (0 : ℝ) 1,
            phiFun (s * (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) := by
      unfold phiRad; rw [MeasureTheory.integral_integral_swap hp_sy]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      change _ = _ * phiFun _; congr 2; ring
    have hi_avg : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * ∫ s in Set.Ioo (0 : ℝ) 1,
          phiFun (s * (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))) (Metric.ball 0 1) volume :=
      hp_sy.integral_prod_right.congr (Eventually.of_forall fun y => by
        dsimp only; rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        change _ = _ * phiFun _; congr 2; ring)
    have h0 := hi_p 0 le_rfl
    have h1 := hi_p (r * ‖δ‖) (mul_nonneg hr (norm_nonneg δ))
    have hh := hi_p ((1 / 2 : ℝ) * (r * ‖δ‖)) (by positivity)
    have h01 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (0 / Real.sqrt (1 - ‖y‖ ^ 2)) +
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) (Metric.ball 0 1) volume :=
      (h0.add h1).congr (Eventually.of_forall fun _ => rfl)
    have h01h : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
        (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (0 / Real.sqrt (1 - ‖y‖ ^ 2)) +
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) -
        2 * (1 - b0C) * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR ((1 / 2 : ℝ) * (r * ‖δ‖) / Real.sqrt (1 - ‖y‖ ^ 2))))
        (Metric.ball 0 1) volume :=
      (h01.sub (hh.const_mul _)).congr (Eventually.of_forall fun _ => rfl)
    have hphi_eq_f : ∀ v : ℝ, phiFunR v = phiFun v := fun _ => rfl
    unfold φE Esigma; rw [havg]; unfold phiRad
    have hsub_eq := integral_sub h01h (hi_avg.const_mul (2 * b0C))
    have hsub_eq2 := integral_sub h01 (hh.const_mul (2 * (1 - b0C)))
    have hadd_eq := integral_add h0 h1
    rw [show (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (phiFun 0 + phiFun (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) -
          2 * ((1 - b0C) * phiFun ((1 / 2 : ℝ) * (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) +
               b0C * ∫ s in Set.Ioo (0 : ℝ) 1, phiFun (s * (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))))) =
      fun y => ((Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (0 / Real.sqrt (1 - ‖y‖ ^ 2)) +
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) -
        2 * (1 - b0C) * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR ((1 / 2 : ℝ) * (r * ‖δ‖) / Real.sqrt (1 - ‖y‖ ^ 2)))) -
        2 * b0C * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * ∫ s in Set.Ioo (0 : ℝ) 1,
          phiFun (s * (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))) by
        ext y; simp only [zero_div, hphi_eq_f]
        rw [show (1 / 2 : ℝ) * (r * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) =
          (1 / 2 : ℝ) * (r * ‖δ‖) / Real.sqrt (1 - ‖y‖ ^ 2) by ring]; ring]
    rw [hsub_eq, hsub_eq2, hadd_eq, integral_const_mul, integral_const_mul]
    ring
  have hsq : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
  have hphi_E_w : ∫ w in Set.Ioo (0 : ℝ) 1, w * φE (a0C⁻¹ / w) δ =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
          ∫ w in Set.Ioo (0 : ℝ) 1, w * (phiFun 0 + phiFun (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) / w) -
            2 * Esigma (fun s => phiFun (s * (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) / w)))) := by
    have hp_wy : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) =>
        q.1 * (Real.sqrt (1 - ‖q.2‖ ^ 2) ^ 3 * (phiFun 0 + phiFun (a0C⁻¹ / q.1 * ‖δ‖ / Real.sqrt (1 - ‖q.2‖ ^ 2)) -
          2 * Esigma (fun s => phiFun (s * (a0C⁻¹ / q.1 * ‖δ‖ / Real.sqrt (1 - ‖q.2‖ ^ 2)))))))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball 0 1))) := by
      have hpm := phiFun_continuous.measurable
      have harg : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) => a0C⁻¹ / q.1 * ‖δ‖ / Real.sqrt (1 - ‖q.2‖ ^ 2)) :=
        ((measurable_const.div measurable_fst).mul measurable_const).div (hsq.comp measurable_snd)
      have havg : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m - 1)) =>
          ∫ s in Set.Ioo (0 : ℝ) 1, phiFun (s * (a0C⁻¹ / q.1 * ‖δ‖ / Real.sqrt (1 - ‖q.2‖ ^ 2)))) :=
        (measurable_avg_scale hpm).comp harg
      refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (4 : ℝ)) (hC := by simp)).mul_prod
        (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))).mono'
        ((measurable_fst.mul (((hsq.comp measurable_snd).pow_const 3).mul ((measurable_const.add (hpm.comp harg)).sub
          (measurable_const.mul ((measurable_const.mul (hpm.comp (measurable_const.mul harg))).add
            (measurable_const.mul havg)))))).aestronglyMeasurable)
        ((ae_prod_of_ae_fst (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨w, y⟩ hw => by
          have hw0 : 0 ≤ w := hw.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0, abs_mul,
            abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3), mul_one]
          have hbd := hphi_bd (a0C⁻¹ / w * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))
            (div_nonneg (mul_nonneg (div_pos (inv_pos.mpr ha0_pos) hw.1).le (norm_nonneg δ))
              (Real.sqrt_nonneg (1 - ‖y‖ ^ 2)))
          calc w * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * _)
              ≤ 1 * (1 * 4) := mul_le_mul hw.2.le
                (mul_le_mul (pow_le_one₀ (Real.sqrt_nonneg _)
                  ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))
                  hbd (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
            _ = 4 := by norm_num)
    rw [setIntegral_congr_fun measurableSet_Ioo fun w hw => by
          rw [hphi_E_int (a0C⁻¹ / w) (div_pos (inv_pos.mpr ha0_pos) hw.1).le, ← integral_const_mul],
      MeasureTheory.integral_integral_swap hp_wy]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w _ => ?_
    have heq : a0C⁻¹ / w * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) = ‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) / w := by
      ring
    rw [heq]; ring
  have hphi_e_meas : Measurable (fun u : ℝ => phiFun 0 + phiFun u - 2 * Esigma (fun s => phiFun (s * u))) := by
    have hpm := phiFun_continuous.measurable
    have havg := measurable_avg_scale hpm
    unfold Esigma
    exact (measurable_const.add hpm).sub
      (measurable_const.mul ((measurable_const.mul (hpm.comp (measurable_const.mul measurable_id))).add
        (measurable_const.mul havg)))
  have hi_a : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
      x0C * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (phiFun 0 + phiFun (a0C⁻¹ * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) -
        2 * Esigma (fun s => phiFun (s * (a0C⁻¹ * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))))))
      (Metric.ball 0 1) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := 4 * x0C) (hC := eNorm_ne_top)).mono'
      (measurable_const.mul ((hsq.pow_const 3).mul (hphi_e_meas.comp (measurable_const.div hsq)))).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0_nn, abs_mul,
          abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
        calc x0C * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * _)
            ≤ x0C * (1 * 4) := mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_one₀ (Real.sqrt_nonneg _)
                ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))
                (hphi_bd _ (by positivity)) (abs_nonneg _) zero_le_one) hx0_nn
          _ = 4 * x0C := by ring)
  have hi_b : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
      t0C * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * ∫ w in Set.Ioo (0 : ℝ) 1, w *
        (phiFun 0 + phiFun (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) / w) -
          2 * Esigma (fun s => phiFun (s * (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) / w))))))
      (Metric.ball 0 1) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := 4 * t0C) (hC := eNorm_ne_top)).mono'
      (measurable_const.mul ((hsq.pow_const 3).mul
        (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
          (f := fun y w => w * (phiFun 0 + phiFun (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) / w) -
            2 * Esigma (fun s => phiFun (s * (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) / w)))))
          ((measurable_snd.mul (hphi_e_meas.comp
            ((measurable_const.div (measurable_const.mul (hsq.comp measurable_fst))).div measurable_snd))).stronglyMeasurable)).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0_nn, abs_mul,
          abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
        set u := ‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))
        have hi_le : |∫ w in Set.Ioo (0 : ℝ) 1, w * (phiFun 0 + phiFun (u / w) -
            2 * Esigma (fun s => phiFun (s * (u / w))))| ≤ 4 := by
          calc _ ≤ ∫ w in Set.Ioo (0 : ℝ) 1, ‖w * (phiFun 0 + phiFun (u / w) -
                  2 * Esigma (fun s => phiFun (s * (u / w))))‖ := by
                  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (fun w : ℝ => w * (phiFun 0 + phiFun (u / w) - 2 * Esigma (fun s => phiFun (s * (u / w)))))
            _ ≤ ∫ _w in Set.Ioo (0 : ℝ) 1, (4 : ℝ) :=
                setIntegral_mono_on
                  ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (4 : ℝ)) (hC := by simp)).mono'
                    ((measurable_id.mul (hphi_e_meas.comp (measurable_const.div measurable_id))).norm.aestronglyMeasurable)
                    ((ae_restrict_mem measurableSet_Ioo).mono fun w hw => by
                      rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1.le]
                      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2.le).trans (hphi_bd _ (div_nonneg (by positivity) hw.1.le))))
                  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (4 : ℝ)) (hC := by simp))
                  measurableSet_Ioo fun w hw => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1.le]
                    exact (mul_le_of_le_one_left (abs_nonneg _) hw.2.le).trans (hphi_bd _ (div_nonneg (by positivity) hw.1.le))
            _ = 4 := by simp [Measure.real_def, Real.volume_Ioo]
        calc t0C * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * _)
            ≤ t0C * (1 * 4) := mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_one₀ (Real.sqrt_nonneg _)
                ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))
                hi_le (abs_nonneg _) zero_le_one) ht0_nn
          _ = 4 * t0C := by ring)
  have hW_eq : x0C * φE a0C⁻¹ δ + t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * φE (a0C⁻¹ / w) δ =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Wfun (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) := by
    rw [hphi_E_int a0C⁻¹ (inv_pos.mpr ha0_pos).le, hphi_E_w,
      ← integral_const_mul x0C, ← integral_const_mul t0C, ← integral_add hi_a hi_b]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
    set u : ℝ := ‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))
    have hu_nn : 0 ≤ u := by positivity
    have harg : a0C⁻¹ * ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) = u := by dsimp [u]; ring
    rw [harg]
    have hG_swap : x0C * (phiFun 0 + phiFun u - 2 * Esigma (fun s => phiFun (s * u))) +
        t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * (phiFun 0 + phiFun (u / w) -
          2 * Esigma (fun s => phiFun (s * (u / w)))) = Wfun u := by
      have hp_sw : Integrable (fun q : ℝ × ℝ => q.1 * phiFun (q.2 * (u / q.1)))
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mul_prod
          (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))).mono'
          ((measurable_fst.mul (phiFun_continuous.measurable.comp
            (measurable_snd.mul (measurable_const.div measurable_fst)))).aestronglyMeasurable)
          ((ae_prod_of_ae_fst (ae_restrict_mem measurableSet_Ioo) |>.and
            (ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo))).mono fun ⟨w, s⟩ ⟨hw, hs⟩ => by
              have harg_nn : 0 ≤ s * (u / w) := mul_nonneg hs.1.le (div_nonneg hu_nn hw.1.le)
              rw [Real.norm_of_nonneg (mul_nonneg hw.1.le (phiFun_nonneg _ harg_nn)), mul_one]
              exact (mul_le_of_le_one_left (phiFun_nonneg _ harg_nn) hw.2.le).trans (phiFun_le_one harg_nn))
      have hsw' : ∫ w in Set.Ioo (0 : ℝ) 1, w * ∫ s in Set.Ioo (0 : ℝ) 1, phiFun (s * (u / w)) =
          ∫ s in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (s * u / w) := by
        simp_rw [← integral_const_mul]
        rw [MeasureTheory.integral_integral_swap hp_sw]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ =>
          setIntegral_congr_fun measurableSet_Ioo fun w _ => by congr 2; ring
      have hwi : ∀ v : ℝ, 0 ≤ v → IntegrableOn (fun w : ℝ => w * phiFun (v / w)) (Set.Ioo (0 : ℝ) 1) volume :=
        fun v hv => (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mono'
          (measurable_id.mul (phiFun_continuous.measurable.comp (measurable_const.div measurable_id))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun w hw => by
            have harg_nn : 0 ≤ v / w := div_nonneg hv hw.1.le
            rw [Real.norm_of_nonneg (mul_nonneg hw.1.le (phiFun_nonneg _ harg_nn))]
            exact (mul_le_of_le_one_left (phiFun_nonneg _ harg_nn) hw.2.le).trans (phiFun_le_one harg_nn))
      have hsi : IntegrableOn (fun w : ℝ => w * ∫ s in Set.Ioo (0 : ℝ) 1, phiFun (s * (u / w))) (Set.Ioo (0 : ℝ) 1) volume :=
        hp_sw.integral_prod_left.congr (Eventually.of_forall fun w => by dsimp only; rw [integral_const_mul])
      have h0i := hwi 0 le_rfl
      have h1i := hwi u hu_nn
      have hhi : IntegrableOn (fun w : ℝ => w * phiFun ((1 / 2 : ℝ) * (u / w))) (Set.Ioo (0 : ℝ) 1) volume :=
        (hwi ((1 / 2 : ℝ) * u) (by positivity)).congr_fun (fun w _ => by congr 2; ring) measurableSet_Ioo
      have h01 : IntegrableOn (fun w : ℝ => w * phiFun 0 + w * phiFun (u / w)) (Set.Ioo (0 : ℝ) 1) volume :=
        (h0i.add h1i).congr (Eventually.of_forall fun _ => by simp)
      have h01h : IntegrableOn (fun w : ℝ => (w * phiFun 0 + w * phiFun (u / w)) -
          2 * (1 - b0C) * (w * phiFun ((1 / 2 : ℝ) * (u / w)))) (Set.Ioo (0 : ℝ) 1) volume :=
        (h01.sub (hhi.const_mul _)).congr (Eventually.of_forall fun _ => rfl)
      have h0i' : IntegrableOn (fun w : ℝ => w * phiFun 0) (Set.Ioo (0 : ℝ) 1) volume :=
        h0i.congr (Eventually.of_forall fun _ => by simp)
      have havg_G : ∫ s in Set.Ioo (0 : ℝ) 1, Gfun (s * u) =
          x0C * (∫ s in Set.Ioo (0 : ℝ) 1, phiFun (s * u)) +
          t0C * ∫ s in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (s * u / w) := by
        unfold Gfun
        have hg1 : IntegrableOn (fun s : ℝ => x0C * phiFun (s * u)) (Set.Ioo (0 : ℝ) 1) volume :=
          (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := x0C) (hC := eNorm_ne_top)).mono'
            (measurable_const.mul (phiFun_continuous.measurable.comp (measurable_id.mul measurable_const))).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
              rw [Real.norm_of_nonneg (mul_nonneg hx0_nn (phiFun_nonneg _ (mul_nonneg hs.1.le hu_nn)))]
              exact mul_le_of_le_one_right hx0_nn (phiFun_le_one (mul_nonneg hs.1.le hu_nn)))
        have hg2 : IntegrableOn (fun s : ℝ => t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (s * u / w)) (Set.Ioo (0 : ℝ) 1) volume :=
          (hp_sw.integral_prod_right.congr (Eventually.of_forall fun s =>
            setIntegral_congr_fun measurableSet_Ioo fun w _ => by congr 2; ring)).const_mul t0C
        rw [integral_add hg1 hg2, integral_const_mul, integral_const_mul]
      rw [show (fun w : ℝ => w * (phiFun 0 + phiFun (u / w) - 2 * Esigma (fun s => phiFun (s * (u / w))))) =
          fun w => ((w * phiFun 0 + w * phiFun (u / w)) - 2 * (1 - b0C) * (w * phiFun ((1 / 2 : ℝ) * (u / w)))) -
            2 * b0C * (w * ∫ s in Set.Ioo (0 : ℝ) 1, phiFun (s * (u / w))) by ext w; unfold Esigma; ring,
        integral_sub h01h (hsi.const_mul _), integral_sub h01 (hhi.const_mul _),
        integral_add h0i' h1i, integral_const_mul, integral_const_mul, hsw']
      unfold Wfun Top Esigma
      rw [hA_eq, havg_G]
      unfold Gfun
      simp only [zero_div, zero_mul, phiFun_zero, mul_one]
      have hheq : ∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun ((1 / 2 : ℝ) * (u / w)) =
          ∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (1 / 2 * u / w) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ => by congr 2; ring
      have hw_half : ∫ w in Set.Ioo (0 : ℝ) 1, w = 1 / 2 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have hd : ∀ v : ℝ, HasDerivAt (fun s => s ^ 2 / 2) v v := fun v => by
          convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
          (continuous_id.intervalIntegrable _ _)]; norm_num
      rw [hheq, hw_half]; ring
    calc x0C * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (phiFun 0 + phiFun u - 2 * Esigma (fun s => phiFun (s * u)))) +
          t0C * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * ∫ w in Set.Ioo (0 : ℝ) 1,
            w * (phiFun 0 + phiFun (u / w) - 2 * Esigma (fun s => phiFun (s * (u / w)))))
        = Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
            (x0C * (phiFun 0 + phiFun u - 2 * Esigma (fun s => phiFun (s * u))) +
              t0C * ∫ w in Set.Ioo (0 : ℝ) 1,
                w * (phiFun 0 + phiFun (u / w) - 2 * Esigma (fun s => phiFun (s * (u / w))))) := by ring
      _ = Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Wfun u := by rw [hG_swap]
  rw [show x0C * (‖chiHat D δ‖ ^ 2 * φE a0C⁻¹ δ) +
      t0C * (‖chiHat D δ‖ ^ 2 * ∫ w in Set.Ioo (0 : ℝ) 1, w * φE (a0C⁻¹ / w) δ) =
      ‖chiHat D δ‖ ^ 2 * (x0C * φE a0C⁻¹ δ +
        t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * φE (a0C⁻¹ / w) δ) by ring, hW_eq]

/-- **Section scalar comparison integrated against `‖chiHat D δ‖²` (`prop:section`).** -/
theorem indicator_Fint_ge_sectionRem {m : ℕ} (hm : 1 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    gammaC * sectionRem m D ≤
      ((2 * Real.pi) ^ m)⁻¹ * ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
  have hW_nn := indicator_Wfun_nonneg hm hD hD_fin
  have ha0_ge1 : 1 ≤ a0C := by unfold a0C; norm_num
  have hγ_nn : 0 ≤ gammaC := by unfold gammaC; norm_num
  have hmin_le : ∀ r : ℝ, 0 ≤ r → min ((r / a0C) ^ 2) 1 ≤ min (r ^ 2) 1 := fun r hr =>
    min_le_min_right 1 (pow_le_pow_left₀ (by positivity) (div_le_self hr ha0_ge1) 2)
  have hpt : ∀ (δ : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin (m - 1))),
      Wfun (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) +
        gammaC * min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1 ≤
      Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) := fun δ y => by
    have hr_nn : 0 ≤ ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) := by positivity
    have hF := Fint_ge_Wfun hr_nn
    have hdiv : ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C = ‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) := by
      rw [div_div, mul_comm]
    rw [hdiv] at hF
    have hml := hmin_le _ hr_nn; rw [hdiv] at hml
    linarith [mul_le_mul_of_nonneg_left hml hγ_nn]
  have hGm : Measurable Gfun := by
    unfold Gfun
    exact (measurable_const.mul phiFun_continuous.measurable).add
      (measurable_const.mul (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
        (f := fun u v => v * phiFun (u / v))
        ((measurable_snd.mul (phiFun_continuous.measurable.comp
          (measurable_fst.div measurable_snd))).stronglyMeasurable)).measurable)
  have hWm : Measurable Wfun := by
    unfold Wfun Top Esigma
    exact (measurable_const.add hGm).sub
      (measurable_const.mul ((measurable_const.mul (hGm.comp (measurable_const.mul measurable_id))).add
        (measurable_const.mul (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
          (f := fun u s => Gfun (s * u))
          ((hGm.comp (measurable_snd.mul measurable_fst)).stronglyMeasurable)).measurable)))
  have hW_bd : ∀ u : ℝ, 0 ≤ u → |Wfun u| ≤ 4 * (|A0C| + |x0C| + |t0C|) := fun u hu => by
    have hG_bd : ∀ v : ℝ, 0 ≤ v → |Gfun v| ≤ |x0C| + |t0C| := fun v hv => by
      unfold Gfun
      have h1 : |x0C * phiFun v| ≤ |x0C| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
          (by rw [abs_of_nonneg (phiFun_nonneg v hv)]; exact phiFun_le_one hv)
      have h2 : |∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (v / w)| ≤ 1 := by
        calc |∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (v / w)|
            ≤ ∫ w in Set.Ioo (0 : ℝ) 1, ‖w * phiFun (v / w)‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (fun w : ℝ => w * phiFun (v / w))
          _ ≤ ∫ _w in Set.Ioo (0 : ℝ) 1, (1 : ℝ) :=
              setIntegral_mono_on
                ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mono'
                  (measurable_id.mul (phiFun_continuous.measurable.comp (measurable_const.div measurable_id))).norm.aestronglyMeasurable
                  ((ae_restrict_mem measurableSet_Ioo).mono fun w hw => by
                    rw [norm_norm, Real.norm_of_nonneg (mul_nonneg hw.1.le (phiFun_nonneg _ (div_nonneg hv hw.1.le)))]
                    exact (mul_le_of_le_one_right hw.1.le (phiFun_le_one (div_nonneg hv hw.1.le))).trans hw.2.le))
                (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))
                measurableSet_Ioo fun w hw => by
                  rw [Real.norm_of_nonneg (mul_nonneg hw.1.le (phiFun_nonneg _ (div_nonneg hv hw.1.le)))]
                  exact (mul_le_of_le_one_right hw.1.le (phiFun_le_one (div_nonneg hv hw.1.le))).trans hw.2.le
          _ = 1 := by simp [Measure.real_def, Real.volume_Ioo]
      have h3 : |t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (v / w)| ≤ |t0C| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
      linarith [abs_add_le (x0C * phiFun v) (t0C * ∫ w in Set.Ioo (0 : ℝ) 1, w * phiFun (v / w))]
    have hI_le : |∫ s in Set.Ioo (0 : ℝ) 1, Gfun (s * u)| ≤ |x0C| + |t0C| := by
      calc |∫ s in Set.Ioo (0 : ℝ) 1, Gfun (s * u)|
          ≤ ∫ s in Set.Ioo (0 : ℝ) 1, ‖Gfun (s * u)‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (fun s : ℝ => Gfun (s * u))
        _ ≤ ∫ _s in Set.Ioo (0 : ℝ) 1, (|x0C| + |t0C|) :=
            setIntegral_mono_on
              ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |x0C| + |t0C|) (hC := eNorm_ne_top)).mono'
                (hGm.comp (measurable_id.mul measurable_const)).norm.aestronglyMeasurable
                ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
                  rw [norm_norm, Real.norm_eq_abs]; exact hG_bd _ (mul_nonneg hs.1.le hu)))
              (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |x0C| + |t0C|) (hC := eNorm_ne_top))
              measurableSet_Ioo fun s hs => by rw [Real.norm_eq_abs]; exact hG_bd _ (mul_nonneg hs.1.le hu)
        _ = |x0C| + |t0C| := by simp [Measure.real_def, Real.volume_Ioo]
    have hb0 : 0 ≤ b0C := by unfold b0C; norm_num
    have hb1 : 0 ≤ 1 - b0C := by unfold b0C; norm_num
    have hE_le : |Esigma (fun s => Gfun (s * u))| ≤ |x0C| + |t0C| := by
      unfold Esigma
      have h1 : |(1 - b0C) * Gfun (1 / 2 * u)| ≤ (1 - b0C) * (|x0C| + |t0C|) := by
        rw [abs_mul, abs_of_nonneg hb1]; exact mul_le_mul_of_nonneg_left (hG_bd _ (by linarith)) hb1
      have h2 : |b0C * ∫ s in Set.Ioo (0 : ℝ) 1, Gfun (s * u)| ≤ b0C * (|x0C| + |t0C|) := by
        rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left hI_le hb0
      linarith [abs_add_le ((1 - b0C) * Gfun (1 / 2 * u)) (b0C * ∫ s in Set.Ioo (0 : ℝ) 1, Gfun (s * u))]
    have hA_le := hG_bd u hu
    unfold Wfun Top; rw [abs_le] at hA_le hE_le ⊢
    constructor <;> linarith [neg_abs_le A0C, le_abs_self A0C, abs_nonneg x0C, abs_nonneg t0C, abs_nonneg A0C]
  have hFm : Measurable Fint := by
    have hV : Measurable Vint := by
      have heq : Vint = fun r => ∫ s in Set.Ioo (-1 : ℝ) 1, if 1 < s + r then aFun s ^ 2 else 0 :=
        funext fun r => by
          unfold Vint
          have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r}) :=
            measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_id.add continuous_const)).measurableSet
          rw [show {s : ℝ | s ∈ Set.Ioo (-1 : ℝ) 1 ∧ 1 < s + r} =
                Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r} from rfl,
              ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
          exact integral_congr_ae (Eventually.of_forall fun s => by
            by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [Set.indicator, hs])
      rw [heq]
      have hm : Measurable (fun q : ℝ × ℝ => if 1 < q.2 + q.1 then aFun q.2 ^ 2 else 0) :=
        Measurable.ite (measurableSet_lt measurable_const (measurable_snd.add measurable_fst))
          (by unfold aFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 ^ 2).measurable
          measurable_const
      exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        (f := fun r s => if 1 < s + r then aFun s ^ 2 else 0) hm.stronglyMeasurable).measurable
    have hT : Measurable Tint := by
      have heq : Tint = fun r => ∫ s in Set.Ioo (-1 : ℝ) 1, if 1 < s + r then aFun s ^ 3 / hFun r s else 0 :=
        funext fun r => by
          unfold Tint
          have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r}) :=
            measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_id.add continuous_const)).measurableSet
          rw [show {s : ℝ | s ∈ Set.Ioo (-1 : ℝ) 1 ∧ 1 < s + r} =
                Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r} from rfl,
              ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
          exact integral_congr_ae (Eventually.of_forall fun s => by
            by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [Set.indicator, hs])
      rw [heq]
      have hm : Measurable (fun q : ℝ × ℝ => if 1 < q.2 + q.1 then aFun q.2 ^ 3 / hFun q.1 q.2 else 0) :=
        Measurable.ite (measurableSet_lt measurable_const (measurable_snd.add measurable_fst))
          ((by unfold aFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 ^ 3).measurable.div
            (by unfold hFun; fun_prop : Continuous fun q : ℝ × ℝ => hFun q.1 q.2).measurable)
          measurable_const
      exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        (f := fun r s => if 1 < s + r then aFun s ^ 3 / hFun r s else 0) hm.stronglyMeasurable).measurable
    have hU : Measurable Uint := by
      have heq : Uint = fun r => ∫ s in Set.Ioo (-1 : ℝ) 1,
          if s + r < 1 then (4 * omegaC / Real.pi - 1) * vFun r s + omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s) else 0 :=
        funext fun r => by
          unfold Uint
          have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | s + r < 1}) :=
            measurableSet_Ioo.inter (isOpen_lt (continuous_id.add continuous_const) continuous_const).measurableSet
          rw [show {s : ℝ | s ∈ Set.Ioo (-1 : ℝ) 1 ∧ s + r < 1} =
                Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | s + r < 1} from rfl,
              ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
          exact integral_congr_ae (Eventually.of_forall fun s => by
            by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [Set.indicator, hs])
      rw [heq]
      have hv_m : Measurable (fun q : ℝ × ℝ => vFun q.1 q.2) :=
        (by unfold vFun aFun bFun; fun_prop : Continuous fun q : ℝ × ℝ => vFun q.1 q.2).measurable
      have hab_m : Measurable (fun q : ℝ × ℝ => aFun q.2 * bFun q.1 q.2) :=
        (by unfold aFun bFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 * bFun q.1 q.2).measurable
      have hm : Measurable (fun q : ℝ × ℝ =>
          if q.2 + q.1 < 1 then (4 * omegaC / Real.pi - 1) * vFun q.1 q.2 +
            omegaC ^ 2 * vFun q.1 q.2 ^ 2 / (aFun q.2 * bFun q.1 q.2) else 0) :=
        Measurable.ite (measurableSet_lt (measurable_snd.add measurable_fst) measurable_const)
          ((measurable_const.mul hv_m).add ((measurable_const.mul (hv_m.pow_const 2)).div hab_m))
          measurable_const
      exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        (f := fun r s => if s + r < 1 then (4 * omegaC / Real.pi - 1) * vFun r s +
          omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s) else 0) hm.stronglyMeasurable).measurable
    unfold Fint; exact ((measurable_const.mul hV).sub hU).sub (measurable_const.mul hT)
  have hF_bd : ∀ r : ℝ, 0 ≤ r → |Fint r| ≤ 4 * (|A0C| + |x0C| + |t0C|) + gammaC + 4 := fun r hr => by
    have hlo : -(4 * (|A0C| + |x0C| + |t0C|) + gammaC + 4) ≤ Fint r := by
      have hF := Fint_ge_Wfun hr
      have hW := (abs_le.mp (hW_bd (r / a0C) (by unfold a0C; positivity))).1
      have hm0 : 0 ≤ min (r ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
      nlinarith [hγ_nn, hF, hW, hm0]
    have hhi : Fint r ≤ 4 := by
      unfold Fint
      have hV_le : Vint r ≤ 2 := by
        unfold Vint
        let Sr : Set ℝ := {s : ℝ | s ∈ Set.Ioo (-1 : ℝ) 1 ∧ 1 < s + r}
        have hSr_m : MeasurableSet Sr :=
          measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_id.add measurable_const))
        have hSr_sub : Sr ⊆ Set.Ioo (-1 : ℝ) 1 := fun _ h => h.1
        calc ∫ s in Sr, aFun s ^ 2
            ≤ ∫ _s in Sr, (1 : ℝ) :=
              setIntegral_mono_on
                (((by unfold aFun; fun_prop : Continuous fun s : ℝ => aFun s ^ 2).continuousOn.integrableOn_Icc).mono_set
                  (hSr_sub.trans Set.Ioo_subset_Icc_self))
                (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hSr_sub) measure_Ioo_lt_top).ne) (hC := by simp))
                hSr_m fun s hs => by
                  unfold aFun; rw [Real.sq_sqrt (by nlinarith [hs.1.1, hs.1.2])]; nlinarith [sq_nonneg s]
          _ = (volume Sr).toReal := by simp [Measure.real_def]
          _ ≤ (volume (Set.Ioo (-1 : ℝ) 1)).toReal :=
              ENNReal.toReal_mono measure_Ioo_lt_top.ne (measure_mono hSr_sub)
          _ = 2 := by rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
      have hU_nn : 0 ≤ Uint r :=
        setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt (measurable_id.add measurable_const) measurable_const))
          fun _ _ => add_nonneg
            (mul_nonneg (by unfold omegaC; linarith [four_omega_div_pi_sub_one_pos]) (by unfold vFun; positivity))
            (div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      have hT_nn : 0 ≤ Tint r :=
        setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_id.add measurable_const)))
          fun _ _ => div_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (Real.sqrt_nonneg _)
      have hκ : 0 ≤ kappaC ∧ kappaC ≤ 1 := by unfold kappaC; norm_num
      have hβ : 0 ≤ betaC := by unfold betaC; norm_num
      nlinarith
    rw [abs_le]; exact ⟨hlo, by linarith [abs_nonneg A0C, abs_nonneg x0C, abs_nonneg t0C, hγ_nn]⟩
  have houter_int : ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C → Measurable g → (∀ r, 0 ≤ r → |g r| ≤ C) →
      Integrable (fun δ : EuclideanSpace ℝ (Fin m) => ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * g (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) volume :=
    fun g C hC hgm hgb => by
      have hsq : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
      have hmeas_in : Measurable (fun δ : EuclideanSpace ℝ (Fin m) =>
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * g (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) :=
        (StronglyMeasurable.integral_prod_right
          (ν := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1))
          (f := fun δ y => Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * g (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))
          ((((hsq.comp measurable_snd).pow_const 3).mul
            (hgm.comp ((continuous_norm.measurable.comp measurable_fst).div
              (hsq.comp measurable_snd)))).stronglyMeasurable)).measurable
      refine ((chiHat_norm_sq_integrable hD hD_fin).mul_const (C * unitBallVolume (m - 1))).mono'
        ((((chiHat_continuous hD hD_fin).norm.pow 2).measurable.mul hmeas_in).aestronglyMeasurable)
        (Eventually.of_forall fun δ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hin_le : |∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
              Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * g (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))| ≤
              C * unitBallVolume (m - 1) := by
            calc _ ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
                    ‖Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * g (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))‖ :=
                    norm_integral_le_integral_norm _
              _ ≤ ∫ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1, C :=
                  setIntegral_mono_on
                    ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := C) (hC := eNorm_ne_top)).mono'
                      (((hsq.pow_const 3).mul (hgm.comp (measurable_const.div hsq))).norm.aestronglyMeasurable)
                      (Eventually.of_forall fun y => by
                        rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
                        exact (mul_le_of_le_one_left (abs_nonneg _)
                          (pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))).trans
                          (hgb _ (by positivity))))
                    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C) (hC := eNorm_ne_top))
                    Metric.isOpen_ball.measurableSet fun y _ => by
                      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
                      exact (mul_le_of_le_one_left (abs_nonneg _)
                        (pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))).trans
                        (hgb _ (by positivity))
              _ = C * unitBallVolume (m - 1) := by simp [unitBallVolume, Measure.real_def, mul_comm]
          exact mul_le_mul_of_nonneg_left hin_le (sq_nonneg _))
  have hinner_int : ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C → Measurable g → (∀ r, 0 ≤ r → |g r| ≤ C) →
      ∀ δ : EuclideanSpace ℝ (Fin m),
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * g (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) (Metric.ball 0 1) volume :=
    fun g C hC hgm hgb δ => by
      have hsq : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
      exact (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C) (hC := eNorm_ne_top)).mono'
        (((hsq.pow_const 3).mul (hgm.comp (measurable_const.div hsq))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one))).trans
            (hgb _ (by positivity)))
  have hiW := houter_int (fun r => Wfun (r / a0C)) (4 * (|A0C| + |x0C| + |t0C|))
    (by positivity) (hWm.comp (measurable_id.div measurable_const))
    (fun r hr => hW_bd _ (by unfold a0C; positivity))
  have hiR := houter_int (fun r => gammaC * min ((r / a0C) ^ 2) 1) gammaC hγ_nn
    (measurable_const.mul (((measurable_id.div measurable_const).pow_const 2).min measurable_const))
    (fun r _ => by rw [abs_of_nonneg (mul_nonneg hγ_nn (le_min (sq_nonneg _) zero_le_one))]; exact mul_le_of_le_one_right hγ_nn (min_le_right _ _))
  have hiF := houter_int Fint (4 * (|A0C| + |x0C| + |t0C|) + gammaC + 4)
    (by positivity [hγ_nn]) hFm hF_bd
  have hmono : (∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Wfun (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C)) +
      (∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (gammaC * min ((‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C) ^ 2) 1)) ≤
      ∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
    rw [← integral_add hiW hiR]
    refine integral_mono ((hiW.add hiR).congr (Eventually.of_forall fun _ => rfl)) hiF fun δ => ?_
    dsimp only; rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 := hinner_int (fun r => Wfun (r / a0C)) (4 * (|A0C| + |x0C| + |t0C|))
      (by positivity) (hWm.comp (measurable_id.div measurable_const))
      (fun r hr => hW_bd _ (by unfold a0C; positivity)) δ
    have h2 := hinner_int (fun r => gammaC * min ((r / a0C) ^ 2) 1) gammaC hγ_nn
      (measurable_const.mul (((measurable_id.div measurable_const).pow_const 2).min measurable_const))
      (fun r _ => by rw [abs_of_nonneg (mul_nonneg hγ_nn (le_min (sq_nonneg _) zero_le_one))]; exact mul_le_of_le_one_right hγ_nn (min_le_right _ _)) δ
    have h3 := hinner_int Fint (4 * (|A0C| + |x0C| + |t0C|) + gammaC + 4) (by positivity [hγ_nn]) hFm hF_bd δ
    rw [← integral_add h1 h2]
    refine setIntegral_mono_on ((h1.add h2).congr (Eventually.of_forall fun _ => rfl)) h3
      Metric.isOpen_ball.measurableSet fun y _ => ?_
    change Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Wfun (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C) +
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (gammaC * min ((‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C) ^ 2) 1) ≤ _
    rw [show ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C = ‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) by rw [div_div, mul_comm]]
    linarith [mul_le_mul_of_nonneg_left (hpt δ y) (pow_nonneg (Real.sqrt_nonneg (1 - ‖y‖ ^ 2)) 3)]
  have hW_eq' : ∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Wfun (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C) =
      ∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Wfun (‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) :=
    integral_congr_ae (Eventually.of_forall fun δ => by
      dsimp only; congr 1; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => by
        rw [div_div, mul_comm (Real.sqrt (1 - ‖y‖ ^ 2)) a0C])
  have hR_eq' : ∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * (gammaC * min ((‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C) ^ 2) 1) =
      gammaC * ∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1 := by
    rw [← integral_const_mul gammaC]
    refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
    dsimp only
    rw [show (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
          (gammaC * min ((‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2) / a0C) ^ 2) 1)) =
        fun y => gammaC * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
          min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1) by
          ext y; rw [div_div, mul_comm (Real.sqrt (1 - ‖y‖ ^ 2)) a0C]; ring,
      integral_const_mul]; ring
  rw [hW_eq', hR_eq'] at hmono
  have hc_pos : (0 : ℝ) < ((2 * Real.pi) ^ m)⁻¹ := by positivity [Real.pi_pos]
  have hmul := mul_le_mul_of_nonneg_left hmono hc_pos.le
  unfold sectionRem; linarith [mul_nonneg hc_pos.le hW_nn]

end DirichletHalfOrder
