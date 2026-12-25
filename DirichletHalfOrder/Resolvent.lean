module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Resolvents and divided differences (`sec:res`)

This module formalizes Section 7 of the paper:
* `def:res`: `R_s = (I - 2sT + s²I)⁻¹`, `h_s = (2T - sI) R_s`, `q = ∫ R_s dμ_s`,
  `f = ∫ h_s dμ_s`, `M = 2q`, `J(s, v) = (1 - sv)⁻¹`, `α = 2/π`, `dμ_s = ds / π`.
* `lem:endpoint`: `∬ J(s,v) (p(s) - p(v))/(s - v) dμ_s dμ_v = (p(1) - p(-1))/4`
  and `∬ J dμ_s dμ_v = 1/2`.
* `lem:res`: `q² = (I - T²)⁻¹ / 4`, `M = (I - T²)⁻¹/²`, `f² - q² = 2 ∬ J R_s - I`,
  and `Df(T)[H] = 2 ∫ R_s H R_s dμ_s`.
* `lem:ddhilb`: Hilbert-space divided-difference inequality.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Matrix BigOperators InnerProductSpace Topology

namespace DirichletHalfOrder

/-- `α = 2 / π`. -/
noncomputable def alphaC : ℝ := 2 / Real.pi

/-- Kernel `J(s, v) = (1 - s v)⁻¹`. -/
noncomputable def Jker (s v : ℝ) : ℝ := (1 - s * v)⁻¹

/-- Scalar divided difference `(p(s) - p(v)) / (s - v)`, assigned `p'(s)` on the diagonal. -/
noncomputable def divDiff (p : ℝ → ℝ) (s v : ℝ) : ℝ :=
  if s = v then deriv p s else (p s - p v) / (s - v)

/-- Scalar resolvent `r_s(t) = (1 - 2 s t + s²)⁻¹`. -/
noncomputable def rScal (s t : ℝ) : ℝ := (1 - 2 * s * t + s ^ 2)⁻¹

/-- Scalar auxiliary function `h_s(t) = (2 t - s) r_s(t)`. -/
noncomputable def hScal (s t : ℝ) : ℝ := (2 * t - s) * rScal s t

theorem denom_pos {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| < 1) :
    0 < 1 - 2 * s * t + s ^ 2 := by
  have ht2 : t ^ 2 < 1 := by nlinarith [abs_lt.mp ht]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs]
  have h1 : 1 - 2 * s * t + s ^ 2 = (s - t) ^ 2 + (1 - t ^ 2) := by ring
  nlinarith [sq_nonneg (s - t)]

theorem denom_ge_one_sub_sq {s t : ℝ} (_ht : |t| < 1) :
    1 - t ^ 2 ≤ 1 - 2 * s * t + s ^ 2 := by
  nlinarith [sq_nonneg (s - t)]

/-- Algebraic divided-difference identities of Lemma `lem:res` (scalar version). -/
theorem rScal_divDiff {s v t : ℝ} (hs : |s| ≤ 1) (hv : |v| ≤ 1) (ht : |t| < 1) (hneq : s ≠ v) :
    Jker s v * ((s * rScal s t - v * rScal v t) / (s - v)) = rScal s t * rScal v t := by
  have h1 : 1 - 2 * s * t + s ^ 2 ≠ 0 := (denom_pos hs ht).ne'
  have h2 : 1 - 2 * v * t + v ^ 2 ≠ 0 := (denom_pos hv ht).ne'
  have h3 : 1 - s * v ≠ 0 := by
    rcases abs_le.mp hs with ⟨hs1, hs2⟩
    rcases abs_le.mp hv with ⟨hv1, hv2⟩
    intro heq
    have hsv : s * v = 1 := by linarith
    have hs_eq_v : s = v := by
      have ha : 0 ≤ (1 - s) * (1 + v) := mul_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ (1 + s) * (1 - v) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (s - v)]
    exact hneq hs_eq_v
  have h4 : s - v ≠ 0 := sub_ne_zero.mpr hneq
  unfold Jker rScal
  have hcancel : ∀ (a b : ℝ), a ≠ 0 → b ≠ 0 →
      (s * a⁻¹ - v * b⁻¹) = (s * b - v * a) * (a⁻¹ * b⁻¹) := fun a b ha hb => by
    have h1 : s * b * (a⁻¹ * b⁻¹) = s * a⁻¹ := by
      calc s * b * (a⁻¹ * b⁻¹) = s * a⁻¹ * (b * b⁻¹) := by ring
        _ = s * a⁻¹ := by rw [mul_inv_cancel₀ hb, mul_one]
    have h2 : v * a * (a⁻¹ * b⁻¹) = v * b⁻¹ := by
      calc v * a * (a⁻¹ * b⁻¹) = v * b⁻¹ * (a * a⁻¹) := by ring
        _ = v * b⁻¹ := by rw [mul_inv_cancel₀ ha, mul_one]
    rw [sub_mul, h1, h2]
  have heq := hcancel (1 - 2 * s * t + s ^ 2) (1 - 2 * v * t + v ^ 2) h1 h2
  have hpoly : s * (1 - 2 * v * t + v ^ 2) - v * (1 - 2 * s * t + s ^ 2) =
      (1 - s * v) * (s - v) := by ring
  rw [inv_mul_eq_div, heq, hpoly]
  calc (1 - s * v) * (s - v) * ((1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * v * t + v ^ 2)⁻¹) / (s - v) /
        (1 - s * v)
      = ((1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * v * t + v ^ 2)⁻¹) *
          (((1 - s * v) / (1 - s * v)) * ((s - v) / (s - v))) := by ring
    _ = (1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * v * t + v ^ 2)⁻¹ := by
        rw [div_self h3, div_self h4, mul_one, mul_one]

theorem hScal_divDiff {s v t : ℝ} (hs : |s| ≤ 1) (hv : |v| ≤ 1) (ht : |t| < 1) (hneq : s ≠ v) :
    (hScal s t - hScal v t) / (s - v) = hScal s t * hScal v t - rScal s t * rScal v t := by
  have h1 : 1 - 2 * s * t + s ^ 2 ≠ 0 := (denom_pos hs ht).ne'
  have h2 : 1 - 2 * v * t + v ^ 2 ≠ 0 := (denom_pos hv ht).ne'
  have h4 : s - v ≠ 0 := sub_ne_zero.mpr hneq
  unfold hScal rScal
  rw [div_eq_iff h4]
  have heq : (2 * t - s) * (1 - 2 * s * t + s ^ 2)⁻¹ - (2 * t - v) * (1 - 2 * v * t + v ^ 2)⁻¹ =
      ((2 * t - s) * (1 - 2 * v * t + v ^ 2) - (2 * t - v) * (1 - 2 * s * t + s ^ 2)) *
        ((1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * v * t + v ^ 2)⁻¹) := by
    have h1' : (2 * t - s) * (1 - 2 * v * t + v ^ 2) *
        ((1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * v * t + v ^ 2)⁻¹) =
        (2 * t - s) * (1 - 2 * s * t + s ^ 2)⁻¹ := by
      calc _ = (2 * t - s) * (1 - 2 * s * t + s ^ 2)⁻¹ *
            ((1 - 2 * v * t + v ^ 2) * (1 - 2 * v * t + v ^ 2)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h2, mul_one]
    have h2' : (2 * t - v) * (1 - 2 * s * t + s ^ 2) *
        ((1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * v * t + v ^ 2)⁻¹) =
        (2 * t - v) * (1 - 2 * v * t + v ^ 2)⁻¹ := by
      calc _ = (2 * t - v) * (1 - 2 * v * t + v ^ 2)⁻¹ *
            ((1 - 2 * s * t + s ^ 2) * (1 - 2 * s * t + s ^ 2)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h1, mul_one]
    have hres : ((2 * t - s) * (1 - 2 * v * t + v ^ 2) - (2 * t - v) * (1 - 2 * s * t + s ^ 2)) *
        ((1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * v * t + v ^ 2)⁻¹) =
        (2 * t - s) * (1 - 2 * s * t + s ^ 2)⁻¹ - (2 * t - v) * (1 - 2 * v * t + v ^ 2)⁻¹ := by
      rw [sub_mul, h1', h2']
    exact hres.symm
  rw [heq]
  have hpoly : (2 * t - s) * (1 - 2 * v * t + v ^ 2) - (2 * t - v) * (1 - 2 * s * t + s ^ 2) =
      ((2 * t - s) * (2 * t - v) - 1) * (s - v) := by ring
  rw [hpoly]; ring

theorem mul_hScal_eq {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| < 1) :
    s * hScal s t = rScal s t - 1 := by
  have h1 : 1 - 2 * s * t + s ^ 2 ≠ 0 := (denom_pos hs ht).ne'
  unfold hScal rScal
  have heq : s * (2 * t - s) = 1 - (1 - 2 * s * t + s ^ 2) := by ring
  rw [← mul_assoc, heq, sub_mul, one_mul, mul_inv_cancel₀ h1]

/-- `∫_{-1}^1 (1 + s²)⁻¹ ds / π = 1/2`. -/
theorem integral_inv_one_add_sq_div_pi :
    (∫ s in Set.Ioo (-1 : ℝ) 1, (1 + s ^ 2)⁻¹) / Real.pi = 1 / 2 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hcont : Continuous (fun s : ℝ => (1 + s ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ (fun s => ne_of_gt (by positivity : 0 < 1 + s ^ 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => by simpa [one_div] using Real.hasDerivAt_arctan s)
    (hcont.intervalIntegrable (-1) 1)
  rw [hftc, Real.arctan_one, Real.arctan_neg, Real.arctan_one]
  field_simp [Real.pi_pos.ne']
  ring

/-- `log` is integrable on `(0, 1)`. -/
private theorem integrableOn_log_Ioo : IntegrableOn Real.log (Set.Ioo (0 : ℝ) 1) volume := by
  have hnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ -Real.log x := fun x hx =>
    neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
  have hlim : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log x) = ENNReal.ofReal 1 := by
    have hseq : ∀ n : ℕ,
        ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1).indicator
            (fun x => ENNReal.ofReal (-Real.log x)) x =
        ENNReal.ofReal (1 + (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)) -
          1 / ((n : ℝ) + 2)) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by rw [div_lt_one (by positivity)]; linarith
      rw [lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo_left hε0.le)]
      have hcont : ContinuousOn (fun x => -Real.log x) (Set.Icc ε 1) :=
        (Real.continuousOn_log.mono fun (x : ℝ) (hx : x ∈ Set.Icc ε 1) =>
          Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le hε0 hx.1).ne').neg
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact hnn x ⟨lt_trans hε0 hx.1, hx.2⟩)]
      congr 1
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hε1.le]
      have hd : ∀ x ∈ Set.uIcc ε 1, HasDerivAt (fun t => t - t * Real.log t) (-Real.log x) x := by
        intro x hx; rw [Set.uIcc_of_le hε1.le] at hx
        have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
        have h := (hasDerivAt_id x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne'))
        have hder : 1 - (1 * Real.log x + x * x⁻¹) = -Real.log x := by
          field_simp [hx0.ne']; ring
        exact h.congr_deriv hder
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hε1.le)]
      simp [Real.log_one]; ring
    have hmono : Monotone (fun n : ℕ => fun x : ℝ =>
        (Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1).indicator
          (fun x => ENNReal.ofReal (-Real.log x)) x) := by
      intro m n hmn x
      apply Set.indicator_le_indicator_of_subset
        (Set.Ioo_subset_Ioo_left (by gcongr)) (fun _ => bot_le)
    have hsup : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (⨆ n : ℕ, (Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1).indicator
          (fun x => ENNReal.ofReal (-Real.log x)) x) = ENNReal.ofReal (-Real.log x) := by
      intro x hx; apply le_antisymm
      · exact iSup_le fun n => Set.indicator_le_self _ _ x
      · obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
        have hlt : (1 : ℝ) / ((n : ℝ) + 2) < x := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 < x * (n : ℝ) := by
            have := mul_lt_mul_of_pos_left hn hx.1
            rwa [mul_inv_cancel₀ hx.1.ne'] at this
          nlinarith [hx.1]
        have hmem : x ∈ Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1 := ⟨hlt, hx.2⟩
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
    have hl := lintegral_iSup (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (f := fun n : ℕ => fun x : ℝ => (Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1).indicator
        (fun x => ENNReal.ofReal (-Real.log x)) x)
      (fun n => (ENNReal.measurable_ofReal.comp Real.measurable_log.neg).indicator measurableSet_Ioo)
      hmono
    rw [← lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hsup x hx), hl]
    simp_rw [hseq]
    have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlog0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)))
        atTop (𝓝 0) := by
      have hbd : ∀ n : ℕ, -2 * Real.sqrt (1 / ((n : ℝ) + 2)) ≤
          (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)) ∧
          (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)) ≤ 0 := fun n => by
        set u : ℝ := 1 / ((n : ℝ) + 2)
        have hu0 : 0 < u := by positivity
        have hu1 : u ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hu0.le (Real.log_nonpos hu0.le hu1)⟩
        have hl : Real.log ((Real.sqrt u)⁻¹) ≤ (Real.sqrt u)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu0))
        rw [Real.log_inv, Real.log_sqrt hu0.le] at hl
        have h1 : -Real.log u ≤ 2 / Real.sqrt u := by rw [div_eq_mul_inv]; linarith
        have h2 : u * (-Real.log u) ≤ u * (2 / Real.sqrt u) := mul_le_mul_of_nonneg_left h1 hu0.le
        have h3 : u * (2 / Real.sqrt u) = 2 * Real.sqrt u := by
          have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
          field_simp [(Real.sqrt_pos.mpr hu0).ne']; linarith
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using ((Real.continuous_sqrt.tendsto 0).comp hε).const_mul (-2))
        tendsto_const_nhds (fun n => (hbd n).1) (fun n => (hbd n).2)
    have htR : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)) -
        1 / ((n : ℝ) + 2))) atTop (𝓝 (ENNReal.ofReal 1)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using ((tendsto_const_nhds.add hlog0).sub hε)
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn => by
      simp_rw [← hseq]; exact lintegral_mono (hmono hmn)) htR
  have hneg : IntegrableOn (fun x => -Real.log x) (Set.Ioo (0 : ℝ) 1) volume :=
    ⟨Real.measurable_log.neg.aestronglyMeasurable, by
      change ∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖-Real.log x‖ₑ < ⊤
      have : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖-Real.log x‖ₑ =
          ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log x) :=
        lintegral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Real.eNorm_eq_ofReal (hnn x hx)])
      rw [this, hlim]; exact ENNReal.ofReal_lt_top⟩
  simpa using hneg.neg

/-- Integrability of `(1 - |sv|)⁻¹` on `(-1, 1)²` (`lem:endpoint`). -/
theorem integrable_Jker_Ioo :
    Integrable (fun p : ℝ × ℝ => Jker p.1 p.2)
      ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
  have hlog_int : IntegrableOn (fun x : ℝ => -Real.log (1 - x)) (Set.Ioo (0 : ℝ) 1) volume := by
    have hpre : (fun x : ℝ => 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp_neg : MeasurePreserving (fun x : ℝ => -x) volume volume := by
      haveI : (volume : Measure ℝ).IsNegInvariant :=
        ⟨by
          refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
          change Measure.map Neg.neg volume (Set.Ioc a b) = volume (Set.Ioc a b)
          rw [Measure.map_apply measurable_neg measurableSet_Ioc]
          have hpre : Neg.neg ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
            ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [hpre, Real.volume_Ico, Real.volume_Ioc]; ring_nf⟩
      exact Measure.measurePreserving_neg volume
    have hmp : MeasurePreserving (fun x : ℝ => 1 - x) volume volume := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) 1).comp hmp_neg
      exact by simpa only [Function.comp_def, sub_eq_add_neg] using h
    have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
      (s := Set.Ioo (0 : ℝ) 1) (f := Real.log)).mpr integrableOn_log_Ioo
    rw [hpre] at hcomp
    exact hcomp.neg
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
      (volume.restrict (Set.Ioo (-1 : ℝ) 1))), p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hdom_int : Integrable (fun p : ℝ × ℝ => (1 - |p.1| * |p.2|)⁻¹)
      ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
    have htonelli : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (1 - |p.1| * |p.2|)⁻¹
        ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) < ⊤ := by
      rw [lintegral_prod _ (by fun_prop)]
      have hinner : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
          ∫⁻ v in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (1 - |s| * |v|)⁻¹ =
            ENNReal.ofReal (if s = 0 then 2 else -2 * Real.log (1 - |s|) / |s|) := by
        intro s hs
        have habs_lt : |s| < 1 := abs_lt.mpr hs
        have hpos : ∀ v ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ (1 - |s| * |v|)⁻¹ := fun v hv => by
          have : |s| * |v| < 1 := by nlinarith [abs_lt.mpr hv, abs_nonneg s, abs_nonneg v]
          exact inv_nonneg.mpr (by linarith)
        have hcont : ContinuousOn (fun v => (1 - |s| * |v|)⁻¹) (Set.Icc (-1) 1) :=
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id.abs)).inv₀
            (fun v hv => by
              have : |s| * |v| < 1 := by nlinarith [abs_le.mpr hv, abs_nonneg s, abs_nonneg v]
              change 1 - |s| * |v| ≠ 0; linarith)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv; exact hpos v hv)]
        congr 1
        by_cases hs0 : s = 0
        · subst hs0; simp; norm_num
        · rw [ite_eq_right hs0]
          have hs_pos : 0 < |s| := abs_pos.mpr hs0
          have hsym : ∫ v in Set.Ioo (-1 : ℝ) 1, (1 - |s| * |v|)⁻¹ =
              2 * ∫ v in Set.Ioo (0 : ℝ) 1, (1 - |s| * v)⁻¹ := by
            have hI1 : IntervalIntegrable (fun v => (1 - |s| * |v|)⁻¹) volume (-1) 0 :=
              (hcont.mono (Set.Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc (by norm_num)
            have hI2 : IntervalIntegrable (fun v => (1 - |s| * |v|)⁻¹) volume 0 1 :=
              (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc zero_le_one
            rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
              ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
            have hleft : ∫ v in (-1 : ℝ)..0, (1 - |s| * |v|)⁻¹ =
                ∫ v in (0 : ℝ)..1, (1 - |s| * v)⁻¹ := by
              have hc := intervalIntegral.integral_comp_neg (fun v => (1 - |s| * |v|)⁻¹) (a := (0 : ℝ)) (b := 1)
              simp only [neg_zero, abs_neg] at hc
              rw [← hc]
              exact intervalIntegral.integral_congr fun v hv => by
                rw [Set.uIcc_of_le zero_le_one] at hv; rw [abs_of_nonneg hv.1]
            have hright : ∫ v in (0 : ℝ)..1, (1 - |s| * |v|)⁻¹ =
                ∫ v in (0 : ℝ)..1, (1 - |s| * v)⁻¹ :=
              intervalIntegral.integral_congr fun v hv => by
                rw [Set.uIcc_of_le zero_le_one] at hv; rw [abs_of_nonneg hv.1]
            rw [hleft, hright, setIntegral_congr_set Ioo_ae_eq_Ioc,
              ← intervalIntegral.integral_of_le zero_le_one]
            ring
          rw [hsym, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun x => -Real.log (1 - |s| * x) / |s|) (1 - |s| * v)⁻¹ v := by
            intro v hv; rw [Set.uIcc_of_le zero_le_one] at hv
            have hden : 0 < 1 - |s| * v := by nlinarith [hv.1, hv.2]
            have h1 := ((hasDerivAt_id v).const_mul |s|).const_sub 1 |>.log hden.ne'
            have h2 := h1.neg.div_const |s|
            exact h2.congr_deriv (by simp only [id_eq]; field_simp [hs_pos.ne', hden.ne'])
          have hc : ContinuousOn (fun v => (1 - |s| * v)⁻¹) (Set.Icc 0 1) :=
            (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
              (fun v hv => by change 1 - |s| * v ≠ 0; nlinarith [hv.1, hv.2])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)]
          simp [Real.log_one]; ring
      rw [lintegral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hinner s hs)]
      have hbd : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
          (if s = 0 then (2 : ℝ) else -2 * Real.log (1 - |s|) / |s|) ≤
            4 * (1 - Real.log (1 - |s|)) := by
        intro s hs
        by_cases hs0 : s = 0
        · subst hs0; simp; norm_num
        · rw [ite_eq_right hs0]
          have habs_pos : 0 < |s| := abs_pos.mpr hs0
          have habs_lt : |s| < 1 := abs_lt.mpr hs
          have hlog_neg : Real.log (1 - |s|) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          by_cases hhalf : |s| ≤ 1 / 2
          · have h1 : -Real.log (1 - |s|) ≤ 2 * |s| := by
              have hl := Real.log_le_sub_one_of_pos (show 0 < (1 - |s|)⁻¹ by positivity)
              rw [Real.log_inv] at hl
              have heq : (1 - |s|)⁻¹ - 1 = |s| / (1 - |s|) := by
                field_simp [(by linarith : 1 - |s| ≠ 0)]; ring
              rw [heq] at hl
              have hdiv : |s| / (1 - |s|) ≤ 2 * |s| := by
                rw [div_le_iff₀ (by linarith : 0 < 1 - |s|)]; nlinarith
              linarith
            have h2 : -2 * Real.log (1 - |s|) / |s| ≤ 4 := by
              rw [div_le_iff₀ habs_pos]; linarith
            linarith
          · have h1 : 1 / 2 ≤ |s| := le_of_not_ge hhalf
            have h2 : -2 * Real.log (1 - |s|) / |s| ≤ -4 * Real.log (1 - |s|) := by
              rw [div_le_iff₀ habs_pos]; nlinarith
            linarith
      calc ∫⁻ s in Set.Ioo (-1 : ℝ) 1,
              ENNReal.ofReal (if s = 0 then 2 else -2 * Real.log (1 - |s|) / |s|)
          ≤ ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (4 * (1 - Real.log (1 - |s|))) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact ENNReal.ofReal_le_ofReal (hbd s hs)
        _ < ⊤ := by
            have hI : IntegrableOn (fun s : ℝ => 4 * (1 - Real.log (1 - |s|)))
                (Set.Ioo (-1 : ℝ) 1) volume := by
              have hright : IntegrableOn (fun s : ℝ => 1 - Real.log (1 - s))
                  (Set.Ioo (0 : ℝ) 1) volume :=
                (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hlog_int
              have hleft : IntegrableOn (fun s : ℝ => 1 - Real.log (1 + s))
                  (Set.Ioo (-1 : ℝ) 0) volume := by
                have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
                  ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
                  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
                haveI : (volume : Measure ℝ).IsNegInvariant :=
                  ⟨by
                    refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
                    change Measure.map Neg.neg volume (Set.Ioc a b) = volume (Set.Ioc a b)
                    rw [Measure.map_apply measurable_neg measurableSet_Ioc]
                    have hp : Neg.neg ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
                      ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
                      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
                    rw [hp, Real.volume_Ico, Real.volume_Ioc]; ring_nf⟩
                have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
                  (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioo (0 : ℝ) 1)
                  (f := fun s : ℝ => 1 - Real.log (1 - s)) |>.mpr hright
                rw [hpre] at h
                exact h.congr_fun (fun s _ => by simp [Function.comp_def, sub_eq_add_neg]) measurableSet_Ioo
              have hsplit : Set.Ioo (-1 : ℝ) 1 =ᵐ[volume] Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
                have : Set.Ioo (-1 : ℝ) 1 \ {0} = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
                  ext s; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
                  constructor
                  · rintro ⟨⟨h1, h2⟩, hne⟩
                    rcases lt_or_gt_of_ne hne with h | h
                    · exact Or.inl ⟨h1, h⟩
                    · exact Or.inr ⟨h, h2⟩
                  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                    · exact ⟨⟨h1, by linarith⟩, by linarith⟩
                    · exact ⟨⟨by linarith, h2⟩, by linarith⟩
                rw [← this]
                exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
                  Real.volume_singleton)).symm
              refine (((hleft.congr_fun (fun s hs => by simp [abs_of_neg hs.2, sub_eq_add_neg])
                measurableSet_Ioo).union
                (hright.congr_fun (fun s hs => by simp [abs_of_pos hs.1]) measurableSet_Ioo)).congr_set_ae
                hsplit).const_mul 4
            have hnn : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ 4 * (1 - Real.log (1 - |s|)) := fun s hs => by
              have : Real.log (1 - |s|) ≤ 0 :=
                Real.log_nonpos (by linarith [abs_lt.mpr hs]) (by linarith [abs_nonneg s])
              linarith
            rw [← ofReal_integral_eq_lintegral_ofReal hI
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hnn s hs)]
            exact ENNReal.ofReal_lt_top
    refine ⟨(measurable_const.sub ((continuous_abs.measurable.comp measurable_fst).mul (continuous_abs.measurable.comp measurable_snd))).inv.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt ?_ htonelli
    refine lintegral_mono_ae ?_
    filter_upwards [hprod_ae] with ⟨s, v⟩ ⟨hs, hv⟩
    have hpos : 0 ≤ (1 - |s| * |v|)⁻¹ := inv_nonneg.mpr (by
      have : |s| * |v| < 1 := by nlinarith [abs_lt.mpr hs, abs_lt.mpr hv, abs_nonneg s, abs_nonneg v]
      linarith)
    exact le_of_eq (Real.eNorm_eq_ofReal hpos)
  refine hdom_int.mono' (measurable_const.sub (measurable_fst.mul measurable_snd)).inv.aestronglyMeasurable ?_
  filter_upwards [hprod_ae] with ⟨s, v⟩ ⟨hs, hv⟩
  have h1 : |s * v| < 1 := by
    rw [abs_mul]; nlinarith [abs_lt.mpr hs, abs_lt.mpr hv, abs_nonneg s, abs_nonneg v]
  have h2 : 0 < 1 - |s| * |v| := by rw [← abs_mul]; linarith
  have h3 : 1 - |s| * |v| ≤ 1 - s * v := by linarith [le_abs_self (s * v), abs_mul s v]
  unfold Jker
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le h2 h3))]
  exact inv_anti₀ h2 h3

/-- Shift integral `∫_ℝ (q(tanh(y+z)) - q(tanh y)) dy = z * (q 1 - q (-1))` for `C¹` `q`. -/
private theorem shift_integral_tanh {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (z : ℝ) :
    ∫ y : ℝ, (q (Real.tanh (y + z)) - q (Real.tanh y)) = z * (q 1 - q (-1)) := by
  have htanh_mem : ∀ x : ℝ, Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := fun x => by
    constructor <;> rw [Real.tanh_eq_sinh_div_cosh]
    · rw [lt_div_iff₀ (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos x]
    · rw [div_lt_iff₀ (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  have htanh_deriv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := fun x => by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    convert h using 1
    field_simp [(Real.cosh_pos x).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hderiv_q : Continuous (deriv q) := hq.continuous_deriv le_rfl
  obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hderiv_q.abs.continuousOn
  set M := |deriv q t0|
  let g : ℝ → ℝ := fun y => q (Real.tanh y)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹) y :=
    fun y => (hq.differentiable one_ne_zero (Real.tanh y)).hasDerivAt.comp y (htanh_deriv y)
  have hcont_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have htanh_inf : Tendsto Real.tanh atTop (𝓝 1) := by
    have heq : ∀ x : ℝ, Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
      intro x; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have : Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [this]; field_simp [hexp]
    have hfun : Real.tanh = fun x => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := funext heq
    rw [hfun]
    have h0 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).div
      (tendsto_const_nhds (x := (1 : ℝ)) |>.add h0) (by norm_num)
    simpa only [Pi.div_def, sub_zero, add_zero, div_one] using h
  have hg'_int : Integrable (fun y : ℝ => deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹) volume := by
    have hsech2_int : Integrable (fun y : ℝ => (Real.cosh y ^ 2)⁻¹) volume := by
      refine integrableOn_univ.mp ?_
      have h : ∫⁻ y : ℝ, ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹) = ENNReal.ofReal 2 := by
        have hval : ∀ R : ℝ, ∫ y in (-R)..R, (Real.cosh y ^ 2)⁻¹ = 2 * Real.tanh R := by
          intro R
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => htanh_deriv y)
            ((Real.continuous_cosh.pow 2).inv₀ (fun y => pow_ne_zero 2 (Real.cosh_pos y).ne')
              |>.intervalIntegrable _ _), Real.tanh_neg]; ring
        have hlim : Tendsto (fun n : ℕ => ∫⁻ y in Set.Ioc (-(n : ℝ)) (n : ℝ),
            ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹)) atTop
            (𝓝 (∫⁻ y : ℝ, ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹))) := by
          have hs := lintegral_iSup_ae (μ := volume) (f := fun n : ℕ => (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator
            (fun y => ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹)))
            (fun n => (by fun_prop : Measurable _).indicator measurableSet_Ioc)
            (fun n => Eventually.of_forall fun y => by
              by_cases hy : y ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
              · have hmem : y ∈ Set.Ioc (-((n.succ : ℕ) : ℝ)) ((n.succ : ℕ) : ℝ) :=
                  ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩
                rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
              · rw [Set.indicator_of_notMem hy]; exact bot_le)
          have heq : (fun y : ℝ => ⨆ n : ℕ, (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator
              (fun y => ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹)) y) =
              fun y => ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹) := by
            ext y; apply le_antisymm
            · exact iSup_le fun n => Set.indicator_le_self _ _ y
            · obtain ⟨n, hn⟩ := exists_nat_gt |y|
              have hmem : y ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) :=
                ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
              exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
          rw [heq] at hs
          rw [hs]
          simpa [lintegral_indicator measurableSet_Ioc] using
            tendsto_atTop_iSup (fun m n hmn => lintegral_mono_set
              (Set.Ioc_subset_Ioc (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
                (Nat.cast_le (α := ℝ).mpr hmn)))
        have hvals : ∀ n : ℕ, ∫⁻ y in Set.Ioc (-(n : ℝ)) (n : ℝ),
            ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹) = ENNReal.ofReal (2 * Real.tanh n) := fun n => by
          have hint_c : IntegrableOn (fun y : ℝ => (Real.cosh y ^ 2)⁻¹) (Set.Ioc (-(n : ℝ)) (n : ℝ)) volume :=
            (((Real.continuous_cosh.pow 2).inv₀ fun y => pow_ne_zero 2 (Real.cosh_pos y).ne').continuousOn.integrableOn_Icc).mono_set
              Set.Ioc_subset_Icc_self
          have := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc (-(n : ℝ)) (n : ℝ)))
            hint_c (Eventually.of_forall fun y => by positivity)
          rw [← this, ← intervalIntegral.integral_of_le (by linarith : -(n : ℝ) ≤ n), hval n]
        simp_rw [hvals] at hlim
        have hR : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.tanh n)) atTop (𝓝 (ENNReal.ofReal 2)) := by
          have h1 : Tendsto (fun n : ℕ => 2 * Real.tanh n) atTop (𝓝 2) := by
            simpa only [mul_one, Function.comp_def] using (htanh_inf.comp tendsto_natCast_atTop_atTop).const_mul 2
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        exact tendsto_nhds_unique hlim hR
      exact ⟨((Real.continuous_cosh.pow 2).inv₀ fun y => pow_ne_zero 2 (Real.cosh_pos y).ne').aestronglyMeasurable, by
        change ∫⁻ y : ℝ, ‖(Real.cosh y ^ 2)⁻¹‖ₑ ∂(volume.restrict Set.univ) < ⊤
        rw [Measure.restrict_univ]
        have : ∫⁻ y : ℝ, ‖(Real.cosh y ^ 2)⁻¹‖ₑ = ∫⁻ y : ℝ, ENNReal.ofReal ((Real.cosh y ^ 2)⁻¹) :=
          lintegral_congr fun y => Real.eNorm_eq_ofReal (by positivity)
        rw [this, h]; exact ENNReal.ofReal_lt_top⟩
    refine (hsech2_int.const_mul M).mono'
      ((hderiv_q.comp hcont_tanh).mul
        ((Real.continuous_cosh.pow 2).inv₀ (fun y => pow_ne_zero 2 (Real.cosh_pos y).ne'))).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (Real.cosh_pos y) 2))]
        have hm := htanh_mem y
        exact mul_le_mul_of_nonneg_right (ht0 ⟨hm.1.le, hm.2.le⟩) (by positivity))
  have hftc_z : ∀ y : ℝ, g (y + z) - g y =
      ∫ t in (0 : ℝ)..z, deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹ := fun y => by
    have hcont_d : Continuous (fun t : ℝ => deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹) :=
      (hderiv_q.comp (hcont_tanh.comp (continuous_const.add continuous_id))).mul
        (((Real.continuous_cosh.comp (continuous_const.add continuous_id)).pow 2).inv₀
          fun t => pow_ne_zero 2 (Real.cosh_pos _).ne')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hg_deriv (y + t)).comp t ((hasDerivAt_id t).const_add y)).congr_deriv (by ring))
      (hcont_d.intervalIntegrable 0 z)
    simpa [g] using h.symm
  have hg'_val : ∫ y : ℝ, deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹ = q 1 - q (-1) := by
    have hlim : ∀ n : ℕ, ∫ y in (-(n : ℝ))..(n : ℝ),
        deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹ = q (Real.tanh n) - q (Real.tanh (-n)) :=
      fun n => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg_deriv y)
        (((hderiv_q.comp hcont_tanh).mul
          ((Real.continuous_cosh.pow 2).inv₀ (fun x => pow_ne_zero 2 (Real.cosh_pos x).ne'))).intervalIntegrable _ _)
    have hL : Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ),
        deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹) atTop
        (𝓝 (∫ y : ℝ, deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹)) := by
      have hseq : ∀ n : ℕ, ∫ y in (-(n : ℝ))..(n : ℝ), deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹ =
          ∫ y : ℝ, (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator
            (fun y => deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹) y := fun n => by
        rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith : -(n : ℝ) ≤ n)]
      simp_rw [hseq]
      refine tendsto_integral_of_dominated_convergence
        (fun y => ‖deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹‖)
        (fun n => hg'_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        hg'_int.norm
        (fun n => Eventually.of_forall fun y => by
          by_cases hy : y ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
          · simp [Set.indicator_of_mem hy]
          · simp only [Set.indicator_of_notMem hy, norm_zero]; positivity)
        (Eventually.of_forall fun y => tendsto_const_nhds.congr' (by
          obtain ⟨N, hN⟩ := exists_nat_gt |y|
          filter_upwards [eventually_ge_atTop N] with n hn
          have hmem : y ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) :=
            ⟨by linarith [neg_abs_le y, (Nat.cast_le (α := ℝ).mpr hn)],
             by linarith [le_abs_self y, (Nat.cast_le (α := ℝ).mpr hn)]⟩
          simp [Set.indicator_of_mem hmem]))
    have hR : Tendsto (fun n : ℕ => q (Real.tanh n) - q (Real.tanh (-n)))
        atTop (𝓝 (q 1 - q (-1))) := by
      have h1 := (hq.continuous.continuousAt (x := (1 : ℝ))).tendsto.comp
        (htanh_inf.comp tendsto_natCast_atTop_atTop)
      have h2 := (hq.continuous.continuousAt (x := (-1 : ℝ))).tendsto.comp
        (((htanh_inf.comp tendsto_natCast_atTop_atTop).neg).congr fun (n : ℕ) => (Real.tanh_neg (n : ℝ)).symm)
      exact h1.sub h2
    exact tendsto_nhds_unique (hL.congr hlim) hR
  have hrew_g : (fun y : ℝ => q (Real.tanh (y + z)) - q (Real.tanh y)) =
      fun y : ℝ => ∫ t in (0 : ℝ)..z, deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹ :=
    funext hftc_z
  rw [hrew_g]
  have hprod_int : Integrable (fun yt : ℝ × ℝ =>
      deriv q (Real.tanh (yt.1 + yt.2)) * (Real.cosh (yt.1 + yt.2) ^ 2)⁻¹)
      (volume.prod (volume.restrict (Set.uIoc (0 : ℝ) z))) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) z)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    rw [integrable_prod_iff' (by fun_prop)]
    refine ⟨Eventually.of_forall fun t =>
      (measurePreserving_add_right (volume : Measure ℝ) t).integrable_comp_emb
        (Homeomorph.addRight t).measurableEmbedding |>.mpr hg'_int, ?_⟩
    have hconst : ∀ t : ℝ, ∫ y : ℝ, ‖deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹‖ =
        ∫ y : ℝ, ‖deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹‖ := fun t =>
      (measurePreserving_add_right (volume : Measure ℝ) t).integral_comp
        (Homeomorph.addRight t).measurableEmbedding
        (fun y => ‖deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹‖)
    simp_rw [hconst]; exact integrable_const _
  by_cases hz : 0 ≤ z
  · simp_rw [intervalIntegral.integral_of_le hz]
    rw [integral_integral_swap (by rwa [Set.uIoc_of_le hz] at hprod_int)]
    have hinner : ∀ t : ℝ, ∫ y : ℝ, deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹ =
        q 1 - q (-1) := fun t => by
      rw [← hg'_val]
      exact (measurePreserving_add_right (volume : Measure ℝ) t).integral_comp
        (Homeomorph.addRight t).measurableEmbedding
        (fun y => deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹)
    simp_rw [hinner]
    simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hz, smul_eq_mul]
  · push Not at hz
    have hneg_case : ∫ y : ℝ, ∫ t in (0 : ℝ)..z,
          deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹ =
        - ∫ y : ℝ, ∫ t in z..(0 : ℝ),
          deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹ := by
      simp_rw [intervalIntegral.integral_symm z 0]; exact integral_neg _
    rw [hneg_case]
    simp_rw [intervalIntegral.integral_of_le hz.le]
    rw [integral_integral_swap (by rwa [Set.uIoc_of_ge hz.le] at hprod_int)]
    have hinner : ∀ t : ℝ, ∫ y : ℝ, deriv q (Real.tanh (y + t)) * (Real.cosh (y + t) ^ 2)⁻¹ =
        q 1 - q (-1) := fun t => by
      rw [← hg'_val]
      exact (measurePreserving_add_right (volume : Measure ℝ) t).integral_comp
        (Homeomorph.addRight t).measurableEmbedding
        (fun y => deriv q (Real.tanh y) * (Real.cosh y ^ 2)⁻¹)
    simp_rw [hinner]
    simp [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ -z)]

/-- Inverse hyperbolic tangent on `(-1, 1)`. -/
private noncomputable def myArtanh (x : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + x) / (1 - x))

private theorem myTanh_eq_div (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [h2, hm]; field_simp [he]

private theorem myTanh_injective : Function.Injective Real.tanh := by
  intro x y h
  rw [myTanh_eq_div, myTanh_eq_div] at h
  have h1 : 0 < Real.exp (2 * x) + 1 := by positivity
  have h2 : 0 < Real.exp (2 * y) + 1 := by positivity
  have he : Real.exp (2 * x) = Real.exp (2 * y) := by
    rw [div_eq_div_iff h1.ne' h2.ne'] at h; linarith
  linarith [Real.exp_injective he]

private theorem myTanh_myArtanh {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.tanh (myArtanh x) = x := by
  rw [myTanh_eq_div]
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have hmul : 2 * myArtanh x = Real.log ((1 + x) / (1 - x)) := by unfold myArtanh; ring
  rw [hmul, Real.exp_log (div_pos h1 h2)]
  field_simp [h2.ne']; ring

/-- Lemma `lem:endpoint`: for every `C¹` function `p` on `[-1, 1]`,
`∬_{(-1,1)²} J(s,v) (p(s) - p(v))/(s - v) (ds/π)(dv/π) = (p(1) - p(-1))/4`. -/
theorem endpoint_identity {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    (Real.pi ^ 2)⁻¹ * ∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker sv.1 sv.2 * divDiff p sv.1 sv.2 = (p 1 - p (-1)) / 4 := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun yz => (Real.tanh (yz.1 + yz.2), Real.tanh yz.1)
  have htanh_mem : ∀ x : ℝ, Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := fun x => by
    rw [myTanh_eq_div]
    have hp : 0 < Real.exp (2 * x) := Real.exp_pos _
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have htanh_deriv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := fun x => by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    convert h using 1
    field_simp [(Real.cosh_pos x).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hjac_id : ∀ y z : ℝ, z ≠ 0 →
      (Real.cosh (y + z) ^ 2)⁻¹ * (Real.cosh y ^ 2)⁻¹ *
        (Jker (Real.tanh (y + z)) (Real.tanh y) / (Real.tanh (y + z) - Real.tanh y)) =
      (Real.sinh z * Real.cosh z)⁻¹ := by
    intro y z hz
    have hcy : 0 < Real.cosh y := Real.cosh_pos y
    have hcyz : 0 < Real.cosh (y + z) := Real.cosh_pos (y + z)
    have hsz : Real.sinh z ≠ 0 := Real.sinh_ne_zero.mpr hz
    have hcz : 0 < Real.cosh z := Real.cosh_pos z
    have h1 : 1 - Real.tanh (y + z) * Real.tanh y =
        Real.cosh z / (Real.cosh (y + z) * Real.cosh y) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcy.ne', hcyz.ne']
      rw [show z = (y + z) - y by ring, Real.cosh_sub]; ring
    have h2 : Real.tanh (y + z) - Real.tanh y =
        Real.sinh z / (Real.cosh (y + z) * Real.cosh y) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcy.ne', hcyz.ne']
      rw [show z = (y + z) - y by ring, Real.sinh_sub]; ring
    unfold Jker; rw [h1, h2]
    field_simp [hcy.ne', hcyz.ne', hsz, hcz.ne']
  have hdiff_eval : ∀ (q : ℝ → ℝ), ContDiff ℝ 1 q →
      ∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
        Jker sv.1 sv.2 * divDiff q sv.1 sv.2 =
      (q 1 - q (-1)) * ∫ z : ℝ, z / (Real.sinh z * Real.cosh z) := by
    intro q hq
    let U : Set (ℝ × ℝ) := {yz | yz.2 ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage continuous_snd
    have hφ_inj : Set.InjOn φ U := by
      rintro ⟨y1, z1⟩ _ ⟨y2, z2⟩ _ heq
      have hy : y1 = y2 := myTanh_injective (congr_arg Prod.snd heq)
      have hyz : y1 + z1 = y2 + z2 := myTanh_injective (congr_arg Prod.fst heq)
      exact Prod.ext hy (by linarith)
    have hφ_img : φ '' U = (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) \ {sv | sv.1 = sv.2} := by
      ext ⟨s, v⟩
      simp only [Set.mem_image, U, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_prod, Prod.ext_iff]
      constructor
      · rintro ⟨⟨y, z⟩, hz, rfl, rfl⟩
        exact ⟨⟨htanh_mem (y + z), htanh_mem y⟩, fun h => hz (by linarith [myTanh_injective h])⟩
      · rintro ⟨⟨hs, hv⟩, hne⟩
        refine ⟨⟨myArtanh v, myArtanh s - myArtanh v⟩, ?_, ?_, ?_⟩
        · intro h; apply hne; rw [sub_eq_zero] at h
          have := congr_arg Real.tanh h
          rwa [myTanh_myArtanh hs, myTanh_myArtanh hv] at this
        · dsimp only [φ]; rw [add_sub_cancel, myTanh_myArtanh hs]
        · dsimp only [φ]; rw [myTanh_myArtanh hv]
    have hdiag_null : volume ({sv : ℝ × ℝ | sv.1 = sv.2}) = 0 := by
      have hmeas : MeasurableSet {sv : ℝ × ℝ | sv.1 = sv.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hmeas]
      simp
    have hset_ae : (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] φ '' U := by
      rw [hφ_img]
      exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hdiag_null)).symm
    have hφ_fderiv : ∀ yz : ℝ × ℝ, HasFDerivAt φ
        (ContinuousLinearMap.prod
          ((Real.cosh (yz.1 + yz.2) ^ 2)⁻¹ •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
          ((Real.cosh yz.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) yz := by
      intro ⟨y, z⟩
      have h1 : HasFDerivAt (fun w : ℝ × ℝ => Real.tanh (w.1 + w.2))
          ((Real.cosh (y + z) ^ 2)⁻¹ •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) (y, z) := by
        have h := (htanh_deriv (y + z)).hasFDerivAt.comp (y, z)
          ((hasFDerivAt_fst (𝕜 := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ)))
        exact h.congr_fderiv (ContinuousLinearMap.ext fun p => by simp [smul_eq_mul]; ring)
      have h2 : HasFDerivAt (fun w : ℝ × ℝ => Real.tanh w.1)
          ((Real.cosh y ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (y, z) := by
        have h := (htanh_deriv y).hasFDerivAt.comp (y, z) (hasFDerivAt_fst (𝕜 := ℝ))
        exact h.congr_fderiv (ContinuousLinearMap.ext fun p => by simp [smul_eq_mul]; ring)
      exact h1.prodMk h2
    have hdet : ∀ yz : ℝ × ℝ,
        |((ContinuousLinearMap.prod
          ((Real.cosh (yz.1 + yz.2) ^ 2)⁻¹ •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
          ((Real.cosh yz.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)).toLinearMap).det| =
        (Real.cosh (yz.1 + yz.2) ^ 2)⁻¹ * (Real.cosh yz.1 ^ 2)⁻¹ := by
      intro ⟨y, z⟩
      set a := (Real.cosh (y + z) ^ 2)⁻¹
      set b := (Real.cosh y ^ 2)⁻¹
      let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.prod
          (a • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
          (b • ContinuousLinearMap.fst ℝ ℝ ℝ)).toLinearMap
      have hmat : LinearMap.det L = -a * b := by
        let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
          Module.Basis.ofEquivFun
            { toFun := fun p => ![p.1, p.2]
              invFun := fun f => (f 0, f 1)
              left_inv := fun _ => rfl
              right_inv := fun f => by ext i; fin_cases i <;> rfl
              map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
              map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
        rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
        have h00 : LinearMap.toMatrix e e L 0 0 = a := by
          simp [e, L, LinearMap.toMatrix_apply]; change a * 1 + a * 0 = a; ring
        have h01 : LinearMap.toMatrix e e L 0 1 = a := by
          simp [e, L, LinearMap.toMatrix_apply]; change a * 0 + a * 1 = a; ring
        have h10 : LinearMap.toMatrix e e L 1 0 = b := by
          simp [e, L, LinearMap.toMatrix_apply]; change b * 1 = b; ring
        have h11 : LinearMap.toMatrix e e L 1 1 = 0 := by
          simp [e, L, LinearMap.toMatrix_apply]; change b * 0 = 0; ring
        rw [h00, h01, h10, h11]; ring
      rw [hmat, show -a * b = -(a * b) by ring, abs_neg,
        abs_of_pos (mul_pos (inv_pos.mpr (pow_pos (Real.cosh_pos _) 2))
          (inv_pos.mpr (pow_pos (Real.cosh_pos _) 2)))]
    have hR_haar : (Module.Basis.singleton Unit ℝ).addHaar = (volume : Measure ℝ) :=
      ((Module.Basis.singleton Unit ℝ).addHaar_eq_iff volume).mpr (by
        rw [Module.Basis.coe_parallelepiped]
        have : (parallelepiped (Module.Basis.singleton Unit ℝ) : Set ℝ) = Set.Icc 0 1 := by
          ext x; simp [parallelepiped, Set.mem_Icc]
          exact ⟨fun ⟨f, hf, hfx⟩ => hfx ▸ ⟨hf.1 PUnit.unit, hf.2 PUnit.unit⟩,
            fun hx => ⟨fun _ => x, ⟨fun _ => hx.1, fun _ => hx.2⟩, rfl⟩⟩
        rw [this, Real.volume_Icc]; norm_num)
    have hprod_haar : (volume : Measure (ℝ × ℝ)) =
        ((Module.Basis.singleton Unit ℝ).prod (Module.Basis.singleton Unit ℝ)).addHaar := by
      rw [Module.Basis.prod_addHaar, hR_haar]; rfl
    haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [hprod_haar]; infer_instance
    rw [setIntegral_congr_set hset_ae,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU_open.measurableSet
        (fun yz _ => (hφ_fderiv yz).hasFDerivWithinAt) hφ_inj]
    have hsimp : ∀ yz ∈ U,
        |((ContinuousLinearMap.prod
          ((Real.cosh (yz.1 + yz.2) ^ 2)⁻¹ •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
          ((Real.cosh yz.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)).toLinearMap).det| •
          (Jker (φ yz).1 (φ yz).2 * divDiff q (φ yz).1 (φ yz).2) =
        (Real.sinh yz.2 * Real.cosh yz.2)⁻¹ * (q (Real.tanh (yz.1 + yz.2)) - q (Real.tanh yz.1)) := by
      rintro ⟨y, z⟩ hz
      rw [hdet (y, z), smul_eq_mul]
      have hne : Real.tanh (y + z) ≠ Real.tanh y := fun h => hz (by linarith [myTanh_injective h])
      simp only [φ, divDiff, ite_eq_right hne]
      have hj := hjac_id y z hz
      calc ((Real.cosh (y + z) ^ 2)⁻¹ * (Real.cosh y ^ 2)⁻¹) *
            (Jker (Real.tanh (y + z)) (Real.tanh y) *
              ((q (Real.tanh (y + z)) - q (Real.tanh y)) / (Real.tanh (y + z) - Real.tanh y)))
          = ((Real.cosh (y + z) ^ 2)⁻¹ * (Real.cosh y ^ 2)⁻¹ *
              (Jker (Real.tanh (y + z)) (Real.tanh y) / (Real.tanh (y + z) - Real.tanh y))) *
              (q (Real.tanh (y + z)) - q (Real.tanh y)) := by ring
        _ = (Real.sinh z * Real.cosh z)⁻¹ * (q (Real.tanh (y + z)) - q (Real.tanh y)) := by rw [hj]
    rw [setIntegral_congr_fun hU_open.measurableSet hsimp]
    have hU_ae : U =ᵐ[volume] Set.univ := by
      have hnull : volume (Uᶜ : Set (ℝ × ℝ)) = 0 := by
        have hmeas : MeasurableSet (Uᶜ : Set (ℝ × ℝ)) := hU_open.isClosed_compl.measurableSet
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hmeas]
        simp [U]
      exact ae_eq_univ.mpr hnull
    rw [setIntegral_congr_set hU_ae, setIntegral_univ]
    have hpull_int : Integrable (fun yz : ℝ × ℝ =>
        (Real.sinh yz.2 * Real.cosh yz.2)⁻¹ * (q (Real.tanh (yz.1 + yz.2)) - q (Real.tanh yz.1)))
        volume := by
      have hq_int : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff q sv.1 sv.2)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
        have hmeas_prod : (volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
            (volume.restrict (Set.Ioo (-1 : ℝ) 1)) =
            volume.restrict (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) :=
          Measure.prod_restrict _ _
        have hJ : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2)
            (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
          simpa [IntegrableOn, hmeas_prod] using integrable_Jker_Ioo
        obtain ⟨t1, _, ht1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
          ⟨0, by norm_num, by norm_num⟩ (hq.continuous_deriv le_rfl).abs.continuousOn
        set Mq := |deriv q t1|
        refine (hJ.const_mul Mq).mono' ?_ ?_
        · have hmeas_dd : Measurable (fun sv : ℝ × ℝ => divDiff q sv.1 sv.2) :=
            Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
              ((hq.continuous_deriv le_rfl).measurable.comp measurable_fst)
              (((hq.continuous.measurable.comp measurable_fst).sub
                (hq.continuous.measurable.comp measurable_snd)).div
                (measurable_fst.sub measurable_snd))
          exact ((measurable_const.sub (measurable_fst.mul measurable_snd)).inv.mul hmeas_dd).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with sv hsv
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hdd : |divDiff q sv.1 sv.2| ≤ Mq := by
            unfold divDiff; split_ifs with heq
            · exact ht1 ⟨hsv.1.1.le, hsv.1.2.le⟩
            · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q) (f' := deriv q)
                (s := Set.Icc (-1 : ℝ) 1)
                (fun x _ => (hq.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
                (fun x hx => by simpa [Real.norm_eq_abs] using ht1 hx)
                (convex_Icc (-1) 1) ⟨hsv.2.1.le, hsv.2.2.le⟩ ⟨hsv.1.1.le, hsv.1.2.le⟩
              rw [abs_div]
              exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))).mpr
                (by simpa [Real.norm_eq_abs] using hmv)
          have hJ_nn : 0 ≤ Jker sv.1 sv.2 := by
            unfold Jker; exact inv_nonneg.mpr (by
              have : |sv.1 * sv.2| < 1 := by
                rw [abs_mul]; nlinarith [abs_lt.mpr hsv.1, abs_lt.mpr hsv.2, abs_nonneg sv.1, abs_nonneg sv.2]
              linarith [le_abs_self (sv.1 * sv.2)])
          rw [abs_of_nonneg hJ_nn, mul_comm Mq]
          exact mul_le_mul_of_nonneg_left hdd hJ_nn
      have hback := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        hU_open.measurableSet (fun yz _ => (hφ_fderiv yz).hasFDerivWithinAt) hφ_inj
        (fun sv => Jker sv.1 sv.2 * divDiff q sv.1 sv.2)).mp (hq_int.congr_set_ae hset_ae.symm)
      exact integrableOn_univ.mp ((hback.congr_fun hsimp hU_open.measurableSet).congr_set_ae hU_ae.symm)
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_symm _ hpull_int]
    have hinner_eval : ∀ z : ℝ,
        ∫ y : ℝ, (Real.sinh z * Real.cosh z)⁻¹ * (q (Real.tanh (y + z)) - q (Real.tanh y)) =
        (q 1 - q (-1)) * (z / (Real.sinh z * Real.cosh z)) := fun z => by
      rw [integral_const_mul, shift_integral_tanh hq z]; ring
    simp_rw [hinner_eval]
    exact integral_const_mul _ _
  -- Evaluate the universal constant using `q(s) = s / (1 + s²)`.
  let q0 : ℝ → ℝ := fun s => s / (1 + s ^ 2)
  have hq0_smooth : ContDiff ℝ 1 q0 :=
    contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun s => by positivity)
  have hq0_val : ∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker sv.1 sv.2 * divDiff q0 sv.1 sv.2 = Real.pi ^ 2 / 4 := by
    have hcongr : ∀ sv ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
        Jker sv.1 sv.2 * divDiff q0 sv.1 sv.2 = (1 + sv.1 ^ 2)⁻¹ * (1 + sv.2 ^ 2)⁻¹ := by
      rintro ⟨s, v⟩ ⟨hs, hv⟩
      have hJ : 1 - s * v ≠ 0 := by
        have : |s * v| < 1 := by
          rw [abs_mul]; nlinarith [abs_lt.mpr hs, abs_lt.mpr hv, abs_nonneg s, abs_nonneg v]
        linarith [le_abs_self (s * v)]
      unfold Jker divDiff
      dsimp only
      split_ifs with heq
      · subst heq
        have hd : deriv q0 s = (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by
          have h := (hasDerivAt_id s).div (((hasDerivAt_pow 2 s).const_add 1))
            (by positivity)
          have hder : (1 * (1 + s ^ 2) - s * ((2 : ℕ) * s ^ (2 - 1))) / (1 + s ^ 2) ^ 2 =
              (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by push_cast; ring
          exact (h.congr_deriv hder).deriv
        have hJ' : 1 - s ^ 2 ≠ 0 := by rwa [sq]
        rw [hd]; field_simp [hJ', (by positivity : 1 + s ^ 2 ≠ 0)]
      · simp only [q0]
        field_simp [hJ, sub_ne_zero.mpr heq, (by positivity : 1 + s ^ 2 ≠ 0),
          (by positivity : 1 + v ^ 2 ≠ 0)]
        ring
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
      show volume.restrict (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) =
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) from
        (Measure.prod_restrict _ _).symm,
      MeasureTheory.integral_prod_mul (fun s => (1 + s ^ 2)⁻¹) (fun v => (1 + v ^ 2)⁻¹)]
    have h1 := integral_inv_one_add_sq_div_pi
    have h2 : ∫ s in Set.Ioo (-1 : ℝ) 1, (1 + s ^ 2)⁻¹ = Real.pi / 2 := by
      field_simp [Real.pi_pos.ne'] at h1 ⊢; linarith
    rw [h2]; ring
  have hconst : ∫ z : ℝ, z / (Real.sinh z * Real.cosh z) = Real.pi ^ 2 / 4 := by
    have h := hdiff_eval q0 hq0_smooth
    have hq0_diff : q0 1 - q0 (-1) = 1 := by simp [q0]; norm_num
    rw [hq0_val, hq0_diff, one_mul] at h
    exact h.symm
  rw [hdiff_eval p hp, hconst]
  field_simp [Real.pi_pos.ne']

/-- Second identity of Lemma `lem:endpoint`: `∬ J dμ_s dμ_v = 1 / 2`. -/
theorem integral_Jker_div_pi_sq :
    (Real.pi ^ 2)⁻¹ * ∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker sv.1 sv.2 = 1 / 2 := by
  have h := endpoint_identity (p := id) contDiff_id
  have hdd : ∀ s v : ℝ, divDiff id s v = 1 := fun s v => by
    unfold divDiff; split_ifs with heq
    · simp
    · simp [div_self (sub_ne_zero.mpr heq)]
  simp_rw [hdd, mul_one] at h
  change (Real.pi ^ 2)⁻¹ * ∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
    Jker sv.1 sv.2 = (1 - (-1)) / 4 at h
  linarith

end DirichletHalfOrder
