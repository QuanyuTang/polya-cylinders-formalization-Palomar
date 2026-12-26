module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Group.Measure
public import DirichletHalfOrder.Remainder

/-!
# Positive remainder kernel on lines (`def:radial`, `lem:cos`, `lem:trans`, `lem:lines`, `lem:meas`)

We construct a probability density for the one-dimensional translation estimate.

* `g1D u = max (1 - u²) 0` and its global autocorrelation identity
  `psiFun_abs_eq_conv`: `∫_ℝ g1D (z - t) * g1D (z + t) dz = (16 / 15) * psiFun |t|` for all `t : ℝ`.
* `g1DHat y = ∫_{-1}^1 (1 - u²) cos(y u) du`, with exact closed form
  `g1DHat_eq`: `g1DHat y = 4 * (sin y - y * cos y) / y ^ 3` for `y ≠ 0`,
  and decay bound `|g1DHat y| ≤ 8 / y ^ 2`.
* `psiHat y = ∫_ℝ psiFun |t| * cos(y t) dt = (15 / 32) * (g1DHat (y / 2)) ^ 2 ≥ 0`,
  with `psiHat ∈ L¹(ℝ)` and `∫_ℝ psiHat y dy = 2 * π`.
* `phiHat y = (4 / 5) * (psiHat y + ∫_0^1 t ^ 4 * psiHat (t * y) dt) ≥ 0`,
  with `phiHat ∈ L¹(ℝ)` and `∫_ℝ phiHat y dy = 2 * π`.
* `K1 y = phiHat y / (2 * π)` is a nonnegative even probability density on `ℝ`
  whose Fourier transform is `phiFunR |s|` for all `s : ℝ` (`lem:cos`).
* `indicator_trans_ineq_1d`: for every measurable set `D ⊆ ℝ` of finite measure,
  `r > 0`, and `σ ∈ [0, 1]`,
  `∫_ℝ ∫_ℝ |χ_D(x + r y) - χ_D(x)|² K1 y dy dx ≤`
  `  ∫_ℝ ∫_ℝ |χ_D(x + σ r y) - χ_D(x)|² K1 y dy dx +`
  `  ∫_ℝ ∫_ℝ |χ_D(x + (1 - σ) r y) - χ_D(x)|² K1 y dy dx` (`lem:trans`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology FourierTransform

namespace DirichletHalfOrder

/-- Helper: integral of a real function cast to `ℂ`. -/
private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  exact integral_ofReal

/-- Compactly supported parabola `g(u) = (1 - u²)_+` on `ℝ`. -/
def g1D (u : ℝ) : ℝ := max (1 - u ^ 2) 0

theorem g1D_nonneg (u : ℝ) : 0 ≤ g1D u := le_max_right _ _

theorem g1D_even (u : ℝ) : g1D (-u) = g1D u := by unfold g1D; ring_nf

theorem g1D_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : g1D u = 0 := by
  unfold g1D
  have hsq : 1 ≤ u ^ 2 := by
    have := pow_le_pow_left₀ zero_le_one hu 2
    simpa only [one_pow, sq_abs] using this
  exact max_eq_right (sub_nonpos.mpr hsq)

theorem g1D_le_one (u : ℝ) : g1D u ≤ 1 := by
  unfold g1D; exact max_le (sub_le_self 1 (sq_nonneg u)) zero_le_one

theorem g1D_continuous : Continuous g1D :=
  (continuous_const.sub (continuous_pow 2)).max continuous_const

theorem g1D_integrable : Integrable g1D volume := by
  have hcs : HasCompactSupport g1D := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun u hu => ?_
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    have habs : 1 ≤ |u| := by
      rcases hnot with h | h
      · exact le_of_lt (by rw [abs_of_neg (by linarith)]; linarith)
      · exact le_of_lt (by rw [abs_of_pos (by linarith)]; linarith)
    exact hu (g1D_eq_zero_of_one_le_abs habs)
  exact g1D_continuous.integrable_of_hasCompactSupport hcs

/-- Global autocorrelation identity on `ℝ`:
`∫_ℝ g1D (z - t) * g1D (z + t) dz = (16 / 15) * psiFun |t|` for every `t : ℝ`. -/
theorem psiFun_abs_eq_conv (t : ℝ) :
    ∫ z : ℝ, g1D (z - t) * g1D (z + t) = (16 / 15 : ℝ) * psiFun |t| := by
  have hev : ∫ z : ℝ, g1D (z - t) * g1D (z + t) = ∫ z : ℝ, g1D (z - |t|) * g1D (z + |t|) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  rw [hev]
  set s : ℝ := |t|
  have hs0 : 0 ≤ s := abs_nonneg t
  by_cases hs1 : 1 ≤ s
  · rw [psiFun_eq_zero_of_ge_one hs1, mul_zero]
    have hzero : ∀ z : ℝ, g1D (z - s) * g1D (z + s) = 0 := fun z => by
      by_cases hz : 0 ≤ z
      · have : 1 ≤ |z + s| := by rw [abs_of_nonneg (by linarith)]; linarith
        rw [g1D_eq_zero_of_one_le_abs this, mul_zero]
      · have : 1 ≤ |z - s| := by rw [abs_of_neg (by linarith)]; linarith
        rw [g1D_eq_zero_of_one_le_abs this, zero_mul]
    simp_rw [hzero]; exact integral_zero ℝ ℝ
  · push Not at hs1
    have hind : (fun z : ℝ => g1D (z - s) * g1D (z + s)) =
        (Set.Icc (s - 1) (1 - s)).indicator (fun z => (1 - (z - s) ^ 2) * (1 - (z + s) ^ 2)) := by
      ext z
      by_cases hz : z ∈ Set.Icc (s - 1) (1 - s)
      · rw [Set.indicator_of_mem hz]; unfold g1D
        have h1 : 0 ≤ 1 - (z - s) ^ 2 := by
          have : |z - s| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2, hs0]⟩
          have := pow_le_pow_left₀ (abs_nonneg _) this 2
          simpa only [sq_abs, one_pow, sub_nonneg] using this
        have h2 : 0 ≤ 1 - (z + s) ^ 2 := by
          have : |z + s| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1, hs0], by linarith [hz.2]⟩
          have := pow_le_pow_left₀ (abs_nonneg _) this 2
          simpa only [sq_abs, one_pow, sub_nonneg] using this
        rw [max_eq_left h1, max_eq_left h2]
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_Icc, not_and_or, not_le] at hz
        rcases hz with h | h
        · have : 1 ≤ |z - s| := by rw [abs_of_neg (by linarith)]; linarith
          rw [g1D_eq_zero_of_one_le_abs this, zero_mul]
        · have : 1 ≤ |z + s| := by rw [abs_of_pos (by linarith)]; linarith
          rw [g1D_eq_zero_of_one_le_abs this, mul_zero]
    rw [hind, integral_indicator measurableSet_Icc,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : s - 1 ≤ 1 - s)]
    exact psiFun_conv_eq hs0 hs1.le

/-- Real cosine transform `ĝ(y) = ∫_{-1}^1 (1 - u²) cos(y u) du`. -/
noncomputable def g1DHat (y : ℝ) : ℝ :=
  ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) * Real.cos (y * u)

theorem g1DHat_even (y : ℝ) : g1DHat (-y) = g1DHat y := by
  unfold g1DHat
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem g1DHat_zero : g1DHat 0 = 4 / 3 := by
  unfold g1DHat
  simp only [zero_mul, Real.cos_zero, mul_one,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hd : ∀ u : ℝ, HasDerivAt (fun x => x - x ^ 3 / 3) (1 - u ^ 2) u := fun u => by
    have h := (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 3)
    exact h.congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _)]
  norm_num

/-- Closed form `ĝ(y) = 4 (sin y - y cos y) / y³` for `y ≠ 0`. -/
theorem g1DHat_eq {y : ℝ} (hy : y ≠ 0) :
    g1DHat y = 4 * (Real.sin y - y * Real.cos y) / y ^ 3 := by
  unfold g1DHat
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let F (u : ℝ) : ℝ :=
    ((1 - u ^ 2) * y ^ 2 + 2) * Real.sin (y * u) / y ^ 3 -
    2 * u * Real.cos (y * u) / y ^ 2
  have hd : ∀ u : ℝ, HasDerivAt F ((1 - u ^ 2) * Real.cos (y * u)) u := fun u => by
    have hlin : HasDerivAt (fun x : ℝ => y * x) y u :=
      ((hasDerivAt_id u).const_mul y).congr_deriv (mul_one y)
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (y * x)) (Real.cos (y * u) * y) u :=
      (Real.hasDerivAt_sin (y * u)).comp u hlin
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (y * x)) (-Real.sin (y * u) * y) u :=
      (Real.hasDerivAt_cos (y * u)).comp u hlin
    have hp1 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * y ^ 2 + 2) (-2 * u * y ^ 2) u := by
      have h := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).mul_const (y ^ 2)).add_const 2
      exact h.congr_deriv (by push_cast; ring)
    have hp2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u :=
      ((hasDerivAt_id u).const_mul 2).congr_deriv (mul_one 2)
    have hA := (hp1.mul hsin).div_const (y ^ 3)
    have hB := (hp2.mul hcos).div_const (y ^ 2)
    exact (hA.sub hB).congr_deriv (by field_simp [hy]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (((continuous_const.sub (continuous_pow 2)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  dsimp only [F]
  rw [mul_one, mul_neg, mul_one, Real.sin_neg, Real.cos_neg]
  field_simp [hy]; ring

/-- Uniform decay bound `|ĝ(y)| ≤ 4 (1 + |y|) / |y|³`, hence `|ĝ(y)| ≤ 8 / y²` for `|y| ≥ 1`. -/
theorem abs_g1DHat_le_div_sq {y : ℝ} (hy : 1 ≤ |y|) : |g1DHat y| ≤ 8 / y ^ 2 := by
  have hy_ne : y ≠ 0 := by intro h; subst h; norm_num at hy
  have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
  rw [g1DHat_eq hy_ne, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    show |y ^ 3| = |y| ^ 3 by rw [abs_pow]]
  have hnum : |Real.sin y - y * Real.cos y| ≤ 1 + |y| := by
    calc |Real.sin y - y * Real.cos y|
        ≤ |Real.sin y| + |y * Real.cos y| := abs_sub _ _
      _ = |Real.sin y| + |y| * |Real.cos y| := by rw [abs_mul]
      _ ≤ 1 + |y| * 1 := add_le_add (Real.abs_sin_le_one y)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) hy_pos.le)
      _ = 1 + |y| := by ring
  have hle : 1 + |y| ≤ 2 * |y| := by linarith
  calc 4 * |Real.sin y - y * Real.cos y| / |y| ^ 3
      ≤ 4 * (2 * |y|) / |y| ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hnum.trans hle) (by norm_num))
          (by positivity)
    _ = 8 / |y| ^ 2 := by field_simp [hy_pos.ne']; ring
    _ = 8 / y ^ 2 := by rw [sq_abs]

theorem abs_g1DHat_le_const (y : ℝ) : |g1DHat y| ≤ 4 / 3 := by
  unfold g1DHat
  have hcont : ContinuousOn (fun u : ℝ => (1 - u ^ 2) * Real.cos (y * u)) (Set.Icc (-1) 1) :=
    ((continuous_const.sub (continuous_pow 2)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hbd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖(1 - u ^ 2) * Real.cos (y * u)‖ ≤ 1 - u ^ 2 := fun u hu => by
    have hnn : 0 ≤ 1 - u ^ 2 := by
      have : |u| ≤ 1 := abs_le.mpr hu
      have := pow_le_pow_left₀ (abs_nonneg u) this 2
      simpa only [sq_abs, one_pow, sub_nonneg] using this
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
  calc |∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) * Real.cos (y * u)|
      = ‖∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) * Real.cos (y * u)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ‖(1 - u ^ 2) * Real.cos (y * u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) :=
        setIntegral_mono_on hcont.integrableOn_Icc.norm
          ((continuous_const.sub (continuous_pow 2)).continuousOn.integrableOn_Icc)
          measurableSet_Icc hbd
    _ = 4 / 3 := by simpa [g1DHat] using g1DHat_zero

theorem g1DHat_continuous : Continuous g1DHat := by
  have hc : Continuous (fun y : ℝ => ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) * Real.cos (y * u)) :=
    continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun y => (((continuous_const.sub (continuous_pow 2)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn).aestronglyMeasurable
        measurableSet_Icc)
      (fun y => by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        have hnn : 0 ≤ 1 - u ^ 2 := by
          have : |u| ≤ 1 := abs_le.mpr hu
          have := pow_le_pow_left₀ (abs_nonneg u) this 2
          simpa only [sq_abs, one_pow, sub_nonneg] using this
        have hle1 : 1 - u ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg u)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact (mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)).trans hle1)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun u =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
  exact hc

/-- Real Fourier transform of `psiFun |·|`:
`psiHat y = (15 / 32) * (g1DHat (y / 2)) ^ 2 ≥ 0`. -/
noncomputable def psiHat (y : ℝ) : ℝ :=
  (15 / 32 : ℝ) * g1DHat (y / 2) ^ 2

theorem psiHat_nonneg (y : ℝ) : 0 ≤ psiHat y := by
  unfold psiHat; positivity

theorem psiHat_even (y : ℝ) : psiHat (-y) = psiHat y := by
  unfold psiHat; rw [neg_div, g1DHat_even]

theorem psiHat_continuous : Continuous psiHat :=
  continuous_const.mul ((g1DHat_continuous.comp (continuous_id.div_const 2)).pow 2)

theorem psiHat_le_one (y : ℝ) : psiHat y ≤ 1 := by
  unfold psiHat
  have := abs_g1DHat_le_const (y / 2)
  have hsq : g1DHat (y / 2) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
  nlinarith

theorem psiHat_le_div_pow_four {y : ℝ} (hy : y ≠ 0) : psiHat y ≤ 120 / (y / 2) ^ 4 := by
  unfold psiHat
  by_cases h1 : 1 ≤ |y / 2|
  · have := abs_g1DHat_le_div_sq h1
    have hsq : g1DHat (y / 2) ^ 2 ≤ (8 / (y / 2) ^ 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
    have heq : (15 / 32 : ℝ) * (8 / (y / 2) ^ 2) ^ 2 = 30 / (y / 2) ^ 4 := by ring
    have h30 : 30 / (y / 2) ^ 4 ≤ 120 / (y / 2) ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc (15 / 32 : ℝ) * g1DHat (y / 2) ^ 2
        ≤ (15 / 32 : ℝ) * (8 / (y / 2) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 30 / (y / 2) ^ 4 := heq
      _ ≤ 120 / (y / 2) ^ 4 := h30
  · push Not at h1
    have h4 : (y / 2) ^ 4 ≤ 1 := by
      have h2 : (y / 2) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg (y / 2)) h1.le 2
        simpa only [sq_abs, one_pow] using this
      nlinarith [sq_nonneg (y / 2)]
    have hbd1 : (15 / 32 : ℝ) * g1DHat (y / 2) ^ 2 ≤ 1 := by
      have := abs_g1DHat_le_const (y / 2)
      have hsq : g1DHat (y / 2) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith
    have hpos : 0 < (y / 2) ^ 4 := by positivity
    calc (15 / 32 : ℝ) * g1DHat (y / 2) ^ 2 ≤ 1 := hbd1
      _ ≤ 120 / (y / 2) ^ 4 := (one_le_div hpos).mpr (by linarith)

theorem psiHat_integrable : Integrable psiHat volume := by
  have hdom : Integrable (fun y : ℝ => if |y| ≤ 2 then (1 : ℝ) else 1920 / y ^ 4) volume := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-2 : ℝ) 2) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h2 : IntegrableOn (fun y : ℝ => (1920 : ℝ) * y ^ (-4 : ℝ)) (Set.Ioi (2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 2)).const_mul 1920
    have h3 : IntegrableOn (fun y : ℝ => (1920 : ℝ) * (-y) ^ (-4 : ℝ)) (Set.Iio (-2 : ℝ)) volume := by
      have hpre : Neg.neg ⁻¹' Set.Ioi (2 : ℝ) = Set.Iio (-2 : ℝ) := by
        ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi (2 : ℝ))
        (f := fun y : ℝ => (1920 : ℝ) * y ^ (-4 : ℝ)) |>.mpr h2
      rwa [hpre] at h
    have hsum := ((h1.integrable_indicator measurableSet_Icc).add
      (h2.integrable_indicator measurableSet_Ioi)).add
      (h3.integrable_indicator measurableSet_Iio)
    refine hsum.congr (Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    by_cases hle : |y| ≤ 2
    · have hm : y ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hle
      have hnot1 : y ∉ Set.Ioi (2 : ℝ) := fun h => by simp only [Set.mem_Ioi] at h; linarith [hm.2]
      have hnot2 : y ∉ Set.Iio (-2 : ℝ) := fun h => by simp only [Set.mem_Iio] at h; linarith [hm.1]
      simp [hm, hnot1, hnot2, hle]
    · push Not at hle
      have hnot0 : y ∉ Set.Icc (-2 : ℝ) 2 := fun h => by linarith [abs_le.mpr h]
      rcases lt_or_ge y 0 with hy_neg | hy_nn
      · have hlt : y < -2 := by rw [abs_of_neg hy_neg] at hle; linarith
        have hnot1 : y ∉ Set.Ioi (2 : ℝ) := fun h => by simp only [Set.mem_Ioi] at h; linarith
        simp only [Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnot1,
          Set.indicator_of_mem (show y ∈ Set.Iio (-2 : ℝ) from hlt),
          ite_eq_right (not_le.mpr hle), zero_add]
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith : 0 ≤ -y),
          Real.rpow_natCast, show (-y) ^ 4 = y ^ 4 by ring, div_eq_mul_inv]
      · have hgt : 2 < y := by rw [abs_of_nonneg hy_nn] at hle; linarith
        have hnot2 : y ∉ Set.Iio (-2 : ℝ) := fun h => by simp only [Set.mem_Iio] at h; linarith
        simp only [Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnot2,
          Set.indicator_of_mem (show y ∈ Set.Ioi (2 : ℝ) from hgt),
          ite_eq_right (not_le.mpr hle), zero_add, add_zero]
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith : 0 ≤ y),
          Real.rpow_natCast, div_eq_mul_inv]
  refine hdom.mono' psiHat_continuous.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (psiHat_nonneg y)]
  by_cases hle : |y| ≤ 2
  · rw [ite_eq_left hle]; exact psiHat_le_one y
  · rw [ite_eq_right hle]
    have hne : y ≠ 0 := by intro hz; subst hz; simp at hle
    have h := psiHat_le_div_pow_four hne
    have heq : 120 / (y / 2) ^ 4 = 1920 / y ^ 4 := by ring
    rwa [heq] at h

/-- Linear equivalence `(z, t) ↦ (z - t, z + t)` on `ℝ × ℝ`. -/
private noncomputable def subAddEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun q := ((q.1 + q.2) / 2, (q.2 - q.1) / 2)
  left_inv := fun ⟨_, _⟩ => by ext <;> ring
  right_inv := fun ⟨_, _⟩ => by ext <;> ring
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk (measurable_fst.add measurable_snd)
  measurable_invFun :=
    ((measurable_fst.add measurable_snd).div_const 2).prodMk
      ((measurable_snd.sub measurable_fst).div_const 2)

private lemma map_subAddEquiv_prod_volume :
    (volume.prod volume : Measure (ℝ × ℝ)).map subAddEquiv =
      (ENNReal.ofReal (1 / 2 : ℝ)) • (volume.prod volume) := by
  have hdouble : (ENNReal.ofReal (2 : ℝ)) •
      ((volume.prod volume : Measure (ℝ × ℝ)).map subAddEquiv) = volume.prod volume := by
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [smul_apply, smul_eq_mul, Measure.map_apply subAddEquiv.measurable (hs.prod ht),
      Measure.prod_apply (subAddEquiv.measurable (hs.prod ht))]
    have hinner_eq : ∀ z : ℝ,
        volume (Prod.mk z ⁻¹' (subAddEquiv ⁻¹' (s ×ˢ t))) =
          ∫⁻ u : ℝ, s.indicator (1 : ℝ → ENNReal) u * t.indicator (1 : ℝ → ENNReal) (2 * z - u) := by
      intro z
      have hset : Prod.mk z ⁻¹' (subAddEquiv ⁻¹' (s ×ˢ t)) = {w : ℝ | z - w ∈ s ∧ z + w ∈ t} := rfl
      have hm_set : MeasurableSet {w : ℝ | z - w ∈ s ∧ z + w ∈ t} :=
        ((measurable_const.sub measurable_id) hs).inter ((measurable_const.add measurable_id) ht)
      rw [hset, ← lintegral_indicator_one hm_set]
      have hmp_sub : MeasurePreserving (fun w : ℝ => z - w) volume volume := by
        have h := (measurePreserving_add_left (volume : Measure ℝ) z).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
        exact (show (fun w : ℝ => z - w) = (fun x => z + x) ∘ Neg.neg by ext w; simp [sub_eq_add_neg]) ▸ h
      have hmp := hmp_sub.lintegral_comp_emb (Homeomorph.subLeft z).measurableEmbedding
        (fun u => s.indicator (1 : ℝ → ENNReal) u * t.indicator (1 : ℝ → ENNReal) (2 * z - u))
      rw [← hmp]
      refine lintegral_congr fun w => ?_
      have h2 : 2 * z - (z - w) = z + w := by ring
      rw [h2]
      by_cases h1 : z - w ∈ s <;> by_cases h2' : z + w ∈ t <;> simp [h1, h2']
    simp_rw [hinner_eq]
    rw [lintegral_lintegral_swap
      ((((measurable_const.indicator hs).comp measurable_snd).mul
        ((measurable_const.indicator ht).comp
          ((measurable_const.mul measurable_fst).sub measurable_snd))).aemeasurable)]
    have hinner : ∀ u : ℝ,
        ∫⁻ z : ℝ, s.indicator (1 : ℝ → ENNReal) u * t.indicator (1 : ℝ → ENNReal) (2 * z - u) =
          s.indicator (1 : ℝ → ENNReal) u * (ENNReal.ofReal (1 / 2 : ℝ) * volume t) := fun u => by
      rw [lintegral_const_mul _ (show Measurable (fun z : ℝ => t.indicator (1 : ℝ → ENNReal) (2 * z - u)) from
        (measurable_const.indicator ht).comp ((measurable_const.mul measurable_id).sub measurable_const))]
      congr 1
      have hpre_eq : (fun z : ℝ => t.indicator (1 : ℝ → ENNReal) (2 * z - u)) =
          ((fun z : ℝ => 2 * z - u) ⁻¹' t).indicator 1 := by
        ext z; by_cases hz : 2 * z - u ∈ t <;> simp [hz]
      have hm_pre : MeasurableSet ((fun z : ℝ => 2 * z - u) ⁻¹' t) :=
        ((measurable_const.mul measurable_id).sub measurable_const) ht
      rw [hpre_eq, lintegral_indicator_one hm_pre]
      have hset : (fun z : ℝ => 2 * z - u) ⁻¹' t = (fun z : ℝ => 2 * z) ⁻¹' ((fun v : ℝ => v - u) ⁻¹' t) := rfl
      rw [hset, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0),
        show (fun v : ℝ => v - u) = (fun v : ℝ => v + (-u)) by ext v; ring,
        measure_preimage_add_right]
      congr 1; norm_num
    simp_rw [hinner]
    rw [lintegral_mul_const _ (show Measurable (s.indicator (1 : ℝ → ENNReal)) from
      measurable_const.indicator hs), lintegral_indicator_one hs]
    calc ENNReal.ofReal 2 * (volume s * (ENNReal.ofReal (1 / 2) * volume t))
        = volume s * volume t * (ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2)) := by ring
      _ = volume s * volume t * ENNReal.ofReal (2 * (1 / 2)) := by
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = volume s * volume t := by norm_num
  have := congrArg (fun μ : Measure (ℝ × ℝ) => (ENNReal.ofReal (1 / 2 : ℝ)) • μ) hdouble
  rw [smul_smul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
  norm_num at this
  exact this

/-- Complex Fourier transform of `t ↦ psiFun |t|` equals `(psiHat y : ℂ)` (`lem:cos`). -/
theorem fourierBar_psiFun_eq (y : ℝ) :
    ∫ t : ℝ, (psiFun |t| : ℂ) * Complex.exp (-Complex.I * (y * t : ℝ)) = (psiHat y : ℂ) := by
  have hconv : ∀ t : ℝ, (psiFun |t| : ℂ) =
      ((15 / 16 : ℝ) : ℂ) * ∫ z : ℝ, ((g1D (z - t) * g1D (z + t) : ℝ) : ℂ) := fun t => by
    rw [integral_complex_ofReal, psiFun_abs_eq_conv t]; push_cast; ring
  have hG_int : Integrable (fun p : ℝ × ℝ =>
      ((g1D (p.1 - p.2) * g1D (p.1 + p.2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ)))
      (volume.prod volume) := by
    have hnn : Integrable (fun q : ℝ × ℝ => g1D q.1 * g1D q.2) (volume.prod volume) :=
      g1D_integrable.mul_prod g1D_integrable
    have hcomp : Integrable (fun p : ℝ × ℝ => g1D (p.1 - p.2) * g1D (p.1 + p.2)) (volume.prod volume) := by
      have hmap : Integrable (fun q : ℝ × ℝ => g1D q.1 * g1D q.2)
          ((volume.prod volume).map subAddEquiv) := by
        rw [map_subAddEquiv_prod_volume]; exact hnn.smul_measure ENNReal.ofReal_ne_top
      exact (integrable_map_equiv subAddEquiv (fun q : ℝ × ℝ => g1D q.1 * g1D q.2)).mp hmap
    have hmeas_G : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        ((g1D (p.1 - p.2) * g1D (p.1 + p.2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ)))
        (volume.prod volume) :=
      ((Complex.continuous_ofReal.comp
        ((g1D_continuous.comp (continuous_fst.sub continuous_snd)).mul
         (g1D_continuous.comp (continuous_fst.add continuous_snd)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd))))).aestronglyMeasurable
    refine hcomp.mono' hmeas_G (Eventually.of_forall fun p => ?_)
    have hnorm_e : ‖Complex.exp (-Complex.I * (y * p.2 : ℝ))‖ = 1 := by
      rw [show -Complex.I * ((y * p.2 : ℝ) : ℂ) = ((-(y * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (g1D_nonneg _) (g1D_nonneg _))]
  have hL : ∫ t : ℝ, (psiFun |t| : ℂ) * Complex.exp (-Complex.I * (y * t : ℝ)) =
      ((15 / 16 : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
        ((g1D (p.1 - p.2) * g1D (p.1 + p.2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ))
        ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hG_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [hconv t, mul_assoc, ← integral_mul_const]
  have hhat_c : ∫ u : ℝ, (g1D u : ℂ) * Complex.exp (-Complex.I * ((y / 2) * u : ℝ)) = (g1DHat (y / 2) : ℂ) := by
    have hsplit : ∀ u : ℝ, (g1D u : ℂ) * Complex.exp (-Complex.I * ((y / 2) * u : ℝ)) =
        ((g1D u * Real.cos ((y / 2) * u) : ℝ) : ℂ) -
        Complex.I * ((g1D u * Real.sin ((y / 2) * u) : ℝ) : ℂ) := fun u => by
      rw [show -Complex.I * (((y / 2) * u : ℝ) : ℂ) = (((-((y / 2) * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hi_c : Integrable (fun u : ℝ => g1D u * Real.cos ((y / 2) * u)) volume :=
      g1D_integrable.mono'
        (g1D_continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g1D_nonneg u)]
          exact mul_le_of_le_one_right (g1D_nonneg u) (Real.abs_cos_le_one _))
    have hi_s : Integrable (fun u : ℝ => g1D u * Real.sin ((y / 2) * u)) volume :=
      g1D_integrable.mono'
        (g1D_continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g1D_nonneg u)]
          exact mul_le_of_le_one_right (g1D_nonneg u) (Real.abs_sin_le_one _))
    simp_rw [hsplit]
    have hi_c' : Integrable (fun u : ℝ => ((g1D u * Real.cos ((y / 2) * u) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hi_c
    have hi_s' : Integrable (fun u : ℝ => ((g1D u * Real.sin ((y / 2) * u) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hi_s
    rw [integral_sub hi_c' (hi_s'.const_mul Complex.I),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    have hsin_zero : ∫ u : ℝ, g1D u * Real.sin ((y / 2) * u) = 0 := by
      have hneg := integral_neg_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => g1D u * Real.sin ((y / 2) * u))
      have heq : ∫ u : ℝ, g1D (-u) * Real.sin ((y / 2) * (-u)) =
          -∫ u : ℝ, g1D u * Real.sin ((y / 2) * u) := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun u => by
          dsimp only; rw [g1D_even, mul_neg, Real.sin_neg]; ring)
      linarith
    rw [hsin_zero, Complex.ofReal_zero, mul_zero, sub_zero]
    congr 1
    have hind : (fun u : ℝ => g1D u * Real.cos ((y / 2) * u)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun u => (1 - u ^ 2) * Real.cos ((y / 2) * u)) := by
      ext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]; unfold g1D
        have hnn : 0 ≤ 1 - u ^ 2 := by
          have : |u| ≤ 1 := abs_le.mpr hu
          have := pow_le_pow_left₀ (abs_nonneg u) this 2
          simpa only [sq_abs, one_pow, sub_nonneg] using this
        rw [max_eq_left hnn]
      · rw [Set.indicator_of_notMem hu]
        have habs : 1 ≤ |u| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hu
          rcases hu with h | h
          · exact le_of_lt (by rw [abs_of_neg (by linarith)]; linarith)
          · exact le_of_lt (by rw [abs_of_pos (by linarith)]; linarith)
        rw [g1D_eq_zero_of_one_le_abs habs, zero_mul]
    rw [hind, integral_indicator measurableSet_Icc]; rfl
  have hhat_conj : ∫ u : ℝ, (g1D u : ℂ) * Complex.exp (Complex.I * ((y / 2) * u : ℝ)) = (g1DHat (y / 2) : ℂ) := by
    have h := congrArg (starRingEnd ℂ) hhat_c
    rw [Complex.conj_ofReal, ← integral_conj] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      neg_neg, Complex.conj_ofReal]
  have hfactor : ∫ p : ℝ × ℝ,
      ((g1D (p.1 - p.2) * g1D (p.1 + p.2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ))
      ∂(volume.prod volume) =
      ((1 / 2 : ℝ) : ℂ) * ((g1DHat (y / 2) : ℂ) ^ 2) := by
    let F (q : ℝ × ℝ) : ℂ :=
      ((g1D q.1 : ℂ) * Complex.exp (Complex.I * ((y / 2) * q.1 : ℝ))) *
      ((g1D q.2 : ℂ) * Complex.exp (-Complex.I * ((y / 2) * q.2 : ℝ)))
    have hcomp_eq : ∀ p : ℝ × ℝ,
        ((g1D (p.1 - p.2) * g1D (p.1 + p.2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ)) =
        F (subAddEquiv p) := fun ⟨z, t⟩ => by
      have hsub : subAddEquiv (z, t) = (z - t, z + t) := rfl
      dsimp only [F]; rw [hsub]
      rw [show (g1D (z - t) : ℂ) * Complex.exp (Complex.I * ((y / 2) * (z - t) : ℝ)) *
          ((g1D (z + t) : ℂ) * Complex.exp (-Complex.I * ((y / 2) * (z + t) : ℝ))) =
          ((g1D (z - t) * g1D (z + t) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y / 2) * (z - t) : ℝ)) *
             Complex.exp (-Complex.I * ((y / 2) * (z + t) : ℝ))) by push_cast; ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    have hF_cont : Continuous F :=
      ((Complex.continuous_ofReal.comp (g1D_continuous.comp continuous_fst)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst))))).mul
      ((Complex.continuous_ofReal.comp (g1D_continuous.comp continuous_snd)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))))
    simp_rw [hcomp_eq]
    rw [← integral_map subAddEquiv.measurable.aemeasurable hF_cont.aestronglyMeasurable,
      map_subAddEquiv_prod_volume, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.real_smul]
    congr 1
    rw [integral_prod_mul (f := fun u : ℝ => (g1D u : ℂ) * Complex.exp (Complex.I * ((y / 2) * u : ℝ)))
        (g := fun v : ℝ => (g1D v : ℂ) * Complex.exp (-Complex.I * ((y / 2) * v : ℝ))),
      hhat_conj, hhat_c, sq]
  rw [hL, hfactor]; unfold psiHat; push_cast; ring

/-- Real Fourier transform of `phiFunR |·|`:
`phiHat y = (4 / 5) * (psiHat y + ∫_0^1 t⁴ * psiHat (t * y) dt) ≥ 0`. -/
noncomputable def phiHat (y : ℝ) : ℝ :=
  (4 / 5 : ℝ) * (psiHat y + ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 4 * psiHat (t * y))

theorem phiHat_nonneg (y : ℝ) : 0 ≤ phiHat y := by
  unfold phiHat
  refine mul_nonneg (by norm_num) (add_nonneg (psiHat_nonneg y) ?_)
  exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
    mul_nonneg (pow_nonneg ht.1.le 4) (psiHat_nonneg _)

theorem phiHat_even (y : ℝ) : phiHat (-y) = phiHat y := by
  unfold phiHat; rw [psiHat_even]
  congr 2; refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [mul_neg, psiHat_even]

theorem phiHat_continuous : Continuous phiHat := by
  unfold phiHat
  refine continuous_const.mul (psiHat_continuous.add ?_)
  exact continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun y => ((continuous_pow 4).mul (psiHat_continuous.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    (fun y => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1 : psiHat (t * y) ≤ 1 := psiHat_le_one (t * y)
      have h2 : t ^ 4 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.1.le 4) (psiHat_nonneg _))]
      exact (mul_le_of_le_one_right (pow_nonneg ht.1.le 4) h1).trans h2)
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (Eventually.of_forall fun t => continuous_const.mul (psiHat_continuous.comp (continuous_const.mul continuous_id)))

theorem phiHat_integrable : Integrable phiHat volume := by
  have hterm_int : Integrable (fun y : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 4 * psiHat (t * y)) volume := by
    have hprod_int : Integrable (fun p : ℝ × ℝ => p.1 ^ 4 * psiHat (p.1 * p.2))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
      refine (integrable_prod_iff
        (((continuous_pow 4).comp continuous_fst).mul
          (psiHat_continuous.comp (continuous_fst.mul continuous_snd))).aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (psiHat_integrable.comp_mul_left' ht.1.ne').const_mul (t ^ 4)
      · have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            ∫ y : ℝ, ‖t ^ 4 * psiHat (t * y)‖ = t ^ 3 * ∫ u : ℝ, psiHat u := fun t ht => by
          simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.1.le 4) (psiHat_nonneg _)),
            integral_const_mul]
          have h := Measure.integral_comp_mul_left psiHat t
          rw [h, abs_of_pos (inv_pos.mpr ht.1), smul_eq_mul]; field_simp [ht.1.ne']
        refine ((continuous_pow 3 |>.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self).congr_fun (fun t ht => (hbd t ht).symm) measurableSet_Ioo
    exact hprod_int.integral_prod_right
  exact (psiHat_integrable.add hterm_int).const_mul (4 / 5)

/-- Complex Fourier transform of `s ↦ phiFunR |s|` equals `(phiHat y : ℂ)` (`lem:cos`). -/
theorem fourierBar_phiFunR_eq (y : ℝ) :
    ∫ s : ℝ, (phiFunR |s| : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ)) = (phiHat y : ℂ) := by
  have hrep : ∀ s : ℝ, phiFunR |s| =
      (4 / 5 : ℝ) * (psiFun |s| + ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (|s| / t)) :=
    fun s => phi_representation_1d (abs_nonneg s)
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      ((p.1 ^ 3 * psiFun (|p.2| / p.1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
    have hpsi_int : Integrable (fun s : ℝ => psiFun |s|) volume := by
      have hcs : HasCompactSupport (fun s : ℝ => psiFun |s|) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
          fun s hs => ?_
        by_contra hnot
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        have habs : 1 ≤ |s| := by
          rcases hnot with h | h
          · exact le_of_lt (by rw [abs_of_neg (by linarith)]; linarith)
          · exact le_of_lt (by rw [abs_of_pos (by linarith)]; linarith)
        exact hs (psiFun_eq_zero_of_ge_one habs)
      have hc : Continuous (fun s : ℝ => psiFun |s|) := by
        unfold psiFun
        exact ((continuous_const.sub continuous_abs).max continuous_const).pow 3 |>.mul
          ((continuous_const.add (continuous_const.mul continuous_abs)).add (continuous_abs.pow 2))
      exact hc.integrable_of_hasCompactSupport hcs
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ((p.1 ^ 3 * psiFun (|p.2| / p.1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ)))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
      have hpsi_c : Continuous (fun u : ℝ => psiFun u) := by
        unfold psiFun
        exact ((continuous_const.sub continuous_id).max continuous_const).pow 3 |>.mul
          ((continuous_const.add (continuous_const.mul continuous_id)).add (continuous_pow 2))
      refine (Complex.continuous_ofReal.comp_continuousOn
        (((continuous_pow 3).comp continuous_fst).continuousOn.mul
          (hpsi_c.comp_continuousOn
            ((continuous_abs.comp continuous_snd).continuousOn.div continuous_fst.continuousOn
              fun p (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) => hp.1.1.ne')))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).continuousOn
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        ((p.1 ^ 3 * psiFun (|p.2| / p.1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * p.2 : ℝ)))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
      have hres : (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure ℝ) =
          (volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
        simpa [Measure.restrict_univ] using
          (Measure.prod_restrict (Set.Ioo (0 : ℝ) 1) (Set.univ : Set ℝ)
            (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
      rw [hres]
      exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hs := hpsi_int.comp_mul_left' (inv_ne_zero ht.1.ne')
      have hpsi_c : Continuous (fun u : ℝ => psiFun u) := by
        unfold psiFun
        exact ((continuous_const.sub continuous_id).max continuous_const).pow 3 |>.mul
          ((continuous_const.add (continuous_const.mul continuous_id)).add (continuous_pow 2))
      have hm_s : AEStronglyMeasurable (fun s : ℝ =>
          ((t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ))) volume :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (hpsi_c.comp (continuous_abs.div_const t)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
      refine (hs.const_mul (t ^ 3)).mono' hm_s (Eventually.of_forall fun s => ?_)
      have hne : ‖Complex.exp (-Complex.I * (y * s : ℝ))‖ = 1 := by
        rw [show -Complex.I * ((y * s : ℝ) : ℂ) = ((-(y * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg ht.1.le 3) (psiFun_nonneg (div_nonneg (abs_nonneg s) ht.1.le))),
        div_eq_inv_mul, ← abs_of_pos (inv_pos.mpr ht.1), ← abs_mul,
        abs_of_pos (inv_pos.mpr ht.1)]
    · have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ∫ s : ℝ, ‖((t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ))‖ =
            t ^ 4 * ∫ u : ℝ, psiFun |u| := fun t ht => by
        have hcongr : ∀ s : ℝ,
            ‖((t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ))‖ =
              t ^ 3 * psiFun |t⁻¹ * s| := fun s => by
          have hne : ‖Complex.exp (-Complex.I * (y * s : ℝ))‖ = 1 := by
            rw [show -Complex.I * ((y * s : ℝ) : ℂ) = ((-(y * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (pow_nonneg ht.1.le 3) (psiFun_nonneg (div_nonneg (abs_nonneg s) ht.1.le))),
            div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr ht.1)]
        simp_rw [hcongr, integral_const_mul]
        rw [Measure.integral_comp_mul_left (fun u => psiFun |u|) t⁻¹,
          inv_inv, abs_of_pos ht.1, smul_eq_mul]; ring
      refine ((continuous_pow 4 |>.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).congr_fun (fun t ht => (hbd t ht).symm) measurableSet_Ioo
  have hswap : ∫ s : ℝ, ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (y * s : ℝ)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, ((t ^ 4 * psiHat (t * y) : ℝ) : ℂ) := by
    have hlhs : ∀ s : ℝ, ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (y * s : ℝ)) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ((t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ)) := fun s => by
      rw [← integral_complex_ofReal, ← integral_mul_const]
    simp_rw [hlhs]
    rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hchange := Measure.integral_comp_mul_left
      (fun u : ℝ => (psiFun |u| : ℂ) * Complex.exp (-Complex.I * ((t * y) * u : ℝ))) t⁻¹
    have hrew : ∀ s : ℝ, ((t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ)) =
        ((t ^ 3 : ℝ) : ℂ) * ((psiFun |t⁻¹ * s| : ℂ) * Complex.exp (-Complex.I * ((t * y) * (t⁻¹ * s) : ℝ))) :=
      fun s => by
        rw [div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr ht.1)]
        have : (t * y) * (t⁻¹ * s) = y * s := by field_simp [ht.1.ne']
        rw [this]; push_cast; ring
    simp_rw [hrew]
    rw [integral_const_mul, hchange, inv_inv, abs_of_pos ht.1, Complex.real_smul,
      fourierBar_psiFun_eq (t * y)]
    push_cast; ring
  have hpsi_c_int : Integrable (fun s : ℝ => (psiFun |s| : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ))) volume := by
    have hc : Continuous (fun s : ℝ => psiFun |s|) := by
      unfold psiFun
      exact ((continuous_const.sub continuous_abs).max continuous_const).pow 3 |>.mul
        ((continuous_const.add (continuous_const.mul continuous_abs)).add (continuous_abs.pow 2))
    have hcs : HasCompactSupport (fun s : ℝ => psiFun |s|) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun s hs => ?_
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have habs : 1 ≤ |s| := by
        rcases hnot with h | h
        · exact le_of_lt (by rw [abs_of_neg (by linarith)]; linarith)
        · exact le_of_lt (by rw [abs_of_pos (by linarith)]; linarith)
      exact hs (psiFun_eq_zero_of_ge_one habs)
    exact (hc.integrable_of_hasCompactSupport hcs).mono' (by fun_prop) (Eventually.of_forall fun s => by
      have hne : ‖Complex.exp (-Complex.I * (y * s : ℝ))‖ = 1 := by
        rw [show -Complex.I * ((y * s : ℝ) : ℂ) = ((-(y * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiFun_nonneg (abs_nonneg s))])
  have hterm_c_int : Integrable (fun s : ℝ =>
      ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (y * s : ℝ))) volume := by
    refine hprod_int.integral_prod_right.congr (Eventually.of_forall fun s => ?_)
    dsimp only; rw [← integral_complex_ofReal, ← integral_mul_const]
  simp_rw [hrep]
  have hrew : ∀ s : ℝ,
      (((4 / 5 : ℝ) * (psiFun |s| + ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (|s| / t)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (y * s : ℝ)) =
      ((4 / 5 : ℝ) : ℂ) * ((psiFun |s| : ℂ) * Complex.exp (-Complex.I * (y * s : ℝ)) +
        ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (|s| / t) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (y * s : ℝ))) := fun s => by push_cast; ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_add hpsi_c_int hterm_c_int, fourierBar_psiFun_eq, hswap,
    integral_complex_ofReal]
  unfold phiHat; push_cast; ring

/-- The nonnegative even probability density `K_1(y) = phiHat(y) / (2π)` on `ℝ` (`lem:cos`). -/
noncomputable def K1 (y : ℝ) : ℝ := phiHat y / (2 * Real.pi)

theorem K1_nonneg (y : ℝ) : 0 ≤ K1 y :=
  div_nonneg (phiHat_nonneg y) (by positivity)

theorem K1_even (y : ℝ) : K1 (-y) = K1 y := by
  unfold K1; rw [phiHat_even]

theorem K1_continuous : Continuous K1 :=
  phiHat_continuous.div_const (2 * Real.pi)

theorem K1_integrable : Integrable K1 volume :=
  phiHat_integrable.div_const (2 * Real.pi)

/-- Fourier inversion for `K1`: `∫_ℝ K1(y) e^{-i s y} dy = phiFunR |s|` for all `s : ℝ`. -/
theorem fourierBar_K1_eq (s : ℝ) :
    ∫ y : ℝ, (K1 y : ℂ) * Complex.exp (-Complex.I * (s * y : ℝ)) = (phiFunR |s| : ℂ) := by
  let f (x : ℝ) : ℂ := (phiFunR |x| : ℂ)
  have hf_cont : Continuous f := by
    refine Complex.continuous_ofReal.comp ?_
    unfold phiFunR
    exact ((continuous_const.sub continuous_abs).max continuous_const).pow 3 |>.mul
      (continuous_const.add (continuous_const.mul continuous_abs))
  have hf_int : Integrable f volume := by
    have hcs : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun x hx => ?_
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have habs : 1 ≤ |x| := by
        rcases hnot with h | h
        · exact le_of_lt (by rw [abs_of_neg (by linarith)]; linarith)
        · exact le_of_lt (by rw [abs_of_pos (by linarith)]; linarith)
      exact hx (by simp [f, phiFunR_eq_zero_of_ge_one habs])
    exact hf_cont.integrable_of_hasCompactSupport hcs
  have hF_eq : ∀ w : ℝ, 𝓕 f w = (phiHat (2 * Real.pi * w) : ℂ) := fun w => by
    rw [Real.fourier_eq']
    have := fourierBar_phiFunR_eq (2 * Real.pi * w)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [f]; rw [smul_eq_mul, mul_comm]; congr 2
    have hinner : inner ℝ x w = w * x := rfl
    rw [hinner]; push_cast; ring
  have hF_int : Integrable (𝓕 f) volume := by
    have heq : 𝓕 f = fun w : ℝ => (phiHat (2 * Real.pi * w) : ℂ) := funext hF_eq
    rw [heq]
    exact (phiHat_integrable.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)).ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) s
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hF_eq] at hinv
  have hchg := Measure.integral_comp_mul_left
    (fun y : ℝ => Complex.exp (Complex.I * (s * y : ℝ)) * (phiHat y : ℂ)) (2 * Real.pi)
  have hrew : ∀ w : ℝ,
      Complex.exp ((2 * Real.pi * inner ℝ w s : ℝ) * Complex.I) • (phiHat (2 * Real.pi * w) : ℂ) =
      Complex.exp (Complex.I * (s * (2 * Real.pi * w) : ℝ)) * (phiHat (2 * Real.pi * w) : ℂ) :=
    fun w => by
      have hinner : inner ℝ w s = s * w := rfl
      rw [hinner, smul_eq_mul]; congr 2; push_cast; ring
  have hinv' : ∫ w : ℝ,
      Complex.exp ((2 * Real.pi * inner ℝ w s : ℝ) * Complex.I) • (phiHat (2 * Real.pi * w) : ℂ) =
      (phiFunR |s| : ℂ) := by
    convert hinv using 1
  simp_rw [hrew] at hinv'
  rw [hchg, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)), Complex.real_smul] at hinv'
  have heq : ∫ y : ℝ, (K1 y : ℂ) * Complex.exp (Complex.I * (s * y : ℝ)) = (phiFunR |s| : ℂ) := by
    rw [← hinv', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    unfold K1; push_cast; field_simp [Real.pi_pos.ne']
  have hconj := congrArg (starRingEnd ℂ) heq
  rw [Complex.conj_ofReal, ← integral_conj] at hconj
  rw [← hconj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]

/-- `K1` integrates to `1` on `ℝ` (`lem:cos`). -/
theorem integral_K1_eq_one : ∫ y : ℝ, K1 y = 1 := by
  have h := fourierBar_K1_eq 0
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, abs_zero] at h
  rw [integral_complex_ofReal] at h
  have hphi0 : phiFunR 0 = 1 := by unfold phiFunR; norm_num
  rw [hphi0] at h
  exact_mod_cast h

/-- 1D indicator translation inequality (`lem:trans`):
for every measurable `D ⊆ ℝ` of finite measure, every `r : ℝ`, and every `σ : ℝ`,
`∫_ℝ ∫_ℝ |χ_D(x + r y) - χ_D(x)|² K1 y dy dx ≤`
`  ∫_ℝ ∫_ℝ |χ_D(x + σ r y) - χ_D(x)|² K1 y dy dx +`
`  ∫_ℝ ∫_ℝ |χ_D(x + (1 - σ) r y) - χ_D(x)|² K1 y dy dx`. -/
theorem indicator_trans_ineq_1d (D : Set ℝ) [DecidablePred (· ∈ D)]
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) (r σ : ℝ) :
    ∫ y : ℝ, K1 y * ∫ x : ℝ, ((if x + r * y ∈ D then (1 : ℝ) else 0) -
        (if x ∈ D then 1 else 0)) ^ 2 ≤
      (∫ y : ℝ, K1 y * ∫ x : ℝ, ((if x + σ * r * y ∈ D then (1 : ℝ) else 0) -
        (if x ∈ D then 1 else 0)) ^ 2) +
      (∫ y : ℝ, K1 y * ∫ x : ℝ, ((if x + (1 - σ) * r * y ∈ D then (1 : ℝ) else 0) -
        (if x ∈ D then 1 else 0)) ^ 2) := by
  let chi (x : ℝ) : ℝ := if x ∈ D then 1 else 0
  let diffSq (a : ℝ) : ℝ := ∫ x : ℝ, (chi (x + a) - chi x) ^ 2
  have hdiff_bdd : ∀ a : ℝ, 0 ≤ diffSq a ∧ diffSq a ≤ 2 * (volume D).toReal := fun a => by
    constructor
    · exact integral_nonneg fun _ => sq_nonneg _
    · have h1 : Integrable (fun x => chi (x + a)) volume := by
        have hc : Integrable chi volume :=
          (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℝ))).integrable_indicator hD |>.congr
            (Eventually.of_forall fun x => by by_cases hx : x ∈ D <;> simp [chi, hx])
        exact hc.comp_add_right a
      have h2 : Integrable chi volume :=
        (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℝ))).integrable_indicator hD |>.congr
          (Eventually.of_forall fun x => by by_cases hx : x ∈ D <;> simp [chi, hx])
      have hpt : ∀ x : ℝ, (chi (x + a) - chi x) ^ 2 ≤ chi (x + a) + chi x := fun x => by
        by_cases hx1 : x + a ∈ D <;> by_cases hx2 : x ∈ D <;> simp [chi, hx1, hx2]
      have hsq_int : Integrable (fun x => (chi (x + a) - chi x) ^ 2) volume :=
        (h1.add h2).mono' (((h1.aestronglyMeasurable.sub h2.aestronglyMeasurable).pow 2))
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
      calc diffSq a ≤ ∫ x : ℝ, (chi (x + a) + chi x) := integral_mono hsq_int (h1.add h2) hpt
        _ = (∫ x : ℝ, chi (x + a)) + ∫ x : ℝ, chi x := integral_add h1 h2
        _ = 2 * ∫ x : ℝ, chi x := by
            rw [integral_add_right_eq_self (μ := (volume : Measure ℝ)) chi a]; ring
        _ = 2 * (volume D).toReal := by
            congr 1
            have : chi = D.indicator (fun _ => (1 : ℝ)) := by
              ext x; by_cases hx : x ∈ D <;> simp [chi, hx]
            rw [this, integral_indicator hD]
            simp [Measure.real_def]
  have hdiff_meas : Measurable diffSq := by
    have hchi_m : Measurable chi := by
      have : chi = D.indicator (fun _ => (1 : ℝ)) := by ext x; by_cases hx : x ∈ D <;> simp [chi, hx]
      rw [this]; exact measurable_const.indicator hD
    have hsm : StronglyMeasurable (Function.uncurry fun a x : ℝ => (chi (x + a) - chi x) ^ 2) :=
      (((hchi_m.comp (measurable_snd.add measurable_fst)).sub
        (hchi_m.comp measurable_snd)).pow_const 2).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hK_diff_int : ∀ c : ℝ, Integrable (fun y : ℝ => K1 y * diffSq (c * y)) volume := fun c =>
    (K1_integrable.mul_const (2 * (volume D).toReal)).mono'
      (K1_continuous.measurable.mul (hdiff_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K1_nonneg y), abs_of_nonneg (hdiff_bdd _).1]
        exact mul_le_mul_of_nonneg_left (hdiff_bdd _).2 (K1_nonneg y))
  have hpt_y : ∀ y : ℝ, diffSq (r * y) ≤ diffSq (σ * r * y) + diffSq ((1 - σ) * r * y) := fun y => by
    have hchi_int : Integrable chi volume :=
      ((integrableOn_const (μ := volume) (hs := hD_fin.ne) (C := (1 : ℝ))).integrable_indicator hD).congr
        (Eventually.of_forall fun x => by by_cases hx : x ∈ D <;> simp [chi, hx])
    have hsq_int : ∀ a : ℝ, Integrable (fun x => (chi (x + a) - chi x) ^ 2) volume := fun a =>
      ((hchi_int.comp_add_right a).add hchi_int).mono'
        (((hchi_int.comp_add_right a).aestronglyMeasurable.sub hchi_int.aestronglyMeasurable).pow 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          by_cases hx1 : x + a ∈ D <;> by_cases hx2 : x ∈ D <;> simp [chi, hx1, hx2])
    have hshift : diffSq ((1 - σ) * r * y) =
        ∫ x : ℝ, (chi (x + r * y) - chi (x + σ * r * y)) ^ 2 := by
      unfold diffSq
      have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun x => (chi (x + (1 - σ) * r * y) - chi x) ^ 2) (σ * r * y)
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have heq : x + σ * r * y + (1 - σ) * r * y = x + r * y := by ring
      dsimp only; rw [heq]
    rw [hshift]
    have hshift_int : Integrable (fun x => (chi (x + r * y) - chi (x + σ * r * y)) ^ 2) volume := by
      have := (hsq_int ((1 - σ) * r * y)).comp_add_right (σ * r * y)
      refine this.congr (Eventually.of_forall fun x => ?_)
      have heq : x + σ * r * y + (1 - σ) * r * y = x + r * y := by ring
      simp only [heq]
    calc diffSq (r * y)
        ≤ ∫ x : ℝ, ((chi (x + r * y) - chi (x + σ * r * y)) ^ 2 +
            (chi (x + σ * r * y) - chi x) ^ 2) :=
          integral_mono (hsq_int (r * y)) (hshift_int.add (hsq_int (σ * r * y))) fun x =>
            indicator_diff_sq_le D (x + r * y) (x + σ * r * y) x
      _ = (∫ x : ℝ, (chi (x + r * y) - chi (x + σ * r * y)) ^ 2) + diffSq (σ * r * y) :=
          integral_add hshift_int (hsq_int (σ * r * y))
      _ = diffSq (σ * r * y) + ∫ x : ℝ, (chi (x + r * y) - chi (x + σ * r * y)) ^ 2 := add_comm _ _
  calc ∫ y : ℝ, K1 y * diffSq (r * y)
      ≤ ∫ y : ℝ, (K1 y * diffSq (σ * r * y) + K1 y * diffSq ((1 - σ) * r * y)) :=
        integral_mono (hK_diff_int r) ((hK_diff_int (σ * r)).add (hK_diff_int ((1 - σ) * r))) fun y => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt_y y) (K1_nonneg y)
    _ = (∫ y : ℝ, K1 y * diffSq (σ * r * y)) + ∫ y : ℝ, K1 y * diffSq ((1 - σ) * r * y) :=
        integral_add (hK_diff_int (σ * r)) (hK_diff_int ((1 - σ) * r))

end DirichletHalfOrder
