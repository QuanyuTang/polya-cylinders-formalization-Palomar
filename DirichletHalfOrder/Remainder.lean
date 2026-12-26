module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive remainder on a section (`def:radial`, `lem:cos`, `lem:trans`, `lem:meas`)

The scalar identities below lead to the kernel construction in `RemainderFull.lean`.

* `psiFun u = max (1 - u) 0 ^ 3 * (1 + 3 * u + u ^ 2)`.
* `psiFun_conv_eq`: for `0 ≤ t ≤ 1`,
  `∫_{t-1}^{1-t} (1 - (z - t)²)(1 - (z + t)²) dz = (16 / 15) * psiFun t`.
* `theta_phi_eq_theta_psi`: for `s ≥ 0`,
  `4 φ(s) - s φ'(s) = (4 / 5) * (5 ψ(s) - s ψ'(s))` (where `φ(s) = (1 - s)_+^3 (1 + 3 s)`).
* `phi_representation_1d`: for `s ≥ 0`,
  `φ(s) = (4 / 5) * (ψ(s) + ∫_0^1 t³ ψ(s / t) dt)` (the `m = 1` case of `eq:representation`,
  and the ODE basis for general `m ≥ 1`).
* `indicator_diff_sq_le`: pointwise `|χ(x + z) - χ(x)|² ≤ |χ(x + z) - χ(x + (1-σ)z)|² + |χ(x + (1-σ)z) - χ(x)|²`
  for any `{0, 1}`-valued indicator function `χ` (`lem:trans`).
* `remainder_weight_bounds`: `0 ≤ min (r² / k²) 1 ≤ 1` and strict positivity for `r > 0, k > 0` (`lem:meas`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace DirichletHalfOrder

/-- `ψ(u) = (1 - u)_+³ (1 + 3u + u²)` (`def:radial`). -/
def psiFun (u : ℝ) : ℝ := max (1 - u) 0 ^ 3 * (1 + 3 * u + u ^ 2)

/-- `φ(u) = (1 - u)_+³ (1 + 3u)` (matches `ScalarSplit.phiFun`). -/
def phiFunR (u : ℝ) : ℝ := max (1 - u) 0 ^ 3 * (1 + 3 * u)

theorem psiFun_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ psiFun u := by
  unfold psiFun; positivity

theorem psiFun_eq_zero_of_ge_one {u : ℝ} (hu : 1 ≤ u) : psiFun u = 0 := by
  unfold psiFun; simp [max_eq_right (sub_nonpos.mpr hu)]

theorem phiFunR_eq_zero_of_ge_one {u : ℝ} (hu : 1 ≤ u) : phiFunR u = 0 := by
  unfold phiFunR; simp [max_eq_right (sub_nonpos.mpr hu)]

/-- Convolution identity in `lem:cos`:
for `0 ≤ t ≤ 1`, `∫_{t-1}^{1-t} (1 - (z - t)²)(1 - (z + t)²) dz = (16 / 15) ψ(t)`. -/
theorem psiFun_conv_eq {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ z in (t - 1)..(1 - t), (1 - (z - t) ^ 2) * (1 - (z + t) ^ 2) = (16 / 15 : ℝ) * psiFun t := by
  have hd : ∀ z : ℝ,
      HasDerivAt (fun x => (1 - t ^ 2) ^ 2 * x - 2 * (1 + t ^ 2) * x ^ 3 / 3 + x ^ 5 / 5)
        ((1 - (z - t) ^ 2) * (1 - (z + t) ^ 2)) z := fun z => by
    have h1 : HasDerivAt (fun x : ℝ => (1 - t ^ 2) ^ 2 * x) ((1 - t ^ 2) ^ 2) z := by
      simpa using (hasDerivAt_id z).const_mul ((1 - t ^ 2) ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => 2 * (1 + t ^ 2) * x ^ 3 / 3) (2 * (1 + t ^ 2) * z ^ 2) z := by
      have h := ((hasDerivAt_pow 3 z).const_mul (2 * (1 + t ^ 2))).div_const 3
      exact h.congr_deriv (by push_cast; ring)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (z ^ 4) z := by
      have h := (hasDerivAt_pow 5 z).div_const 5
      exact h.congr_deriv (by push_cast; ring)
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (((continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).mul
      (continuous_const.sub ((continuous_id.add continuous_const).pow 2))).intervalIntegrable _ _)]
  unfold psiFun
  rw [max_eq_left (sub_nonneg.mpr ht1)]
  ring

/-- Derivative of `phiFunR` on `(0, 1)`. -/
theorem hasDerivAt_phiFunR {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt phiFunR (-12 * s * (1 - s) ^ 2) s := by
  have hev : phiFunR =ᶠ[nhds s] fun x => (1 - x) ^ 3 * (1 + 3 * x) := by
    filter_upwards [Iio_mem_nhds hs1] with x hx
    unfold phiFunR; rw [max_eq_left (sub_nonneg.mpr hx.le)]
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (-3 * (1 - s) ^ 2) s := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
      ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
    exact ((hasDerivAt_pow 3 (1 - s)).comp s ha).congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (fun x : ℝ => 1 + 3 * x) 3 s :=
    (((hasDerivAt_id s).const_mul 3).const_add 1).congr_deriv (by ring)
  exact ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Derivative of `psiFun` on `(0, 1)`. -/
theorem hasDerivAt_psiFun {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt psiFun (-5 * s * (1 - s) ^ 2 * (2 + s)) s := by
  have hev : psiFun =ᶠ[nhds s] fun x => (1 - x) ^ 3 * (1 + 3 * x + x ^ 2) := by
    filter_upwards [Iio_mem_nhds hs1] with x hx
    unfold psiFun; rw [max_eq_left (sub_nonneg.mpr hx.le)]
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (-3 * (1 - s) ^ 2) s := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
      ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
    exact ((hasDerivAt_pow 3 (1 - s)).comp s ha).congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (fun x : ℝ => 1 + 3 * x + x ^ 2) (3 + 2 * s) s :=
    ((((hasDerivAt_id s).const_mul 3).const_add 1).add (hasDerivAt_pow 2 s)).congr_deriv
      (by push_cast; ring)
  exact ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Differential identity `(4 - θ) φ = (4/5)(5 - θ) ψ` (`lem:cos`). -/
theorem theta_phi_eq_theta_psi {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s < 1) :
    4 * phiFunR s - s * (-12 * s * (1 - s) ^ 2) =
      (4 / 5 : ℝ) * (5 * psiFun s - s * (-5 * s * (1 - s) ^ 2 * (2 + s))) := by
  unfold phiFunR psiFun
  rw [max_eq_left (sub_nonneg.mpr hs1.le)]
  ring

/-- `m = 1` integral representation `φ(s) = (4/5)(ψ(s) + ∫_0^1 t³ ψ(s/t) dt)` (`eq:representation`). -/
theorem phi_representation_1d {s : ℝ} (hs0 : 0 ≤ s) :
    phiFunR s = (4 / 5 : ℝ) * (psiFun s + ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (s / t)) := by
  by_cases hs1 : 1 ≤ s
  · rw [phiFunR_eq_zero_of_ge_one hs1, psiFun_eq_zero_of_ge_one hs1]
    have h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (s / t) = 0 := fun t ht => by
      have : 1 ≤ s / t := (one_le_div ht.1).mpr (by linarith [ht.2])
      rw [psiFun_eq_zero_of_ge_one this, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]; ring
  · push Not at hs1
    by_cases hs_zero : s = 0
    · subst hs_zero
      unfold phiFunR psiFun
      simp only [sub_zero, max_eq_left zero_le_one, one_pow, one_mul, mul_zero, add_zero,
        zero_div, zero_pow two_ne_zero]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      simp only [mul_one]
      have hd : ∀ t : ℝ, HasDerivAt (fun x => x ^ 4 / 4) (t ^ 3) t := fun t =>
        ((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_pow 3).intervalIntegrable _ _)]
      norm_num
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      have hsplit : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 * psiFun (s / t) =
          ∫ t in Set.Ioo s 1, t ^ 3 * psiFun (s / t) := by
        have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            t ^ 3 * psiFun (s / t) = (Set.Ioo s 1).indicator (fun u => u ^ 3 * psiFun (s / u)) t :=
          fun t ht => by
            by_cases hts : s < t
            · rw [Set.indicator_of_mem (show t ∈ Set.Ioo s 1 from ⟨hts, ht.2⟩)]
            · rw [Set.indicator_of_notMem (show t ∉ Set.Ioo s 1 from fun h => hts h.1)]
              have : 1 ≤ s / t := (one_le_div ht.1).mpr (le_of_not_gt hts)
              rw [psiFun_eq_zero_of_ge_one this, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_left hs_pos.le)]
      rw [hsplit]
      have heval : ∫ t in Set.Ioo s 1, t ^ 3 * psiFun (s / t) =
          ∫ t in s..(1 : ℝ), (t - s) ^ 3 * (t ^ 2 + 3 * s * t + s ^ 2) / t ^ 2 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs1.le]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hs1.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht.1
        unfold psiFun
        rw [max_eq_left (sub_nonneg.mpr ((div_le_one ht_pos).mpr ht.1))]
        field_simp [ht_pos.ne']
      rw [heval]
      -- Expand directly: `(t-s)³(t²+3st+s²)/t² = t³ - 5 s² t + 5 s³ - s⁵/t²`.
      have hanti : ∀ t ∈ Set.uIcc s 1,
          HasDerivAt (fun x => x ^ 4 / 4 - 5 * s ^ 2 * x ^ 2 / 2 + 5 * s ^ 3 * x + s ^ 5 / x)
            ((t - s) ^ 3 * (t ^ 2 + 3 * s * t + s ^ 2) / t ^ 2) t := by
        intro t ht; rw [Set.uIcc_of_le hs1.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht.1
        have h1 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t :=
          ((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by push_cast; ring)
        have h2 : HasDerivAt (fun x : ℝ => 5 * s ^ 2 * x ^ 2 / 2) (5 * s ^ 2 * t) t :=
          (((hasDerivAt_pow 2 t).const_mul (5 * s ^ 2)).div_const 2).congr_deriv (by push_cast; ring)
        have h3 : HasDerivAt (fun x : ℝ => 5 * s ^ 3 * x) (5 * s ^ 3) t :=
          ((hasDerivAt_id t).const_mul (5 * s ^ 3)).congr_deriv (by ring)
        have h4 : HasDerivAt (fun x : ℝ => s ^ 5 / x) (-(s ^ 5 / t ^ 2)) t := by
          have h := (hasDerivAt_inv ht_pos.ne').const_mul (s ^ 5)
          have hfun : (fun x : ℝ => s ^ 5 * x⁻¹) = fun x : ℝ => s ^ 5 / x := by ext x; ring
          exact (by rwa [hfun] at h : HasDerivAt (fun x : ℝ => s ^ 5 / x) _ t).congr_deriv
            (by field_simp [ht_pos.ne'])
        exact (((h1.sub h2).add h3).add h4).congr_deriv (by field_simp [ht_pos.ne']; ring)
      have hcont : ContinuousOn (fun t : ℝ => (t - s) ^ 3 * (t ^ 2 + 3 * s * t + s ^ 2) / t ^ 2)
          (Set.Icc s 1) :=
        (((continuousOn_id.sub continuousOn_const).pow 3).mul
          ((continuousOn_id.pow 2).add (continuousOn_const.mul continuousOn_id) |>.add continuousOn_const)).div
          (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (lt_of_lt_of_le hs_pos ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont.intervalIntegrable_of_Icc hs1.le)]
      unfold phiFunR psiFun
      rw [max_eq_left (sub_nonneg.mpr hs1.le)]
      field_simp [hs_pos.ne']; ring

/-- Pointwise triangle inequality for differences of `{0, 1}`-valued functions (`lem:trans`):
`(χ(x + z) - χ(x))² ≤ (χ(x + z) - χ(x + y))² + (χ(x + y) - χ(x))²`. -/
theorem indicator_diff_sq_le {α : Type*} (D : Set α) [DecidablePred (· ∈ D)]
    (a b c : α) :
    ((if a ∈ D then (1 : ℝ) else 0) - (if c ∈ D then 1 else 0)) ^ 2 ≤
      ((if a ∈ D then (1 : ℝ) else 0) - (if b ∈ D then 1 else 0)) ^ 2 +
      ((if b ∈ D then (1 : ℝ) else 0) - (if c ∈ D then 1 else 0)) ^ 2 := by
  by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;> by_cases hc : c ∈ D <;>
    simp [ha, hb, hc]

/-- Bounds and strict positivity of the remainder kernel `min (r² / k²) 1` (`lem:meas`). -/
theorem remainder_weight_bounds (r k : ℝ) :
    0 ≤ min ((r / k) ^ 2) 1 ∧ min ((r / k) ^ 2) 1 ≤ 1 :=
  ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩

theorem remainder_weight_pos {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    0 < min ((r / k) ^ 2) 1 :=
  lt_min (sq_pos_of_pos (div_pos hr hk)) zero_lt_one

end DirichletHalfOrder
