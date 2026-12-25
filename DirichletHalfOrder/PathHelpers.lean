module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import DirichletHalfOrder.Approx
public import DirichletHalfOrder.PathCost
public import DirichletHalfOrder.SectionPointwise
public import DirichletHalfOrder.ODE
public import DirichletHalfOrder.Parity

/-!
# ODE truncation spline, matrix Lipschitz bounds, and trial triangularity (`sec:path`)

This module provides the self-contained building blocks for Section 10 (`Path.lean`):
* `truncFun ρ`: odd, `C¹`, monotone, `1`-Lipschitz truncation `ℝ → [-(1+ρ)/2, (1+ρ)/2]`
  equal to `id` on `[-ρ, ρ]`, with `|truncFun ρ t| ≤ (1 + ρ) / 2 < 1` everywhere.
* `truncCap ρ = (1 + ρ) / 2`.
* `truncFun_eq_id`, `truncFun_neg`, `abs_truncFun_le`, `truncFun_monotone`, `truncFun_lip`,
  `truncFun_ge_of_ge`, `truncFun_le_of_le`, `truncFun_hasDerivAt`, `truncFun_continuous`.
* `truncMat ρ T hT`: spectral truncation `symMatFun (truncFun ρ) T hT`, uniformly bounded in
  spectrum by `truncCap ρ < 1` and `1`-Lipschitz in Frobenius norm.
* `mFun ρ t = (√(1 - (truncFun ρ t)²))⁻¹`: `C¹`, globally bounded and globally Lipschitz.
* `matM_trunc_lip`: uniform Frobenius Lipschitz bound on `M(ϑ_ρ(T))`.
* `matRes_trunc_lip`: uniform Frobenius Lipschitz bound on `R_s(ϑ_ρ(T))`.
* `trial_triangularity_le`: `eq:trial` from `AdmissibleSystem.energy_le` and antitonicity of `ℓ`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Matrix InnerProductSpace Topology

namespace DirichletHalfOrder

/-! ### 1. Odd `C¹` `1`-Lipschitz truncation `ϑ_ρ` -/

/-- Upper bound `ρ₁ = (1 + ρ) / 2 < 1` on `|truncFun ρ t|`. -/
noncomputable def truncCap (ρ : ℝ) : ℝ := (1 + ρ) / 2

theorem truncCap_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < truncCap ρ := by
  unfold truncCap; linarith

theorem truncCap_lt_one {ρ : ℝ} (hρ : ρ < 1) : truncCap ρ < 1 := by
  unfold truncCap; linarith

theorem truncCap_gt_self {ρ : ℝ} (hρ : ρ < 1) : ρ < truncCap ρ := by
  unfold truncCap; linarith

/-- Odd `C¹` quadratic-spline truncation on `[-ρ, ρ]`, saturating at `±(1 + ρ) / 2` at `±1`. -/
noncomputable def truncFun (ρ t : ℝ) : ℝ :=
  if 1 ≤ t then (1 + ρ) / 2
  else if ρ < t then ρ + (t - ρ) - (t - ρ) ^ 2 / (2 * (1 - ρ))
  else if -ρ ≤ t then t
  else if -1 < t then -(ρ + (-t - ρ) - (-t - ρ) ^ 2 / (2 * (1 - ρ)))
  else -((1 + ρ) / 2)

/-- Exact derivative of `truncFun ρ`. -/
noncomputable def truncDeriv (ρ t : ℝ) : ℝ :=
  if 1 ≤ t then 0
  else if ρ < t then (1 - t) / (1 - ρ)
  else if -ρ ≤ t then 1
  else if -1 < t then (1 + t) / (1 - ρ)
  else 0

theorem truncFun_eq_id {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : |t| ≤ ρ) :
    truncFun ρ t = t := by
  have ht' := abs_le.mp ht
  unfold truncFun
  rw [if_neg (by linarith), if_neg (by linarith), if_pos ht'.1]

theorem truncFun_neg {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    truncFun ρ (-t) = -truncFun ρ t := by
  unfold truncFun
  by_cases h1 : 1 ≤ t
  · rw [if_pos h1, if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_neg (by linarith)]
  · push Not at h1
    by_cases h2 : ρ < t
    · rw [if_neg (not_le.mpr h1), if_pos h2,
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      ring
    · push Not at h2
      by_cases h3 : -ρ ≤ t
      · rw [if_neg (not_le.mpr h1), if_neg (not_lt.mpr h2), if_pos h3,
          if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      · push Not at h3
        by_cases h4 : -1 < t
        · rw [if_neg (not_le.mpr h1), if_neg (not_lt.mpr h2), if_neg (not_le.mpr h3), if_pos h4,
            if_neg (by linarith), if_pos (by linarith)]
          ring
        · push Not at h4
          rw [if_neg (not_le.mpr h1), if_neg (not_lt.mpr h2), if_neg (not_le.mpr h3),
            if_neg (not_lt.mpr h4), if_pos (by linarith)]
          ring

theorem truncDeriv_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    0 ≤ truncDeriv ρ t := by
  unfold truncDeriv; split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · exact zero_le_one
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem truncDeriv_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    truncDeriv ρ t ≤ 1 := by
  unfold truncDeriv; split_ifs with h1 h2 h3 h4
  · exact zero_le_one
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact le_rfl
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact zero_le_one

/-- `truncFun ρ` is differentiable everywhere with derivative `truncDeriv ρ` for `0 < ρ < 1`. -/
theorem truncFun_hasDerivAt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℝ) :
    HasDerivAt (truncFun ρ) (truncDeriv ρ t) t := by
  have hden : 0 < 1 - ρ := by linarith
  have hnonneg : ∀ x : ℝ, 0 ≤ x → HasDerivAt (truncFun ρ) (truncDeriv ρ x) x := by
    intro x hx
    by_cases hxe : x = ρ
    · rw [hxe]
      have hd : truncDeriv ρ ρ = 1 := by
        unfold truncDeriv; rw [ite_eq_right (not_le.mpr hρ1), ite_eq_right (lt_irrefl ρ), ite_eq_left (by linarith)]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (min (1 - ρ) ρ) (2 * (1 - ρ) * ε), by positivity, fun h hne hh => ?_⟩
      rw [Real.dist_eq, sub_zero] at hh
      have hhab : |h| < 1 - ρ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
      have hhρ : |h| < ρ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
      have hhε : |h| < 2 * (1 - ρ) * ε := lt_of_lt_of_le hh (min_le_right _ _)
      have hval : truncFun ρ ρ = ρ := truncFun_eq_id hρ0.le hρ1 (by rw [abs_of_pos hρ0])
      rw [hval]
      by_cases hhp : 0 < h
      · have hv : truncFun ρ (ρ + h) = ρ + h - h ^ 2 / (2 * (1 - ρ)) := by
          unfold truncFun
          rw [ite_eq_right (by linarith [(abs_lt.mp hhab).2]), ite_eq_left (by linarith)]; ring
        rw [hv]
        have hsimp : h⁻¹ • (ρ + h - h ^ 2 / (2 * (1 - ρ)) - ρ) - 1 = -h / (2 * (1 - ρ)) := by
          rw [smul_eq_mul]; field_simp [hden.ne', hhp.ne']; ring
        rw [dist_eq_norm, Real.norm_eq_abs, hsimp, abs_div, abs_neg,
          abs_of_pos (by positivity : 0 < 2 * (1 - ρ))]
        exact (div_lt_iff₀ (by positivity : 0 < 2 * (1 - ρ))).mpr (by linarith)
      · have h0 : h ≠ 0 := hne
        have hv : truncFun ρ (ρ + h) = ρ + h := by
          unfold truncFun
          rw [ite_eq_right (by linarith [(abs_lt.mp hhab).2]), ite_eq_right (by linarith),
            ite_eq_left (by linarith [(abs_lt.mp hhρ).1])]
        rw [hv, smul_eq_mul, add_sub_cancel_left, inv_mul_cancel₀ h0, dist_self]; exact hε
    · have hd_quad : ∀ y : ℝ,
          HasDerivAt (fun s => ρ + (s - ρ) - (s - ρ) ^ 2 / (2 * (1 - ρ)))
            ((1 - y) / (1 - ρ)) y := fun y => by
        have h1 : HasDerivAt (fun s : ℝ => s - ρ) 1 y := (hasDerivAt_id y).sub_const ρ
        have h2 : HasDerivAt (fun s : ℝ => (s - ρ) ^ 2 / (2 * (1 - ρ)))
            ((y - ρ) / (1 - ρ)) y := by
          have hsq := ((hasDerivAt_pow 2 (y - ρ)).comp y h1).div_const (2 * (1 - ρ))
          exact hsq.congr_deriv (by push_cast; field_simp [hden.ne'])
        exact ((h1.const_add ρ).sub h2).congr_deriv (by field_simp [hden.ne']; ring)
      by_cases h1 : 1 < x
      · have hev : truncFun ρ =ᶠ[𝓝 x] fun _ => (1 + ρ) / 2 := by
          filter_upwards [Ioi_mem_nhds h1] with y hy; unfold truncFun; rw [ite_eq_left hy.le]
        have hd : truncDeriv ρ x = 0 := by unfold truncDeriv; rw [ite_eq_left h1.le]
        rw [hd]; exact (hasDerivAt_const x _).congr_of_eventuallyEq hev
      · push Not at h1
        by_cases h1e : x = 1
        · rw [h1e]
          have hd : truncDeriv ρ 1 = 0 := by unfold truncDeriv; rw [ite_eq_left le_rfl]
          rw [hd, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          refine ⟨min (1 - ρ) (2 * (1 - ρ) * ε), by positivity, fun h _ hh => ?_⟩
          rw [Real.dist_eq, sub_zero] at hh
          have hhab : |h| < 1 - ρ := lt_of_lt_of_le hh (min_le_left _ _)
          have hhε : |h| < 2 * (1 - ρ) * ε := lt_of_lt_of_le hh (min_le_right _ _)
          have hval1 : truncFun ρ 1 = (1 + ρ) / 2 := by unfold truncFun; rw [ite_eq_left le_rfl]
          rw [dist_zero_right, Real.norm_eq_abs, hval1]
          by_cases hhp : 0 ≤ h
          · have hv : truncFun ρ (1 + h) = (1 + ρ) / 2 := by
              unfold truncFun; rw [ite_eq_left (by linarith)]
            rw [hv]; simp [hε]
          · push Not at hhp
            have hv : truncFun ρ (1 + h) = ρ + (1 + h - ρ) - (1 + h - ρ) ^ 2 / (2 * (1 - ρ)) := by
              unfold truncFun; rw [ite_eq_right (by linarith), ite_eq_left (by linarith [(abs_lt.mp hhab).1])]
            rw [hv]
            have hsimp : h⁻¹ • (ρ + (1 + h - ρ) - (1 + h - ρ) ^ 2 / (2 * (1 - ρ)) - (1 + ρ) / 2) =
                -h / (2 * (1 - ρ)) := by
              rw [smul_eq_mul]; field_simp [hden.ne', hhp.ne]; ring
            rw [hsimp, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (1 - ρ))]
            exact (div_lt_iff₀ (by positivity : 0 < 2 * (1 - ρ))).mpr (by linarith)
        · have hx_lt1 : x < 1 := lt_of_le_of_ne h1 h1e
          by_cases h2 : ρ < x
          · have hev : truncFun ρ =ᶠ[𝓝 x]
                fun s => ρ + (s - ρ) - (s - ρ) ^ 2 / (2 * (1 - ρ)) := by
              filter_upwards [Ioo_mem_nhds h2 hx_lt1] with y ⟨hy1, hy2⟩
              unfold truncFun; rw [ite_eq_right (not_le.mpr hy2), ite_eq_left hy1]
            have hd : truncDeriv ρ x = (1 - x) / (1 - ρ) := by
              unfold truncDeriv; rw [ite_eq_right (not_le.mpr hx_lt1), ite_eq_left h2]
            rw [hd]; exact (hd_quad x).congr_of_eventuallyEq hev
          · push Not at h2
            have hx_lt_rho : x < ρ := lt_of_le_of_ne h2 hxe
            have hev : truncFun ρ =ᶠ[𝓝 x] id := by
              filter_upwards [Ioo_mem_nhds (by linarith : -ρ < x) hx_lt_rho] with y ⟨hy1, hy2⟩
              unfold truncFun; rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hy2.le), ite_eq_left hy1.le]; rfl
            have hd : truncDeriv ρ x = 1 := by
              unfold truncDeriv; rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx_lt_rho.le), ite_eq_left (by linarith)]
            rw [hd]; exact (hasDerivAt_id x).congr_of_eventuallyEq hev
  by_cases ht_nn : 0 ≤ t
  · exact hnonneg t ht_nn
  · push Not at ht_nn
    have hpos : 0 ≤ -t := by linarith
    have hodd_d : truncDeriv ρ (-t) = truncDeriv ρ t := by
      unfold truncDeriv
      by_cases h1 : 1 ≤ -t
      · rw [ite_eq_left h1, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith)]
      · push Not at h1
        by_cases h2 : ρ < -t
        · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2,
            ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
          ring
        · push Not at h2
          rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_lt.mpr h2), ite_eq_left (by linarith),
            ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have hd := ((hnonneg (-t) hpos).comp t (hasDerivAt_neg t)).neg
    have hc : HasDerivAt (truncFun ρ) (-(truncDeriv ρ (-t) * -1)) t :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun x => by
        show truncFun ρ x = -(truncFun ρ (-x)); rw [truncFun_neg hρ0.le hρ1]; ring)
    exact hc.congr_deriv (by rw [hodd_d]; ring)

theorem truncFun_continuous {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Continuous (truncFun ρ) :=
  continuous_iff_continuousAt.mpr fun t => (truncFun_hasDerivAt hρ0 hρ1 t).continuousAt

theorem truncFun_monotone {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Monotone (truncFun ρ) :=
  monotone_of_deriv_nonneg (fun t => (truncFun_hasDerivAt hρ0 hρ1 t).differentiableAt) fun t => by
    rw [(truncFun_hasDerivAt hρ0 hρ1 t).deriv]; exact truncDeriv_nonneg hρ0.le hρ1 t

theorem abs_truncFun_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℝ) :
    |truncFun ρ t| ≤ truncCap ρ := by
  have hm := truncFun_monotone hρ0 hρ1
  have htop : truncFun ρ t ≤ truncCap ρ := by
    by_cases h1 : 1 ≤ t
    · unfold truncFun truncCap; rw [if_pos h1]
    · calc truncFun ρ t ≤ truncFun ρ 1 := hm (le_of_not_ge h1)
        _ = truncCap ρ := by unfold truncFun truncCap; rw [if_pos le_rfl]
  have hbot : -truncCap ρ ≤ truncFun ρ t := by
    have h := truncFun_neg hρ0.le hρ1 (t := -t)
    rw [neg_neg] at h
    have hle : truncFun ρ (-t) ≤ truncCap ρ := by
      by_cases h1 : 1 ≤ -t
      · unfold truncFun truncCap; rw [if_pos h1]
      · calc truncFun ρ (-t) ≤ truncFun ρ 1 := hm (le_of_not_ge h1)
          _ = truncCap ρ := by unfold truncFun truncCap; rw [if_pos le_rfl]
    linarith
  exact abs_le.mpr ⟨hbot, htop⟩

theorem truncFun_lip {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x y : ℝ) :
    |truncFun ρ x - truncFun ρ y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := truncFun ρ) (f' := truncDeriv ρ) (s := Set.univ)
    (fun t _ => (truncFun_hasDerivAt hρ0 hρ1 t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncDeriv_nonneg hρ0.le hρ1 t)]
      exact truncDeriv_le_one hρ0.le hρ1 t)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem truncFun_ge_of_ge {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ρ ≤ t) :
    ρ ≤ truncFun ρ t := by
  have := truncFun_monotone hρ0 hρ1 ht
  rwa [truncFun_eq_id hρ0.le hρ1 (by rw [abs_of_pos hρ0])] at this

theorem truncFun_le_of_le {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : t ≤ -ρ) :
    truncFun ρ t ≤ -ρ := by
  have hm := truncFun_monotone hρ0 hρ1 ht
  have heq : truncFun ρ (-ρ) = -ρ :=
    truncFun_eq_id hρ0.le hρ1 (by rw [abs_neg, abs_of_pos hρ0])
  linarith

/-! ### 2. Truncated matrix functions and uniform Lipschitz bounds -/

/-- Spectral truncation `ϑ_ρ(T)`. -/
noncomputable def truncMat {N : ℕ} (ρ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  symMatFun (truncFun ρ) T hT

theorem truncMat_isHermitian {N : ℕ} (ρ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) :
    (truncMat ρ T hT).IsHermitian :=
  symMatFun_isHermitian _ _ hT

theorem truncMat_spec_le {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) :
    ∀ i : Fin N, |(truncMat_isHermitian ρ T hT).eigenvalues i| ≤ truncCap ρ := by
  intro i
  set hS := truncMat_isHermitian ρ T hT
  set v := hS.eigenvectorBasis i
  have hmul : (truncMat ρ T hT).mulVec v = hS.eigenvalues i • v := hS.mulVec_eigenvectorBasis i
  have hv1 : star v ⬝ᵥ v = 1 := by
    have : star v ⬝ᵥ v = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [this, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hinner : star v ⬝ᵥ (truncMat ρ T hT).mulVec v = hS.eigenvalues i := by
    rw [hmul, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hhi : (truncCap ρ • (1 : Matrix (Fin N) (Fin N) ℝ) - truncMat ρ T hT).PosSemidef := by
    rw [show truncCap ρ • (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => truncCap ρ) T hT by
      rw [symMatFun_const]]
    unfold truncMat; rw [symMatFun_sub]
    exact symMatFun_posSemidef_of_nonneg _ hT fun j => by
      linarith [(abs_le.mp (abs_truncFun_le hρ0 hρ1 (hT.eigenvalues j))).2]
  have hlo : (truncMat ρ T hT - (-truncCap ρ) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
    rw [show (-truncCap ρ) • (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => -truncCap ρ) T hT by
      rw [symMatFun_const]]
    unfold truncMat; rw [symMatFun_sub]
    exact symMatFun_posSemidef_of_nonneg _ hT fun j => by
      linarith [(abs_le.mp (abs_truncFun_le hρ0 hρ1 (hT.eigenvalues j))).1]
  have q1 := hhi.dotProduct_mulVec_nonneg v
  have q2 := hlo.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.one_mulVec, hv1, mul_one, hinner] at q1
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.one_mulVec, hv1, mul_one, hinner] at q2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem truncMat_lip {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    frobNorm (truncMat ρ X hX - truncMat ρ Y hY) ≤ frobNorm (X - Y) := by
  have h := frobNorm_symMatFun_sub_le (I := Set.univ) (L := 1) zero_le_one
    (fun x _ y _ => by simpa using truncFun_lip hρ0 hρ1 x y)
    hX hY (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  simpa [truncMat] using h

theorem truncMat_eq_self {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i : Fin N, |hT.eigenvalues i| ≤ ρ) :
    truncMat ρ T hT = T := by
  unfold truncMat
  calc symMatFun (truncFun ρ) T hT = symMatFun id T hT :=
        symMatFun_congr hT fun i => truncFun_eq_id hρ0.le hρ1 (hspec i)
    _ = T := symMatFun_id T hT

/-- `1`-variable function `t ↦ (√(1 - (truncFun ρ t)²))⁻¹` is globally Lipschitz. -/
theorem mFun_trunc_lip {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x y : ℝ) :
    |(Real.sqrt (1 - truncFun ρ x ^ 2))⁻¹ - (Real.sqrt (1 - truncFun ρ y ^ 2))⁻¹| ≤
      (1 - truncCap ρ ^ 2) ^ (-(3 : ℝ) / 2) * |x - y| := by
  set cap := truncCap ρ
  have hcap_lt : cap < 1 := truncCap_lt_one hρ1
  have hcap_pos : 0 < cap := truncCap_pos hρ0
  have h1c : 0 < 1 - cap ^ 2 := by nlinarith
  have hscal : ∀ u v : ℝ, |u| ≤ cap → |v| ≤ cap →
      |(Real.sqrt (1 - u ^ 2))⁻¹ - (Real.sqrt (1 - v ^ 2))⁻¹| ≤
        (1 - cap ^ 2) ^ (-(3 : ℝ) / 2) * |u - v| := fun u v hu hv => by
    have hd : ∀ t ∈ Set.Icc (-cap) cap,
        HasDerivWithinAt (fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹)
          (t * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) (Set.Icc (-cap) cap) t := fun t ht => by
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
        have := (hasDerivAt_pow 2 t).const_sub 1
        exact this.congr_deriv (by push_cast; ring)
      have h2 := (Real.hasDerivAt_sqrt ht2.ne').comp t h1
      have h3 := h2.inv (Real.sqrt_pos.mpr ht2).ne'
      refine (h3.congr_deriv ?_).hasDerivWithinAt
      have hrp : (1 - t ^ 2) ^ (-(3 : ℝ) / 2) = (Real.sqrt (1 - t ^ 2) * (1 - t ^ 2))⁻¹ := by
        rw [show -(3 : ℝ) / 2 = -((1 : ℝ) / 2 + 1) by norm_num, Real.rpow_neg ht2.le,
          Real.rpow_add ht2, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hrp]; dsimp only [Function.comp_def]; rw [Real.sq_sqrt ht2.le]
      field_simp [(Real.sqrt_pos.mpr ht2).ne', ht2.ne']
    have hbd : ∀ t ∈ Set.Icc (-cap) cap,
        ‖t * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)‖ ≤ (1 - cap ^ 2) ^ (-(3 : ℝ) / 2) := fun t ht => by
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hle : 1 - cap ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht2 _)]
      have h1 : |t| ≤ 1 := by linarith [abs_le.mpr ht]
      have h2 : (1 - t ^ 2) ^ (-(3 : ℝ) / 2) ≤ (1 - cap ^ 2) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos h1c hle (by norm_num)
      exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos ht2 _).le h1).trans h2
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
      (convex_Icc (-cap) cap) (abs_le.mp hv) (abs_le.mp hu)
    simpa [Real.norm_eq_abs] using hmv
  exact (hscal _ _ (abs_truncFun_le hρ0 hρ1 x) (abs_truncFun_le hρ0 hρ1 y)).trans
    (mul_le_mul_of_nonneg_left (truncFun_lip hρ0 hρ1 x y) (Real.rpow_nonneg h1c.le _))

/-- Evaluation of a polynomial on a real symmetric matrix commutes with orthogonal conjugation. -/
private lemma aeval_conj_diagonal {N : ℕ} (P : Polynomial ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (μ : Fin N → ℝ) :
    Polynomial.aeval (U * Matrix.diagonal μ * Uᵀ) P =
      U * Matrix.diagonal (fun i => Polynomial.eval (μ i) P) * Uᵀ := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Polynomial.eval_add]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ k : ℕ, (U * Matrix.diagonal μ * Uᵀ) ^ k =
        U * Matrix.diagonal (fun i => μ i ^ k) * Uᵀ := fun k => by
      induction k with
      | zero =>
        simp only [pow_zero]
        have : Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) = 1 := Matrix.diagonal_one
        rw [this, Matrix.mul_one, hUUt]
      | succ k ih =>
        rw [pow_succ, ih]
        calc (U * Matrix.diagonal (fun i => μ i ^ k) * Uᵀ) * (U * Matrix.diagonal μ * Uᵀ)
            = U * Matrix.diagonal (fun i => μ i ^ k) * (Uᵀ * U) * Matrix.diagonal μ * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => μ i ^ k) * Matrix.diagonal μ) * Uᵀ := by
                rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => μ i ^ (k + 1)) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                refine congrArg (fun M => U * M * Uᵀ) ?_
                ext i j; by_cases h : i = j <;> simp [h, pow_succ]
    rw [hpow n, Matrix.smul_mul, Matrix.one_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg (fun M => U * M * Uᵀ) ?_
    ext i j; by_cases h : i = j <;> simp [h]

/-- Functoriality `f(g(Z)) = (f ∘ g)(Z)` for real symmetric matrices via Lagrange interpolation. -/
theorem symMatFun_comp {N : ℕ} (f g : ℝ → ℝ) (Z : Matrix (Fin N) (Fin N) ℝ)
    (hZ : Z.IsHermitian) :
    symMatFun f (symMatFun g Z hZ) (symMatFun_isHermitian g Z hZ) =
      symMatFun (fun t => f (g t)) Z hZ := by
  set hS := symMatFun_isHermitian g Z hZ
  set S := symMatFun g Z hZ
  let vals : Finset ℝ := (Finset.univ.image hS.eigenvalues) ∪ (Finset.univ.image (fun i => g (hZ.eigenvalues i)))
  let P : Polynomial ℝ := Lagrange.interpolate vals id f
  have hP : ∀ x ∈ vals, Polynomial.eval x P = f x := fun x hx => by
    have := Lagrange.eval_interpolate_at_node f (s := vals) (v := id) (Set.injOn_id _) hx
    simpa [P] using this
  have h1 : symMatFun f S hS = Polynomial.aeval S P := by
    have hspec : S = (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal hS.eigenvalues * (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ :=
      (symMatFun_id S hS).symm
    have hUtU : (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *
        (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      Unitary.coe_star_mul_self hS.eigenvectorUnitary
    have hUUt : (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 :=
      Unitary.coe_mul_star_self hS.eigenvectorUnitary
    have hae := aeval_conj_diagonal P (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
      hUtU hUUt hS.eigenvalues
    rw [← hspec] at hae
    have hcongr : symMatFun f S hS =
        (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal (fun i => Polynomial.eval (hS.eigenvalues i) P) *
        (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
      unfold symMatFun
      refine congrArg (fun M => (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * M *
        (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ) ?_
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact (hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
      · simp [hij]
    exact hcongr.trans hae.symm
  have h2 : Polynomial.aeval S P = symMatFun (fun t => f (g t)) Z hZ := by
    have hUtU : (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *
        (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      Unitary.coe_star_mul_self hZ.eigenvectorUnitary
    have hUUt : (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 :=
      Unitary.coe_mul_star_self hZ.eigenvectorUnitary
    have hae := aeval_conj_diagonal P (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
      hUtU hUUt (fun i => g (hZ.eigenvalues i))
    refine hae.trans ?_
    refine congrArg (fun M => (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * M *
      (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ) ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      exact hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · simp [hij]
  exact h1.trans h2

theorem matM_trunc_lip {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    frobNorm (matM (truncMat ρ X hX) (truncMat_isHermitian ρ X hX) -
      matM (truncMat ρ Y hY) (truncMat_isHermitian ρ Y hY)) ≤
      (1 - truncCap ρ ^ 2) ^ (-(3 : ℝ) / 2) * frobNorm (X - Y) := by
  have heq : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian),
      matM (truncMat ρ Z hZ) (truncMat_isHermitian ρ Z hZ) =
      symMatFun (fun t => (Real.sqrt (1 - truncFun ρ t ^ 2))⁻¹) Z hZ := fun Z hZ =>
    symMatFun_comp (fun t => (Real.sqrt (1 - t ^ 2))⁻¹) (truncFun ρ) Z hZ
  rw [heq X hX, heq Y hY]
  exact frobNorm_symMatFun_sub_le (I := Set.univ)
    (Real.rpow_nonneg (by nlinarith [truncCap_lt_one hρ1, truncCap_pos hρ0]) _)
    (fun x _ y _ => mFun_trunc_lip hρ0 hρ1 x y)
    hX hY (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)

/-! ### 3. Trial triangularity inequality (`eq:trial`) -/

/-- For any lower triangular `B` and `AdmissibleSystem d Ω`, the triangularity quadratic form
satisfies `∑_i ∑_{j ≤ i} B_{ij}² (ℓ_i² - ℓ_j²) ≤ 0`, hence:
`∑_i (testEnergyBilin v_i v_i + ℓ_i² ∫ v_i² - ∫ v_i²) ≤ 0`, where `v_i = ∑_j B_{ij} u_j`. -/
theorem trial_triangularity_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (sys : AdmissibleSystem d Ω) (B : Matrix (Fin sys.N) (Fin sys.N) ℝ)
    (hB : IsLowerTri B) :
    ∑ i : Fin sys.N,
      ((∑ j : Fin sys.N, ∑ k : Fin sys.N, B i j * B i k * testEnergyBilin (sys.u j) (sys.u k)) +
       sys.ℓ i ^ 2 * (∑ j : Fin sys.N, B i j ^ 2) -
       ∑ j : Fin sys.N, B i j ^ 2) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => ?_
  have hpsd := sys.energy_le.dotProduct_mulVec_nonneg (fun j => B i j)
  rw [Matrix.sub_mulVec, dotProduct_sub] at hpsd
  have h1 : star (fun j => B i j) ⬝ᵥ
      (Matrix.diagonal (fun j => 1 - sys.ℓ j ^ 2)).mulVec (fun j => B i j) =
      ∑ j : Fin sys.N, B i j ^ 2 * (1 - sys.ℓ j ^ 2) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : star (fun j => B i j) ⬝ᵥ
      (Matrix.of (fun j k => testEnergyBilin (sys.u j) (sys.u k))).mulVec (fun j => B i j) =
      ∑ j : Fin sys.N, ∑ k : Fin sys.N, B i j * B i k * testEnergyBilin (sys.u j) (sys.u k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2] at hpsd
  have h3 : ∑ j : Fin sys.N, B i j ^ 2 * (sys.ℓ i ^ 2 - sys.ℓ j ^ 2) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hji : j ≤ i
    · have hle : sys.ℓ i ≤ sys.ℓ j := sys.ℓ_anti hji
      have hsq : sys.ℓ i ^ 2 ≤ sys.ℓ j ^ 2 :=
        pow_le_pow_left₀ (sys.ℓ_pos i).le hle 2
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    · push Not at hji
      rw [hB i j hji]; simp
  have heq : (∑ j : Fin sys.N, B i j ^ 2 * (1 - sys.ℓ j ^ 2)) +
      sys.ℓ i ^ 2 * (∑ j : Fin sys.N, B i j ^ 2) - ∑ j : Fin sys.N, B i j ^ 2 =
      ∑ j : Fin sys.N, B i j ^ 2 * (sys.ℓ i ^ 2 - sys.ℓ j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

end DirichletHalfOrder
