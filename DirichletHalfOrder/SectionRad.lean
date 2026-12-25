module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DirichletHalfOrder.SectionMidpoint

/-!
# Radial midpoint positivity and `Fint` lower bound (`lem:midpoint`, `prop:section`)

This module finishes the harmonic-analysis side of `prop:section`:
* `householderEquiv`: explicit 10-line Householder reflection `LinearIsometryEquiv` sending
  `e_{m-1}` to any unit vector `u ∈ ℝ^m`.
* `gBall m ξ = max (1 - ‖ξ‖²) 0`, `psiRad m u`, `phiRad m u`.
* `gBall_autocorr_eq`: `∫ gBall m ξ * gBall m (ξ + δ) = (16 / 15) * psiRad m (‖δ‖ / 2)`.
* `gBall_autocorr_fourier`: `((2π)^m)⁻¹ ∫ ‖fourierBar (gBall m) z‖² cos(z·δ) = (16 / 15) * psiRad m (‖δ‖ / 2)`.
* `phi_rad_eq_psi_rad_mix`: `phiRad m u = (4 / 5) (psiRad m u + m ∫_0^1 s³ psiRad m (u / s) ds)`.
* `indicator_psiRad_Esigma_nonneg`, `indicator_phiRad_Esigma_nonneg`, `indicator_Wfun_nonneg`.
* `indicator_Fint_ge_sectionRem`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Topology InnerProductSpace

namespace DirichletHalfOrder

/-! ### 1. Householder reflection and `ℝ^m ≃ ℝ^{m-1} × ℝ` splitting -/

/-- Householder reflection sending unit vector `e` to unit vector `u` in `ℝ^m`. -/
noncomputable def householderEquiv {m : ℕ} (e u : EuclideanSpace ℝ (Fin m))
    (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  if h : u = e then LinearIsometryEquiv.refl ℝ _
  else
    let v : EuclideanSpace ℝ (Fin m) := u - e
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let f (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
      x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v
    have hinv : ∀ x, f (f x) = x := fun x => by
      dsimp only [f]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (inner ℝ v x - 2 * inner ℝ v x / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ v x / ‖v‖ ^ 2) := by
        field_simp [hv_sq.ne']; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      dsimp only [f]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm x v]
      field_simp [hv_sq.ne']; ring
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' := fun x y => by
        dsimp only [f]; rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x => by
        dsimp only [f]
        have hc : 2 * inner ℝ v (c • x) / ‖v‖ ^ 2 = c * (2 * inner ℝ v x / ‖v‖ ^ 2) := by
          rw [inner_smul_right]; ring
        rw [RingHom.id_apply, hc, mul_smul]
        exact (smul_sub c x _).symm
      norm_map' := hnorm }

theorem householderEquiv_apply {m : ℕ} (e u : EuclideanSpace ℝ (Fin m))
    (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    householderEquiv e u he hu e = u := by
  unfold householderEquiv
  by_cases h : u = e
  · subst h; simp
  · rw [dite_eq_right h]; dsimp only
    have hv_sq : ‖u - e‖ ^ 2 = 2 - 2 * inner ℝ u e := by
      rw [norm_sub_sq_real, hu, he]; ring
    have hv_ne : ‖u - e‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))).ne'
    have hdot : 2 * inner ℝ (u - e) e = -(‖u - e‖ ^ 2) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, hv_sq]; ring
    change e - (2 * inner ℝ (u - e) e / ‖u - e‖ ^ 2) • (u - e) = u
    rw [hdot, neg_div, div_self hv_ne, neg_one_smul, sub_neg_eq_add]; abel

/-- Measure-preserving splitting `EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ EuclideanSpace ℝ (Fin k) × ℝ`. -/
noncomputable def euclSnocEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin k) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
  ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))))

theorem euclSnocEquiv_apply {k : ℕ} (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    euclSnocEquiv k p = WithLp.toLp 2 (Fin.snoc (fun i : Fin k => p.1 i) p.2) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [euclSnocEquiv, MeasurableEquiv.piFinSuccAbove]; rfl
  · simp [euclSnocEquiv, MeasurableEquiv.piFinSuccAbove]; rfl

theorem euclSnocEquiv_norm_sq {k : ℕ} (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    ‖euclSnocEquiv k p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [euclSnocEquiv_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_castSucc]
  simp [Fin.snoc_last, Fin.snoc_castSucc, Real.norm_eq_abs, sq_abs]

theorem euclSnocEquiv_measurePreserving (k : ℕ) :
    MeasurePreserving (euclSnocEquiv k) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  have h2 : MeasurePreserving (MeasurableEquiv.prodComm (α := Fin k → ℝ) (β := ℝ))
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have h3 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (ι := Fin (k + 1))
  exact h4.comp (h3.comp (h2.comp (h1.prod (MeasurePreserving.id volume))))

/-! ### 2. `gBall`, `psiRad`, `phiRad`, and autocorrelation identity -/

/-- Compactly supported parabola `g_m(ξ) = (1 - ‖ξ‖²)_+` on `ℝ^m`. -/
noncomputable def gBall (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ := max (1 - ‖ξ‖ ^ 2) 0

theorem gBall_nonneg (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : 0 ≤ gBall m ξ := le_max_right _ _

theorem gBall_le_one (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : gBall m ξ ≤ 1 :=
  max_le (sub_le_self 1 (sq_nonneg _)) zero_le_one

theorem gBall_continuous (m : ℕ) : Continuous (gBall m) :=
  (continuous_const.sub (continuous_norm.pow 2)).max continuous_const

theorem gBall_hasCompactSupport (m : ℕ) : HasCompactSupport (gBall m) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) fun ξ hξ => ?_
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith
  exact hξ (max_eq_right this)

theorem gBall_integrable (m : ℕ) : Integrable (gBall m) volume :=
  (gBall_continuous m).integrable_of_hasCompactSupport (gBall_hasCompactSupport m)

theorem gBall_memLp_two (m : ℕ) : MemLp (gBall m) 2 volume :=
  (gBall_continuous m).memLp_of_hasCompactSupport (gBall_hasCompactSupport m)

/-- Radial slice integral `Ψ_m(u) = ∫_{‖y‖ < 1} √(1 - ‖y‖²)⁵ * ψ(u / √(1 - ‖y‖²)) dy`. -/
noncomputable def psiRad (m : ℕ) (u : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
    Real.sqrt (1 - ‖y‖ ^ 2) ^ 5 * psiFun (u / Real.sqrt (1 - ‖y‖ ^ 2))

/-- Radial slice integral `Φ_m(u) = ∫_{‖y‖ < 1} √(1 - ‖y‖²)³ * φ(u / √(1 - ‖y‖²)) dy`. -/
noncomputable def phiRad (m : ℕ) (u : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
    Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * phiFunR (u / Real.sqrt (1 - ‖y‖ ^ 2))

theorem psiRad_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ psiRad m u :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 5)
      (psiFun_nonneg (div_nonneg hu (Real.sqrt_nonneg _)))

theorem phiRad_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phiRad m u :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)
      (phiFun_nonneg _ (div_nonneg hu (Real.sqrt_nonneg _)))

/-- Global `m`-dimensional autocorrelation identity (`lem:midpoint`):
`∫_{ℝ^m} g_m(ξ) g_m(ξ + δ) dξ = (16 / 15) * Ψ_m(‖δ‖ / 2)`. -/
theorem gBall_autocorr_eq {m : ℕ} (hm : 1 ≤ m) (δ : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ : EuclideanSpace ℝ (Fin m), gBall m ξ * gBall m (ξ + δ) =
      (16 / 15 : ℝ) * psiRad m (‖δ‖ / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  -- Rotate so `δ` points along `e_last`.
  let elast : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (Fin.last k) 1
  have hel : ‖elast‖ = 1 := by simp [elast]
  let u : EuclideanSpace ℝ (Fin (k + 1)) :=
    if ‖δ‖ = 0 then elast else (‖δ‖)⁻¹ • δ
  have hu : ‖u‖ = 1 := by
    unfold u; split_ifs with h0
    · exact hel
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
  have hδ_eq : δ = ‖δ‖ • u := by
    unfold u; split_ifs with h0
    · rw [h0, zero_smul]; exact norm_eq_zero.mp h0
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  let U := householderEquiv elast u hel hu
  have hrot : ∫ ξ : EuclideanSpace ℝ (Fin (k + 1)), gBall (k + 1) ξ * gBall (k + 1) (ξ + δ) =
      ∫ ξ : EuclideanSpace ℝ (Fin (k + 1)),
        gBall (k + 1) ξ * gBall (k + 1) (ξ + ‖δ‖ • elast) := by
    have hmp : MeasurePreserving U volume volume := U.measurePreserving
    rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun ξ => gBall (k + 1) ξ * gBall (k + 1) (ξ + δ))]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hUe : U (ξ + ‖δ‖ • elast) = U ξ + δ := by
      rw [map_add, map_smul, householderEquiv_apply, ← hδ_eq]
    rw [← hUe, gBall, gBall, gBall, gBall, U.norm_map, U.norm_map]
  rw [hrot]
  -- Split `ℝ^{k+1} ≃ ℝ^k × ℝ` via `euclSnocEquiv`.
  have hmp := euclSnocEquiv_measurePreserving k
  rw [← hmp.integral_comp' (g := fun ξ => gBall (k + 1) ξ * gBall (k + 1) (ξ + ‖δ‖ • elast))]
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin k) × ℝ =>
      gBall (k + 1) (euclSnocEquiv k p) * gBall (k + 1) (euclSnocEquiv k p + ‖δ‖ • elast))
      (volume.prod volume) := by
    have h1 : Integrable (fun ξ => gBall (k + 1) ξ * gBall (k + 1) (ξ + ‖δ‖ • elast)) volume :=
      (gBall_integrable (k + 1)).mono'
        (((gBall_continuous _).mul ((gBall_continuous _).comp (continuous_id.add continuous_const))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (gBall_nonneg _ _) (gBall_nonneg _ _))]
          exact mul_le_of_le_one_right (gBall_nonneg _ _) (gBall_le_one _ _))
    exact hmp.integrable_comp_of_integrable h1
  rw [MeasureTheory.integral_prod _ hint_prod]
  -- Evaluate the inner 1D integral via `RemainderFull.psiFun_abs_eq_conv`.
  have hinner : ∀ y : EuclideanSpace ℝ (Fin k),
      ∫ t : ℝ, gBall (k + 1) (euclSnocEquiv k (y, t)) *
        gBall (k + 1) (euclSnocEquiv k (y, t) + ‖δ‖ • elast) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1).indicator (fun y =>
        (16 / 15 : ℝ) * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 5 * psiFun (‖δ‖ / 2 / Real.sqrt (1 - ‖y‖ ^ 2)))) y := by
    intro y
    have hsum_eq : ∀ t : ℝ, euclSnocEquiv k (y, t) + ‖δ‖ • elast = euclSnocEquiv k (y, t + ‖δ‖) := by
      intro t; rw [euclSnocEquiv_apply, euclSnocEquiv_apply]; ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [elast, Fin.snoc_last]
      · simp [elast, Fin.snoc_castSucc, Fin.castSucc_ne_last i]
    simp_rw [hsum_eq, gBall, euclSnocEquiv_norm_sq]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1
    · rw [Set.indicator_of_mem hy]
      have hyn : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      set r : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
      have hr_sq : r ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
      -- Change variable `t = r * z - ‖δ‖ / 2`.
      have hshift : ∫ t : ℝ, max (1 - (‖y‖ ^ 2 + t ^ 2)) 0 * max (1 - (‖y‖ ^ 2 + (t + ‖δ‖) ^ 2)) 0 =
          ∫ t : ℝ, max (r ^ 2 - (t - ‖δ‖ / 2) ^ 2) 0 * max (r ^ 2 - (t + ‖δ‖ / 2) ^ 2) 0 := by
        have hc := MeasureTheory.integral_sub_right_eq_self
          (μ := (volume : Measure ℝ))
          (fun t : ℝ => max (1 - (‖y‖ ^ 2 + t ^ 2)) 0 * max (1 - (‖y‖ ^ 2 + (t + ‖δ‖) ^ 2)) 0)
          (‖δ‖ / 2)
        rw [← hc]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only; rw [hr_sq]; congr 2 <;> ring
      rw [hshift]
      have hscale := Measure.integral_comp_mul_left
        (fun t : ℝ => max (r ^ 2 - (t - ‖δ‖ / 2) ^ 2) 0 * max (r ^ 2 - (t + ‖δ‖ / 2) ^ 2) 0) r
      rw [abs_of_pos (inv_pos.mpr hr_pos), smul_eq_mul] at hscale
      have hr_eq : ∫ t : ℝ, max (r ^ 2 - (t - ‖δ‖ / 2) ^ 2) 0 * max (r ^ 2 - (t + ‖δ‖ / 2) ^ 2) 0 =
          r * ∫ z : ℝ, max (r ^ 2 - (r * z - ‖δ‖ / 2) ^ 2) 0 *
            max (r ^ 2 - (r * z + ‖δ‖ / 2) ^ 2) 0 := by
        rw [hscale, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      rw [hr_eq]
      have hfac : ∀ z : ℝ,
          max (r ^ 2 - (r * z - ‖δ‖ / 2) ^ 2) 0 * max (r ^ 2 - (r * z + ‖δ‖ / 2) ^ 2) 0 =
          r ^ 4 * (g1D (z - ‖δ‖ / 2 / r) * g1D (z + ‖δ‖ / 2 / r)) := fun z => by
        have hm : ∀ w : ℝ, max (r ^ 2 - (r * w) ^ 2) 0 = r ^ 2 * g1D w := fun w => by
          unfold g1D
          rw [show r ^ 2 - (r * w) ^ 2 = r ^ 2 * (1 - w ^ 2) by ring,
            ← mul_zero (r ^ 2), ← mul_max_of_nonneg (1 - w ^ 2) 0 (sq_nonneg r)]
          simp only [mul_zero]
        have h1 : r * z - ‖δ‖ / 2 = r * (z - ‖δ‖ / 2 / r) := by field_simp [hr_pos.ne']
        have h2 : r * z + ‖δ‖ / 2 = r * (z + ‖δ‖ / 2 / r) := by field_simp [hr_pos.ne']
        rw [h1, h2, hm, hm]; ring
      simp_rw [hfac, integral_const_mul]
      rw [psiFun_abs_eq_conv, abs_of_nonneg (div_nonneg (by positivity) hr_pos.le)]
      ring
    · rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
      have hy1 : 1 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      have hz : ∀ t : ℝ, max (1 - (‖y‖ ^ 2 + t ^ 2)) 0 * max (1 - (‖y‖ ^ 2 + (t + ‖δ‖) ^ 2)) 0 = 0 :=
        fun t => by rw [max_eq_right (by nlinarith [sq_nonneg t]), zero_mul]
      simp_rw [hz]; exact integral_zero ℝ ℝ
  simp_rw [hinner]
  rw [integral_indicator Metric.isOpen_ball.measurableSet]
  change ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
      (16 / 15 : ℝ) * (Real.sqrt (1 - ‖y‖ ^ 2) ^ 5 * psiFun (‖δ‖ / 2 / Real.sqrt (1 - ‖y‖ ^ 2))) = _
  rw [integral_const_mul]; rfl

/-- Fourier representation of `psiRad` with nonnegative kernel `‖fourierBar (gBall m) z‖²`! -/
theorem gBall_autocorr_fourier {m : ℕ} (hm : 1 ≤ m) (δ : EuclideanSpace ℝ (Fin m)) :
    ((2 * Real.pi) ^ m)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin m),
      ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2 * Real.cos (inner ℝ z δ) =
    (16 / 15 : ℝ) * psiRad m (‖δ‖ / 2) := by
  let g (ξ : EuclideanSpace ℝ (Fin m)) : ℂ :=
    (gBall m (ξ + δ) : ℂ) - (gBall m ξ : ℂ)
  have h1 : Integrable (fun ξ => (gBall m ξ : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (gBall_integrable m)
  have hm2 : MemLp (fun ξ => (gBall m ξ : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (gBall_memLp_two m)
  have hg1 : Integrable g volume := (h1.comp_add_right δ).sub h1
  have hg2 : MemLp g 2 volume :=
    (hm2.comp_measurePreserving (measurePreserving_add_right volume δ)).sub hm2
  have hft : ∀ z : EuclideanSpace ℝ (Fin m),
      fourierBar g z = (Complex.exp (Complex.I * (inner ℝ z δ : ℂ)) - 1) *
        fourierBar (fun ξ => (gBall m ξ : ℂ)) z := fun z => by
    unfold fourierBar
    have hs : ∫ ξ, Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * (gBall m (ξ + δ) : ℂ) =
        Complex.exp (Complex.I * (inner ℝ z δ : ℂ)) *
        ∫ ξ, Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * (gBall m ξ : ℂ) := by
      have hc := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (fun ξ => Complex.exp (-Complex.I * (inner ℝ z (ξ - δ) : ℂ)) * (gBall m ξ : ℂ)) δ
      simp only [add_sub_cancel_right] at hc
      rw [hc, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [inner_sub_right]; push_cast
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hi1 : Integrable (fun ξ =>
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * (gBall m (ξ + δ) : ℂ)) volume :=
      (h1.comp_add_right δ).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          (h1.comp_add_right δ).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    have hi2 : Integrable (fun ξ =>
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * (gBall m ξ : ℂ)) volume :=
      h1.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          h1.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    rw [show (fun ξ => Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * g ξ) =
      fun ξ => Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * (gBall m (ξ + δ) : ℂ) -
        Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * (gBall m ξ : ℂ) by ext ξ; simp [g, mul_sub],
      integral_sub hi1 hi2, hs, sub_mul, one_mul]
  have hnorm_e : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
    intro θ
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hpl_δ := plancherel_fourierBar hg1 hg2
  have hpl_0 := plancherel_fourierBar h1 hm2
  have hsq_g : Integrable (fun ξ => gBall m ξ ^ 2) volume := (gBall_memLp_two m).integrable_sq
  have hsq_sh : Integrable (fun ξ => gBall m (ξ + δ) ^ 2) volume := hsq_g.comp_add_right δ
  have hmul_i : Integrable (fun ξ => gBall m ξ * gBall m (ξ + δ)) volume :=
    (gBall_integrable m).mono'
      (((gBall_continuous m).mul ((gBall_continuous m).comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (gBall_nonneg _ _) (gBall_nonneg _ _))]
        exact mul_le_of_le_one_right (gBall_nonneg _ _) (gBall_le_one _ _))
  have hlhs_δ : ∫ ξ : EuclideanSpace ℝ (Fin m), ‖g ξ‖ ^ 2 =
      2 * (∫ ξ, gBall m ξ ^ 2) - 2 * (∫ ξ, gBall m ξ * gBall m (ξ + δ)) := by
    have heq : (fun ξ => ‖g ξ‖ ^ 2) =
        fun ξ => (gBall m (ξ + δ) ^ 2 + gBall m ξ ^ 2) - 2 * (gBall m ξ * gBall m (ξ + δ)) := by
      ext ξ; simp only [g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hsum_i : Integrable (fun ξ => gBall m (ξ + δ) ^ 2 + gBall m ξ ^ 2) volume :=
      (hsq_sh.add hsq_g).congr (Eventually.of_forall fun _ => rfl)
    rw [heq, integral_sub hsum_i (hmul_i.const_mul 2),
      integral_add hsq_sh hsq_g, integral_const_mul,
      MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (fun ξ => gBall m ξ ^ 2) δ]
    ring
  have hlhs_0 : ∫ ξ : EuclideanSpace ℝ (Fin m), ‖(gBall m ξ : ℂ)‖ ^ 2 = ∫ ξ, gBall m ξ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hF_sq : Integrable (fun z => ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2) volume := by
    have hft0 := fourierL2_ae_eq_fourierIntegral h1 hm2
    have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hm2.toLp _))
    exact ((hL2.ae_eq hft0).integrable_norm_pow two_ne_zero).comp_smul
      (by positivity : (2 * Real.pi)⁻¹ ≠ 0) |>.congr (Eventually.of_forall fun z => by
        dsimp only; rw [fourierBar_eq_fourierIntegral])
  have hF_cos : Integrable (fun z => ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2 *
      Real.cos (inner ℝ z δ)) volume :=
    hF_sq.mono'
      (hF_sq.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
  have hrhs_δ : ∫ z, ‖fourierBar g z‖ ^ 2 =
      2 * (∫ z, ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2) -
      2 * (∫ z, ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2 * Real.cos (inner ℝ z δ)) := by
    rw [show (fun z => ‖fourierBar g z‖ ^ 2) = fun z =>
      2 * ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2 -
      2 * (‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2 * Real.cos (inner ℝ z δ)) by
        ext z; rw [hft z, norm_mul, mul_pow, hnorm_e]; ring,
      integral_sub (hF_sq.const_mul 2) (hF_cos.const_mul 2),
      integral_const_mul, integral_const_mul]
  rw [hlhs_δ, hrhs_δ] at hpl_δ
  rw [hlhs_0] at hpl_0
  have hauto := gBall_autocorr_eq hm δ
  linarith

/-! ### 3. `Esigma` positivity for `psiRad`, `phiRad`, and `Wfun` -/

/-- `gBall` Fourier transform squared is integrable on `ℝ^m`. -/
theorem fourierBar_gBall_sq_integrable (m : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) =>
      ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2) volume := by
  have h1 : Integrable (fun ξ => (gBall m ξ : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (gBall_integrable m)
  have hm2 : MemLp (fun ξ => (gBall m ξ : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (gBall_memLp_two m)
  have hft0 := fourierL2_ae_eq_fourierIntegral h1 hm2
  have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hm2.toLp _))
  exact ((hL2.ae_eq hft0).integrable_norm_pow two_ne_zero).comp_smul
    (by positivity : (2 * Real.pi)⁻¹ ≠ 0) |>.congr (Eventually.of_forall fun z => by
      dsimp only; rw [fourierBar_eq_fourierIntegral])

/-- For every `c > 0`, `∫ ‖chiHat D δ‖² (Ψ_m(0) + Ψ_m(c ‖δ‖) - 2 Esigma (Ψ_m(s c ‖δ‖))) ≥ 0`. -/
theorem indicator_psiRad_Esigma_nonneg {m : ℕ} (hm : 1 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {c : ℝ} (hc : 0 < c) :
    0 ≤ ∫ δ : EuclideanSpace ℝ (Fin m),
      ‖chiHat D δ‖ ^ 2 * (psiRad m 0 + psiRad m (c * ‖δ‖) -
        2 * Esigma (fun s => psiRad m (s * c * ‖δ‖))) := by
  let K (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
    (15 / 16 : ℝ) * ((2 * Real.pi) ^ m)⁻¹ * ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2
  have hK_nn : ∀ z, 0 ≤ K z := fun z => by unfold K; positivity [Real.pi_pos]
  have hK_int : Integrable K volume := (fourierBar_gBall_sq_integrable m).const_mul _
  have hrep : ∀ (t : ℝ) (δ : EuclideanSpace ℝ (Fin m)), 0 ≤ t →
      psiRad m (t * c * ‖δ‖) = ∫ z : EuclideanSpace ℝ (Fin m),
        K z * Real.cos (t * inner ℝ ((2 * c) • z) δ) := fun t δ ht => by
    have h := gBall_autocorr_fourier hm ((2 * t * c) • δ)
    have hnorm : ‖(2 * t * c) • δ‖ / 2 = t * c * ‖δ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    rw [hnorm] at h
    have heq : psiRad m (t * c * ‖δ‖) = (15 / 16 : ℝ) * (((2 * Real.pi) ^ m)⁻¹ *
        ∫ z, ‖fourierBar (fun ξ => (gBall m ξ : ℂ)) z‖ ^ 2 *
          Real.cos (inner ℝ z ((2 * t * c) • δ))) := by linarith
    rw [heq, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [K]; rw [inner_smul_right, inner_smul_left]; simp only [RCLike.conj_to_real]; ring_nf
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      K p.1 * (‖chiHat D p.2‖ ^ 2 * (1 + Real.cos (inner ℝ ((2 * c) • p.1) p.2) -
        2 * Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • p.1) p.2)))))
      (volume.prod volume) := by
    refine ((hK_int).mul_prod ((chiHat_norm_sq_integrable hD hD_fin).mul_const 4)).mono' ?_ ?_
    · have hsm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • p.1) p.2)) :=
        (Measurable.stronglyMeasurable (by fun_prop :
          Measurable fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × ℝ =>
            Real.cos (q.2 * inner ℝ ((2 * c) • q.1.1) q.1.2))).integral_prod_right
      exact (hK_int.aestronglyMeasurable.comp_fst.mul
        ((((chiHat_continuous hD hD_fin).norm.pow 2).comp continuous_snd).aestronglyMeasurable.mul
          (((stronglyMeasurable_const.add (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            Real.cos (inner ℝ ((2 * c) • p.1) p.2)).stronglyMeasurable).sub
            (stronglyMeasurable_const.mul ((stronglyMeasurable_const.mul (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
              Real.cos ((1 / 2 : ℝ) * inner ℝ ((2 * c) • p.1) p.2)).stronglyMeasurable).add
              (stronglyMeasurable_const.mul hsm)))).aestronglyMeasurable)))
    · refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p.1), abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hc1 := Real.abs_cos_le_one (inner ℝ ((2 * c) • p.1) p.2)
      have hc2 := Real.abs_cos_le_one ((1 / 2 : ℝ) * inner ℝ ((2 * c) • p.1) p.2)
      have hi : |∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • p.1) p.2)| ≤ 1 := by
        calc |∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • p.1) p.2)|
            ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |Real.cos (s * inner ℝ ((2 * c) • p.1) p.2)| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
                  (fun s : ℝ => Real.cos (s * inner ℝ ((2 * c) • p.1) p.2))
          _ ≤ ∫ _s in Set.Ioo (0 : ℝ) 1, (1 : ℝ) :=
              setIntegral_mono_on
                ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs.continuousOn.integrableOn_Icc.mono_set
                  Set.Ioo_subset_Icc_self)
                (integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := by simp))
                measurableSet_Ioo fun _ _ => Real.abs_cos_le_one _
          _ = 1 := by simp [Measure.real_def, Real.volume_Ioo]
      have hb0_0 : 0 ≤ b0C := by unfold b0C; norm_num
      have hb0_1 : 0 ≤ 1 - b0C := by unfold b0C; norm_num
      have hEs : |Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • p.1) p.2))| ≤ 1 := by
        unfold Esigma; rw [abs_le] at hc2 hi ⊢
        constructor <;> nlinarith
      have hb : |1 + Real.cos (inner ℝ ((2 * c) • p.1) p.2) -
          2 * Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • p.1) p.2))| ≤ 4 := by
        rw [abs_le] at hc1 hEs ⊢; exact ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (hK_nn p.1)
  have hnn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin m), K z *
      ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 *
        (1 + Real.cos (inner ℝ ((2 * c) • z) δ) -
          2 * Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • z) δ))) :=
    integral_nonneg fun z => mul_nonneg (hK_nn z) (indicator_Esigma_nonneg hD hD_fin ((2 * c) • z))
  have hsw : ∫ z, K z * ∫ δ, ‖chiHat D δ‖ ^ 2 *
        (1 + Real.cos (inner ℝ ((2 * c) • z) δ) -
          2 * Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • z) δ))) =
      ∫ δ, ‖chiHat D δ‖ ^ 2 * (psiRad m 0 + psiRad m (c * ‖δ‖) -
        2 * Esigma (fun s => psiRad m (s * c * ‖δ‖))) := by
    simp_rw [← integral_const_mul (K _)]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
    dsimp only
    rw [show (fun z => K z * (‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ ((2 * c) • z) δ) -
          2 * Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • z) δ))))) =
        fun z => ‖chiHat D δ‖ ^ 2 * (K z * (1 + Real.cos (inner ℝ ((2 * c) • z) δ) -
          2 * Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • z) δ)))) by ext z; ring,
      integral_const_mul]
    congr 1
    have hKc : ∀ t : ℝ, Integrable (fun z => K z * Real.cos (t * inner ℝ ((2 * c) • z) δ)) volume :=
      fun t => hK_int.mono'
        (hK_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun z => Real.cos (t * inner ℝ ((2 * c) • z) δ)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z)]
          exact mul_le_of_le_one_right (hK_nn z) (Real.abs_cos_le_one _))
    have h0 := hrep 0 δ le_rfl; simp only [zero_mul, Real.cos_zero, mul_one] at h0
    have h1 := hrep 1 δ zero_le_one; simp only [one_mul] at h1
    have hh := hrep (1 / 2) δ (by norm_num)
    have havg : ∫ s in Set.Ioo (0 : ℝ) 1, psiRad m (s * c * ‖δ‖) =
        ∫ z, K z * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • z) δ) := by
      have hpi_s : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
          K q.2 * Real.cos (q.1 * inner ℝ ((2 * c) • q.2) δ))
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
        refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mul_prod hK_int).mono'
          ((hK_int.aestronglyMeasurable.comp_snd).mul
            (by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
              Real.cos (q.1 * inner ℝ ((2 * c) • q.2) δ)).aestronglyMeasurable)
          (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q.2), one_mul]
            exact mul_le_of_le_one_right (hK_nn q.2) (Real.abs_cos_le_one _))
      calc ∫ s in Set.Ioo (0 : ℝ) 1, psiRad m (s * c * ‖δ‖)
          = ∫ s in Set.Ioo (0 : ℝ) 1, ∫ z, K z * Real.cos (s * inner ℝ ((2 * c) • z) δ) :=
            setIntegral_congr_fun measurableSet_Ioo fun s hs => hrep s δ hs.1.le
        _ = ∫ z, ∫ s in Set.Ioo (0 : ℝ) 1, K z * Real.cos (s * inner ℝ ((2 * c) • z) δ) :=
            MeasureTheory.integral_integral_swap hpi_s
        _ = ∫ z, K z * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • z) δ) :=
            integral_congr_ae (Eventually.of_forall fun z => integral_const_mul _ _)
    have hKavg_int : Integrable (fun z => K z * ∫ s in Set.Ioo (0 : ℝ) 1,
        Real.cos (s * inner ℝ ((2 * c) • z) δ)) volume :=
      hK_int.mono'
        (hK_int.aestronglyMeasurable.mul
          (Measurable.stronglyMeasurable (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
            Real.cos (p.2 * inner ℝ ((2 * c) • p.1) δ))).integral_prod_right.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z)]
          have hi : |∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • z) δ)| ≤ 1 := by
            calc |∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • z) δ)|
                ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |Real.cos (s * inner ℝ ((2 * c) • z) δ)| := by
                  simpa [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
                      (fun s : ℝ => Real.cos (s * inner ℝ ((2 * c) • z) δ))
              _ ≤ ∫ _s in Set.Ioo (0 : ℝ) 1, (1 : ℝ) :=
                  setIntegral_mono_on
                    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs.continuousOn.integrableOn_Icc.mono_set
                      Set.Ioo_subset_Icc_self)
                    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := by simp))
                    measurableSet_Ioo fun _ _ => Real.abs_cos_le_one _
              _ = 1 := by simp [Measure.real_def, Real.volume_Ioo]
          exact mul_le_of_le_one_right (hK_nn z) hi)
    have hK_half := hKc (1 / 2)
    have hK_one : Integrable (fun z => K z * Real.cos (inner ℝ ((2 * c) • z) δ)) volume :=
      (hKc 1).congr (Eventually.of_forall fun z => by dsimp only; simp)
    have h12 : Integrable (fun z => K z + K z * Real.cos (inner ℝ ((2 * c) • z) δ)) volume :=
      (hK_int.add hK_one).congr (Eventually.of_forall fun _ => rfl)
    have h34 : Integrable (fun z =>
        2 * (1 - b0C) * (K z * Real.cos ((1 / 2 : ℝ) * inner ℝ ((2 * c) • z) δ)) +
        2 * b0C * (K z * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • z) δ))) volume :=
      ((hK_half.const_mul (2 * (1 - b0C))).add (hKavg_int.const_mul (2 * b0C))).congr
        (Eventually.of_forall fun _ => rfl)
    rw [show (fun z => K z * (1 + Real.cos (inner ℝ ((2 * c) • z) δ) -
          2 * Esigma (fun s => Real.cos (s * inner ℝ ((2 * c) • z) δ)))) =
        fun z => (K z + K z * Real.cos (inner ℝ ((2 * c) • z) δ)) -
          (2 * (1 - b0C) * (K z * Real.cos ((1 / 2 : ℝ) * inner ℝ ((2 * c) • z) δ)) +
           2 * b0C * (K z * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • z) δ))) by
          ext z; unfold Esigma; ring,
      integral_sub h12 h34,
      integral_add hK_int hK_one,
      integral_add (hK_half.const_mul (2 * (1 - b0C))) (hKavg_int.const_mul (2 * b0C)),
      show ∫ a, (2 * (1 - b0C)) * (K a * Real.cos ((1 / 2 : ℝ) * inner ℝ ((2 * c) • a) δ)) =
        (2 * (1 - b0C)) * ∫ a, K a * Real.cos ((1 / 2 : ℝ) * inner ℝ ((2 * c) • a) δ) from
        integral_const_mul _ _,
      show ∫ a, (2 * b0C) * (K a * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • a) δ)) =
        (2 * b0C) * ∫ a, K a * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ ((2 * c) • a) δ) from
        integral_const_mul _ _,
      ← h0, ← h1, ← hh, ← havg]
    unfold Esigma; ring
  rwa [← hsw]

end DirichletHalfOrder
