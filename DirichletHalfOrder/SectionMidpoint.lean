module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DirichletHalfOrder.SectionDefs
public import DirichletHalfOrder.RemainderFull
public import DirichletHalfOrder.ScalarSplitProofs
public import DirichletHalfOrder.ScalarLineProofs

/-!
# Section midpoint positivity and strict remainder positivity (`prop:section`, `eq:leak`)

This module proves:
* `fourierL2_ae_eq_fourierIntegral`: on `L¹ ∩ L²(ℝ^m; ℂ)`, the `L²` Fourier transform
  `Lp.fourierTransformₗᵢ` agrees a.e. with `Real.fourierIntegral` (`𝓕`).
* `plancherel_fourierBar`: `((2π)^m)⁻¹ * ∫ ‖fourierBar g ξ‖² dξ = ∫ ‖g y‖² dy`.
* `chiHat_norm_sq_integrable`: `‖chiHat D δ‖² ∈ L¹(ℝ^m)`.
* `sectionRem_pos`: `0 < volume D < ⊤ → 0 < sectionRem m D` (`eq:leak`).
* `indicator_diff_fourier`: `½ ∫ |1_D(y+z) - 1_D(y)|² dy = ((2π)^m)⁻¹ ∫ ‖chiHat D δ‖² (1 - cos(z·δ)) dδ`.
* `indicator_Esigma_nonneg`: `0 ≤ ∫ ‖chiHat D δ‖² (1 + cos(z·δ) - 2 Esigma (cos(s z·δ))) dδ`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Topology InnerProductSpace FourierTransform SchwartzMap

namespace DirichletHalfOrder

/-- On `L¹ ∩ L²(ℝ^m; ℂ)`, the `L²` Fourier transform agrees a.e. with `𝓕 g`. -/
theorem fourierL2_ae_eq_fourierIntegral {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∀ᵐ ν ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hg2.toLp g) : _ → ℂ) ν = 𝓕 g ν := by
  let Fg : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hg2.toLp g)
  have hFg_cont : Continuous (𝓕 g) := by
    refine continuous_of_dominated (bound := fun y => ‖g y‖)
      (fun ν => by
        have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
            Complex.exp (-2 * ↑Real.pi * Complex.I * (⟪y, ν⟫_ℝ : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
        exact (hc.aestronglyMeasurable.mul hg1.aestronglyMeasurable).congr
          (Eventually.of_forall fun y => by
            change Complex.exp (-2 * ↑Real.pi * Complex.I * (⟪y, ν⟫_ℝ : ℂ)) * g y =
              (Real.fourierChar (-⟪y, ν⟫_ℝ) : ℂ) * g y
            rw [Real.fourierChar_apply]; congr 2; push_cast; ring))
      (fun ν => Eventually.of_forall fun y => by
        change ‖(Real.fourierChar (-⟪y, ν⟫_ℝ) : ℂ) * g y‖ ≤ ‖g y‖
        rw [norm_mul, Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I, one_mul])
      hg1.norm
      (Eventually.of_forall fun y => by
        have hc : Continuous (fun ν : EuclideanSpace ℝ (Fin m) =>
            Complex.exp (-2 * ↑Real.pi * Complex.I * (⟪y, ν⟫_ℝ : ℂ)) * g y) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul continuous_const
        convert hc using 1; ext ν
        change (Real.fourierChar (-⟪y, ν⟫_ℝ) : ℂ) * g y =
          Complex.exp (-2 * ↑Real.pi * Complex.I * (⟪y, ν⟫_ℝ : ℂ)) * g y
        rw [Real.fourierChar_apply]; congr 2; push_cast; ring)
  have hpair : ∀ (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)),
      ∫ ν : EuclideanSpace ℝ (Fin m), Fg ν * ψ ν =
        ∫ ν : EuclideanSpace ℝ (Fin m), 𝓕 g ν * ψ ν := by
    intro ψ
    let cψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
      { toFun := fun ν => starRingEnd ℂ (ψ ν)
        smooth' := Complex.conjCLE.contDiff.comp ψ.smooth'
        decay' := fun k n => by
          obtain ⟨C, hC⟩ := ψ.decay' k n
          refine ⟨C, fun ν => ?_⟩
          have hfd : ‖iteratedFDeriv ℝ n (fun x => Complex.conjCLE (ψ x)) ν‖ =
              ‖iteratedFDeriv ℝ n ψ ν‖ := by
            have heq := Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left (x := ν)
              (ψ.smooth'.contDiffAt (x := ν)) (i := n) (by simp)
            change ‖iteratedFDeriv ℝ n (⇑Complex.conjCLE.toContinuousLinearMap ∘ ψ.toFun) ν‖ = _
            rw [heq]
            refine le_antisymm ?_ ?_
            · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
              change ‖starRingEnd ℂ (iteratedFDeriv ℝ n ψ.toFun ν v)‖ ≤ _
              rw [Complex.norm_conj]; exact ContinuousMultilinearMap.le_opNorm _ v
            · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
              have h := ContinuousMultilinearMap.le_opNorm
                (Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
                  (iteratedFDeriv ℝ n ψ.toFun ν)) v
              change ‖starRingEnd ℂ (iteratedFDeriv ℝ n ψ.toFun ν v)‖ ≤ _ at h
              rwa [Complex.norm_conj] at h
          have hν := hC ν
          change ‖ν‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => Complex.conjCLE (ψ x)) ν‖ ≤ C
          rw [hfd]; exact hν }
    have hcψ_apply : ∀ ν, cψ ν = starRingEnd ℂ (ψ ν) := fun _ => rfl
    have hL : ∫ ν, Fg ν * ψ ν = ∫ y, g y * 𝓕 ψ y := by
      have h1 : ∫ ν, Fg ν * ψ ν = ⟪cψ.toLp 2, Fg⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [cψ.coeFn_toLp 2 volume] with ν hν
        rw [hν, hcψ_apply, RCLike.inner_apply, Complex.conj_conj, mul_comm]
      have h2 : ⟪cψ.toLp 2, Fg⟫_ℂ = ⟪𝓕⁻ (cψ.toLp 2), hg2.toLp g⟫_ℂ := by
        have hi := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).inner_map_map
          (𝓕⁻ (cψ.toLp 2)) (hg2.toLp g)
        have hl : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ) (𝓕⁻ (cψ.toLp 2)) =
            cψ.toLp 2 := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).apply_symm_apply _
        have hFg_def : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ) (hg2.toLp g) = Fg := rfl
        rw [hl, hFg_def] at hi
        exact hi
      have h3 : 𝓕⁻ (cψ.toLp 2) = (𝓕⁻ cψ).toLp 2 := SchwartzMap.toLp_fourierInv_eq cψ
      have h4 : ∀ y : EuclideanSpace ℝ (Fin m), starRingEnd ℂ ((𝓕⁻ cψ) y) = 𝓕 ψ y := fun y => by
        rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq', Real.fourier_eq',
          ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
        dsimp only
        rw [smul_eq_mul, smul_eq_mul, map_mul, hcψ_apply, Complex.conj_conj, ← Complex.exp_conj]
        congr 2; simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [h1, h2, h3, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(𝓕⁻ cψ).coeFn_toLp 2 volume, hg2.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, h4 y, mul_comm]
    have hR : ∫ ν, 𝓕 g ν * ψ ν = ∫ y, g y * 𝓕 ψ y := by
      have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑⟪p.2, p.1⟫_ℝ) * g p.2 * ψ p.1)
          (volume.prod volume) := by
        refine ((ψ.integrable (μ := volume)).norm.mul_prod hg1.norm).mono' ?_ ?_
        · exact ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑⟪p.2, p.1⟫_ℝ) * ψ p.1).aestronglyMeasurable.mul
            (hg1.aestronglyMeasurable.comp_snd)).congr (Eventually.of_forall fun p => by
              dsimp only [Pi.mul_apply]; ring)
        · refine Eventually.of_forall fun p => ?_
          rw [norm_mul, norm_mul, show (-2 * ↑Real.pi * Complex.I * ↑⟪p.2, p.1⟫_ℝ) =
            ((-2 * Real.pi * ⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
      have hl : ∫ ν, 𝓕 g ν * ψ ν = ∫ ν, ∫ y,
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑⟪y, ν⟫_ℝ) * g y * ψ ν := by
        refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
        dsimp only; rw [Real.fourier_eq', ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          dsimp only; rw [smul_eq_mul]; congr 3; push_cast; ring)
      have hr : ∫ y, g y * 𝓕 ψ y = ∫ y, ∫ ν,
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑⟪y, ν⟫_ℝ) * g y * ψ ν := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ν => by
          dsimp only; rw [smul_eq_mul]
          have he : Complex.exp (↑(-2 * Real.pi * ⟪ν, y⟫_ℝ) * Complex.I) =
              Complex.exp (-2 * ↑Real.pi * Complex.I * ↑⟪ν, y⟫_ℝ) := by congr 1; push_cast; ring
          rw [he, real_inner_comm ν y]; ring)
      rw [hl, hr, MeasureTheory.integral_integral_swap hprod_int]
    exact hL.trans hR.symm
  suffices hball : ∀ R : ℕ,
      ∀ᵐ ν ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (R : ℝ))),
        Fg ν = 𝓕 g ν by
    have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin m))) =
        ⋃ R : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (R : ℝ) := by
      ext ν; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
      exact exists_nat_gt ‖ν‖
    have hu := (MeasureTheory.ae_restrict_iUnion_iff _ _).mpr hball
    rwa [← hcov, Measure.restrict_univ] at hu
  intro R
  let BR : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 (R : ℝ)
  have hfin_BR : volume BR < ⊤ := measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict BR) := ⟨by simp [BR, hfin_BR]⟩
  have hFg_l2_BR : MemLp (𝓕 g) 2 (volume.restrict BR) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (R : ℝ)).exists_bound_of_continuousOn
      hFg_cont.continuousOn
    refine MemLp.of_bound (hFg_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) M ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ν hν
    exact hM ν (Metric.ball_subset_closedBall hν)
  have hdiff_l2 : MemLp (fun ν => Fg ν - 𝓕 g ν) 2 (volume.restrict BR) :=
    ((Lp.memLp Fg).mono_measure Measure.restrict_le_self).sub hFg_l2_BR
  have hdiff_int : IntegrableOn (fun ν => Fg ν - 𝓕 g ν) BR volume :=
    hdiff_l2.integrable one_le_two
  have htest_zero : ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, TestFunction BR φ →
      ∫ ν in BR, (Fg ν - 𝓕 g ν) * (φ ν : ℂ) = 0 := fun φ hφ => by
    let ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
      (hφ.2.1.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ.1)
    have hsub := sub_eq_zero.mpr (hpair ψ)
    have hψ_eq : ∀ ν, ψ ν = (φ ν : ℂ) := fun _ => rfl
    simp_rw [hψ_eq] at hsub
    have hi1 : Integrable (fun ν => Fg ν * (φ ν : ℂ)) volume :=
      (Lp.memLp Fg).integrable_mul
        ((Complex.ofRealCLM.contDiff.comp hφ.1 |>.continuous.memLp_of_hasCompactSupport
          (p := (2 : ENNReal)) (hφ.2.1.comp_left Complex.ofReal_zero)))
    have hi2 : Integrable (fun ν => 𝓕 g ν * (φ ν : ℂ)) volume :=
      (hFg_cont.mul (Complex.continuous_ofReal.comp hφ.1.continuous)).integrable_of_hasCompactSupport
        ((hφ.2.1.comp_left Complex.ofReal_zero).mul_left)
    have heq_int : ∫ ν in BR, (Fg ν - 𝓕 g ν) * (φ ν : ℂ) = ∫ ν, (Fg ν - 𝓕 g ν) * (φ ν : ℂ) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ν hν => ?_
      have h0 : φ ν = 0 := image_eq_zero_of_notMem_tsupport fun hm => hν (hφ.2.2 hm)
      simp [h0]
    rw [heq_int]
    have hmul : (fun ν => (Fg ν - 𝓕 g ν) * (φ ν : ℂ)) =
        fun ν => Fg ν * (φ ν : ℂ) - 𝓕 g ν * (φ ν : ℂ) := funext fun ν => by ring
    rw [hmul, integral_sub hi1 hi2]
    exact hsub
  have hre_lp : MemLp (fun ν => (Fg ν - 𝓕 g ν).re) 2 (volume.restrict BR) :=
    Complex.reCLM.comp_memLp' hdiff_l2
  have him_lp : MemLp (fun ν => (Fg ν - 𝓕 g ν).im) 2 (volume.restrict BR) :=
    Complex.imCLM.comp_memLp' hdiff_l2
  have hre0 : hre_lp.toLp _ = 0 :=
    ae_eq_zero_of_orthogonal_test Metric.isOpen_ball hfin_BR fun φ hφ => by
      have h := congrArg Complex.re (htest_zero φ hφ)
      obtain ⟨M, hM⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
      have hM_all : ∀ ν, ‖φ ν‖ ≤ max M 0 := fun ν => by
        by_cases hm : ν ∈ tsupport φ
        · exact (hM ν hm).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_right _ _
      have hint_p : IntegrableOn (fun ν => (Fg ν - 𝓕 g ν) * (φ ν : ℂ)) BR volume :=
        (hdiff_int.norm.const_mul (max M 0)).mono'
          (hdiff_int.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp hφ.1.continuous).aestronglyMeasurable)
          (Eventually.of_forall fun ν => by
            rw [norm_mul, Complex.norm_real, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_all ν) (norm_nonneg _))
      have hre_c := Complex.reCLM.integral_comp_comm hint_p
      change ∫ ν in BR, ((Fg ν - 𝓕 g ν) * (φ ν : ℂ)).re =
        (∫ ν in BR, (Fg ν - 𝓕 g ν) * (φ ν : ℂ)).re at hre_c
      exact (integral_congr_ae (hre_lp.coeFn_toLp.mono fun ν hν => by
        rw [hν]; exact (Complex.re_mul_ofReal _ _).symm)).trans (hre_c.trans h)
  have him0 : him_lp.toLp _ = 0 :=
    ae_eq_zero_of_orthogonal_test Metric.isOpen_ball hfin_BR fun φ hφ => by
      have h := congrArg Complex.im (htest_zero φ hφ)
      obtain ⟨M, hM⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
      have hM_all : ∀ ν, ‖φ ν‖ ≤ max M 0 := fun ν => by
        by_cases hm : ν ∈ tsupport φ
        · exact (hM ν hm).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_right _ _
      have hint_p : IntegrableOn (fun ν => (Fg ν - 𝓕 g ν) * (φ ν : ℂ)) BR volume :=
        (hdiff_int.norm.const_mul (max M 0)).mono'
          (hdiff_int.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp hφ.1.continuous).aestronglyMeasurable)
          (Eventually.of_forall fun ν => by
            rw [norm_mul, Complex.norm_real, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_all ν) (norm_nonneg _))
      have him_c := Complex.imCLM.integral_comp_comm hint_p
      change ∫ ν in BR, ((Fg ν - 𝓕 g ν) * (φ ν : ℂ)).im =
        (∫ ν in BR, (Fg ν - 𝓕 g ν) * (φ ν : ℂ)).im at him_c
      exact (integral_congr_ae (him_lp.coeFn_toLp.mono fun ν hν => by
        rw [hν]; exact (Complex.im_mul_ofReal _ _).symm)).trans (him_c.trans h)
  filter_upwards [hre_lp.coeFn_toLp, him_lp.coeFn_toLp,
    Lp.ext_iff.mp hre0, Lp.ext_iff.mp him0,
    Lp.coeFn_zero ℝ 2 (volume.restrict BR)] with ν hr1 hi1 hr2 hi2 hz
  exact sub_eq_zero.mp (Complex.ext (hr1.symm.trans (hr2.trans hz)) (hi1.symm.trans (hi2.trans hz)))

/-- Plancherel norm identity for `fourierBar` on `L¹ ∩ L²(ℝ^m; ℂ)`:
`((2π)^m)⁻¹ * ∫ ‖fourierBar g ξ‖² dξ = ∫ ‖g y‖² dy`. -/
theorem plancherel_fourierBar {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m), ‖fourierBar g ξ‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin m), ‖g y‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hchg : ∫ ξ : EuclideanSpace ℝ (Fin m), ‖fourierBar g ξ‖ ^ 2 =
      (2 * Real.pi) ^ m * ∫ ν : EuclideanSpace ℝ (Fin m), ‖𝓕 g ν‖ ^ 2 := by
    have h1 : (fun ξ : EuclideanSpace ℝ (Fin m) => ‖fourierBar g ξ‖ ^ 2) =
        fun ξ => ‖𝓕 g ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 :=
      funext fun ξ => by rw [fourierBar_eq_fourierIntegral]
    rw [h1]
    have hsc := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (fun ν : EuclideanSpace ℝ (Fin m) => ‖𝓕 g ν‖ ^ 2) ((2 * Real.pi)⁻¹)
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
    rw [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hpi m), smul_eq_mul] at hsc
    exact hsc
  rw [hchg, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hpi.ne'), one_mul]
  have hft_ae := fourierL2_ae_eq_fourierIntegral hg1 hg2
  have hlhs : ∫ ν : EuclideanSpace ℝ (Fin m), ‖𝓕 g ν‖ ^ 2 = ‖hg2.toLp g‖ ^ 2 := by
    have hnorm : ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hg2.toLp g)‖ ^ 2 =
        ‖hg2.toLp g‖ ^ 2 := by rw [(Lp.fourierTransformₗᵢ _ ℂ).norm_map]
    rw [← hnorm, Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (((Lp.aestronglyMeasurable _).congr hft_ae).norm.pow 2)]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [hft_ae] with ν hν
    rw [hν]
    have hsq : ENNReal.ofReal (‖𝓕 g ν‖ ^ 2) = ENNReal.ofReal ‖𝓕 g ν‖ ^ (2 : ℕ) :=
      ENNReal.ofReal_pow (norm_nonneg _) 2
    rw [hsq, ofReal_norm]
  have hrhs : ∫ y : EuclideanSpace ℝ (Fin m), ‖g y‖ ^ 2 = ‖hg2.toLp g‖ ^ 2 := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hg2.aestronglyMeasurable.norm.pow 2)]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp] with y hy
    rw [hy]
    have hsq : ENNReal.ofReal (‖g y‖ ^ 2) = ENNReal.ofReal ‖g y‖ ^ (2 : ℕ) :=
      ENNReal.ofReal_pow (norm_nonneg _) 2
    rw [hsq, ofReal_norm]
  exact hlhs.trans hrhs.symm

/-- `‖chiHat D δ‖²` is integrable on `ℝ^m` for any measurable `D` of finite measure. -/
theorem chiHat_norm_sq_integrable {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    Integrable (fun δ : EuclideanSpace ℝ (Fin m) => ‖chiHat D δ‖ ^ 2) volume := by
  have hint : Integrable (D.indicator fun _ => (1 : ℂ)) volume :=
    (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℂ))).integrable_indicator hD
  have hmem2 : MemLp (D.indicator fun _ => (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 hD.nullMeasurableSet (1 : ℂ) (Or.inr hD_fin.ne)
  have hft := fourierL2_ae_eq_fourierIntegral hint hmem2
  have hF_sq : Integrable (fun ν : EuclideanSpace ℝ (Fin m) =>
      ‖𝓕 (D.indicator fun _ => (1 : ℂ)) ν‖ ^ 2) volume := by
    have hL2 := (Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hmem2.toLp _)))
    exact (hL2.ae_eq hft).integrable_norm_pow two_ne_zero
  have hsc : Integrable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ‖𝓕 (D.indicator fun _ => (1 : ℂ)) ((2 * Real.pi)⁻¹ • δ)‖ ^ 2) volume :=
    hF_sq.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
  exact hsc.congr (Eventually.of_forall fun δ => by
    dsimp only; unfold chiHat; rw [fourierBar_eq_fourierIntegral])

/-! ### 2. Strict positivity of `sectionRem m D` (`eq:leak`) -/

/-- Strict positivity of the `T, A`-independent remainder `sectionRem m D` for `0 < |D| < ∞`. -/
theorem sectionRem_pos {m : ℕ} (hm : 1 ≤ m) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_meas : MeasurableSet D) (hD_pos : 0 < volume D) (hD_fin : volume D < ⊤) :
    0 < sectionRem m D := by
  have hV_pos : 0 < (volume D).toReal := ENNReal.toReal_pos hD_pos.ne' hD_fin.ne
  have hcont_chi := chiHat_continuous hD_meas hD_fin
  have hchi0 : ‖chiHat D 0‖ = (volume D).toReal := by
    rw [chiHat_zero hD_meas, Complex.norm_real, Real.norm_of_nonneg hV_pos.le]
  have hnhds : ∀ᶠ δ in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), (volume D).toReal / 2 ≤ ‖chiHat D δ‖ := by
    have hlt : (volume D).toReal / 2 < ‖chiHat D 0‖ := by rw [hchi0]; linarith
    exact (hcont_chi.norm.continuousAt.eventually (Ioi_mem_nhds hlt)).mono fun δ h => h.le
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hnhds
  let innerR (δ : EuclideanSpace ℝ (Fin m)) : ℝ :=
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
      Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
        min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1
  have hinner_nn : ∀ δ, 0 ≤ innerR δ := fun δ =>
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
      mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (le_min (sq_nonneg _) zero_le_one)
  have hinner_int : ∀ δ : EuclideanSpace ℝ (Fin m), IntegrableOn (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
      Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
        min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1)
      (Metric.ball 0 1) volume := fun δ =>
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mono'
      (by
        have hsqrt : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
            Real.sqrt (1 - ‖y‖ ^ 2)) :=
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
        have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) =>
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
              min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1) :=
          (hsqrt.pow_const 3).mul
            (((measurable_const.div (measurable_const.mul hsqrt)).pow_const 2).min measurable_const)
        exact hmeas.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)
          (le_min (sq_nonneg _) zero_le_one))]
        have h1 : Real.sqrt (1 - ‖y‖ ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one
        exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
          (min_le_right _ _)).trans (pow_le_one₀ (Real.sqrt_nonneg _) h1))
  have hinner_le : ∀ δ, innerR δ ≤ unitBallVolume (m - 1) := fun δ => by
    have hmono : innerR δ ≤ ∫ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1, (1 : ℝ) :=
      setIntegral_mono_on (hinner_int δ) (integrableOn_const (hs := measure_ball_lt_top.ne))
        Metric.isOpen_ball.measurableSet fun y _ => by
          have h1 : Real.sqrt (1 - ‖y‖ ^ 2) ≤ 1 :=
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one
          exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) 3)
            (min_le_right _ _)).trans (pow_le_one₀ (Real.sqrt_nonneg _) h1)
    simpa [unitBallVolume, Measure.real_def] using hmono
  let ann : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 r \ Metric.closedBall 0 (r / 2)
  have hann_open : IsOpen ann := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hann_ne : ann.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (3 * r / 4)
    have hnorm_e0 : ‖e0‖ = 3 * r / 4 := by
      simp [e0, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * r / 4)]
    refine ⟨e0, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnorm_e0]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, hnorm_e0]; linarith
  have hann_pos : 0 < volume ann := hann_open.measure_pos volume hann_ne
  let c0 : ℝ := Real.sqrt (3 / 4) ^ 3 * min ((r / (2 * a0C)) ^ 2) 1
  have hc0_pos : 0 < c0 := by unfold c0 a0C; positivity
  let bhalf : Set (EuclideanSpace ℝ (Fin (m - 1))) := Metric.ball 0 (1 / 2)
  have hbhalf_pos : 0 < volume bhalf :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hinner_lb : ∀ δ ∈ ann, c0 * (volume bhalf).toReal ≤ innerR δ := fun δ hδ => by
    have hδ_lb : r / 2 ≤ ‖δ‖ := by
      have hnot := hδ.2
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot; exact hnot.le
    have hsub : bhalf ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1 :=
      Metric.ball_subset_ball (by norm_num)
    calc c0 * (volume bhalf).toReal
        = ∫ _y in bhalf, c0 := by simp [Measure.real_def, mul_comm]
      _ ≤ ∫ y in bhalf, Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
            min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1 := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            ((hinner_int δ).mono_set hsub) Metric.isOpen_ball.measurableSet fun y hy => ?_
          have hyn : ‖y‖ < 1 / 2 := by simpa [bhalf, Metric.mem_ball, dist_zero_right] using hy
          have hs_ge : Real.sqrt (3 / 4) ≤ Real.sqrt (1 - ‖y‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])
          have hs_le : Real.sqrt (1 - ‖y‖ ^ 2) ≤ 1 :=
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one
          have hdiv : r / (2 * a0C) ≤ ‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) := by
            have ha0 : (0 : ℝ) < a0C := by unfold a0C; norm_num
            have hs_pos : 0 < Real.sqrt (1 - ‖y‖ ^ 2) :=
              lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hs_ge
            calc r / (2 * a0C) = (r / 2) / a0C := by ring
              _ ≤ ‖δ‖ / a0C := div_le_div_of_nonneg_right hδ_lb ha0.le
              _ = ‖δ‖ / (a0C * 1) := by ring
              _ ≤ ‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2)) :=
                  div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos ha0 hs_pos)
                    (mul_le_mul_of_nonneg_left hs_le ha0.le)
          have hmin : min ((r / (2 * a0C)) ^ 2) 1 ≤
              min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1 :=
            min_le_min_right 1 (pow_le_pow_left₀ (by unfold a0C; positivity) hdiv 2)
          exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_ge 3) hmin
            (le_min (sq_nonneg _) zero_le_one) (pow_nonneg (Real.sqrt_nonneg _) 3)
      _ ≤ innerR δ := setIntegral_mono_set (hinner_int δ)
          (Eventually.of_forall fun y =>
            mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (le_min (sq_nonneg _) zero_le_one))
          (Eventually.of_forall fun _ h => hsub h)
  have houter_int : Integrable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ‖chiHat D δ‖ ^ 2 * innerR δ) volume := by
    refine ((chiHat_norm_sq_integrable hD_meas hD_fin).mul_const (unitBallVolume (m - 1))).mono'
      ?_ (Eventually.of_forall fun δ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hinner_nn δ))]
        exact mul_le_mul_of_nonneg_left (hinner_le δ) (sq_nonneg _))
    have hinner_sm : StronglyMeasurable innerR := by
      unfold innerR
      exact (Measurable.stronglyMeasurable (by fun_prop :
        Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m - 1)) =>
          Real.sqrt (1 - ‖p.2‖ ^ 2) ^ 3 *
            min ((‖p.1‖ / (a0C * Real.sqrt (1 - ‖p.2‖ ^ 2))) ^ 2) 1)).integral_prod_right
    exact ((hcont_chi.norm.pow 2).stronglyMeasurable.mul hinner_sm).aestronglyMeasurable
  let cTot : ℝ := ((volume D).toReal / 2) ^ 2 * (c0 * (volume bhalf).toReal)
  have hctot_pos : 0 < cTot :=
    mul_pos (sq_pos_of_pos (by linarith))
      (mul_pos hc0_pos (ENNReal.toReal_pos hbhalf_pos.ne' measure_ball_lt_top.ne))
  have hann_fin : volume ann < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hlb : cTot * (volume ann).toReal ≤
      ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 * innerR δ := by
    calc cTot * (volume ann).toReal
        = ∫ _δ in ann, cTot := by simp [Measure.real_def, mul_comm]
      _ ≤ ∫ δ in ann, ‖chiHat D δ‖ ^ 2 * innerR δ := by
          refine setIntegral_mono_on (integrableOn_const (hs := hann_fin.ne))
            houter_int.integrableOn hann_open.measurableSet fun δ hδ => ?_
          have h1 : (volume D).toReal / 2 ≤ ‖chiHat D δ‖ :=
            hr (by simpa [Metric.mem_ball] using hδ.1)
          have h2 : c0 * (volume bhalf).toReal ≤ innerR δ := hinner_lb δ hδ
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) h1 2) h2
            (by positivity [ENNReal.toReal_nonneg (a := volume bhalf)]) (sq_nonneg _)
      _ ≤ ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 * innerR δ :=
          setIntegral_le_integral houter_int
            (Eventually.of_forall fun δ => mul_nonneg (sq_nonneg _) (hinner_nn δ))
  unfold sectionRem
  exact mul_pos (by positivity [Real.pi_pos])
    (lt_of_lt_of_le (mul_pos hctot_pos (ENNReal.toReal_pos hann_pos.ne' hann_fin.ne)) hlb)

/-! ### 3. Indicator difference and `Esigma` Fourier positivity (`lem:midpoint`) -/

/-- Indicator difference identity in `ℝ^m`:
`½ ∫ |1_D(y + z) - 1_D(y)|² dy = ((2π)^m)⁻¹ ∫ ‖chiHat D δ‖² (1 - cos(z · δ)) dδ`. -/
theorem indicator_diff_fourier {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) (z : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin m),
      (D.indicator (fun _ => (1 : ℝ)) (y + z) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2 =
    ((2 * Real.pi) ^ m)⁻¹ * ∫ δ : EuclideanSpace ℝ (Fin m),
      ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ z δ)) := by
  let g (y : EuclideanSpace ℝ (Fin m)) : ℂ :=
    D.indicator (fun _ => (1 : ℂ)) (y + z) - D.indicator (fun _ => (1 : ℂ)) y
  have h1 : Integrable (D.indicator fun _ => (1 : ℂ)) volume :=
    (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℂ))).integrable_indicator hD
  have h1_shift : Integrable (fun y => D.indicator (fun _ => (1 : ℂ)) (y + z)) volume :=
    h1.comp_add_right z
  have hg1 : Integrable g volume := h1_shift.sub h1
  have hm2 : MemLp (D.indicator fun _ => (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 hD.nullMeasurableSet (1 : ℂ) (Or.inr hD_fin.ne)
  have hg2 : MemLp g 2 volume :=
    (hm2.comp_measurePreserving (measurePreserving_add_right volume z)).sub hm2
  have hft : ∀ δ : EuclideanSpace ℝ (Fin m),
      fourierBar g δ = (Complex.exp (Complex.I * (inner ℝ δ z : ℂ)) - 1) * chiHat D δ := by
    intro δ; unfold fourierBar chiHat
    have hs : ∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) (y + z) =
        Complex.exp (Complex.I * (inner ℝ δ z : ℂ)) *
        ∫ y : EuclideanSpace ℝ (Fin m),
          Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) y := by
      have hc := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (f := fun y : EuclideanSpace ℝ (Fin m) =>
          Complex.exp (-Complex.I * (inner ℝ δ (y - z) : ℂ)) *
            D.indicator (fun _ => (1 : ℂ)) y) z
      simp only [add_sub_cancel_right] at hc
      rw [hc, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; rw [inner_sub_right]; push_cast
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
        Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) (y + z)) volume :=
      h1_shift.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          h1_shift.aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
        Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) y) volume :=
      h1.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          h1.aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    rw [show (fun y => Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * g y) =
      fun y => Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) (y + z) -
        Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) y by
          ext y; simp [g, mul_sub],
      integral_sub hi1 hi2, hs, sub_mul, one_mul]; rfl
  have hnorm_e : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
    intro θ
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hpl := plancherel_fourierBar hg1 hg2
  have hlhs_eq : ∫ y : EuclideanSpace ℝ (Fin m), ‖g y‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin m),
        (D.indicator (fun _ => (1 : ℝ)) (y + z) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [g]
    by_cases h1 : y + z ∈ D <;> by_cases h2 : y ∈ D <;> simp [h1, h2]
  have hrhs_eq : ∫ δ : EuclideanSpace ℝ (Fin m), ‖fourierBar g δ‖ ^ 2 =
      2 * ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ z δ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
    dsimp only; rw [hft δ, norm_mul, mul_pow, hnorm_e (inner ℝ δ z), real_inner_comm δ z]; ring
  rw [hlhs_eq, hrhs_eq] at hpl
  linarith

/-- Nonnegativity of `Esigma` applied to `1 + cos(z · δ) - 2 Esigma (cos(s z · δ))`
against `‖chiHat D δ‖²`. -/
theorem indicator_Esigma_nonneg {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ ∫ δ : EuclideanSpace ℝ (Fin m),
      ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) - 2 * Esigma (fun s => Real.cos (s * inner ℝ z δ))) := by
  let d (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
    (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin m),
      (D.indicator (fun _ => (1 : ℝ)) (y + w) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2
  have hd_eq : ∀ w, d w = ((2 * Real.pi) ^ m)⁻¹ *
      ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ w δ)) :=
    indicator_diff_fourier hD hD_fin
  have hsub : ∀ σ : ℝ, 0 ≤ d (σ • z) + d ((1 - σ) • z) - d z := fun σ => by
    have htri : ∀ y : EuclideanSpace ℝ (Fin m),
        (D.indicator (fun _ => (1 : ℝ)) (y + z) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2 ≤
        (D.indicator (fun _ => (1 : ℝ)) (y + z) - D.indicator (fun _ => (1 : ℝ)) (y + (1 - σ) • z)) ^ 2 +
        (D.indicator (fun _ => (1 : ℝ)) (y + (1 - σ) • z) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2 := by
      intro y
      by_cases h1 : y + z ∈ D <;> by_cases h2 : y + (1 - σ) • z ∈ D <;> by_cases h3 : y ∈ D <;>
        simp [h1, h2, h3]
    have hI : ∀ w : EuclideanSpace ℝ (Fin m),
        Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
          (D.indicator (fun _ => (1 : ℝ)) (y + w) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2) volume :=
      fun w => by
        have hm2 : MemLp (D.indicator fun _ => (1 : ℝ)) 2 volume :=
          memLp_indicator_const 2 hD.nullMeasurableSet (1 : ℝ) (Or.inr hD_fin.ne)
        exact ((hm2.comp_measurePreserving (measurePreserving_add_right volume w)).sub hm2).integrable_sq
    have h1i : Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
        (D.indicator (fun _ => (1 : ℝ)) (y + z) - D.indicator (fun _ => (1 : ℝ)) (y + (1 - σ) • z)) ^ 2) volume :=
      ((hI (σ • z)).comp_add_right ((1 - σ) • z)).congr (Eventually.of_forall fun y => by
        dsimp only; rw [add_assoc, ← add_smul]; simp)
    have hsh : ∫ y : EuclideanSpace ℝ (Fin m),
        (D.indicator (fun _ => (1 : ℝ)) (y + z) - D.indicator (fun _ => (1 : ℝ)) (y + (1 - σ) • z)) ^ 2 =
        ∫ y : EuclideanSpace ℝ (Fin m),
          (D.indicator (fun _ => (1 : ℝ)) (y + σ • z) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2 := by
      have hc := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (f := fun y : EuclideanSpace ℝ (Fin m) =>
          (D.indicator (fun _ => (1 : ℝ)) (y + σ • z) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2)
        ((1 - σ) • z)
      rw [← hc]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; rw [add_assoc, ← add_smul]; simp
    have hsum_i : Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
        (D.indicator (fun _ => (1 : ℝ)) (y + z) - D.indicator (fun _ => (1 : ℝ)) (y + (1 - σ) • z)) ^ 2 +
        (D.indicator (fun _ => (1 : ℝ)) (y + (1 - σ) • z) - D.indicator (fun _ => (1 : ℝ)) y) ^ 2) volume :=
      (h1i.add (hI ((1 - σ) • z))).congr (Eventually.of_forall fun _ => rfl)
    have hmono := integral_mono (hI z) hsum_i htri
    rw [integral_add h1i (hI ((1 - σ) • z)), hsh] at hmono
    change 0 ≤ (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * _
    linarith
  have hcos_int : ∀ s : ℝ, Integrable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ‖chiHat D δ‖ ^ 2 * Real.cos (s * inner ℝ z δ)) volume := fun s =>
    (chiHat_norm_sq_integrable hD hD_fin).mono'
      (((chiHat_continuous hD hD_fin).norm.pow 2).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun δ => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
  have hmid_eq : ∀ σ : ℝ,
      0 ≤ ∫ δ : EuclideanSpace ℝ (Fin m),
        ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
          Real.cos (σ * inner ℝ z δ) - Real.cos ((1 - σ) * inner ℝ z δ)) := fun σ => by
    have h0 := hsub σ
    rw [hd_eq (σ • z), hd_eq ((1 - σ) • z), hd_eq z] at h0
    set c : ℝ := ((2 * Real.pi) ^ m)⁻¹
    have hc_pos : 0 < c := by positivity [Real.pi_pos]
    have hi_chi := chiHat_norm_sq_integrable hD hD_fin
    have h1 : Integrable (fun δ => ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ (σ • z) δ))) volume :=
      (hi_chi.sub (hcos_int σ)).congr (Eventually.of_forall fun δ => by
        dsimp only [Pi.sub_apply]; rw [inner_smul_left]; simp only [RCLike.conj_to_real]; ring)
    have h2 : Integrable (fun δ => ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ ((1 - σ) • z) δ))) volume :=
      (hi_chi.sub (hcos_int (1 - σ))).congr (Eventually.of_forall fun δ => by
        dsimp only [Pi.sub_apply]; rw [inner_smul_left]; simp only [RCLike.conj_to_real]; ring)
    have h3 : Integrable (fun δ => ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ z δ))) volume :=
      (hi_chi.sub (hcos_int 1)).congr (Eventually.of_forall fun δ => by
        dsimp only [Pi.sub_apply]; ring)
    have h12 : Integrable (fun δ =>
        ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ (σ • z) δ)) +
        ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ ((1 - σ) • z) δ))) volume :=
      (h1.add h2).congr (Eventually.of_forall fun _ => rfl)
    have hcomb : (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
          Real.cos (σ * inner ℝ z δ) - Real.cos ((1 - σ) * inner ℝ z δ))) =
        (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ (σ • z) δ))) +
        (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ ((1 - σ) • z) δ))) -
        (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ z δ))) := by
      rw [← integral_add h1 h2, ← integral_sub h12 h3]
      refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
      dsimp only [Pi.add_apply, Pi.sub_apply]
      rw [inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]; ring
    have hsum_nn : 0 ≤ (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ (σ • z) δ))) +
        (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ ((1 - σ) • z) δ))) -
        (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ z δ))) := by
      have : 0 ≤ c * ((∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ (σ • z) δ))) +
          (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ ((1 - σ) • z) δ))) -
          (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 - Real.cos (inner ℝ z δ)))) := by linarith
      exact nonneg_of_mul_nonneg_right this hc_pos
    rwa [hcomb]
  have hb0_0 : 0 ≤ b0C := by unfold b0C; norm_num
  have hb0_1 : 0 ≤ 1 - b0C := by unfold b0C; norm_num
  have hhalf : 0 ≤ ∫ δ : EuclideanSpace ℝ (Fin m),
      ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) - 2 * Real.cos ((1 / 2 : ℝ) * inner ℝ z δ)) := by
    refine le_of_le_of_eq (hmid_eq (1 / 2)) (integral_congr_ae (Eventually.of_forall fun δ => ?_))
    dsimp only; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring
  have havg : 0 ≤ ∫ σ in Set.Ioo (0 : ℝ) 1,
      ∫ δ : EuclideanSpace ℝ (Fin m),
        ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
          Real.cos (σ * inner ℝ z δ) - Real.cos ((1 - σ) * inner ℝ z δ)) :=
    setIntegral_nonneg measurableSet_Ioo fun σ _ => hmid_eq σ
  have hfub : ∫ σ in Set.Ioo (0 : ℝ) 1,
      ∫ δ : EuclideanSpace ℝ (Fin m),
        ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
          Real.cos (σ * inner ℝ z δ) - Real.cos ((1 - σ) * inner ℝ z δ)) =
      ∫ δ : EuclideanSpace ℝ (Fin m),
        ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
          2 * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ)) := by
    have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        ‖chiHat D p.2‖ ^ 2 * (1 + Real.cos (inner ℝ z p.2) -
          Real.cos (p.1 * inner ℝ z p.2) - Real.cos ((1 - p.1) * inner ℝ z p.2)))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
      have hi1 : Integrable (fun _ : ℝ => (4 : ℝ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hi2 := chiHat_norm_sq_integrable hD hD_fin
      refine (hi1.mul_prod hi2).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
          1 + Real.cos (inner ℝ z p.2) - Real.cos (p.1 * inner ℝ z p.2) -
          Real.cos ((1 - p.1) * inner ℝ z p.2)).aestronglyMeasurable.mul
          (((chiHat_continuous hD hD_fin).norm.pow 2).comp continuous_snd).aestronglyMeasurable |>.congr
            (Eventually.of_forall fun p => mul_comm _ _)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have c1 := Real.abs_cos_le_one (inner ℝ z p.2)
        have c2 := Real.abs_cos_le_one (p.1 * inner ℝ z p.2)
        have c3 := Real.abs_cos_le_one ((1 - p.1) * inner ℝ z p.2)
        have hb : |1 + Real.cos (inner ℝ z p.2) - Real.cos (p.1 * inner ℝ z p.2) -
            Real.cos ((1 - p.1) * inner ℝ z p.2)| ≤ 4 := by
          rw [abs_le] at c1 c2 c3 ⊢; exact ⟨by linarith, by linarith⟩
        nlinarith [sq_nonneg ‖chiHat D p.2‖]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
    dsimp only; rw [integral_const_mul]; congr 1
    have hsub1 : ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos ((1 - s) * inner ℝ z δ) =
        ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ => Real.cos (s * inner ℝ z δ)) 1 (a := 0) (b := 1)
      simp only [sub_zero, sub_self,
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h1
      have hae : ∀ (f : ℝ → ℝ), ∫ s in Set.Ioo (0 : ℝ) 1, f s = ∫ s in Set.Ioc (0 : ℝ) 1, f s :=
        fun f => setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [hae, hae]; exact h1
    have hc_int : ∀ (f : ℝ → ℝ), Continuous f → IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
      fun f hf => hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hvol : ∫ _s in Set.Ioo (0 : ℝ) 1, (1 + Real.cos (inner ℝ z δ)) =
        1 + Real.cos (inner ℝ z δ) := by simp [Measure.real_def, Real.volume_Ioo]
    have hc1 : IntegrableOn (fun s : ℝ => Real.cos (s * inner ℝ z δ)) (Set.Ioo (0 : ℝ) 1) volume :=
      hc_int _ (by fun_prop)
    have hc2 : IntegrableOn (fun s : ℝ => Real.cos ((1 - s) * inner ℝ z δ)) (Set.Ioo (0 : ℝ) 1) volume :=
      hc_int _ (by fun_prop)
    have hcsum : IntegrableOn (fun s : ℝ =>
        Real.cos (s * inner ℝ z δ) + Real.cos ((1 - s) * inner ℝ z δ)) (Set.Ioo (0 : ℝ) 1) volume :=
      (hc1.add hc2).congr (Eventually.of_forall fun _ => rfl)
    have hconst : IntegrableOn (fun _s : ℝ => 1 + Real.cos (inner ℝ z δ)) (Set.Ioo (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := by simp)
    rw [show (fun s : ℝ => 1 + Real.cos (inner ℝ z δ) - Real.cos (s * inner ℝ z δ) -
        Real.cos ((1 - s) * inner ℝ z δ)) =
      fun s => (1 + Real.cos (inner ℝ z δ)) -
        (Real.cos (s * inner ℝ z δ) + Real.cos ((1 - s) * inner ℝ z δ)) by ext s; ring,
      integral_sub hconst hcsum, integral_add hc1 hc2, hvol, hsub1]
    ring
  rw [hfub] at havg
  have h1_int : Integrable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) - 2 * Real.cos ((1 / 2 : ℝ) * inner ℝ z δ))) volume :=
    (((chiHat_norm_sq_integrable hD hD_fin).add (hcos_int 1)).sub ((hcos_int (1 / 2)).const_mul 2)).congr
      (Eventually.of_forall fun δ => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring)
  have h2_int : Integrable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
        2 * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ))) volume := by
    refine ((chiHat_norm_sq_integrable hD hD_fin).mul_const 4).mono' ?_ (Eventually.of_forall fun δ => ?_)
    · have hsm : StronglyMeasurable (fun δ : EuclideanSpace ℝ (Fin m) =>
          ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ)) :=
        (Measurable.stronglyMeasurable (by fun_prop :
          Measurable fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
            Real.cos (p.2 * inner ℝ z p.1))).integral_prod_right
      exact (((chiHat_continuous hD hD_fin).norm.pow 2).stronglyMeasurable.mul
        ((stronglyMeasurable_const.add
          (Real.continuous_cos.comp (continuous_const.inner continuous_id)).stronglyMeasurable).sub
          (stronglyMeasurable_const.mul hsm))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hc := Real.abs_cos_le_one (inner ℝ z δ)
      have hi_le : |∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ)| ≤ 1 := by
        calc |∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ)|
            ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |Real.cos (s * inner ℝ z δ)| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
                  (fun s : ℝ => Real.cos (s * inner ℝ z δ))
          _ ≤ ∫ _s in Set.Ioo (0 : ℝ) 1, (1 : ℝ) :=
              setIntegral_mono_on
                ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs.continuousOn.integrableOn_Icc.mono_set
                  Set.Ioo_subset_Icc_self)
                (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
                fun s _ => Real.abs_cos_le_one _
          _ = 1 := by simp [Measure.real_def, Real.volume_Ioo]
      have hb : |1 + Real.cos (inner ℝ z δ) -
          2 * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ)| ≤ 4 := by
        rw [abs_le] at hc hi_le ⊢; exact ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hcomb : 0 ≤ (1 - b0C) * (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
        2 * Real.cos ((1 / 2 : ℝ) * inner ℝ z δ))) +
      b0C * (∫ δ, ‖chiHat D δ‖ ^ 2 * (1 + Real.cos (inner ℝ z δ) -
        2 * ∫ s in Set.Ioo (0 : ℝ) 1, Real.cos (s * inner ℝ z δ))) :=
    add_nonneg (mul_nonneg hb0_1 hhalf) (mul_nonneg hb0_0 havg)
  refine hcomb.trans_eq ?_
  rw [← integral_const_mul (1 - b0C), ← integral_const_mul b0C,
    ← integral_add (h1_int.const_mul (1 - b0C)) (h2_int.const_mul b0C)]
  refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
  dsimp only [Pi.add_apply]; unfold Esigma; ring

end DirichletHalfOrder
