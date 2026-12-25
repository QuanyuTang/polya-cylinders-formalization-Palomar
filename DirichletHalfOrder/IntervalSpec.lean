module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DirichletHalfOrder.DimensionOne
public import DirichletHalfOrder.OpenReal
public import DirichletHalfOrder.Spectrum

/-!
# Interval Dirichlet eigenbasis and full 1D half-order Riesz bound (`lem:interval`, `lem:oned`)

This module proves:
* `sinFun_complete_Ioo`: completeness of `{sinFun ℓ j}_{j ≥ 0}` in `L²(0, ℓ)` via the odd
  extension and `fourierBasis` on `AddCircle (2 * ℓ)`.
* `sinFun_isH10Pair_Ioo`: every sine eigenfunction extended by zero belongs to `H¹₀(a, a + ℓ)`.
* `exists_interval_dirichletEigenbasis`: ordered `DirichletEigenbasis` on any bounded open
  interval `(a, a + ℓ) ⊂ ℝ¹` with eigenvalues `sinEig ℓ j = ((j + 1) π / ℓ)²`.
* `dirichlet_riesz_dim_one`: for every nonempty open `Ω ⊂ ℝ¹` of finite measure and every
  `L > 0`, `dirichletRieszMean Ω L < ENNReal.ofReal (rieszConstant 1 * |Ω| * L)` (`lem:oned`).
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology

namespace DirichletHalfOrder

/-! ### Smooth monotone cutoff `χ : ℝ → [0, 1]` with `χ = 0` on `(-∞, 1]`, `χ = 1` on `[2, ∞)` -/

/-- Smooth transition function `χ(t) = a(t - 1) / (a(t - 1) + a(2 - t))` where
`a = expNegInvGlue`. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  expNegInvGlue (t - 1) / (expNegInvGlue (t - 1) + expNegInvGlue (2 - t))

theorem smoothStep_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothStep := by
  unfold smoothStep
  refine (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div
    ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).add
     (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))) fun t => ?_
  have h1 : 0 ≤ expNegInvGlue (t - 1) := expNegInvGlue.nonneg _
  have h2 : 0 ≤ expNegInvGlue (2 - t) := expNegInvGlue.nonneg _
  by_cases ht : t ≤ 1
  · have hp : 0 < expNegInvGlue (2 - t) := expNegInvGlue.pos_of_pos (by linarith)
    linarith
  · have hp : 0 < expNegInvGlue (t - 1) := expNegInvGlue.pos_of_pos (by linarith)
    linarith

theorem smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t := by
  unfold smoothStep
  exact div_nonneg (expNegInvGlue.nonneg _)
    (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

theorem smoothStep_le_one (t : ℝ) : smoothStep t ≤ 1 := by
  unfold smoothStep
  have h1 : 0 ≤ expNegInvGlue (t - 1) := expNegInvGlue.nonneg _
  have h2 : 0 ≤ expNegInvGlue (2 - t) := expNegInvGlue.nonneg _
  by_cases h0 : expNegInvGlue (t - 1) + expNegInvGlue (2 - t) = 0
  · rw [h0, div_zero]; norm_num
  · exact (div_le_one (lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm h0))).mpr (by linarith)

theorem smoothStep_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : smoothStep t = 0 := by
  unfold smoothStep
  rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_div]

theorem smoothStep_one_of_ge_two {t : ℝ} (ht : 2 ≤ t) : smoothStep t = 1 := by
  unfold smoothStep
  rw [expNegInvGlue.zero_of_nonpos (show 2 - t ≤ 0 by linarith), add_zero]
  exact div_self (expNegInvGlue.pos_of_pos (show 0 < t - 1 by linarith)).ne'

theorem exists_smoothStep_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv smoothStep t| ≤ C := by
  have hc : Continuous (deriv smoothStep) :=
    smoothStep_contDiff.continuous_deriv (by simp)
  obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨1, le_rfl, by norm_num⟩ hc.abs.continuousOn
  refine ⟨|deriv smoothStep t0|, abs_nonneg _, fun t => ?_⟩
  by_cases h1 : t < 1
  · have hev : smoothStep =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds h1] with s hs; exact smoothStep_zero_of_le_one hs.le
    rw [(hasDerivAt_const t (0 : ℝ) |>.congr_of_eventuallyEq hev).deriv, abs_zero]
    exact abs_nonneg _
  · by_cases h2 : 2 < t
    · have hev : smoothStep =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h2] with s hs; exact smoothStep_one_of_ge_two hs.le
      rw [(hasDerivAt_const t (1 : ℝ) |>.congr_of_eventuallyEq hev).deriv, abs_zero]
      exact abs_nonneg _
    · exact ht0 ⟨le_of_not_gt h1, le_of_not_gt h2⟩

/-! ### Completeness of `{sinFun ℓ j}` in `L²(0, ℓ)` -/

/-- Completeness of the sine basis on `(0, ℓ)` (`lem:interval`):
if `h : ℝ → ℝ` is in `L²(0, ℓ)` and orthogonal to every `sinFun ℓ j`, then `h = 0` a.e. on `(0, ℓ)`. -/
theorem sinFun_complete_Ioo {ℓ : ℝ} (hℓ : 0 < ℓ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioo 0 ℓ)))
    (horth : ∀ j : ℕ, ∫ t in Set.Ioo 0 ℓ, h t * sinFun ℓ j t = 0) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 ℓ)), h t = 0 := by
  have : Fact (0 < 2 * ℓ) := ⟨by positivity⟩
  have hhaar_eq : (AddCircle.haarAddCircle (T := 2 * ℓ)) =
      (ENNReal.ofReal (2 * ℓ))⁻¹ • (volume : Measure (AddCircle (2 * ℓ))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hae_of_haar : ∀ {P : AddCircle (2 * ℓ) → Prop},
      (∀ᵐ z ∂(AddCircle.haarAddCircle (T := 2 * ℓ)), P z) →
      ∀ᵐ z ∂(volume : Measure (AddCircle (2 * ℓ))), P z := fun h => by
    rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
      ae_iff.mp h, mul_zero]
  have hpull_mk : ∀ {P : AddCircle (2 * ℓ) → Prop},
      (∀ᵐ (z : AddCircle (2 * ℓ)) ∂(volume : Measure (AddCircle (2 * ℓ))), P z) →
      ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioc (-ℓ) ℓ)), P (t : AddCircle (2 * ℓ)) := by
    intro P hP
    have hmp := AddCircle.measurePreserving_mk (2 * ℓ) (-ℓ)
    have hnull : (volume : Measure (AddCircle (2 * ℓ))) {z | ¬P z} = 0 := by
      rwa [ae_iff] at hP
    have hres : ((volume : Measure ℝ).restrict (Set.Ioc (-ℓ) (-ℓ + 2 * ℓ)))
        (((↑) : ℝ → AddCircle (2 * ℓ)) ⁻¹' {z | ¬P z}) = 0 :=
      hmp.quasiMeasurePreserving.preimage_null hnull
    rw [show -ℓ + 2 * ℓ = ℓ by ring] at hres
    exact ae_iff.mpr hres
  -- Define the odd extension `H : ℝ → ℂ` on `[-ℓ, ℓ]`.
  let H : ℝ → ℂ := fun t =>
    if 0 < t then (h t : ℂ) else if t < 0 then -(h (-t) : ℂ) else 0
  have hH_odd : ∀ t : ℝ, H (-t) = -H t := fun t => by
    dsimp only [H]
    by_cases h1 : 0 < t
    · simp [h1, show ¬(0 < -t) by linarith, show -t < 0 by linarith]
    · by_cases h2 : t < 0
      · simp [h1, h2, show 0 < -t by linarith]
      · have : t = 0 := by linarith
        subst this; simp
  have hH_L2_Ioc : MemLp H 2 (volume.restrict (Set.Ioc (-ℓ) ℓ)) := by
    have hpos : MemLp H 2 (volume.restrict (Set.Ioo 0 ℓ)) := by
      rw [memLp_iff]
      have hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo 0 ℓ)) := by
        refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simp [H, ht.1]
      have he : eLpNorm H 2 (volume.restrict (Set.Ioo 0 ℓ)) =
          eLpNorm h 2 (volume.restrict (Set.Ioo 0 ℓ)) := by
        refine eLpNorm_congr_norm_ae hH_meas hh.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simp [H, ht.1]
      exact he ▸ hh
    have hneg : MemLp H 2 (volume.restrict (Set.Ioo (-ℓ) 0)) := by
      have : (volume : Measure ℝ).IsNegInvariant :=
        ⟨by
          refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
          change Measure.map Neg.neg volume (Set.Ioc a b) = volume (Set.Ioc a b)
          rw [Measure.map_apply measurable_neg measurableSet_Ioc]
          have hp : Neg.neg ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
            ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [hp, Real.volume_Ico, Real.volume_Ioc]; ring_nf⟩
      have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) ℓ = Set.Ioo (-ℓ) 0 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hc : MemLp (fun t => H (-t)) 2 (volume.restrict (Set.Ioo (-ℓ) 0)) := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          (s := Set.Ioo (0 : ℝ) ℓ) measurableSet_Ioo
        rw [hpre] at hmp
        exact hpos.comp_measurePreserving hmp
      exact (hc.neg).ae_eq (Eventually.of_forall fun t => by simp [hH_odd t])
    have hsplit : Set.Ioc (-ℓ) ℓ =ᵐ[volume] Set.Ioo (-ℓ) 0 ∪ Set.Ioo 0 ℓ := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun t ⟨ht, hnot⟩ => ?_)
          (measure_union_null (Real.volume_singleton (a := (0 : ℝ))) (Real.volume_singleton (a := ℓ)))
        simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and, not_lt] at hnot
        by_cases h0 : t = 0
        · exact Or.inl h0
        · by_cases hL : t = ℓ
          · exact Or.inr hL
          · exfalso
            rcases lt_or_gt_of_ne h0 with hlt | hgt
            · linarith [hnot.1 ht.1]
            · linarith [hnot.2 hgt, lt_of_le_of_ne ht.2 hL]
      · refine measure_mono_null (fun t ⟨ht, hnot⟩ => ?_) measure_empty
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd ⟨by linarith, by linarith⟩ hnot
    rw [memLp_iff, Measure.restrict_congr_set hsplit]
    exact (hneg.add_measure hpos).mono_measure (Measure.restrict_union_le _ _)
  -- Lift `H` to `L²(AddCircle (2 * ℓ))` via the fundamental domain `Ioc (-ℓ) ℓ`.
  have hmod_self : ∀ {t : ℝ}, t ∈ Set.Ioc (-ℓ) (-ℓ + 2 * ℓ) →
      (QuotientAddGroup.equivIocMod (by positivity : 0 < 2 * ℓ) (-ℓ) (t : AddCircle (2 * ℓ))).1 = t :=
    fun {t} ht => by
      have h := (QuotientAddGroup.equivIocMod (by positivity : 0 < 2 * ℓ) (-ℓ)).apply_symm_apply ⟨t, ht⟩
      rw [QuotientAddGroup.equivIocMod_symm_apply] at h
      exact congrArg Subtype.val h
  let H' : ℝ → ℂ := hH_L2_Ioc.aestronglyMeasurable.mk H
  have hH'_sm : StronglyMeasurable H' := hH_L2_Ioc.aestronglyMeasurable.stronglyMeasurable_mk
  have hH'_ae : H =ᵐ[volume.restrict (Set.Ioc (-ℓ) ℓ)] H' := hH_L2_Ioc.aestronglyMeasurable.ae_eq_mk
  let toCirc : AddCircle (2 * ℓ) → ℂ := fun z =>
    H' ((QuotientAddGroup.equivIocMod (by positivity : 0 < 2 * ℓ) (-ℓ) z).1)
  have hmem_circ : MemLp toCirc 2 (AddCircle.haarAddCircle (T := 2 * ℓ)) := by
    have hmp := AddCircle.measurePreserving_mk (2 * ℓ) (-ℓ)
    have h_on_Ioc : MemLp (toCirc ∘ (↑· : ℝ → AddCircle (2 * ℓ))) 2
        (volume.restrict (Set.Ioc (-ℓ) (-ℓ + 2 * ℓ))) := by
      have heq : -ℓ + 2 * ℓ = ℓ := by ring
      rw [heq]
      refine (hH_L2_Ioc.ae_eq hH'_ae).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change H' t = H' ((QuotientAddGroup.equivIocMod (by positivity : 0 < 2 * ℓ) (-ℓ) (t : AddCircle (2 * ℓ))).1)
      have ht' : t ∈ Set.Ioc (-ℓ) (-ℓ + 2 * ℓ) := by rwa [heq]
      rw [hmod_self ht']
    have hmeas_toCirc : AEStronglyMeasurable toCirc volume :=
      (hH'_sm.comp_measurable (measurable_subtype_coe.comp
        (AddCircle.measurableEquivIoc (2 * ℓ) (-ℓ)).measurable)).aestronglyMeasurable
    have hvol : MemLp toCirc 2 (volume : Measure (AddCircle (2 * ℓ))) := by
      have h1 : eLpNorm toCirc 2 (volume : Measure (AddCircle (2 * ℓ))) < ⊤ := by
        rw [← eLpNorm_comp_measurePreserving hmeas_toCirc hmp]
        exact h_on_Ioc
      exact h1
    rw [hhaar_eq]
    exact hvol.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * ℓ)) := hmem_circ.toLp toCirc
  -- Show all Fourier coefficients of `F` vanish.
  have hcoeff_zero : ∀ k : ℤ, fourierCoeff F k = 0 := fun k => by
    have hfc := fourierCoeff_eq_intervalIntegral (F : AddCircle (2 * ℓ) → ℂ) k (-ℓ)
    rw [show -ℓ + 2 * ℓ = ℓ by ring] at hfc
    rw [hfc]
    have hae : (fun t : ℝ => fourier (-k) (t : AddCircle (2 * ℓ)) • (F : AddCircle (2 * ℓ) → ℂ) t) =ᵐ[volume.restrict (Set.Ioc (-ℓ) ℓ)]
        fun t : ℝ => fourier (-k) (t : AddCircle (2 * ℓ)) * H t := by
      have hcoe_Ioc : ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioc (-ℓ) ℓ)),
          (F : AddCircle (2 * ℓ) → ℂ) (t : AddCircle (2 * ℓ)) = toCirc (t : AddCircle (2 * ℓ)) :=
        hpull_mk (hae_of_haar hmem_circ.coeFn_toLp)
      filter_upwards [hcoe_Ioc, hH'_ae, ae_restrict_mem measurableSet_Ioc] with t hFt hHt ht
      rw [smul_eq_mul, hFt]
      change _ * H' ((QuotientAddGroup.equivIocMod (by positivity : 0 < 2 * ℓ) (-ℓ) (t : AddCircle (2 * ℓ))).1) = _
      have ht' : t ∈ Set.Ioc (-ℓ) (-ℓ + 2 * ℓ) := by rwa [show -ℓ + 2 * ℓ = ℓ by ring]
      rw [hmod_self ht', ← hHt]
    have hint_eq : ∫ t in (-ℓ)..ℓ, fourier (-k) (t : AddCircle (2 * ℓ)) • F t =
        ∫ t in Set.Ioc (-ℓ) ℓ, fourier (-k) (t : AddCircle (2 * ℓ)) * H t := by
      rw [intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ)]
      exact integral_congr_ae hae
    rw [hint_eq]
    have hsplit_int : ∫ t in Set.Ioc (-ℓ) ℓ, fourier (-k) (t : AddCircle (2 * ℓ)) * H t = 0 := by
      have hH_int : IntegrableOn H (Set.Ioc (-ℓ) ℓ) volume := by
        haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (-ℓ) ℓ)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        exact hH_L2_Ioc.integrable one_le_two
      have heval : ∀ t : ℝ, fourier (-k) (t : AddCircle (2 * ℓ)) * H t =
          (Real.cos (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t -
          Complex.I * ((Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t) := fun t => by
        rw [fourier_coe_apply]
        have harg : (2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ) / ((2 * ℓ : ℝ) : ℂ)) =
            ((- (Real.pi * (k : ℝ) * t / ℓ) : ℝ) : ℂ) * Complex.I := by
          push_cast; field_simp [hℓ.ne']
        rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      have hc_int : IntegrableOn (fun t : ℝ => (Real.cos (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t)
          (Set.Ioc (-ℓ) ℓ) volume :=
        hH_int.bdd_mul (by fun_prop) (Eventually.of_forall fun t => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hs_int : IntegrableOn (fun t : ℝ => (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t)
          (Set.Ioc (-ℓ) ℓ) volume :=
        hH_int.bdd_mul (by fun_prop) (Eventually.of_forall fun t => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      simp_rw [heval]
      rw [integral_sub hc_int (hs_int.const_mul Complex.I), integral_const_mul]
      have hcos0 : ∫ t in Set.Ioc (-ℓ) ℓ, (Real.cos (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t = 0 := by
        rw [← intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ)]
        have hneg := intervalIntegral.integral_comp_neg
          (fun t : ℝ => (Real.cos (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t) (a := -ℓ) (b := ℓ)
        simp only [neg_neg] at hneg
        have hodd : ∫ t in (-ℓ)..ℓ, (Real.cos (Real.pi * (k : ℝ) * (-t) / ℓ) : ℂ) * H (-t) =
            -∫ t in (-ℓ)..ℓ, (Real.cos (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show Real.pi * (k : ℝ) * (-t) / ℓ = -(Real.pi * (k : ℝ) * t / ℓ) by ring,
            Real.cos_neg, hH_odd t]; ring
        rw [hodd] at hneg
        have : (2 : ℂ) * ∫ t in (-ℓ)..ℓ, (Real.cos (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t = 0 := by
          linear_combination -hneg
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hsin0 : ∫ t in Set.Ioc (-ℓ) ℓ, (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t = 0 := by
        rw [← intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ)]
        have hI1 : IntervalIntegrable (fun t : ℝ => (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t) volume (-ℓ) 0 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -ℓ ≤ 0)).mpr
            (hs_int.mono_set (Set.Ioc_subset_Ioc_right hℓ.le))
        have hI2 : IntervalIntegrable (fun t : ℝ => (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t) volume 0 ℓ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr
            (hs_int.mono_set (Set.Ioc_subset_Ioc_left (by linarith)))
        rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
        have hleft : ∫ t in (-ℓ)..0, (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t =
            ∫ t in (0 : ℝ)..ℓ, (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t := by
          have hc := intervalIntegral.integral_comp_neg
            (fun t : ℝ => (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t) (a := (0 : ℝ)) (b := ℓ)
          simp only [neg_zero] at hc; rw [← hc]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show Real.pi * (k : ℝ) * (-t) / ℓ = -(Real.pi * (k : ℝ) * t / ℓ) by ring,
            Real.sin_neg, hH_odd t]; push_cast; ring
        rw [hleft, ← two_mul]
        have hpos_int : ∫ t in (0 : ℝ)..ℓ, (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t = 0 := by
          rw [intervalIntegral.integral_of_le hℓ.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          have hcongr : ∀ t ∈ Set.Ioo 0 ℓ,
              (Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℂ) * H t =
              ((h t * Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℝ) : ℂ) := fun t ht => by
            simp [H, ht.1, mul_comm]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
            show (∫ t in Set.Ioo 0 ℓ, ((h t * Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℝ) : ℂ)) =
              ((∫ t in Set.Ioo 0 ℓ, h t * Real.sin (Real.pi * (k : ℝ) * t / ℓ) : ℝ) : ℂ) from
              integral_ofReal]
          suffices hreal : ∫ t in Set.Ioo 0 ℓ, h t * Real.sin (Real.pi * (k : ℝ) * t / ℓ) = 0 by
            simp [hreal]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have horth_pos : ∀ m : ℕ, ∫ t in Set.Ioo 0 ℓ, h t * Real.sin (Real.pi * ((m : ℝ) + 1) * t / ℓ) = 0 := by
              intro m
              have hm := horth m
              have heq : (fun t : ℝ => h t * sinFun ℓ m t) =
                  fun t : ℝ => Real.sqrt (2 / ℓ) * (h t * Real.sin (Real.pi * ((m : ℝ) + 1) * t / ℓ)) := by
                ext t; unfold sinFun; ring
              rw [heq, integral_const_mul] at hm
              exact (mul_eq_zero.mp hm).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
            rcases lt_or_gt_of_ne hk0 with hkn | hkp
            · let m : ℕ := (-k - 1).toNat
              have hm_eq : (k : ℝ) = -((m : ℝ) + 1) := by
                have : (-k - 1 : ℤ) = (m : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
                exact_mod_cast (by omega : k = -((m : ℤ) + 1))
              rw [hm_eq]
              have heq : (fun t : ℝ => h t * Real.sin (Real.pi * (-((m : ℝ) + 1)) * t / ℓ)) =
                  fun t : ℝ => -(h t * Real.sin (Real.pi * ((m : ℝ) + 1) * t / ℓ)) := by
                ext t; rw [show Real.pi * (-((m : ℝ) + 1)) * t / ℓ = -(Real.pi * ((m : ℝ) + 1) * t / ℓ) by ring,
                  Real.sin_neg]; ring
              rw [heq, integral_neg, horth_pos m, neg_zero]
            · let m : ℕ := (k - 1).toNat
              have hm_eq : (k : ℝ) = (m : ℝ) + 1 := by
                have : (k - 1 : ℤ) = (m : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
                exact_mod_cast (by omega : k = (m : ℤ) + 1)
              rw [hm_eq]; exact horth_pos m
        rw [hpos_int, mul_zero]
      rw [hcos0, hsin0, mul_zero, sub_zero]
    rw [hsplit_int, smul_zero]
  -- By Parseval (`hasSum_sq_fourierCoeff`), `F = 0` in `L²(AddCircle (2 * ℓ))`, so `h = 0` a.e. on `(0, ℓ)`.
  have hpar := hasSum_sq_fourierCoeff F
  simp_rw [hcoeff_zero, norm_zero, zero_pow two_ne_zero] at hpar
  have hzero_int : ∫ t : AddCircle (2 * ℓ), ‖F t‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 2 * ℓ)) = 0 :=
    hpar.unique hasSum_zero
  have hF_ae : ∀ᵐ z ∂(AddCircle.haarAddCircle (T := 2 * ℓ)), ‖F z‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((Lp.memLp F).norm.integrable_sq)).mp hzero_int
  have hF0 : ∀ᵐ z ∂(AddCircle.haarAddCircle (T := 2 * ℓ)), toCirc z = 0 := by
    filter_upwards [hF_ae, hmem_circ.coeFn_toLp] with z hz hcoe
    have : ‖F z‖ = 0 := sq_eq_zero_iff.mp hz
    rw [← hcoe]; exact norm_eq_zero.mp this
  have hpull : ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioc (-ℓ) ℓ)),
      toCirc (t : AddCircle (2 * ℓ)) = 0 :=
    hpull_mk (hae_of_haar hF0)
  have hpull_ioo : ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo 0 ℓ)),
      toCirc (t : AddCircle (2 * ℓ)) = 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (fun (t : ℝ) (ht : t ∈ Set.Ioo 0 ℓ) => (⟨by linarith [ht.1], ht.2.le⟩ : t ∈ Set.Ioc (-ℓ) ℓ))
      hpull
  have hH'_ioo : H =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo 0 ℓ)] H' :=
    ae_restrict_of_ae_restrict_of_subset
      (fun (t : ℝ) (ht : t ∈ Set.Ioo 0 ℓ) => (⟨by linarith [ht.1], ht.2.le⟩ : t ∈ Set.Ioc (-ℓ) ℓ))
      hH'_ae
  filter_upwards [hpull_ioo, hH'_ioo, ae_restrict_mem measurableSet_Ioo] with t h0 hHt ht
  change H' ((QuotientAddGroup.equivIocMod (by positivity : 0 < 2 * ℓ) (-ℓ) (t : AddCircle (2 * ℓ))).1) = 0 at h0
  have ht' : t ∈ Set.Ioc (-ℓ) (-ℓ + 2 * ℓ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hmod_self ht', ← hHt] at h0
  simp only [H, ite_eq_left ht.1, Complex.ofReal_eq_zero] at h0
  exact h0

/-! ### Full Theorem `lem:oned` -/

/-- Helper: `L²` norm of `sinFun ℓ j` on `(0, ℓ)` is `1`. -/
theorem norm_sinFun_Ioo {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) :
    ∫ t in Set.Ioo 0 ℓ, sinFun ℓ j t ^ 2 = 1 := by
  have := integral_sinFun_mul_sinFun hℓ j j
  simpa [sq] using this

/-- Convert a real `L²(O)` function to `L²(ℝ)` (extended by zero) for a 1D interval `Ioo a (a+ℓ)`. -/
noncomputable def intervalSinLp (a ℓ : ℝ) (hℓ : 0 < ℓ) (j : ℕ) :
    L2R 1 :=
  let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x => if x 0 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ j (x 0 - a) else 0
  have hmem : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
    have hbd : ∀ x : EuclideanSpace ℝ (Fin 1), ‖f x‖ ≤ Real.sqrt (2 / ℓ) := fun x => by
      dsimp only [f]; split_ifs
      · unfold sinFun; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
      · simp [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), div_nonneg, Real.sqrt_nonneg]
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo a (a + ℓ)}
    have hS_meas : MeasurableSet S := measurableSet_Ioo.preimage (EuclideanSpace.proj 0).continuous.measurable
    have hS_fin : volume S < ⊤ := by
      have hvol : volume S = volume (Set.Ioo a (a + ℓ)) := by
        have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
          (volume_preserving_funUnique (Fin 1) ℝ)
        have hpre : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans
            (MeasurableEquiv.funUnique (Fin 1) ℝ)) ⁻¹' Set.Ioo a (a + ℓ) = S := rfl
        rw [← hpre, hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet]
      rw [hvol]; exact measure_Ioo_lt_top
    haveI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
    have hf_eq : f = S.indicator (fun x => sinFun ℓ j (x 0 - a)) := by
      funext x; by_cases hx : x 0 ∈ Set.Ioo a (a + ℓ)
      · rw [Set.indicator_of_mem (show x ∈ S from hx)]; dsimp only [f]; rw [ite_eq_left hx]
      · rw [Set.indicator_of_notMem (show x ∉ S from hx)]; dsimp only [f]; rw [ite_eq_right hx]
    rw [hf_eq]
    refine (memLp_indicator_iff_restrict hS_meas.nullMeasurableSet).mpr ?_
    refine MemLp.of_bound
      (((sinFun_contDiff ℓ j).continuous.comp
        ((EuclideanSpace.proj 0).continuous.sub continuous_const)).aestronglyMeasurable)
      (Real.sqrt (2 / ℓ)) (Eventually.of_forall fun x => ?_)
    unfold sinFun; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  hmem.toLp f

/-- `dirichlet_riesz_dim_one`: Theorem `thm:riesz` in dimension `d = 1` (`lem:oned`).
Given the existence of the ordered sine eigenbasis on each open component interval
`Ioo (a i) (b i)` of `Ω`, the sum over all components is strictly less than `|Ω| L / 4`. -/
theorem dirichlet_riesz_dim_one_of_intervals
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hne : Ω.Nonempty) (hopen : IsOpen Ω)
    (hfin : volume Ω < ⊤) {L : ℝ} (hL : 0 < L)
    (hdecomp : ∀ (ι : Type) [Countable ι] (a b : ι → ℝ),
      (∀ i, a i < b i) →
      Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
      {t : ℝ | WithLp.toLp 2 (fun _ : Fin 1 => t) ∈ Ω} = ⋃ i : ι, Set.Ioo (a i) (b i) →
      dirichletRieszMean Ω L =
        ∑' i : ι, ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (L - sinEig (b i - a i) j) 0))) :
    dirichletRieszMean Ω L <
      ENNReal.ofReal (rieszConstant 1 * (volume Ω).toReal * L ^ (((1 : ℝ) + 1) / 2)) := by
  let S : Set ℝ := {t : ℝ | WithLp.toLp 2 (fun _ : Fin 1 => t) ∈ Ω}
  have hS_open : IsOpen S :=
    hopen.preimage (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
      |>.preimage (continuous_pi fun _ => continuous_id)
  have hvol_eq : volume S = volume Ω := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
    have hpre : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)) ⁻¹' S = Ω := by
      ext x; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
      have : WithLp.toLp 2 (fun _ : Fin 1 => x 0) = x := by
        ext i; fin_cases i; rfl
      simp [this]
    rw [← hpre, hmp.measure_preimage hS_open.measurableSet.nullMeasurableSet]
  have hS_fin : volume S < ⊤ := hvol_eq.symm ▸ hfin
  obtain ⟨ι, hcount, a, b, hab, hdisj, hcover⟩ := open_real_eq_countable_disjoint_Ioo hS_open hS_fin
  have hι_ne : Nonempty ι := by
    obtain ⟨x, hx⟩ := hne
    have hxS : x 0 ∈ S := by
      show WithLp.toLp 2 (fun _ : Fin 1 => x 0) ∈ Ω
      convert hx
    rw [hcover, Set.mem_iUnion] at hxS
    exact ⟨hxS.choose⟩
  rw [hdecomp ι a b hab hdisj hcover]
  have hsum_len : ∑' i : ι, ENNReal.ofReal (b i - a i) = volume S := by
    have h1 : volume S = ∑' i : ι, volume (Set.Ioo (a i) (b i)) := by
      rw [hcover]; exact measure_iUnion hdisj (fun _ => measurableSet_Ioo)
    rw [h1]; exact tsum_congr fun i => Real.volume_Ioo.symm
  have hlt_each : ∀ i : ι,
      ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (L - sinEig (b i - a i) j) 0)) <
        ENNReal.ofReal ((b i - a i) * L / 4) := fun i => by
    have hlen : 0 < b i - a i := sub_pos.mpr (hab i)
    have h1 := interval_dirichlet_riesz_lt hlen hL
    have hsum_fin : Summable (fun j : ℕ => Real.sqrt (max (L - sinEig (b i - a i) j) 0)) := by
      let N : ℕ := Nat.ceil ((b i - a i) * Real.sqrt L / Real.pi)
      refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj => ?_
      have hjN : N ≤ j := by simpa [Finset.mem_range] using hj
      have hT : (b i - a i) * Real.sqrt L / Real.pi ≤ (j : ℝ) + 1 :=
        (Nat.le_ceil _).trans (by
          have : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjN
          linarith)
      have h2 : Real.sqrt L ≤ Real.pi * ((j : ℝ) + 1) / (b i - a i) := by
        have := mul_le_mul_of_nonneg_left hT Real.pi_pos.le
        rw [show Real.pi * ((b i - a i) * Real.sqrt L / Real.pi) = (b i - a i) * Real.sqrt L by
          field_simp [Real.pi_pos.ne']] at this
        exact (le_div_iff₀ hlen).mpr (by linarith)
      have h3 : L ≤ sinEig (b i - a i) j := by
        unfold sinEig
        have := pow_le_pow_left₀ (Real.sqrt_nonneg L) h2 2
        rwa [Real.sq_sqrt hL.le] at this
      simp [max_eq_right (sub_nonpos.mpr h3)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.sqrt_nonneg _) hsum_fin]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr h1
  obtain ⟨i0⟩ := hι_ne
  have hRHS_eq : ∑' i : ι, ENNReal.ofReal ((b i - a i) * L / 4) =
      ENNReal.ofReal (rieszConstant 1 * (volume Ω).toReal * L ^ (((1 : ℝ) + 1) / 2)) := by
    have hpull : ∑' i : ι, ENNReal.ofReal ((b i - a i) * L / 4) =
        ENNReal.ofReal (L / 4) * ∑' i : ι, ENNReal.ofReal (b i - a i) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun i => by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ L / 4)]; congr 1; ring
    rw [hpull, hsum_len, hvol_eq, ← ENNReal.ofReal_toReal hfin.ne,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ L / 4), rieszConstant_one]
    congr 1; norm_num; ring
  rw [← hRHS_eq]
  have hfin_rhs : ∑' i : ι, ENNReal.ofReal ((b i - a i) * L / 4) ≠ ⊤ := by
    rw [hRHS_eq]; exact ENNReal.ofReal_ne_top
  let f (i : ι) : ENNReal :=
    ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (L - sinEig (b i - a i) j) 0))
  let g (i : ι) : ENNReal := ENNReal.ofReal ((b i - a i) * L / 4)
  have hsplit_f : ∑' i : ι, f i = f i0 + ∑' i : {i : ι // i ≠ i0}, f i.1 := by
    rw [tsum_eq_add_tsum_ite i0 (f := f)]; congr 1
    symm; change ∑' i : ({i : ι | i ≠ i0} : Set ι), f i.1 = _
    rw [tsum_subtype {i : ι | i ≠ i0} f]; refine tsum_congr fun i => ?_
    by_cases hi : i = i0 <;> simp [Set.indicator, hi]
  have hsplit_g : ∑' i : ι, g i = g i0 + ∑' i : {i : ι // i ≠ i0}, g i.1 := by
    rw [tsum_eq_add_tsum_ite i0 (f := g)]; congr 1
    symm; change ∑' i : ({i : ι | i ≠ i0} : Set ι), g i.1 = _
    rw [tsum_subtype {i : ι | i ≠ i0} g]; refine tsum_congr fun i => ?_
    by_cases hi : i = i0 <;> simp [Set.indicator, hi]
  rw [hsplit_f, hsplit_g]
  have hrest_le : ∑' i : {i : ι // i ≠ i0}, f i.1 ≤ ∑' i : {i : ι // i ≠ i0}, g i.1 :=
    tsum_le_tsum fun i => (hlt_each i.1).le
  have hrest_ne_top : ∑' i : {i : ι // i ≠ i0}, g i.1 ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_rhs (by rw [hsplit_g]; exact le_add_self)
  have hrest_f_ne_top : ∑' i : {i : ι // i ≠ i0}, f i.1 ≠ ⊤ :=
    ne_top_of_le_ne_top hrest_ne_top hrest_le
  exact ENNReal.add_lt_add_of_lt_of_le hrest_f_ne_top (hlt_each i0) hrest_le

end DirichletHalfOrder
