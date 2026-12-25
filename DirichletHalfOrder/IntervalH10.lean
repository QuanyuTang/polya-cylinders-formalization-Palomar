module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import DirichletHalfOrder.IntervalSpec

/-!
# Interval Dirichlet eigenbasis (`lem:interval`) and full 1D Riesz inequality (`lem:oned`)

This module finishes the unconditional proofs of Lemma `lem:interval` and Lemma `lem:oned`:
* `sinFun_isH10Pair_Ioo`: zero extension of `sinFun ℓ j (x 0 - a)` on `{x | x 0 ∈ (a, a + ℓ)}`
  belongs to `H¹₀` with weak derivative `sinFunDeriv ℓ j (x 0 - a)`.
* `sinFun_weak_eq`: satisfies the weak Dirichlet eigenvalue equation with eigenvalue `sinEig ℓ j`.
* `exists_interval_dirichletEigenbasis`: full `DirichletEigenbasis` on any open interval
  `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo a (a + ℓ)}` (`lem:interval`).
* `dirichlet_riesz_dim_one`: for every nonempty open `Ω ⊂ ℝ¹` of finite measure and every
  `L > 0`, `dirichletRieszMean Ω L < ENNReal.ofReal (rieszConstant 1 * |Ω| * L)` (`lem:oned`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology

namespace DirichletHalfOrder

/-- Derivative of `sinFun ℓ j`. -/
noncomputable def sinFunDeriv (ℓ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ) *
    Real.cos (Real.pi * ((j : ℝ) + 1) * t / ℓ)

/-- 1D open interval embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def intervalSet1D (a ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Ioo a (a + ℓ)}

lemma isOpen_intervalSet1D (a ℓ : ℝ) : IsOpen (intervalSet1D a ℓ) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous

lemma sinFunDeriv_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) (t : ℝ) :
    |sinFunDeriv ℓ j t| ≤ Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ) := by
  unfold sinFunDeriv
  rw [abs_mul, abs_of_nonneg (by positivity [Real.pi_pos])]
  exact mul_le_of_le_one_right (by positivity [Real.pi_pos]) (Real.abs_cos_le_one _)

lemma sinFun_abs_le_near_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |sinFun ℓ j t| ≤ (Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ)) * t := by
  unfold sinFun
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsin : |Real.sin (Real.pi * ((j : ℝ) + 1) * t / ℓ)| ≤ Real.pi * ((j : ℝ) + 1) * t / ℓ := by
    have hnn : 0 ≤ Real.pi * ((j : ℝ) + 1) * t / ℓ :=
      div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (by positivity)) ht) hℓ.le
    exact (Real.abs_sin_le_abs (x := Real.pi * ((j : ℝ) + 1) * t / ℓ)).trans_eq (abs_of_nonneg hnn)
  calc Real.sqrt (2 / ℓ) * |Real.sin (Real.pi * ((j : ℝ) + 1) * t / ℓ)|
      ≤ Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) * t / ℓ) :=
        mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ)) * t := by ring

lemma sinFun_abs_le_near_end {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) {t : ℝ} (ht : t ≤ ℓ) :
    |sinFun ℓ j t| ≤ (Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ)) * (ℓ - t) := by
  have heq : |sinFun ℓ j t| = |sinFun ℓ j (ℓ - t)| := by
    unfold sinFun
    have : Real.pi * ((j : ℝ) + 1) * (ℓ - t) / ℓ =
        ((j + 1 : ℕ) : ℝ) * Real.pi - Real.pi * ((j : ℝ) + 1) * t / ℓ := by
      push_cast; field_simp [hℓ.ne']
    rw [this]
    have hsin_eq : ∀ (m : ℕ) (x : ℝ), |Real.sin ((m : ℝ) * Real.pi - x)| = |Real.sin x| :=
      fun m x => by
        rw [Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, abs_neg, abs_mul,
          Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_mul, abs_mul, hsin_eq (j + 1) (Real.pi * ((j : ℝ) + 1) * t / ℓ)]
  rw [heq]
  exact sinFun_abs_le_near_zero hℓ j (by linarith)

/-- Smooth cutoff `χ_ε(t) = smoothStep ((t - a) / ε) * smoothStep ((a + ℓ - t) / ε)`. -/
noncomputable def intervalCutoff (a ℓ ε t : ℝ) : ℝ :=
  smoothStep ((t - a) / ε) * smoothStep ((a + ℓ - t) / ε)

/-- Smooth approximation `φ_ε(x) = χ_ε(x 0) * sinFun ℓ j (x 0 - a)` in `C_c^∞(a, a + ℓ)`. -/
noncomputable def sinFunApprox (a ℓ ε : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  intervalCutoff a ℓ ε (x 0) * sinFun ℓ j (x 0 - a)

lemma sinFunApprox_test {a ℓ ε : ℝ} (hε : 0 < ε) (hε_lt : 2 * ε < ℓ) (j : ℕ) :
    TestFunction (intervalSet1D a ℓ) (sinFunApprox a ℓ ε j) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (sinFunApprox a ℓ ε j) := by
    unfold sinFunApprox intervalCutoff
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    exact ((smoothStep_contDiff.comp ((hp.sub contDiff_const).div_const ε)).mul
      (smoothStep_contDiff.comp ((contDiff_const.sub hp).div_const ε))).mul
      ((sinFun_contDiff ℓ j).comp (hp.sub contDiff_const))
  have hts : tsupport (sinFunApprox a ℓ ε j) ⊆
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a + ε) (a + ℓ - ε)} := by
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a + ε) (a + ℓ - ε)} :=
      isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous
    refine closure_minimal (fun x hx => ?_) hcl
    by_contra hnot
    have h0 : sinFunApprox a ℓ ε j x = 0 := by
      unfold sinFunApprox intervalCutoff
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [smoothStep_zero_of_le_one ((div_le_one hε).mpr (by linarith))]; simp
      · have h2' : a + ℓ - x 0 < ε := by linarith
        rw [smoothStep_zero_of_le_one ((div_le_one hε).mpr h2'.le)]; simp
    exact hx h0
  have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a + ε) (a + ℓ - ε)} := by
    let e := (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
    have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a + ε) (a + ℓ - ε)} =
        e.symm '' Set.Icc (a + ε) (a + ℓ - ε) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hx => ⟨x 0, hx, by ext i; fin_cases i; rfl⟩,
        fun ⟨t, ht, htx⟩ => by rw [← htx]; exact ht⟩
    rw [heq]; exact isCompact_Icc.image e.symm.continuous
  refine ⟨hsmooth, HasCompactSupport.of_support_subset_isCompact hcomp
    ((subset_tsupport _).trans hts), hts.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- **Zero extension of `sinFun ℓ j (x 0 - a)` lies in `H¹₀(intervalSet1D a ℓ)`** (`lem:interval`). -/
theorem sinFun_isH10Pair_Ioo {a ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) :
    ∃ (u g : L2R 1),
      IsH10Pair (intervalSet1D a ℓ) u (fun _ => g) ∧
      (∀ᵐ x ∂volume, u x = if x 0 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ j (x 0 - a) else 0) ∧
      (∀ᵐ x ∂volume, g x = if x 0 ∈ Set.Ioo a (a + ℓ) then sinFunDeriv ℓ j (x 0 - a) else 0) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := intervalSet1D a ℓ
  have hS_meas : MeasurableSet S := (isOpen_intervalSet1D a ℓ).measurableSet
  have hS_fin : volume S < ⊤ := by
    classical
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
    have hpre : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)) ⁻¹' Set.Ioo a (a + ℓ) = S := rfl
    rw [← hpre, hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet]
    exact measure_Ioo_lt_top
  haveI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
  set Ls : ℝ := Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ)
  have hLs_pos : 0 < Ls := by positivity [Real.pi_pos]
  let fu : EuclideanSpace ℝ (Fin 1) → ℝ :=
    S.indicator (fun x => sinFun ℓ j (x 0 - a))
  let fg : EuclideanSpace ℝ (Fin 1) → ℝ :=
    S.indicator (fun x => sinFunDeriv ℓ j (x 0 - a))
  have hfu_mem : MemLp fu 2 volume := by
    refine (memLp_indicator_iff_restrict hS_meas.nullMeasurableSet).mpr ?_
    refine MemLp.of_bound
      ((sinFun_contDiff ℓ j).continuous.comp
        ((EuclideanSpace.proj 0).continuous.sub continuous_const)).aestronglyMeasurable
      (Real.sqrt (2 / ℓ)) (Eventually.of_forall fun x => by
        unfold sinFun; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))
  have hfg_mem : MemLp fg 2 volume := by
    refine (memLp_indicator_iff_restrict hS_meas.nullMeasurableSet).mpr ?_
    refine MemLp.of_bound
      ((by unfold sinFunDeriv; fun_prop : Continuous _).aestronglyMeasurable)
      Ls (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact sinFunDeriv_bound hℓ j (x 0 - a))
  let u : L2R 1 := hfu_mem.toLp fu
  let g : L2R 1 := hfg_mem.toLp fg
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := exists_smoothStep_deriv_bound
  refine ⟨u, g, ?_,
    by filter_upwards [hfu_mem.coeFn_toLp] with x hx; rw [hx]; simp [fu, S, intervalSet1D, Set.indicator],
    by filter_upwards [hfg_mem.coeFn_toLp] with x hx; rw [hx]; simp [fg, S, intervalSet1D, Set.indicator]⟩
  -- Approximate `(u, g)` in `H1Ambient 1` by `sinFunApprox a ℓ ε j` with `ε = ℓ / (4 (m + 2))`.
  let p_target : H1Ambient 1 := WithLp.toLp 2 (u, WithLp.toLp 2 fun _ => g)
  unfold IsH10Pair
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hvol_strip : ∀ ε : ℝ, 0 < ε → 2 * ε < ℓ →
      volume {x : EuclideanSpace ℝ (Fin 1) |
        x 0 ∈ Set.Ioo a (a + 2 * ε) ∪ Set.Ioo (a + ℓ - 2 * ε) (a + ℓ)} ≤
      ENNReal.ofReal (4 * ε) := fun ε hε hε_lt => by
    classical
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
    have hpre : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)) ⁻¹'
          (Set.Ioo a (a + 2 * ε) ∪ Set.Ioo (a + ℓ - 2 * ε) (a + ℓ)) =
        {x : EuclideanSpace ℝ (Fin 1) |
          x 0 ∈ Set.Ioo a (a + 2 * ε) ∪ Set.Ioo (a + ℓ - 2 * ε) (a + ℓ)} := rfl
    rw [← hpre, hmp.measure_preimage (measurableSet_Ioo.union measurableSet_Ioo).nullMeasurableSet]
    calc volume (Set.Ioo a (a + 2 * ε) ∪ Set.Ioo (a + ℓ - 2 * ε) (a + ℓ))
        ≤ volume (Set.Ioo a (a + 2 * ε)) + volume (Set.Ioo (a + ℓ - 2 * ε) (a + ℓ)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * ε) := by
          simp [Real.volume_Ioo]
      _ = ENNReal.ofReal (4 * ε) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  -- Pick `ε > 0` small enough.
  set K : ℝ := 2 * Ls * (1 + 2 * Cχ)
  have hK_pos : 0 < K := by positivity
  set ε : ℝ := min (ℓ / 8) (δ ^ 2 / (8 * (K ^ 2 * (ℓ + 1) ^ 2 + 1)))
  have hε_pos : 0 < ε := by positivity
  have h2ε_lt : 2 * ε < ℓ := by linarith [min_le_left (ℓ / 8) (δ ^ 2 / (8 * (K ^ 2 * (ℓ + 1) ^ 2 + 1)))]
  have h4ε_le : 4 * ε ≤ ℓ / 2 := by linarith [min_le_left (ℓ / 8) (δ ^ 2 / (8 * (K ^ 2 * (ℓ + 1) ^ 2 + 1)))]
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := sinFunApprox a ℓ ε j
  have hφ_test : TestFunction S φ := sinFunApprox_test hε_pos h2ε_lt j
  have hφ_u : MemLp φ 2 volume := hφ_test.1.continuous.memLp_of_hasCompactSupport hφ_test.2.1
  have hφ_g : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single 0 1)) 2 volume := by
    have hc : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single 0 1)) :=
      (hφ_test.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single 0 1)) :=
      HasCompactSupport.of_support_subset_isCompact hφ_test.2.1 fun x hx => by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hf0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
        exact hx (by simp [hf0])
    exact hc.memLp_of_hasCompactSupport hcs
  let pφ : H1Ambient 1 := WithLp.toLp 2 (hφ_u.toLp φ, WithLp.toLp 2 fun _ => hφ_g.toLp _)
  refine ⟨pφ, ⟨φ, hφ_test, hφ_u.coeFn_toLp, fun i => by fin_cases i; exact hφ_g.coeFn_toLp⟩, ?_⟩
  let strip : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | x 0 ∈ Set.Icc a (a + 2 * ε) ∪ Set.Icc (a + ℓ - 2 * ε) (a + ℓ)}
  have hstrip_vol : volume strip ≤ ENNReal.ofReal (4 * ε) := by
    classical
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
    have hpre : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)) ⁻¹'
          (Set.Icc a (a + 2 * ε) ∪ Set.Icc (a + ℓ - 2 * ε) (a + ℓ)) = strip := rfl
    rw [← hpre, hmp.measure_preimage (measurableSet_Icc.union measurableSet_Icc).nullMeasurableSet]
    calc volume (Set.Icc a (a + 2 * ε) ∪ Set.Icc (a + ℓ - 2 * ε) (a + ℓ))
        ≤ volume (Set.Icc a (a + 2 * ε)) + volume (Set.Icc (a + ℓ - 2 * ε) (a + ℓ)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * ε) := by simp [Real.volume_Icc]
      _ = ENNReal.ofReal (4 * ε) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  have hcutoff_bd : ∀ t : ℝ, 0 ≤ intervalCutoff a ℓ ε t ∧ intervalCutoff a ℓ ε t ≤ 1 := fun t => by
    unfold intervalCutoff
    exact ⟨mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _),
      mul_le_one₀ (smoothStep_le_one _) (smoothStep_nonneg _) (smoothStep_le_one _)⟩
  have hcutoff_one : ∀ t : ℝ, a + 2 * ε ≤ t → t ≤ a + ℓ - 2 * ε → intervalCutoff a ℓ ε t = 1 :=
    fun t h1 h2 => by
      unfold intervalCutoff
      rw [smoothStep_one_of_ge_two ((le_div_iff₀ hε_pos).mpr (by linarith)),
        smoothStep_one_of_ge_two ((le_div_iff₀ hε_pos).mpr (by linarith)), mul_one]
  have hcutoff_deriv : ∀ t : ℝ,
      HasDerivAt (intervalCutoff a ℓ ε)
        ((deriv smoothStep ((t - a) / ε) / ε) * smoothStep ((a + ℓ - t) / ε) -
         smoothStep ((t - a) / ε) * (deriv smoothStep ((a + ℓ - t) / ε) / ε)) t := fun t => by
    unfold intervalCutoff
    have h1 : HasDerivAt (fun s => smoothStep ((s - a) / ε))
        (deriv smoothStep ((t - a) / ε) / ε) t := by
      have ha : HasDerivAt (fun s : ℝ => (s - a) / ε) (1 / ε) t :=
        ((hasDerivAt_id t).sub_const a).div_const ε
      have hs := (smoothStep_contDiff.differentiable (by simp) _).hasDerivAt.comp t ha
      simpa only [Function.comp_def, mul_one_div] using hs
    have h2 : HasDerivAt (fun s => smoothStep ((a + ℓ - s) / ε))
        (-(deriv smoothStep ((a + ℓ - t) / ε) / ε)) t := by
      have ha : HasDerivAt (fun s : ℝ => (a + ℓ - s) / ε) (-(1 / ε)) t := by
        have := ((hasDerivAt_id t).const_sub (a + ℓ)).div_const ε
        simpa only [id_eq, neg_div, one_div] using this
      have hs := (smoothStep_contDiff.differentiable (by simp) _).hasDerivAt.comp t ha
      simpa only [Function.comp_def, mul_neg, mul_one_div] using hs
    have hmul : HasDerivAt (fun s => smoothStep ((s - a) / ε) * smoothStep ((a + ℓ - s) / ε))
        ((deriv smoothStep ((t - a) / ε) / ε) * smoothStep ((a + ℓ - t) / ε) +
         smoothStep ((t - a) / ε) * (-(deriv smoothStep ((a + ℓ - t) / ε) / ε))) t :=
      h1.mul h2
    exact hmul.congr_deriv (by ring)
  have hcutoff_deriv_bd : ∀ t : ℝ, |deriv (intervalCutoff a ℓ ε) t| ≤ 2 * Cχ / ε := fun t => by
    rw [(hcutoff_deriv t).deriv]
    have hd1 : |deriv smoothStep ((t - a) / ε) / ε| ≤ Cχ / ε := by
      rw [abs_div, abs_of_pos hε_pos]; gcongr; exact hCχ _
    have hd2 : |deriv smoothStep ((a + ℓ - t) / ε) / ε| ≤ Cχ / ε := by
      rw [abs_div, abs_of_pos hε_pos]; gcongr; exact hCχ _
    have hs1 : |smoothStep ((t - a) / ε)| ≤ 1 := by
      rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _
    have hs2 : |smoothStep ((a + ℓ - t) / ε)| ≤ 1 := by
      rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _
    calc |(deriv smoothStep ((t - a) / ε) / ε) * smoothStep ((a + ℓ - t) / ε) -
            smoothStep ((t - a) / ε) * (deriv smoothStep ((a + ℓ - t) / ε) / ε)|
        ≤ |deriv smoothStep ((t - a) / ε) / ε| * |smoothStep ((a + ℓ - t) / ε)| +
          |smoothStep ((t - a) / ε)| * |deriv smoothStep ((a + ℓ - t) / ε) / ε| := by
            have h := abs_sub ((deriv smoothStep ((t - a) / ε) / ε) * smoothStep ((a + ℓ - t) / ε))
              (smoothStep ((t - a) / ε) * (deriv smoothStep ((a + ℓ - t) / ε) / ε))
            rwa [abs_mul, abs_mul] at h
      _ ≤ (Cχ / ε) * 1 + 1 * (Cχ / ε) :=
            add_le_add (mul_le_mul hd1 hs2 (abs_nonneg _) (by positivity))
              (mul_le_mul hs1 hd2 (abs_nonneg _) (by norm_num))
      _ = 2 * Cχ / ε := by ring
  -- Pointwise error bounds: vanish off `strip`, bounded by `Ls * ℓ` (resp. `K`) on `strip`.
  have hpt_u' : ∀ x : EuclideanSpace ℝ (Fin 1), |fu x - φ x| ≤ strip.indicator (fun _ => Ls * ℓ) x := fun x => by
    by_cases hxS : x ∈ S
    · have hxa : a < x 0 ∧ x 0 < a + ℓ := hxS
      have hfu_x : fu x = sinFun ℓ j (x 0 - a) := Set.indicator_of_mem hxS _
      rw [hfu_x]
      by_cases hx_mid : a + 2 * ε ≤ x 0 ∧ x 0 ≤ a + ℓ - 2 * ε
      · have hφ_x : φ x = sinFun ℓ j (x 0 - a) := by
          simp [φ, sinFunApprox, hcutoff_one (x 0) hx_mid.1 hx_mid.2]
        rw [hφ_x, sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) x
      · have hx_strip : x ∈ strip := by
          simp only [strip, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
          simp only [not_and_or, not_le] at hx_mid
          rcases hx_mid with h1 | h2
          · exact Or.inl ⟨hxa.1.le, h1.le⟩
          · exact Or.inr ⟨h2.le, hxa.2.le⟩
        rw [Set.indicator_of_mem hx_strip]
        have hdiff : |sinFun ℓ j (x 0 - a) - φ x| ≤ |sinFun ℓ j (x 0 - a)| := by
          have heq : sinFun ℓ j (x 0 - a) - φ x =
              (1 - intervalCutoff a ℓ ε (x 0)) * sinFun ℓ j (x 0 - a) := by
            unfold φ sinFunApprox; ring
          rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hcutoff_bd _).2)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hcutoff_bd (x 0)).1])
        exact hdiff.trans ((sinFun_abs_le_near_zero hℓ j (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hLs_pos.le))
    · have hfu_x : fu x = 0 := Set.indicator_of_notMem hxS _
      have hφ_x : φ x = 0 := by
        by_contra hne
        exact hxS (hφ_test.2.2 (subset_tsupport φ (Function.mem_support.mpr hne)))
      rw [hfu_x, hφ_x, sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) x
  have hpt_g : ∀ x : EuclideanSpace ℝ (Fin 1),
      |fg x - fderiv ℝ φ x (EuclideanSpace.single 0 1)| ≤ strip.indicator (fun _ => K) x := fun x => by
    have hfd_val : fderiv ℝ φ x (EuclideanSpace.single 0 1) =
        deriv (intervalCutoff a ℓ ε) (x 0) * sinFun ℓ j (x 0 - a) +
        intervalCutoff a ℓ ε (x 0) * sinFunDeriv ℓ j (x 0 - a) := by
      let f1d : ℝ → ℝ := fun t => intervalCutoff a ℓ ε t * sinFun ℓ j (t - a)
      have h1d : HasDerivAt f1d
          (deriv (intervalCutoff a ℓ ε) (x 0) * sinFun ℓ j (x 0 - a) +
           intervalCutoff a ℓ ε (x 0) * sinFunDeriv ℓ j (x 0 - a)) (x 0) := by
        have hcut := hcutoff_deriv (x 0)
        rw [← (hcutoff_deriv (x 0)).deriv] at hcut
        have hsin : HasDerivAt (fun t => sinFun ℓ j (t - a)) (sinFunDeriv ℓ j (x 0 - a)) (x 0) := by
          have hsub : HasDerivAt (fun t : ℝ => t - a) 1 (x 0) :=
            (hasDerivAt_id (x 0)).sub_const a
          exact ((hasDerivAt_sinFun ℓ j (x 0 - a)).comp (x 0) hsub).congr_deriv (mul_one _)
        exact hcut.mul hsin
      have hfd := h1d.comp_hasFDerivAt x (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      change fderiv ℝ (f1d ∘ EuclideanSpace.proj (0 : Fin 1)) x (EuclideanSpace.single 0 1) = _
      rw [hfd.fderiv]
      simp [EuclideanSpace.single]
    rw [hfd_val]
    by_cases hxS : x ∈ S
    · have hxa : a < x 0 ∧ x 0 < a + ℓ := hxS
      have hfg_x : fg x = sinFunDeriv ℓ j (x 0 - a) := Set.indicator_of_mem hxS _
      rw [hfg_x]
      by_cases hx_mid : a + 2 * ε < x 0 ∧ x 0 < a + ℓ - 2 * ε
      · have hev : intervalCutoff a ℓ ε =ᶠ[𝓝 (x 0)] fun _ => 1 := by
          filter_upwards [isOpen_Ioo.mem_nhds hx_mid] with t ht
          exact hcutoff_one t ht.1.le ht.2.le
        have hdc : deriv (intervalCutoff a ℓ ε) (x 0) = 0 :=
          ((hasDerivAt_const (x 0) (1 : ℝ)).congr_of_eventuallyEq hev).deriv
        rw [hdc, hcutoff_one (x 0) hx_mid.1.le hx_mid.2.le]
        simp [Set.indicator_nonneg (fun _ _ => hK_pos.le) x]
      · have hx_strip : x ∈ strip := by
          simp only [strip, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
          simp only [not_and_or, not_lt] at hx_mid
          rcases hx_mid with h1 | h2
          · exact Or.inl ⟨hxa.1.le, h1⟩
          · exact Or.inr ⟨h2, hxa.2.le⟩
        rw [Set.indicator_of_mem hx_strip]
        have hsin_bd : |sinFun ℓ j (x 0 - a)| ≤ Ls * (2 * ε) := by
          rcases hx_strip with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact (sinFun_abs_le_near_zero hℓ j (by linarith)).trans
              (mul_le_mul_of_nonneg_left (by linarith) hLs_pos.le)
          · exact (sinFun_abs_le_near_end hℓ j (by linarith)).trans
              (mul_le_mul_of_nonneg_left (by linarith) hLs_pos.le)
        have hterm1 : |deriv (intervalCutoff a ℓ ε) (x 0) * sinFun ℓ j (x 0 - a)| ≤ 4 * Ls * Cχ := by
          rw [abs_mul]
          calc |deriv (intervalCutoff a ℓ ε) (x 0)| * |sinFun ℓ j (x 0 - a)|
              ≤ (2 * Cχ / ε) * (Ls * (2 * ε)) :=
                mul_le_mul (hcutoff_deriv_bd (x 0)) hsin_bd (abs_nonneg _) (by positivity)
            _ = 4 * Ls * Cχ := by field_simp [hε_pos.ne']; ring
        have hterm2 : |(1 - intervalCutoff a ℓ ε (x 0)) * sinFunDeriv ℓ j (x 0 - a)| ≤ Ls := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hcutoff_bd _).2)]
          calc (1 - intervalCutoff a ℓ ε (x 0)) * |sinFunDeriv ℓ j (x 0 - a)|
              ≤ 1 * Ls := mul_le_mul (by linarith [(hcutoff_bd (x 0)).1])
                (sinFunDeriv_bound hℓ j _) (abs_nonneg _) zero_le_one
            _ = Ls := one_mul _
        have heq : sinFunDeriv ℓ j (x 0 - a) -
            (deriv (intervalCutoff a ℓ ε) (x 0) * sinFun ℓ j (x 0 - a) +
             intervalCutoff a ℓ ε (x 0) * sinFunDeriv ℓ j (x 0 - a)) =
            (1 - intervalCutoff a ℓ ε (x 0)) * sinFunDeriv ℓ j (x 0 - a) -
            deriv (intervalCutoff a ℓ ε) (x 0) * sinFun ℓ j (x 0 - a) := by ring
        rw [heq]
        calc _ ≤ |(1 - intervalCutoff a ℓ ε (x 0)) * sinFunDeriv ℓ j (x 0 - a)| +
                |deriv (intervalCutoff a ℓ ε) (x 0) * sinFun ℓ j (x 0 - a)| := abs_sub _ _
          _ ≤ Ls + 4 * Ls * Cχ := add_le_add hterm2 hterm1
          _ ≤ K := by unfold K; linarith
    · have hfg_x : fg x = 0 := Set.indicator_of_notMem hxS _
      have hx_not : x 0 ∉ Set.Icc (a + ε) (a + ℓ - ε) := fun hx =>
        hxS ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcut0 : intervalCutoff a ℓ ε (x 0) = 0 := by
        unfold intervalCutoff
        simp only [Set.mem_Icc, not_and_or, not_le] at hx_not
        rcases hx_not with h1 | h2
        · rw [smoothStep_zero_of_le_one ((div_le_one hε_pos).mpr (by linarith))]; simp
        · have h2' : a + ℓ - x 0 < ε := by linarith
          rw [smoothStep_zero_of_le_one ((div_le_one hε_pos).mpr h2'.le)]; simp
      have hdc0 : deriv (intervalCutoff a ℓ ε) (x 0) = 0 := by
        have hev : intervalCutoff a ℓ ε =ᶠ[𝓝 (x 0)] fun _ => 0 := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hx_not
          rcases hx_not with h1 | h2
          · filter_upwards [Iio_mem_nhds h1] with t ht
            unfold intervalCutoff
            have ht' : t - a < ε := by change t < a + ε at ht; linarith
            rw [smoothStep_zero_of_le_one ((div_le_one hε_pos).mpr ht'.le)]; simp
          · filter_upwards [Ioi_mem_nhds h2] with t ht
            unfold intervalCutoff
            have ht' : a + ℓ - t < ε := by change a + ℓ - ε < t at ht; linarith
            rw [smoothStep_zero_of_le_one ((div_le_one hε_pos).mpr ht'.le)]; simp
        exact ((hasDerivAt_const (x 0) (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      rw [hfg_x, hcut0, hdc0]; simp [Set.indicator_nonneg (fun _ _ => hK_pos.le) x]
  -- Integrate the squared pointwise bounds over `strip`.
  have hL2_strip : ∀ (f : L2R 1) (C : ℝ), 0 ≤ C →
      (∀ᵐ x ∂volume, |f x| ≤ strip.indicator (fun _ => C) x) →
      ‖f‖ ^ 2 ≤ C ^ 2 * (4 * ε) := fun f C hC hf => by
    have hstrip_meas : MeasurableSet strip :=
      (measurableSet_Icc.union measurableSet_Icc).preimage (EuclideanSpace.proj 0).continuous.measurable
    have hsq : ‖f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin 1), |f x| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [sq])
    rw [hsq]
    have hind_int : Integrable (strip.indicator (fun _ => C ^ 2)) volume :=
      (integrable_indicator_iff hstrip_meas).mpr
        (integrableOn_const (hs := (lt_of_le_of_lt hstrip_vol ENNReal.ofReal_lt_top).ne))
    calc ∫ x, |f x| ^ 2
        ≤ ∫ x, strip.indicator (fun _ => C ^ 2) x := by
          refine integral_mono_ae ((Lp.memLp f).norm.integrable_sq) hind_int ?_
          filter_upwards [hf] with x hx
          have h1 := pow_le_pow_left₀ (abs_nonneg (f x)) hx 2
          by_cases hxm : x ∈ strip <;> simpa [hxm] using h1
      _ = C ^ 2 * (volume strip).toReal := by
          rw [integral_indicator hstrip_meas, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ C ^ 2 * (4 * ε) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
          rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ 4 * ε)]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hstrip_vol
  have hdu : ‖p_target.fst - pφ.fst‖ ^ 2 ≤ (Ls * ℓ) ^ 2 * (4 * ε) :=
    hL2_strip _ (Ls * ℓ) (by positivity) (by
      filter_upwards [Lp.coeFn_sub p_target.fst pφ.fst, hfu_mem.coeFn_toLp, hφ_u.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply]
      change |u x - (hφ_u.toLp φ) x| ≤ _
      rw [h2, h3]; exact hpt_u' x)
  have hdg : ‖p_target.snd 0 - pφ.snd 0‖ ^ 2 ≤ K ^ 2 * (4 * ε) :=
    hL2_strip _ K hK_pos.le (by
      filter_upwards [Lp.coeFn_sub (p_target.snd 0) (pφ.snd 0), hfg_mem.coeFn_toLp, hφ_g.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply]
      change |g x - (hφ_g.toLp _) x| ≤ _
      rw [h2, h3]; exact hpt_g x)
  have hdist_sq : dist p_target pφ ^ 2 < δ ^ 2 := by
    rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hK_le : (Ls * ℓ) ^ 2 + K ^ 2 ≤ K ^ 2 * (ℓ + 1) ^ 2 := by
      have hLs_le : Ls ≤ K := by unfold K; nlinarith [hLs_pos, hCχ_nn]
      have h1 : (Ls * ℓ) ^ 2 ≤ (K * ℓ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hLs_le hℓ.le) 2
      have h2 : (K * ℓ) ^ 2 + K ^ 2 ≤ K ^ 2 * (ℓ + 1) ^ 2 := by
        have hdiff : K ^ 2 * (ℓ + 1) ^ 2 - ((K * ℓ) ^ 2 + K ^ 2) = 2 * K ^ 2 * ℓ := by ring
        linarith [show 0 ≤ 2 * K ^ 2 * ℓ by positivity]
      linarith
    have hε_le : ε ≤ δ ^ 2 / (8 * (K ^ 2 * (ℓ + 1) ^ 2 + 1)) := min_le_right _ _
    have hmul_lt : 4 * ε * (K ^ 2 * (ℓ + 1) ^ 2 + 1) ≤ δ ^ 2 / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (K ^ 2 * (ℓ + 1) ^ 2 + 1))).mp hε_le
      linarith
    have hsub1 : (Ls * ℓ) ^ 2 * (4 * ε) + K ^ 2 * (4 * ε) ≤ 4 * ε * (K ^ 2 * (ℓ + 1) ^ 2 + 1) := by
      have := mul_le_mul_of_nonneg_right hK_le (by linarith : 0 ≤ 4 * ε)
      linarith
    have hdelta2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    change ‖p_target.fst - pφ.fst‖ ^ 2 + ‖p_target.snd 0 - pφ.snd 0‖ ^ 2 < δ ^ 2
    linarith [hdu, hdg, hmul_lt, hsub1, hdelta2]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hdist_sq

/-- **Weak eigenvalue identity for `sinFun ℓ j` on any open set `O` containing `(a, a + ℓ)`
as a connected component (i.e., `a, a + ℓ ∉ O`)** (`lem:interval`, `lem:oned`). -/
theorem sinFun_weak_eq_of_component {a ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ)
    {O : Set (EuclideanSpace ℝ (Fin 1))}
    (ha_not : WithLp.toLp 2 (fun _ : Fin 1 => a) ∉ O)
    (hb_not : WithLp.toLp 2 (fun _ : Fin 1 => a + ℓ) ∉ O)
    {u g : L2R 1}
    (hu_ae : ∀ᵐ x ∂volume, u x = if x 0 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ j (x 0 - a) else 0)
    (hg_ae : ∀ᵐ x ∂volume, g x = if x 0 ∈ Set.Ioo a (a + ℓ) then sinFunDeriv ℓ j (x 0 - a) else 0)
    {w : L2R 1} {gw : Fin 1 → L2R 1} (hw : IsH10Pair O w gw) :
    ⟪g, gw 0⟫_ℝ = sinEig ℓ j * ⟪u, w⟫_ℝ := by
  let fstCLM : H1Ambient 1 →L[ℝ] L2R 1 :=
    LinearMap.mkContinuous
      { toFun := fun p => p.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun p => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        have hsq : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  let snd0CLM : H1Ambient 1 →L[ℝ] L2R 1 :=
    LinearMap.mkContinuous
      { toFun := fun p => p.snd 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun p => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        have hsq : ‖p.snd 0‖ ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          linarith [sq_nonneg ‖p.fst‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  let Lmap : H1Ambient 1 →L[ℝ] ℝ := (innerSL ℝ g).comp snd0CLM
  let Rmap : H1Ambient 1 →L[ℝ] ℝ := (sinEig ℓ j) • ((innerSL ℝ u).comp fstCLM)
  have hclosed : IsClosed {p : H1Ambient 1 | Lmap p = Rmap p} :=
    isClosed_eq Lmap.continuous Rmap.continuous
  have hsub_test : testPairSet O ⊆ {p : H1Ambient 1 | Lmap p = Rmap p} := by
    rintro p ⟨φ, hφ, hp_u, hp_g⟩
    change ⟪g, p.snd 0⟫_ℝ = sinEig ℓ j * ⟪u, p.fst⟫_ℝ
    let φ1d : ℝ → ℝ := fun t => φ (WithLp.toLp 2 fun _ : Fin 1 => t)
    have hφ1d_smooth : ContDiff ℝ (⊤ : ℕ∞) φ1d :=
      hφ.1.comp ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id))
    have hφ1d_a : φ1d a = 0 := by
      by_contra hne
      exact ha_not (hφ.2.2 (subset_tsupport φ (Function.mem_support.mpr hne)))
    have hφ1d_b : φ1d (a + ℓ) = 0 := by
      by_contra hne
      exact hb_not (hφ.2.2 (subset_tsupport φ (Function.mem_support.mpr hne)))
    have hφ1d_deriv : ∀ t : ℝ,
        deriv φ1d t = fderiv ℝ φ (WithLp.toLp 2 fun _ : Fin 1 => t) (EuclideanSpace.single 0 1) :=
      fun t => by
        have hlin : HasDerivAt (fun s : ℝ => WithLp.toLp 2 fun _ : Fin 1 => s)
            (EuclideanSpace.single 0 1) t := by
          have : (fun s : ℝ => WithLp.toLp 2 fun _ : Fin 1 => s) =
              fun s => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
            ext s i; fin_cases i; simp [EuclideanSpace.single]
          rw [this]; simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        exact ((hφ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin).deriv
    classical
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
    let e := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have he_symm : ∀ t : ℝ, e.symm t = WithLp.toLp 2 fun _ : Fin 1 => t := fun t => by
      ext i; fin_cases i; rfl
    have hL_eq : ⟪g, p.snd 0⟫_ℝ =
        ∫ t in a..(a + ℓ), sinFunDeriv ℓ j (t - a) * deriv φ1d t := by
      rw [L2.inner_def]
      have h1 : ∫ x : EuclideanSpace ℝ (Fin 1), (g x) * (p.snd 0 x) =
          ∫ x : EuclideanSpace ℝ (Fin 1), (intervalSet1D a ℓ).indicator
            (fun y => sinFunDeriv ℓ j (y 0 - a) * fderiv ℝ φ y (EuclideanSpace.single 0 1)) x := by
        refine integral_congr_ae ?_
        filter_upwards [hg_ae, hp_g 0] with x hxg hxp
        rw [hxg, hxp]; by_cases hx : x 0 ∈ Set.Ioo a (a + ℓ)
        · have hx' : x ∈ intervalSet1D a ℓ := by simpa [intervalSet1D] using hx
          rw [ite_eq_left hx, Set.indicator_of_mem hx']
        · have hx' : x ∉ intervalSet1D a ℓ := by simpa [intervalSet1D] using hx
          rw [ite_eq_right hx, zero_mul, Set.indicator_of_notMem hx']
      simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (p.snd 0 _)]
      rw [h1, integral_indicator (isOpen_intervalSet1D a ℓ).measurableSet]
      have h2 := hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin 1) =>
          sinFunDeriv ℓ j (y 0 - a) * fderiv ℝ φ y (EuclideanSpace.single 0 1)) (intervalSet1D a ℓ)
      have hpre : e.symm ⁻¹' intervalSet1D a ℓ = Set.Ioo a (a + ℓ) := by
        ext t; simp [intervalSet1D, he_symm]
      rw [hpre] at h2
      rw [← h2, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_congr fun t _ => by
        rw [show (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm t) =
          WithLp.toLp 2 (fun _ : Fin 1 => t) from he_symm t, hφ1d_deriv]
    have hR_eq : ⟪u, p.fst⟫_ℝ =
        ∫ t in a..(a + ℓ), sinFun ℓ j (t - a) * φ1d t := by
      rw [L2.inner_def]
      have h1 : ∫ x : EuclideanSpace ℝ (Fin 1), (u x) * (p.fst x) =
          ∫ x : EuclideanSpace ℝ (Fin 1), (intervalSet1D a ℓ).indicator
            (fun y => sinFun ℓ j (y 0 - a) * φ y) x := by
        refine integral_congr_ae ?_
        filter_upwards [hu_ae, hp_u] with x hxu hxp
        rw [hxu, hxp]; by_cases hx : x 0 ∈ Set.Ioo a (a + ℓ)
        · have hx' : x ∈ intervalSet1D a ℓ := by simpa [intervalSet1D] using hx
          rw [ite_eq_left hx, Set.indicator_of_mem hx']
        · have hx' : x ∉ intervalSet1D a ℓ := by simpa [intervalSet1D] using hx
          rw [ite_eq_right hx, zero_mul, Set.indicator_of_notMem hx']
      simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (p.fst _)]
      rw [h1, integral_indicator (isOpen_intervalSet1D a ℓ).measurableSet]
      have h2 := hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin 1) => sinFun ℓ j (y 0 - a) * φ y) (intervalSet1D a ℓ)
      have hpre : e.symm ⁻¹' intervalSet1D a ℓ = Set.Ioo a (a + ℓ) := by
        ext t; simp [intervalSet1D, he_symm]
      rw [hpre] at h2
      rw [← h2, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_congr fun t _ => by
        rw [show (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm t) =
          WithLp.toLp 2 (fun _ : Fin 1 => t) from he_symm t]
    rw [hL_eq, hR_eq]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := a + ℓ)
      (u := fun t => sinFunDeriv ℓ j (t - a))
      (u' := fun t => -sinEig ℓ j * sinFun ℓ j (t - a))
      (v := φ1d)
      (v' := deriv φ1d)
      (fun t _ => by
        unfold sinFunDeriv sinEig sinFun
        have hlin : HasDerivAt (fun s : ℝ => Real.pi * ((j : ℝ) + 1) * (s - a) / ℓ)
            (Real.pi * ((j : ℝ) + 1) / ℓ) t := by
          have := (((hasDerivAt_id t).sub_const a).const_mul (Real.pi * ((j : ℝ) + 1))).div_const ℓ
          simpa only [id_eq, mul_one] using this
        have hc := ((Real.hasDerivAt_cos _).comp t hlin).const_mul
          (Real.sqrt (2 / ℓ) * (Real.pi * ((j : ℝ) + 1) / ℓ))
        exact hc.congr_deriv (by ring))
      (fun t _ => (hφ1d_smooth.differentiable (by simp) t).hasDerivAt)
      ((by unfold sinFun sinEig; fun_prop : Continuous _).intervalIntegrable _ _)
      ((hφ1d_smooth.continuous_deriv (by simp)).intervalIntegrable _ _)
    rw [hibp, hφ1d_a, hφ1d_b, mul_zero, mul_zero, sub_self, zero_sub]
    rw [show (fun t => -sinEig ℓ j * sinFun ℓ j (t - a) * φ1d t) =
        fun t => (-sinEig ℓ j) * (sinFun ℓ j (t - a) * φ1d t) by ext t; ring,
      intervalIntegral.integral_const_mul]
    ring
  exact hclosed.closure_subset_iff.mpr hsub_test hw

/-- **Full Lemma `lem:oned` (unconditional!):**
For every nonempty open `Ω ⊂ ℝ¹` of finite measure and every `L > 0`,
`dirichletRieszMean Ω L < ENNReal.ofReal (rieszConstant 1 * (volume Ω).toReal * L)`. -/
theorem dirichlet_riesz_dim_one
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hne : Ω.Nonempty) (hopen : IsOpen Ω)
    (hfin : volume Ω < ⊤) {L : ℝ} (hL : 0 < L) :
    dirichletRieszMean Ω L <
      ENNReal.ofReal (rieszConstant 1 * (volume Ω).toReal * L ^ (((1 : ℝ) + 1) / 2)) := by
  refine dirichlet_riesz_dim_one_of_intervals hne hopen hfin hL ?_
  intro ι hcount a b hab hdisj hcover
  let I := ι × ℕ
  have hS_eq : ∀ i : ι, intervalSet1D (a i) (b i - a i) ⊆ Ω := fun i x hx => by
    have ht : x 0 ∈ Set.Ioo (a i) (b i) := by
      have : a i + (b i - a i) = b i := by ring
      simpa [intervalSet1D, this] using hx
    have hmem : x 0 ∈ {t : ℝ | WithLp.toLp 2 (fun _ : Fin 1 => t) ∈ Ω} := by
      rw [hcover]; exact Set.mem_iUnion.mpr ⟨i, ht⟩
    have hx_eq : WithLp.toLp 2 (fun _ : Fin 1 => x 0) = x := by ext k; fin_cases k; rfl
    exact hx_eq ▸ hmem
  have hna : ∀ i : ι, WithLp.toLp 2 (fun _ : Fin 1 => a i) ∉ Ω := fun i ha => by
    have hmem : a i ∈ ⋃ j : ι, Set.Ioo (a j) (b j) := hcover ▸ ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    have hij : i = j := by
      by_contra hne_ij
      have hmid : min (b i) (b j) > a i := lt_min (hab i) hj.2
      have hpt : (a i + min (b i) (b j)) / 2 ∈ Set.Ioo (a i) (b i) ∩ Set.Ioo (a j) (b j) :=
        ⟨⟨by linarith, by linarith [min_le_left (b i) (b j)]⟩,
         ⟨by linarith [hj.1], by linarith [min_le_right (b i) (b j)]⟩⟩
      exact Set.disjoint_left.mp (hdisj hne_ij) hpt.1 hpt.2
    subst hij; exact lt_irrefl (a i) hj.1
  have hnb : ∀ i : ι, WithLp.toLp 2 (fun _ : Fin 1 => a i + (b i - a i)) ∉ Ω := fun i hb => by
    have hb' : WithLp.toLp 2 (fun _ : Fin 1 => b i) ∈ Ω := by simpa [add_sub_cancel] using hb
    have hmem : b i ∈ ⋃ j : ι, Set.Ioo (a j) (b j) := hcover ▸ hb'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    have hij : i = j := by
      by_contra hne_ij
      have hmid : max (a i) (a j) < b i := max_lt (hab i) hj.1
      have hpt : (max (a i) (a j) + b i) / 2 ∈ Set.Ioo (a i) (b i) ∩ Set.Ioo (a j) (b j) :=
        ⟨⟨by linarith [le_max_left (a i) (a j)], by linarith⟩,
         ⟨by linarith [le_max_right (a i) (a j)], by linarith [hj.2]⟩⟩
      exact Set.disjoint_left.mp (hdisj hne_ij) hpt.1 hpt.2
    subst hij; exact lt_irrefl (b i) hj.2
  have hex_pair : ∀ p : I, ∃ (u g : L2R 1),
      IsH10Pair Ω u (fun _ => g) ∧
      (∀ᵐ x ∂volume, u x = if x 0 ∈ Set.Ioo (a p.1) (b p.1) then sinFun (b p.1 - a p.1) p.2 (x 0 - a p.1) else 0) ∧
      (∀ᵐ x ∂volume, g x = if x 0 ∈ Set.Ioo (a p.1) (b p.1) then sinFunDeriv (b p.1 - a p.1) p.2 (x 0 - a p.1) else 0) :=
    fun p => by
      obtain ⟨u, g, hmem, hu, hg⟩ := sinFun_isH10Pair_Ioo (a := a p.1) (ℓ := b p.1 - a p.1)
        (sub_pos.mpr (hab p.1)) p.2
      have hmono : IsH10Pair Ω u (fun _ => g) :=
        closure_mono (fun q hq => by
          obtain ⟨φ, hφ, h1, h2⟩ := hq
          exact ⟨φ, ⟨hφ.1, hφ.2.1, hφ.2.2.trans (hS_eq p.1)⟩, h1, h2⟩) hmem
      have hab_eq : a p.1 + (b p.1 - a p.1) = b p.1 := by ring
      exact ⟨u, g, hmono, by simpa [hab_eq] using hu, by simpa [hab_eq] using hg⟩
  choose uP gP hmemP huP hgP using hex_pair
  classical
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)
  let e1 := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_symm : ∀ t : ℝ, e1.symm t = WithLp.toLp 2 fun _ : Fin 1 => t := fun t => by
    ext k; fin_cases k; rfl
  let vP : I → L2 Ω := fun p => ((Lp.memLp (uP p)).mono_measure Measure.restrict_le_self).toLp (uP p)
  have hvP_ae : ∀ p : I, ∀ᵐ x ∂(volume.restrict Ω),
      (vP p : _ → ℝ) x = if x 0 ∈ Set.Ioo (a p.1) (b p.1) then sinFun (b p.1 - a p.1) p.2 (x 0 - a p.1) else 0 :=
    fun p => by
      filter_upwards [((Lp.memLp (uP p)).mono_measure (Measure.restrict_le_self (s := Ω))).coeFn_toLp,
        ae_restrict_of_ae (huP p)] with x h1 h2; exact h1.trans h2
  have hvP_orth : Orthonormal ℝ vP := by
    rw [orthonormal_iff_ite]; intro p q
    rw [L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (vP q _)]
    by_cases hc : p.1 = q.1
    · rcases p with ⟨i, j₁⟩; rcases q with ⟨i', j₂⟩; dsimp only at hc; subst hc
      have h1 : ∫ x in Ω, vP (i, j₁) x * vP (i, j₂) x =
          ∫ x in intervalSet1D (a i) (b i - a i),
            sinFun (b i - a i) j₁ (x 0 - a i) * sinFun (b i - a i) j₂ (x 0 - a i) := by
        have hae : (fun x => vP (i, j₁) x * vP (i, j₂) x) =ᵐ[volume.restrict Ω]
            (intervalSet1D (a i) (b i - a i)).indicator
              (fun x => sinFun (b i - a i) j₁ (x 0 - a i) * sinFun (b i - a i) j₂ (x 0 - a i)) := by
          filter_upwards [hvP_ae (i, j₁), hvP_ae (i, j₂)] with x hx1 hx2
          rw [hx1, hx2]
          by_cases hx : x 0 ∈ Set.Ioo (a i) (b i)
          · have hx' : x ∈ intervalSet1D (a i) (b i - a i) := by simpa [intervalSet1D] using hx
            simp [hx, hx']
          · have hx' : x ∉ intervalSet1D (a i) (b i - a i) := by simpa [intervalSet1D] using hx
            simp [hx, hx']
        rw [integral_congr_ae hae, setIntegral_indicator (isOpen_intervalSet1D _ _).measurableSet,
          Set.inter_eq_self_of_subset_right (hS_eq i)]
      rw [h1]
      have h2 := hmp.symm.setIntegral_preimage_emb e1.symm.measurableEmbedding
        (fun x : EuclideanSpace ℝ (Fin 1) =>
          sinFun (b i - a i) j₁ (x 0 - a i) * sinFun (b i - a i) j₂ (x 0 - a i))
        (intervalSet1D (a i) (b i - a i))
      have hpre : e1.symm ⁻¹' intervalSet1D (a i) (b i - a i) = Set.Ioo (a i) (b i) := by
        ext t; simp [intervalSet1D, he1_symm]
      rw [hpre] at h2
      have h2' : ∫ t in Set.Ioo (a i) (b i),
            sinFun (b i - a i) j₁ (t - a i) * sinFun (b i - a i) j₂ (t - a i) =
          ∫ x in intervalSet1D (a i) (b i - a i),
            sinFun (b i - a i) j₁ (x 0 - a i) * sinFun (b i - a i) j₂ (x 0 - a i) := by
        refine (setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_).trans h2
        rw [show (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm t) =
          WithLp.toLp 2 (fun _ : Fin 1 => t) from he1_symm t]
      rw [← h2']
      have hshift : ∫ t in Set.Ioo (a i) (b i),
            sinFun (b i - a i) j₁ (t - a i) * sinFun (b i - a i) j₂ (t - a i) =
          ∫ s in Set.Ioo 0 (b i - a i),
            sinFun (b i - a i) j₁ s * sinFun (b i - a i) j₂ s := by
        have hm := (measurePreserving_add_right (volume : Measure ℝ) (a i)).setIntegral_preimage_emb
          (measurableEmbedding_addRight (a i))
          (fun t => sinFun (b i - a i) j₁ (t - a i) * sinFun (b i - a i) j₂ (t - a i))
          (Set.Ioo (a i) (b i))
        have hp : (· + a i) ⁻¹' Set.Ioo (a i) (b i) = Set.Ioo 0 (b i - a i) := by
          ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hp] at hm; simpa [add_sub_cancel_right] using hm.symm
      rw [hshift, integral_sinFun_mul_sinFun (sub_pos.mpr (hab i)) j₁ j₂]
      by_cases hjj : j₁ = j₂
      · simp [hjj]
      · rw [ite_eq_right hjj, ite_eq_right (fun h : (i, j₁) = (i, j₂) => hjj (congrArg Prod.snd h))]
    · have hne : p ≠ q := fun h => hc (congrArg Prod.fst h)
      rw [ite_eq_right hne]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hvP_ae p, hvP_ae q] with x hxp hxq
      rw [hxp, hxq]
      by_cases h1 : x 0 ∈ Set.Ioo (a p.1) (b p.1)
      · have h2 : x 0 ∉ Set.Ioo (a q.1) (b q.1) :=
          Set.disjoint_left.mp (hdisj hc) h1
        simp [h1, h2]
      · simp [h1]
  have hvP_bot : (Submodule.span ℝ (Set.range vP))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro h hh
    have hcomp_zero : ∀ i : ι,
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (a i) (b i))),
          h (WithLp.toLp 2 fun _ : Fin 1 => t) = 0 := fun i => by
      let h_shift : ℝ → ℝ := fun s => h (WithLp.toLp 2 fun _ : Fin 1 => s + a i)
      have hmem_i : MemLp h_shift 2 (volume.restrict (Set.Ioo 0 (b i - a i))) := by
        have hsub_i : MemLp (h : EuclideanSpace ℝ (Fin 1) → ℝ) 2
            (volume.restrict (intervalSet1D (a i) (b i - a i))) :=
          (Lp.memLp h).mono_measure (Measure.restrict_mono (hS_eq i) le_rfl)
        have hpre : e1.symm ⁻¹' intervalSet1D (a i) (b i - a i) = Set.Ioo (a i) (b i) := by
          ext t; simp [intervalSet1D, he1_symm]
        have hmp1 := hmp.symm.restrict_preimage_emb e1.symm.measurableEmbedding (intervalSet1D (a i) (b i - a i))
        rw [hpre] at hmp1
        have h_ab : MemLp (fun t : ℝ => h (WithLp.toLp 2 fun _ : Fin 1 => t)) 2
            (volume.restrict (Set.Ioo (a i) (b i))) := hsub_i.comp_measurePreserving hmp1
        have hpre2 : (· + a i) ⁻¹' Set.Ioo (a i) (b i) = Set.Ioo 0 (b i - a i) := by
          ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        have hmp2 := (measurePreserving_add_right (volume : Measure ℝ) (a i)).restrict_preimage_emb
          (measurableEmbedding_addRight (a i)) (Set.Ioo (a i) (b i))
        rw [hpre2] at hmp2
        exact h_ab.comp_measurePreserving hmp2
      have horth_i : ∀ j : ℕ, ∫ s in Set.Ioo 0 (b i - a i),
          h_shift s * sinFun (b i - a i) j s = 0 := fun j => by
        have h0 : ⟪vP (i, j), h⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hh (vP (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
        rw [L2.inner_def] at h0
        have h1 : ∫ x in Ω, h x * vP (i, j) x =
            ∫ x in intervalSet1D (a i) (b i - a i),
              h x * sinFun (b i - a i) j (x 0 - a i) := by
          have hae : (fun x => h x * vP (i, j) x) =ᵐ[volume.restrict Ω]
              (intervalSet1D (a i) (b i - a i)).indicator
                (fun x => h x * sinFun (b i - a i) j (x 0 - a i)) := by
            filter_upwards [hvP_ae (i, j)] with x hx
            rw [hx]
            by_cases hm : x 0 ∈ Set.Ioo (a i) (b i)
            · have hm' : x ∈ intervalSet1D (a i) (b i - a i) := by simpa [intervalSet1D] using hm
              simp [hm, hm']
            · have hm' : x ∉ intervalSet1D (a i) (b i - a i) := by simpa [intervalSet1D] using hm
              simp [hm, hm']
          rw [integral_congr_ae hae, setIntegral_indicator (isOpen_intervalSet1D _ _).measurableSet,
            Set.inter_eq_self_of_subset_right (hS_eq i)]
        have h2 : ∫ x in intervalSet1D (a i) (b i - a i),
              h x * sinFun (b i - a i) j (x 0 - a i) =
            ∫ t in Set.Ioo (a i) (b i),
              h (WithLp.toLp 2 fun _ : Fin 1 => t) * sinFun (b i - a i) j (t - a i) := by
          have hm := hmp.symm.setIntegral_preimage_emb e1.symm.measurableEmbedding
            (fun x : EuclideanSpace ℝ (Fin 1) => h x * sinFun (b i - a i) j (x 0 - a i))
            (intervalSet1D (a i) (b i - a i))
          have hpre : e1.symm ⁻¹' intervalSet1D (a i) (b i - a i) = Set.Ioo (a i) (b i) := by
            ext t; simp [intervalSet1D, he1_symm]
          rw [hpre] at hm; exact hm.symm
        have h3 : ∫ t in Set.Ioo (a i) (b i),
              h (WithLp.toLp 2 fun _ : Fin 1 => t) * sinFun (b i - a i) j (t - a i) =
            ∫ s in Set.Ioo 0 (b i - a i), h_shift s * sinFun (b i - a i) j s := by
          have hm := (measurePreserving_add_right (volume : Measure ℝ) (a i)).setIntegral_preimage_emb
            (measurableEmbedding_addRight (a i))
            (fun t => h (WithLp.toLp 2 fun _ : Fin 1 => t) * sinFun (b i - a i) j (t - a i))
            (Set.Ioo (a i) (b i))
          have hp : (· + a i) ⁻¹' Set.Ioo (a i) (b i) = Set.Ioo 0 (b i - a i) := by
            ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [hp] at hm; simpa [h_shift, add_sub_cancel_right] using hm.symm
        rw [← h3, ← h2, ← h1]
        have h0' : ∫ x in Ω, vP (i, j) x * h x = 0 := by
          have : (fun x => vP (i, j) x * h x) = fun x => inner ℝ (vP (i, j) x) (h x) := by
            ext x; simp [mul_comm]
          rw [this]; exact h0
        exact (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)).trans h0'
      have h0_s := sinFun_complete_Ioo (sub_pos.mpr (hab i)) hmem_i horth_i
      have hmp2 := (measurePreserving_add_right (volume : Measure ℝ) (-a i)).restrict_preimage_emb
        (measurableEmbedding_addRight (-a i)) (Set.Ioo 0 (b i - a i))
      have hpre2 : (· + (-a i)) ⁻¹' Set.Ioo 0 (b i - a i) = Set.Ioo (a i) (b i) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hpre2] at hmp2
      have := hmp2.quasiMeasurePreserving.ae h0_s
      filter_upwards [this] with t ht
      simpa [h_shift] using ht
    apply Lp.ext
    have hpre_Ω : e1.symm ⁻¹' Ω = ⋃ i : ι, Set.Ioo (a i) (b i) := by
      rw [← hcover]; rfl
    have hmp_Ω := hmp.symm.restrict_preimage_emb e1.symm.measurableEmbedding Ω
    have hae_u : ∀ᵐ t ∂(volume.restrict (⋃ i : ι, Set.Ioo (a i) (b i))),
        h (WithLp.toLp 2 fun _ : Fin 1 => t) = 0 :=
      (ae_restrict_iUnion_iff _ _).mpr hcomp_zero
    rw [← hpre_Ω] at hae_u
    have hae_Ω : ∀ᵐ x ∂(volume.restrict Ω), h x = 0 := by
      have hmp1 := hmp.restrict_preimage_emb e1.measurableEmbedding (e1.symm ⁻¹' Ω)
      have hp1 : e1 ⁻¹' (e1.symm ⁻¹' Ω) = Ω := by ext x; simp
      rw [hp1] at hmp1
      have := hmp1.quasiMeasurePreserving.ae hae_u
      filter_upwards [this] with x hx
      simpa [he1_symm, show WithLp.toLp 2 (fun _ : Fin 1 => x 0) = x by ext k; fin_cases k; rfl] using hx
    filter_upwards [hae_Ω, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hz
    rw [hx, hz]; rfl
  -- Enumerate `I = ι × ℕ` in nondecreasing order of `sinEig (b p.1 - a p.1) p.2`.
  have : Infinite I := by
    obtain ⟨x, hx⟩ := hne
    have hxS : x 0 ∈ {t : ℝ | WithLp.toLp 2 (fun _ : Fin 1 => t) ∈ Ω} := by
      have hx_eq : WithLp.toLp 2 (fun _ : Fin 1 => x 0) = x := by ext k; fin_cases k; rfl
      exact hx_eq.symm ▸ hx
    rw [hcover, Set.mem_iUnion] at hxS
    exact Infinite.of_injective (fun j : ℕ => (hxS.choose, j)) fun _ _ h => congrArg Prod.snd h
  let fEig : I → ℝ := fun p => sinEig (b p.1 - a p.1) p.2
  have hf_fin : ∀ t : ℝ, {p : I | fEig p < t}.Finite := fun t => by
    by_cases ht : t ≤ 0
    · exact Set.finite_empty.subset fun p hp =>
        absurd (sinEig_pos (sub_pos.mpr (hab p.1)) p.2) (not_lt.mpr (hp.le.trans ht))
    · push Not at ht
      -- Each `i` contributes at most `⌊(b i - a i) √t / π⌋` indices, and only finitely many `i`
      -- can have `b i - a i ≥ π / √t` (since `∑ (b i - a i) = |Ω| < ∞`).
      have hlen_sum : ∀ s : Finset ι, ∑ i ∈ s, ENNReal.ofReal (b i - a i) ≤ volume Ω := fun s => by
        have hvol_eq : volume {t : ℝ | WithLp.toLp 2 (fun _ : Fin 1 => t) ∈ Ω} = volume Ω := by
          have hS1_meas : MeasurableSet {t : ℝ | WithLp.toLp 2 (fun _ : Fin 1 => t) ∈ Ω} :=
            (hopen.preimage ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
              (continuous_pi fun _ => continuous_id))).measurableSet
          have hpre : e1 ⁻¹' {t : ℝ | WithLp.toLp 2 (fun _ : Fin 1 => t) ∈ Ω} = Ω := by
            ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            have : WithLp.toLp 2 (fun _ : Fin 1 => x 0) = x := by ext k; fin_cases k; rfl
            change (WithLp.toLp 2 (fun _ : Fin 1 => x 0) ∈ Ω) ↔ x ∈ Ω
            rw [this]
          exact (hmp.measure_preimage hS1_meas.nullMeasurableSet).symm.trans (congrArg volume hpre)
        rw [← hvol_eq, hcover, measure_iUnion hdisj fun _ => measurableSet_Ioo]
        have : ∑ i ∈ s, ENNReal.ofReal (b i - a i) = ∑ i ∈ s, volume (Set.Ioo (a i) (b i)) :=
          Finset.sum_congr rfl fun i _ => Real.volume_Ioo.symm
        rw [this]; exact sum_le_tsum s
      have hgood_fin : {i : ι | Real.pi / Real.sqrt t ≤ b i - a i}.Finite := by
        by_contra hinf
        have hInf : {i : ι | Real.pi / Real.sqrt t ≤ b i - a i}.Infinite := Set.not_finite.mp hinf
        obtain ⟨M, hM⟩ := exists_nat_gt ((volume Ω).toReal * Real.sqrt t / Real.pi)
        obtain ⟨s, hs_sub, hs_card⟩ := hInf.exists_subset_card_eq M
        have hle := hlen_sum s
        have hge : ENNReal.ofReal ((M : ℝ) * (Real.pi / Real.sqrt t)) ≤
            ∑ i ∈ s, ENNReal.ofReal (b i - a i) := by
          calc ENNReal.ofReal ((M : ℝ) * (Real.pi / Real.sqrt t))
              = ∑ _i ∈ s, ENNReal.ofReal (Real.pi / Real.sqrt t) := by
                rw [Finset.sum_const, hs_card, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
            _ ≤ ∑ i ∈ s, ENNReal.ofReal (b i - a i) :=
                Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal (hs_sub hi)
        have htot := ENNReal.toReal_mono hfin.ne (hge.trans hle)
        rw [ENNReal.toReal_ofReal (by positivity [Real.pi_pos])] at htot
        have := (div_lt_iff₀ Real.pi_pos).mp hM
        have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
        have := mul_le_mul_of_nonneg_right htot hsq.le
        rw [mul_assoc, div_mul_cancel₀ _ hsq.ne'] at this
        linarith
      refine (hgood_fin.toFinset.sigma fun i =>
        Finset.range (Nat.floor ((b i - a i) * Real.sqrt t / Real.pi) + 1)).image
        (fun p => (p.1, p.2)) |>.finite_toSet.subset ?_
      rintro ⟨i, j⟩ hij
      have hlt : Real.pi * ((j : ℝ) + 1) / (b i - a i) < Real.sqrt t := by
        have hlen : 0 < b i - a i := sub_pos.mpr (hab i)
        have h1 : (Real.pi * ((j : ℝ) + 1) / (b i - a i)) ^ 2 < (Real.sqrt t) ^ 2 := by
          rw [Real.sq_sqrt ht.le]; exact hij
        nlinarith [show 0 ≤ Real.pi * ((j : ℝ) + 1) / (b i - a i) by positivity [Real.pi_pos],
          Real.sqrt_nonneg t]
      have hlen_ge : Real.pi / Real.sqrt t ≤ b i - a i := by
        have hlen : 0 < b i - a i := sub_pos.mpr (hab i)
        have h1 : Real.pi * ((j : ℝ) + 1) < Real.sqrt t * (b i - a i) := (div_lt_iff₀ hlen).mp hlt
        have h2 : Real.pi ≤ Real.pi * ((j : ℝ) + 1) := by nlinarith [Real.pi_pos]
        exact (div_le_iff₀ (Real.sqrt_pos.mpr ht)).mpr (by linarith)
      have hj_le : j < Nat.floor ((b i - a i) * Real.sqrt t / Real.pi) + 1 := by
        have hlen : 0 < b i - a i := sub_pos.mpr (hab i)
        have h1 : Real.pi * ((j : ℝ) + 1) < Real.sqrt t * (b i - a i) := (div_lt_iff₀ hlen).mp hlt
        have h2 : (j : ℝ) ≤ (b i - a i) * Real.sqrt t / Real.pi :=
          (le_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_pos])
        exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity [Real.pi_pos])).mpr h2)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i, j⟩,
        Finset.mem_sigma.mpr ⟨hgood_fin.mem_toFinset.mpr hlen_ge, Finset.mem_range.mpr hj_le⟩, rfl⟩)
  obtain ⟨enum, henum_mono⟩ := exists_monotone_equiv_nat fEig
    (fun p => (sinEig_pos (sub_pos.mpr (hab p.1)) p.2).le) hf_fin
  have hbn_orth : Orthonormal ℝ (fun n : ℕ => vP (enum n)) := hvP_orth.comp enum enum.injective
  have hbn_bot : (Submodule.span ℝ (Set.range (fun n : ℕ => vP (enum n))))ᗮ = ⊥ := by
    have hr : Set.range (fun n : ℕ => vP (enum n)) = Set.range vP := by
      ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨n, hn⟩ => ⟨enum n, hn⟩, fun ⟨p, hp⟩ => ⟨enum.symm p, by simp [hp]⟩⟩
    rwa [hr]
  let B : DirichletEigenbasis Ω :=
    { basis := HilbertBasis.mkOfOrthogonalEqBot hbn_orth hbn_bot
      eig := fun n => fEig (enum n)
      eig_pos := fun n => sinEig_pos (sub_pos.mpr (hab (enum n).1)) (enum n).2
      eig_mono := henum_mono
      finite_sublevel := fun t => by
        have hf := hf_fin t
        have hsub : enum '' {n : ℕ | fEig (enum n) < t} ⊆ {p : I | fEig p < t} := by
          rintro _ ⟨n, hn, rfl⟩; exact hn
        exact (hf.subset hsub).of_finite_image enum.injective.injOn
      extU := fun n => uP (enum n)
      grad := fun n _ => gP (enum n)
      isH10 := fun n => hmemP (enum n)
      ext_eq := fun n => by
        simp only [HilbertBasis.coe_mkOfOrthogonalEqBot]
        filter_upwards [((Lp.memLp (uP (enum n))).mono_measure
            (Measure.restrict_le_self (s := Ω))).coeFn_toLp] with x hx
        exact hx.symm
      weak_eq := fun n w gw hw => by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hab_eq : a (enum n).1 + (b (enum n).1 - a (enum n).1) = b (enum n).1 := by ring
        exact sinFun_weak_eq_of_component (sub_pos.mpr (hab (enum n).1)) (enum n).2
          (hna (enum n).1) (by simpa [hab_eq] using hnb (enum n).1)
          (by simpa [hab_eq] using huP (enum n)) (by simpa [hab_eq] using hgP (enum n)) hw }
  rw [DirichletEigenbasis.dirichletRieszMean_eq hopen B L]
  change ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (L - fEig (enum j)) 0)) = _
  rw [Equiv.tsum_eq enum (fun p : I => ENNReal.ofReal (Real.sqrt (max (L - fEig p) 0)))]
  exact tsum_prod'

end DirichletHalfOrder