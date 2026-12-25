module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DirichletHalfOrder.Section
public import DirichletHalfOrder.SectionIneq
public import DirichletHalfOrder.PathHelpers
public import DirichletHalfOrder.EquivParityFinal
public import DirichletHalfOrder.ODE
public import DirichletHalfOrder.PathCost
public import DirichletHalfOrder.SectionRad

/-!
# Path integral argument and proof of `path_riesz_bound` (`sec:path`, `lem:ode`, `lem:shoot`)

This module proves:
* `sectionSlice Ω t`, `measurableSet_sectionSlice`, `volume_eq_lintegral_sectionSlice`,
  `measurable_volume_sectionSlice`, `sectionRem_slice_integrable`, `sectionRem_le_riesz`.
* `klein_trace_ineq` and `hasDerivWithinAt_trace_symMatFun`.
* `matH_sub_eq` (`h_s(X) - h_s(Y) = 2 R_s(X) (X - Y) R_s(Y)`) and `hasDerivWithinAt_trace_matF_gramC`.
* `shoot_exists`: existence of a zero `B ∈ L_tr` and `C¹` solution `T` on `[a, b]` with
  `-ρ I ⪯ T(t) ⪯ ρ I`, `T(a) = ρ I`, `T(b) = -ρ I`, and uniform bound on `‖B‖_F` as `η ↓ 0`.
* `path_riesz_bound`:
  `4 * ∑ i, sys.ℓ i ≤ 4 * (rieszConstant (m + 1) * |Ω| - ((2π)^m)⁻¹ * (gammaC / 4) * ∫ sectionRem)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Matrix InnerProductSpace Topology

namespace DirichletHalfOrder

lemma frobNormSq_eq_trace {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by
  simp only [frobNormSq_eq_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

lemma signDiag_isSymm {N : ℕ} (s : Fin N → Bool) : (signDiag s).IsSymm :=
  signDiag_transpose s

lemma symMatFun_conj_signDiag {N : ℕ} (s : Fin N → Bool) (f : ℝ → ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hST : (signDiag s * T * signDiag s).IsHermitian := by
      have hS := signDiag_isSymm s
      change (signDiag s * T * signDiag s)ᴴ = _
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        hS.eq, (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hT.eq : Tᵀ = T),
        Matrix.mul_assoc]) :
    symMatFun f (signDiag s * T * signDiag s) hST =
      signDiag s * symMatFun f T hT * signDiag s := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let V : Matrix (Fin N) (Fin N) ℝ := (hST.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let S : Matrix (Fin N) (Fin N) ℝ := signDiag s
  have hS_sq : S * S = 1 := signDiag_mul_self s
  have hS_sym : Sᵀ = S := signDiag_transpose s
  have hU_l : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hT.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_r : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hT.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hV_l : Vᵀ * V = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hST.eigenvectorUnitary.prop
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hV_r : V * Vᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hST.eigenvectorUnitary.prop
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hT_sp : T = U * Matrix.diagonal hT.eigenvalues * Uᵀ := by
    have h := hT.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hST_sp : S * T * S = V * Matrix.diagonal hST.eigenvalues * Vᵀ := by
    have h := hST.spectral_theorem
    simpa [S, V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  let W : Matrix (Fin N) (Fin N) ℝ := Uᵀ * (S * V)
  have hcomm_ev : Matrix.diagonal hT.eigenvalues * W = W * Matrix.diagonal hST.eigenvalues := by
    calc Matrix.diagonal hT.eigenvalues * (Uᵀ * (S * V))
        = (Uᵀ * T * U) * (Uᵀ * (S * V)) := by
            congr 1; conv_rhs => rw [hT_sp]
            simp only [Matrix.mul_assoc]; rw [hU_l, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U, hU_l, Matrix.one_mul]
      _ = Uᵀ * (T * (S * V)) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᵀ, hU_r, Matrix.one_mul]
      _ = Uᵀ * (S * ((S * T * S) * V)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc S S, hS_sq, Matrix.one_mul]
      _ = Uᵀ * (S * (V * Matrix.diagonal hST.eigenvalues)) := by
            congr 2
            rw [show (S * T * S) * V = (V * Matrix.diagonal hST.eigenvalues * Vᵀ) * V from
              congrArg (· * V) hST_sp]
            simp only [Matrix.mul_assoc, hV_l, Matrix.mul_one]
      _ = W * Matrix.diagonal hST.eigenvalues := by simp only [W, Matrix.mul_assoc]
  have hcomm_f : Matrix.diagonal (fun i => f (hT.eigenvalues i)) * W =
      W * Matrix.diagonal (fun i => f (hST.eigenvalues i)) := by
    ext i j
    have hij := congrFun (congrFun hcomm_ev i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hw : W i j = 0
    · simp [hw]
    · have hev : hT.eigenvalues i = hST.eigenvalues j := by
        have : (hT.eigenvalues i - hST.eigenvalues j) * W i j = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hw]
      rw [hev, mul_comm]
  change V * Matrix.diagonal (fun i => f (hST.eigenvalues i)) * Vᵀ =
    S * (U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Uᵀ) * S
  have hSV : S * U * W = V := by
    dsimp only [W]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hU_r, Matrix.one_mul, ← Matrix.mul_assoc S S, hS_sq, Matrix.one_mul]
  calc V * Matrix.diagonal (fun i => f (hST.eigenvalues i)) * Vᵀ
      = S * U * (W * Matrix.diagonal (fun i => f (hST.eigenvalues i))) * Vᵀ := by
          rw [← Matrix.mul_assoc (S * U) W, hSV]
    _ = S * U * (Matrix.diagonal (fun i => f (hT.eigenvalues i)) * W) * Vᵀ := by rw [← hcomm_f]
    _ = S * U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * (W * Vᵀ) := by simp only [Matrix.mul_assoc]
    _ = S * (U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Uᵀ) * S := by
          dsimp only [W]; simp only [Matrix.mul_assoc, hV_r, Matrix.mul_one]

/-! ### 1. Horizontal slices `D_t` and Fubini integrability of `sectionRem` -/

/-- Horizontal slice `D_t = {y ∈ ℝ^m | (y, t) ∈ Ω}`. -/
def sectionSlice {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y | euclSnocEquiv m (y, t) ∈ Ω}

theorem measurableSet_sectionSlice {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : MeasurableSet Ω) (t : ℝ) :
    MeasurableSet (sectionSlice Ω t) :=
  (euclSnocEquiv m).measurable.comp (measurable_id.prodMk measurable_const) hΩ

theorem measurable_volume_sectionSlice {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : MeasurableSet Ω) :
    Measurable (fun t : ℝ => volume (sectionSlice Ω t)) := by
  have hm : MeasurableSet (euclSnocEquiv m ⁻¹' Ω) := (euclSnocEquiv m).measurable hΩ
  have heq : (fun t : ℝ => volume (sectionSlice Ω t)) =
      fun t => ∫⁻ y : EuclideanSpace ℝ (Fin m), (euclSnocEquiv m ⁻¹' Ω).indicator (fun _ => (1 : ENNReal)) (y, t) :=
    funext fun t => by
      have ht : MeasurableSet (sectionSlice Ω t) := measurableSet_sectionSlice hΩ t
      rw [← lintegral_indicator_one ht]
      refine lintegral_congr fun y => ?_
      change _ = (euclSnocEquiv m ⁻¹' Ω).indicator (fun _ => (1 : ENNReal)) (y, t)
      by_cases hy : euclSnocEquiv m (y, t) ∈ Ω <;> simp [Set.indicator, sectionSlice, hy]
  rw [heq]
  exact (measurable_const.indicator hm).lintegral_prod_left'

theorem volume_eq_lintegral_sectionSlice {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : MeasurableSet Ω) :
    volume Ω = ∫⁻ t : ℝ, volume (sectionSlice Ω t) := by
  have hmp := euclSnocEquiv_measurePreserving m
  have hm : MeasurableSet (euclSnocEquiv m ⁻¹' Ω) := (euclSnocEquiv m).measurable hΩ
  rw [← lintegral_indicator_one hΩ, ← hmp.lintegral_comp_emb (euclSnocEquiv m).measurableEmbedding]
  rw [show (fun a : EuclideanSpace ℝ (Fin m) × ℝ => Ω.indicator 1 (euclSnocEquiv m a)) =
      (euclSnocEquiv m ⁻¹' Ω).indicator (fun _ => (1 : ENNReal)) by
    ext a; by_cases ha : euclSnocEquiv m a ∈ Ω <;> simp [Set.indicator, ha]]
  rw [MeasureTheory.lintegral_prod_symm _ (measurable_const.indicator hm).aemeasurable]
  refine lintegral_congr fun t => ?_
  have ht : MeasurableSet (sectionSlice Ω t) := measurableSet_sectionSlice hΩ t
  rw [← lintegral_indicator_one ht]
  refine lintegral_congr fun y => ?_
  by_cases hy : euclSnocEquiv m (y, t) ∈ Ω <;> simp [Set.indicator, sectionSlice, hy]

theorem integrable_volume_sectionSlice_toReal {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) :
    Integrable (fun t : ℝ => (volume (sectionSlice Ω t)).toReal) volume ∧
    ∫ t : ℝ, (volume (sectionSlice Ω t)).toReal = (volume Ω).toReal := by
  have hm := measurable_volume_sectionSlice hΩ
  have hvol := volume_eq_lintegral_sectionSlice hΩ
  have hlt : ∫⁻ t : ℝ, volume (sectionSlice Ω t) < ⊤ := hvol ▸ hfin
  have hae : ∀ᵐ t ∂volume, volume (sectionSlice Ω t) < ⊤ := ae_lt_top hm hlt.ne
  have hint : Integrable (fun t : ℝ => (volume (sectionSlice Ω t)).toReal) volume := by
    refine ⟨hm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    have hcongr : ∫⁻ t : ℝ, ENNReal.ofReal (volume (sectionSlice Ω t)).toReal =
        ∫⁻ t : ℝ, volume (sectionSlice Ω t) :=
      lintegral_congr_ae (hae.mono fun t ht => ENNReal.ofReal_toReal ht.ne)
    rwa [hcongr]
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    hm.ennreal_toReal.aestronglyMeasurable]
  have hcongr : ∫⁻ t : ℝ, ENNReal.ofReal (volume (sectionSlice Ω t)).toReal =
      ∫⁻ t : ℝ, volume (sectionSlice Ω t) :=
    lintegral_congr_ae (hae.mono fun t ht => ENNReal.ofReal_toReal ht.ne)
  rw [hcongr, ← hvol]

theorem sectionRem_slice_integrable {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) :
    Integrable (fun t : ℝ => sectionRem m (sectionSlice Ω t)) volume := by
  have ⟨hvol_int, _⟩ := integrable_volume_sectionSlice_toReal hΩ hfin
  have hfin_ae : ∀ᵐ t ∂volume, volume (sectionSlice Ω t) < ⊤ :=
    ae_lt_top (measurable_volume_sectionSlice hΩ) (volume_eq_lintegral_sectionSlice hΩ ▸ hfin).ne
  -- Measurable surrogate `chiSqM` equal to `‖chiHat (sectionSlice Ω t) δ‖²` whenever `volume (sectionSlice Ω t) < ⊤`.
  let chiSqM (p : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
    (∫ y : EuclideanSpace ℝ (Fin m),
      (euclSnocEquiv m ⁻¹' Ω).indicator (fun q => Real.cos (inner ℝ p.2 q.1)) (y, p.1)) ^ 2 +
    (∫ y : EuclideanSpace ℝ (Fin m),
      (euclSnocEquiv m ⁻¹' Ω).indicator (fun q => -Real.sin (inner ℝ p.2 q.1)) (y, p.1)) ^ 2
  have hchi_meas : Measurable chiSqM := by
    have hre : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        ∫ y : EuclideanSpace ℝ (Fin m),
          (euclSnocEquiv m ⁻¹' Ω).indicator (fun q => Real.cos (inner ℝ p.2 q.1)) (y, p.1)) := by
      have hm_f : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) =>
          (euclSnocEquiv m ⁻¹' Ω).indicator (fun r => Real.cos (inner ℝ q.1.2 r.1)) (q.2, q.1.1)) :=
        (Real.continuous_cos.comp ((continuous_snd.comp continuous_fst).inner continuous_snd)).measurable.indicator
          (measurableSet_preimage (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
            ((euclSnocEquiv m).measurable hΩ))
      exact hm_f.stronglyMeasurable.integral_prod_right.measurable
    have him : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        ∫ y : EuclideanSpace ℝ (Fin m),
          (euclSnocEquiv m ⁻¹' Ω).indicator (fun q => -Real.sin (inner ℝ p.2 q.1)) (y, p.1)) := by
      have hm_f : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) =>
          (euclSnocEquiv m ⁻¹' Ω).indicator (fun r => -Real.sin (inner ℝ q.1.2 r.1)) (q.2, q.1.1)) :=
        (Real.continuous_sin.comp ((continuous_snd.comp continuous_fst).inner continuous_snd)).neg.measurable.indicator
          (measurableSet_preimage (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
            ((euclSnocEquiv m).measurable hΩ))
      exact hm_f.stronglyMeasurable.integral_prod_right.measurable
    exact (hre.pow_const 2).add (him.pow_const 2)
  have hchi_eq : ∀ t : ℝ, volume (sectionSlice Ω t) < ⊤ →
      ∀ δ : EuclideanSpace ℝ (Fin m), ‖chiHat (sectionSlice Ω t) δ‖ ^ 2 = chiSqM (t, δ) := by
    intro t ht δ
    have hint : Integrable (fun y => Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) *
        (sectionSlice Ω t).indicator (fun _ => (1 : ℂ)) y) volume :=
      ((integrableOn_const (hs := ht.ne) (C := (1 : ℂ))).integrable_indicator (measurableSet_sectionSlice hΩ t)).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          ((integrableOn_const (hs := ht.ne) (C := (1 : ℂ))).integrable_indicator (measurableSet_sectionSlice hΩ t)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    unfold chiHat fourierBar chiSqM
    have hre_i : (∫ y, Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) *
        (sectionSlice Ω t).indicator (fun _ => (1 : ℂ)) y).re =
        ∫ y, (Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) *
          (sectionSlice Ω t).indicator (fun _ => (1 : ℂ)) y).re :=
      (Complex.reCLM.integral_comp_comm hint).symm
    have him_i : (∫ y, Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) *
        (sectionSlice Ω t).indicator (fun _ => (1 : ℂ)) y).im =
        ∫ y, (Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) *
          (sectionSlice Ω t).indicator (fun _ => (1 : ℂ)) y).im :=
      (Complex.imCLM.integral_comp_comm hint).symm
    rw [Complex.sq_norm, Complex.normSq_apply, hre_i, him_i, ← sq, ← sq]
    congr 1
    · congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : euclSnocEquiv m (y, t) ∈ Ω
      · simp only [Set.indicator_of_mem (show y ∈ sectionSlice Ω t from hy),
          Set.indicator_of_mem (show (y, t) ∈ euclSnocEquiv m ⁻¹' Ω from hy), mul_one]
        rw [show -Complex.I * (inner ℝ δ y : ℂ) = ((-inner ℝ δ y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      · simp [Set.indicator, sectionSlice, hy]
    · congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : euclSnocEquiv m (y, t) ∈ Ω
      · simp only [Set.indicator_of_mem (show y ∈ sectionSlice Ω t from hy),
          Set.indicator_of_mem (show (y, t) ∈ euclSnocEquiv m ⁻¹' Ω from hy), mul_one]
        rw [show -Complex.I * (inner ℝ δ y : ℂ) = ((-inner ℝ δ y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      · simp [Set.indicator, sectionSlice, hy]
  have hwt_m : Measurable (fun δ : EuclideanSpace ℝ (Fin m) =>
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
          min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1) := by
    have hsq : Measurable (fun y : EuclideanSpace ℝ (Fin (m - 1)) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
    exact (StronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1))
      (f := fun δ y => Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
        min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1)
      ((((hsq.comp measurable_snd).pow_const 3).mul
        ((((continuous_norm.measurable.comp measurable_fst).div
          (measurable_const.mul (hsq.comp measurable_snd))).pow_const 2).min measurable_const)).stronglyMeasurable)).measurable
  let remM (t : ℝ) : ℝ :=
    ((2 * Real.pi) ^ m)⁻¹ * ∫ δ : EuclideanSpace ℝ (Fin m), chiSqM (t, δ) *
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
          min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1
  have hremM_m : Measurable remM :=
    measurable_const.mul
      (StronglyMeasurable.integral_prod_right (ν := volume)
        (f := fun t δ => chiSqM (t, δ) *
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
              min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1)
        ((hchi_meas.mul (hwt_m.comp measurable_snd)).stronglyMeasurable)).measurable
  have hrem_ae : (fun t : ℝ => sectionRem m (sectionSlice Ω t)) =ᵐ[volume] remM :=
    hfin_ae.mono fun t ht => by
      dsimp only [sectionRem, remM]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
      dsimp only; rw [hchi_eq t ht δ]
  refine (hvol_int.const_mul (((2 * Real.pi) ^ m) * (4 * rieszConstant (m + 1) / gammaC))).mono'
    (hremM_m.aestronglyMeasurable.congr hrem_ae.symm) ?_
  filter_upwards [hfin_ae] with t ht
  rw [Real.norm_of_nonneg (sectionRem_nonneg m _)]
  have hbd := sectionRem_le_normPC2 hm (measurableSet_sectionSlice hΩ t) ht
  rw [normPC2_eq_four_riesz] at hbd
  have hγ : 0 < gammaC := by unfold gammaC; norm_num
  have hp : 0 < (2 * Real.pi) ^ m := by positivity [Real.pi_pos]
  have hle : sectionRem m (sectionSlice Ω t) ≤
      (2 * Real.pi) ^ m * (4 * rieszConstant (m + 1) / gammaC) * (volume (sectionSlice Ω t)).toReal := by
    have h1 : gammaC * (((2 * Real.pi) ^ m)⁻¹ * sectionRem m (sectionSlice Ω t)) ≤
        4 * rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal := hbd
    field_simp [hγ.ne', hp.ne'] at h1 ⊢; linarith
  exact hle

theorem sectionRem_le_riesz {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) :
    ((2 * Real.pi) ^ m)⁻¹ * (gammaC / 4) * ∫ t : ℝ, sectionRem m (sectionSlice Ω t) ≤
      rieszConstant (m + 1) * (volume Ω).toReal := by
  have ⟨hvol_int, hvol_eq⟩ := integrable_volume_sectionSlice_toReal hΩ hfin
  have hrem_int := sectionRem_slice_integrable hm hΩ hfin
  have hfin_ae : ∀ᵐ t ∂volume, volume (sectionSlice Ω t) < ⊤ :=
    ae_lt_top (measurable_volume_sectionSlice hΩ) (volume_eq_lintegral_sectionSlice hΩ ▸ hfin).ne
  have hmono : ∫ t : ℝ, ((2 * Real.pi) ^ m)⁻¹ * (gammaC / 4) * sectionRem m (sectionSlice Ω t) ≤
      ∫ t : ℝ, rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal := by
    refine integral_mono_ae (hrem_int.const_mul _) (hvol_int.const_mul _) ?_
    filter_upwards [hfin_ae] with t ht
    have h := sectionRem_le_normPC2 hm (measurableSet_sectionSlice hΩ t) ht
    rw [normPC2_eq_four_riesz] at h
    linarith
  rw [integral_const_mul, integral_const_mul, hvol_eq] at hmono
  exact hmono

/-! ### 2. Klein's trace inequality and `HasDerivWithinAt` for spectral traces -/

/-- **Klein's trace inequality:** for convex `C¹` `g : ℝ → ℝ` and real symmetric `X, Y`,
`tr(g'(X) * (Y - X)) ≤ tr(g(Y)) - tr(g(X))`. -/
theorem klein_trace_ineq {N : ℕ} {g g' : ℝ → ℝ}
    (hg_conv : ∀ x y : ℝ, g' x * (y - x) ≤ g y - g x)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (symMatFun g' X hX * (Y - X)).trace ≤
      (symMatFun g Y hY).trace - (symMatFun g X hX).trace := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let V : Matrix (Fin N) (Fin N) ℝ := (hY.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let W : Matrix (Fin N) (Fin N) ℝ := Uᵀ * V
  have hUU : U * Uᵀ = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hVV : V * Vᵀ = 1 := Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hrow : ∀ i : Fin N, ∑ j : Fin N, W i j ^ 2 = 1 := fun i => by
    have := congrFun (congrFun (show W * Wᵀ = 1 by
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Uᵀ * V * (Vᵀ * U) = Uᵀ * (V * Vᵀ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * U := by rw [hVV, Matrix.mul_one]
        _ = 1 := hUtU) i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using this
  have hcol : ∀ j : Fin N, ∑ i : Fin N, W i j ^ 2 = 1 := fun j => by
    have := congrFun (congrFun (show Wᵀ * W = 1 by
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Vᵀ * U * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * V := by rw [hUU, Matrix.mul_one]
        _ = 1 := hVtV) j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using this
  have htr_f : ∀ (f : ℝ → ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian),
      (symMatFun f Z hZ).trace = ∑ i : Fin N, f (hZ.eigenvalues i) := fun f Z hZ => by
    unfold symMatFun
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *
        (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 from
        Unitary.coe_star_mul_self hZ.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal]
  have htr_Y : (symMatFun g' X hX * Y).trace =
      ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (g' (hX.eigenvalues i) * hY.eigenvalues j) := by
    have hY_eq : Y = V * Matrix.diagonal hY.eigenvalues * Vᵀ := (symMatFun_id Y hY).symm
    conv_lhs => rw [hY_eq]
    unfold symMatFun
    calc (U * Matrix.diagonal (fun i => g' (hX.eigenvalues i)) * Uᵀ *
          (V * Matrix.diagonal hY.eigenvalues * Vᵀ)).trace
        = (Wᵀ * Matrix.diagonal (fun i => g' (hX.eigenvalues i)) * W *
            Matrix.diagonal hY.eigenvalues).trace := by
            calc (U * Matrix.diagonal (fun i => g' (hX.eigenvalues i)) * Uᵀ *
                    (V * Matrix.diagonal hY.eigenvalues * Vᵀ)).trace
                = ((U * Matrix.diagonal (fun i => g' (hX.eigenvalues i)) * Uᵀ *
                    (V * Matrix.diagonal hY.eigenvalues)) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
              _ = (Vᵀ * (U * Matrix.diagonal (fun i => g' (hX.eigenvalues i)) * Uᵀ *
                    (V * Matrix.diagonal hY.eigenvalues))).trace := Matrix.trace_mul_comm _ _
              _ = (Wᵀ * Matrix.diagonal (fun i => g' (hX.eigenvalues i)) * W *
                    Matrix.diagonal hY.eigenvalues).trace := by
                    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ∑ j : Fin N, ∑ i : Fin N, W i j ^ 2 * (g' (hX.eigenvalues i) * hY.eigenvalues j) := by
            unfold Matrix.trace Matrix.diag
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
              mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (g' (hX.eigenvalues i) * hY.eigenvalues j) :=
            Finset.sum_comm
  have htr_X : (symMatFun g' X hX * X).trace =
      ∑ i : Fin N, g' (hX.eigenvalues i) * hX.eigenvalues i := by
    have hX_eq : X = symMatFun id X hX := (symMatFun_id X hX).symm
    conv_lhs => arg 1; arg 2; rw [hX_eq]
    rw [symMatFun_mul, htr_f]; rfl
  rw [Matrix.mul_sub, Matrix.trace_sub, htr_Y, htr_X, htr_f, htr_f]
  have hsum_lhs : (∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (g' (hX.eigenvalues i) * hY.eigenvalues j)) -
      (∑ i : Fin N, g' (hX.eigenvalues i) * hX.eigenvalues i) =
      ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (g' (hX.eigenvalues i) * (hY.eigenvalues j - hX.eigenvalues i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : g' (hX.eigenvalues i) * hX.eigenvalues i =
        ∑ j : Fin N, W i j ^ 2 * (g' (hX.eigenvalues i) * hX.eigenvalues i) := by
      rw [← Finset.sum_mul, hrow i, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum_rhs : (∑ j : Fin N, g (hY.eigenvalues j)) - (∑ i : Fin N, g (hX.eigenvalues i)) =
      ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (g (hY.eigenvalues j) - g (hX.eigenvalues i)) := by
    have h1 : ∑ j : Fin N, g (hY.eigenvalues j) =
        ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * g (hY.eigenvalues j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol j, one_mul]
    have h2 : ∑ i : Fin N, g (hX.eigenvalues i) =
        ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * g (hX.eigenvalues i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hrow i, one_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_lhs, hsum_rhs]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hg_conv _ _) (sq_nonneg _)

/-- Quadratic Taylor bound for `tr g(T)` when `g'` is `L`-Lipschitz:
`|tr g(Y) - tr g(X) - tr(g'(X) (Y - X))| ≤ (L / 2) * frobNormSq (Y - X)`. -/
theorem abs_trace_symMatFun_taylor {N : ℕ} {g g' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hlip : ∀ x y : ℝ, |g' x - g' y| ≤ L * |x - y|)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    |(symMatFun g Y hY).trace - (symMatFun g X hX).trace -
      (symMatFun g' X hX * (Y - X)).trace| ≤ (L / 2) * frobNormSq (Y - X) := by
  have hconv_plus : ∀ x y : ℝ,
      (g' x + L * x) * (y - x) ≤ (g y + L / 2 * y ^ 2) - (g x + L / 2 * x ^ 2) := fun x y => by
    have hm : Monotone (fun t : ℝ => g' t + L * t) := fun a b hab => by
      have h := (abs_le.mp (hlip b a)).1
      rw [abs_of_nonneg (by linarith)] at h; dsimp only; linarith
    have hdiff_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g s + L / 2 * s ^ 2) (g' t + L * t) t :=
      fun t => ((hd t).add (((hasDerivAt_pow 2 t).const_mul (L / 2)).congr_deriv (by push_cast; ring)))
    by_cases hxy : x ≤ y
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => g s + L / 2 * s ^ 2)
          (fun s => g' s + L * s) hlt (fun s _ => (hdiff_d s).continuousAt.continuousWithinAt)
          (fun s _ => hdiff_d s)
        have hge := hm hc.1.le
        rw [eq_div_iff (by linarith : y - x ≠ 0)] at hmv
        nlinarith
    · push Not at hxy
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => g s + L / 2 * s ^ 2)
        (fun s => g' s + L * s) hxy (fun s _ => (hdiff_d s).continuousAt.continuousWithinAt)
        (fun s _ => hdiff_d s)
      have hle := hm hc.2.le
      have hne : x - y ≠ 0 := by linarith
      rw [eq_div_iff hne] at hmv; nlinarith
  have hconv_minus : ∀ x y : ℝ,
      (-g' x + L * x) * (y - x) ≤ (-g y + L / 2 * y ^ 2) - (-g x + L / 2 * x ^ 2) := fun x y => by
    have hneg_lip : ∀ a b : ℝ, |(-g' a) - (-g' b)| ≤ L * |a - b| := fun a b => by
      rw [show -g' a - -g' b = -(g' a - g' b) by ring, abs_neg]; exact hlip a b
    have hm : Monotone (fun t : ℝ => -g' t + L * t) := fun a b hab => by
      have h := (abs_le.mp (hneg_lip b a)).1
      rw [abs_of_nonneg (by linarith)] at h; dsimp only; linarith
    have hdiff_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -g s + L / 2 * s ^ 2) (-g' t + L * t) t :=
      fun t => (((hd t).neg).add (((hasDerivAt_pow 2 t).const_mul (L / 2)).congr_deriv (by push_cast; ring)))
    by_cases hxy : x ≤ y
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => -g s + L / 2 * s ^ 2)
          (fun s => -g' s + L * s) hlt (fun s _ => (hdiff_d s).continuousAt.continuousWithinAt)
          (fun s _ => hdiff_d s)
        have hge := hm hc.1.le
        rw [eq_div_iff (by linarith : y - x ≠ 0)] at hmv; nlinarith
    · push Not at hxy
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => -g s + L / 2 * s ^ 2)
        (fun s => -g' s + L * s) hxy (fun s _ => (hdiff_d s).continuousAt.continuousWithinAt)
        (fun s _ => hdiff_d s)
      have hle := hm hc.2.le
      rw [eq_div_iff (by linarith : x - y ≠ 0)] at hmv; nlinarith
  have htr_sq : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian),
      (symMatFun (fun t => t ^ 2) Z hZ).trace = (Z * Z).trace := fun Z hZ => by
    conv_rhs => rw [← symMatFun_id Z hZ]
    rw [symMatFun_mul]; congr 1; exact symMatFun_congr hZ fun i => by dsimp only [id]; ring
  have hquad : (Y * Y).trace - (X * X).trace - 2 * (X * (Y - X)).trace = frobNormSq (Y - X) := by
    rw [frobNormSq_eq_trace]
    have hX_s : Xᵀ = X := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.eq
    have hY_s : Yᵀ = Y := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hY.eq
    rw [Matrix.transpose_sub, hY_s, hX_s, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Y X]
    ring
  have h1 := klein_trace_ineq hconv_plus X Y hX hY
  have h2 := klein_trace_ineq hconv_minus X Y hX hY
  have hlin : ∀ (s : ℝ) (f : ℝ → ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian),
      symMatFun (fun t => s * f t + L / 2 * t ^ 2) Z hZ =
      s • symMatFun f Z hZ + (L / 2) • (Z * Z) := fun s f Z hZ => by
    rw [← symMatFun_add, ← symMatFun_smul, ← symMatFun_smul]
    congr 2; conv_rhs => rw [← symMatFun_id Z hZ]
    rw [symMatFun_mul]; exact symMatFun_congr hZ fun i => by dsimp only [id]; ring
  have hlin' : ∀ (s : ℝ) (f : ℝ → ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian),
      symMatFun (fun t => s * f t + L * t) Z hZ =
      s • symMatFun f Z hZ + L • Z := fun s f Z hZ => by
    rw [← symMatFun_add, ← symMatFun_smul, ← symMatFun_smul]
    congr 2; exact symMatFun_id Z hZ
  have hp1 := hlin 1 g Y hY; have hp2 := hlin 1 g X hX; have hp3 := hlin' 1 g' X hX
  have hm1 := hlin (-1) g Y hY; have hm2 := hlin (-1) g X hX; have hm3 := hlin' (-1) g' X hX
  simp only [one_mul, one_smul] at hp1 hp2 hp3
  simp only [neg_one_mul, neg_one_smul] at hm1 hm2 hm3
  rw [hp1, hp2, hp3, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
  rw [hm1, hm2, hm3, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at h2
  rw [abs_le]
  have h1' : (symMatFun g' X hX * (Y - X)).trace + L * (X * (Y - X)).trace ≤
      (symMatFun g Y hY).trace - (symMatFun g X hX).trace + L / 2 * ((Y * Y).trace - (X * X).trace) := by
    linarith [h1]
  have h2' : -(symMatFun g' X hX * (Y - X)).trace + L * (X * (Y - X)).trace ≤
      -((symMatFun g Y hY).trace - (symMatFun g X hX).trace) + L / 2 * ((Y * Y).trace - (X * X).trace) := by
    linarith [h2]
  have hq' : L / 2 * ((Y * Y).trace - (X * X).trace) - L * (X * (Y - X)).trace = L / 2 * frobNormSq (Y - X) := by
    rw [← hquad]; ring
  constructor <;> linarith [h1', h2', hq']

/-- Exact non-commuting difference identity:
`h_s(X) - h_s(Y) = 2 * R_s(X) * (X - Y) * R_s(Y)` for all `|s| ≤ 1` and `|λ(X)|, |λ(Y)| < 1`. -/
theorem matH_sub_eq {N : ℕ} {s : ℝ} (hs : |s| ≤ 1)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hX_spec : ∀ i, |hX.eigenvalues i| < 1) (hY_spec : ∀ i, |hY.eigenvalues i| < 1) :
    matH s X hX - matH s Y hY =
      (2 : ℝ) • (matRes s X hX * (X - Y) * matRes s Y hY) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hR0 : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian), matRes 0 Z hZ = 1 :=
      fun Z hZ => by unfold matRes rScal; simp [symMatFun_const]
    have hH0 : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian), matH 0 Z hZ = (2 : ℝ) • Z :=
      fun Z hZ => by
        unfold matH hScal; simp only [sub_zero, mul_zero, add_zero, inv_one, mul_one]
        conv_rhs => rw [← symMatFun_id Z hZ]
        rw [symMatFun_smul]; exact symMatFun_congr hZ fun _ => by unfold rScal; simp [id]
    rw [hH0 X hX, hH0 Y hY, hR0 X hX, hR0 Y hY, Matrix.one_mul, Matrix.mul_one, smul_sub]
  · have hsh : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian) (hsp : ∀ i, |hZ.eigenvalues i| < 1),
        s • matH s Z hZ = matRes s Z hZ - 1 := fun Z hZ hsp => by
      unfold matH matRes
      rw [symMatFun_smul, show (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => 1) Z hZ by
        rw [symMatFun_const, one_smul], symMatFun_sub]
      refine symMatFun_congr hZ fun i => ?_
      have hd := (denom_pos hs (hsp i)).ne'
      unfold hScal rScal
      rw [show 1 - 2 * s * hZ.eigenvalues i + s ^ 2 = 1 - s * hZ.eigenvalues i * 2 + s ^ 2 by ring] at hd
      have hinv := mul_inv_cancel₀ hd
      linear_combination -hinv
    have hmul : s • (matH s X hX - matH s Y hY) =
        s • ((2 : ℝ) • (matRes s X hX * (X - Y) * matRes s Y hY)) := by
      rw [smul_sub, hsh X hX hX_spec, hsh Y hY hY_spec, sub_sub_sub_cancel_right,
        matRes_sub_eq hs X Y hX hY hX_spec hY_spec, smul_smul]
      congr 1; ring
    have := congrArg (fun M => s⁻¹ • M) hmul
    simpa only [smul_smul, inv_mul_cancel₀ hs0, one_smul, inv_mul_cancel_left₀ hs0] using this


/-! ### 3. `HasDerivWithinAt` for spectral traces and `tr(f(T) gramC A)` -/

/-- Matrix Frobenius norm matches Euclidean norm on `Fin N × Fin N`. -/
abbrev FrobSpace (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin N)

noncomputable def toFrob {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : FrobSpace N :=
  WithLp.toLp 2 (fun p : Fin N × Fin N => M p.1 p.2)

noncomputable def ofFrob {N : ℕ} (v : FrobSpace N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j => v (i, j))

theorem ofFrob_toFrob {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ofFrob (toFrob M) = M := by
  ext i j; rfl

theorem toFrob_ofFrob {N : ℕ} (v : FrobSpace N) : toFrob (ofFrob v) = v := by
  ext ⟨i, j⟩; rfl

theorem norm_toFrob {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ‖toFrob M‖ = frobNorm M := by
  unfold frobNorm
  have hsq : ‖toFrob M‖ ^ 2 = frobNormSq M := by
    rw [EuclideanSpace.norm_sq_eq, frobNormSq_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [toFrob, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans (Real.sq_sqrt (frobNormSq_nonneg M)).symm)

theorem norm_sub_ofFrob {N : ℕ} (u v : FrobSpace N) : ‖u - v‖ = frobNorm (ofFrob u - ofFrob v) := by
  rw [← norm_toFrob]; rfl

/-- If `g : ℝ → ℝ` is `C¹` with `L`-Lipschitz derivative `g'`, and `T : ℝ → Matrix` is symmetric
with `HasDerivWithinAt (fun t => toFrob (T t)) (toFrob T') s t0`, then
`HasDerivWithinAt (fun t => (symMatFun g (T t) _).trace) ((symMatFun g' (T t0) _ * T').trace) s t0`. -/
theorem hasDerivWithinAt_trace_symMatFun {N : ℕ} {g g' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hlip : ∀ x y : ℝ, |g' x - g' y| ≤ L * |x - y|)
    {T : ℝ → Matrix (Fin N) (Fin N) ℝ} (hT : ∀ t, (T t).IsHermitian)
    {T' : Matrix (Fin N) (Fin N) ℝ} {s : Set ℝ} {t0 : ℝ}
    (hderiv : HasDerivWithinAt (fun t => toFrob (T t)) (toFrob T') s t0) :
    HasDerivWithinAt (fun t => (symMatFun g (T t) (hT t)).trace)
      ((symMatFun g' (T t0) (hT t0) * T').trace) s t0 := by
  have hlin : HasDerivWithinAt (fun t => (symMatFun g' (T t0) (hT t0) * (T t - T t0)).trace)
      ((symMatFun g' (T t0) (hT t0) * T').trace) s t0 := by
    let φ : FrobSpace N →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun v => (symMatFun g' (T t0) (hT t0) * ofFrob v).trace
          map_add' := fun u v => by
            have : ofFrob (u + v) = ofFrob u + ofFrob v := by ext i j; rfl
            rw [this, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c v => by
            have : ofFrob (c • v) = c • ofFrob v := by ext i j; rfl
            rw [RingHom.id_apply, this, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
        (frobNorm (symMatFun g' (T t0) (hT t0)))
        (fun v => by
          have h := abs_rectFrobInner_le (symMatFun g' (T t0) (hT t0))ᵀ (ofFrob v)
          have heq : (symMatFun g' (T t0) (hT t0) * ofFrob v).trace =
              rectFrobInner (symMatFun g' (T t0) (hT t0))ᵀ (ofFrob v) := by
            unfold Matrix.trace Matrix.diag rectFrobInner
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            exact Finset.sum_comm
          have hft : rectFrobNormSq (symMatFun g' (T t0) (hT t0))ᵀ =
              frobNormSq (symMatFun g' (T t0) (hT t0)) := by
            rw [rectFrobNormSq, frobNormSq_eq_sum, Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl
          change |(symMatFun g' (T t0) (hT t0) * ofFrob v).trace| ≤ _
          rw [heq]; refine h.trans ?_
          rw [hft, rectFrobNormSq_eq_frobNormSq]
          change frobNorm (symMatFun g' (T t0) (hT t0)) * frobNorm (ofFrob v) ≤ _
          rw [← norm_toFrob, ← norm_toFrob, toFrob_ofFrob])
    have hcomp := (φ.hasFDerivAt.comp_hasDerivWithinAt t0 (hderiv.sub_const (toFrob (T t0))))
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      change (symMatFun g' (T t0) (hT t0) * ofFrob (toFrob (T t) - toFrob (T t0))).trace = _
      congr 2) (by simp) |>.congr_deriv (by simp [φ, ofFrob_toFrob])
  have hrem : HasDerivWithinAt (fun t => (symMatFun g (T t) (hT t)).trace -
      (symMatFun g (T t0) (hT t0)).trace - (symMatFun g' (T t0) (hT t0) * (T t - T t0)).trace)
      0 s t0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine squeeze_zero_norm'
      (a := fun t => (L / 2) * (‖slope (fun t => toFrob (T t)) t0 t‖ * ‖toFrob (T t) - toFrob (T t0)‖)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs,
        slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, sub_zero]
      have hsq : frobNormSq (T t - T t0) = ‖toFrob (T t) - toFrob (T t0)‖ ^ 2 := by
        rw [← Real.sq_sqrt (frobNormSq_nonneg _), show Real.sqrt (frobNormSq (T t - T t0)) = frobNorm (T t - T t0) from rfl,
          ← norm_toFrob]; congr 2
      have ht := mul_le_mul_of_nonneg_left (abs_trace_symMatFun_taylor hL hd hlip (T t0) (T t) (hT t0) (hT t))
        (inv_nonneg.mpr (abs_nonneg (t - t0)))
      rw [hsq] at ht; linarith
    · have hslope_T : Tendsto (fun t => ‖slope (fun t => toFrob (T t)) t0 t‖) (𝓝[s \ {t0}] t0)
          (𝓝 ‖toFrob T'‖) := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).norm
      have hdiff_0 : Tendsto (fun t => ‖toFrob (T t) - toFrob (T t0)‖) (𝓝[s \ {t0}] t0) (𝓝 0) := by
        have hsub : ContinuousWithinAt (fun t => toFrob (T t) - toFrob (T t0)) (s \ {t0}) t0 :=
          (hderiv.continuousWithinAt.mono (Set.diff_subset : s \ {t0} ⊆ s)).sub
            (continuousWithinAt_const (b := toFrob (T t0)))
        simpa only [sub_self, norm_zero] using hsub.norm.tendsto
      simpa using (hslope_T.mul hdiff_0).const_mul (L / 2)
  exact ((hrem.add hlin).add_const (symMatFun g (T t0) (hT t0)).trace).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; ring) (by dsimp only [Pi.add_apply]; ring)
    |>.congr_deriv (by ring)

/-- Frobenius norm bound on `symMatFun`: `frobNormSq (symMatFun f T hT) = ∑ i, f (λ_i)²`. -/
theorem frobNormSq_symMatFun {N : ℕ} (f : ℝ → ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) :
    frobNormSq (symMatFun f T hT) = ∑ i : Fin N, f (hT.eigenvalues i) ^ 2 := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUtU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hS : (symMatFun f T hT)ᵀ = symMatFun f T hT := (symMatFun_isSymm f hT).eq
  rw [frobNormSq_eq_trace, hS]; unfold symMatFun
  calc (U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Uᵀ *
        (U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Uᵀ)).trace
      = (Uᵀ * U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) *
          (Uᵀ * U) * Matrix.diagonal (fun i => f (hT.eigenvalues i))).trace := by
          rw [show U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Uᵀ *
              (U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Uᵀ) =
            (U * Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Uᵀ *
              (U * Matrix.diagonal (fun i => f (hT.eigenvalues i)))) * Uᵀ by
            simp only [Matrix.mul_assoc]]
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i => f (hT.eigenvalues i) ^ 2)).trace := by
          rw [hUtU, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 1; ext i j; by_cases h : i = j <;> simp [h, sq]
    _ = ∑ i : Fin N, f (hT.eigenvalues i) ^ 2 := Matrix.trace_diagonal _

theorem frobNorm_matRes_le {N : ℕ} {v cap : ℝ} (hv : |v| ≤ 1) (hcap0 : 0 ≤ cap) (hcap1 : cap < 1)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| ≤ cap) :
    frobNorm (matRes v T hT) ≤ Real.sqrt N / (1 - cap ^ 2) := by
  have h1c : 0 < 1 - cap ^ 2 := by nlinarith
  have hsq : frobNormSq (matRes v T hT) ≤ (N : ℝ) / (1 - cap ^ 2) ^ 2 := by
    unfold matRes; rw [frobNormSq_symMatFun]
    calc ∑ i : Fin N, rScal v (hT.eigenvalues i) ^ 2
        ≤ ∑ _i : Fin N, (1 - cap ^ 2)⁻¹ ^ 2 := Finset.sum_le_sum fun i _ => by
          have hd := denom_ge_one_sub_sq (s := v) (lt_of_le_of_lt (hspec i) hcap1)
          have hge : 1 - cap ^ 2 ≤ 1 - 2 * v * hT.eigenvalues i + v ^ 2 := by
            have := sq_le_sq.mpr (by rw [abs_of_nonneg hcap0]; exact hspec i : |hT.eigenvalues i| ≤ |cap|)
            linarith
          have hr_nn : 0 ≤ rScal v (hT.eigenvalues i) :=
            inv_nonneg.mpr (lt_of_lt_of_le h1c hge).le
          exact pow_le_pow_left₀ hr_nn (inv_anti₀ h1c hge) 2
      _ = (N : ℝ) / (1 - cap ^ 2) ^ 2 := by simp [div_eq_mul_inv]
  unfold frobNorm
  calc Real.sqrt (frobNormSq (matRes v T hT))
      ≤ Real.sqrt ((N : ℝ) / (1 - cap ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt N / (1 - cap ^ 2) := by rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq h1c.le]

theorem frobNorm_matRes_sub_le {N : ℕ} {v cap : ℝ} (hv : |v| ≤ 1) (hcap0 : 0 ≤ cap) (hcap1 : cap < 1)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hX_sp : ∀ i, |hX.eigenvalues i| ≤ cap) (hY_sp : ∀ i, |hY.eigenvalues i| ≤ cap) :
    frobNorm (matRes v X hX - matRes v Y hY) ≤
      2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (X - Y) := by
  rw [matRes_sub_eq hv X Y hX hY (fun i => lt_of_le_of_lt (hX_sp i) hcap1)
    (fun i => lt_of_le_of_lt (hY_sp i) hcap1)]
  have hsm : frobNorm ((2 * v) • (matRes v X hX * (X - Y) * matRes v Y hY)) =
      |2 * v| * frobNorm (matRes v X hX * (X - Y) * matRes v Y hY) := by
    unfold frobNorm
    have : frobNormSq ((2 * v) • (matRes v X hX * (X - Y) * matRes v Y hY)) =
        (2 * v) ^ 2 * frobNormSq (matRes v X hX * (X - Y) * matRes v Y hY) := by
      simp_rw [frobNormSq_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hmul : ∀ A B : Matrix (Fin N) (Fin N) ℝ, frobNorm (A * B) ≤ frobNorm A * frobNorm B := fun A B => by
    unfold frobNorm
    rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le A B
  rw [hsm]
  have h2v : |2 * v| ≤ 2 := by rw [abs_mul, abs_of_pos two_pos]; linarith
  have hRX := frobNorm_matRes_le hv hcap0 hcap1 X hX hX_sp
  have hRY := frobNorm_matRes_le hv hcap0 hcap1 Y hY hY_sp
  have h1c : 0 < 1 - cap ^ 2 := by nlinarith
  calc |2 * v| * frobNorm (matRes v X hX * (X - Y) * matRes v Y hY)
      ≤ 2 * (frobNorm (matRes v X hX) * frobNorm (X - Y) * frobNorm (matRes v Y hY)) :=
        mul_le_mul h2v ((hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ 2 * ((Real.sqrt N / (1 - cap ^ 2)) * frobNorm (X - Y) * (Real.sqrt N / (1 - cap ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hRX (Real.sqrt_nonneg _)) hRY
          (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) h1c.le) (Real.sqrt_nonneg _))
    _ = 2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (X - Y) := by
        have hsqN : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        field_simp [h1c.ne']; rw [show Real.sqrt N ^ 2 = (N : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- `HasDerivWithinAt` for `t ↦ tr(matF (T t) _ * G t)` when `T` is `C¹` with spectrum
strictly inside `[-cap, cap]` (`0 ≤ cap < 1`) and `G` is `C¹` symmetric. -/
theorem hasDerivWithinAt_trace_matF_gramC {N : ℕ}
    {T : ℝ → Matrix (Fin N) (Fin N) ℝ} (hT : ∀ t, (T t).IsHermitian)
    {cap : ℝ} (hcap0 : 0 ≤ cap) (hcap_lt : cap < 1) (hspec : ∀ t, ∀ i, |(hT t).eigenvalues i| ≤ cap)
    {T' : Matrix (Fin N) (Fin N) ℝ} {G : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {G' : Matrix (Fin N) (Fin N) ℝ} {s : Set ℝ} {t0 : ℝ}
    (hT_deriv : HasDerivWithinAt (fun t => toFrob (T t)) (toFrob T') s t0)
    (hG_deriv : HasDerivWithinAt (fun t => toFrob (G t)) (toFrob G') s t0) :
    HasDerivWithinAt (fun t => (matF (T t) (hT t) * G t).trace)
      (2 * ((Matrix.of fun i j =>
          (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j) /
            Real.pi) * T').trace + (matF (T t0) (hT t0) * G').trace) s t0 := by
  have hspec_lt : ∀ t i, |(hT t).eigenvalues i| < 1 := fun t i => lt_of_le_of_lt (hspec t i) hcap_lt
  have h1c : 0 < 1 - cap ^ 2 := by nlinarith
  have hmul_frob : ∀ A B : Matrix (Fin N) (Fin N) ℝ, frobNorm (A * B) ≤ frobNorm A * frobNorm B := fun A B => by
    unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
    exact Real.sqrt_le_sqrt (by simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le A B)
  have htr_abs : ∀ A B : Matrix (Fin N) (Fin N) ℝ, |(A * B).trace| ≤ frobNorm A * frobNorm B := fun A B => by
    have h := abs_rectFrobInner_le Aᵀ B
    have heq : (A * B).trace = rectFrobInner Aᵀ B := by
      unfold Matrix.trace Matrix.diag rectFrobInner; simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    have hft : rectFrobNormSq Aᵀ = frobNormSq A := by
      rw [rectFrobNormSq, frobNormSq_eq_sum, Finset.sum_comm]; rfl
    rw [heq]; refine h.trans ?_; rw [hft, rectFrobNormSq_eq_frobNormSq]; exact le_rfl
  set K0 : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j) / Real.pi
  have hR_entry_cont : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian)
      (hZs : ∀ i, |hZ.eigenvalues i| < 1) (a b : Fin N),
      ContinuousOn (fun v => matRes v Z hZ a b) (Set.Icc (-1 : ℝ) 1) := fun Z hZ hZs a b => by
    let U : Matrix (Fin N) (Fin N) ℝ := (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    have heq : (fun v => matRes v Z hZ a b) =
        fun v => ∑ k, U a k * U b k * rScal v (hZ.eigenvalues k) := funext fun v => by
      change (U * Matrix.diagonal (fun k => rScal v (hZ.eigenvalues k)) * Uᵀ) a b = _
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    rw [heq]
    have hsum : ∀ t' : Finset (Fin N), ContinuousOn (fun v => ∑ k ∈ t', U a k * U b k * rScal v (hZ.eigenvalues k))
        (Set.Icc (-1 : ℝ) 1) := fun t' => by
      classical induction t' using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k u hk ih =>
        exact ((continuousOn_const.mul (rScal_continuousOn (hZs k))).add ih).congr fun v _ =>
          Finset.sum_insert (f := fun k => U a k * U b k * rScal v (hZ.eigenvalues k)) hk
    exact hsum Finset.univ
  have hR_tr_int : ∀ (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
      (hXs : ∀ i, |hX.eigenvalues i| < 1) (hYs : ∀ i, |hY.eigenvalues i| < 1)
      (M1 M2 : Matrix (Fin N) (Fin N) ℝ),
      IntegrableOn (fun v => (matRes v X hX * M1 * matRes v Y hY * M2).trace)
        (Set.Ioo (-1 : ℝ) 1) volume := fun X Y hX hY hXs hYs M1 M2 => by
    have hsum_c : ∀ {ι : Type} (f : ι → ℝ → ℝ) (t' : Finset ι),
        (∀ k ∈ t', ContinuousOn (f k) (Set.Icc (-1 : ℝ) 1)) →
        ContinuousOn (fun v => ∑ k ∈ t', f k v) (Set.Icc (-1 : ℝ) 1) := fun f t' hf => by
      classical induction t' using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k u hk ih =>
        exact ((hf k (Finset.mem_insert_self k u)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))).congr fun v _ =>
          Finset.sum_insert (f := fun x => f x v) hk
    have hc : ContinuousOn (fun v => (matRes v X hX * M1 * matRes v Y hY * M2).trace) (Set.Icc (-1 : ℝ) 1) := by
      unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply]
      exact hsum_c _ Finset.univ fun i _ => hsum_c _ Finset.univ fun j _ =>
        (hsum_c _ Finset.univ fun l _ => (hsum_c _ Finset.univ fun k _ =>
          (hR_entry_cont X hX hXs i k).mul continuousOn_const).mul (hR_entry_cont Y hY hYs l j)).mul continuousOn_const
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  -- Helper: `fScal` integral expansion of `tr((matF X - matF Y) * G)`!
  have hf_diff : ∀ (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
      (hXs : ∀ i, |hX.eigenvalues i| ≤ cap) (hYs : ∀ i, |hY.eigenvalues i| ≤ cap)
      (M : Matrix (Fin N) (Fin N) ℝ),
      ((matF X hX - matF Y hY) * M).trace =
        (2 / Real.pi) * ∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v X hX * (X - Y) * matRes v Y hY * M).trace := by
    intro X Y hX hY hXs hYs M
    have hF_tr : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian) (hZs : ∀ i, |hZ.eigenvalues i| < 1),
        (matF Z hZ * M).trace = (∫ v in Set.Ioo (-1 : ℝ) 1, (matH v Z hZ * M).trace) / Real.pi := by
      intro Z hZ hZs
      let U : Matrix (Fin N) (Fin N) ℝ := (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
      set MU := Uᵀ * M * U
      have hsc_tr : ∀ (f : ℝ → ℝ), (symMatFun f Z hZ * M).trace = ∑ k : Fin N, f (hZ.eigenvalues k) * MU k k :=
        fun f => by
          unfold symMatFun
          rw [show (U * Matrix.diagonal (fun k => f (hZ.eigenvalues k)) * Uᵀ * M).trace =
            (Matrix.diagonal (fun k => f (hZ.eigenvalues k)) * MU).trace by
              calc (U * Matrix.diagonal (fun k => f (hZ.eigenvalues k)) * Uᵀ * M).trace
                  = (M * (U * Matrix.diagonal (fun k => f (hZ.eigenvalues k)) * Uᵀ)).trace := Matrix.trace_mul_comm _ _
                _ = (M * U * Matrix.diagonal (fun k => f (hZ.eigenvalues k)) * Uᵀ).trace := by simp only [Matrix.mul_assoc]
                _ = (Uᵀ * (M * U * Matrix.diagonal (fun k => f (hZ.eigenvalues k)))).trace := Matrix.trace_mul_comm _ _
                _ = ((Uᵀ * M * U) * Matrix.diagonal (fun k => f (hZ.eigenvalues k))).trace := by simp only [Matrix.mul_assoc]
                _ = (Matrix.diagonal (fun k => f (hZ.eigenvalues k)) * MU).trace := by
                    dsimp only [MU]; exact Matrix.trace_mul_comm _ _]
          unfold Matrix.trace Matrix.diag
          exact Finset.sum_congr rfl fun k _ => by simp [Matrix.diagonal_mul]
      rw [show matF Z hZ = symMatFun fScal Z hZ from rfl, hsc_tr fScal]
      have hterm : ∀ k : Fin N, fScal (hZ.eigenvalues k) * MU k k =
          (∫ v in Set.Ioo (-1 : ℝ) 1, hScal v (hZ.eigenvalues k) * MU k k) / Real.pi := fun k => by
        rw [integral_mul_const]; unfold fScal; ring
      simp_rw [hterm, ← Finset.sum_div]
      congr 1
      have hhi : ∀ k : Fin N, IntegrableOn (fun v => hScal v (hZ.eigenvalues k) * MU k k)
          (Set.Ioo (-1 : ℝ) 1) volume := fun k => by
        have hc : ContinuousOn (fun v => hScal v (hZ.eigenvalues k)) (Set.Icc (-1 : ℝ) 1) := by
          unfold hScal; exact (continuousOn_const.sub continuousOn_id).mul (rScal_continuousOn (hZs k))
        exact (hc.mul continuousOn_const).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← integral_finsetSum _ fun k _ => hhi k]
      exact setIntegral_congr_fun measurableSet_Ioo fun v _ => (hsc_tr (fun t => hScal v t)).symm
    rw [Matrix.sub_mul, Matrix.trace_sub, hF_tr X hX (fun i => lt_of_le_of_lt (hXs i) hcap_lt),
      hF_tr Y hY (fun i => lt_of_le_of_lt (hYs i) hcap_lt), ← sub_div]
    have hhi_Z : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian) (hZs : ∀ i, |hZ.eigenvalues i| < 1),
        IntegrableOn (fun v => (matH v Z hZ * M).trace) (Set.Ioo (-1 : ℝ) 1) volume := fun Z hZ hZs => by
      let U : Matrix (Fin N) (Fin N) ℝ := (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
      have heq : (fun v => (matH v Z hZ * M).trace) =
          fun v => ∑ k : Fin N, hScal v (hZ.eigenvalues k) * (Uᵀ * M * U) k k := funext fun v => by
        unfold matH symMatFun
        rw [show (U * Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k)) * Uᵀ * M).trace =
          (Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k)) * (Uᵀ * M * U)).trace by
            calc (U * Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k)) * Uᵀ * M).trace
                = (M * (U * Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k)) * Uᵀ)).trace := Matrix.trace_mul_comm _ _
              _ = (M * U * Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k)) * Uᵀ).trace := by simp only [Matrix.mul_assoc]
              _ = (Uᵀ * (M * U * Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k)))).trace := Matrix.trace_mul_comm _ _
              _ = ((Uᵀ * M * U) * Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k))).trace := by simp only [Matrix.mul_assoc]
              _ = (Matrix.diagonal (fun k => hScal v (hZ.eigenvalues k)) * (Uᵀ * M * U)).trace := Matrix.trace_mul_comm _ _]
        unfold Matrix.trace Matrix.diag
        exact Finset.sum_congr rfl fun k _ => by simp [Matrix.diagonal_mul]
      rw [heq]
      exact integrable_finsetSum _ fun k _ =>
        (((continuousOn_const.sub continuousOn_id).mul (rScal_continuousOn (hZs k))).mul
          continuousOn_const).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← integral_sub (hhi_Z X hX (fun i => lt_of_le_of_lt (hXs i) hcap_lt))
        (hhi_Z Y hY (fun i => lt_of_le_of_lt (hYs i) hcap_lt))]
    have hcongr : ∫ v in Set.Ioo (-1 : ℝ) 1, ((matH v X hX * M).trace - (matH v Y hY * M).trace) =
        2 * ∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v X hX * (X - Y) * matRes v Y hY * M).trace := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hv_le : |v| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self hv)
      rw [← Matrix.trace_sub, ← Matrix.sub_mul,
        matH_sub_eq hv_le X Y hX hY (fun i => lt_of_le_of_lt (hXs i) hcap_lt)
          (fun i => lt_of_le_of_lt (hYs i) hcap_lt),
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hcongr]; ring
  -- Part A: derivative of `t ↦ tr(matF (T t) * G t0)` is `2 * tr(K0 * T')`.
  have hpartA : HasDerivWithinAt (fun t => (matF (T t) (hT t) * G t0).trace)
      (2 * (K0 * T').trace) s t0 := by
    let φ : FrobSpace N →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun v => 2 * (K0 * ofFrob v).trace
          map_add' := fun u v => by
            have : ofFrob (u + v) = ofFrob u + ofFrob v := by ext i j; rfl
            rw [this, Matrix.mul_add, Matrix.trace_add, mul_add]
          map_smul' := fun c v => by
            have : ofFrob (c • v) = c • ofFrob v := by ext i j; rfl
            rw [RingHom.id_apply, this, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring }
        (2 * frobNorm K0)
        (fun v => by
          change |2 * (K0 * ofFrob v).trace| ≤ 2 * frobNorm K0 * ‖v‖
          rw [abs_mul, abs_of_pos two_pos, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((htr_abs K0 (ofFrob v)).trans_eq (by
            rw [← norm_toFrob K0, ← norm_toFrob (ofFrob v), toFrob_ofFrob])) (by norm_num))
    have hlin : HasDerivWithinAt (fun t => 2 * (K0 * (T t - T t0)).trace) (2 * (K0 * T').trace) s t0 :=
      (φ.hasFDerivAt.comp_hasDerivWithinAt t0 (hT_deriv.sub_const (toFrob (T t0)))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by
          change 2 * (K0 * ofFrob (toFrob (T t) - toFrob (T t0))).trace = _
          congr 3) (by simp) |>.congr_deriv (by simp [φ, ofFrob_toFrob])
    have hK0_eq : ∀ M : Matrix (Fin N) (Fin N) ℝ,
        2 * (K0 * M).trace = (2 / Real.pi) *
          ∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t0) (hT t0) * M * matRes v (T t0) (hT t0) * G t0).trace := by
      intro M
      have hci : ∀ i j, IntegrableOn (fun v => (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j)
          (Set.Ioo (-1 : ℝ) 1) volume := fun i j => by
        let U : Matrix (Fin N) (Fin N) ℝ := ((hT t0).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
        have hc : ContinuousOn (fun v => (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j)
            (Set.Icc (-1 : ℝ) 1) := by
          have hr : ∀ a b, ContinuousOn (fun v => matRes v (T t0) (hT t0) a b) (Set.Icc (-1 : ℝ) 1) := fun a b => by
            have heq : (fun v => matRes v (T t0) (hT t0) a b) =
                fun v => ∑ k, U a k * U b k * rScal v ((hT t0).eigenvalues k) := funext fun v => by
              change (U * Matrix.diagonal (fun k => rScal v ((hT t0).eigenvalues k)) * Uᵀ) a b = _
              simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.sum_mul]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
              simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
            rw [heq]
            have hsum : ∀ t' : Finset (Fin N), ContinuousOn (fun v => ∑ k ∈ t', U a k * U b k * rScal v ((hT t0).eigenvalues k))
                (Set.Icc (-1 : ℝ) 1) := fun t' => by
              classical induction t' using Finset.induction_on with
              | empty => simpa using continuousOn_const
              | @insert k u hk ih =>
                exact ((continuousOn_const.mul (rScal_continuousOn (hspec_lt t0 k))).add ih).congr fun v _ =>
                  Finset.sum_insert (f := fun k => U a k * U b k * rScal v ((hT t0).eigenvalues k)) hk
            exact hsum Finset.univ
          have hsum_c : ∀ (f : Fin N → ℝ → ℝ) (t' : Finset (Fin N)), (∀ k ∈ t', ContinuousOn (f k) (Set.Icc (-1 : ℝ) 1)) →
              ContinuousOn (fun v => ∑ k ∈ t', f k v) (Set.Icc (-1 : ℝ) 1) := fun f t' hf => by
            classical induction t' using Finset.induction_on with
            | empty => simpa using continuousOn_const
            | @insert k u hk ih =>
              exact ((hf k (Finset.mem_insert_self k u)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))).congr fun v _ =>
                Finset.sum_insert (f := fun x => f x v) hk
          have heq : (fun v => (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j) =
              fun v => ∑ k, (∑ l, matRes v (T t0) (hT t0) i l * G t0 l k) * matRes v (T t0) (hT t0) k j :=
            funext fun v => by simp only [Matrix.mul_apply]
          rw [heq]
          exact hsum_c _ Finset.univ fun k _ => (hsum_c _ Finset.univ fun l _ => (hr i l).mul continuousOn_const).mul (hr k j)
        exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hstep : (K0 * M).trace = (∫ v in Set.Ioo (-1 : ℝ) 1,
          (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0) * M).trace) / Real.pi := by
        unfold Matrix.trace Matrix.diag K0
        simp only [Matrix.mul_apply, Matrix.of_apply, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        calc ∑ i : Fin N, ∑ j : Fin N,
              (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j) * M j i
            = ∑ i : Fin N, ∑ j : Fin N,
              ∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j * M j i :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm
          _ = ∑ i : Fin N, ∫ v in Set.Ioo (-1 : ℝ) 1,
              ∑ j : Fin N, (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j * M j i :=
              Finset.sum_congr rfl fun i _ => (integral_finsetSum Finset.univ fun j _ => (hci i j).mul_const _).symm
          _ = ∫ v in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin N,
              ∑ j : Fin N, (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0)) i j * M j i :=
              (integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hci i j).mul_const _).symm
      have hcyc : ∫ v in Set.Ioo (-1 : ℝ) 1,
          (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0) * M).trace =
          ∫ v in Set.Ioo (-1 : ℝ) 1,
          (matRes v (T t0) (hT t0) * M * matRes v (T t0) (hT t0) * G t0).trace :=
        setIntegral_congr_fun measurableSet_Ioo fun v _ => by
          calc (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0) * M).trace
              = (M * (matRes v (T t0) (hT t0) * G t0 * matRes v (T t0) (hT t0))).trace := Matrix.trace_mul_comm _ _
            _ = ((M * matRes v (T t0) (hT t0) * G t0) * matRes v (T t0) (hT t0)).trace := by simp only [Matrix.mul_assoc]
            _ = (matRes v (T t0) (hT t0) * (M * matRes v (T t0) (hT t0) * G t0)).trace := Matrix.trace_mul_comm _ _
            _ = (matRes v (T t0) (hT t0) * M * matRes v (T t0) (hT t0) * G t0).trace := by simp only [Matrix.mul_assoc]
      rw [hstep, hcyc]; ring
    set C0 : ℝ := (8 / Real.pi) * (Real.sqrt N / (1 - cap ^ 2)) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (G t0)
    have hrem_bd : ∀ t : ℝ,
        |(matF (T t) (hT t) * G t0).trace - (matF (T t0) (hT t0) * G t0).trace - 2 * (K0 * (T t - T t0)).trace| ≤
        C0 * frobNorm (T t - T t0) ^ 2 := fun t => by
      rw [← Matrix.trace_sub, ← Matrix.sub_mul, hf_diff (T t) (T t0) (hT t) (hT t0) (hspec t) (hspec t0) (G t0),
        hK0_eq (T t - T t0), ← mul_sub]
      have hsub_int : (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace) -
          (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t0) (hT t0) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace) =
          ∫ v in Set.Ioo (-1 : ℝ) 1, ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace := by
        rw [← integral_sub (hR_tr_int _ _ _ _ (hspec_lt t) (hspec_lt t0) _ _)
          (hR_tr_int _ _ _ _ (hspec_lt t0) (hspec_lt t0) _ _)]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ => by
          rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.sub_mul]
      rw [hsub_int, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
      have hpt : ∀ v ∈ Set.Ioo (-1 : ℝ) 1,
          |((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace| ≤
          2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm (G t0) * frobNorm (T t - T t0) ^ 2 :=
        fun v hv => by
          have hvl : |v| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self hv)
          have h1 := htr_abs ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0)) (G t0)
          have h2 := hmul_frob ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0)) (matRes v (T t0) (hT t0))
          have h3 := hmul_frob (matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) (T t - T t0)
          have hR0 := frobNorm_matRes_le hvl hcap0 hcap_lt (T t0) (hT t0) (hspec t0)
          have hRd := frobNorm_matRes_sub_le hvl hcap0 hcap_lt (T t) (T t0) (hT t) (hT t0) (hspec t) (hspec t0)
          calc _ ≤ frobNorm ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0)) * frobNorm (G t0) := h1
            _ ≤ (frobNorm (matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * frobNorm (T t - T t0) * frobNorm (matRes v (T t0) (hT t0))) * frobNorm (G t0) :=
                mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
            _ ≤ (2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (T t - T t0) * frobNorm (T t - T t0) * (Real.sqrt N / (1 - cap ^ 2))) * frobNorm (G t0) :=
                mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hRd (Real.sqrt_nonneg _)) hR0 (Real.sqrt_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
                  (Real.sqrt_nonneg _)
            _ = _ := by ring
      have hint_diff : IntegrableOn (fun v =>
          ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace)
          (Set.Ioo (-1 : ℝ) 1) volume :=
        ((hR_tr_int _ _ _ _ (hspec_lt t) (hspec_lt t0) (T t - T t0) (G t0)).sub
          (hR_tr_int _ _ _ _ (hspec_lt t0) (hspec_lt t0) (T t - T t0) (G t0))).congr_fun
          (fun v _ => by
            change (matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace -
              (matRes v (T t0) (hT t0) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace = _
            rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.sub_mul])
          measurableSet_Ioo
      have hbd : |∫ v in Set.Ioo (-1 : ℝ) 1,
              ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace| ≤
          4 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm (G t0) * frobNorm (T t - T t0) ^ 2 := by
        calc |∫ v in Set.Ioo (-1 : ℝ) 1,
                ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace|
            ≤ ∫ v in Set.Ioo (-1 : ℝ) 1,
                |((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
                (f := fun v => ((matRes v (T t) (hT t) - matRes v (T t0) (hT t0)) * (T t - T t0) * matRes v (T t0) (hT t0) * G t0).trace)
          _ ≤ ∫ _v in Set.Ioo (-1 : ℝ) 1,
                (2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm (G t0) * frobNorm (T t - T t0) ^ 2) :=
              setIntegral_mono_on hint_diff.abs (integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := eNorm_ne_top))
                measurableSet_Ioo hpt
          _ = 4 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm (G t0) * frobNorm (T t - T t0) ^ 2 := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
              simp only [smul_eq_mul]; ring
      calc (2 / Real.pi) * |∫ v in Set.Ioo (-1 : ℝ) 1, _|
          ≤ (2 / Real.pi) * (4 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm (G t0) * frobNorm (T t - T t0) ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (by positivity [Real.pi_pos])
        _ = C0 * frobNorm (T t - T t0) ^ 2 := by dsimp only [C0]; ring
    have hrem : HasDerivWithinAt (fun t => (matF (T t) (hT t) * G t0).trace - (matF (T t0) (hT t0) * G t0).trace -
        2 * (K0 * (T t - T t0)).trace) 0 s t0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine squeeze_zero_norm'
        (a := fun t => C0 * (‖slope (fun t => toFrob (T t)) t0 t‖ * ‖toFrob (T t) - toFrob (T t0)‖)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs,
          slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
        have hf : frobNorm (T t - T t0) = ‖toFrob (T t) - toFrob (T t0)‖ := by
          rw [← norm_toFrob]; rfl
        have hb := mul_le_mul_of_nonneg_left (hrem_bd t) (inv_nonneg.mpr (abs_nonneg (t - t0)))
        rw [hf] at hb
        calc |t - t0|⁻¹ * |(matF (T t) (hT t) * G t0).trace - (matF (T t0) (hT t0) * G t0).trace - 2 * (K0 * (T t - T t0)).trace -
              ((matF (T t0) (hT t0) * G t0).trace - (matF (T t0) (hT t0) * G t0).trace - 2 * (K0 * (T t0 - T t0)).trace)|
            = |t - t0|⁻¹ * |(matF (T t) (hT t) * G t0).trace - (matF (T t0) (hT t0) * G t0).trace - 2 * (K0 * (T t - T t0)).trace| := by
              simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero, sub_zero]
          _ ≤ |t - t0|⁻¹ * (C0 * ‖toFrob (T t) - toFrob (T t0)‖ ^ 2) := hb
          _ = C0 * (|t - t0|⁻¹ * ‖toFrob (T t) - toFrob (T t0)‖ * ‖toFrob (T t) - toFrob (T t0)‖) := by ring
      · have hslope_T := (hasDerivWithinAt_iff_tendsto_slope.mp hT_deriv).norm
        have hdiff_0 : Tendsto (fun t => ‖toFrob (T t) - toFrob (T t0)‖) (𝓝[s \ {t0}] t0) (𝓝 0) := by
          have hsub : ContinuousWithinAt (fun t => toFrob (T t) - toFrob (T t0)) (s \ {t0}) t0 :=
            (hT_deriv.continuousWithinAt.mono (Set.diff_subset : s \ {t0} ⊆ s)).sub
              (continuousWithinAt_const (b := toFrob (T t0)))
          simpa only [sub_self, norm_zero] using hsub.norm.tendsto
        simpa using (hslope_T.mul hdiff_0).const_mul C0
    exact ((hrem.add hlin).add_const (matF (T t0) (hT t0) * G t0).trace).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; ring) (by dsimp only [Pi.add_apply]; ring)
      |>.congr_deriv (by ring)
  -- Part B: derivative of `t ↦ tr(matF (T t) * (G t - G t0))` is `tr(matF (T t0) * G')`.
  have hpartB : HasDerivWithinAt (fun t => (matF (T t) (hT t) * (G t - G t0)).trace)
      ((matF (T t0) (hT t0) * G').trace) s t0 := by
    let ψ : FrobSpace N →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun v => (matF (T t0) (hT t0) * ofFrob v).trace
          map_add' := fun u v => by
            have : ofFrob (u + v) = ofFrob u + ofFrob v := by ext i j; rfl
            rw [this, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c v => by
            have : ofFrob (c • v) = c • ofFrob v := by ext i j; rfl
            rw [RingHom.id_apply, this, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
        (frobNorm (matF (T t0) (hT t0)))
        (fun v => (htr_abs _ (ofFrob v)).trans_eq (by rw [← norm_toFrob, ← norm_toFrob, toFrob_ofFrob]))
    have hlin : HasDerivWithinAt (fun t => (matF (T t0) (hT t0) * (G t - G t0)).trace)
        ((matF (T t0) (hT t0) * G').trace) s t0 :=
      (ψ.hasFDerivAt.comp_hasDerivWithinAt t0 (hG_deriv.sub_const (toFrob (G t0)))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by
          change (matF (T t0) (hT t0) * ofFrob (toFrob (G t) - toFrob (G t0))).trace = _
          congr 2) (by simp) |>.congr_deriv (by simp [ψ, ofFrob_toFrob])
    have hrem : HasDerivWithinAt (fun t => ((matF (T t) (hT t) - matF (T t0) (hT t0)) * (G t - G t0)).trace)
        0 s t0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      set C1 : ℝ := (4 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2)
      have hslope_G := (hasDerivWithinAt_iff_tendsto_slope.mp hG_deriv).norm
      have hdiff_T : Tendsto (fun t => ‖toFrob (T t) - toFrob (T t0)‖) (𝓝[s \ {t0}] t0) (𝓝 0) := by
        have h := ((hT_deriv.continuousWithinAt.mono (Set.diff_subset : s \ {t0} ⊆ s)).sub
          (continuousWithinAt_const (b := toFrob (T t0)))).norm.tendsto
        simpa [sub_self] using h
      refine squeeze_zero_norm' ?_ (by simpa using (hdiff_T.mul hslope_G).const_mul C1)
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [slope_def_module, slope_def_module, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv]
      simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, sub_zero]
      have hbd := hf_diff (T t) (T t0) (hT t) (hT t0) (hspec t) (hspec t0) (G t - G t0)
      rw [hbd, abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
      have hpt : ∀ v ∈ Set.Ioo (-1 : ℝ) 1,
          |(matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0) * (G t - G t0)).trace| ≤
          ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (T t - T t0) * frobNorm (G t - G t0) := fun v hv => by
        have hvl : |v| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self hv)
        have h1 := htr_abs (matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0)) (G t - G t0)
        have h2 := hmul_frob (matRes v (T t) (hT t) * (T t - T t0)) (matRes v (T t0) (hT t0))
        have h3 := hmul_frob (matRes v (T t) (hT t)) (T t - T t0)
        have hRt := frobNorm_matRes_le hvl hcap0 hcap_lt (T t) (hT t) (hspec t)
        have hR0 := frobNorm_matRes_le hvl hcap0 hcap_lt (T t0) (hT t0) (hspec t0)
        calc _ ≤ frobNorm (matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0)) * frobNorm (G t - G t0) := h1
          _ ≤ (frobNorm (matRes v (T t) (hT t)) * frobNorm (T t - T t0) * frobNorm (matRes v (T t0) (hT t0))) * frobNorm (G t - G t0) :=
              mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
          _ ≤ ((Real.sqrt N / (1 - cap ^ 2)) * frobNorm (T t - T t0) * (Real.sqrt N / (1 - cap ^ 2))) * frobNorm (G t - G t0) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hRt (Real.sqrt_nonneg _)) hR0 (Real.sqrt_nonneg _)
                (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) h1c.le) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
          _ = _ := by field_simp [h1c.ne']; rw [show Real.sqrt N ^ 2 = (N : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      have hint_b := hR_tr_int _ _ _ _ (hspec_lt t) (hspec_lt t0) (T t - T t0) (G t - G t0)
      have hbi : |∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0) * (G t - G t0)).trace| ≤
          2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (T t - T t0) * frobNorm (G t - G t0) := by
        calc _ ≤ ∫ v in Set.Ioo (-1 : ℝ) 1, |(matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0) * (G t - G t0)).trace| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
                (f := fun v => (matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0) * (G t - G t0)).trace)
          _ ≤ ∫ _v in Set.Ioo (-1 : ℝ) 1, (((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (T t - T t0) * frobNorm (G t - G t0)) :=
              setIntegral_mono_on hint_b.abs (integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := eNorm_ne_top))
                measurableSet_Ioo hpt
          _ = 2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (T t - T t0) * frobNorm (G t - G t0) := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
              simp only [smul_eq_mul]; ring
      have hnT : frobNorm (T t - T t0) = ‖toFrob (T t) - toFrob (T t0)‖ := by
        rw [← norm_toFrob]; congr 1
      have hnG : frobNorm (G t - G t0) = ‖toFrob (G t) - toFrob (G t0)‖ := by
        rw [← norm_toFrob]; congr 1
      have hmul := mul_le_mul_of_nonneg_left hbi (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
      rw [hnT, hnG] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (abs_nonneg (t - t0)))
      calc |t - t0|⁻¹ * ((2 / Real.pi) * |∫ v in Set.Ioo (-1 : ℝ) 1,
              (matRes v (T t) (hT t) * (T t - T t0) * matRes v (T t0) (hT t0) * (G t - G t0)).trace|)
          ≤ |t - t0|⁻¹ * ((2 / Real.pi) * (2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) *
              ‖toFrob (T t) - toFrob (T t0)‖ * ‖toFrob (G t) - toFrob (G t0)‖)) := hmul2
        _ = C1 * (‖toFrob (T t) - toFrob (T t0)‖ * (|t - t0|⁻¹ * ‖toFrob (G t) - toFrob (G t0)‖)) := by
              dsimp only [C1]; ring
    exact (hrem.add hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; rw [Matrix.sub_mul, Matrix.trace_sub]; ring)
      (by dsimp only [Pi.add_apply]; rw [Matrix.sub_mul, Matrix.trace_sub]; ring)
      |>.congr_deriv (by ring)
  exact (hpartA.add hpartB).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; rw [Matrix.mul_sub, Matrix.trace_sub]; ring)
    (by dsimp only [Pi.add_apply]; rw [Matrix.mul_sub, Matrix.trace_sub]; ring)
    |>.congr_deriv (by ring)


/-! ### 4. Eigenvalue barriers and truncated `arcsin` -/

/-- Upper quadratic barrier `g(x) = (max (x - ρ) 0)²`, with `2`-Lipschitz derivative
`g'(x) = 2 * max (x - ρ) 0`. -/
noncomputable def posBarrier (ρ x : ℝ) : ℝ := max (x - ρ) 0 ^ 2
noncomputable def posBarrierDeriv (ρ x : ℝ) : ℝ := 2 * max (x - ρ) 0

theorem posBarrier_hasDerivAt (ρ x : ℝ) : HasDerivAt (posBarrier ρ) (posBarrierDeriv ρ x) x := by
  by_cases h : x > ρ
  · have hev : posBarrier ρ =ᶠ[𝓝 x] fun s => (s - ρ) ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      unfold posBarrier; rw [max_eq_left (by linarith [Set.mem_Ioi.mp hs])]
    have hd : HasDerivAt (fun s => (s - ρ) ^ 2) (2 * (x - ρ)) x := by
      have h1 := ((hasDerivAt_id x).sub_const ρ).pow 2
      exact h1.congr_deriv (by simp)
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by unfold posBarrierDeriv; rw [max_eq_left (by linarith)])
  · push Not at h
    by_cases he : x = ρ
    · rw [he]
      have hd0 : posBarrierDeriv ρ ρ = 0 := by unfold posBarrierDeriv; simp
      rw [hd0, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; refine ⟨ε, hε, fun y _ hy => ?_⟩
      rw [Real.dist_eq, sub_zero] at hy
      rw [dist_zero_right, Real.norm_eq_abs, show posBarrier ρ ρ = 0 by unfold posBarrier; simp, sub_zero, smul_eq_mul]
      by_cases hyp : 0 ≤ y
      · rw [show posBarrier ρ (ρ + y) = y ^ 2 by unfold posBarrier; simp [max_eq_left hyp]]
        by_cases hy0 : y = 0
        · subst hy0; simp [hε]
        · rw [show y⁻¹ * y ^ 2 = y by field_simp [hy0]]; exact hy
      · push Not at hyp
        rw [show posBarrier ρ (ρ + y) = 0 by unfold posBarrier; simp [max_eq_right (by linarith : y ≤ 0)]]
        simp [hε]
    · have hlt : x < ρ := lt_of_le_of_ne h he
      have hev : posBarrier ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        unfold posBarrier; rw [max_eq_right (by linarith [Set.mem_Iio.mp hs])]; norm_num
      exact ((hasDerivAt_const x 0).congr_of_eventuallyEq hev).congr_deriv
        (by unfold posBarrierDeriv; rw [max_eq_right (by linarith)]; ring)

theorem posBarrierDeriv_lip (ρ x y : ℝ) : |posBarrierDeriv ρ x - posBarrierDeriv ρ y| ≤ 2 * |x - y| := by
  unfold posBarrierDeriv
  rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : max (x - ρ) 0 - max (y - ρ) 0 ≤ |x - y| := by
    have ha := le_abs_self (x - y)
    have hy : y - ρ ≤ max (y - ρ) 0 := le_max_left _ _
    have h0 : 0 ≤ max (y - ρ) 0 := le_max_right _ _
    have : max (x - ρ) 0 ≤ |x - y| + max (y - ρ) 0 := max_le (by linarith) (by linarith [abs_nonneg (x - y)])
    linarith
  have h2 : max (y - ρ) 0 - max (x - ρ) 0 ≤ |x - y| := by
    have ha := neg_le_abs (x - y)
    have hx : x - ρ ≤ max (x - ρ) 0 := le_max_left _ _
    have h0 : 0 ≤ max (x - ρ) 0 := le_max_right _ _
    have : max (y - ρ) 0 ≤ |x - y| + max (x - ρ) 0 := max_le (by linarith) (by linarith [abs_nonneg (x - y)])
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Lower quadratic barrier `g(x) = (max (-ρ - x) 0)² = posBarrier ρ (-x)`. -/
noncomputable def negBarrier (ρ x : ℝ) : ℝ := posBarrier ρ (-x)
noncomputable def negBarrierDeriv (ρ x : ℝ) : ℝ := -posBarrierDeriv ρ (-x)

theorem negBarrier_hasDerivAt (ρ x : ℝ) : HasDerivAt (negBarrier ρ) (negBarrierDeriv ρ x) x :=
  ((posBarrier_hasDerivAt ρ (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by unfold negBarrierDeriv; ring)

theorem negBarrierDeriv_lip (ρ x y : ℝ) : |negBarrierDeriv ρ x - negBarrierDeriv ρ y| ≤ 2 * |x - y| := by
  unfold negBarrierDeriv
  rw [show -posBarrierDeriv ρ (-x) - -posBarrierDeriv ρ (-y) = -(posBarrierDeriv ρ (-x) - posBarrierDeriv ρ (-y)) by ring,
    abs_neg]
  simpa [show -x - -y = -(x - y) by ring, abs_neg, abs_sub_comm] using posBarrierDeriv_lip ρ (-x) (-y)

/-- Upper barrier exclusion: if `T` is `C¹` symmetric on `[a, b]` with `T(a) = ρ • 1` and
`T'(t) = (2 / η) • (Λ - K(t) - η • M(ϑ_ρ(T(t))))` (`K(t) ⪰ 0`, `ℓ_i ≤ 1`, `η = √(1 - ρ²)`),
then `λ_i(T(t)) ≤ ρ` for all `t ∈ [a, b]`! -/
theorem upper_barrier_le_rho {N : ℕ} {a b η ρ : ℝ} (hab : a ≤ b)
    (hη : 0 < η) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hηρ : η ^ 2 + ρ ^ 2 = 1)
    {ℓ : Fin N → ℝ} (hℓ : ∀ i, ℓ i ≤ 1)
    {T : ℝ → Matrix (Fin N) (Fin N) ℝ} (hT : ∀ t, (T t).IsHermitian)
    {K : ℝ → Matrix (Fin N) (Fin N) ℝ} (hK : ∀ t ∈ Set.Icc a b, (K t).PosSemidef)
    (hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun s => toFrob (T s))
        (toFrob ((2 / η) • (Matrix.diagonal ℓ - K t - η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t)))))
        (Set.Icc a b) t)
    (hinit : T a = ρ • 1) :
    ∀ t ∈ Set.Icc a b, ∀ i : Fin N, (hT t).eigenvalues i ≤ ρ := by
  let φ (t : ℝ) : ℝ := (symMatFun (posBarrier ρ) (T t) (hT t)).trace
  have hφ_d : ∀ t ∈ Set.Icc a b, HasDerivWithinAt φ
      ((symMatFun (posBarrierDeriv ρ) (T t) (hT t) *
        ((2 / η) • (Matrix.diagonal ℓ - K t - η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t))))).trace)
      (Set.Icc a b) t :=
    fun t ht => hasDerivWithinAt_trace_symMatFun (by norm_num) (posBarrier_hasDerivAt ρ) (posBarrierDeriv_lip ρ)
      hT (hderiv t ht)
  have hφ_d_np : ∀ t ∈ Set.Icc a b,
      (symMatFun (posBarrierDeriv ρ) (T t) (hT t) *
        ((2 / η) • (Matrix.diagonal ℓ - K t - η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t))))).trace ≤ 0 := by
    intro t ht
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    set P := symMatFun (posBarrierDeriv ρ) (T t) (hT t)
    have hP_psd : P.PosSemidef := symMatFun_posSemidef_of_nonneg _ (hT t) fun _ => by
      unfold posBarrierDeriv; positivity
    have hPK : 0 ≤ (P * K t).trace := by
      have := trace_mul_le_of_posSemidef (by simpa using hP_psd : (P - 0).PosSemidef) (hK t ht)
      simpa using this
    have hP_L : (P * Matrix.diagonal ℓ).trace ≤ P.trace := by
      have h1 : ((1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.diagonal ℓ).PosSemidef := by
        rw [show (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.diagonal ℓ = Matrix.diagonal (fun i => 1 - ℓ i) by
          ext i j; by_cases h : i = j <;> simp [h]]
        exact Matrix.posSemidef_diagonal_iff.mpr fun i => by linarith [hℓ i]
      have := trace_mul_le_of_posSemidef h1 hP_psd
      rw [Matrix.one_mul, Matrix.trace_mul_comm (Matrix.diagonal ℓ) P] at this
      exact this
    have hP_M : P.trace ≤ (P * (η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t)))).trace := by
      have hM_eq : matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t)) =
          symMatFun (fun x => (Real.sqrt (1 - truncFun ρ x ^ 2))⁻¹) (T t) (hT t) :=
        symMatFun_comp _ _ _ _
      rw [hM_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        show P = symMatFun (posBarrierDeriv ρ) (T t) (hT t) from rfl, symMatFun_mul]
      have htr_f : ∀ (f : ℝ → ℝ), (symMatFun f (T t) (hT t)).trace = ∑ i : Fin N, f ((hT t).eigenvalues i) := fun f =>
        symMatFun_trace f (T t) (hT t)
      rw [htr_f, htr_f, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      set x := (hT t).eigenvalues i
      by_cases hx : ρ ≤ x
      · have htr_ge : ρ ≤ truncFun ρ x := truncFun_ge_of_ge hρ0 hρ1 hx
        have htr_le : truncFun ρ x ≤ truncCap ρ := (abs_le.mp (abs_truncFun_le hρ0 hρ1 x)).2
        have hlt1 : truncFun ρ x < 1 := lt_of_le_of_lt htr_le (truncCap_lt_one hρ1)
        have h1t : 0 < 1 - truncFun ρ x ^ 2 := by nlinarith
        have hle_η : Real.sqrt (1 - truncFun ρ x ^ 2) ≤ η := by
          have : 1 - truncFun ρ x ^ 2 ≤ η ^ 2 := by nlinarith [hηρ]
          exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hη.le)
        have hm_ge : 1 ≤ η * (Real.sqrt (1 - truncFun ρ x ^ 2))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr h1t)]; exact hle_η
        have hp_nn : 0 ≤ posBarrierDeriv ρ x := by unfold posBarrierDeriv; positivity
        nlinarith
      · have hp0 : posBarrierDeriv ρ x = 0 := by unfold posBarrierDeriv; rw [max_eq_right (by linarith)]; ring
        simp [hp0]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; linarith
  have hφ_anti : AntitoneOn φ (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hφ_d t ht).continuousWithinAt)
      (fun t ht => (hφ_d t (interior_subset ht)).mono interior_subset)
      (fun t ht => hφ_d_np t (interior_subset ht))
  have hφ_a : φ a = 0 := by
    dsimp only [φ]
    rw [symMatFun_trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (hT a).eigenvalues i = ρ := by
      let e := (hT a).eigenvectorBasis i
      have he := (hT a).mulVec_eigenvectorBasis i
      have hne : e.ofLp ≠ 0 := fun h0 => by
        have horth := (hT a).eigenvectorBasis.orthonormal.1 i
        have he0 : e = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
        rw [show (hT a).eigenvectorBasis i = e from rfl, he0, norm_zero] at horth
        exact zero_ne_one horth
      have he' : (ρ • (1 : Matrix (Fin N) (Fin N) ℝ)).mulVec e.ofLp = (hT a).eigenvalues i • e.ofLp := by
        rw [← hinit]; exact he
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at he'
      exact smul_left_injective ℝ hne he'.symm
    rw [hev]; unfold posBarrier; simp
  intro t ht i
  have hφ_nn : 0 ≤ φ t := by
    dsimp only [φ]; rw [symMatFun_trace]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hφ_0 : φ t = 0 := le_antisymm ((hφ_anti ⟨le_rfl, hab⟩ ht ht.1).trans_eq hφ_a) hφ_nn
  have hsum : ∑ j : Fin N, posBarrier ρ ((hT t).eigenvalues j) = 0 := by
    rwa [show φ t = ∑ j : Fin N, posBarrier ρ ((hT t).eigenvalues j) from symMatFun_trace _ _ _] at hφ_0
  have hterm0 : posBarrier ρ ((hT t).eigenvalues i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
  have hmax0 : max ((hT t).eigenvalues i - ρ) 0 = 0 := sq_eq_zero_iff.mp hterm0
  linarith [le_max_left ((hT t).eigenvalues i - ρ) 0]

/-- Lower barrier exclusion: if `T(b) = -ρ • 1`, then `-ρ ≤ λ_i(T(t))` for all `t ∈ [a, b]`! -/
theorem lower_barrier_ge_neg_rho {N : ℕ} {a b η ρ : ℝ} (hab : a ≤ b)
    (hη : 0 < η) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hηρ : η ^ 2 + ρ ^ 2 = 1)
    {ℓ : Fin N → ℝ} (hℓ : ∀ i, ℓ i ≤ 1)
    {T : ℝ → Matrix (Fin N) (Fin N) ℝ} (hT : ∀ t, (T t).IsHermitian)
    {K : ℝ → Matrix (Fin N) (Fin N) ℝ} (hK : ∀ t ∈ Set.Icc a b, (K t).PosSemidef)
    (hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun s => toFrob (T s))
        (toFrob ((2 / η) • (Matrix.diagonal ℓ - K t - η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t)))))
        (Set.Icc a b) t)
    (hfin : T b = (-ρ) • 1) :
    ∀ t ∈ Set.Icc a b, ∀ i : Fin N, -ρ ≤ (hT t).eigenvalues i := by
  let ψ (t : ℝ) : ℝ := (symMatFun (negBarrier ρ) (T t) (hT t)).trace
  have hψ_d : ∀ t ∈ Set.Icc a b, HasDerivWithinAt ψ
      ((symMatFun (negBarrierDeriv ρ) (T t) (hT t) *
        ((2 / η) • (Matrix.diagonal ℓ - K t - η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t))))).trace)
      (Set.Icc a b) t :=
    fun t ht => hasDerivWithinAt_trace_symMatFun (by norm_num) (negBarrier_hasDerivAt ρ) (negBarrierDeriv_lip ρ)
      hT (hderiv t ht)
  have hψ_d_nn : ∀ t ∈ Set.Icc a b,
      0 ≤ (symMatFun (negBarrierDeriv ρ) (T t) (hT t) *
        ((2 / η) • (Matrix.diagonal ℓ - K t - η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t))))).trace := by
    intro t ht
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    refine mul_nonneg (by positivity) ?_
    set Q := symMatFun (fun x => posBarrierDeriv ρ (-x)) (T t) (hT t)
    have hQ_eq : symMatFun (negBarrierDeriv ρ) (T t) (hT t) = -Q := by
      have h1 := symMatFun_smul (-1 : ℝ) (fun x => posBarrierDeriv ρ (-x)) (hT t)
      rw [show negBarrierDeriv ρ = fun x => (-1 : ℝ) * posBarrierDeriv ρ (-x) by funext x; unfold negBarrierDeriv; ring,
        ← h1, neg_one_smul]
    rw [hQ_eq, Matrix.neg_mul, Matrix.trace_neg, neg_nonneg]
    have hQ_psd : Q.PosSemidef := symMatFun_posSemidef_of_nonneg _ (hT t) fun _ => by
      unfold posBarrierDeriv; positivity
    have hQ_K : 0 ≤ (Q * K t).trace := by
      have := trace_mul_le_of_posSemidef (by simpa using hQ_psd : (Q - 0).PosSemidef) (hK t ht)
      simpa using this
    have hQ_L : (Q * Matrix.diagonal ℓ).trace ≤ Q.trace := by
      have h1 : ((1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.diagonal ℓ).PosSemidef := by
        rw [show (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.diagonal ℓ = Matrix.diagonal (fun i => 1 - ℓ i) by
          ext i j; by_cases h : i = j <;> simp [h]]
        exact Matrix.posSemidef_diagonal_iff.mpr fun i => by linarith [hℓ i]
      have := trace_mul_le_of_posSemidef h1 hQ_psd
      rw [Matrix.one_mul, Matrix.trace_mul_comm (Matrix.diagonal ℓ) Q] at this
      exact this
    have hQ_M : Q.trace ≤ (Q * (η • matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t)))).trace := by
      have hM_eq : matM (truncMat ρ (T t) (hT t)) (truncMat_isHermitian ρ (T t) (hT t)) =
          symMatFun (fun x => (Real.sqrt (1 - truncFun ρ x ^ 2))⁻¹) (T t) (hT t) :=
        symMatFun_comp _ _ _ _
      rw [hM_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        show Q = symMatFun (fun x => posBarrierDeriv ρ (-x)) (T t) (hT t) from rfl, symMatFun_mul]
      have htr_f : ∀ (f : ℝ → ℝ), (symMatFun f (T t) (hT t)).trace = ∑ i : Fin N, f ((hT t).eigenvalues i) := fun f =>
        symMatFun_trace f (T t) (hT t)
      rw [htr_f, htr_f, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      set x := (hT t).eigenvalues i
      by_cases hx : x ≤ -ρ
      · have htr_le : truncFun ρ x ≤ -ρ := truncFun_le_of_le hρ0 hρ1 hx
        have htr_ge : -truncCap ρ ≤ truncFun ρ x := (abs_le.mp (abs_truncFun_le hρ0 hρ1 x)).1
        have hgt1 : -1 < truncFun ρ x := lt_of_lt_of_le (by linarith [truncCap_lt_one hρ1]) htr_ge
        have h1t : 0 < 1 - truncFun ρ x ^ 2 := by nlinarith
        have hle_η : Real.sqrt (1 - truncFun ρ x ^ 2) ≤ η := by
          have : 1 - truncFun ρ x ^ 2 ≤ η ^ 2 := by nlinarith [hηρ]
          exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hη.le)
        have hm_ge : 1 ≤ η * (Real.sqrt (1 - truncFun ρ x ^ 2))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr h1t)]; exact hle_η
        have hq_nn : 0 ≤ posBarrierDeriv ρ (-x) := by unfold posBarrierDeriv; positivity
        nlinarith
      · have hq0 : posBarrierDeriv ρ (-x) = 0 := by
          unfold posBarrierDeriv; rw [max_eq_right (by linarith)]; ring
        simp [hq0]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; linarith
  have hψ_mono : MonotoneOn ψ (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hψ_d t ht).continuousWithinAt)
      (fun t ht => (hψ_d t (interior_subset ht)).mono interior_subset)
      (fun t ht => hψ_d_nn t (interior_subset ht))
  have hψ_b : ψ b = 0 := by
    dsimp only [ψ]
    rw [symMatFun_trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (hT b).eigenvalues i = -ρ := by
      let e := (hT b).eigenvectorBasis i
      have he := (hT b).mulVec_eigenvectorBasis i
      have hne : e.ofLp ≠ 0 := fun h0 => by
        have horth := (hT b).eigenvectorBasis.orthonormal.1 i
        have he0 : e = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
        rw [show (hT b).eigenvectorBasis i = e from rfl, he0, norm_zero] at horth
        exact zero_ne_one horth
      have he' : ((-ρ) • (1 : Matrix (Fin N) (Fin N) ℝ)).mulVec e.ofLp = (hT b).eigenvalues i • e.ofLp := by
        rw [← hfin]; exact he
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at he'
      exact smul_left_injective ℝ hne he'.symm
    rw [hev]; unfold negBarrier posBarrier; simp
  intro t ht i
  have hψ_nn : 0 ≤ ψ t := by
    dsimp only [ψ]; rw [symMatFun_trace]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hψ_0 : ψ t = 0 := le_antisymm ((hψ_mono ht ⟨hab, le_rfl⟩ ht.2).trans_eq hψ_b) hψ_nn
  have hsum : ∑ j : Fin N, negBarrier ρ ((hT t).eigenvalues j) = 0 := by
    rwa [show ψ t = ∑ j : Fin N, negBarrier ρ ((hT t).eigenvalues j) from symMatFun_trace _ _ _] at hψ_0
  have hterm0 : negBarrier ρ ((hT t).eigenvalues i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
  have hmax0 : max (-(hT t).eigenvalues i - ρ) 0 = 0 := sq_eq_zero_iff.mp hterm0
  linarith [le_max_left (-(hT t).eigenvalues i - ρ) 0]


/-! ### 5. Shooting ODE existence and proof of `path_riesz_bound` (`lem:shoot`, `sec:path`) -/

section ShootingProof

/-- Symmetrization `symPart M = (1/2) (M + Mᵀ)`, always Hermitian and `1`-Lipschitz in Frobenius norm. -/
noncomputable def symPart {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

theorem symPart_isHermitian {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (symPart M).IsHermitian := by
  change (symPart M)ᴴ = symPart M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold symPart; rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem symPart_eq_self_of_isSymm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    symPart M = M := by
  unfold symPart; rw [hM.eq]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

theorem symPart_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    symPart A - symPart B = symPart (A - B) := by
  unfold symPart; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring

theorem frobNorm_symPart_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (symPart M) ≤ frobNorm M := by
  have hsq : frobNormSq (symPart M) ≤ frobNormSq M := by
    rw [frobNormSq_eq_sum, frobNormSq_eq_sum]
    have hpt : ∀ i j, (symPart M i j) ^ 2 ≤ (M i j ^ 2 + M j i ^ 2) / 2 := fun i j => by
      unfold symPart; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      nlinarith [sq_nonneg (M i j - M j i)]
    calc ∑ i : Fin N, ∑ j : Fin N, (symPart M i j) ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N, (M i j ^ 2 + M j i ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = ((∑ i, ∑ j, M i j ^ 2) + (∑ i, ∑ j, M j i ^ 2)) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, M i j ^ 2 := by rw [Finset.sum_comm (f := fun i j => M j i ^ 2)]; ring
  exact Real.sqrt_le_sqrt hsq

/-- Matrix `K` parameterized directly by a symmetric Gram matrix `G`. -/
noncomputable def KmatG {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v T hT * G * matRes v T hT) i j) / Real.pi

theorem KmatG_isSymm {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) : (KmatG T hT G).IsSymm := by
  ext i j; unfold KmatG; simp only [Matrix.transpose_apply, Matrix.of_apply]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  have hs : (matRes v T hT * G * matRes v T hT)ᵀ = matRes v T hT * G * matRes v T hT := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (matRes_isSymm v T hT).eq, hG.eq, Matrix.mul_assoc]
  exact (congrFun (congrFun hs j) i).symm

theorem KmatG_posSemidef {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) :
    (KmatG T hT G).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (KmatG_isSymm T hT (by simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.1.eq)).eq,
      fun w => ?_⟩
  have hr_c : ∀ a b, ContinuousOn (fun v => matRes v T hT a b) (Set.Icc (-1 : ℝ) 1) := fun a b => by
    let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    have heq : (fun v => matRes v T hT a b) = fun v => ∑ k, U a k * U b k * rScal v (hT.eigenvalues k) :=
      funext fun v => by
        change (U * Matrix.diagonal (fun k => rScal v (hT.eigenvalues k)) * Uᵀ) a b = _
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    rw [heq]
    have hsum : ∀ t' : Finset (Fin N), ContinuousOn (fun v => ∑ k ∈ t', U a k * U b k * rScal v (hT.eigenvalues k))
        (Set.Icc (-1 : ℝ) 1) := fun t' => by
      classical induction t' using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k u hk ih =>
        exact ((continuousOn_const.mul (rScal_continuousOn (hspec k))).add ih).congr fun v _ =>
          Finset.sum_insert (f := fun k => U a k * U b k * rScal v (hT.eigenvalues k)) hk
    exact hsum Finset.univ
  have hci : ∀ i j, IntegrableOn (fun v => (matRes v T hT * G * matRes v T hT) i j)
      (Set.Ioo (-1 : ℝ) 1) volume := fun i j => by
    have hsum_c : ∀ (f : Fin N → ℝ → ℝ) (t' : Finset (Fin N)), (∀ k ∈ t', ContinuousOn (f k) (Set.Icc (-1 : ℝ) 1)) →
        ContinuousOn (fun v => ∑ k ∈ t', f k v) (Set.Icc (-1 : ℝ) 1) := fun f t' hf => by
      classical induction t' using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k u hk ih =>
        exact ((hf k (Finset.mem_insert_self k u)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))).congr fun v _ =>
          Finset.sum_insert (f := fun x => f x v) hk
    have hc : ContinuousOn (fun v => (matRes v T hT * G * matRes v T hT) i j) (Set.Icc (-1 : ℝ) 1) := by
      simp only [Matrix.mul_apply]
      exact hsum_c _ Finset.univ fun k _ => (hsum_c _ Finset.univ fun l _ => (hr_c i l).mul continuousOn_const).mul (hr_c k j)
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have heq : star w ⬝ᵥ (KmatG T hT G).mulVec w =
      (∫ v in Set.Ioo (-1 : ℝ) 1, star w ⬝ᵥ (matRes v T hT * G * matRes v T hT).mulVec w) / Real.pi := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, KmatG, Matrix.of_apply,
      Finset.mul_sum]
    have hsimp : (∑ i : Fin N, ∑ j : Fin N, w i * ((∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v T hT * G * matRes v T hT) i j) / Real.pi * w j)) =
        (∑ i : Fin N, ∑ j : Fin N, w i * ((∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v T hT * G * matRes v T hT) i j) * w j)) / Real.pi := by
      simp_rw [show ∀ a b c : ℝ, a * (b / Real.pi * c) = a * (b * c) / Real.pi by intros; ring, ← Finset.sum_div]
    rw [hsimp]; congr 1
    calc ∑ i : Fin N, ∑ j : Fin N, w i * ((∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v T hT * G * matRes v T hT) i j) * w j)
        = ∑ i : Fin N, ∑ j : Fin N, ∫ v in Set.Ioo (-1 : ℝ) 1, w i * ((matRes v T hT * G * matRes v T hT) i j * w j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [integral_const_mul, integral_mul_const]
      _ = ∑ i : Fin N, ∫ v in Set.Ioo (-1 : ℝ) 1, ∑ j : Fin N, w i * ((matRes v T hT * G * matRes v T hT) i j * w j) :=
          Finset.sum_congr rfl fun i _ => (integral_finsetSum Finset.univ fun j _ => ((hci i j).mul_const _).const_mul _).symm
      _ = ∫ v in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin N, ∑ j : Fin N, w i * ((matRes v T hT * G * matRes v T hT) i j * w j) :=
          (integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => ((hci i j).mul_const _).const_mul _).symm
  rw [heq]
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioo fun v _ => ?_) Real.pi_pos.le
  have hps : (matRes v T hT * G * matRes v T hT).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, (matRes_isSymm v T hT).eq] using
      hG.conjTranspose_mul_mul_same (matRes v T hT)
  exact hps.dotProduct_mulVec_nonneg w

lemma matRes_conj_entry_int {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXs : ∀ i, |hX.eigenvalues i| < 1) (hYs : ∀ i, |hY.eigenvalues i| < 1)
    (G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    IntegrableOn (fun v => (matRes v X hX * G * matRes v Y hY) i j) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hr : ∀ (Z : Matrix (Fin N) (Fin N) ℝ) (hZ : Z.IsHermitian) (hZs : ∀ i, |hZ.eigenvalues i| < 1)
      (a b : Fin N), ContinuousOn (fun v => matRes v Z hZ a b) (Set.Icc (-1 : ℝ) 1) := fun Z hZ hZs a b => by
    let U : Matrix (Fin N) (Fin N) ℝ := (hZ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    have heq : (fun v => matRes v Z hZ a b) = fun v => ∑ k, U a k * U b k * rScal v (hZ.eigenvalues k) :=
      funext fun v => by
        change (U * Matrix.diagonal (fun k => rScal v (hZ.eigenvalues k)) * Uᵀ) a b = _
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    rw [heq]
    have hsum : ∀ t' : Finset (Fin N), ContinuousOn (fun v => ∑ k ∈ t', U a k * U b k * rScal v (hZ.eigenvalues k))
        (Set.Icc (-1 : ℝ) 1) := fun t' => by
      classical induction t' using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k u hk ih =>
        exact ((continuousOn_const.mul (rScal_continuousOn (hZs k))).add ih).congr fun v _ =>
          Finset.sum_insert (f := fun k => U a k * U b k * rScal v (hZ.eigenvalues k)) hk
    exact hsum Finset.univ
  have hsum_c : ∀ (f : Fin N → ℝ → ℝ) (t' : Finset (Fin N)), (∀ k ∈ t', ContinuousOn (f k) (Set.Icc (-1 : ℝ) 1)) →
      ContinuousOn (fun v => ∑ k ∈ t', f k v) (Set.Icc (-1 : ℝ) 1) := fun f t' hf => by
    classical induction t' using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert k u hk ih =>
      exact ((hf k (Finset.mem_insert_self k u)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))).congr fun v _ =>
        Finset.sum_insert (f := fun x => f x v) hk
  have hc : ContinuousOn (fun v => (matRes v X hX * G * matRes v Y hY) i j) (Set.Icc (-1 : ℝ) 1) := by
    simp only [Matrix.mul_apply]
    exact hsum_c _ Finset.univ fun k _ => (hsum_c _ Finset.univ fun l _ => (hr X hX hXs i l).mul continuousOn_const).mul (hr Y hY hYs k j)
  exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem frobNorm_KmatG_le {N : ℕ} {cap : ℝ} (hcap0 : 0 ≤ cap) (hcap1 : cap < 1)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) (hspec : ∀ i, |hT.eigenvalues i| ≤ cap)
    (G : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (KmatG T hT G) ≤ (2 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm G := by
  have h1c : 0 < 1 - cap ^ 2 := by nlinarith
  have hspec_lt : ∀ i, |hT.eigenvalues i| < 1 := fun i => lt_of_le_of_lt (hspec i) hcap1
  have hmul : ∀ A B : Matrix (Fin N) (Fin N) ℝ, frobNorm (A * B) ≤ frobNorm A * frobNorm B := fun A B => by
    unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
    exact Real.sqrt_le_sqrt (by simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le A B)
  have hpt : ∀ v ∈ Set.Ioo (-1 : ℝ) 1,
      frobNorm (matRes v T hT * G * matRes v T hT) ≤ ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm G := fun v hv => by
    have hR := frobNorm_matRes_le (abs_le.mpr (Set.Ioo_subset_Icc_self hv)) hcap0 hcap1 T hT hspec
    calc _ ≤ frobNorm (matRes v T hT) * frobNorm G * frobNorm (matRes v T hT) :=
          (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G * (Real.sqrt N / (1 - cap ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _)) hR (Real.sqrt_nonneg _)
            (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) h1c.le) (Real.sqrt_nonneg _))
      _ = _ := by field_simp [h1c.ne']; rw [show Real.sqrt N ^ 2 = (N : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hci : ∀ i j, IntegrableOn (fun v => (matRes v T hT * G * matRes v T hT) i j) (Set.Ioo (-1 : ℝ) 1) volume :=
    matRes_conj_entry_int T T hT hT hspec_lt hspec_lt G
  have hfi : IntegrableOn (fun v => toFrob (matRes v T hT * G * matRes v T hT)) (Set.Ioo (-1 : ℝ) 1) volume := by
    have hm : AEStronglyMeasurable (fun v => toFrob (matRes v T hT * G * matRes v T hT))
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
      have heq : (fun v => toFrob (matRes v T hT * G * matRes v T hT)) =
          fun v => ∑ p : Fin N × Fin N, (matRes v T hT * G * matRes v T hT) p.1 p.2 • EuclideanSpace.single p (1 : ℝ) := by
        ext v p; simp [toFrob, Pi.single_apply]
      rw [heq]
      exact Finset.aestronglyMeasurable_fun_sum _ fun p _ => (hci p.1 p.2).aestronglyMeasurable.smul_const _
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm G)
      (hC := eNorm_ne_top)).mono' hm ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => by
        rw [norm_toFrob]; exact hpt v hv)
  have hto : ‖toFrob (KmatG T hT G)‖ ≤ (2 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm G := by
    have heq : toFrob (KmatG T hT G) = (Real.pi)⁻¹ • ∫ v in Set.Ioo (-1 : ℝ) 1,
        toFrob (matRes v T hT * G * matRes v T hT) := by
      ext ⟨i, j⟩
      change (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v T hT * G * matRes v T hT) i j) / Real.pi = _
      rw [div_eq_inv_mul]; congr 1
      change _ = (EuclideanSpace.proj (i, j)) (∫ v in Set.Ioo (-1 : ℝ) 1, toFrob (matRes v T hT * G * matRes v T hT))
      exact (EuclideanSpace.proj (i, j)).integral_comp_comm hfi
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    have hbi := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (f := fun v => toFrob (matRes v T hT * G * matRes v T hT))
      (C := ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm G)
      ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => by rw [norm_toFrob]; exact hpt v hv)
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)] at hbi
    norm_num at hbi
    calc Real.pi⁻¹ * ‖∫ v in Set.Ioo (-1 : ℝ) 1, toFrob (matRes v T hT * G * matRes v T hT)‖
        ≤ Real.pi⁻¹ * (((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm G * 2) :=
          mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr Real.pi_pos.le)
      _ = (2 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm G := by ring
  rwa [norm_toFrob] at hto

theorem KmatG_equiv {N : ℕ} (s : Fin N → Bool)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (G : Matrix (Fin N) (Fin N) ℝ) :
    KmatG (signDiag s * T * signDiag s) (by
      have hS := signDiag_isSymm s
      change (signDiag s * T * signDiag s)ᴴ = _
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        hS.eq, (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hT.eq : Tᵀ = T),
        Matrix.mul_assoc])
      (signDiag s * G * signDiag s) =
    signDiag s * KmatG T hT G * signDiag s := by
  have hS_sq : signDiag s * signDiag s = 1 := signDiag_mul_self s
  have hR_eq : ∀ v : ℝ, matRes v (signDiag s * T * signDiag s) _ =
      signDiag s * matRes v T hT * signDiag s := fun v => by
    unfold matRes
    exact symMatFun_conj_signDiag s (rScal v) T hT
  ext i j; unfold KmatG; simp only [Matrix.of_apply]
  have hpt : ∀ v : ℝ,
      (matRes v (signDiag s * T * signDiag s) _ * (signDiag s * G * signDiag s) *
        matRes v (signDiag s * T * signDiag s) _) i j =
      boolSign (s i) * boolSign (s j) * (matRes v T hT * G * matRes v T hT) i j := fun v => by
    rw [hR_eq v]
    have hmat : (signDiag s * matRes v T hT * signDiag s) * (signDiag s * G * signDiag s) *
        (signDiag s * matRes v T hT * signDiag s) =
        signDiag s * (matRes v T hT * G * matRes v T hT) * signDiag s := by
      calc _ = signDiag s * matRes v T hT * (signDiag s * signDiag s) * G *
            (signDiag s * signDiag s) * matRes v T hT * signDiag s := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hS_sq, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmat]; cases hi : s i <;> cases hj : s j <;> simp [signDiag, boolSign, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp_rw [hpt, integral_const_mul]
  cases hi : s i <;> cases hj : s j <;> simp [signDiag, boolSign, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring

theorem frobNorm_KmatG_sub_le {N : ℕ} {cap : ℝ} (hcap0 : 0 ≤ cap) (hcap1 : cap < 1)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXs : ∀ i, |hX.eigenvalues i| ≤ cap) (hYs : ∀ i, |hY.eigenvalues i| ≤ cap)
    (G₁ G₂ : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (KmatG X hX G₁ - KmatG Y hY G₂) ≤
      (2 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (G₁ - G₂) +
      (8 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) *
        frobNorm G₂ * frobNorm (X - Y) := by
  have h1c : 0 < 1 - cap ^ 2 := by nlinarith
  have hXlt : ∀ i, |hX.eigenvalues i| < 1 := fun i => lt_of_le_of_lt (hXs i) hcap1
  have hYlt : ∀ i, |hY.eigenvalues i| < 1 := fun i => lt_of_le_of_lt (hYs i) hcap1
  have hmul : ∀ A B : Matrix (Fin N) (Fin N) ℝ, frobNorm (A * B) ≤ frobNorm A * frobNorm B := fun A B => by
    unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
    exact Real.sqrt_le_sqrt (by simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le A B)
  have hsplit : KmatG X hX G₁ - KmatG Y hY G₂ =
      KmatG X hX (G₁ - G₂) + (KmatG X hX G₂ - KmatG Y hY G₂) := by
    have hlin : KmatG X hX G₁ - KmatG X hX G₂ = KmatG X hX (G₁ - G₂) := by
      ext i j; unfold KmatG; simp only [Matrix.sub_apply, Matrix.of_apply, ← sub_div]; congr 1
      rw [← integral_sub (matRes_conj_entry_int X X hX hX hXlt hXlt G₁ i j)
        (matRes_conj_entry_int X X hX hX hXlt hXlt G₂ i j)]
      exact setIntegral_congr_fun measurableSet_Ioo fun v _ => by
        rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [← hlin]; abel
  have h1 := frobNorm_KmatG_le hcap0 hcap1 X hX hXs (G₁ - G₂)
  have h2 : frobNorm (KmatG X hX G₂ - KmatG Y hY G₂) ≤
      (8 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) *
        frobNorm G₂ * frobNorm (X - Y) := by
    let D (v : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
      matRes v X hX * G₂ * matRes v X hX - matRes v Y hY * G₂ * matRes v Y hY
    have hD_bd : ∀ v ∈ Set.Ioo (-1 : ℝ) 1, frobNorm (D v) ≤
        4 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G₂ * frobNorm (X - Y) :=
      fun v hv => by
        have hvl := abs_le.mpr (Set.Ioo_subset_Icc_self hv)
        have hdeq : D v = (matRes v X hX - matRes v Y hY) * G₂ * matRes v X hX +
            matRes v Y hY * G₂ * (matRes v X hX - matRes v Y hY) := by
          dsimp only [D]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
        have hRX := frobNorm_matRes_le hvl hcap0 hcap1 X hX hXs
        have hRY := frobNorm_matRes_le hvl hcap0 hcap1 Y hY hYs
        have hRd := frobNorm_matRes_sub_le hvl hcap0 hcap1 X Y hX hY hXs hYs
        have htri : frobNorm (D v) ≤
            frobNorm ((matRes v X hX - matRes v Y hY) * G₂ * matRes v X hX) +
            frobNorm (matRes v Y hY * G₂ * (matRes v X hX - matRes v Y hY)) := by
          rw [hdeq, ← norm_toFrob, ← norm_toFrob, ← norm_toFrob]
          exact norm_add_le (toFrob _) (toFrob _)
        have ha : frobNorm ((matRes v X hX - matRes v Y hY) * G₂ * matRes v X hX) ≤
            2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G₂ * frobNorm (X - Y) := by
          calc _ ≤ frobNorm (matRes v X hX - matRes v Y hY) * frobNorm G₂ * frobNorm (matRes v X hX) :=
                (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (Real.sqrt_nonneg _))
            _ ≤ (2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (X - Y)) * frobNorm G₂ * (Real.sqrt N / (1 - cap ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hRd (Real.sqrt_nonneg _)) hRX (Real.sqrt_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            _ = _ := by ring
        have hb : frobNorm (matRes v Y hY * G₂ * (matRes v X hX - matRes v Y hY)) ≤
            2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G₂ * frobNorm (X - Y) := by
          calc _ ≤ frobNorm (matRes v Y hY) * frobNorm G₂ * frobNorm (matRes v X hX - matRes v Y hY) :=
                (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (Real.sqrt_nonneg _))
            _ ≤ (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G₂ * (2 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * frobNorm (X - Y)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hRY (Real.sqrt_nonneg _)) hRd (Real.sqrt_nonneg _)
                  (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) h1c.le) (Real.sqrt_nonneg _))
            _ = _ := by ring
        linarith
    have hDi : IntegrableOn (fun v => toFrob (D v)) (Set.Ioo (-1 : ℝ) 1) volume := by
      have hm : AEStronglyMeasurable (fun v => toFrob (D v)) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
        have heq : (fun v => toFrob (D v)) =
            fun v => ∑ p : Fin N × Fin N, D v p.1 p.2 • EuclideanSpace.single p (1 : ℝ) := by
          ext v p; simp [toFrob, Pi.single_apply]
        rw [heq]
        exact Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
          ((matRes_conj_entry_int X X hX hX hXlt hXlt G₂ p.1 p.2).sub
            (matRes_conj_entry_int Y Y hY hY hYlt hYlt G₂ p.1 p.2)).aestronglyMeasurable.smul_const _
      exact (integrableOn_const (C := 4 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G₂ * frobNorm (X - Y))
        (hs := measure_Ioo_lt_top.ne) (hC := eNorm_ne_top)).mono' hm
        ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => by rw [norm_toFrob]; exact hD_bd v hv)
    have heq : toFrob (KmatG X hX G₂ - KmatG Y hY G₂) =
        (Real.pi)⁻¹ • ∫ v in Set.Ioo (-1 : ℝ) 1, toFrob (D v) := by
      ext ⟨i, j⟩
      change (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v X hX * G₂ * matRes v X hX) i j) / Real.pi -
        (∫ v in Set.Ioo (-1 : ℝ) 1, (matRes v Y hY * G₂ * matRes v Y hY) i j) / Real.pi = _
      rw [← sub_div, div_eq_inv_mul, ← integral_sub
        (matRes_conj_entry_int X X hX hX hXlt hXlt G₂ i j)
        (matRes_conj_entry_int Y Y hY hY hYlt hYlt G₂ i j)]
      congr 1
      exact (EuclideanSpace.proj (i, j)).integral_comp_comm hDi
    rw [← norm_toFrob, heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    have hbi := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (f := fun v => toFrob (D v))
      (C := 4 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G₂ * frobNorm (X - Y))
      ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => by rw [norm_toFrob]; exact hD_bd v hv)
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)] at hbi
    norm_num at hbi
    calc Real.pi⁻¹ * ‖∫ v in Set.Ioo (-1 : ℝ) 1, toFrob (D v)‖
        ≤ Real.pi⁻¹ * (4 * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) * frobNorm G₂ * frobNorm (X - Y) * 2) :=
          mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr Real.pi_pos.le)
      _ = (8 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2)) *
          frobNorm G₂ * frobNorm (X - Y) := by ring
  rw [hsplit, ← norm_toFrob]
  have htri := norm_add_le (toFrob (KmatG X hX (G₁ - G₂))) (toFrob (KmatG X hX G₂ - KmatG Y hY G₂))
  rw [norm_toFrob, norm_toFrob] at htri
  exact htri.trans (add_le_add h1 h2)

end ShootingProof

section PathMain

/-- Gronwall continuous-dependence estimate for two ODE solutions on `[a, b]`:
if `u' = F(t, u)`, `v' = G(t, v)`, `u a = v a`, `F` is `L`-Lipschitz in `u`, and
`‖F t (v t) - G t (v t)‖ ≤ ε` on `[a, b]`, then `‖u x - v x‖ ≤ ε * (b - a) * exp(L * (b - a))`. -/
theorem ode_gronwall_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b L ε : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    {F G : ℝ → E → E}
    (hLip : ∀ t ∈ Set.Icc a b, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    {u v : ℝ → E} (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_eq : ∀ x ∈ Set.Icc a b, u x = u a + ∫ t in a..x, F t (u t))
    (hv_eq : ∀ x ∈ Set.Icc a b, v x = v a + ∫ t in a..x, G t (v t))
    (hinit : u a = v a)
    (hFu : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun t => F t (u t)) volume a x)
    (hFv : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun t => F t (v t)) volume a x)
    (hGv : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun t => G t (v t)) volume a x)
    (hFG : ∀ t ∈ Set.Icc a b, ‖F t (v t) - G t (v t)‖ ≤ ε) :
    ∀ x ∈ Set.Icc a b, ‖u x - v x‖ ≤ ε * (b - a) * Real.exp (L * (b - a)) := by
  obtain ⟨x0, _, hx0⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
    ⟨a, le_rfl, hab⟩ (hu_cont.sub hv_cont).norm
  set D : ℝ := ‖u x0 - v x0‖
  have hD : ∀ x ∈ Set.Icc a b, ‖u x - v x‖ ≤ D := fun x hx => hx0 hx
  have hstep : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      ‖u x - v x‖ ≤ ε * (x - a) * (∑ j ∈ Finset.range k, (L * (x - a)) ^ j / (j.factorial : ℝ)) +
        D * (L * (x - a)) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hD x hx
    | succ k ih =>
      intro x hx
      have hdiff : u x - v x = (∫ t in a..x, (F t (u t) - F t (v t))) +
          (∫ t in a..x, (F t (v t) - G t (v t))) := by
        rw [hu_eq x hx, hv_eq x hx, hinit, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hFu x hx) (hGv x hx),
          ← intervalIntegral.integral_add ((hFu x hx).sub (hFv x hx)) ((hFv x hx).sub (hGv x hx))]
        refine intervalIntegral.integral_congr fun t _ => by abel
      rw [hdiff]
      have h1 : ‖∫ t in a..x, (F t (v t) - G t (v t))‖ ≤ ε * (x - a) := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t => F t (v t) - G t (v t)) (C := ε)
          (fun t ht => hFG t ((Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨le_rfl, hab⟩ hx)) ht))
        rwa [abs_of_nonneg (sub_nonneg.mpr hx.1)] at this
      have h2 : ‖∫ t in a..x, (F t (u t) - F t (v t))‖ ≤
          L * ∫ t in a..x, (ε * (t - a) * (∑ j ∈ Finset.range k, (L * (t - a)) ^ j / (j.factorial : ℝ)) +
            D * (L * (t - a)) ^ k / (k.factorial : ℝ)) := by
        have hi_rhs : IntervalIntegrable (fun t =>
            ε * (t - a) * (∑ j ∈ Finset.range k, (L * (t - a)) ^ j / (j.factorial : ℝ)) +
            D * (L * (t - a)) ^ k / (k.factorial : ℝ)) volume a x := by
          refine Continuous.intervalIntegrable ?_ a x
          exact (continuous_const.mul (continuous_id.sub continuous_const) |>.mul
            (continuous_finsetSum _ fun j _ =>
              ((continuous_const.mul (continuous_id.sub continuous_const)).pow j).div_const _)).add
            ((continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).pow k)).div_const _)
        calc ‖∫ t in a..x, (F t (u t) - F t (v t))‖
            ≤ ∫ t in a..x, ‖F t (u t) - F t (v t)‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
          _ ≤ ∫ t in a..x, L * (ε * (t - a) * (∑ j ∈ Finset.range k, (L * (t - a)) ^ j / (j.factorial : ℝ)) +
                D * (L * (t - a)) ^ k / (k.factorial : ℝ)) :=
              intervalIntegral.integral_mono_on hx.1 ((hFu x hx).sub (hFv x hx)).norm (hi_rhs.const_mul L) fun t ht =>
                (hLip t ⟨ht.1, ht.2.trans hx.2⟩ _ _).trans (mul_le_mul_of_nonneg_left (ih t ⟨ht.1, ht.2.trans hx.2⟩) hL)
          _ = _ := intervalIntegral.integral_const_mul _ _
      have hint_term : ∀ j : ℕ, L * ∫ t in a..x, ε * (t - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ)) ≤
          ε * (x - a) * ((L * (x - a)) ^ (j + 1) / ((j + 1).factorial : ℝ)) := fun j => by
        have hle_t : ∀ t ∈ Set.Icc a x, t - a ≤ x - a := fun t ht => by linarith [ht.2]
        have hpos_j : 0 ≤ (L * (x - a)) ^ j / (j.factorial : ℝ) := by positivity [sub_nonneg.mpr hx.1]
        have hc_l : IntervalIntegrable (fun t => ε * (t - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ))) volume a x :=
          (continuous_const.mul (continuous_id.sub continuous_const) |>.mul
            (((continuous_const.mul (continuous_id.sub continuous_const)).pow j).div_const _)).intervalIntegrable a x
        have hc_r : IntervalIntegrable (fun t => ε * (x - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ))) volume a x :=
          (continuous_const.mul
            (((continuous_const.mul (continuous_id.sub continuous_const)).pow j).div_const _)).intervalIntegrable a x
        have hm := intervalIntegral.integral_mono_on hx.1 hc_l hc_r fun t ht =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle_t t ht) hε) (by positivity [sub_nonneg.mpr ht.1])
        have hd : ∀ t : ℝ, HasDerivAt (fun s => (L * (s - a)) ^ (j + 1) / ((j + 1).factorial : ℝ))
            (L * ((L * (t - a)) ^ j / (j.factorial : ℝ))) t := fun t => by
          have h1' : HasDerivAt (fun s : ℝ => L * (s - a)) L t :=
            (((hasDerivAt_id t).sub_const a).const_mul L).congr_deriv (by ring)
          refine (((hasDerivAt_pow (j + 1) (L * (t - a))).comp t h1').div_const _).congr_deriv ?_
          rw [Nat.factorial_succ, Nat.add_sub_cancel]
          push_cast; field_simp [show ((j : ℝ) + 1) ≠ 0 by positivity,
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
        have heq_r : L * ∫ t in a..x, ε * (x - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ)) =
            ε * (x - a) * ((L * (x - a)) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm L (ε * (x - a)), mul_assoc,
            ← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
              ((continuous_const.mul (((continuous_const.mul (continuous_id.sub continuous_const)).pow j).div_const _)).intervalIntegrable a x)]
          simp [zero_pow (Nat.succ_ne_zero j)]
        linarith [mul_le_mul_of_nonneg_left hm hL, heq_r]
      have hint_D : L * ∫ t in a..x, D * (L * (t - a)) ^ k / (k.factorial : ℝ) =
          D * (L * (x - a)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hd : ∀ t : ℝ, HasDerivAt (fun s => D * (L * (s - a)) ^ (k + 1) / ((k + 1).factorial : ℝ))
            (L * (D * (L * (t - a)) ^ k / (k.factorial : ℝ))) t := fun t => by
          have h1' : HasDerivAt (fun s : ℝ => L * (s - a)) L t :=
            (((hasDerivAt_id t).sub_const a).const_mul L).congr_deriv (by ring)
          refine ((((hasDerivAt_pow (k + 1) (L * (t - a))).comp t h1').const_mul D).div_const _).congr_deriv ?_
          rw [Nat.factorial_succ, Nat.add_sub_cancel]
          push_cast; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity,
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            ((continuous_const.mul ((continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).pow k)).div_const _)).intervalIntegrable a x)]
        simp [zero_pow (Nat.succ_ne_zero k)]
      have hsplit2 : L * ∫ t in a..x, (ε * (t - a) * (∑ j ∈ Finset.range k, (L * (t - a)) ^ j / (j.factorial : ℝ)) +
            D * (L * (t - a)) ^ k / (k.factorial : ℝ)) =
          (∑ j ∈ Finset.range k, L * ∫ t in a..x, ε * (t - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ))) +
          L * ∫ t in a..x, D * (L * (t - a)) ^ k / (k.factorial : ℝ) := by
        have hI1 : IntervalIntegrable (fun t => ε * (t - a) * (∑ j ∈ Finset.range k, (L * (t - a)) ^ j / (j.factorial : ℝ))) volume a x :=
          (continuous_const.mul (continuous_id.sub continuous_const) |>.mul
            (continuous_finsetSum _ fun j _ =>
              ((continuous_const.mul (continuous_id.sub continuous_const)).pow j).div_const _)).intervalIntegrable a x
        have hI2 : IntervalIntegrable (fun t => D * (L * (t - a)) ^ k / (k.factorial : ℝ)) volume a x :=
          ((continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).pow k)).div_const _).intervalIntegrable a x
        rw [intervalIntegral.integral_add hI1 hI2, mul_add]; congr 1
        simp_rw [Finset.mul_sum]
        rw [← Finset.mul_sum]
        congr 1
        exact intervalIntegral.integral_finsetSum (μ := volume)
          (f := fun j t => ε * (t - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ))) fun j _ =>
          ((continuous_const.mul (continuous_id.sub continuous_const) |>.mul
            (((continuous_const.mul (continuous_id.sub continuous_const)).pow j).div_const _)).intervalIntegrable a x)
      have hsum_le : ∑ j ∈ Finset.range k, L * ∫ t in a..x, ε * (t - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ)) ≤
          ε * (x - a) * ∑ j ∈ Finset.range k, (L * (x - a)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hint_term j
      have hrange : ε * (x - a) + ε * (x - a) * ∑ j ∈ Finset.range k, (L * (x - a)) ^ (j + 1) / ((j + 1).factorial : ℝ) =
          ε * (x - a) * ∑ j ∈ Finset.range (k + 1), (L * (x - a)) ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_succ']; simp [mul_add, add_comm]
      calc ‖(∫ t in a..x, (F t (u t) - F t (v t))) + ∫ t in a..x, (F t (v t) - G t (v t))‖
          ≤ ‖∫ t in a..x, (F t (u t) - F t (v t))‖ + ‖∫ t in a..x, (F t (v t) - G t (v t))‖ :=
            norm_add_le _ _
        _ ≤ (L * ∫ t in a..x, (ε * (t - a) * (∑ j ∈ Finset.range k, (L * (t - a)) ^ j / (j.factorial : ℝ)) +
              D * (L * (t - a)) ^ k / (k.factorial : ℝ))) + ε * (x - a) := add_le_add h2 h1
        _ = ((∑ j ∈ Finset.range k, L * ∫ t in a..x, ε * (t - a) * ((L * (t - a)) ^ j / (j.factorial : ℝ))) +
              L * ∫ t in a..x, D * (L * (t - a)) ^ k / (k.factorial : ℝ)) + ε * (x - a) :=
              congrArg (fun z => z + ε * (x - a)) hsplit2
        _ ≤ (ε * (x - a) * ∑ j ∈ Finset.range k, (L * (x - a)) ^ (j + 1) / ((j + 1).factorial : ℝ) +
              D * (L * (x - a)) ^ (k + 1) / ((k + 1).factorial : ℝ)) + ε * (x - a) :=
              add_le_add (add_le_add hsum_le hint_D.le) le_rfl
        _ = ε * (x - a) * ∑ j ∈ Finset.range (k + 1), (L * (x - a)) ^ j / (j.factorial : ℝ) +
              D * (L * (x - a)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by linarith [hrange]
  intro x hx
  have hsum_exp : HasSum (fun j : ℕ => (L * (x - a)) ^ j / (j.factorial : ℝ)) (Real.exp (L * (x - a))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (L * (x - a))
  have ht1 : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, (L * (x - a)) ^ j / (j.factorial : ℝ))
      atTop (𝓝 (Real.exp (L * (x - a)))) := hsum_exp.tendsto_sum_nat
  have ht2 : Tendsto (fun k : ℕ => D * (L * (x - a)) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (L * (x - a))).tendsto_atTop_zero.const_mul D
  have ht : Tendsto (fun k : ℕ => ε * (x - a) * (∑ j ∈ Finset.range k, (L * (x - a)) ^ j / (j.factorial : ℝ)) +
      D * (L * (x - a)) ^ k / (k.factorial : ℝ)) atTop (𝓝 (ε * (x - a) * Real.exp (L * (x - a)))) := by
    simpa using (ht1.const_mul (ε * (x - a))).add ht2
  have hle := ge_of_tendsto ht (Eventually.of_forall fun k => hstep k x hx)
  have hxa : x - a ≤ b - a := by linarith [hx.2]
  exact hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxa hε)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxa hL))
    (Real.exp_pos _).le (mul_nonneg hε (sub_nonneg.mpr hab)))

/-- Smooth slice of a test function `u ∈ C_c^∞(Ω ⊆ ℝ^{m+1})`. -/
noncomputable def uSlice {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  u (euclSnocEquiv m (y, t))

/-- Partial derivative `∂_t u(y, t)` of a test function. -/
noncomputable def uSliceDt {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  testGrad u (Fin.last m) (euclSnocEquiv m (y, t))

theorem uSlice_hasDerivAt {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : TestFunction Ω u)
    (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s => uSlice u s y) (uSliceDt u t y) t := by
  have hpath : HasDerivAt (fun s : ℝ => euclSnocEquiv m (y, s))
      (EuclideanSpace.single (Fin.last m) 1) t := by
    have hpi : HasDerivAt (fun s : ℝ => fun j : Fin (m + 1) => Fin.snoc (α := fun _ => ℝ) (fun i : Fin m => y i) s j)
        (fun j : Fin (m + 1) => if j = Fin.last m then (1 : ℝ) else 0) t := by
      rw [hasDerivAt_pi]; intro j
      cases j using Fin.lastCases with
      | last =>
        have h1 : (fun s : ℝ => Fin.snoc (α := fun _ => ℝ) (fun i : Fin m => y i) s (Fin.last m)) = id :=
          funext fun s => Fin.snoc_last _ _
        rw [h1, if_pos rfl]; exact hasDerivAt_id t
      | cast i =>
        have h1 : (fun s : ℝ => Fin.snoc (α := fun _ => ℝ) (fun i : Fin m => y i) s i.castSucc) = fun _ => y i :=
          funext fun s => Fin.snoc_castSucc _ _ _
        rw [h1, if_neg (Fin.castSucc_ne_last i)]; exact hasDerivAt_const t (y i)
    have hclm := ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi)
    exact hclm.congr_of_eventuallyEq (Eventually.of_forall fun s => euclSnocEquiv_apply (y, s))
      |>.congr_deriv (by ext j; simp [PiLp.single_apply])
  have hf := (hu.1.differentiable (by simp) (euclSnocEquiv m (y, t))).hasFDerivAt
  have hcomp : HasDerivAt (fun s => u (euclSnocEquiv m (y, s)))
      (fderiv ℝ u (euclSnocEquiv m (y, t)) (EuclideanSpace.single (Fin.last m) 1)) t :=
    hf.comp_hasDerivAt t hpath
  exact hcomp

end PathMain

section PathComplete

/-- Slice `C_c^∞` test function is compactly supported and integrable on `ℝ^m`. -/
theorem uSlice_continuous_and_compact {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : TestFunction Ω u) :
    ∃ R : ℝ, 1 ≤ R ∧
      (∀ t y, R ≤ ‖y‖ ∨ R ≤ |t| → uSlice u t y = 0) ∧
      (∀ t y, R ≤ ‖y‖ ∨ R ≤ |t| → uSliceDt u t y = 0) ∧
      (∀ t y, |uSlice u t y| ≤ |uSlice u t y|) := by
  obtain ⟨R0, hR0⟩ := hu.2.1.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  set R : ℝ := max R0 1
  have hzero : ∀ t y, R ≤ ‖y‖ ∨ R ≤ |t| → euclSnocEquiv m (y, t) ∉ tsupport u := fun t y h hmem => by
    have hlt : ‖euclSnocEquiv m (y, t)‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hmem
    have hltR : ‖euclSnocEquiv m (y, t)‖ ^ 2 < R ^ 2 := by
      have : ‖euclSnocEquiv m (y, t)‖ < R := lt_of_lt_of_le hlt (le_max_left _ _)
      nlinarith [norm_nonneg (euclSnocEquiv m (y, t))]
    rw [euclSnocEquiv_norm_sq] at hltR
    rcases h with hy | ht
    · nlinarith [sq_nonneg t, norm_nonneg y, le_max_right R0 1]
    · nlinarith [sq_nonneg ‖y‖, abs_nonneg t, sq_abs t, le_max_right R0 1]
  refine ⟨R, le_max_right _ _, fun t y h => by unfold uSlice; exact image_eq_zero_of_notMem_tsupport (hzero t y h),
    fun t y h => ?_, fun _ _ => le_rfl⟩
  have hev : u =ᶠ[𝓝 (euclSnocEquiv m (y, t))] 0 := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds (hzero t y h)] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hf0 : fderiv ℝ u (euclSnocEquiv m (y, t)) = 0 :=
    ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv
  simp [uSliceDt, testGrad, hf0]

theorem uSlice_integrable_and_memLp {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : TestFunction Ω u) (t : ℝ) :
    Integrable (uSlice u t) volume ∧ MemLp (uSlice u t) 2 volume ∧
    Integrable (uSliceDt u t) volume ∧ MemLp (uSliceDt u t) 2 volume := by
  obtain ⟨R, hR1, h0, h0d, _⟩ := uSlice_continuous_and_compact hu
  have hc_slice : Continuous (uSlice u t) := by
    unfold uSlice; refine hu.1.continuous.comp ?_
    have : (fun y : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (y, t)) =
        fun y => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => y i) t) := funext fun y => euclSnocEquiv_apply (y, t)
    rw [this]; refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp (continuous_pi fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Fin.snoc_last] using continuous_const
    · simpa [Fin.snoc_castSucc] using (EuclideanSpace.proj i).continuous
  have hc_dt : Continuous (uSliceDt u t) := by
    unfold uSliceDt testGrad
    refine ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp ?_
    have : (fun y : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (y, t)) =
        fun y => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => y i) t) := funext fun y => euclSnocEquiv_apply (y, t)
    rw [this]; refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp (continuous_pi fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Fin.snoc_last] using continuous_const
    · simpa [Fin.snoc_castSucc] using (EuclideanSpace.proj i).continuous
  have hcs1 : HasCompactSupport (uSlice u t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy => by
      by_contra h; rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
      exact hy (h0 t y (Or.inl h.le))
  have hcs2 : HasCompactSupport (uSliceDt u t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy => by
      by_contra h; rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
      exact hy (h0d t y (Or.inl h.le))
  exact ⟨hc_slice.integrable_of_hasCompactSupport hcs1, hc_slice.memLp_of_hasCompactSupport hcs1,
    hc_dt.integrable_of_hasCompactSupport hcs2, hc_dt.memLp_of_hasCompactSupport hcs2⟩

/-- Slice Gram matrix `gramU u t i j = (2π)^{-m} ∫ cWt ξ * Re(Ahat (u_i(·, t)) ξ * conj(Ahat (u_j(·, t)) ξ)) dξ`. -/
noncomputable def gramU {m N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  gramC (fun i => uSlice (u i) t)

/-- Time derivative of `gramU u t`:
`gramU' u t i j = ∫ (∂_t u_i * cFun u_j + ∂_t u_j * cFun u_i)`. -/
noncomputable def gramU' {m N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    ∫ y : EuclideanSpace ℝ (Fin m),
      (uSliceDt (u i) t y * cFun (uSlice (u j) t) y +
       uSliceDt (u j) t y * cFun (uSlice (u i) t) y)

/-- `gramC` of a linear combination `A_i = ∑_j B_{ij} u_j` equals `B * gramU t * Bᵀ`. -/
theorem gramC_linear_comb {m N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (huint : ∀ j t, Integrable (uSlice (u j) t) volume)
    (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    gramC (fun i y => ∑ j : Fin N, B i j * uSlice (u j) t y) =
      B * gramU u t * Bᵀ := by
  have hAhat : ∀ i ξ, Ahat (fun y => ∑ j : Fin N, B i j * uSlice (u j) t y) ξ =
      ∑ j : Fin N, (B i j : ℂ) * Ahat (uSlice (u j) t) ξ := fun i ξ => by
    unfold Ahat fourierBar
    have hi : ∀ j : Fin N, Integrable (fun y =>
        Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((B i j * uSlice (u j) t y : ℝ) : ℂ)) volume :=
      fun j => by
        have hgi := (Complex.ofRealCLM.integrable_comp ((huint j t).const_mul (B i j))).norm
        refine hgi.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
            (Complex.ofRealCLM.integrable_comp ((huint j t).const_mul (B i j))).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl)
    rw [show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) *
        ((∑ j, B i j * uSlice (u j) t y : ℝ) : ℂ)) =
        fun y => ∑ j, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((B i j * uSlice (u j) t y : ℝ) : ℂ) by
          ext y; push_cast; rw [Finset.mul_sum],
      integral_finsetSum Finset.univ fun j _ => hi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((B i j * uSlice (u j) t y : ℝ) : ℂ)) =
      fun y => (B i j : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (uSlice (u j) t y : ℂ)) by
        ext y; push_cast; ring, integral_const_mul]
  ext i k; unfold gramC gramU; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hci : ∀ j l, Integrable (fun ξ => cWt ξ * (Ahat (uSlice (u j) t) ξ * starRingEnd ℂ (Ahat (uSlice (u l) t) ξ)).re) volume :=
    fun j l => (cWt_continuous.mul (Complex.continuous_re.comp
      ((Ahat_continuous (huint j t)).mul (Complex.continuous_conj.comp (Ahat_continuous (huint l t)))))).integrable_of_hasCompactSupport
      cWt_hasCompactSupport.mul_right
  have hexp_int : ∀ ξ, cWt ξ * (Ahat (fun y => ∑ j, B i j * uSlice (u j) t y) ξ *
      starRingEnd ℂ (Ahat (fun y => ∑ j, B k j * uSlice (u j) t y) ξ)).re =
      ∑ j : Fin N, ∑ l : Fin N, B i j * B k l *
        (cWt ξ * (Ahat (uSlice (u j) t) ξ * starRingEnd ℂ (Ahat (uSlice (u l) t) ξ)).re) := fun ξ => by
    rw [hAhat i ξ, hAhat k ξ, map_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal,
      show (B i j : ℂ) * Ahat (uSlice (u j) t) ξ * ((B k l : ℂ) * starRingEnd ℂ (Ahat (uSlice (u l) t) ξ)) =
        ((B i j * B k l : ℝ) : ℂ) * (Ahat (uSlice (u j) t) ξ * starRingEnd ℂ (Ahat (uSlice (u l) t) ξ)) by
          push_cast; ring,
      Complex.re_ofReal_mul]; ring
  simp_rw [hexp_int]
  rw [integral_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun l _ => (hci j l).const_mul _,
    Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum Finset.univ fun l _ => (hci j l).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]; unfold gramC; simp only [Matrix.of_apply]; ring

/-- `C¹` globally Lipschitz extension of `Real.arcsin` outside `[-ρ, ρ]` (`0 < ρ < 1`),
with derivative equal to `(√(1 - x²))⁻¹` on `[-ρ, ρ]`. -/
noncomputable def arcsinExt (ρ x : ℝ) : ℝ :=
  if ρ ≤ x then Real.arcsin ρ + (x - ρ) / Real.sqrt (1 - ρ ^ 2)
  else if x ≤ -ρ then -Real.arcsin ρ + (x + ρ) / Real.sqrt (1 - ρ ^ 2)
  else Real.arcsin x

noncomputable def arcsinExtDeriv (ρ x : ℝ) : ℝ :=
  (Real.sqrt (1 - (max (-ρ) (min ρ x)) ^ 2))⁻¹

theorem arcsinExt_eq_arcsin {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx : |x| ≤ ρ) :
    arcsinExt ρ x = Real.arcsin x := by
  have hx' := abs_le.mp hx
  unfold arcsinExt
  by_cases h1 : ρ ≤ x
  · have : x = ρ := le_antisymm hx'.2 h1; subst this; simp
  · by_cases h2 : x ≤ -ρ
    · have : x = -ρ := le_antisymm h2 hx'.1; subst this; simp [h1, Real.arcsin_neg]
    · simp [h1, h2]

theorem arcsinExtDeriv_eq {ρ x : ℝ} (hx : |x| ≤ ρ) :
    arcsinExtDeriv ρ x = (Real.sqrt (1 - x ^ 2))⁻¹ := by
  have hx' := abs_le.mp hx
  unfold arcsinExtDeriv; rw [min_eq_right hx'.2, max_eq_right hx'.1]

theorem arcsinExt_hasDerivAt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    HasDerivAt (arcsinExt ρ) (arcsinExtDeriv ρ x) x := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsρ : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1ρ
  by_cases h1 : ρ < x
  · have hev : arcsinExt ρ =ᶠ[𝓝 x] fun s => Real.arcsin ρ + (s - ρ) / Real.sqrt (1 - ρ ^ 2) := by
      filter_upwards [Ioi_mem_nhds h1] with s hs; unfold arcsinExt; rw [if_pos hs.le]
    have hd : HasDerivAt (fun s => Real.arcsin ρ + (s - ρ) / Real.sqrt (1 - ρ ^ 2)) (Real.sqrt (1 - ρ ^ 2))⁻¹ x := by
      simpa [one_div] using (((hasDerivAt_id x).sub_const ρ).div_const (Real.sqrt (1 - ρ ^ 2))).const_add (Real.arcsin ρ)
    have hdv : arcsinExtDeriv ρ x = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
      unfold arcsinExtDeriv; rw [min_eq_left h1.le, max_eq_right (by linarith)]
    rw [hdv]; exact hd.congr_of_eventuallyEq hev
  · push Not at h1
    by_cases h2 : x < -ρ
    · have hev : arcsinExt ρ =ᶠ[𝓝 x] fun s => -Real.arcsin ρ + (s + ρ) / Real.sqrt (1 - ρ ^ 2) := by
        filter_upwards [Iio_mem_nhds h2] with s hs; unfold arcsinExt
        have hs' : s < -ρ := Set.mem_Iio.mp hs
        rw [if_neg (by linarith), if_pos hs'.le]
      have hd : HasDerivAt (fun s => -Real.arcsin ρ + (s + ρ) / Real.sqrt (1 - ρ ^ 2)) (Real.sqrt (1 - ρ ^ 2))⁻¹ x := by
        simpa [one_div] using (((hasDerivAt_id x).add_const ρ).div_const (Real.sqrt (1 - ρ ^ 2))).const_add (-Real.arcsin ρ)
      have hdv : arcsinExtDeriv ρ x = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
        unfold arcsinExtDeriv; rw [min_eq_right (by linarith), max_eq_left h2.le, neg_sq]
      rw [hdv]; exact hd.congr_of_eventuallyEq hev
    · push Not at h2
      by_cases h1e : x = ρ
      · subst x
        have hdv : arcsinExtDeriv ρ ρ = (Real.sqrt (1 - ρ ^ 2))⁻¹ :=
          arcsinExtDeriv_eq (by rw [abs_of_pos hρ0])
        rw [hdv, hasDerivAt_iff_tendsto_slope_zero]
        have hleft : Tendsto (fun h : ℝ => h⁻¹ • (Real.arcsin (ρ + h) - Real.arcsin ρ)) (𝓝[<] 0) (𝓝 (Real.sqrt (1 - ρ ^ 2))⁻¹) := by
          have ha := Real.hasDerivAt_arcsin (by linarith : ρ ≠ -1) (by linarith : ρ ≠ 1)
          rw [hasDerivAt_iff_tendsto_slope_zero, one_div] at ha
          exact ha.mono_left (nhdsWithin_mono 0 fun y hy => ne_of_lt (Set.mem_Iio.mp hy))
        have hright : Tendsto (fun h : ℝ => h⁻¹ • (arcsinExt ρ (ρ + h) - arcsinExt ρ ρ)) (𝓝[>] 0) (𝓝 (Real.sqrt (1 - ρ ^ 2))⁻¹) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          unfold arcsinExt; rw [if_pos (by linarith), if_pos le_rfl, smul_eq_mul]
          field_simp [hh.ne', hsρ.ne']; ring
        have hleft' : Tendsto (fun h : ℝ => h⁻¹ • (arcsinExt ρ (ρ + h) - arcsinExt ρ ρ)) (𝓝[<] 0) (𝓝 (Real.sqrt (1 - ρ ^ 2))⁻¹) := by
          refine hleft.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (by linarith : -2 * ρ < 0)] with h ⟨hh1, hh2⟩
          rw [arcsinExt_eq_arcsin hρ0 hρ1 (abs_le.mpr ⟨by linarith, by linarith⟩),
            arcsinExt_eq_arcsin hρ0 hρ1 (abs_le.mpr ⟨by linarith, by linarith⟩)]
        have hunion : (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
          rw [← nhdsWithin_union]
          exact congrArg (fun S => 𝓝[S] (0 : ℝ)) (Set.ext fun y => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
            exact ne_iff_lt_or_gt)
        rw [hunion]
        exact Filter.Tendsto.sup hleft' hright
      · by_cases h2e : x = -ρ
        · subst h2e
          have hdv : arcsinExtDeriv ρ (-ρ) = (Real.sqrt (1 - (-ρ) ^ 2))⁻¹ :=
            arcsinExtDeriv_eq (by rw [abs_neg, abs_of_pos hρ0])
          rw [hdv, neg_sq, hasDerivAt_iff_tendsto_slope_zero]
          have hright : Tendsto (fun h : ℝ => h⁻¹ • (Real.arcsin (-ρ + h) - Real.arcsin (-ρ))) (𝓝[>] 0) (𝓝 (Real.sqrt (1 - ρ ^ 2))⁻¹) := by
            have ha := Real.hasDerivAt_arcsin (by linarith : -ρ ≠ -1) (by linarith : -ρ ≠ 1)
            rw [neg_sq, one_div, hasDerivAt_iff_tendsto_slope_zero] at ha
            exact ha.mono_left (nhdsWithin_mono 0 fun y hy => ne_of_gt (Set.mem_Ioi.mp hy))
          have hleft' : Tendsto (fun h : ℝ => h⁻¹ • (arcsinExt ρ (-ρ + h) - arcsinExt ρ (-ρ))) (𝓝[<] 0) (𝓝 (Real.sqrt (1 - ρ ^ 2))⁻¹) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
            unfold arcsinExt; rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_pos le_rfl, smul_eq_mul]
            field_simp [hh.ne, hsρ.ne']; ring
          have hright' : Tendsto (fun h : ℝ => h⁻¹ • (arcsinExt ρ (-ρ + h) - arcsinExt ρ (-ρ))) (𝓝[>] 0) (𝓝 (Real.sqrt (1 - ρ ^ 2))⁻¹) := by
            refine hright.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < 2 * ρ)] with h ⟨hh1, hh2⟩
            rw [arcsinExt_eq_arcsin hρ0 hρ1 (abs_le.mpr ⟨by linarith, by linarith⟩),
              arcsinExt_eq_arcsin hρ0 hρ1 (by rw [abs_neg, abs_of_pos hρ0])]
          rw [show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by
            rw [← nhdsWithin_union]; congr 1; ext y; simp only [Set.mem_compl_iff, Set.mem_singleton_iff,
              Set.mem_union, Set.mem_Iio, Set.mem_Ioi, ne_iff_lt_or_gt]]
          exact Filter.Tendsto.sup hleft' hright'
        · have hx_in : x ∈ Set.Ioo (-ρ) ρ := ⟨lt_of_le_of_ne h2 (Ne.symm h2e), lt_of_le_of_ne h1 h1e⟩
          have hev : arcsinExt ρ =ᶠ[𝓝 x] Real.arcsin := by
            filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with s hs
            exact arcsinExt_eq_arcsin hρ0 hρ1 (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
          rw [arcsinExtDeriv_eq (abs_le.mpr ⟨h2, h1⟩), ← one_div]
          have hne1 : x ≠ -1 := by linarith [hx_in.1]
          have hne2 : x ≠ 1 := by linarith [hx_in.2]
          exact (Real.hasDerivAt_arcsin hne1 hne2).congr_of_eventuallyEq hev

theorem arcsinExtDeriv_lip {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x y : ℝ) :
    |arcsinExtDeriv ρ x - arcsinExtDeriv ρ y| ≤ (1 - ρ ^ 2) ^ (-(3 : ℝ) / 2) * |x - y| := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcl : ∀ z : ℝ, |max (-ρ) (min ρ z)| ≤ ρ := fun z =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_lip : ∀ a b : ℝ, |max (-ρ) (min ρ a) - max (-ρ) (min ρ b)| ≤ |a - b| := fun a b => by
    have h1 : |max (-ρ) (min ρ a) - max (-ρ) (min ρ b)| ≤ max |(-ρ) - (-ρ)| |min ρ a - min ρ b| :=
      abs_max_sub_max_le_max _ _ _ _
    have h2 : |min ρ a - min ρ b| ≤ max |ρ - ρ| |a - b| :=
      abs_min_sub_min_le_max _ _ _ _
    rw [sub_self, abs_zero] at h1 h2
    rw [max_eq_right (abs_nonneg (min ρ a - min ρ b))] at h1
    rw [max_eq_right (abs_nonneg (a - b))] at h2
    exact h1.trans h2
  have hscal : ∀ u v : ℝ, |u| ≤ ρ → |v| ≤ ρ →
      |(Real.sqrt (1 - u ^ 2))⁻¹ - (Real.sqrt (1 - v ^ 2))⁻¹| ≤ (1 - ρ ^ 2) ^ (-(3 : ℝ) / 2) * |u - v| :=
    fun u v hu hv => by
      have hd : ∀ t ∈ Set.Icc (-ρ) ρ, HasDerivWithinAt (fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹)
          (t * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) (Set.Icc (-ρ) ρ) t := fun t ht => by
        have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t :=
          ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
        have h3 := ((Real.hasDerivAt_sqrt ht2.ne').comp t hsq).inv (Real.sqrt_pos.mpr ht2).ne'
        refine (h3.congr_deriv ?_).hasDerivWithinAt
        have hrp : (1 - t ^ 2) ^ (-(3 : ℝ) / 2) = (Real.sqrt (1 - t ^ 2) * (1 - t ^ 2))⁻¹ := by
          rw [show -(3 : ℝ) / 2 = -((1 : ℝ) / 2 + 1) by norm_num, Real.rpow_neg ht2.le,
            Real.rpow_add ht2, Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [hrp]; dsimp only [Function.comp_def]; rw [Real.sq_sqrt ht2.le]
        field_simp [(Real.sqrt_pos.mpr ht2).ne', ht2.ne']
      have hbd : ∀ t ∈ Set.Icc (-ρ) ρ, ‖t * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)‖ ≤ (1 - ρ ^ 2) ^ (-(3 : ℝ) / 2) := fun t ht => by
        have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht2 _)]
        exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos ht2 _).le (by linarith [abs_le.mpr ht])).trans
          (Real.rpow_le_rpow_of_nonpos h1ρ (by nlinarith [ht.1, ht.2]) (by norm_num))
      simpa [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Icc (-ρ) ρ) (abs_le.mp hv) (abs_le.mp hu)
  exact (hscal _ _ (hcl x) (hcl y)).trans
    (mul_le_mul_of_nonneg_left (hcl_lip x y) (Real.rpow_nonneg h1ρ.le _))

/-- Smoothness helper for `p = (t, y) ↦ euclSnocEquiv m (y, t)`. -/
theorem continuous_euclSnoc_prod (m : ℕ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (p.2, p.1)) := by
  let f (p : ℝ × EuclideanSpace ℝ (Fin m)) (j : Fin (m + 1)) : ℝ :=
    if h : j.val < m then p.2 ⟨j.val, h⟩ else p.1
  have h1 : Continuous f := continuous_pi fun j => by
    by_cases h : j.val < m
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) ⟨j.val, h⟩).continuous.comp continuous_snd).congr fun p => ?_
      dsimp only [f, Function.comp_def, EuclideanSpace.proj]; rw [dif_pos h]; rfl
    · refine (continuous_fst : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) => p.1).congr fun p => ?_
      dsimp only [f]; rw [dif_neg h]
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp h1).congr fun p => ?_
  rw [euclSnocEquiv_apply]; ext j; dsimp only [f]
  cases j using Fin.lastCases with
  | last => simp [Fin.snoc_last]
  | cast i => simp [Fin.snoc_castSucc, i.isLt]

theorem continuous_euclSnoc_slice (m : ℕ) (t : ℝ) :
    Continuous (fun y : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (y, t)) :=
  (continuous_euclSnoc_prod m).comp (continuous_const.prodMk continuous_id)

theorem contDiff_euclSnoc_slice (m : ℕ) (t : ℝ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (y, t)) := by
  let f (y : EuclideanSpace ℝ (Fin m)) (j : Fin (m + 1)) : ℝ :=
    if h : j.val < m then y ⟨j.val, h⟩ else t
  have h1 : ContDiff ℝ 1 f := contDiff_pi.mpr fun j => by
    by_cases h : j.val < m
    · let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj ⟨j.val, h⟩
      have he : (fun y => f y j) = L := funext fun y => by dsimp only [f]; rw [dif_pos h]; rfl
      rw [he]; exact L.contDiff
    · have he : (fun y : EuclideanSpace ℝ (Fin m) => f y j) = fun _ => t := funext fun y => by dsimp only [f]; rw [dif_neg h]
      rw [he]; exact contDiff_const
  have hcomp : ContDiff ℝ 1 (fun y => (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap (f y)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.contDiff.comp h1
  have hfeq : (fun y : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (y, t)) =
      fun y => (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap (f y) := by
    funext y; rw [euclSnocEquiv_apply]; ext j
    cases j using Fin.lastCases with
    | last => simp [f, Fin.snoc_last]
    | cast i => simp [f, Fin.snoc_castSucc, i.isLt]
  rw [hfeq]; exact hcomp

/-- Differentiability of `t ↦ Ahat (uSlice u t) ξ` for `u ∈ C_c^∞(Ω)`. -/
theorem Ahat_uSlice_hasDerivAt {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : TestFunction Ω u)
    (ξ : EuclideanSpace ℝ (Fin m)) (t0 : ℝ) :
    HasDerivAt (fun t => Ahat (uSlice u t) ξ) (Ahat (uSliceDt u t0) ξ) t0 := by
  obtain ⟨R, hR1, h0, h0d, _⟩ := uSlice_continuous_and_compact hu
  set K : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R
  have hK_c : IsCompact K := isCompact_closedBall 0 R
  have hK_m : MeasurableSet K := measurableSet_closedBall
  have hcont_dt : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => uSliceDt u p.1 p.2) := by
    unfold uSliceDt testGrad
    exact ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_euclSnoc_prod m)
  obtain ⟨p0, _, hp0⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod hK_c).exists_isMaxOn
    ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), by simp [K, show 0 ≤ R by linarith]⟩ hcont_dt.norm.continuousOn
  let M : ℝ := ‖uSliceDt u p0.1 p0.2‖
  have hp0' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ K, ‖uSliceDt u p.1 p.2‖ ≤ M := isMaxOn_iff.mp hp0
  have hbd : ∀ t ∈ Metric.ball t0 1, ∀ y : EuclideanSpace ℝ (Fin m), ‖uSliceDt u t y‖ ≤ M := fun t ht y => by
    by_cases hy : y ∈ K
    · rw [Metric.mem_ball, Real.dist_eq] at ht
      have hta := abs_lt.mp ht
      exact hp0' (t, y) ⟨⟨by linarith, by linarith⟩, hy⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [h0d t y (Or.inl hy.le), norm_zero]; exact norm_nonneg _
  have hbound_int : Integrable (K.indicator fun _ => M) volume :=
    (continuousOn_const.integrableOn_compact hK_c).integrable_indicator hK_m
  unfold Ahat fourierBar
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t0 zero_lt_one)
    (F := fun t y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (uSlice u t y : ℂ))
    (F' := fun t y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (uSliceDt u t y : ℂ))
    (bound := K.indicator fun _ => M)
    (Eventually.of_forall fun t =>
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul
        (Complex.continuous_ofReal.comp (hu.1.continuous.comp (continuous_euclSnoc_slice m t)))).aestronglyMeasurable)
    (by
      have hu_i := (uSlice_integrable_and_memLp hu t0).1
      exact (Complex.ofRealCLM.integrable_comp hu_i).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          (Complex.ofRealCLM.integrable_comp hu_i).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          change ‖Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (uSlice u t0 y : ℂ)‖ ≤ _
          rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl))
    (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_ofReal.comp (hcont_dt.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun y t ht => by
      rw [norm_mul, norm_exp_neg_I_mul, one_mul, Complex.norm_real]
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]; exact hbd t ht y
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        rw [Set.indicator_of_notMem (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy),
          h0d t y (Or.inl hy.le), norm_zero])
    hbound_int
    (Eventually.of_forall fun y t _ =>
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (uSlice_hasDerivAt hu y t)).const_mul _).congr_deriv
        (by simp))
  exact h.2

/-- Continuity and differentiability of `gramU u` for `u_i ∈ C_c^∞(Ω)`. -/
theorem gramU_hasDerivAt {m N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : Fin N → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ∀ i, TestFunction Ω (u i))
    (t0 : ℝ) (i j : Fin N) :
    HasDerivAt (fun t => gramU u t i j) (gramU' u t0 i j) t0 := by
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  set c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hA_bound : ∀ k : Fin N, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (t0 - 1) (t0 + 1), ∀ ξ,
      ‖Ahat (uSlice (u k) t) ξ‖ ≤ M ∧ ‖Ahat (uSliceDt (u k) t) ξ‖ ≤ M := fun k => by
    obtain ⟨R, hR1, h0, h0d, _⟩ := uSlice_continuous_and_compact (hu k)
    have hcu : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => uSlice (u k) p.1 p.2) :=
      (hu k).1.continuous.comp (continuous_euclSnoc_prod m)
    have hcd : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => uSliceDt (u k) p.1 p.2) :=
      (((hu k).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_euclSnoc_prod m)
    set KR : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R
    obtain ⟨p1, _, hp1⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_isMaxOn
      ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), ⟨⟨by linarith, by linarith⟩, by rw [Metric.mem_closedBall, dist_self]; linarith⟩⟩ hcu.norm.continuousOn
    obtain ⟨p2, _, hp2⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_isMaxOn
      ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), ⟨⟨by linarith, by linarith⟩, by rw [Metric.mem_closedBall, dist_self]; linarith⟩⟩ hcd.norm.continuousOn
    let C0 : ℝ := max ‖uSlice (u k) p1.1 p1.2‖ ‖uSliceDt (u k) p2.1 p2.2‖
    have hp1' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ KR, ‖uSlice (u k) p.1 p.2‖ ≤ C0 :=
      fun p hp => (isMaxOn_iff.mp hp1 p hp).trans (le_max_left _ _)
    have hp2' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ KR, ‖uSliceDt (u k) p.1 p.2‖ ≤ C0 :=
      fun p hp => (isMaxOn_iff.mp hp2 p hp).trans (le_max_right _ _)
    refine ⟨C0 * (volume KR).toReal,
      mul_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) ENNReal.toReal_nonneg, fun t ht ξ => ⟨?_, ?_⟩⟩
    · refine (Ahat_norm_le (uSlice_integrable_and_memLp (hu k) t).1 ξ).trans ?_
      rw [show (∫ y, ‖uSlice (u k) t y‖) = ∫ y in KR, ‖uSlice (u k) t y‖ by
        rw [← integral_indicator measurableSet_closedBall]; refine integral_congr_ae (Eventually.of_forall fun y => by
          by_cases hy : y ∈ KR
          · dsimp only; exact (Set.indicator_of_mem hy (fun y => ‖uSlice (u k) t y‖)).symm
          · dsimp only; rw [Set.indicator_of_notMem hy]
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
            rw [h0 t y (Or.inl hy.le), norm_zero])]
      calc _ ≤ ∫ _y in KR, C0 :=
            setIntegral_mono_on (uSlice_integrable_and_memLp (hu k) t).1.norm.integrableOn
              (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R))
              measurableSet_closedBall fun y hy => hp1' (t, y) ⟨ht, hy⟩
        _ = C0 * (volume KR).toReal := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    · refine (Ahat_norm_le (uSlice_integrable_and_memLp (hu k) t).2.2.1 ξ).trans ?_
      rw [show (∫ y, ‖uSliceDt (u k) t y‖) = ∫ y in KR, ‖uSliceDt (u k) t y‖ by
        rw [← integral_indicator measurableSet_closedBall]; refine integral_congr_ae (Eventually.of_forall fun y => by
          by_cases hy : y ∈ KR
          · dsimp only; exact (Set.indicator_of_mem hy (fun y => ‖uSliceDt (u k) t y‖)).symm
          · dsimp only; rw [Set.indicator_of_notMem hy]
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
            rw [h0d t y (Or.inl hy.le), norm_zero])]
      calc _ ≤ ∫ _y in KR, C0 :=
            setIntegral_mono_on (uSlice_integrable_and_memLp (hu k) t).2.2.1.norm.integrableOn
              (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R))
              measurableSet_closedBall fun y hy => hp2' (t, y) ⟨ht, hy⟩
        _ = C0 * (volume KR).toReal := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  obtain ⟨Mi, hMi, hbi⟩ := hA_bound i
  obtain ⟨Mj, hMj, hbj⟩ := hA_bound j
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t0 zero_lt_one)
    (μ := volume.restrict B₁)
    (F := fun t ξ => cWt ξ * (Ahat (uSlice (u i) t) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t) ξ)).re)
    (F' := fun t ξ => cWt ξ * ((Ahat (uSliceDt (u i) t) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t) ξ)).re +
      (Ahat (uSliceDt (u j) t) ξ * starRingEnd ℂ (Ahat (uSlice (u i) t) ξ)).re))
    (bound := fun _ => 2 * Mi * Mj)
    (Eventually.of_forall fun t => (cWt_continuous.mul (Complex.continuous_re.comp
      ((Ahat_continuous (uSlice_integrable_and_memLp (hu i) t).1).mul
        (Complex.continuous_conj.comp (Ahat_continuous (uSlice_integrable_and_memLp (hu j) t).1))))).aestronglyMeasurable)
    (((cWt_continuous.mul (Complex.continuous_re.comp
      ((Ahat_continuous (uSlice_integrable_and_memLp (hu i) t0).1).mul
        (Complex.continuous_conj.comp (Ahat_continuous (uSlice_integrable_and_memLp (hu j) t0).1))))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall)
    ((cWt_continuous.mul ((Complex.continuous_re.comp
      ((Ahat_continuous (uSlice_integrable_and_memLp (hu i) t0).2.2.1).mul
        (Complex.continuous_conj.comp (Ahat_continuous (uSlice_integrable_and_memLp (hu j) t0).1)))).add
      (Complex.continuous_re.comp
      ((Ahat_continuous (uSlice_integrable_and_memLp (hu j) t0).2.2.1).mul
        (Complex.continuous_conj.comp (Ahat_continuous (uSlice_integrable_and_memLp (hu i) t0).1)))))).aestronglyMeasurable)
    (Eventually.of_forall fun ξ t ht => by
      have htI : t ∈ Set.Icc (t0 - 1) (t0 + 1) := by
        have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ht); exact ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cWt_nonneg _)]
      have h1 : |(Ahat (uSliceDt (u i) t) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t) ξ)).re| ≤ Mi * Mj :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul (hbi t htI ξ).2 (hbj t htI ξ).1 (norm_nonneg _) hMi)
      have h2 : |(Ahat (uSliceDt (u j) t) ξ * starRingEnd ℂ (Ahat (uSlice (u i) t) ξ)).re| ≤ Mi * Mj :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, RCLike.norm_conj, mul_comm]
          exact mul_le_mul (hbi t htI ξ).1 (hbj t htI ξ).2 (norm_nonneg _) hMi)
      exact (mul_le_of_le_one_left (abs_nonneg _) (cWt_le_one _)).trans ((abs_add_le _ _).trans (by linarith)))
    (integrableOn_const (hs := hB_fin.ne) (C := 2 * Mi * Mj) (hC := eNorm_ne_top))
    (Eventually.of_forall fun ξ t _ => by
      have h1 := Ahat_uSlice_hasDerivAt (hu i) ξ t
      have h2 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (Ahat_uSlice_hasDerivAt (hu j) ξ t)
      have hm := h1.mul h2
      have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hm).const_mul (cWt ξ)
      refine hr.congr_deriv ?_
      dsimp only [Function.comp_def, Complex.reCLM_apply, ContinuousLinearMap.coe_comp]
      congr 1
      change (Ahat (uSliceDt (u i) t) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t) ξ) +
          Ahat (uSlice (u i) t) ξ * starRingEnd ℂ (Ahat (uSliceDt (u j) t) ξ)).re = _
      simp only [Complex.add_re]
      congr 1
      rw [show Ahat (uSlice (u i) t) ξ * starRingEnd ℂ (Ahat (uSliceDt (u j) t) ξ) =
        starRingEnd ℂ (Ahat (uSliceDt (u j) t) ξ * starRingEnd ℂ (Ahat (uSlice (u i) t) ξ)) by simp [mul_comm],
        Complex.conj_re])
  have hlhs_eq : (fun t => gramU u t i j) = fun t => c_m * ∫ ξ in B₁,
      cWt ξ * (Ahat (uSlice (u i) t) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t) ξ)).re := funext fun t => by
    unfold gramU gramC; simp only [Matrix.of_apply]; congr 1
    rw [← integral_indicator hB_m]; refine integral_congr_ae (Eventually.of_forall fun ξ => by
      by_cases hξ : ξ ∈ B₁
      · simp [Set.indicator_of_mem hξ]
      · simp [Set.indicator_of_notMem hξ, cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)])
  have hrhs_eq : c_m * ∫ ξ in B₁, cWt ξ *
      ((Ahat (uSliceDt (u i) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t0) ξ)).re +
       (Ahat (uSliceDt (u j) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u i) t0) ξ)).re) = gramU' u t0 i j := by
    have hswap_in : ∀ (a b : Fin N),
        c_m * ∫ ξ in B₁, cWt ξ * (Ahat (uSliceDt (u a) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u b) t0) ξ)).re =
        ∫ y : EuclideanSpace ℝ (Fin m), uSliceDt (u a) t0 y * cFun (uSlice (u b) t0) y := fun a b => by
      have ha1 := (uSlice_integrable_and_memLp (hu a) t0).2.2.1
      have hb1 := (uSlice_integrable_and_memLp (hu b) t0).1
      have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          Complex.exp (Complex.I * (inner ℝ p.2 p.1 : ℂ)) * ((cWt p.2 : ℂ) * Ahat (uSlice (u b) t0) p.2) * (uSliceDt (u a) t0 p.1 : ℂ))
          (volume.prod volume) :=
        (ha1.norm.mul_prod ((cWt_continuous.mul (Ahat_continuous hb1).norm).integrable_of_hasCompactSupport
          cWt_hasCompactSupport.mul_right)).mono'
          (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_snd.inner continuous_fst)))).mul
            (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd).mul
              ((Ahat_continuous hb1).comp continuous_snd))).mul
            ((Complex.continuous_ofReal.comp ((((hu a).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_euclSnoc_slice m t0))).comp continuous_fst)).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [norm_mul, norm_mul, norm_mul,
              show Complex.I * (inner ℝ p.2 p.1 : ℂ) = -Complex.I * ((-inner ℝ p.2 p.1 : ℝ) : ℂ) by push_cast; ring,
              norm_exp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _), Complex.norm_real]
            dsimp only [Pi.mul_apply]; ring_nf; exact le_rfl)
      have hc_eq : ((∫ y, uSliceDt (u a) t0 y * cFun (uSlice (u b) t0) y : ℝ) : ℂ) =
          (c_m : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (uSlice (u b) t0) ξ * starRingEnd ℂ (Ahat (uSliceDt (u a) t0) ξ)) := by
        rw [show ((∫ y, uSliceDt (u a) t0 y * cFun (uSlice (u b) t0) y : ℝ) : ℂ) =
            ∫ y, ((uSliceDt (u a) t0 y * cFun (uSlice (u b) t0) y : ℝ) : ℂ) from (integral_ofReal).symm,
          show (fun y => ((uSliceDt (u a) t0 y * cFun (uSlice (u b) t0) y : ℝ) : ℂ)) =
            fun y => (c_m : ℂ) * ∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (uSlice (u b) t0) ξ) * (uSliceDt (u a) t0 y : ℂ) by
              ext y; rw [Complex.ofReal_mul, cFun_eq_real hb1 y,
                show (uSliceDt (u a) t0 y : ℂ) * ((c_m : ℂ) * ∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (uSlice (u b) t0) ξ)) =
                  (c_m : ℂ) * ((∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (uSlice (u b) t0) ξ)) * (uSliceDt (u a) t0 y : ℂ)) by ring,
                ← integral_mul_const],
          integral_const_mul, MeasureTheory.integral_integral_swap hprod]
        congr 1; rw [← integral_indicator hB_m]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        by_cases hξ : ξ ∈ B₁
        · rw [Set.indicator_of_mem hξ]
          have hconj : starRingEnd ℂ (Ahat (uSliceDt (u a) t0) ξ) =
              ∫ y, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (uSliceDt (u a) t0 y : ℂ) := by
            unfold Ahat fourierBar; rw [← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun y => by
              simp [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I])
          rw [hconj, ← integral_const_mul, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        · simp [Set.indicator_of_notMem hξ, cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)]
      have hre := congrArg Complex.re hc_eq
      have hre_i : IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat (uSlice (u b) t0) ξ * starRingEnd ℂ (Ahat (uSliceDt (u a) t0) ξ))) B₁ volume :=
        (((Complex.continuous_ofReal.comp cWt_continuous).mul ((Ahat_continuous hb1).mul
          (Complex.continuous_conj.comp (Ahat_continuous ha1)))).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).mono_set Metric.ball_subset_closedBall
      rw [Complex.ofReal_re, Complex.re_ofReal_mul,
        show (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (uSlice (u b) t0) ξ * starRingEnd ℂ (Ahat (uSliceDt (u a) t0) ξ))).re =
          ∫ ξ in B₁, ((cWt ξ : ℂ) * (Ahat (uSlice (u b) t0) ξ * starRingEnd ℂ (Ahat (uSliceDt (u a) t0) ξ))).re from
            (Complex.reCLM.integral_comp_comm hre_i).symm] at hre
      rw [hre]; congr 1; refine setIntegral_congr_fun hB_m fun ξ _ => ?_
      rw [Complex.re_ofReal_mul]; congr 1
      rw [show Ahat (uSlice (u b) t0) ξ * starRingEnd ℂ (Ahat (uSliceDt (u a) t0) ξ) =
        starRingEnd ℂ (Ahat (uSliceDt (u a) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u b) t0) ξ)) by simp [mul_comm],
        Complex.conj_re]
    have hi_a := ((cWt_continuous.mul (Complex.continuous_re.comp
      ((Ahat_continuous (uSlice_integrable_and_memLp (hu i) t0).2.2.1).mul
        (Complex.continuous_conj.comp (Ahat_continuous (uSlice_integrable_and_memLp (hu j) t0).1))))).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).mono_set Metric.ball_subset_closedBall
    have hi_b := ((cWt_continuous.mul (Complex.continuous_re.comp
      ((Ahat_continuous (uSlice_integrable_and_memLp (hu j) t0).2.2.1).mul
        (Complex.continuous_conj.comp (Ahat_continuous (uSlice_integrable_and_memLp (hu i) t0).1))))).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).mono_set Metric.ball_subset_closedBall
    have hsp_i : Integrable (fun y => uSliceDt (u i) t0 y * cFun (uSlice (u j) t0) y) volume := by
      have h1 := (uSlice_integrable_and_memLp (hu i) t0).2.2.2
      have h2 := (cFun_memLp_two_and_plancherel (uSlice_integrable_and_memLp (hu j) t0).1).1
      exact h1.integrable_mul h2
    have hsp_j : Integrable (fun y => uSliceDt (u j) t0 y * cFun (uSlice (u i) t0) y) volume := by
      have h1 := (uSlice_integrable_and_memLp (hu j) t0).2.2.2
      have h2 := (cFun_memLp_two_and_plancherel (uSlice_integrable_and_memLp (hu i) t0).1).1
      exact h1.integrable_mul h2
    unfold gramU'; simp only [Matrix.of_apply]
    rw [show (fun ξ => cWt ξ * ((Ahat (uSliceDt (u i) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t0) ξ)).re +
        (Ahat (uSliceDt (u j) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u i) t0) ξ)).re)) =
      fun ξ => cWt ξ * (Ahat (uSliceDt (u i) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t0) ξ)).re +
        cWt ξ * (Ahat (uSliceDt (u j) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u i) t0) ξ)).re by ext ξ; ring,
      integral_add (show IntegrableOn (fun ξ => cWt ξ * (Ahat (uSliceDt (u i) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u j) t0) ξ)).re) B₁ volume from hi_a)
        (show IntegrableOn (fun ξ => cWt ξ * (Ahat (uSliceDt (u j) t0) ξ * starRingEnd ℂ (Ahat (uSlice (u i) t0) ξ)).re) B₁ volume from hi_b),
      mul_add, hswap_in i j, hswap_in j i, ← integral_add hsp_i hsp_j]
  rw [hlhs_eq, ← hrhs_eq]
  exact hdom.2.const_mul c_m

/-- 1D integration by parts for `Ahat` of a smooth compactly supported function on `ℝ^m`:
`Ahat (∂_a f) ξ = I * ξ_a * Ahat f ξ`. -/
theorem fourierBar_partial_eq {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (a : Fin m)
    (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    Ahat (fun y => fderiv ℝ f y (EuclideanSpace.single a 1)) ξ =
      Complex.I * (ξ a : ℂ) * Ahat f ξ := by
  obtain ⟨R0, hR0⟩ := hf_cs.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin m))
  set R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_zero : ∀ y : EuclideanSpace ℝ (Fin m), R ≤ ‖y‖ → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have : ‖y‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hm
      linarith [le_max_left R0 1]
  have hdf_zero : ∀ y : EuclideanSpace ℝ (Fin m), R ≤ ‖y‖ →
      fderiv ℝ f y (EuclideanSpace.single a 1) = 0 := fun y hy => by
    have hnot : y ∉ tsupport f := fun hm => by
      have : ‖y‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hm
      linarith [le_max_left R0 1]
    have hev : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    simp [((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev).fderiv]
  let updateCoord (y : EuclideanSpace ℝ (Fin m)) (s : ℝ) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m => if i = a then s else y i)
  have h1d : ∀ y : EuclideanSpace ℝ (Fin m),
      ∫ s : ℝ, Complex.exp (-Complex.I * (ξ a * s : ℂ)) * (fderiv ℝ f (updateCoord y s) (EuclideanSpace.single a 1) : ℂ) =
      Complex.I * (ξ a : ℂ) * ∫ s : ℝ, Complex.exp (-Complex.I * (ξ a * s : ℂ)) * (f (updateCoord y s) : ℂ) := fun y => by
    have hnorm_ge : ∀ s : ℝ, R ≤ |s| → R ≤ ‖updateCoord y s‖ := fun s hs => by
      have hsq : s ^ 2 ≤ ‖updateCoord y s‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖updateCoord y s i‖) (Finset.mem_univ a)
        simpa [updateCoord, Real.norm_eq_abs, sq_abs] using this
      nlinarith [sq_abs s, abs_nonneg s, norm_nonneg (updateCoord y s)]
    have hsupp_f : ∀ s : ℝ, R ≤ |s| → f (updateCoord y s) = 0 := fun s hs => hf_zero _ (hnorm_ge s hs)
    have hsupp_d : ∀ s : ℝ, R ≤ |s| → fderiv ℝ f (updateCoord y s) (EuclideanSpace.single a 1) = 0 :=
      fun s hs => hdf_zero _ (hnorm_ge s hs)
    have hl : ∫ s : ℝ, Complex.exp (-Complex.I * (ξ a * s : ℂ)) *
        (fderiv ℝ f (updateCoord y s) (EuclideanSpace.single a 1) : ℂ) =
        ∫ s in (-R)..R, Complex.exp (-Complex.I * (ξ a * s : ℂ)) *
          (fderiv ℝ f (updateCoord y s) (EuclideanSpace.single a 1) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Ioc (-R) R
      · simp [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        have habs : R ≤ |s| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
          rcases hs with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hsupp_d s habs]
    have hr : ∫ s : ℝ, Complex.exp (-Complex.I * (ξ a * s : ℂ)) * (f (updateCoord y s) : ℂ) =
        ∫ s in (-R)..R, Complex.exp (-Complex.I * (ξ a * s : ℂ)) * (f (updateCoord y s) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Ioc (-R) R
      · simp [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        have habs : R ≤ |s| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
          rcases hs with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hsupp_f s habs]
    rw [hl, hr, ← intervalIntegral.integral_const_mul]
    have hd_prod : ∀ s : ℝ, HasDerivAt
        (fun t : ℝ => Complex.exp (-Complex.I * (ξ a * t : ℂ)) * (f (updateCoord y t) : ℂ))
        ((-Complex.I * (ξ a : ℂ)) * (Complex.exp (-Complex.I * (ξ a * s : ℂ)) * (f (updateCoord y s) : ℂ)) +
         Complex.exp (-Complex.I * (ξ a * s : ℂ)) * (fderiv ℝ f (updateCoord y s) (EuclideanSpace.single a 1) : ℂ)) s :=
      fun s => by
        have hpath : HasDerivAt (updateCoord y) (EuclideanSpace.single a 1) s := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin m => if i = a then r else y i)
              (fun i : Fin m => if i = a then (1 : ℝ) else 0) s := by
            rw [hasDerivAt_pi]; intro i
            by_cases hia : i = a
            · exact ((hasDerivAt_id s).congr_of_eventuallyEq (Eventually.of_forall fun r => (if_pos hia : (if i = a then r else y i) = r))).congr_deriv (if_pos hia).symm
            · exact ((hasDerivAt_const s (y i)).congr_of_eventuallyEq (Eventually.of_forall fun r => (if_neg hia : (if i = a then r else y i) = y i))).congr_deriv (if_neg hia).symm
          exact ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpi).congr_deriv
            (by ext i; simp [PiLp.single_apply])
        have hf_r : HasDerivAt (fun t : ℝ => f (updateCoord y t))
            (fderiv ℝ f (updateCoord y s) (EuclideanSpace.single a 1)) s :=
          (hf_cd.differentiable (by simp) (updateCoord y s)).hasFDerivAt.comp_hasDerivAt s hpath
        have hf_d := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf_r)
        have he_d : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * ((ξ a : ℂ) * (t : ℂ))))
            (Complex.exp (-Complex.I * ((ξ a : ℂ) * (s : ℂ))) * (-Complex.I * (ξ a : ℂ))) s :=
          ((Complex.hasDerivAt_exp _).comp s ((Complex.ofRealCLM.hasDerivAt.const_mul (ξ a : ℂ)).const_mul (-Complex.I))).congr_deriv (by simp)
        refine (he_d.mul hf_d).congr_deriv ?_; dsimp only [Function.comp_def]; simp; ring
    have hc_u : Continuous (updateCoord y) := by
      have h1 : Continuous (fun s : ℝ => fun i : Fin m => if i = a then s else y i) :=
        continuous_pi fun i => by
          by_cases hia : i = a
          · exact continuous_id.congr fun s => (if_pos hia).symm
          · exact continuous_const.congr fun s => (if_neg hia).symm
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp h1
    have hftc_i1 : IntervalIntegrable (fun s : ℝ => (-Complex.I * (ξ a : ℂ)) *
        (Complex.exp (-Complex.I * ((ξ a : ℂ) * (s : ℂ))) * (f (updateCoord y s) : ℂ))) volume (-R) R :=
      (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).mul
        (Complex.continuous_ofReal.comp (hf_cd.continuous.comp hc_u)))).intervalIntegrable (-R) R
    have hftc_i2 : IntervalIntegrable (fun s : ℝ => Complex.exp (-Complex.I * ((ξ a : ℂ) * (s : ℂ))) *
        (fderiv ℝ f (updateCoord y s) (EuclideanSpace.single a 1) : ℂ)) volume (-R) R :=
      ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).mul
        (Complex.continuous_ofReal.comp (((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const).comp hc_u))).intervalIntegrable (-R) R
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_prod s) (hftc_i1.add hftc_i2)
    rw [hsupp_f R (by rw [abs_of_pos hR_pos]), hsupp_f (-R) (by rw [abs_neg, abs_of_pos hR_pos])] at hftc
    simp only [Complex.ofReal_zero, mul_zero, sub_self] at hftc
    rw [intervalIntegral.integral_add hftc_i1 hftc_i2, intervalIntegral.integral_const_mul] at hftc
    rw [intervalIntegral.integral_const_mul]; linear_combination hftc
  -- Lift `h1d` to `ℝ^m` via Fubini on the `a`-th coordinate!
  by_cases hm0 : m = 0
  · subst hm0; exact Fin.elim0 a
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  let e_split : ℝ × (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) a).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))
  have hmp : MeasurePreserving e_split (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (ι := Fin (k + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) a).symm
  have hsplit_upd : ∀ (x : Fin k → ℝ) (s : ℝ),
      e_split (s, x) = updateCoord (e_split (0, x)) s := fun x s => by
    ext i; dsimp only [e_split, updateCoord, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hia : i = a
    · subst hia; simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia
      simp [Fin.insertNth_apply_succAbove, hia]
  have hinner_eq : ∀ (x : Fin k → ℝ) (s : ℝ),
      inner ℝ ξ (e_split (s, x)) = ξ a * s + ∑ j : Fin k, ξ (a.succAbove j) * x j := fun x s => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succAbove _ a]
    congr 1
    · dsimp only [e_split, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp [Fin.insertNth_apply_same, mul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [e_split, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp [Fin.insertNth_apply_succAbove, mul_comm]
  have hprod_int : ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) → ℝ),
      Continuous g → HasCompactSupport g →
      Integrable (fun p : ℝ × (Fin k → ℝ) => Complex.exp (-Complex.I * (inner ℝ ξ (e_split p) : ℂ)) * (g (e_split p) : ℂ))
        (volume.prod volume) := fun g hgc hgcs =>
    (hmp.integrable_comp_emb e_split.measurableEmbedding).mpr
      ((Complex.ofRealCLM.integrable_comp (hgc.integrable_of_hasCompactSupport hgcs)).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul (Complex.continuous_ofReal.comp hgc)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          change ‖Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (g y : ℂ)‖ ≤ _
          rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl))
  have hdf_cont : Continuous (fun y => fderiv ℝ f y (EuclideanSpace.single a 1)) :=
    (hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cs : HasCompactSupport (fun y => fderiv ℝ f y (EuclideanSpace.single a 1)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy => by
      by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
      exact hy (hdf_zero y hn.le)
  unfold Ahat fourierBar
  rw [← hmp.integral_comp e_split.measurableEmbedding, ← hmp.integral_comp e_split.measurableEmbedding,
    MeasureTheory.integral_prod_symm _ (hprod_int _ hdf_cont hdf_cs),
    MeasureTheory.integral_prod_symm _ (hprod_int _ hf_cd.continuous hf_cs),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  set c_x : ℂ := Complex.exp (-Complex.I * ((∑ j : Fin k, ξ (a.succAbove j) * x j : ℝ) : ℂ))
  have hfac' : ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) → ℝ),
      ∫ s : ℝ, Complex.exp (-Complex.I * (inner ℝ ξ (e_split (s, x)) : ℂ)) * (g (e_split (s, x)) : ℂ) =
      c_x * ∫ s : ℝ, Complex.exp (-Complex.I * (ξ a * s : ℂ)) * (g (updateCoord (e_split (0, x)) s) : ℂ) :=
    fun g => (integral_congr_ae (Eventually.of_forall fun s => by
      dsimp only
      rw [hinner_eq x s, hsplit_upd x s]; push_cast
      rw [show -Complex.I * ((ξ a : ℂ) * (s : ℂ) + ∑ j : Fin k, (ξ (a.succAbove j) : ℂ) * (x j : ℂ)) =
        (-Complex.I * ∑ j : Fin k, (ξ (a.succAbove j) : ℂ) * (x j : ℂ)) + (-Complex.I * ((ξ a : ℂ) * (s : ℂ))) by ring,
        Complex.exp_add]; dsimp only [c_x]; push_cast; ring)).trans (integral_const_mul _ _)
  change (∫ s : ℝ, Complex.exp (-Complex.I * (inner ℝ ξ (e_split (s, x)) : ℂ)) *
      ((fderiv ℝ f (e_split (s, x)) (EuclideanSpace.single a 1) : ℝ) : ℂ)) =
    Complex.I * (ξ a : ℂ) * ∫ s : ℝ, Complex.exp (-Complex.I * (inner ℝ ξ (e_split (s, x)) : ℂ)) *
      ((f (e_split (s, x)) : ℝ) : ℂ)
  rw [hfac' (fun y => fderiv ℝ f y (EuclideanSpace.single a 1)), hfac' f]
  rw [h1d (e_split (0, x))]; ring

/-- Exact Plancherel slice identity:
`normAS2 A - normAC2 A = ∑_i (∫ |∇_y A_i|² - ∫ A_i²)` for `A_i ∈ C_c^∞(ℝ^m)`. -/
theorem slice_normAS_sub_normAC_eq {m N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : Fin N → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ∀ i, TestFunction Ω (u i))
    (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    let A (i : Fin N) (y : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ j, B i j * uSlice (u j) t y
    normAS2 A - normAC2 A =
      ∑ i : Fin N, ((∑ a : Fin m, ∫ y : EuclideanSpace ℝ (Fin m),
          (∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) ^ 2) -
        ∫ y : EuclideanSpace ℝ (Fin m), A i y ^ 2) := by
  intro A
  have hA_int : ∀ i, Integrable (A i) volume := fun i =>
    integrable_finsetSum _ fun j _ => (uSlice_integrable_and_memLp (hu j) t).1.const_mul _
  have hA_L2 : ∀ i, MemLp (A i) 2 volume := fun i => by
    have : ∀ s : Finset (Fin N), MemLp (fun y => ∑ j ∈ s, B i j * uSlice (u j) t y) 2 volume := fun s => by
      classical induction s using Finset.induction_on with
      | empty => simp
      | @insert a r ha ih =>
        exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun j => B i j * uSlice (u j) t y) ha).symm)
          (((uSlice_integrable_and_memLp (hu a) t).2.1.const_mul _).add ih)
    exact this Finset.univ
  have hpart_int : ∀ i (a : Fin m),
      Integrable (fun y => ∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) volume ∧
      MemLp (fun y => ∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) 2 volume ∧
      (∀ ξ, Ahat (fun y => ∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) ξ =
        Complex.I * (ξ a : ℂ) * Ahat (A i) ξ) := fun i a => by
    have hc_g : ∀ j, Continuous (fun y : EuclideanSpace ℝ (Fin m) => testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) := fun j =>
      (((hu j).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_euclSnoc_slice m t)
    have hcs_j : ∀ j, HasCompactSupport (fun y : EuclideanSpace ℝ (Fin m) => testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) := fun j => by
      obtain ⟨R0, hR0⟩ := (hu j).2.1.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R0 1)) fun y hy => ?_
      by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hnt : euclSnocEquiv m (y, t) ∉ tsupport (u j) := fun hm => by
        have hlt : ‖euclSnocEquiv m (y, t)‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hm
        have hltR : ‖euclSnocEquiv m (y, t)‖ ^ 2 < (max R0 1) ^ 2 := by
          have : ‖euclSnocEquiv m (y, t)‖ < max R0 1 := lt_of_lt_of_le hlt (le_max_left _ _)
          nlinarith [norm_nonneg (euclSnocEquiv m (y, t))]
        rw [euclSnocEquiv_norm_sq] at hltR; nlinarith [sq_nonneg t, norm_nonneg y, le_max_right R0 1]
      have hev : u j =ᶠ[𝓝 (euclSnocEquiv m (y, t))] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnt] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      exact hy (by simp [testGrad, ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv])
    have hc_sum : Continuous (fun y : EuclideanSpace ℝ (Fin m) => ∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (hc_g j)
    have hcs_sum : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin m) => ∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) := by
      have : ∀ s : Finset (Fin N), HasCompactSupport (fun y : EuclideanSpace ℝ (Fin m) => ∑ j ∈ s, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) := fun s => by
        classical induction s using Finset.induction_on with
        | empty => simp [HasCompactSupport]
        | @insert b r hb ih =>
          have : (fun y => ∑ j ∈ insert b r, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) =
            fun y => B i b * testGrad (u b) a.castSucc (euclSnocEquiv m (y, t)) +
              ∑ j ∈ r, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t)) := funext fun y => Finset.sum_insert hb
          rw [this]; exact ((hcs_j b).mul_left).add ih
      exact this Finset.univ
    refine ⟨hc_sum.integrable_of_hasCompactSupport hcs_sum, hc_sum.memLp_of_hasCompactSupport hcs_sum, fun ξ => ?_⟩
    -- 1D integration by parts in coordinate `a`!
    have hA_cd : ContDiff ℝ 1 (A i) :=
      ContDiff.sum fun j _ => contDiff_const.mul (((hu j).1.of_le (by simp)).comp (contDiff_euclSnoc_slice m t))
    have hA_cs : HasCompactSupport (A i) := by
      have : ∀ s : Finset (Fin N), HasCompactSupport (fun y : EuclideanSpace ℝ (Fin m) => ∑ j ∈ s, B i j * uSlice (u j) t y) := fun s => by
        classical induction s using Finset.induction_on with
        | empty => simp [HasCompactSupport]
        | @insert b r hb ih =>
          obtain ⟨R0, hR0⟩ := (hu b).2.1.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
          have hb_cs : HasCompactSupport (uSlice (u b) t) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R0 1)) fun y hy => by
              by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
              apply hy; unfold uSlice; exact image_eq_zero_of_notMem_tsupport fun hm => by
                have hlt : ‖euclSnocEquiv m (y, t)‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hR0 hm
                have hltR : ‖euclSnocEquiv m (y, t)‖ ^ 2 < (max R0 1) ^ 2 := by
                  have : ‖euclSnocEquiv m (y, t)‖ < max R0 1 := lt_of_lt_of_le hlt (le_max_left _ _)
                  nlinarith [norm_nonneg (euclSnocEquiv m (y, t))]
                rw [euclSnocEquiv_norm_sq] at hltR; nlinarith [sq_nonneg t, norm_nonneg y, le_max_right R0 1]
          rw [show (fun y => ∑ j ∈ insert b r, B i j * uSlice (u j) t y) =
            fun y => B i b * uSlice (u b) t y + ∑ j ∈ r, B i j * uSlice (u j) t y from funext fun y => Finset.sum_insert hb]
          exact (hb_cs.mul_left).add ih
      exact this Finset.univ
    have hibp := fourierBar_partial_eq (fun y => A i y) a hA_cd hA_cs ξ
    have hfd_eq : ∀ y, fderiv ℝ (fun y => A i y) y (EuclideanSpace.single a 1) =
        ∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t)) := fun y => by
      have hd_j : ∀ j, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) => B i j * uSlice (u j) t y)
          (B i j • ((fderiv ℝ (u j) (euclSnocEquiv m (y, t))).comp
            (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (y, t)) y))) y := fun j =>
        (((hu j).1.differentiable (by simp) _).hasFDerivAt.comp y
          ((contDiff_euclSnoc_slice m t).differentiable (by simp) y).hasFDerivAt).const_mul (B i j)
      have hd_sum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) => hd_j j
      have hf_eq := hd_sum.fderiv
      have hdir : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (y, t)) y (EuclideanSpace.single a 1) =
          EuclideanSpace.single a.castSucc 1 := by
        have hlin : HasDerivAt (fun s : ℝ => euclSnocEquiv m (y + s • EuclideanSpace.single a 1, t))
            (EuclideanSpace.single a.castSucc 1) 0 := by
          let f (s : ℝ) (l : Fin (m + 1)) : ℝ :=
            if h : l.val < m then y ⟨l.val, h⟩ + s * (EuclideanSpace.single a (1 : ℝ)) ⟨l.val, h⟩ else t
          have hpi : HasDerivAt f (fun l : Fin (m + 1) => if l = a.castSucc then (1 : ℝ) else 0) 0 := by
            rw [hasDerivAt_pi]; intro l
            by_cases h : l.val < m
            · by_cases hca : (⟨l.val, h⟩ : Fin m) = a
              · have hle : l = a.castSucc := Fin.ext (show l.val = a.val from congrArg Fin.val hca)
                have heq_f : (fun s : ℝ => f s l) = fun s => y ⟨l.val, h⟩ + s := funext fun s => by
                  dsimp only [f]; rw [dif_pos h, hca]
                  change y a + s * Pi.single (M := fun _ => ℝ) a (1 : ℝ) a = y a + s
                  rw [Pi.single_eq_same, mul_one]
                rw [heq_f, if_pos hle]
                exact (hasDerivAt_id (0 : ℝ)).const_add (y ⟨l.val, h⟩)
              · have hne : l ≠ a.castSucc := fun he => hca (Fin.ext (show l.val = a.val from congrArg Fin.val he))
                have heq_f : (fun s : ℝ => f s l) = fun _ => y ⟨l.val, h⟩ := funext fun s => by
                  dsimp only [f]; rw [dif_pos h]
                  change y ⟨l.val, h⟩ + s * Pi.single (M := fun _ => ℝ) a (1 : ℝ) ⟨l.val, h⟩ = y ⟨l.val, h⟩
                  rw [Pi.single_eq_of_ne hca, mul_zero, add_zero]
                rw [heq_f, if_neg hne]
                exact hasDerivAt_const (0 : ℝ) (y ⟨l.val, h⟩)
            · have hne : l ≠ a.castSucc := fun he => h (by rw [he]; exact a.isLt)
              have heq_f : (fun s : ℝ => f s l) = fun _ => t := funext fun s => by
                dsimp only [f]; rw [dif_neg h]
              rw [heq_f, if_neg hne]
              exact hasDerivAt_const (0 : ℝ) t
          refine ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi).congr_of_eventuallyEq
            (Eventually.of_forall fun s => ?_) |>.congr_deriv (by ext l; simp [PiLp.single_apply])
          rw [euclSnocEquiv_apply]; ext l; dsimp only [f]
          cases l using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast c => simp [Fin.snoc_castSucc, c.isLt]
        have hlin_y : HasDerivAt (fun s : ℝ => y + s • EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a 1) 0 := by
          have h1 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a 1) 0 := by
            have := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))
            exact this.congr_deriv (one_smul _ _)
          exact h1.const_add y
        have hfy : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (z, t))
            (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) => euclSnocEquiv m (z, t)) y) (y + (0 : ℝ) • EuclideanSpace.single a 1) := by
          rw [zero_smul, add_zero]
          exact ((contDiff_euclSnoc_slice m t).differentiable (by simp) y).hasFDerivAt
        have hchain := hfy.comp_hasDerivAt 0 hlin_y
        simpa only [zero_smul, add_zero] using hchain.unique hlin
      have hfd_sum := hd_sum.fderiv
      change (fderiv ℝ (fun y => ∑ j, B i j * uSlice (u j) t y) y) (EuclideanSpace.single a 1) = _
      rw [show (fun y => ∑ j, B i j * uSlice (u j) t y) = ∑ j, fun y => B i j * uSlice (u j) t y by ext y; simp]
      rw [hfd_sum]; simp [hdir, testGrad]
    simpa [Ahat, hfd_eq] using hibp
  have hterm : ∀ i : Fin N,
      ((2 * Real.pi) ^ m)⁻¹ * (∫ ξ, sWt ξ ^ 2 * ‖Ahat (A i) ξ‖ ^ 2) -
      ((2 * Real.pi) ^ m)⁻¹ * (∫ ξ, cSqWt ξ * ‖Ahat (A i) ξ‖ ^ 2) =
      (∑ a : Fin m, ∫ y, (∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) ^ 2) -
      ∫ y, A i y ^ 2 := fun i => by
    have hpt_wt : ∀ ξ : EuclideanSpace ℝ (Fin m), sWt ξ ^ 2 - cSqWt ξ = ‖ξ‖ ^ 2 - 1 := fun ξ => by
      unfold sWt cSqWt; rw [Real.sq_sqrt (le_max_right _ _)]
      by_cases h : 1 ≤ ‖ξ‖ ^ 2
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hpl_A : ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, ‖Ahat (A i) ξ‖ ^ 2 = ∫ y, A i y ^ 2 := by
      have := plancherel_fourierBar (Complex.ofRealCLM.integrable_comp (hA_int i)) (Complex.ofRealCLM.comp_memLp' (hA_L2 i))
      simpa [Ahat, Complex.norm_real, Real.norm_eq_abs, sq_abs] using this
    have hpl_d : ∀ a : Fin m, ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, ξ a ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 =
        ∫ y, (∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) ^ 2 := fun a => by
      have ⟨hd1, hd2, hd_hat⟩ := hpart_int i a
      have := plancherel_fourierBar (Complex.ofRealCLM.integrable_comp hd1) (Complex.ofRealCLM.comp_memLp' hd2)
      have heq_f : ∀ ξ, ‖Ahat (fun y => ∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) ξ‖ ^ 2 =
          ξ a ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 := fun ξ => by
        rw [hd_hat ξ, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hcast : ∀ y, ((∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t)) : ℝ) : ℂ) =
          ∑ j, (B i j : ℂ) * (testGrad (u j) a.castSucc (euclSnocEquiv m (y, t)) : ℂ) := fun y => by push_cast; rfl
      have hL : ∫ ξ, ‖fourierBar (fun a_1 => ((∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (a_1, t)) : ℝ) : ℂ)) ξ‖ ^ 2 =
          ∫ ξ, ξ a ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 := integral_congr_ae (Eventually.of_forall heq_f)
      have hR : ∫ y, ‖((∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t)) : ℝ) : ℂ)‖ ^ 2 =
          ∫ y, (∑ j, B i j * testGrad (u j) a.castSucc (euclSnocEquiv m (y, t))) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun y => by
          dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      rw [← hL, ← hR]; exact this
    have hi_d : ∀ a : Fin m, Integrable (fun ξ => ξ a ^ 2 * ‖Ahat (A i) ξ‖ ^ 2) volume := fun a => by
      have ⟨hd1, hd2, hd_hat⟩ := hpart_int i a
      have hm := (Ahat_memLp hd1 hd2).norm.integrable_sq
      refine hm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hd_hat ξ, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hi_A : Integrable (fun ξ => ‖Ahat (A i) ξ‖ ^ 2) volume :=
      (Ahat_memLp (hA_int i) (hA_L2 i)).norm.integrable_sq
    have hi_s : Integrable (fun ξ => sWt ξ ^ 2 * ‖Ahat (A i) ξ‖ ^ 2) volume :=
      ((integrable_finsetSum _ fun a _ => hi_d a).add hi_A).mono'
        (((Real.continuous_sqrt.comp ((continuous_norm.pow 2 |>.sub continuous_const).max continuous_const)).pow 2).mul
          ((Ahat_continuous (hA_int i)).norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            show ∑ a : Fin m, ξ a ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 = ‖ξ‖ ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 by
              rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]]
          have hs_le : sWt ξ ^ 2 ≤ ‖ξ‖ ^ 2 + 1 := by
            unfold sWt; rw [Real.sq_sqrt (le_max_right _ _)]; exact max_le (by linarith) (by positivity)
          nlinarith [sq_nonneg ‖Ahat (A i) ξ‖])
    have hi_c : Integrable (fun ξ => cSqWt ξ * ‖Ahat (A i) ξ‖ ^ 2) volume :=
      (cSqWt_continuous.mul ((Ahat_continuous (hA_int i)).norm.pow 2)).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) fun ξ hξ => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
          exact hξ (by simp [cSqWt, show 1 - ‖ξ‖ ^ 2 ≤ 0 by nlinarith [norm_nonneg ξ]])).mul_right)
    rw [← mul_sub, ← integral_sub hi_s hi_c,
      show (fun ξ => sWt ξ ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 - cSqWt ξ * ‖Ahat (A i) ξ‖ ^ 2) =
        fun ξ => (∑ a : Fin m, ξ a ^ 2 * ‖Ahat (A i) ξ‖ ^ 2) - ‖Ahat (A i) ξ‖ ^ 2 by
          ext ξ; rw [← Finset.sum_mul,
            show ∑ a : Fin m, ξ a ^ 2 = ‖ξ‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]]
          rw [show sWt ξ ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 - cSqWt ξ * ‖Ahat (A i) ξ‖ ^ 2 =
            (sWt ξ ^ 2 - cSqWt ξ) * ‖Ahat (A i) ξ‖ ^ 2 by ring, hpt_wt ξ]; ring,
      integral_sub (integrable_finsetSum _ fun a _ => hi_d a) hi_A,
      integral_finsetSum _ fun a _ => hi_d a, mul_sub, Finset.mul_sum]
    simp_rw [hpl_d, hpl_A]
  unfold normAS2 normAC2 gramC2 Matrix.trace Matrix.diag
  simp only [Matrix.of_apply]
  have hre : ∀ i ξ, (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A i) ξ)).re = ‖Ahat (A i) ξ‖ ^ 2 :=
    fun i ξ => by rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hre]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simpa [mul_sub] using hterm i

theorem symMatFun_apply_eigenvector {N : ℕ} (g : ℝ → ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian)
    (v : Fin N → ℝ) (μ : ℝ) (hv : X.mulVec v = μ • v) :
    (symMatFun g X hX).mulVec v = g μ • v := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hX.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_mul' : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hX.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : X = U * Matrix.diagonal hX.eigenvalues * Uᵀ := by
    have h := symMatFun_id X hX; simpa [symMatFun, U, id_eq] using h.symm
  let w : Fin N → ℝ := Uᵀ.mulVec v
  have hdiag : ∀ k : Fin N, hX.eigenvalues k * w k = μ * w k := fun k => by
    have h1 : (Uᵀ.mulVec (X.mulVec v)) k = (Uᵀ.mulVec (μ • v)) k := congrFun (congrArg Uᵀ.mulVec hv) k
    have h2 : Uᵀ.mulVec (X.mulVec v) = (Matrix.diagonal hX.eigenvalues).mulVec w := by
      rw [Matrix.mulVec_mulVec]
      conv_lhs => rw [hspec]
      rw [show Uᵀ * (U * Matrix.diagonal hX.eigenvalues * Uᵀ) = (Uᵀ * U) * Matrix.diagonal hX.eigenvalues * Uᵀ by
          simp only [Matrix.mul_assoc],
        hU_mul', Matrix.one_mul, ← Matrix.mulVec_mulVec]
    rw [h2, Matrix.mulVec_smul] at h1
    simpa [Matrix.mulVec_diagonal, w, Pi.smul_apply, smul_eq_mul] using h1
  have hgk : (Matrix.diagonal (fun k => g (hX.eigenvalues k))).mulVec w = g μ • w := by
    ext k; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases he : hX.eigenvalues k = μ
    · rw [he]
    · have hz : w k = 0 := by
        have hsub : (hX.eigenvalues k - μ) * w k = 0 := by linarith [hdiag k]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr he)
      simp [hz]
  unfold symMatFun
  change (U * Matrix.diagonal (fun k => g (hX.eigenvalues k)) * Uᵀ).mulVec v = g μ • v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgk, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]

end PathComplete

end DirichletHalfOrder
