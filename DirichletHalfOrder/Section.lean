module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DirichletHalfOrder.SectionDefs
public import DirichletHalfOrder.SectionMidpoint
public import DirichletHalfOrder.SectionRad
public import DirichletHalfOrder.SectionWfun
public import DirichletHalfOrder.CompactSpec

/-!
# Section estimate (`prop:section`, `eq:both`, `eq:anti`, `eq:reserve`, `eq:kernelbound`)

Proves:
1. `endpoint_identity_complex` and `double_int_Jker_nonneg_sq`.
2. `both_ineq_scalar` (`eq:both`): the exact scalar/complex form of the divided-difference
   inequality, from which BOTH `eq:anti` and `eq:reserve` drop out in a few lines!
3. `mat_anti_KM1`, `mat_anti_KM2` (`eq:anti`) and `section_MK_add_KM_posSemidef`.
4. `section_ineq` (`prop:section`):
   `gammaC * sectionRem m D ≤ normPC2 m D - normAC2 A + normAS2 A + normKA2 T hT A - normfACP2 T hT A D`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Matrix InnerProductSpace Topology FourierTransform

namespace DirichletHalfOrder

private lemma lp_norm_rpow_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ (2 : ℝ) = ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_two] using (Lp.memLp f).integrable_norm_pow two_ne_zero
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  have h := ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _ => by positivity)
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity), h]
  congr 1; refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]

lemma memLp_two_comp_smul {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin m) → E} (hf : MemLp f 2 volume) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun x => f (c • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => f (c • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hc)
  change eLpNorm (fun x => f (c • x)) 2 volume < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hch : ∫⁻ x, ‖f (c • x)‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal |(c ^ m)⁻¹| * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    let e := (Homeomorph.smul (α := EuclideanSpace ℝ (Fin m)) (isUnit_iff_ne_zero.mpr hc).unit).toMeasurableEquiv
    have h1 := MeasureTheory.lintegral_map_equiv (fun x => ‖f x‖ₑ ^ (2 : ℝ)) e (μ := volume)
    change ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(Measure.map (c • ·) volume) =
      ∫⁻ x, ‖f (c • x)‖ₑ ^ (2 : ℝ) ∂volume at h1
    rw [← h1, Measure.map_addHaar_smul volume hc, finrank_euclideanSpace_fin,
      lintegral_smul_measure, smul_eq_mul]
  rw [hch]
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hlt : eLpNorm f 2 volume < ⊤ := hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mp hlt
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne

lemma integrable_indicator_of_lp {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) (f : Lp ℝ 2 (volume.restrict D)) :
    Integrable (D.indicator f) volume := by
  haveI : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_fin]⟩
  exact (integrable_indicator_iff hD).mpr ((Lp.memLp f).integrable one_le_two)

lemma memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : MemLp (fun x => starRingEnd ℂ (f x)) 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

lemma integrable_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  hf.integrable_norm_pow two_ne_zero

private lemma integrableOn_Ioo_rpow_of_lt {r t : ℝ} (hr : -1 < r) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioo 0 t) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hr)

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  exact integral_ofReal

private lemma matRes_entry_continuousOn {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) (hspec : ∀ i, |hT.eigenvalues i| < 1) (a b : Fin N) :
    ContinuousOn (fun s => matRes s T hT a b) (Set.Icc (-1 : ℝ) 1) := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have heq : (fun s => matRes s T hT a b) =
      fun s => ∑ k : Fin N, U a k * U b k * rScal s (hT.eigenvalues k) := funext fun s => by
    change (U * Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * Uᵀ) a b = _
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  rw [heq]
  have hsum : ∀ t : Finset (Fin N),
      ContinuousOn (fun s => ∑ k ∈ t, U a k * U b k * rScal s (hT.eigenvalues k))
        (Set.Icc (-1 : ℝ) 1) := fun t => by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert k u hk ih =>
      have hk_c : ContinuousOn (fun s => U a k * U b k * rScal s (hT.eigenvalues k))
          (Set.Icc (-1 : ℝ) 1) := continuousOn_const.mul (rScal_continuousOn (hspec k))
      exact (hk_c.add ih).congr fun s _ =>
        Finset.sum_insert (f := fun k => U a k * U b k * rScal s (hT.eigenvalues k)) hk
  exact hsum Finset.univ

private lemma matRes_conj_entry_continuousOn {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    ContinuousOn (fun s => (matRes s T hT * G * matRes s T hT) i j) (Set.Icc (-1 : ℝ) 1) := by
  have hsum : ∀ (f : Fin N → ℝ → ℝ) (t : Finset (Fin N)),
      (∀ k ∈ t, ContinuousOn (f k) (Set.Icc (-1 : ℝ) 1)) →
      ContinuousOn (fun s => ∑ k ∈ t, f k s) (Set.Icc (-1 : ℝ) 1) := fun f t hf => by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert k u hk ih =>
      exact ((hf k (Finset.mem_insert_self k u)).add
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))).congr fun s _ =>
        Finset.sum_insert (f := fun x => f x s) hk
  have heq : (fun s => (matRes s T hT * G * matRes s T hT) i j) =
      fun s => ∑ k : Fin N, (∑ l : Fin N, matRes s T hT i l * G l k) * matRes s T hT k j :=
    funext fun s => by simp only [Matrix.mul_apply]
  rw [heq]
  exact hsum _ Finset.univ fun k _ =>
    (hsum _ Finset.univ fun l _ =>
      (matRes_entry_continuousOn T hT hspec i l).mul continuousOn_const).mul
      (matRes_entry_continuousOn T hT hspec k j)

/-! ### 1. Section functionals and low-frequency spatial lift `cFun` -/

/-- `L²` Gram matrix `gram0 A i j = ∫ A i y * A j y dy`. -/
noncomputable def gram0 {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ y : EuclideanSpace ℝ (Fin m), A i y * A j y

/-- `(C f)(y) = (2π)^{-m} ∫ exp(i ⟨ξ, y⟩) C(ξ) Ahat f ξ dξ` (continuous, bounded, real). -/
noncomputable def cFun {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
    Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)).re

/-- `‖P C‖² = (2π)^{-m} |D| ∫ C(ξ)² dξ`. -/
noncomputable def normPC2 (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ((2 * Real.pi) ^ m)⁻¹ * (volume D).toReal * ∫ ξ : EuclideanSpace ℝ (Fin m), cSqWt ξ

/-- `‖A C‖² = tr (gramC2 A)`. -/
noncomputable def normAC2 {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  (gramC2 A).trace

/-- `‖A S‖² = (2π)^{-m} ∑_i ∫ S(ξ)² ‖Ahat (A i) ξ‖² dξ`. -/
noncomputable def normAS2 {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  ((2 * Real.pi) ^ m)⁻¹ * ∑ i : Fin N,
    ∫ ξ : EuclideanSpace ℝ (Fin m), sWt ξ ^ 2 * ‖Ahat (A i) ξ‖ ^ 2

/-- `‖K A‖² = tr (K * gram0 A * K)`. -/
noncomputable def normKA2 {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  (Kmat T hT A * gram0 A * Kmat T hT A).trace

/-- `‖f(T) A C P‖² = ∑_i ∫_D (∑_j f(T)_{ij} (C A_j)(y))² dy`. -/
noncomputable def normfACP2 {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (D : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∑ i : Fin N, ∫ y in D, (∑ j : Fin N, matF T hT i j * cFun (A j) y) ^ 2

/-- `‖A C P‖² = ∑_i ∫_D (C A_i)(y)² dy`. -/
noncomputable def normACP2 {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∑ i : Fin N, ∫ y in D, cFun (A i) y ^ 2

theorem cFun_eq_real {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Integrable f volume)
    (y : EuclideanSpace ℝ (Fin m)) :
    (cFun f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ) := by
  have hconj : starRingEnd ℂ (∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ) := by
    rw [← integral_conj]
    have hneg : MeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin m) => -ξ) volume volume :=
      Measure.measurePreserving_neg volume
    rw [← hneg.integral_comp (Homeomorph.neg _).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hA_neg : Ahat f (-ξ) = starRingEnd ℂ (Ahat f ξ) := by
      unfold Ahat fourierBar; rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; rw [map_mul, Complex.conj_ofReal, inner_neg_left]; push_cast
      rw [← Complex.exp_conj]; congr 2
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hC_neg : cWt (-ξ) = cWt ξ := by unfold cWt; simp
    rw [map_mul, map_mul, Complex.conj_ofReal, hA_neg, starRingEnd_self_apply, hC_neg,
      inner_neg_left]; push_cast
    rw [← Complex.exp_conj]; congr 2
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have him : (∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)).im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this; linarith
  unfold cFun
  set c_r : ℝ := ((2 * Real.pi) ^ m)⁻¹
  change (↑(↑c_r * ∫ (ξ : EuclideanSpace ℝ (Fin m)),
      Complex.exp (Complex.I * ↑⟪ξ, y⟫_ℝ) * (↑(cWt ξ) * Ahat f ξ)).re : ℂ) =
    ↑c_r * ∫ (ξ : EuclideanSpace ℝ (Fin m)),
      Complex.exp (Complex.I * ↑⟪ξ, y⟫_ℝ) * (↑(cWt ξ) * Ahat f ξ)
  apply Complex.ext
  · simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him]
  · simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him]

theorem cFun_continuous {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Integrable f volume) :
    Continuous (cFun f) := by
  have hc_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin m) => (cWt ξ : ℂ) * Ahat f ξ) volume :=
    ((Complex.continuous_ofReal.comp cWt_continuous).mul (Ahat_continuous hf)).integrable_of_hasCompactSupport
      ((cWt_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
  have hcont_c : Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
      ∫ ξ : EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)) :=
    continuous_of_dominated (bound := fun ξ => ‖(cWt ξ : ℂ) * Ahat f ξ‖)
      (fun y => (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
        hc_int.aestronglyMeasurable)
      (fun y => Eventually.of_forall fun ξ => by
        rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = (inner ℝ ξ y : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
      hc_int.norm
      (Eventually.of_forall fun ξ =>
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul continuous_const)
  exact Complex.continuous_re.comp (continuous_const.mul hcont_c)

theorem cFun_memLp_two_and_plancherel {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Integrable f volume) :
    MemLp (cFun f) 2 volume ∧
    ∫ y : EuclideanSpace ℝ (Fin m), cFun f y ^ 2 =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m), cSqWt ξ * ‖Ahat f ξ‖ ^ 2 := by
  let g (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := (cWt ξ : ℂ) * Ahat f ξ
  have hg_cont : Continuous g := (Complex.continuous_ofReal.comp cWt_continuous).mul (Ahat_continuous hf)
  have hg_cs : HasCompactSupport g := (cWt_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hg1 : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hg2 : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_cs
  have hrel : ∀ y : EuclideanSpace ℝ (Fin m), (cFun f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g (-y) := by
    intro y; rw [cFun_eq_real hf y]; congr 1
    unfold fourierBar; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [g]; rw [inner_neg_left, real_inner_comm ξ y]; push_cast; ring_nf
  have hneg_mp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin m) => -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hF_sq : Integrable (fun y => ‖fourierBar g y‖ ^ 2) volume := by
    have hft := fourierL2_ae_eq_fourierIntegral hg1 hg2
    have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hg2.toLp g))
    exact ((hL2.ae_eq hft).integrable_norm_pow two_ne_zero).comp_smul
      (by positivity : (2 * Real.pi)⁻¹ ≠ 0) |>.congr (Eventually.of_forall fun z => by
        dsimp only; rw [fourierBar_eq_fourierIntegral])
  have hc_sq_int : Integrable (fun y => cFun f y ^ 2) volume := by
    have heq : (fun y => cFun f y ^ 2) = fun y => (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ‖fourierBar g (-y)‖ ^ 2 := by
      ext y
      have hn : ‖(cFun f y : ℂ)‖ ^ 2 = cFun f y ^ 2 := by simp [Complex.norm_real, sq_abs]
      rw [← hn, hrel y, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [heq]
    exact (hneg_mp.integrable_comp_emb (Homeomorph.neg _).measurableEmbedding |>.mpr hF_sq).const_mul _
  have hm2 : MemLp (cFun f) 2 volume :=
    (memLp_two_iff_integrable_sq (cFun_continuous hf).aestronglyMeasurable).mpr hc_sq_int
  refine ⟨hm2, ?_⟩
  have hpl := plancherel_fourierBar hg1 hg2
  have h1 : ∫ y, cFun f y ^ 2 =
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ∫ y, ‖fourierBar g y‖ ^ 2 := by
    have heq : (fun y => cFun f y ^ 2) = fun y => (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ‖fourierBar g (-y)‖ ^ 2 := by
      ext y
      have hn : ‖(cFun f y : ℂ)‖ ^ 2 = cFun f y ^ 2 := by simp [Complex.norm_real, sq_abs]
      rw [← hn, hrel y, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [heq, integral_const_mul,
      hneg_mp.integral_comp (Homeomorph.neg _).measurableEmbedding (fun y => ‖fourierBar g y‖ ^ 2)]
  have h2 : ∫ ξ, ‖g ξ‖ ^ 2 = ∫ ξ, cSqWt ξ * ‖Ahat f ξ‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun ξ => by
      dsimp only [g]; rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (cWt_nonneg ξ), cWt_sq])
  rw [h1]
  have hpos : (2 * Real.pi) ^ m ≠ 0 := by positivity [Real.pi_pos]
  calc (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ∫ y, ‖fourierBar g y‖ ^ 2
      = ((2 * Real.pi) ^ m)⁻¹ * (((2 * Real.pi) ^ m)⁻¹ * ∫ y, ‖fourierBar g y‖ ^ 2) := by ring
    _ = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, cSqWt ξ * ‖Ahat f ξ‖ ^ 2 := by rw [hpl, h2]

theorem cFun_inner_eq {m : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    ∫ y : EuclideanSpace ℝ (Fin m), cFun f₁ y * cFun f₂ y =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
        cSqWt ξ * (Ahat f₁ ξ * starRingEnd ℂ (Ahat f₂ ξ)).re := by
  have hc_add : ∀ y, cFun (fun x => f₁ x + f₂ x) y = cFun f₁ y + cFun f₂ y := fun y => by
    unfold cFun
    have hA : ∀ ξ, Ahat (fun x => f₁ x + f₂ x) ξ = Ahat f₁ ξ + Ahat f₂ ξ := fun ξ => by
      unfold Ahat fourierBar
      have hi : ∀ {f : EuclideanSpace ℝ (Fin m) → ℝ}, Integrable f volume →
          Integrable (fun x => Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * (f x : ℂ)) volume :=
        fun hf => (Complex.ofRealCLM.integrable_comp hf).norm.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
            (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable)
          (Eventually.of_forall fun x => by rw [norm_mul, norm_exp_neg_I_mul, one_mul]; simp)
      rw [show (fun x => Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * ((f₁ x + f₂ x : ℝ) : ℂ)) =
        fun x => Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * (f₁ x : ℂ) +
          Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * (f₂ x : ℂ) by ext x; push_cast; ring,
        integral_add (hi hf₁) (hi hf₂)]
    have hi_c : ∀ {f : EuclideanSpace ℝ (Fin m) → ℝ}, Integrable f volume →
        Integrable (fun ξ => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)) volume :=
      fun hf => ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        ((Complex.continuous_ofReal.comp cWt_continuous).mul (Ahat_continuous hf))).integrable_of_hasCompactSupport
        (((cWt_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).mul_left)
    simp_rw [hA, mul_add]
    rw [integral_add (hi_c hf₁) (hi_c hf₂), mul_add, Complex.add_re]
  have ⟨hm1, hp1⟩ := cFun_memLp_two_and_plancherel hf₁
  have ⟨hm2, hp2⟩ := cFun_memLp_two_and_plancherel hf₂
  have ⟨_, hp12⟩ := cFun_memLp_two_and_plancherel (hf₁.add hf₂)
  have h1 : ∫ y, cFun (fun x => f₁ x + f₂ x) y ^ 2 =
      (∫ y, cFun f₁ y ^ 2) + (∫ y, cFun f₂ y ^ 2) + 2 * ∫ y, cFun f₁ y * cFun f₂ y := by
    have heq : (fun y => cFun (fun x => f₁ x + f₂ x) y ^ 2) =
        fun y => (cFun f₁ y ^ 2 + cFun f₂ y ^ 2) + 2 * (cFun f₁ y * cFun f₂ y) := by
      ext y; rw [hc_add]; ring
    have hi_s : Integrable (fun y => cFun f₁ y ^ 2 + cFun f₂ y ^ 2) volume :=
      (hm1.integrable_sq.add hm2.integrable_sq).congr (Eventually.of_forall fun _ => rfl)
    have hi_m : Integrable (fun y => cFun f₁ y * cFun f₂ y) volume := hm1.integrable_mul hm2
    rw [heq, integral_add hi_s (hi_m.const_mul 2), integral_add hm1.integrable_sq hm2.integrable_sq,
      integral_const_mul]
  have h2 : ∫ ξ, cSqWt ξ * ‖Ahat (fun x => f₁ x + f₂ x) ξ‖ ^ 2 =
      (∫ ξ, cSqWt ξ * ‖Ahat f₁ ξ‖ ^ 2) + (∫ ξ, cSqWt ξ * ‖Ahat f₂ ξ‖ ^ 2) +
      2 * ∫ ξ, cSqWt ξ * (Ahat f₁ ξ * starRingEnd ℂ (Ahat f₂ ξ)).re := by
    have hA : ∀ ξ, Ahat (fun x => f₁ x + f₂ x) ξ = Ahat f₁ ξ + Ahat f₂ ξ := fun ξ => by
      unfold Ahat fourierBar
      have hi : ∀ {f : EuclideanSpace ℝ (Fin m) → ℝ}, Integrable f volume →
          Integrable (fun x => Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * (f x : ℂ)) volume :=
        fun hf => (Complex.ofRealCLM.integrable_comp hf).norm.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
            (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable)
          (Eventually.of_forall fun x => by rw [norm_mul, norm_exp_neg_I_mul, one_mul]; simp)
      rw [show (fun x => Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * ((f₁ x + f₂ x : ℝ) : ℂ)) =
        fun x => Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * (f₁ x : ℂ) +
          Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) * (f₂ x : ℂ) by ext x; push_cast; ring,
        integral_add (hi hf₁) (hi hf₂)]
    have hpt : ∀ ξ, cSqWt ξ * ‖Ahat (fun x => f₁ x + f₂ x) ξ‖ ^ 2 =
        (cSqWt ξ * ‖Ahat f₁ ξ‖ ^ 2 + cSqWt ξ * ‖Ahat f₂ ξ‖ ^ 2) +
        2 * (cSqWt ξ * (Ahat f₁ ξ * starRingEnd ℂ (Ahat f₂ ξ)).re) := fun ξ => by
      rw [hA]
      have hn : ‖Ahat f₁ ξ + Ahat f₂ ξ‖ ^ 2 =
          ‖Ahat f₁ ξ‖ ^ 2 + ‖Ahat f₂ ξ‖ ^ 2 + 2 * (Ahat f₁ ξ * starRingEnd ℂ (Ahat f₂ ξ)).re := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hn]; ring
    have hi_c : ∀ {f : EuclideanSpace ℝ (Fin m) → ℝ}, Integrable f volume →
        Integrable (fun ξ => cSqWt ξ * ‖Ahat f ξ‖ ^ 2) volume := fun hf =>
      (cSqWt_continuous.mul ((Ahat_continuous hf).norm.pow 2)).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun ξ hξ => by
          by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
          exact hξ (by unfold cSqWt; rw [max_eq_right (by nlinarith)])).mul_right)
    have hi_re : Integrable (fun ξ => cSqWt ξ * (Ahat f₁ ξ * starRingEnd ℂ (Ahat f₂ ξ)).re) volume :=
      (cSqWt_continuous.mul (Complex.continuous_re.comp
        ((Ahat_continuous hf₁).mul (Complex.continuous_conj.comp (Ahat_continuous hf₂))))).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun ξ hξ => by
          by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
          exact hξ (by unfold cSqWt; rw [max_eq_right (by nlinarith)])).mul_right)
    have hi_s : Integrable (fun ξ => cSqWt ξ * ‖Ahat f₁ ξ‖ ^ 2 + cSqWt ξ * ‖Ahat f₂ ξ‖ ^ 2) volume :=
      ((hi_c hf₁).add (hi_c hf₂)).congr (Eventually.of_forall fun _ => rfl)
    simp_rw [hpt]
    rw [integral_add hi_s (hi_re.const_mul 2), integral_add (hi_c hf₁) (hi_c hf₂),
      integral_const_mul]
  rw [show f₁ + f₂ = fun x => f₁ x + f₂ x from rfl] at hp12
  rw [h1, h2] at hp12; linarith

/-! ### 2. Complex endpoint identity and `both_ineq_scalar` (`eq:both`) -/

/-- Complex divided difference `(p s - p v) / (s - v)`, assigned `p' s` on the diagonal. -/
noncomputable def divDiffC (p : ℝ → ℂ) (s v : ℝ) : ℂ :=
  (divDiff (fun x => (p x).re) s v : ℂ) + Complex.I * (divDiff (fun x => (p x).im) s v : ℂ)

theorem divDiffC_of_ne {p : ℝ → ℂ} {s v : ℝ} (hne : s ≠ v) :
    divDiffC p s v = (p s - p v) / ((s - v : ℝ) : ℂ) := by
  unfold divDiffC divDiff
  rw [if_neg hne, if_neg hne]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re, Complex.sub_re]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_im, Complex.sub_im]
    ring

/-- Complex version of `Resolvent.endpoint_identity`. -/
theorem endpoint_identity_complex {p : ℝ → ℂ} (hp : ContDiff ℝ 1 p) :
    ((Real.pi ^ 2)⁻¹ : ℝ) *
      ∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
        (Jker sv.1 sv.2 : ℂ) * divDiffC p sv.1 sv.2 =
    (p 1 - p (-1)) / 4 := by
  have hre_cd : ContDiff ℝ 1 (fun x => (p x).re) := Complex.reCLM.contDiff.comp hp
  have him_cd : ContDiff ℝ 1 (fun x => (p x).im) := Complex.imCLM.contDiff.comp hp
  have h1 := endpoint_identity hre_cd
  have h2 := endpoint_identity him_cd
  have hint_re : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff (fun x => (p x).re) sv.1 sv.2)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
    have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
        |divDiff (fun x => (p x).re) s v| ≤ M := by
      have hc := hre_cd.continuous_deriv le_rfl
      obtain ⟨x0, _, hx0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
        ⟨0, by norm_num, by norm_num⟩ hc.abs.continuousOn
      refine ⟨|deriv (fun x => (p x).re) x0|, abs_nonneg _, fun s hs v hv => ?_⟩
      by_cases heq : s = v
      · subst heq; unfold divDiff; rw [if_pos rfl]; exact hx0 hs
      · unfold divDiff; rw [if_neg heq]
        cases lt_or_gt_of_ne heq with
        | inl hlt =>
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun x => (p x).re) hlt
            (hre_cd.continuous.continuousOn) (hre_cd.differentiable one_ne_zero).differentiableOn
          change |((p s).re - (p v).re) / (s - v)| ≤ _
          rw [show ((p s).re - (p v).re) / (s - v) = ((p v).re - (p s).re) / (v - s) by
            have hne1 : s - v ≠ 0 := sub_ne_zero.mpr heq
            have hne2 : v - s ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
            field_simp [hne1, hne2]; ring,
            ← hc_eq]
          exact hx0 ⟨le_trans hs.1 hc_mem.1.le, le_trans hc_mem.2.le hv.2⟩
        | inr hgt =>
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun x => (p x).re) hgt
            (hre_cd.continuous.continuousOn) (hre_cd.differentiable one_ne_zero).differentiableOn
          change |((p s).re - (p v).re) / (s - v)| ≤ _
          rw [← hc_eq]
          exact hx0 ⟨le_trans hv.1 hc_mem.1.le, le_trans hc_mem.2.le hs.2⟩
    obtain ⟨M, hM0, hM⟩ := hbd
    have hJ : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2)
        (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
      change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict _)
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact integrable_Jker_Ioo
    have hmeas : AEStronglyMeasurable
        (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff (fun x => (p x).re) sv.1 sv.2)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
      have hdiag0 : volume ({sv : ℝ × ℝ | sv.1 = sv.2}) = 0 := by
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
          Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]; simp
      have hne_ae : ∀ᵐ sv ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)), sv.1 ≠ sv.2 :=
        ae_restrict_of_ae (by rw [ae_iff]; simpa [Classical.not_not] using hdiag0)
      set S : Set (ℝ × ℝ) := (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) \ {sv | sv.1 = sv.2}
      have hS_meas : MeasurableSet S :=
        (measurableSet_Ioo.prod measurableSet_Ioo).diff (isClosed_eq continuous_fst continuous_snd).measurableSet
      have hc : ContinuousOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * (((p sv.1).re - (p sv.2).re) / (sv.1 - sv.2))) S := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuous_fst.continuousOn.mul continuous_snd.continuousOn)) ?_).mul
          ((ContinuousOn.sub (hre_cd.continuous.comp continuous_fst).continuousOn
            (hre_cd.continuous.comp continuous_snd).continuousOn).div
            (continuous_fst.continuousOn.sub continuous_snd.continuousOn) fun sv hsv => sub_ne_zero.mpr hsv.2)
        intro sv hsv
        have hne_sv : sv.1 * sv.2 < 1 := by
          have : |sv.1 * sv.2| < 1 := by
            rw [abs_mul]
            exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
              (abs_lt.mpr hsv.1.1) (abs_lt.mpr hsv.1.2).le
          exact (abs_lt.mp this).2
        change 1 - sv.1 * sv.2 ≠ 0; linarith
      have hS_ae : (S : Set (ℝ × ℝ)) =ᵐ[volume] Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
        refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
        · have hsub : S \ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) = ∅ :=
            Set.sdiff_eq_empty.mpr Set.sdiff_subset
          rw [hsub, measure_empty]
        · exact measure_mono_null (fun sv hsv => by by_contra h; exact hsv.2 ⟨hsv.1, h⟩) hdiag0
      have hres : AEStronglyMeasurable
          (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff (fun x => (p x).re) sv.1 sv.2)
          (volume.restrict S) :=
        (hc.aestronglyMeasurable hS_meas).congr <|
          (ae_restrict_mem (μ := volume) hS_meas).mono fun sv hsv => by
            dsimp only; rw [divDiff, if_neg (show sv.1 ≠ sv.2 from hsv.2)]
      rwa [Measure.restrict_congr_set hS_ae] at hres
    refine (hJ.mul_const M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with sv hsv
    have hJnn : 0 ≤ Jker sv.1 sv.2 := by
      unfold Jker; have : |sv.1 * sv.2| < 1 := by
        rw [abs_mul]; nlinarith [abs_lt.mpr hsv.1, abs_lt.mpr hsv.2, abs_nonneg sv.1, abs_nonneg sv.2]
      exact inv_nonneg.mpr (by linarith [abs_lt.mp this])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJnn]
    exact mul_le_mul_of_nonneg_left (hM sv.1 (Set.Ioo_subset_Icc_self hsv.1) sv.2 (Set.Ioo_subset_Icc_self hsv.2)) hJnn
  have hint_im : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff (fun x => (p x).im) sv.1 sv.2)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
    have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
        |divDiff (fun x => (p x).im) s v| ≤ M := by
      have hc := him_cd.continuous_deriv le_rfl
      obtain ⟨x0, _, hx0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
        ⟨0, by norm_num, by norm_num⟩ hc.abs.continuousOn
      refine ⟨|deriv (fun x => (p x).im) x0|, abs_nonneg _, fun s hs v hv => ?_⟩
      by_cases heq : s = v
      · subst heq; unfold divDiff; rw [if_pos rfl]; exact hx0 hs
      · unfold divDiff; rw [if_neg heq]
        cases lt_or_gt_of_ne heq with
        | inl hlt =>
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun x => (p x).im) hlt
            (him_cd.continuous.continuousOn) (him_cd.differentiable one_ne_zero).differentiableOn
          change |((p s).im - (p v).im) / (s - v)| ≤ _
          rw [show ((p s).im - (p v).im) / (s - v) = ((p v).im - (p s).im) / (v - s) by
            have hne1 : s - v ≠ 0 := sub_ne_zero.mpr heq
            have hne2 : v - s ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
            field_simp [hne1, hne2]; ring,
            ← hc_eq]
          exact hx0 ⟨le_trans hs.1 hc_mem.1.le, le_trans hc_mem.2.le hv.2⟩
        | inr hgt =>
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun x => (p x).im) hgt
            (him_cd.continuous.continuousOn) (him_cd.differentiable one_ne_zero).differentiableOn
          change |((p s).im - (p v).im) / (s - v)| ≤ _
          rw [← hc_eq]
          exact hx0 ⟨le_trans hv.1 hc_mem.1.le, le_trans hc_mem.2.le hs.2⟩
    obtain ⟨M, hM0, hM⟩ := hbd
    have hJ : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2)
        (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
      change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict _)
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact integrable_Jker_Ioo
    have hmeas : AEStronglyMeasurable
        (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff (fun x => (p x).im) sv.1 sv.2)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
      have hdiag0 : volume ({sv : ℝ × ℝ | sv.1 = sv.2}) = 0 := by
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
          Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]; simp
      have hne_ae : ∀ᵐ sv ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)), sv.1 ≠ sv.2 :=
        ae_restrict_of_ae (by rw [ae_iff]; simpa [Classical.not_not] using hdiag0)
      set S : Set (ℝ × ℝ) := (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) \ {sv | sv.1 = sv.2}
      have hS_meas : MeasurableSet S :=
        (measurableSet_Ioo.prod measurableSet_Ioo).diff (isClosed_eq continuous_fst continuous_snd).measurableSet
      have hc : ContinuousOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * (((p sv.1).im - (p sv.2).im) / (sv.1 - sv.2))) S := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuous_fst.continuousOn.mul continuous_snd.continuousOn)) ?_).mul
          ((ContinuousOn.sub (him_cd.continuous.comp continuous_fst).continuousOn
            (him_cd.continuous.comp continuous_snd).continuousOn).div
            (continuous_fst.continuousOn.sub continuous_snd.continuousOn) fun sv hsv => sub_ne_zero.mpr hsv.2)
        intro sv hsv
        have hne_sv : sv.1 * sv.2 < 1 := by
          have : |sv.1 * sv.2| < 1 := by
            rw [abs_mul]
            exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
              (abs_lt.mpr hsv.1.1) (abs_lt.mpr hsv.1.2).le
          exact (abs_lt.mp this).2
        change 1 - sv.1 * sv.2 ≠ 0; linarith
      have hS_ae : (S : Set (ℝ × ℝ)) =ᵐ[volume] Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
        refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
        · have hsub : S \ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) = ∅ :=
            Set.sdiff_eq_empty.mpr Set.sdiff_subset
          rw [hsub, measure_empty]
        · exact measure_mono_null (fun sv hsv => by by_contra h; exact hsv.2 ⟨hsv.1, h⟩) hdiag0
      have hres : AEStronglyMeasurable
          (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff (fun x => (p x).im) sv.1 sv.2)
          (volume.restrict S) :=
        (hc.aestronglyMeasurable hS_meas).congr <|
          (ae_restrict_mem (μ := volume) hS_meas).mono fun sv hsv => by
            dsimp only; rw [divDiff, if_neg (show sv.1 ≠ sv.2 from hsv.2)]
      rwa [Measure.restrict_congr_set hS_ae] at hres
    refine (hJ.mul_const M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with sv hsv
    have hJnn : 0 ≤ Jker sv.1 sv.2 := by
      unfold Jker; have : |sv.1 * sv.2| < 1 := by
        rw [abs_mul]; nlinarith [abs_lt.mpr hsv.1, abs_lt.mpr hsv.2, abs_nonneg sv.1, abs_nonneg sv.2]
      exact inv_nonneg.mpr (by linarith [abs_lt.mp this])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJnn]
    exact mul_le_mul_of_nonneg_left (hM sv.1 (Set.Ioo_subset_Icc_self hsv.1) sv.2 (Set.Ioo_subset_Icc_self hsv.2)) hJnn
  have heq : (fun sv : ℝ × ℝ => (Jker sv.1 sv.2 : ℂ) * divDiffC p sv.1 sv.2) =
      fun sv : ℝ × ℝ => ((Jker sv.1 sv.2 * divDiff (fun x => (p x).re) sv.1 sv.2 : ℝ) : ℂ) +
        Complex.I * ((Jker sv.1 sv.2 * divDiff (fun x => (p x).im) sv.1 sv.2 : ℝ) : ℂ) := by
    ext sv; unfold divDiffC; push_cast; ring
  have hre_eq : ((Real.pi ^ 2)⁻¹ : ℝ) * (∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker sv.1 sv.2 * divDiff (fun x => (p x).re) sv.1 sv.2) = ((p 1).re - (p (-1)).re) / 4 := by
    simpa [mul_assoc] using h1
  have him_eq : ((Real.pi ^ 2)⁻¹ : ℝ) * (∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker sv.1 sv.2 * divDiff (fun x => (p x).im) sv.1 sv.2) = ((p 1).im - (p (-1)).im) / 4 := by
    simpa [mul_assoc] using h2
  have hi_re_c : IntegrableOn (fun sv : ℝ × ℝ => ((Jker sv.1 sv.2 * divDiff (fun x => (p x).re) sv.1 sv.2 : ℝ) : ℂ))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := Complex.ofRealCLM.integrable_comp hint_re
  have hi_im_c : IntegrableOn (fun sv : ℝ × ℝ => Complex.I * ((Jker sv.1 sv.2 * divDiff (fun x => (p x).im) sv.1 sv.2 : ℝ) : ℂ))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := (Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I
  have hrc_re : ∫ a : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      ((Jker a.1 a.2 * divDiff (fun x => (p x).re) a.1 a.2 : ℝ) : ℂ) =
      ((∫ a : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
        Jker a.1 a.2 * divDiff (fun x => (p x).re) a.1 a.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_re
  have hrc_im : ∫ a : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      ((Jker a.1 a.2 * divDiff (fun x => (p x).im) a.1 a.2 : ℝ) : ℂ) =
      ((∫ a : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
        Jker a.1 a.2 * divDiff (fun x => (p x).im) a.1 a.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_im
  rw [heq, integral_add hi_re_c hi_im_c, integral_const_mul, hrc_re, hrc_im]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.div_ofNat_re,
      Complex.sub_re]
    linarith [hre_eq]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      Complex.div_ofNat_im, Complex.sub_im]
    linarith [him_eq]

/-- Positive-definiteness of `J(s, v) = (1 - s v)⁻¹` on `(-1, 1)²` via geometric series DCT:
`‖(∫_{-1}^1 g s ds) / π‖² ≤ (π²)⁻¹ ∬ J(s, v) Re(g s * conj(g v)) ds dv`. -/
theorem double_int_Jker_nonneg_sq {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ‖(∫ s in Set.Ioo (-1 : ℝ) 1, g s) / (Real.pi : ℂ)‖ ^ 2 ≤
      (Real.pi ^ 2)⁻¹ * ∫ sv : ℝ × ℝ in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
        Jker sv.1 sv.2 * (g sv.1 * starRingEnd ℂ (g sv.2)).re := by
  set S := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol_S : (volume : Measure (ℝ × ℝ)).restrict S =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  obtain ⟨s0, _, hs0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hg.norm
  set M := ‖g s0‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hJ_abs_int : IntegrableOn (fun sv : ℝ × ℝ => (1 - |sv.1 * sv.2|)⁻¹) S volume := by
    have h1d : IntegrableOn (fun s : ℝ => (Real.sqrt (1 - |s|))⁻¹) (Set.Ioo (-1 : ℝ) 1) volume := by
      have hpos : IntegrableOn (fun s : ℝ => (Real.sqrt (1 - s))⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
        have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (r := -(1 / 2 : ℝ)) (by norm_num)
        have hsub : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h
        have hmp : MeasurePreserving (fun s : ℝ => 1 - s) volume volume := by
          have := (measurePreserving_add_left (volume : Measure ℝ) 1).comp
            (Measure.measurePreserving_neg volume)
          simpa [Function.comp_def, sub_eq_add_neg] using this
        have hpre : (fun s : ℝ => 1 - s) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
          ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
          exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
        have hc := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
          (s := Set.Ioo (0 : ℝ) 1)).mpr hsub
        rw [hpre] at hc
        refine hc.congr_fun (fun s hs => ?_) measurableSet_Ioo
        dsimp only [Function.comp_def]
        rw [Real.rpow_neg (by linarith [hs.2]), Real.sqrt_eq_rpow]
      have hneg : IntegrableOn (fun s : ℝ => (Real.sqrt (1 + s))⁻¹) (Set.Ioo (-1 : ℝ) 0) volume := by
        have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
          ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
          exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
        have hc := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioo (0 : ℝ) 1)).mpr hpos
        rw [hpre] at hc
        exact hc.congr_fun (fun s _ => by simp [Function.comp_def, sub_eq_add_neg]) measurableSet_Ioo
      have hsplit : Set.Ioo (-1 : ℝ) 1 =ᵐ[volume] Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
        have : Set.Ioo (-1 : ℝ) 1 \ {0} = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
          ext s; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
          constructor
          · rintro ⟨⟨a, b⟩, hne⟩; rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inl ⟨a, h⟩
            · exact Or.inr ⟨h, b⟩
          · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        rw [← this]
        exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
          Real.volume_singleton)).symm
      exact ((hneg.congr_fun (fun s hs => by simp [abs_of_neg hs.2, sub_eq_add_neg]) measurableSet_Ioo).union
        (hpos.congr_fun (fun s hs => by simp [abs_of_pos hs.1]) measurableSet_Ioo)).congr_set_ae hsplit
    have hprod : IntegrableOn (fun sv : ℝ × ℝ => (Real.sqrt (1 - |sv.1|))⁻¹ * (Real.sqrt (1 - |sv.2|))⁻¹)
        S volume := by
      change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict S)
      rw [hvol_S]; exact h1d.mul_prod h1d
    refine hprod.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hS_meas] with ⟨s, v⟩ ⟨hs, hv⟩
    have hs1 : 0 < 1 - |s| := by linarith [abs_lt.mpr hs]
    have hv1 : 0 < 1 - |v| := by linarith [abs_lt.mpr hv]
    have hsv : |s * v| < 1 := by
      rw [abs_mul]; nlinarith [abs_lt.mpr hs, abs_lt.mpr hv, abs_nonneg s, abs_nonneg v]
    have hge : Real.sqrt (1 - |s|) * Real.sqrt (1 - |v|) ≤ 1 - |s * v| := by
      rw [abs_mul, ← Real.sqrt_mul hs1.le]
      have hsq : (1 - |s|) * (1 - |v|) ≤ (1 - |s| * |v|) ^ 2 := by
        have h1 : 1 - |s| ≤ 1 - |s| * |v| := by nlinarith [abs_lt.mpr hv, abs_nonneg s]
        have h2 : 1 - |v| ≤ 1 - |s| * |v| := by nlinarith [abs_lt.mpr hs, abs_nonneg v]
        exact mul_le_mul h1 h2 hv1.le (by linarith) |>.trans_eq (sq _).symm
      calc Real.sqrt ((1 - |s|) * (1 - |v|)) ≤ Real.sqrt ((1 - |s| * |v|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 - |s| * |v| := Real.sqrt_sq (by rw [← abs_mul]; linarith)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), ← mul_inv]
    exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hs1) (Real.sqrt_pos.mpr hv1)) hge
  -- Apply DCT to the partial sums `∑_{j=0}^K (s v)^j`!
  let hterm (K : ℕ) (sv : ℝ × ℝ) : ℝ :=
    (∑ j ∈ Finset.range (K + 1), (sv.1 * sv.2) ^ j) * (g sv.1 * starRingEnd ℂ (g sv.2)).re
  have hge_K : ∀ K : ℕ, ‖∫ s in Set.Ioo (-1 : ℝ) 1, g s‖ ^ 2 ≤ ∫ sv in S, hterm K sv := by
    intro K
    have hsum : ∫ sv in S, hterm K sv =
        ∑ j ∈ Finset.range (K + 1), ‖∫ s in Set.Ioo (-1 : ℝ) 1, ((s ^ j : ℝ) : ℂ) * g s‖ ^ 2 := by
      have hi_j : ∀ j : ℕ, IntegrableOn (fun sv : ℝ × ℝ =>
          (sv.1 * sv.2) ^ j * (g sv.1 * starRingEnd ℂ (g sv.2)).re) S volume := fun j =>
        ((((continuous_fst.mul continuous_snd).pow j).continuousOn.mul
          (Complex.continuous_re.comp_continuousOn
            ((hg.comp continuous_fst.continuousOn fun p (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) => hp.1).mul
              (Complex.continuous_conj.comp_continuousOn
                (hg.comp continuous_snd.continuousOn fun p (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) => hp.2))))).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      have heq_f : ∀ sv : ℝ × ℝ, hterm K sv =
          ∑ j ∈ Finset.range (K + 1), (sv.1 * sv.2) ^ j * (g sv.1 * starRingEnd ℂ (g sv.2)).re :=
        fun sv => Finset.sum_mul _ _ _
      simp_rw [heq_f]
      rw [integral_finsetSum _ fun j _ => hi_j j]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hf_int : IntegrableOn (fun s : ℝ => ((s ^ j : ℝ) : ℂ) * g s) (Set.Ioo (-1 : ℝ) 1) volume :=
        ((Complex.continuous_ofReal.comp (continuous_pow j)).continuousOn.mul hg).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have hre_eq : ∀ sv : ℝ × ℝ,
          (sv.1 * sv.2) ^ j * (g sv.1 * starRingEnd ℂ (g sv.2)).re =
          ((((sv.1 ^ j : ℝ) : ℂ) * g sv.1) * starRingEnd ℂ (((sv.2 ^ j : ℝ) : ℂ) * g sv.2)).re :=
        fun ⟨s, v⟩ => by
          rw [map_mul, Complex.conj_ofReal,
            show ((s ^ j : ℝ) : ℂ) * g s * (((v ^ j : ℝ) : ℂ) * starRingEnd ℂ (g v)) =
              (((s * v) ^ j : ℝ) : ℂ) * (g s * starRingEnd ℂ (g v)) by push_cast; ring,
            Complex.re_ofReal_mul]
      simp_rw [hre_eq]
      have hre_int : IntegrableOn (fun sv : ℝ × ℝ =>
          (((sv.1 ^ j : ℝ) : ℂ) * g sv.1) * starRingEnd ℂ (((sv.2 ^ j : ℝ) : ℂ) * g sv.2)) S volume := by
        change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict S)
        rw [hvol_S]; exact hf_int.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf_int)
      rw [show (∫ sv in S, ((((sv.1 ^ j : ℝ) : ℂ) * g sv.1) * starRingEnd ℂ (((sv.2 ^ j : ℝ) : ℂ) * g sv.2)).re) =
            (∫ sv in S, (((sv.1 ^ j : ℝ) : ℂ) * g sv.1) * starRingEnd ℂ (((sv.2 ^ j : ℝ) : ℂ) * g sv.2)).re from
            Complex.reCLM.integral_comp_comm hre_int,
        show (∫ sv in S, (((sv.1 ^ j : ℝ) : ℂ) * g sv.1) * starRingEnd ℂ (((sv.2 ^ j : ℝ) : ℂ) * g sv.2)) =
          (∫ s in Set.Ioo (-1 : ℝ) 1, ((s ^ j : ℝ) : ℂ) * g s) *
          starRingEnd ℂ (∫ v in Set.Ioo (-1 : ℝ) 1, ((v ^ j : ℝ) : ℂ) * g v) by
          change ∫ sv, _ ∂((volume : Measure (ℝ × ℝ)).restrict S) = _
          rw [hvol_S, integral_prod_mul (f := fun s => ((s ^ j : ℝ) : ℂ) * g s)
            (g := fun v => starRingEnd ℂ (((v ^ j : ℝ) : ℂ) * g v)), integral_conj],
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsum]
    have h0 := Finset.single_le_sum (f := fun j => ‖∫ s in Set.Ioo (-1 : ℝ) 1, ((s ^ j : ℝ) : ℂ) * g s‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ K))
    simpa using h0
  have htend : Tendsto (fun K : ℕ => ∫ sv in S, hterm K sv) atTop
      (𝓝 (∫ sv in S, Jker sv.1 sv.2 * (g sv.1 * starRingEnd ℂ (g sv.2)).re)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun sv => 2 * M ^ 2 * (1 - |sv.1 * sv.2|)⁻¹)
      (fun K => (((continuous_finsetSum _ fun j _ => (continuous_fst.mul continuous_snd).pow j).continuousOn.mul
        (Complex.continuous_re.comp_continuousOn
          ((hg.comp continuous_fst.continuousOn fun p (hp : p ∈ S) => Set.Ioo_subset_Icc_self hp.1).mul
            (Complex.continuous_conj.comp_continuousOn
              (hg.comp continuous_snd.continuousOn fun p (hp : p ∈ S) => Set.Ioo_subset_Icc_self hp.2)))))).aestronglyMeasurable hS_meas)
      (hJ_abs_int.const_mul (2 * M ^ 2))
      (fun K => by
        filter_upwards [ae_restrict_mem hS_meas] with ⟨s, v⟩ ⟨hs, hv⟩
        have hsv : |s * v| < 1 := by
          rw [abs_mul]; nlinarith [abs_lt.mpr hs, abs_lt.mpr hv, abs_nonneg s, abs_nonneg v]
        have hgeom : |∑ j ∈ Finset.range (K + 1), (s * v) ^ j| ≤ 2 * (1 - |s * v|)⁻¹ := by
          rw [geom_sum_eq (by intro h; rw [h] at hsv; norm_num at hsv)]
          have hden : 1 - |s * v| ≤ |1 - s * v| := by
            have := abs_sub_abs_le_abs_sub (1 : ℝ) (s * v); simp at this; rw [← abs_mul] at this; linarith
          have hnum : |(s * v) ^ (K + 1) - 1| ≤ 2 := by
            have hpow : |(s * v) ^ (K + 1)| ≤ 1 := by
              rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hsv.le
            linarith [abs_sub ((s * v) ^ (K + 1)) 1, show |(1 : ℝ)| = 1 by norm_num]
          rw [show ((s * v) ^ (K + 1) - 1) / (s * v - 1) =
            ((s * v) ^ (K + 1) - 1) / (-(1 - s * v)) by ring,
            abs_div, abs_neg, div_eq_mul_inv]
          have h1s : 0 < 1 - |s * v| := sub_pos.mpr hsv
          exact mul_le_mul hnum (inv_anti₀ h1s hden) (inv_nonneg.mpr (abs_nonneg _)) (by norm_num)
        have hgn : |(g s * starRingEnd ℂ (g v)).re| ≤ M ^ 2 :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_conj]
            calc ‖g s‖ * ‖g v‖ ≤ M * M :=
                  mul_le_mul (show ‖g s‖ ≤ M from hs0 (Set.Ioo_subset_Icc_self hs))
                    (show ‖g v‖ ≤ M from hs0 (Set.Ioo_subset_Icc_self hv))
                    (norm_nonneg _) hM_nn
              _ = M ^ 2 := (sq M).symm)
        rw [Real.norm_eq_abs, abs_mul]
        calc |∑ j ∈ Finset.range (K + 1), (s * v) ^ j| * |(g s * starRingEnd ℂ (g v)).re|
            ≤ (2 * (1 - |s * v|)⁻¹) * M ^ 2 := mul_le_mul hgeom hgn (abs_nonneg _) (by positivity)
          _ = 2 * M ^ 2 * (1 - |s * v|)⁻¹ := by ring)
      (by
        filter_upwards [ae_restrict_mem hS_meas] with ⟨s, v⟩ ⟨hs, hv⟩
        have hsv : |s * v| < 1 := by
          rw [abs_mul]; nlinarith [abs_lt.mpr hs, abs_lt.mpr hv, abs_nonneg s, abs_nonneg v]
        have hs_geom := (hasSum_geometric_of_abs_lt_one hsv).tendsto_sum_nat
        have hsum_t : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range (K + 1), (s * v) ^ j) atTop
            (𝓝 (Jker s v)) :=
          (hs_geom.comp (tendsto_add_atTop_nat 1)).congr fun _ => rfl
        exact hsum_t.mul_const _)
  have hle := ge_of_tendsto htend (Eventually.of_forall hge_K)
  have hpi : 0 < Real.pi ^ 2 := by positivity [Real.pi_pos]
  have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpi.le)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_pow, div_eq_inv_mul]
  exact this

set_option maxHeartbeats 800000 in
/-- **Scalar/complex `both` inequality (`eq:both`):**
for any `t : Fin N → ℝ` with `|t k| < 1`, any `c : Fin N → ℂ`, and any `h : ℂ`:
```
  ‖∑_k q_k c_k - α h‖² + 2 ‖∑_k q_k² c_k - h/2‖²
    ≤ 2 (∫_{-1}^1 Re((∑_k r_s(t_k) c_k) conj(∑_k r_s(t_k) q_k c_k)) ds) / π
      + ‖h‖² - Re((∑_k (1 + f_k² + q_k²) c_k) conj h).
``` -/
theorem both_ineq_scalar {N : ℕ} (t : Fin N → ℝ) (ht : ∀ k, |t k| < 1)
    (c : Fin N → ℂ) (h : ℂ) :
    ‖(∑ k : Fin N, (qScal (t k) : ℂ) * c k) - (alphaC : ℂ) * h‖ ^ 2 +
    2 * ‖(∑ k : Fin N, (qScal (t k) ^ 2 : ℂ) * c k) - ((1 / 2 : ℝ) : ℂ) * h‖ ^ 2
    ≤ 2 * (∫ s in Set.Ioo (-1 : ℝ) 1,
            ((∑ k : Fin N, (rScal s (t k) : ℂ) * c k) *
             starRingEnd ℂ (∑ k : Fin N, (rScal s (t k) * qScal (t k) : ℂ) * c k)).re) / Real.pi
      + ‖h‖ ^ 2
      - ((∑ k : Fin N, (1 + fScal (t k) ^ 2 + qScal (t k) ^ 2 : ℂ) * c k) * starRingEnd ℂ h).re := by
  let Y (s : ℝ) : ℂ := (∑ k : Fin N, (rScal s (t k) : ℂ) * c k) - h
  have hr_cd : ∀ k : Fin N, ContDiff ℝ 1 (fun s : ℝ => rScal s (t k)) := fun k => by
    unfold rScal
    exact ((contDiff_const.sub ((contDiff_const.mul contDiff_id).mul contDiff_const)).add
      (contDiff_id.pow 2)).inv fun s => by
        have ht2 : 0 < 1 - t k ^ 2 := by nlinarith [abs_lt.mp (ht k)]
        change 1 - 2 * s * t k + s ^ 2 ≠ 0
        exact ne_of_gt (by linarith [denom_ge_one_sub_sq (s := s) (ht k)])
  have hY_cd : ContDiff ℝ 1 Y :=
    (ContDiff.sum fun k _ => (Complex.ofRealCLM.contDiff.comp (hr_cd k)).mul contDiff_const).sub
      contDiff_const
  have hp_cd : ContDiff ℝ 1 (fun s : ℝ => (s : ℂ) * ((‖Y s‖ ^ 2 : ℝ) : ℂ)) := by
    have hns : ContDiff ℝ 1 (fun s : ℝ => ‖Y s‖ ^ 2) := by
      have : (fun s => ‖Y s‖ ^ 2) = fun s => (Y s).re ^ 2 + (Y s).im ^ 2 :=
        funext fun s => by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [this]
      exact ((Complex.reCLM.contDiff.comp hY_cd).pow 2).add ((Complex.imCLM.contDiff.comp hY_cd).pow 2)
    exact (Complex.ofRealCLM.contDiff.comp contDiff_id).mul (Complex.ofRealCLM.contDiff.comp hns)
  have hend := endpoint_identity (p := fun s : ℝ => s * ‖Y s‖ ^ 2)
    (contDiff_id.mul (by
      have : (fun s => ‖Y s‖ ^ 2) = fun s => (Y s).re ^ 2 + (Y s).im ^ 2 :=
        funext fun s => by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [this]
      exact ((Complex.reCLM.contDiff.comp hY_cd).pow 2).add ((Complex.imCLM.contDiff.comp hY_cd).pow 2)))
  set S := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol_S : (volume : Measure (ℝ × ℝ)).restrict S =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hdiag_zero : volume ({sv : ℝ × ℝ | sv.1 = sv.2}) = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]; simp
  have hne_ae : ∀ᵐ sv ∂(volume.restrict S), sv.1 ≠ sv.2 :=
    ae_restrict_of_ae (by rw [ae_iff]; simpa [Classical.not_not] using hdiag_zero)
  -- Key identity: `J(s, v) * (s Y(s) - v Y(v)) / (s - v) = ∑ r_s r_v c_k - J(s, v) h`.
  let W (s v : ℝ) : ℂ := (∑ k : Fin N, (rScal s (t k) * rScal v (t k) : ℂ) * c k) - (Jker s v : ℂ) * h
  have hJ_int_S : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2) S volume := by
    change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict S)
    rw [hvol_S]; exact integrable_Jker_Ioo
  have hr_bd : ∀ k : Fin N, ∀ s ∈ Set.Ioo (-1 : ℝ) 1, |rScal s (t k)| ≤ (1 - t k ^ 2)⁻¹ :=
    fun k s hs => by
      rw [abs_of_pos (rScal_pos (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) (ht k))]
      exact rScal_le_inv_one_sub_sq (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) (ht k)
  have hsum_Ioo : ∀ (f : Fin N → ℝ → ℂ),
      (∀ k, IntegrableOn (f k) (Set.Ioo (-1 : ℝ) 1) volume) →
      ∫ s in Set.Ioo (-1 : ℝ) 1, ∑ k, f k s = ∑ k, ∫ s in Set.Ioo (-1 : ℝ) 1, f k s :=
    fun f hf => integral_finsetSum _ fun k _ => hf k
  have hY_int : IntegrableOn Y (Set.Ioo (-1 : ℝ) 1) volume :=
    hY_cd.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_avg_Y : (∫ s in Set.Ioo (-1 : ℝ) 1, Y s) / (Real.pi : ℂ) =
      (∑ k : Fin N, (qScal (t k) : ℂ) * c k) - (alphaC : ℂ) * h := by
    have h1 : ∫ s in Set.Ioo (-1 : ℝ) 1, ∑ k : Fin N, (rScal s (t k) : ℂ) * c k =
        ∑ k : Fin N, ((∫ s in Set.Ioo (-1 : ℝ) 1, rScal s (t k) : ℝ) : ℂ) * c k := by
      have hi_k : ∀ k : Fin N, IntegrableOn (fun s : ℝ => (rScal s (t k) : ℂ) * c k) (Set.Ioo (-1 : ℝ) 1) volume :=
        fun k => (Complex.ofRealCLM.integrable_comp (rScal_integrableOn (ht k))).mul_const (c k)
      rw [integral_finsetSum _ fun k _ => hi_k k]
      refine Finset.sum_congr rfl fun k _ => by
        rw [integral_mul_const]
        exact congrArg (· * c k) (Complex.ofRealCLM.integral_comp_comm (rScal_integrableOn (ht k)))
    have hi_sum : IntegrableOn (fun s : ℝ => ∑ k : Fin N, (rScal s (t k) : ℂ) * c k)
        (Set.Ioo (-1 : ℝ) 1) volume :=
      integrable_finsetSum Finset.univ fun k _ =>
        (Complex.ofRealCLM.integrable_comp (rScal_integrableOn (ht k))).mul_const (c k)
    have hsub := integral_sub hi_sum
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := h) (hC := by simp))
    change (∫ s in Set.Ioo (-1 : ℝ) 1, ((∑ k, (rScal s (t k) : ℂ) * c k) - h)) / (Real.pi : ℂ) = _
    rw [hsub, h1, setIntegral_const, show volume.real (Set.Ioo (-1 : ℝ) 1) = 2 by
      simp [Measure.real_def, Real.volume_Ioo]; norm_num, Complex.real_smul, sub_div,
      Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by unfold qScal; push_cast; ring
    · unfold alphaC; push_cast; ring
  have h_end_Y : Y 1 + Y (-1) =
      (∑ k : Fin N, (4 * qScal (t k) ^ 2 : ℂ) * c k) - 2 * h := by
    dsimp only [Y]
    have h1 : ∀ k : Fin N, rScal 1 (t k) + rScal (-1) (t k) = 4 * qScal (t k) ^ 2 := fun k => by
      rw [qScal_sq_eq (ht k)]
      unfold rScal
      have ht' := abs_lt.mp (ht k)
      have h1' : 1 - t k ≠ 0 := by linarith
      have h2' : 1 + t k ≠ 0 := by linarith
      have h3' : 2 - t k * 2 ≠ 0 := by linarith
      have h4' : 2 + t k * 2 ≠ 0 := by linarith
      have hts : 1 - t k ^ 2 ≠ 0 := by nlinarith
      have hnum1 : 1 - 2 * 1 * t k + 1 ^ 2 = 2 * (1 - t k) := by ring
      have hnum2 : 1 - 2 * (-1) * t k + (-1) ^ 2 = 2 * (1 + t k) := by ring
      rw [hnum1, hnum2]; field_simp [h1', h2', hts]; ring
    calc (∑ k, (rScal 1 (t k) : ℂ) * c k - h) + (∑ k, (rScal (-1) (t k) : ℂ) * c k - h)
        = (∑ k, ((rScal 1 (t k) + rScal (-1) (t k) : ℝ) : ℂ) * c k) - 2 * h := by
            rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun k _ => by push_cast; ring
            · ring
      _ = (∑ k, (4 * qScal (t k) ^ 2 : ℂ) * c k) - 2 * h := by
            congr 1; exact Finset.sum_congr rfl fun k _ => by rw [h1 k]; push_cast; ring
  have h_rhs_le : ‖(∑ k, (qScal (t k) : ℂ) * c k) - (alphaC : ℂ) * h‖ ^ 2 +
      2 * ‖(∑ k, (qScal (t k) ^ 2 : ℂ) * c k) - ((1 / 2 : ℝ) : ℂ) * h‖ ^ 2 ≤
      ((Real.pi ^ 2)⁻¹ * ∫ sv in S, Jker sv.1 sv.2 * (Y sv.1 * starRingEnd ℂ (Y sv.2)).re) +
      (‖Y 1‖ ^ 2 + ‖Y (-1)‖ ^ 2) / 4 := by
    have h1 := double_int_Jker_nonneg_sq hY_cd.continuous.continuousOn
    rw [h_avg_Y] at h1
    have h2 : 2 * ‖(∑ k, (qScal (t k) ^ 2 : ℂ) * c k) - ((1 / 2 : ℝ) : ℂ) * h‖ ^ 2 =
        (1 / 8 : ℝ) * ‖Y 1 + Y (-1)‖ ^ 2 := by
      rw [h_end_Y, show (∑ k, (4 * qScal (t k) ^ 2 : ℂ) * c k) - 2 * h =
        (4 : ℂ) * ((∑ k, (qScal (t k) ^ 2 : ℂ) * c k) - ((1 / 2 : ℝ) : ℂ) * h) by
          rw [mul_sub, Finset.mul_sum]; congr 1
          · exact Finset.sum_congr rfl fun k _ => by ring
          · push_cast; ring,
        norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, mul_pow]
      ring
    have h3 := endpoint_parallelogram_le (Y 1) (Y (-1))
    dsimp only [S] at *
    exact add_le_add h1 (h2.le.trans h3)
  -- Now prove the exact identity:
  -- `π⁻² ∬ J(s,v) Re(Y s conj(Y v)) + (‖Y 1‖² + ‖Y (-1)‖²)/4 = 2 π⁻² ∬ Re(Y s conj(W s v))`!
  have hY_W_id : ((Real.pi ^ 2)⁻¹ * ∫ sv in S, Jker sv.1 sv.2 * (Y sv.1 * starRingEnd ℂ (Y sv.2)).re) +
      (‖Y 1‖ ^ 2 + ‖Y (-1)‖ ^ 2) / 4 =
      2 * (Real.pi ^ 2)⁻¹ * ∫ sv in S, (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re := by
    have hW_int : IntegrableOn (fun sv : ℝ × ℝ => (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re) S volume := by
      have hterm1 : IntegrableOn (fun sv : ℝ × ℝ =>
          (Y sv.1 * starRingEnd ℂ (∑ k, (rScal sv.1 (t k) * rScal sv.2 (t k) : ℂ) * c k)).re) S volume :=
        ((Complex.continuous_re.comp ((hY_cd.continuous.comp continuous_fst).mul
          (Complex.continuous_conj.comp (continuous_finsetSum _ fun k _ =>
            ((Complex.continuous_ofReal.comp ((hr_cd k).continuous.comp continuous_fst)).mul
              (Complex.continuous_ofReal.comp ((hr_cd k).continuous.comp continuous_snd))).mul continuous_const)))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      have hterm2 : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * (Y sv.1 * starRingEnd ℂ h).re) S volume := by
        obtain ⟨s0, _, hs0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
          ⟨0, by norm_num, by norm_num⟩ hY_cd.continuous.norm.continuousOn
        refine (hJ_int_S.mul_const (‖Y s0‖ * ‖h‖)).mono' (by
          have hJc : ContinuousOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2) S :=
            ContinuousOn.inv₀ (continuousOn_const.sub (continuous_fst.continuousOn.mul continuous_snd.continuousOn))
              fun sv hsv => by
                have : |sv.1 * sv.2| < 1 := by
                  rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
                    (abs_lt.mpr hsv.1) (abs_lt.mpr hsv.2).le
                linarith [(abs_lt.mp this).2]
          exact (hJc.mul (Complex.continuous_re.comp ((hY_cd.continuous.comp continuous_fst).mul continuous_const)).continuousOn).aestronglyMeasurable hS_meas) ?_
        filter_upwards [ae_restrict_mem hS_meas] with sv hsv
        have hJnn : 0 ≤ Jker sv.1 sv.2 := by
          unfold Jker; have : |sv.1 * sv.2| < 1 := by
            rw [abs_mul]; nlinarith [abs_lt.mpr hsv.1, abs_lt.mpr hsv.2, abs_nonneg sv.1, abs_nonneg sv.2]
          exact inv_nonneg.mpr (by linarith [abs_lt.mp this])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJnn]
        refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) hJnn
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hs0 (Set.Ioo_subset_Icc_self hsv.1)) (norm_nonneg _)
      exact (hterm1.sub hterm2).congr_fun (fun sv _ => by
        dsimp only [W, Pi.sub_apply]; rw [map_sub, mul_sub, Complex.sub_re, map_mul, Complex.conj_ofReal,
          show Y sv.1 * ((Jker sv.1 sv.2 : ℂ) * starRingEnd ℂ h) =
            (Jker sv.1 sv.2 : ℂ) * (Y sv.1 * starRingEnd ℂ h) by ring, Complex.re_ofReal_mul]) hS_meas
    have hW_swap : ∫ sv in S, (Y sv.2 * starRingEnd ℂ (W sv.2 sv.1)).re =
        ∫ sv in S, (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re := by
      have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      have h := hswap.setIntegral_preimage_emb (Homeomorph.prodComm ℝ ℝ).measurableEmbedding
        (fun sv : ℝ × ℝ => (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re) S
      rw [show Prod.swap ⁻¹' S = S by ext ⟨x, y⟩; simp [S, and_comm], ← Measure.volume_eq_prod] at h
      exact h
    have hpt_ae : ∀ᵐ sv ∂(volume.restrict S),
        (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re + (Y sv.2 * starRingEnd ℂ (W sv.2 sv.1)).re =
        Jker sv.1 sv.2 * divDiff (fun s => s * ‖Y s‖ ^ 2) sv.1 sv.2 +
        Jker sv.1 sv.2 * (Y sv.1 * starRingEnd ℂ (Y sv.2)).re := by
      filter_upwards [hne_ae, ae_restrict_mem hS_meas] with ⟨s, v⟩ hne ⟨hs, hv⟩
      have hW_eq : W s v = (Jker s v : ℂ) * (((s : ℂ) * Y s - (v : ℂ) * Y v) / ((s - v : ℝ) : ℂ)) := by
        dsimp only [W, Y]
        have hs' : |s| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self hs)
        have hv' : |v| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self hv)
        have hsub : (s : ℂ) * (∑ k, (rScal s (t k) : ℂ) * c k - h) -
            (v : ℂ) * (∑ k, (rScal v (t k) : ℂ) * c k - h) =
            (∑ k, (((s * rScal s (t k) - v * rScal v (t k) : ℝ) : ℂ)) * c k) - ((s - v : ℝ) : ℂ) * h := by
          rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_sub_sub_comm,
            ← Finset.sum_sub_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => by push_cast; ring
          · push_cast; ring
        rw [hsub, sub_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)),
          mul_sub, Finset.sum_div, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdiv := rScal_divDiff hs' hv' (ht k) hne
        calc (rScal s (t k) * rScal v (t k) : ℂ) * c k
            = ((Jker s v * ((s * rScal s (t k) - v * rScal v (t k)) / (s - v)) : ℝ) : ℂ) * c k := by
                rw [show (rScal s (t k) * rScal v (t k) : ℂ) = ((rScal s (t k) * rScal v (t k) : ℝ) : ℂ) by push_cast; rfl, hdiv]
          _ = (Jker s v : ℂ) * ((((s * rScal s (t k) - v * rScal v (t k) : ℝ) : ℂ) * c k) / ((s - v : ℝ) : ℂ)) := by
                push_cast; ring
      have hW_eq' : W v s = (Jker s v : ℂ) * (((v : ℂ) * Y v - (s : ℂ) * Y s) / ((v - s : ℝ) : ℂ)) := by
        have hJ_sym : Jker v s = Jker s v := by unfold Jker; ring
        have hsub_eq : W v s = W s v := by
          dsimp only [W]; rw [hJ_sym]; congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hsub_eq, hW_eq]; congr 1
        have hne1 : ((s - v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
        have hne2 : ((v - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
        field_simp [hne1, hne2]; push_cast; ring
      have hre_J : ∀ (a b : ℂ) (r : ℝ), (a * starRingEnd ℂ ((r : ℂ) * b)).re = r * (a * starRingEnd ℂ b).re :=
        fun a b r => by rw [map_mul, Complex.conj_ofReal,
          show a * ((r : ℂ) * starRingEnd ℂ b) = (r : ℂ) * (a * starRingEnd ℂ b) by ring,
          Complex.re_ofReal_mul]
      rw [hW_eq, hW_eq', hre_J, hre_J, ← mul_add]
      unfold divDiff; rw [if_neg hne, ← mul_add]; congr 1
      have hsv : (s - v : ℝ) ≠ 0 := sub_ne_zero.mpr hne
      have hvs : (v - s : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hconj_div : ∀ (a : ℂ) (r : ℝ), starRingEnd ℂ (a / (r : ℂ)) = starRingEnd ℂ a / (r : ℂ) :=
        fun a r => by rw [map_div₀, Complex.conj_ofReal]
      rw [hconj_div, hconj_div]
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      field_simp [hsv, hvs]; ring
    have hW_swap_int : IntegrableOn (fun sv : ℝ × ℝ => (Y sv.2 * starRingEnd ℂ (W sv.2 sv.1)).re) S volume := by
      have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      have h := (hswap.integrableOn_comp_preimage (Homeomorph.prodComm ℝ ℝ).measurableEmbedding
        (s := S) (f := fun sv : ℝ × ℝ => (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re)).mpr hW_int
      rwa [show Prod.swap ⁻¹' S = S by ext ⟨x, y⟩; simp [S, and_comm]] at h
    have hJJ_int : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * (Y sv.1 * starRingEnd ℂ (Y sv.2)).re) S volume := by
      obtain ⟨s0, _, hs0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
        ⟨0, by norm_num, by norm_num⟩ hY_cd.continuous.norm.continuousOn
      refine (hJ_int_S.mul_const (‖Y s0‖ * ‖Y s0‖)).mono' (by
        have hJc : ContinuousOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2) S :=
          ContinuousOn.inv₀ (continuousOn_const.sub (continuous_fst.continuousOn.mul continuous_snd.continuousOn))
            fun sv hsv => by
              have : |sv.1 * sv.2| < 1 := by
                rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
                  (abs_lt.mpr hsv.1) (abs_lt.mpr hsv.2).le
              linarith [(abs_lt.mp this).2]
        exact (hJc.mul (Complex.continuous_re.comp ((hY_cd.continuous.comp continuous_fst).mul
          (Complex.continuous_conj.comp (hY_cd.continuous.comp continuous_snd)))).continuousOn).aestronglyMeasurable hS_meas) ?_
      filter_upwards [ae_restrict_mem hS_meas] with sv hsv
      have hJnn : 0 ≤ Jker sv.1 sv.2 := by
        unfold Jker; have : |sv.1 * sv.2| < 1 := by
          rw [abs_mul]; nlinarith [abs_lt.mpr hsv.1, abs_lt.mpr hsv.2, abs_nonneg sv.1, abs_nonneg sv.2]
        exact inv_nonneg.mpr (by linarith [abs_lt.mp this])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJnn]
      refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) hJnn
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hs0 (Set.Ioo_subset_Icc_self hsv.1)) (hs0 (Set.Ioo_subset_Icc_self hsv.2))
        (norm_nonneg _) (norm_nonneg _)
    have hJd_int : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * divDiff (fun s => s * ‖Y s‖ ^ 2) sv.1 sv.2) S volume :=
      ((hW_int.add hW_swap_int).sub hJJ_int).congr (by
        filter_upwards [hpt_ae] with sv hsv; dsimp only [Pi.add_apply, Pi.sub_apply]; linarith)
    have hint_eq := integral_congr_ae hpt_ae
    rw [integral_add hW_int hW_swap_int, hW_swap, integral_add hJd_int hJJ_int] at hint_eq
    have hend' : (Real.pi ^ 2)⁻¹ * ∫ sv in S,
        Jker sv.1 sv.2 * divDiff (fun s => s * ‖Y s‖ ^ 2) sv.1 sv.2 =
        (‖Y 1‖ ^ 2 + ‖Y (-1)‖ ^ 2) / 4 := by
      simpa [S] using hend
    have hmul := congrArg (fun x => (Real.pi ^ 2)⁻¹ * x) hint_eq
    ring_nf at hend' hmul ⊢
    linarith [hend', hmul]
  -- Finally expand `2 π⁻² ∬ Re(Y s conj(W s v))`!
  have hexp : 2 * (Real.pi ^ 2)⁻¹ * ∫ sv in S, (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re =
      2 * (∫ s in Set.Ioo (-1 : ℝ) 1,
            ((∑ k : Fin N, (rScal s (t k) : ℂ) * c k) *
             starRingEnd ℂ (∑ k : Fin N, (rScal s (t k) * qScal (t k) : ℂ) * c k)).re) / Real.pi
      + ‖h‖ ^ 2
      - ((∑ k : Fin N, (1 + fScal (t k) ^ 2 + qScal (t k) ^ 2 : ℂ) * c k) * starRingEnd ℂ h).re := by
    let A (s : ℝ) : ℂ := ∑ k : Fin N, (rScal s (t k) : ℂ) * c k
    let B (s v : ℝ) : ℂ := ∑ k : Fin N, (rScal s (t k) * rScal v (t k) : ℂ) * c k
    have hpt : ∀ sv : ℝ × ℝ, (Y sv.1 * starRingEnd ℂ (W sv.1 sv.2)).re =
        ((A sv.1 * starRingEnd ℂ (B sv.1 sv.2)).re -
          Jker sv.1 sv.2 * (A sv.1 * starRingEnd ℂ h).re) -
        ((h * starRingEnd ℂ (B sv.1 sv.2)).re - Jker sv.1 sv.2 * ‖h‖ ^ 2) := fun sv => by
      dsimp only [Y, W, A, B]
      rw [map_sub, sub_mul, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,
        map_mul, Complex.conj_ofReal,
        show (∑ k, (rScal sv.1 (t k) : ℂ) * c k) * ((Jker sv.1 sv.2 : ℂ) * starRingEnd ℂ h) =
          (Jker sv.1 sv.2 : ℂ) * ((∑ k, (rScal sv.1 (t k) : ℂ) * c k) * starRingEnd ℂ h) by ring,
        show h * ((Jker sv.1 sv.2 : ℂ) * starRingEnd ℂ h) =
          (Jker sv.1 sv.2 : ℂ) * (h * starRingEnd ℂ h) by ring,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hA_cont : Continuous A := continuous_finsetSum _ fun k _ =>
      (Complex.continuous_ofReal.comp (hr_cd k).continuous).mul continuous_const
    have hi1 : IntegrableOn (fun sv : ℝ × ℝ => (A sv.1 * starRingEnd ℂ (B sv.1 sv.2)).re) S volume :=
      ((Complex.continuous_re.comp ((hA_cont.comp continuous_fst).mul
        (Complex.continuous_conj.comp (continuous_finsetSum _ fun k _ =>
          ((Complex.continuous_ofReal.comp ((hr_cd k).continuous.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp ((hr_cd k).continuous.comp continuous_snd))).mul continuous_const)))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hi2 : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * (A sv.1 * starRingEnd ℂ h).re) S volume := by
      obtain ⟨s0, _, hs0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
        ⟨0, by norm_num, by norm_num⟩ hA_cont.norm.continuousOn
      have hJc : ContinuousOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2) S :=
        ContinuousOn.inv₀ (continuousOn_const.sub (continuous_fst.continuousOn.mul continuous_snd.continuousOn))
          fun sv hsv => by
            have h1 : |sv.1 * sv.2| < 1 := by
              rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
                (abs_lt.mpr hsv.1) (abs_lt.mpr hsv.2).le
            change 1 - sv.1 * sv.2 ≠ 0; linarith [(abs_lt.mp h1).2]
      refine (hJ_int_S.mul_const (‖A s0‖ * ‖h‖)).mono'
        ((hJc.mul (Complex.continuous_re.comp ((hA_cont.comp continuous_fst).mul continuous_const)).continuousOn).aestronglyMeasurable hS_meas) ?_
      filter_upwards [ae_restrict_mem hS_meas] with sv hsv
      have hJnn : 0 ≤ Jker sv.1 sv.2 := by
        unfold Jker; have : |sv.1 * sv.2| < 1 := by
          rw [abs_mul]; nlinarith [abs_lt.mpr hsv.1, abs_lt.mpr hsv.2, abs_nonneg sv.1, abs_nonneg sv.2]
        exact inv_nonneg.mpr (by linarith [abs_lt.mp this])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJnn]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hs0 (Set.Ioo_subset_Icc_self hsv.1)) (norm_nonneg _))) hJnn
    have hi3 : IntegrableOn (fun sv : ℝ × ℝ => (h * starRingEnd ℂ (B sv.1 sv.2)).re) S volume :=
      ((Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_conj.comp (continuous_finsetSum _ fun k _ =>
          ((Complex.continuous_ofReal.comp ((hr_cd k).continuous.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp ((hr_cd k).continuous.comp continuous_snd))).mul continuous_const)))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hi4 : IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * ‖h‖ ^ 2) S volume :=
      hJ_int_S.mul_const _
    have hI1 : ∫ sv in S, (A sv.1 * starRingEnd ℂ (B sv.1 sv.2)).re =
        Real.pi * ∫ s in Set.Ioo (-1 : ℝ) 1,
          (A s * starRingEnd ℂ (∑ k, (rScal s (t k) * qScal (t k) : ℂ) * c k)).re := by
      have hi1' : Integrable (fun sv : ℝ × ℝ => (A sv.1 * starRingEnd ℂ (B sv.1 sv.2)).re)
          ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
        rwa [← hvol_S]
      change ∫ sv, _ ∂((volume : Measure (ℝ × ℝ)).restrict S) = _
      rw [hvol_S, integral_prod _ hi1', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      have hB_int : ∫ v in Set.Ioo (-1 : ℝ) 1, B s v =
          (Real.pi : ℂ) * ∑ k, (rScal s (t k) * qScal (t k) : ℂ) * c k := by
        dsimp only [B]
        have hi_k : ∀ k : Fin N, IntegrableOn (fun v : ℝ => (rScal s (t k) : ℂ) * (rScal v (t k) : ℂ) * c k)
            (Set.Ioo (-1 : ℝ) 1) volume := fun k =>
          ((continuous_const.mul (Complex.continuous_ofReal.comp (hr_cd k).continuous)).mul
            continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [integral_finsetSum _ fun k _ => hi_k k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [integral_mul_const, integral_const_mul]
          have hc := Complex.ofRealCLM.integral_comp_comm (rScal_integrableOn (ht k))
          change (rScal s (t k) : ℂ) * (∫ v in Set.Ioo (-1 : ℝ) 1, Complex.ofRealCLM (rScal v (t k))) * c k = _
          rw [hc]
          change (rScal s (t k) : ℂ) * ((∫ v in Set.Ioo (-1 : ℝ) 1, rScal v (t k) : ℝ) : ℂ) * c k = _
          unfold qScal; push_cast; field_simp [Real.pi_pos.ne']
      have hc_int : IntegrableOn (fun v => A s * starRingEnd ℂ (B s v)) (Set.Ioo (-1 : ℝ) 1) volume :=
        (continuous_const.mul (Complex.continuous_conj.comp (continuous_finsetSum _ fun k _ =>
          (continuous_const.mul (Complex.continuous_ofReal.comp (hr_cd k).continuous)).mul continuous_const))).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have hre_c : (∫ v in Set.Ioo (-1 : ℝ) 1, (A s * starRingEnd ℂ (B s v)).re) =
          (∫ v in Set.Ioo (-1 : ℝ) 1, A s * starRingEnd ℂ (B s v)).re :=
        Complex.reCLM.integral_comp_comm hc_int
      rw [hre_c, integral_const_mul, integral_conj, hB_int, map_mul,
        Complex.conj_ofReal, show A s * ((Real.pi : ℂ) * starRingEnd ℂ _) =
          (Real.pi : ℂ) * (A s * starRingEnd ℂ _) by ring, Complex.re_ofReal_mul]
    have hI2 : 2 * (Real.pi ^ 2)⁻¹ * ∫ sv in S, Jker sv.1 sv.2 * (A sv.1 * starRingEnd ℂ h).re =
        ((∑ k : Fin N, (1 + fScal (t k) ^ 2 - qScal (t k) ^ 2 : ℂ) * c k) * starRingEnd ℂ h).re := by
      have hJc : ContinuousOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2) S :=
        ContinuousOn.inv₀ (continuousOn_const.sub (continuous_fst.continuousOn.mul continuous_snd.continuousOn))
          fun sv hsv => by
            have h1 : |sv.1 * sv.2| < 1 := by
              rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
                (abs_lt.mpr hsv.1) (abs_lt.mpr hsv.2).le
            change 1 - sv.1 * sv.2 ≠ 0; linarith [(abs_lt.mp h1).2]
      have hJr_int : ∀ k : Fin N, IntegrableOn (fun sv : ℝ × ℝ => Jker sv.1 sv.2 * rScal sv.1 (t k)) S volume :=
        fun k => (hJ_int_S.mul_const (1 - t k ^ 2)⁻¹).mono'
          ((hJc.mul ((hr_cd k).continuous.comp continuous_fst).continuousOn).aestronglyMeasurable hS_meas)
          (by
            filter_upwards [ae_restrict_mem hS_meas] with sv hsv
            have hJnn : 0 ≤ Jker sv.1 sv.2 := by
              unfold Jker; have : |sv.1 * sv.2| < 1 := by
                rw [abs_mul]; nlinarith [abs_lt.mpr hsv.1, abs_lt.mpr hsv.2, abs_nonneg sv.1, abs_nonneg sv.2]
              exact inv_nonneg.mpr (by linarith [abs_lt.mp this])
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJnn]
            exact mul_le_mul_of_nonneg_left (hr_bd k sv.1 hsv.1) hJnn)
      have heq_f : ∀ sv : ℝ × ℝ, Jker sv.1 sv.2 * (A sv.1 * starRingEnd ℂ h).re =
          ∑ k : Fin N, (Jker sv.1 sv.2 * rScal sv.1 (t k)) * (c k * starRingEnd ℂ h).re := fun sv => by
        dsimp only [A]; rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [mul_assoc, Complex.re_ofReal_mul]; ring
      simp_rw [heq_f]
      rw [integral_finsetSum _ fun k _ => (hJr_int k).mul_const _, Finset.mul_sum]
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const, show 2 * (Real.pi ^ 2)⁻¹ *
          ((∫ sv in S, Jker sv.1 sv.2 * rScal sv.1 (t k)) * (c k * starRingEnd ℂ h).re) =
          (2 * (∫ sv in S, Jker sv.1 sv.2 * rScal sv.1 (t k)) / Real.pi ^ 2) *
            (c k * starRingEnd ℂ h).re by ring,
        two_double_int_J_rScal_eq (ht k), mul_assoc,
        show (1 + fScal (t k) ^ 2 - qScal (t k) ^ 2 : ℂ) =
          ((1 + fScal (t k) ^ 2 - qScal (t k) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    have hI3 : (Real.pi ^ 2)⁻¹ * ∫ sv in S, (h * starRingEnd ℂ (B sv.1 sv.2)).re =
        ((∑ k : Fin N, (qScal (t k) ^ 2 : ℂ) * c k) * starRingEnd ℂ h).re := by
      have hB_eq : ∀ sv : ℝ × ℝ, (h * starRingEnd ℂ (B sv.1 sv.2)).re =
          ∑ k : Fin N, (rScal sv.1 (t k) * rScal sv.2 (t k)) * (c k * starRingEnd ℂ h).re := fun sv => by
        dsimp only [B]; rw [map_sum, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [← Complex.ofReal_mul, map_mul, Complex.conj_ofReal,
            show h * ((rScal sv.1 (t k) * rScal sv.2 (t k) : ℝ) * starRingEnd ℂ (c k)) =
              ((rScal sv.1 (t k) * rScal sv.2 (t k) : ℝ) : ℂ) * (h * starRingEnd ℂ (c k)) by ring,
            Complex.re_ofReal_mul, show (h * starRingEnd ℂ (c k)).re = (c k * starRingEnd ℂ h).re by
              rw [show h * starRingEnd ℂ (c k) = starRingEnd ℂ (c k * starRingEnd ℂ h) by simp [mul_comm],
                Complex.conj_re]]
      simp_rw [hB_eq]
      have hki : ∀ k : Fin N, IntegrableOn (fun sv : ℝ × ℝ =>
          (rScal sv.1 (t k) * rScal sv.2 (t k)) * (c k * starRingEnd ℂ h).re) S volume := fun k =>
        ((((hr_cd k).continuous.comp continuous_fst).mul ((hr_cd k).continuous.comp continuous_snd)).mul
          continuous_const).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      rw [integral_finsetSum _ fun k _ => hki k, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const,
        show (∫ sv in S, rScal sv.1 (t k) * rScal sv.2 (t k)) =
          ∫ sv, rScal sv.1 (t k) * rScal sv.2 (t k) ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
            (volume.restrict (Set.Ioo (-1 : ℝ) 1))) by
          change ∫ sv, _ ∂((volume : Measure (ℝ × ℝ)).restrict S) = _; rw [hvol_S],
        integral_prod_mul (f := fun s => rScal s (t k)) (g := fun v => rScal v (t k)),
        mul_assoc]
      rw [show (Real.pi ^ 2)⁻¹ * ((∫ x in Set.Ioo (-1 : ℝ) 1, rScal x (t k)) *
          ((∫ y in Set.Ioo (-1 : ℝ) 1, rScal y (t k)) * (c k * starRingEnd ℂ h).re)) =
        ((Real.pi ^ 2)⁻¹ * (∫ x in Set.Ioo (-1 : ℝ) 1, rScal x (t k)) *
          (∫ y in Set.Ioo (-1 : ℝ) 1, rScal y (t k))) * (c k * starRingEnd ℂ h).re by ring,
        ← Complex.re_ofReal_mul]
      congr 1; unfold qScal; push_cast; field_simp [Real.pi_pos.ne']
    have hI4 : 2 * (Real.pi ^ 2)⁻¹ * ∫ sv in S, Jker sv.1 sv.2 * ‖h‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [integral_mul_const]
      have hJval : (Real.pi ^ 2)⁻¹ * ∫ sv in S, Jker sv.1 sv.2 = 1 / 2 := by
        simpa [S, hvol_S, Measure.volume_eq_prod, Measure.prod_restrict] using integral_Jker_div_pi_sq
      rw [show 2 * (Real.pi ^ 2)⁻¹ * ((∫ sv in S, Jker sv.1 sv.2) * ‖h‖ ^ 2) =
        2 * ((Real.pi ^ 2)⁻¹ * ∫ sv in S, Jker sv.1 sv.2) * ‖h‖ ^ 2 by ring, hJval]
      norm_num
    simp_rw [hpt]
    have hs1 := integral_sub (hi1.sub hi2) (hi3.sub hi4)
    have hs2 := integral_sub hi1 hi2
    have hs3 := integral_sub hi3 hi4
    dsimp only [Pi.sub_apply] at hs1 hs2 hs3
    rw [hs1, hs2, hs3]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1' : 2 * (Real.pi ^ 2)⁻¹ * ∫ sv in S, (A sv.1 * starRingEnd ℂ (B sv.1 sv.2)).re =
        2 * (∫ s in Set.Ioo (-1 : ℝ) 1,
          (A s * starRingEnd ℂ (∑ k, (rScal s (t k) * qScal (t k) : ℂ) * c k)).re) / Real.pi := by
      rw [hI1]; field_simp [hpi]
    have hcomb : ((∑ k : Fin N, (1 + fScal (t k) ^ 2 - qScal (t k) ^ 2 : ℂ) * c k) * starRingEnd ℂ h).re +
        2 * ((∑ k : Fin N, (qScal (t k) ^ 2 : ℂ) * c k) * starRingEnd ℂ h).re =
        ((∑ k : Fin N, (1 + fScal (t k) ^ 2 + qScal (t k) ^ 2 : ℂ) * c k) * starRingEnd ℂ h).re := by
      simp_rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        rw [mul_assoc, mul_assoc, mul_assoc]
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_sub, Complex.re_ofReal_mul]; ring
    linarith [h1', hI2, hI3, hI4, hcomb]
  linarith [h_rhs_le, hY_W_id, hexp]

/-! ### 3. The matrix inequalities `eq:anti` -/

/-- `mat_anti_KM1`: `M K + K M ⪰ 2 Z Zᵀ + M Z Zᵀ M` where `Z Zᵀ = q (gramC A) q`. -/
theorem mat_anti_KM1 {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume) :
    let M := matM T hT
    let K := Kmat T hT A
    let Q2 := matQ T hT * gramC A * matQ T hT
    (M * K + K * M - (2 : ℝ) • Q2 - M * Q2 * M).PosSemidef := by
  intro M K Q2
  have hG_psd := gramC_posSemidef A hA
  have hM_sym : Mᵀ = M := (symMatFun_isSymm _ hT).eq
  have hK_sym : Kᵀ = K := (Kmat_isSymm T hT A).eq
  have hQ_sym : (matQ T hT)ᵀ = matQ T hT := by
    unfold matQ; rw [Matrix.transpose_smul]; congr 1
  have hQ2_sym : Q2ᵀ = Q2 := by
    dsimp only [Q2]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hQ_sym, (gramC_isSymm A).eq,
      Matrix.mul_assoc]
  have hH : (M * K + K * M - (2 : ℝ) • Q2 - M * Q2 * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, hM_sym, hK_sym, hQ2_sym, Matrix.mul_assoc, add_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v => ?_⟩
  -- Spectral decomposition of `G = gramC A` gives `G = ∑_r μ_r b_r b_rᵀ` with `μ_r ≥ 0`.
  set hG := hG_psd.1
  let U := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hT.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsum_G : ∀ (b : Fin N → ℝ),
      let w : Fin N → ℂ := fun k => (((Uᵀ.mulVec v) k * (Uᵀ.mulVec b) k : ℝ) : ℂ)
      2 * (∑ k : Fin N, qScal (hT.eigenvalues k) * (w k).re) ^ 2 +
      4 * (∑ k : Fin N, qScal (hT.eigenvalues k) ^ 2 * (w k).re) ^ 2 ≤
      4 * (∫ s in Set.Ioo (-1 : ℝ) 1,
        (∑ k : Fin N, rScal s (hT.eigenvalues k) * (w k).re) *
        (∑ k : Fin N, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (w k).re)) / Real.pi := by
    intro b w
    have hb := both_ineq_scalar hT.eigenvalues hspec w 0
    simp only [map_zero, mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Complex.zero_re] at hb
    have hre_sum : ∀ (f : Fin N → ℝ),
        ‖∑ k : Fin N, (f k : ℂ) * w k‖ ^ 2 = (∑ k : Fin N, f k * (w k).re) ^ 2 := fun f => by
      have : ∑ k : Fin N, (f k : ℂ) * w k = ((∑ k : Fin N, f k * (w k).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => by
          dsimp only [w]; rw [Complex.ofReal_re]; push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hre_prod : ∀ s : ℝ,
        ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * w k) *
         starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * w k)).re =
        (∑ k : Fin N, rScal s (hT.eigenvalues k) * (w k).re) *
        (∑ k : Fin N, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (w k).re) := fun s => by
      have h1 : ∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * w k =
          ((∑ k : Fin N, rScal s (hT.eigenvalues k) * (w k).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => by
          dsimp only [w]; rw [Complex.ofReal_re]; push_cast; rfl
      have h2 : ∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * w k =
          ((∑ k : Fin N, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (w k).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => by
          dsimp only [w]; rw [Complex.ofReal_re]; push_cast; rfl
      rw [h1, h2, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_sum (fun k => qScal (hT.eigenvalues k)),
      show (∑ k : Fin N, (qScal (hT.eigenvalues k) ^ 2 : ℂ) * w k) =
        ∑ k : Fin N, ((qScal (hT.eigenvalues k) ^ 2 : ℝ) : ℂ) * w k from
        Finset.sum_congr rfl fun k _ => by push_cast; rfl,
      hre_sum (fun k => qScal (hT.eigenvalues k) ^ 2)] at hb
    simp_rw [hre_prod] at hb
    calc 2 * (∑ k, qScal (hT.eigenvalues k) * (w k).re) ^ 2 +
            4 * (∑ k, qScal (hT.eigenvalues k) ^ 2 * (w k).re) ^ 2
        = 2 * ((∑ k, qScal (hT.eigenvalues k) * (w k).re) ^ 2 +
            2 * (∑ k, qScal (hT.eigenvalues k) ^ 2 * (w k).re) ^ 2) := by ring
      _ ≤ 2 * ((2 * ∫ s in Set.Ioo (-1 : ℝ) 1,
            (∑ k, rScal s (hT.eigenvalues k) * (w k).re) *
            (∑ k, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (w k).re)) / Real.pi) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = 4 * (∫ s in Set.Ioo (-1 : ℝ) 1,
            (∑ k, rScal s (hT.eigenvalues k) * (w k).re) *
            (∑ k, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (w k).re)) / Real.pi := by ring
  -- Sum over the eigenbasis `b_r = √μ_r * v_r` of `G = gramC A`!
  let μ := hG.eigenvalues
  let UG := (hG.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hμ_nn : ∀ r : Fin N, 0 ≤ μ r := hG_psd.eigenvalues_nonneg
  let b (r : Fin N) : Fin N → ℝ := fun i => Real.sqrt (μ r) * UG i r
  have hG_decomp : ∀ i j : Fin N, gramC A i j = ∑ r : Fin N, b r i * b r j := fun i j => by
    have hsp := hG.spectral_theorem
    have := congrFun (congrFun hsp i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_apply] at this
    have hent : gramC A i j = ∑ r : Fin N, UG i r * μ r * UG j r := by
      simpa [UG, μ, Finset.sum_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_assoc, mul_left_comm, mul_comm] using this
    rw [hent]; refine Finset.sum_congr rfl fun r _ => by
      dsimp only [b]; rw [show Real.sqrt (μ r) * UG i r * (Real.sqrt (μ r) * UG j r) =
        UG i r * (Real.sqrt (μ r) * Real.sqrt (μ r)) * UG j r by ring,
        Real.mul_self_sqrt (hμ_nn r)]
  -- Express every quadratic form as a sum over `r`!
  have hquad_spec : ∀ (f : ℝ → ℝ) (r : Fin N),
      ((symMatFun f T hT).mulVec v) ⬝ᵥ b r =
      ∑ k : Fin N, f (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k) := fun f r => by
    unfold symMatFun
    change (U * Matrix.diagonal (fun k => f (hT.eigenvalues k)) * Uᵀ).mulVec v ⬝ᵥ b r = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hq_form : star v ⬝ᵥ Q2.mulVec v =
      ∑ r : Fin N, (∑ k : Fin N, qScal (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) ^ 2 := by
    dsimp only [Q2]
    rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_sym]
    set qv := (matQ T hT).mulVec v
    have h1 : qv ⬝ᵥ (gramC A).mulVec qv = ∑ r : Fin N, (qv ⬝ᵥ b r) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, hG_decomp, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i; arg 2; ext j; skip
      calc ∑ i, ∑ j, ∑ r, qv i * (b r i * b r j * qv j)
          = ∑ r, ∑ i, ∑ j, (qv i * b r i) * (qv j * b r j) := by
              rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ r, (∑ i, qv i * b r i) ^ 2 := Finset.sum_congr rfl fun r _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
    rw [h1]; refine Finset.sum_congr rfl fun r _ => by
      rw [show qv = (symMatFun qScal T hT).mulVec v by rw [← matQ_eq_symMatFun_qScal T hT hspec],
        hquad_spec]
  have hMq_form : star v ⬝ᵥ (M * Q2 * M).mulVec v =
      ∑ r : Fin N, (2 * ∑ k : Fin N, qScal (hT.eigenvalues k) ^ 2 * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) ^ 2 := by
    dsimp only [Q2]
    rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_sym]
    set qMv := (matQ T hT).mulVec (M.mulVec v)
    have h1 : qMv ⬝ᵥ (gramC A).mulVec qMv = ∑ r : Fin N, (qMv ⬝ᵥ b r) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, hG_decomp, Finset.sum_mul, Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ r, qMv i * (b r i * b r j * qMv j)
          = ∑ r, ∑ i, ∑ j, (qMv i * b r i) * (qMv j * b r j) := by
              rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ r, (∑ i, qMv i * b r i) ^ 2 := Finset.sum_congr rfl fun r _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
    rw [h1]; refine Finset.sum_congr rfl fun r _ => ?_
    have hqM : matQ T hT * M = symMatFun (fun t => 2 * qScal t ^ 2) T hT := by
      have hM_eq : M = symMatFun (fun t => 2 * qScal t) T hT := by
        unfold M matM
        refine symMatFun_congr hT fun k => ?_
        rw [qScal_eq (hspec k)]
        have hs_ne : Real.sqrt (1 - hT.eigenvalues k ^ 2) ≠ 0 :=
          (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp (hspec k)])).ne'
        field_simp [hs_ne]
      rw [matQ_eq_symMatFun_qScal T hT hspec, hM_eq, symMatFun_mul]
      refine symMatFun_congr hT fun _ => by ring
    rw [show qMv = (symMatFun (fun t => 2 * qScal t ^ 2) T hT).mulVec v by
      dsimp only [qMv]; rw [Matrix.mulVec_mulVec, hqM], hquad_spec]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hMK_form : star v ⬝ᵥ (M * K + K * M).mulVec v =
      ∑ r : Fin N, 4 * (∫ s in Set.Ioo (-1 : ℝ) 1,
        (∑ k : Fin N, rScal s (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) *
        (∑ k : Fin N, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) *
          (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k))) / Real.pi := by
    have hsym_eq : star v ⬝ᵥ (M * K + K * M).mulVec v = 2 * (v ⬝ᵥ K.mulVec (M.mulVec v)) := by
      rw [star_trivial, Matrix.add_mulVec, dotProduct_add,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec v M, ← Matrix.mulVec_transpose, hM_sym,
        Matrix.dotProduct_mulVec v K, ← Matrix.mulVec_transpose, hK_sym,
        dotProduct_comm (K.mulVec v) (M.mulVec v)]; ring
    rw [hsym_eq]
    have hK_int : v ⬝ᵥ K.mulVec (M.mulVec v) =
        (∫ s in Set.Ioo (-1 : ℝ) 1,
          (matRes s T hT).mulVec v ⬝ᵥ (gramC A).mulVec ((matRes s T hT).mulVec (M.mulVec v))) / Real.pi := by
      simp only [K, Kmat, Matrix.of_apply]
      change ∑ i, v i * ∑ j, ((∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT) i j) / Real.pi) * M.mulVec v j = _
      simp_rw [Finset.mul_sum]
      have hterm : ∀ i j : Fin N,
          v i * ((∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT) i j) / Real.pi *
            M.mulVec v j) =
          (∫ s in Set.Ioo (-1 : ℝ) 1, v i * (matRes s T hT * gramC A * matRes s T hT) i j * M.mulVec v j) / Real.pi :=
        fun i j => by rw [integral_mul_const, integral_const_mul]; ring
      simp_rw [hterm]
      rw [show (∑ i, ∑ j, (∫ s in Set.Ioo (-1 : ℝ) 1, v i * (matRes s T hT * gramC A * matRes s T hT) i j * M.mulVec v j) / Real.pi) =
        (∑ i, ∑ j, ∫ s in Set.Ioo (-1 : ℝ) 1, v i * (matRes s T hT * gramC A * matRes s T hT) i j * M.mulVec v j) / Real.pi by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm]
      congr 1
      have hci : ∀ i j : Fin N, IntegrableOn (fun s =>
          v i * (matRes s T hT * gramC A * matRes s T hT) i j * M.mulVec v j) (Set.Ioo (-1 : ℝ) 1) volume :=
        fun i j => ((((matRes_conj_entry_continuousOn T hT hspec (gramC A) i j).const_mul (v i)).mul_const
          (M.mulVec v j)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      rw [show (∑ i, ∑ j, ∫ s in Set.Ioo (-1 : ℝ) 1,
          v i * (matRes s T hT * gramC A * matRes s T hT) i j * M.mulVec v j) =
        ∫ s in Set.Ioo (-1 : ℝ) 1, ∑ i, ∑ j,
          v i * (matRes s T hT * gramC A * matRes s T hT) i j * M.mulVec v j by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci i j]
        exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hci i j).symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      rw [← show v ⬝ᵥ (matRes s T hT * gramC A * matRes s T hT).mulVec (M.mulVec v) =
          ∑ i, ∑ j, v i * (matRes s T hT * gramC A * matRes s T hT) i j * M.mulVec v j by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose (matRes s T hT), (matRes_isSymm s T hT).eq]
    rw [hK_int]
    have hpt_r : ∀ s : ℝ,
        (matRes s T hT).mulVec v ⬝ᵥ (gramC A).mulVec ((matRes s T hT).mulVec (M.mulVec v)) =
        ∑ r : Fin N,
          (∑ k : Fin N, rScal s (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) *
          (2 * ∑ k : Fin N, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) *
            (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) := fun s => by
      set x := (matRes s T hT).mulVec v
      set y := (matRes s T hT).mulVec (M.mulVec v)
      have h1 : x ⬝ᵥ (gramC A).mulVec y = ∑ r : Fin N, (x ⬝ᵥ b r) * (y ⬝ᵥ b r) := by
        simp only [dotProduct, Matrix.mulVec, hG_decomp, Finset.sum_mul, Finset.mul_sum]
        calc ∑ i, ∑ j, ∑ r, x i * (b r i * b r j * y j)
            = ∑ i, ∑ r, ∑ j, x i * (b r i * b r j * y j) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r, ∑ i, ∑ j, (x i * b r i) * (y j * b r j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ r, ∑ j, ∑ i, x i * b r i * (y j * b r j) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1]; refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      · exact hquad_spec (rScal s) r
      · have hRM : matRes s T hT * M = symMatFun (fun t => 2 * (rScal s t * qScal t)) T hT := by
          have hM_eq : M = symMatFun (fun t => 2 * qScal t) T hT := by
            unfold M matM
            refine symMatFun_congr hT fun k => ?_
            rw [qScal_eq (hspec k)]
            have hs_ne : Real.sqrt (1 - hT.eigenvalues k ^ 2) ≠ 0 :=
              (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp (hspec k)])).ne'
            field_simp [hs_ne]
          unfold matRes
          rw [hM_eq, symMatFun_mul]
          exact symMatFun_congr hT fun _ => by ring
        rw [show y = (symMatFun (fun t => 2 * (rScal s t * qScal t)) T hT).mulVec v by
          dsimp only [y]; rw [Matrix.mulVec_mulVec, hRM], hquad_spec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    have hr_c : ∀ k : Fin N, Continuous (fun s => rScal s (hT.eigenvalues k)) := fun k => by
      unfold rScal; refine Continuous.inv₀ (by fun_prop) fun s => ?_
      have ht2 : 0 < 1 - hT.eigenvalues k ^ 2 := by nlinarith [abs_lt.mp (hspec k)]
      exact ne_of_gt (by linarith [denom_ge_one_sub_sq (s := s) (hspec k)])
    have hi_r : ∀ r : Fin N, IntegrableOn (fun s =>
        (∑ k, rScal s (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) *
        (2 * ∑ k, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)))
        (Set.Ioo (-1 : ℝ) 1) volume := fun r =>
      (Continuous.mul
        (continuous_finsetSum _ fun k _ => (hr_c k).mul continuous_const)
        (continuous_const.mul (continuous_finsetSum _ fun k _ =>
          ((hr_c k).mul continuous_const).mul continuous_const))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    simp_rw [hpt_r]
    rw [integral_finsetSum _ fun r _ => hi_r r, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show (fun s => (∑ k, rScal s (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) *
        (2 * ∑ k, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k))) =
      fun s => 2 * ((∑ k, rScal s (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k)) *
        (∑ k, rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) * (Uᵀ.mulVec v k * Uᵀ.mulVec (b r) k))) by
        ext s; ring,
      integral_const_mul]; ring
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hMK_form, hq_form, hMq_form, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun r _ => ?_
  have hr := hsum_G (b r)
  simp only [Complex.ofReal_re] at hr
  linarith

/-- `mat_anti_KM2`: `2 K ⪰ π q (gramC A) q` (by Cauchy–Schwarz on `(-1, 1)`). -/
theorem mat_anti_KM2 {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume) :
    ((2 : ℝ) • Kmat T hT A - Real.pi • (matQ T hT * gramC A * matQ T hT)).PosSemidef := by
  have hG_psd := gramC_posSemidef A hA
  have hK_sym : (Kmat T hT A)ᵀ = Kmat T hT A := (Kmat_isSymm T hT A).eq
  have hQ_sym : (matQ T hT)ᵀ = matQ T hT := by
    unfold matQ; rw [Matrix.transpose_smul]; congr 1; exact (symMatFun_isSymm _ hT).eq
  have hH : ((2 : ℝ) • Kmat T hT A - Real.pi • (matQ T hT * gramC A * matQ T hT)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      hK_sym, hQ_sym, (gramC_isSymm A).eq, Matrix.mul_assoc]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  let g (s : ℝ) : Fin N → ℝ := (matRes s T hT).mulVec v
  have hG_psd_form : ∀ x : Fin N → ℝ, 0 ≤ x ⬝ᵥ (gramC A).mulVec x := fun x =>
    by simpa [star_trivial] using hG_psd.dotProduct_mulVec_nonneg x
  set qv : Fin N → ℝ := (matQ T hT).mulVec v
  have hqv_eq : ∀ i : Fin N, qv i = (∫ s in Set.Ioo (-1 : ℝ) 1, g s i) / Real.pi := fun i => by
    dsimp only [qv, g, Matrix.mulVec, dotProduct]
    have hsum : ∀ j : Fin N, (∫ s in Set.Ioo (-1 : ℝ) 1, matRes s T hT i j * v j) =
        (∫ s in Set.Ioo (-1 : ℝ) 1, matRes s T hT i j) * v j := fun j => integral_mul_const _ _
    have hc : ∀ j : Fin N, IntegrableOn (fun s => matRes s T hT i j * v j) (Set.Ioo (-1 : ℝ) 1) volume :=
      fun j => ((matRes_entry_continuousOn T hT hspec i j).mul_const (v j)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [integral_finsetSum _ fun j _ => hc j, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by
      rw [hsum j, mul_div_right_comm, integral_matRes_entry T hT hspec i j]
  have hK_eq : star v ⬝ᵥ (Kmat T hT A).mulVec v =
      (∫ s in Set.Ioo (-1 : ℝ) 1, g s ⬝ᵥ (gramC A).mulVec (g s)) / Real.pi := by
    rw [star_trivial]; simp only [dotProduct, Matrix.mulVec, Kmat, Matrix.of_apply]
    have ht : ∀ i j : Fin N,
        v i * ((∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT) i j) / Real.pi * v j) =
        (∫ s in Set.Ioo (-1 : ℝ) 1, v i * (matRes s T hT * gramC A * matRes s T hT) i j * v j) / Real.pi :=
      fun i j => by rw [integral_mul_const, integral_const_mul]; ring
    simp_rw [Finset.mul_sum, ht, ← Finset.sum_div]; congr 1
    have hci : ∀ i j : Fin N, IntegrableOn (fun s =>
        v i * (matRes s T hT * gramC A * matRes s T hT) i j * v j) (Set.Ioo (-1 : ℝ) 1) volume :=
      fun i j => (((matRes_conj_entry_continuousOn T hT hspec (gramC A) i j).const_mul (v i)).mul_const
        (v j)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [show (∑ i, ∑ j, ∫ s in Set.Ioo (-1 : ℝ) 1,
        v i * (matRes s T hT * gramC A * matRes s T hT) i j * v j) =
      ∫ s in Set.Ioo (-1 : ℝ) 1, ∑ i, ∑ j,
        v i * (matRes s T hT * gramC A * matRes s T hT) i j * v j by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci i j]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hci i j).symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    rw [← show v ⬝ᵥ (matRes s T hT * gramC A * matRes s T hT).mulVec v =
        ∑ i, ∑ j, v i * (matRes s T hT * gramC A * matRes s T hT) i j * v j by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (matRes_isSymm s T hT).eq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, g]
  have hQ_eq : star v ⬝ᵥ (matQ T hT * gramC A * matQ T hT).mulVec v =
      qv ⬝ᵥ (gramC A).mulVec qv := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_sym]
  -- Apply `0 ≤ ∫_{-1}^1 (g s - π/2 * qv)ᵀ G (g s - π/2 * qv) ds`!
  set c : ℝ := Real.pi / 2
  have hnn : 0 ≤ ∫ s in Set.Ioo (-1 : ℝ) 1, (g s - c • qv) ⬝ᵥ (gramC A).mulVec (g s - c • qv) :=
    setIntegral_nonneg measurableSet_Ioo fun s _ => hG_psd_form _
  have hG_bilin : ∀ s : ℝ,
      (g s - c • qv) ⬝ᵥ (gramC A).mulVec (g s - c • qv) =
      g s ⬝ᵥ (gramC A).mulVec (g s) - 2 * c * (g s ⬝ᵥ (gramC A).mulVec qv) +
        c ^ 2 * (qv ⬝ᵥ (gramC A).mulVec qv) := fun s => by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_dotProduct, smul_eq_mul,
      show qv ⬝ᵥ (gramC A).mulVec (g s) = g s ⬝ᵥ (gramC A).mulVec qv by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose (gramC A), (gramC_isSymm A).eq, dotProduct_comm]]
    ring
  have hg_int : IntegrableOn (fun s => g s ⬝ᵥ (gramC A).mulVec (g s)) (Set.Ioo (-1 : ℝ) 1) volume := by
    have heq : (fun s => g s ⬝ᵥ (gramC A).mulVec (g s)) =
        fun s => ∑ i, ∑ j, v i * (matRes s T hT * gramC A * matRes s T hT) i j * v j := funext fun s => by
      rw [← show v ⬝ᵥ (matRes s T hT * gramC A * matRes s T hT).mulVec v =
          ∑ i, ∑ j, v i * (matRes s T hT * gramC A * matRes s T hT) i j * v j by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring]
      change (matRes s T hT).mulVec v ⬝ᵥ (gramC A).mulVec ((matRes s T hT).mulVec v) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      symm
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose (matRes s T hT), (matRes_isSymm s T hT).eq]
    rw [heq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((matRes_conj_entry_continuousOn T hT hspec (gramC A) i j).const_mul (v i)).mul_const
        (v j)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hgi_int : ∀ i : Fin N, IntegrableOn (fun s => g s i) (Set.Ioo (-1 : ℝ) 1) volume := fun i => by
    change Integrable (fun s => ∑ j, matRes s T hT i j * v j) (volume.restrict (Set.Ioo (-1 : ℝ) 1))
    exact integrable_finsetSum _ fun j _ =>
      ((matRes_entry_continuousOn T hT hspec i j).mul_const (v j)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
  have hmid_int : IntegrableOn (fun s => g s ⬝ᵥ (gramC A).mulVec qv) (Set.Ioo (-1 : ℝ) 1) volume :=
    integrable_finsetSum _ fun i _ => (hgi_int i).mul_const _
  have hmid_val : ∫ s in Set.Ioo (-1 : ℝ) 1, g s ⬝ᵥ (gramC A).mulVec qv =
      Real.pi * (qv ⬝ᵥ (gramC A).mulVec qv) := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (hgi_int i).mul_const _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [integral_mul_const, show ∫ s in Set.Ioo (-1 : ℝ) 1, g s i = Real.pi * qv i by
        rw [hqv_eq i]; field_simp [Real.pi_pos.ne']]; ring
  simp_rw [hG_bilin] at hnn
  have hconst_int : IntegrableOn (fun _ : ℝ => c ^ 2 * (qv ⬝ᵥ (gramC A).mulVec qv)) (Set.Ioo (-1 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  rw [integral_add (f := fun s => g s ⬝ᵥ (gramC A).mulVec (g s) - 2 * c * (g s ⬝ᵥ (gramC A).mulVec qv))
      (hg_int.sub (hmid_int.const_mul (2 * c))) hconst_int,
    integral_sub hg_int (hmid_int.const_mul (2 * c)),
    integral_const_mul, hmid_val, setIntegral_const,
    show volume.real (Set.Ioo (-1 : ℝ) 1) = 2 by
      simp [Measure.real_def, Real.volume_Ioo]; norm_num, smul_eq_mul] at hnn
  rw [hK_eq, hQ_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmul : 0 ≤ (2 / Real.pi) * (∫ s in Set.Ioo (-1 : ℝ) 1, g s ⬝ᵥ (gramC A).mulVec (g s)) -
      Real.pi * (qv ⬝ᵥ (gramC A).mulVec qv) := by
    have : 2 * c = Real.pi := by dsimp [c]; ring
    have : 2 * c ^ 2 = Real.pi ^ 2 / 2 := by dsimp [c]; ring
    have heq : (2 / Real.pi) * (∫ s in Set.Ioo (-1 : ℝ) 1, g s ⬝ᵥ (gramC A).mulVec (g s)) -
        Real.pi * (qv ⬝ᵥ (gramC A).mulVec qv) =
        (2 / Real.pi) * ((∫ s in Set.Ioo (-1 : ℝ) 1, g s ⬝ᵥ (gramC A).mulVec (g s)) -
          2 * c * (Real.pi * (qv ⬝ᵥ (gramC A).mulVec qv)) +
          2 * (c ^ 2 * (qv ⬝ᵥ (gramC A).mulVec qv))) := by
      dsimp [c]; field_simp [hpi]; ring
    rw [heq]; exact mul_nonneg (by positivity [Real.pi_pos]) (by linarith)
  have h2K : 2 * ((∫ s in Set.Ioo (-1 : ℝ) 1, g s ⬝ᵥ (gramC A).mulVec (g s)) / Real.pi) =
      (2 / Real.pi) * (∫ s in Set.Ioo (-1 : ℝ) 1, g s ⬝ᵥ (gramC A).mulVec (g s)) := by ring
  linarith

/-- `(M K + K M).PosSemidef`, immediate corollary of `mat_anti_KM1`. -/
theorem section_MK_add_KM_posSemidef {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume) :
    (matM T hT * Kmat T hT A + Kmat T hT A * matM T hT).PosSemidef := by
  have h1 := mat_anti_KM1 T hT hspec A hA
  have hG_psd := gramC_posSemidef A hA
  have hQ_sym : (matQ T hT)ᵀ = matQ T hT := by
    unfold matQ; rw [Matrix.transpose_smul]; congr 1; exact (symMatFun_isSymm _ hT).eq
  have hM_sym : (matM T hT)ᵀ = matM T hT := (symMatFun_isSymm _ hT).eq
  have hQ2_psd : (matQ T hT * gramC A * matQ T hT).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hQ_sym] using
      hG_psd.conjTranspose_mul_mul_same (matQ T hT)
  have hMQ2M_psd : (matM T hT * (matQ T hT * gramC A * matQ T hT) * matM T hT).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hM_sym] using
      hQ2_psd.conjTranspose_mul_mul_same (matM T hT)
  have heq : matM T hT * Kmat T hT A + Kmat T hT A * matM T hT =
      (matM T hT * Kmat T hT A + Kmat T hT A * matM T hT -
        (2 : ℝ) • (matQ T hT * gramC A * matQ T hT) -
        matM T hT * (matQ T hT * gramC A * matQ T hT) * matM T hT) +
      (2 : ℝ) • (matQ T hT * gramC A * matQ T hT) +
      matM T hT * (matQ T hT * gramC A * matQ T hT) * matM T hT := by abel
  rw [heq]; exact (h1.add (hQ2_psd.smul (by norm_num))).add hMQ2M_psd

/-! ### 4. Exact formula for `normPC2` and spatial pairing identities -/

/-- `normPC2 m D = 4 * rieszConstant (m + 1) * (volume D).toReal` (`lem:const`). -/
theorem normPC2_eq_four_riesz (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin m))) :
    normPC2 m D = 4 * rieszConstant (m + 1) * (volume D).toReal := by
  unfold normPC2 cSqWt
  have h := integral_posPart_sub_sq m
  calc ((2 * Real.pi) ^ m)⁻¹ * (volume D).toReal *
        ∫ ξ : EuclideanSpace ℝ (Fin m), max (1 - ‖ξ‖ ^ 2) 0
      = (((2 * Real.pi) ^ m)⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin m), max (1 - ‖ξ‖ ^ 2) 0) * (volume D).toReal := by ring
    _ = 4 * rieszConstant (m + 1) * (volume D).toReal := by rw [h]

/-- Spatial Plancherel identity `∫ f y * cFun g y dy = ((2π)^m)⁻¹ ∫ cWt ξ * Re(Ahat f ξ * conj(Ahat g ξ)) dξ`. -/
theorem spatial_inner_cFun_eq {m : ℕ} {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Integrable f volume) (hf2 : MemLp f 2 volume) (hg : Integrable g volume) :
    ∫ y : EuclideanSpace ℝ (Fin m), f y * cFun g y =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
        cWt ξ * (Ahat f ξ * starRingEnd ℂ (Ahat g ξ)).re := by
  have hc_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin m) => (cWt ξ : ℂ) * Ahat g ξ) volume :=
    ((Complex.continuous_ofReal.comp cWt_continuous).mul (Ahat_continuous hg)).integrable_of_hasCompactSupport
      ((cWt_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      f p.1 * (Complex.exp (Complex.I * (inner ℝ p.2 p.1 : ℂ)) * ((cWt p.2 : ℂ) * Ahat g p.2)).re)
      (volume.prod volume) := by
    refine (hf.norm.mul_prod hc_int.norm).mono' ?_ (Eventually.of_forall fun ⟨y, ξ⟩ => ?_)
    · exact (hf.aestronglyMeasurable.comp_fst).mul
        (Complex.continuous_re.comp_aestronglyMeasurable
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)))).aestronglyMeasurable.mul
            (hc_int.aestronglyMeasurable.comp_snd)))
    · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (Complex.abs_re_le_norm _).trans_eq (by
        rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = (inner ℝ ξ y : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  calc ∫ y, f y * cFun g y
      = ((2 * Real.pi) ^ m)⁻¹ * ∫ y, ∫ ξ,
          f y * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat g ξ)).re := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; unfold cFun
        have hre_int : ∫ ξ, (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
              ((cWt ξ : ℂ) * Ahat g ξ)).re =
            (∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
              ((cWt ξ : ℂ) * Ahat g ξ)).re :=
          integral_re (hc_int.norm.mono'
            ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
              hc_int.aestronglyMeasurable)
            (Eventually.of_forall fun ξ => by
              dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
              rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = (inner ℝ ξ y : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, one_mul]))
        rw [integral_const_mul, Complex.re_ofReal_mul, ← hre_int, mul_left_comm, ← integral_const_mul]
    _ = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, ∫ y,
          f y * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat g ξ)).re := by
        congr 1; exact MeasureTheory.integral_integral_swap
          (f := fun y ξ => f y * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat g ξ)).re) hprod
    _ = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ,
          cWt ξ * (Ahat f ξ * starRingEnd ℂ (Ahat g ξ)).re := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        have hy_int : Integrable (fun y =>
            Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ)) volume :=
          (Complex.ofRealCLM.integrable_comp hf).norm.mono'
            ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
              (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = (inner ℝ ξ y : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, one_mul]; simp)
        have h1 : ∫ y, f y * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat g ξ)).re =
            ((∫ y, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ)) *
              ((cWt ξ : ℂ) * Ahat g ξ)).re := by
          have := Complex.reCLM.integral_comp_comm (hy_int.mul_const ((cWt ξ : ℂ) * Ahat g ξ))
          rw [integral_mul_const] at this
          change (∫ y, (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ) * ((cWt ξ : ℂ) * Ahat g ξ)).re) =
            ((∫ y, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ)) * ((cWt ξ : ℂ) * Ahat g ξ)).re at this
          rw [← this]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [show Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ) * ((cWt ξ : ℂ) * Ahat g ξ) =
            (f y : ℂ) * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat g ξ)) by ring,
            Complex.re_ofReal_mul]
        have h2 : ∫ y, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ) =
            starRingEnd ℂ (Ahat f ξ) := by
          unfold Ahat fourierBar; rw [← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
          simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [h1, h2,
          show starRingEnd ℂ (Ahat f ξ) * ((cWt ξ : ℂ) * Ahat g ξ) =
            (cWt ξ : ℂ) * starRingEnd ℂ (Ahat f ξ * starRingEnd ℂ (Ahat g ξ)) by
            simp [map_mul]; ring,
          Complex.re_ofReal_mul, Complex.conj_re]

/-- `cFun` linearity for `Ahat`: `∫ y ∈ D, (∑_j M_{ij} cFun (A j) y)² = tr(M * gramACP A D * M)`. -/
noncomputable def gramACP {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ y in D, cFun (A i) y * cFun (A j) y

theorem gramACP_isSymm {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) : (gramACP A D).IsSymm := by
  ext i j; unfold gramACP; simp only [Matrix.transpose_apply, Matrix.of_apply, mul_comm]

theorem normfACP2_eq_trace {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume)
    (D : Set (EuclideanSpace ℝ (Fin m))) :
    normfACP2 T hT A D = (matF T hT * gramACP A D * matF T hT).trace := by
  have hcm : ∀ i, MemLp (cFun (A i)) 2 volume := fun i => (cFun_memLp_two_and_plancherel (hA i)).1
  have hci : ∀ i j, IntegrableOn (fun y => cFun (A i) y * cFun (A j) y) D volume :=
    fun i j => ((hcm i).integrable_mul (hcm j)).integrableOn
  unfold normfACP2 Matrix.trace Matrix.diag
  have hF_sym : (matF T hT)ᵀ = matF T hT := (symMatFun_isSymm fScal hT).eq
  have heq : ∀ i : Fin N,
      ∫ y in D, (∑ j : Fin N, matF T hT i j * cFun (A j) y) ^ 2 =
      ∑ j : Fin N, ∑ l : Fin N, matF T hT i j * gramACP A D j l * matF T hT l i := fun i => by
    have hpt : ∀ y, (∑ j : Fin N, matF T hT i j * cFun (A j) y) ^ 2 =
        ∑ j : Fin N, ∑ l : Fin N, matF T hT i j * matF T hT l i * (cFun (A j) y * cFun (A l) y) :=
      fun y => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        have hs : matF T hT l i = matF T hT i l := congrFun (congrFun hF_sym i) l
        rw [hs]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (hci j l).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => (hci j l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => by
      rw [integral_const_mul]; unfold gramACP; simp only [Matrix.of_apply]; ring
  simp_rw [heq]; simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]

/-- `gramACP` Fourier representation:
`gramACP A D i j = ((2π)^m)⁻² ∬_{B₁ × B₁} cWt ξ cWt ζ * Re(Ahat (A i) ξ * conj(Ahat (A j) ζ) * conj(chiHat D (ξ - ζ)))`. -/
theorem gramACP_fourier_eq {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume)
    (D : Set (EuclideanSpace ℝ (Fin m))) (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (i j : Fin N) :
    gramACP A D i j =
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
          Metric.ball 0 1 ×ˢ Metric.ball 0 1,
          cWt p.1 * cWt p.2 *
            (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) *
              starRingEnd ℂ (chiHat D (p.1 - p.2))).re := by
  set B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1
  have hB_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hgi : ∀ k : Fin N, IntegrableOn (fun ξ => (cWt ξ : ℂ) * Ahat (A k) ξ) B₁ volume := fun k =>
    (((Complex.continuous_ofReal.comp cWt_continuous).mul
      (Ahat_continuous (hA k))).integrable_of_hasCompactSupport
      ((cWt_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)).integrableOn
  have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin m) ×
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
      (Complex.exp (Complex.I * (inner ℝ q.2.1 q.1 : ℂ)) * ((cWt q.2.1 : ℂ) * Ahat (A i) q.2.1) *
        starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ q.2.2 q.1 : ℂ)) *
          ((cWt q.2.2 : ℂ) * Ahat (A j) q.2.2))).re)
      ((volume.restrict D).prod ((volume.restrict B₁).prod (volume.restrict B₁))) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin m) => (1 : ℝ)) (volume.restrict D) :=
      integrableOn_const (hs := hD_fin.ne) (hC := by simp)
    have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        ‖(cWt p.1 : ℂ) * Ahat (A i) p.1‖ * ‖(cWt p.2 : ℂ) * Ahat (A j) p.2‖)
        ((volume.restrict B₁).prod (volume.restrict B₁)) :=
      (hgi i).norm.mul_prod (hgi j).norm
    refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun ⟨y, ξ, ζ⟩ => ?_)
    · exact (Complex.continuous_re.comp
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_fst.comp continuous_snd).inner continuous_fst)))).mul
          ((Complex.continuous_ofReal.comp (cWt_continuous.comp (continuous_fst.comp continuous_snd))).mul
            ((Ahat_continuous (hA i)).comp (continuous_fst.comp continuous_snd)))).mul
          (Complex.continuous_conj.comp
            ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_snd.comp continuous_snd).inner continuous_fst)))).mul
              ((Complex.continuous_ofReal.comp (cWt_continuous.comp (continuous_snd.comp continuous_snd))).mul
                ((Ahat_continuous (hA j)).comp (continuous_snd.comp continuous_snd))))))).aestronglyMeasurable
    · rw [one_mul, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      simp only [norm_mul, Complex.norm_conj,
        show Complex.I * (inner ℝ ξ y : ℂ) = (inner ℝ ξ y : ℂ) * Complex.I by ring,
        show Complex.I * (inner ℝ ζ y : ℂ) = (inner ℝ ζ y : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcf_ball : ∀ (k : Fin N) (y : EuclideanSpace ℝ (Fin m)),
      (cFun (A k) y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in B₁,
        Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A k) ξ) := fun k y => by
    rw [cFun_eq_real (hA k) y]; congr 1
    rw [← integral_indicator hB_meas]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ B₁
    · simp [Set.indicator_of_mem hξ]
    · have hge : 1 ≤ ‖ξ‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hξ; exact hξ
      simp [Set.indicator_of_notMem hξ, cWt_eq_zero_of_one_le hge]
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
      (Complex.exp (Complex.I * (inner ℝ p.1 y : ℂ)) * ((cWt p.1 : ℂ) * Ahat (A i) p.1) *
        starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ p.2 y : ℂ)) *
          ((cWt p.2 : ℂ) * Ahat (A j) p.2))).re) hprod_int
  have hlhs : gramACP A D i j =
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ∫ y in D,
        ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
          (Complex.exp (Complex.I * (inner ℝ p.1 y : ℂ)) * ((cWt p.1 : ℂ) * Ahat (A i) p.1) *
            starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ p.2 y : ℂ)) *
              ((cWt p.2 : ℂ) * Ahat (A j) p.2))).re
          ∂((volume.restrict B₁).prod (volume.restrict B₁)) := by
    unfold gramACP; simp only [Matrix.of_apply]; rw [← integral_const_mul]
    refine setIntegral_congr_fun hD fun y _ => ?_
    have hc_prod : (cFun (A i) y * cFun (A j) y : ℝ) =
        ((cFun (A i) y : ℂ) * starRingEnd ℂ (cFun (A j) y : ℂ)).re := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hc_prod, hcf_ball i y, hcf_ball j y, map_mul, Complex.conj_ofReal,
      show ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * (∫ ξ in B₁, _) *
          (((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (∫ ζ in B₁, _)) =
        ((((2 * Real.pi) ^ m)⁻¹ ^ 2 : ℝ) : ℂ) *
          ((∫ ξ in B₁, _) * starRingEnd ℂ (∫ ζ in B₁, _)) by push_cast; ring,
      Complex.re_ofReal_mul]
    congr 1
    have h1 : Integrable (fun ξ => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        ((cWt ξ : ℂ) * Ahat (A i) ξ)) (volume.restrict B₁) :=
      (hgi i).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul (hgi i).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = (inner ℝ ξ y : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have h2 : Integrable (fun ζ => Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) *
        ((cWt ζ : ℂ) * Ahat (A j) ζ)) (volume.restrict B₁) :=
      (hgi j).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul (hgi j).aestronglyMeasurable)
        (Eventually.of_forall fun ζ => by
          rw [norm_mul, show Complex.I * (inner ℝ ζ y : ℂ) = (inner ℝ ζ y : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [← integral_conj, ← integral_prod_mul]
    exact (Complex.reCLM.integral_comp_comm
      (h1.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp h2))).symm
  rw [hlhs, hswap]; congr 1
  rw [show (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁) =
    (volume.restrict B₁).prod (volume.restrict B₁) by rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
  refine integral_congr_ae (Eventually.of_forall fun ⟨ξ, ζ⟩ => ?_)
  dsimp only
  have hchi : ∫ y in D, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ ζ y : ℂ))) =
      starRingEnd ℂ (chiHat D (ξ - ζ)) := by
    unfold chiHat fourierBar; rw [← integral_conj, ← integral_indicator hD]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ D
    · simp only [Set.indicator_of_mem hy, map_mul, map_one, mul_one, ← Complex.exp_conj,
        ← Complex.exp_add, inner_sub_left]; congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      push_cast; ring
    · simp [Set.indicator_of_notMem hy]
  have hy_int : Integrable (fun y =>
      Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)))) (volume.restrict D) :=
    (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℝ)) (hC := by simp)).mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
        (Complex.continuous_conj.comp (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_conj,
          show Complex.I * (inner ℝ ξ y : ℂ) = (inner ℝ ξ y : ℂ) * Complex.I by ring,
          show Complex.I * (inner ℝ ζ y : ℂ) = (inner ℝ ζ y : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hrew : (fun y => (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A i) ξ) *
        starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * Ahat (A j) ζ))).re) =
      fun y => (((cWt ξ * cWt ζ : ℝ) : ℂ) *
        ((Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ)) *
          (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)))))).re := by
    ext y; simp only [map_mul, Complex.conj_ofReal]; push_cast; ring_nf
  rw [hrew, show ∫ y in D, ((((cWt ξ * cWt ζ : ℝ) : ℂ) *
        ((Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ)) *
          (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)))))).re) =
      (∫ y in D, ((cWt ξ * cWt ζ : ℝ) : ℂ) *
        ((Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ)) *
          (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)))))).re from
        Complex.reCLM.integral_comp_comm ((hy_int.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, hchi, Complex.re_ofReal_mul]

/-! ### 5. The reserve inequality (`eq:reserve`) -/

/-- `‖P C Q‖² = ((2π)^m)⁻² (½ ∬_{B₁²} (C(ξ) - C(ζ))² ‖χ̂_D(ξ-ζ)‖² + ∫_{B₁} ∫_{B₁ᶜ} C(ξ)² ‖χ̂_D(ξ-ζ)‖²)`. -/
noncomputable def normPCQ2 (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
    ((1 / 2 : ℝ) * (∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
        Metric.ball 0 1 ×ˢ Metric.ball 0 1,
        (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
      ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
        Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ,
        cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)

/-- Exact Plancherel identity `((2π)^m)⁻¹ ∫ ‖chiHat D (ξ - ζ)‖² dζ = (volume D).toReal`. -/
theorem chiHat_norm_sq_integral_eq {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) (ξ : EuclideanSpace ℝ (Fin m)) :
    ((2 * Real.pi) ^ m)⁻¹ * ∫ ζ : EuclideanSpace ℝ (Fin m), ‖chiHat D (ξ - ζ)‖ ^ 2 =
      (volume D).toReal := by
  have hint : Integrable (D.indicator fun _ => (1 : ℂ)) volume :=
    (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℂ))).integrable_indicator hD
  have hL2 : MemLp (D.indicator fun _ => (1 : ℂ)) 2 volume :=
    (memLp_indicator_const 2 hD.nullMeasurableSet (1 : ℂ) (Or.inr hD_fin.ne))
  have hpl := plancherel_fourierBar hint hL2
  have htr : ∫ ζ : EuclideanSpace ℝ (Fin m), ‖chiHat D (ξ - ζ)‖ ^ 2 =
      ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 := by
    have hmp : MeasurePreserving (fun ζ : EuclideanSpace ℝ (Fin m) => ξ - ζ) volume volume := by
      have := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) ξ).comp
        (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, sub_eq_add_neg] using this
    exact hmp.integral_comp (Homeomorph.subLeft ξ).measurableEmbedding
      (fun δ => ‖chiHat D δ‖ ^ 2)
  rw [htr]; unfold chiHat; rw [hpl]
  have heq : (fun y : EuclideanSpace ℝ (Fin m) => ‖D.indicator (fun _ => (1 : ℂ)) y‖ ^ 2) =
      D.indicator (fun _ => (1 : ℝ)) := by
    ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy]
  rw [heq, integral_indicator hD]; simp [Measure.real_def]

/-- Exact identity `normPC2 m D - ‖H_0‖_HS² = normPCQ2 m D`. -/
theorem normPC2_sub_normH0_eq {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    normPC2 m D -
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
          Metric.ball 0 1 ×ˢ Metric.ball 0 1,
          cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 =
      normPCQ2 m D := by
  set B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1
  have hB_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hchi_int : Integrable (fun δ => ‖chiHat D δ‖ ^ 2) volume :=
    chiHat_norm_sq_integrable hD hD_fin
  have hchi_bd : ∀ δ, ‖chiHat D δ‖ ^ 2 ≤ (volume D).toReal ^ 2 := fun δ => by
    have h1 : ‖chiHat D δ‖ ≤ (volume D).toReal := by
      unfold chiHat fourierBar
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : (fun y => ‖Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) *
          D.indicator (fun _ => (1 : ℂ)) y‖) = D.indicator (fun _ => (1 : ℝ)) := by
        ext y; rw [norm_mul, norm_exp_neg_I_mul, one_mul]
        by_cases hy : y ∈ D <;> simp [Set.indicator, hy]
      rw [heq, integral_indicator hD]; simp [Measure.real_def]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  -- Integrability on `B₁ × B₁` via boundedness of `chiHat D`.
  have h_in_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)
      ((volume.restrict B₁).prod (volume.restrict B₁)) :=
    ((integrableOn_const (hs := hB_fin.ne) (C := (volume D).toReal ^ 2) (hC := eNorm_ne_top)).mul_prod
      (integrableOn_const (hs := hB_fin.ne) (C := (1 : ℝ)) (hC := by simp))).mono'
      ((cSqWt_continuous.comp continuous_fst).mul
        (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (cSqWt_nonneg _) (sq_nonneg _)), mul_one]
        have hc1 : cSqWt p.1 ≤ 1 := max_le (by nlinarith [sq_nonneg ‖p.1‖]) zero_le_one
        exact (mul_le_of_le_one_left (sq_nonneg _) hc1).trans (hchi_bd _))
  have h_cross_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2)
      ((volume.restrict B₁).prod (volume.restrict B₁)) :=
    ((integrableOn_const (hs := hB_fin.ne) (C := (volume D).toReal ^ 2) (hC := eNorm_ne_top)).mul_prod
      (integrableOn_const (hs := hB_fin.ne) (C := (1 : ℝ)) (hC := by simp))).mono'
      (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
        (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (cWt_nonneg _) (cWt_nonneg _)) (sq_nonneg _)), mul_one]
        have h1 : cWt p.1 * cWt p.2 ≤ 1 :=
          mul_le_one₀ (cWt_le_one _) (cWt_nonneg _) (cWt_le_one _)
        exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans (hchi_bd _))
  have h_in2_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      cSqWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2)
      ((volume.restrict B₁).prod (volume.restrict B₁)) := by
    have hsw := (Measure.measurePreserving_swap (μ := volume.restrict B₁) (ν := volume.restrict B₁))
    have h := (hsw.integrable_comp_emb (Homeomorph.prodComm _ _).measurableEmbedding).mpr h_in_int
    refine h.congr (Eventually.of_forall fun ⟨ξ, ζ⟩ => ?_)
    dsimp only [Function.comp_def, Prod.swap]
    have hneg : ‖chiHat D (ζ - ξ)‖ = ‖chiHat D (ξ - ζ)‖ := by
      have : ζ - ξ = -(ξ - ζ) := by abel
      rw [this]; unfold chiHat fourierBar
      rw [← Complex.norm_conj, ← integral_conj]
      refine congrArg norm (integral_congr_ae (Eventually.of_forall fun y => ?_))
      dsimp only; rw [map_mul, inner_neg_left, ← Complex.exp_conj]
      by_cases hy : y ∈ D
      · simp only [Set.indicator_of_mem hy, map_one, mul_one]; congr 1
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      · simp [Set.indicator_of_notMem hy]
    rw [hneg]
  have h_in_sym : ∫ p, cSqWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2
        ∂((volume.restrict B₁).prod (volume.restrict B₁)) =
      ∫ p, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2
        ∂((volume.restrict B₁).prod (volume.restrict B₁)) := by
    have hsw := (Measure.measurePreserving_swap (μ := volume.restrict B₁) (ν := volume.restrict B₁))
    rw [← hsw.integral_comp (Homeomorph.prodComm _ _).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun ⟨ξ, ζ⟩ => ?_)
    dsimp only [Function.comp_def, Prod.swap]
    have hneg : ‖chiHat D (ζ - ξ)‖ = ‖chiHat D (ξ - ζ)‖ := by
      have : ζ - ξ = -(ξ - ζ) := by abel
      rw [this]; unfold chiHat fourierBar
      rw [← Complex.norm_conj, ← integral_conj]
      refine congrArg norm (integral_congr_ae (Eventually.of_forall fun y => ?_))
      dsimp only; rw [map_mul, inner_neg_left, ← Complex.exp_conj]
      by_cases hy : y ∈ D
      · simp only [Set.indicator_of_mem hy, map_one, mul_one]; congr 1
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      · simp [Set.indicator_of_notMem hy]
    rw [hneg]
  have hsplit_all : normPC2 m D =
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        ((∫ p in B₁ ×ˢ B₁, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
         (∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)) := by
    have h1 : normPC2 m D = (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        ∫ ξ in B₁, cSqWt ξ * ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 := by
      unfold normPC2
      have hcb : ∫ ξ : EuclideanSpace ℝ (Fin m), cSqWt ξ = ∫ ξ in B₁, cSqWt ξ := by
        rw [← integral_indicator hB_meas]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        by_cases hξ : ξ ∈ B₁
        · simp [Set.indicator_of_mem hξ]
        · have hge : 1 ≤ ‖ξ‖ := by rw [Metric.mem_ball, dist_zero_right, not_lt] at hξ; exact hξ
          simp [Set.indicator_of_notMem hξ]; unfold cSqWt; rw [max_eq_right (by nlinarith)]
      rw [hcb, show ((2 * Real.pi) ^ m)⁻¹ * (volume D).toReal * ∫ ξ in B₁, cSqWt ξ =
        (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ∫ ξ in B₁, cSqWt ξ * ((2 * Real.pi) ^ m * (volume D).toReal) by
          have hp : (2 * Real.pi) ^ m ≠ 0 := by positivity [Real.pi_pos]
          rw [integral_mul_const]; field_simp [hp]]
      congr 1; refine setIntegral_congr_fun hB_meas fun ξ _ => ?_
      congr 1
      have := chiHat_norm_sq_integral_eq hD hD_fin ξ
      have hp : (2 * Real.pi) ^ m ≠ 0 := by positivity [Real.pi_pos]
      field_simp [hp] at this ⊢; linarith
    have h2 : ∀ ξ : EuclideanSpace ℝ (Fin m),
        ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 =
          (∫ ζ in B₁, ‖chiHat D (ξ - ζ)‖ ^ 2) + (∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2) := fun ξ => by
      have hi : Integrable (fun ζ => ‖chiHat D (ξ - ζ)‖ ^ 2) volume := by
        have hmp : MeasurePreserving (fun ζ : EuclideanSpace ℝ (Fin m) => ξ - ζ) volume volume := by
          have := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) ξ).comp
            (Measure.measurePreserving_neg volume)
          simpa [Function.comp_def, sub_eq_add_neg] using this
        exact (hmp.integrable_comp_emb (Homeomorph.subLeft ξ).measurableEmbedding).mpr hchi_int
      exact (integral_add_compl hB_meas hi).symm
    have h_out_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)
        ((volume.restrict B₁).prod (volume.restrict B₁ᶜ)) := by
      have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)
          ((volume.restrict B₁).prod (volume.restrict B₁ᶜ)) :=
        ((cSqWt_continuous.comp continuous_fst).mul
          (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2)).aestronglyMeasurable
      refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun ξ => ?_, ?_⟩
      · have hmp : MeasurePreserving (fun ζ : EuclideanSpace ℝ (Fin m) => ξ - ζ) volume volume := by
          have := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) ξ).comp
            (Measure.measurePreserving_neg volume)
          simpa [Function.comp_def, sub_eq_add_neg] using this
        exact ((hmp.integrable_comp_emb (Homeomorph.subLeft ξ).measurableEmbedding).mpr hchi_int).integrableOn.const_mul (cSqWt ξ)
      · refine (cSqWt_integrable.integrableOn.mul_const ((2 * Real.pi) ^ m * (volume D).toReal)).mono' ?_ ?_
        · exact ((StronglyMeasurable.integral_prod_right
            (ν := volume.restrict B₁ᶜ) (f := fun ξ ζ => ‖cSqWt ξ * ‖chiHat D (ξ - ζ)‖ ^ 2‖)
            (((cSqWt_continuous.comp continuous_fst).mul
              (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2)).norm.measurable.stronglyMeasurable)).measurable).aestronglyMeasurable
        · exact Eventually.of_forall fun ξ => by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            have hle1 : ∫ ζ in B₁ᶜ, ‖cSqWt ξ * ‖chiHat D (ξ - ζ)‖ ^ 2‖ =
                cSqWt ξ * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2 := by
              have heq : (fun ζ => ‖cSqWt ξ * ‖chiHat D (ξ - ζ)‖ ^ 2‖) =
                  fun ζ => cSqWt ξ * ‖chiHat D (ξ - ζ)‖ ^ 2 :=
                funext fun ζ => Real.norm_of_nonneg (mul_nonneg (cSqWt_nonneg _) (sq_nonneg _))
              rw [heq, integral_const_mul]
            rw [hle1]
            have hmp : MeasurePreserving (fun ζ : EuclideanSpace ℝ (Fin m) => ξ - ζ) volume volume := by
              have := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) ξ).comp
                (Measure.measurePreserving_neg volume)
              simpa [Function.comp_def, sub_eq_add_neg] using this
            have hi := (hmp.integrable_comp_emb (Homeomorph.subLeft ξ).measurableEmbedding).mpr hchi_int
            have hle2 : ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2 ≤ ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 :=
              setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
            have heq2 : ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 = (2 * Real.pi) ^ m * (volume D).toReal := by
              have := chiHat_norm_sq_integral_eq hD hD_fin ξ
              have hp : (2 * Real.pi) ^ m ≠ 0 := by positivity [Real.pi_pos]
              field_simp [hp] at this ⊢; linarith
            exact mul_le_mul_of_nonneg_left (hle2.trans_eq heq2) (cSqWt_nonneg _)
    rw [h1]; congr 1
    rw [show (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁) =
        (volume.restrict B₁).prod (volume.restrict B₁) by rw [Measure.volume_eq_prod, ← Measure.prod_restrict],
      show (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁ᶜ) =
        (volume.restrict B₁).prod (volume.restrict B₁ᶜ) by rw [Measure.volume_eq_prod, ← Measure.prod_restrict],
      integral_prod _ h_in_int, integral_prod _ h_out_int,
      ← integral_add h_in_int.integral_prod_left h_out_int.integral_prod_left]
    refine setIntegral_congr_fun hB_meas fun ξ _ => ?_
    rw [h2 ξ, mul_add]
    exact congrArg₂ (· + ·) (integral_const_mul _ _).symm (integral_const_mul _ _).symm
  rw [hsplit_all]; unfold normPCQ2
  have hvol_BB : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁) =
      (volume.restrict B₁).prod (volume.restrict B₁) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hdiff_in : (∫ p in B₁ ×ˢ B₁, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
      (∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 := by
    rw [hvol_BB, ← integral_sub h_in_int h_cross_int, ← integral_const_mul]
    have heq : (∫ p, (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2
          ∂((volume.restrict B₁).prod (volume.restrict B₁))) =
        (∫ p, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2
          ∂((volume.restrict B₁).prod (volume.restrict B₁))) +
        (∫ p, cSqWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2
          ∂((volume.restrict B₁).prod (volume.restrict B₁))) -
        2 * ∫ p, cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2
          ∂((volume.restrict B₁).prod (volume.restrict B₁)) := by
      have hpt : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) =
          fun p => (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 +
            cSqWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
            2 * (cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by
        ext p; rw [← cWt_sq p.1, ← cWt_sq p.2]; ring
      rw [hpt]
      have hs := integral_sub (h_in_int.add h_in2_int) (h_cross_int.const_mul 2)
      have ha := integral_add h_in_int h_in2_int
      dsimp only [Pi.sub_apply, Pi.add_apply] at hs ha
      rw [hs, ha, integral_const_mul]
    have hsub_eq := integral_sub h_in_int h_cross_int
    have hmul_half := integral_const_mul (1 / 2 : ℝ) (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2)
      (μ := (volume.restrict B₁).prod (volume.restrict B₁))
    rw [hsub_eq, hmul_half, heq, h_in_sym]; ring
  rw [show B₁ = Metric.ball 0 1 from rfl] at hsplit_all hdiff_in
  have h1 : (∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
      ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 =
      1 / 2 * ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using hdiff_in
  calc ((2 * Real.pi) ^ m)⁻¹ ^ 2 * ((∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
          ∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
        ((2 * Real.pi) ^ m)⁻¹ ^ 2 * ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2
      = ((2 * Real.pi) ^ m)⁻¹ ^ 2 * (((∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
          ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
          ∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by ring
    _ = ((2 * Real.pi) ^ m)⁻¹ ^ 2 * ((1 / 2 : ℝ) * (∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
          ∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by
        rw [h1]

/-- Kernel `X(ξ, ζ) = ∑_{i, j} q(T)_{ij} Ahat (A i) ξ * conj (Ahat (A j) ζ)`. -/
noncomputable def xKer {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ ζ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, (matQ T hT i j : ℂ) * Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ)

/-- Kernel `V(ξ, ζ) = ∑_{i, j} (q(T)²)_{ij} Ahat (A i) ξ * conj (Ahat (A j) ζ) - chiHat D (ξ - ζ) / 2`. -/
noncomputable def vKer {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (D : Set (EuclideanSpace ℝ (Fin m)))
    (ξ ζ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  (∑ i : Fin N, ∑ j : Fin N,
    ((matQ T hT * matQ T hT) i j : ℂ) * Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ)) -
    chiHat D (ξ - ζ) / 2

/-- **The reserve inequality (`eq:reserve`):**
For `A` supported in `D`, with `T` symmetric and `|λ_k(T)| < 1`,
```
  normPC2 m D - normAC2 A + normAS2 A + normKA2 T hT A - normfACP2 T hT A D
    ≥ normPCQ2 m D - normACQ2 A D + normAS2 A
      + ((2π)^m)⁻² ∬_{B₁²} cWt ξ cWt ζ ‖xKer ξ ζ - α chiHat D (ξ - ζ)‖²
      + 2 ((2π)^m)⁻² ∬_{B₁²} cWt ξ cWt ζ ‖vKer ξ ζ‖²
```
where `normACQ2 A D = ∑_i ∫_{Dᶜ} cFun (A i) y² dy`. -/
noncomputable def normACQ2 {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∑ i : Fin N, ∫ y in Dᶜ, cFun (A i) y ^ 2

/-- `‖E_0‖² = ‖K A - q A C P‖²_{L²(D)}`. -/
noncomputable def normE02 {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (D : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∑ i : Fin N, ∫ y in D,
    ((∑ j : Fin N, Kmat T hT A i j * A j y) -
      (∑ l : Fin N, matQ T hT i l * cFun (A l) y)) ^ 2

theorem normE02_nonneg {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) : 0 ≤ normE02 T hT A D :=
  Finset.sum_nonneg fun _ _ => setIntegral_nonneg hD fun _ _ => sq_nonneg _

theorem section_reserve {m N : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin m))) (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hsupp : ∀ i, ∀ y, y ∉ D → A i y = 0) :
    normPCQ2 m D - normACQ2 A D + normAS2 A + normE02 T hT A D +
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        (∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
          Metric.ball 0 1 ×ˢ Metric.ball 0 1,
          cWt p.1 * cWt p.2 * ‖xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2) +
      2 * (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        (∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
          Metric.ball 0 1 ×ˢ Metric.ball 0 1,
          cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) ≤
      normPC2 m D - normAC2 A + normAS2 A + normKA2 T hT A - normfACP2 T hT A D := by
  set B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1
  set S := B₁ ×ˢ B₁
  have hB_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hvol_S : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict S =
      (volume.restrict B₁).prod (volume.restrict B₁) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hU_orth' : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hT.eigenvectorUnitary
  let fRot (k : Fin N) (y : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ i : Fin N, U i k * A i y
  have hf_int : ∀ k, Integrable (fRot k) volume := fun k => by
    have hsum : ∀ t : Finset (Fin N), Integrable (fun y => ∑ i ∈ t, U i k * A i y) volume := fun t => by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        exact (((hA a).const_mul _).add ih).congr (Eventually.of_forall fun y =>
          (Finset.sum_insert (f := fun i => U i k * A i y) ha).symm)
    exact hsum Finset.univ
  have hAhat_rot : ∀ k ξ, Ahat (fRot k) ξ = ∑ i : Fin N, (U i k : ℂ) * Ahat (A i) ξ := fun k ξ => by
    unfold Ahat fourierBar
    have hi : ∀ i : Fin N, Integrable (fun y =>
        Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((U i k * A i y : ℝ) : ℂ)) volume := fun i =>
      (Complex.ofRealCLM.integrable_comp ((hA i).const_mul (U i k))).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          (Complex.ofRealCLM.integrable_comp ((hA i).const_mul (U i k))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl)
    have heq : (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (fRot k y : ℂ)) =
        fun y => ∑ i : Fin N, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((U i k * A i y : ℝ) : ℂ) := by
      ext y; dsimp only [fRot]; push_cast; rw [Finset.mul_sum]
    rw [heq, integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((U i k * A i y : ℝ) : ℂ)) =
      fun y => (U i k : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (A i y : ℂ)) by
        ext y; push_cast; ring, integral_const_mul]
  let cCoef (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) (k : Fin N) : ℂ :=
    ((Real.sqrt (cWt p.1) * Real.sqrt (cWt p.2) : ℝ) : ℂ) *
      (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))
  let hKer (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℂ :=
    ((Real.sqrt (cWt p.1) * Real.sqrt (cWt p.2) : ℝ) : ℂ) * chiHat D (p.1 - p.2)
  have hspec_mat : ∀ (g : ℝ → ℝ) (ξ ζ : EuclideanSpace ℝ (Fin m)),
      ∑ k : Fin N, (g (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot k) ζ)) =
      ∑ i : Fin N, ∑ j : Fin N,
        (symMatFun g T hT i j : ℂ) * Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ) := fun g ξ ζ => by
    simp_rw [hAhat_rot, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    calc ∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N,
            (g (hT.eigenvalues k) : ℂ) * ((U i k : ℂ) * Ahat (A i) ξ * ((U j k : ℂ) * starRingEnd ℂ (Ahat (A j) ζ)))
        = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            ((U i k * g (hT.eigenvalues k) * U j k : ℝ) : ℂ) * Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (symMatFun g T hT i j : ℂ) * Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ζ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
          have hent : symMatFun g T hT i j = ∑ k : Fin N, U i k * g (hT.eigenvalues k) * U j k := by
            change (U * Matrix.diagonal (fun k => g (hT.eigenvalues k)) * Uᵀ) i j = _
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
              Finset.sum_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          rw [hent]; push_cast; rfl
  have hQ_eq : matQ T hT = symMatFun qScal T hT := matQ_eq_symMatFun_qScal T hT hspec
  have hQ2_eq : matQ T hT * matQ T hT = symMatFun (fun t => qScal t ^ 2) T hT := by
    rw [hQ_eq, symMatFun_mul]; exact symMatFun_congr hT fun _ => (sq _).symm
  have hsqrt_sq : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
      (Real.sqrt (cWt p.1) * Real.sqrt (cWt p.2)) ^ 2 = cWt p.1 * cWt p.2 := fun p => by
    rw [mul_pow, Real.sq_sqrt (cWt_nonneg _), Real.sq_sqrt (cWt_nonneg _)]
  -- Pointwise `both_ineq_scalar` integrated over `S = B₁ × B₁`!
  have hpt_le : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
      cWt p.1 * cWt p.2 * ‖xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2 +
      2 * (cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) ≤
      2 * (∫ s in Set.Ioo (-1 : ℝ) 1,
            ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef p k) *
             starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef p k)).re) / Real.pi +
      cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 -
      cWt p.1 * cWt p.2 *
        ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) *
            (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
          starRingEnd ℂ (chiHat D (p.1 - p.2))).re := fun p => by
    have hb := both_ineq_scalar hT.eigenvalues hspec (cCoef p) (hKer p)
    set w : ℝ := Real.sqrt (cWt p.1) * Real.sqrt (cWt p.2)
    have hw_nn : 0 ≤ w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hX_pt : ∑ k : Fin N, (qScal (hT.eigenvalues k) : ℂ) * cCoef p k - (alphaC : ℂ) * hKer p =
        (w : ℂ) * (xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)) := by
      dsimp only [cCoef, hKer, w, xKer]
      rw [hQ_eq, ← hspec_mat qScal p.1 p.2, mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · ring
    have hV_pt : ∑ k : Fin N, (qScal (hT.eigenvalues k) ^ 2 : ℂ) * cCoef p k - ((1 / 2 : ℝ) : ℂ) * hKer p =
        (w : ℂ) * vKer T hT A D p.1 p.2 := by
      dsimp only [cCoef, hKer, w, vKer]
      rw [hQ2_eq, ← hspec_mat (fun t => qScal t ^ 2) p.1 p.2, mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      · push_cast; ring
    have hH_pt : ‖hKer p‖ ^ 2 = cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 := by
      dsimp only [hKer, w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, mul_pow, hsqrt_sq]
    have hM_pt : ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) * cCoef p k) *
        starRingEnd ℂ (hKer p)).re =
        cWt p.1 * cWt p.2 * ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) *
          (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re := by
      have hm_eq : (∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) * cCoef p k) *
            starRingEnd ℂ (hKer p) =
          ((w ^ 2 : ℝ) : ℂ) * ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) *
            (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) * starRingEnd ℂ (chiHat D (p.1 - p.2))) := by
        dsimp only [cCoef, hKer, w]
        rw [map_mul, Complex.conj_ofReal]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
      rw [hm_eq, Complex.re_ofReal_mul, hsqrt_sq]
    have hw_sq : w ^ 2 = cWt p.1 * cWt p.2 := hsqrt_sq p
    rw [hX_pt, hV_pt, hH_pt, hM_pt] at hb
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, mul_pow, hw_sq] at hb
    linarith
  -- Integrability helpers on compact-closure `S = B₁ × B₁` (every integrand is continuous and bounded!).
  have hcont_c : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => cWt p.1 * cWt p.2) :=
    (cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)
  have hcont_chi : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => chiHat D (p.1 - p.2)) :=
    (chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)
  have hcont_A : ∀ k : Fin N, Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) := fun k =>
    ((Ahat_continuous (hf_int k)).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((Ahat_continuous (hf_int k)).comp continuous_snd))
  have hint_S : ∀ {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ},
      Continuous f → IntegrableOn f S volume := fun {f} hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1 |>.prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hI_X : IntegrableOn (fun p => cWt p.1 * cWt p.2 * ‖xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2) S volume :=
    hint_S (hcont_c.mul (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((Ahat_continuous (hA i)).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))).sub
      (continuous_const.mul hcont_chi)).norm.pow 2))
  have hI_V : IntegrableOn (fun p => cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) S volume :=
    hint_S (hcont_c.mul (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((Ahat_continuous (hA i)).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))).sub
      (hcont_chi.div_const 2)).norm.pow 2))
  have hI_H : IntegrableOn (fun p => cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) S volume :=
    hint_S (hcont_c.mul (hcont_chi.norm.pow 2))
  have hI_M : IntegrableOn (fun p => cWt p.1 * cWt p.2 *
      ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) *
        (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
        starRingEnd ℂ (chiHat D (p.1 - p.2))).re) S volume :=
    hint_S (hcont_c.mul (Complex.continuous_re.comp
      ((continuous_finsetSum _ fun k _ => continuous_const.mul (hcont_A k)).mul
        (Complex.continuous_conj.comp hcont_chi))))
  have hK_integrand_cont : Continuous (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × ℝ =>
      cWt q.1.1 * cWt q.1.2 *
        ((∑ k : Fin N, (rScal q.2 (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) q.1.1 * starRingEnd ℂ (Ahat (fRot k) q.1.2))) *
          starRingEnd ℂ (∑ k : Fin N, (rScal q.2 (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
            (Ahat (fRot k) q.1.1 * starRingEnd ℂ (Ahat (fRot k) q.1.2)))).re) := by
    refine (hcont_c.comp continuous_fst).mul (Complex.continuous_re.comp (Continuous.mul ?_ (Complex.continuous_conj.comp ?_)))
    · exact continuous_finsetSum _ fun k _ =>
        (Complex.continuous_ofReal.comp (by
          unfold rScal; exact Continuous.inv₀ (by fun_prop) fun q => by
            have := denom_ge_one_sub_sq (s := q.2) (hspec k)
            nlinarith [abs_lt.mp (hspec k)])).mul ((hcont_A k).comp continuous_fst)
    · exact continuous_finsetSum _ fun k _ => by
        have hr_c : Continuous (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × ℝ =>
            rScal q.2 (hT.eigenvalues k)) := by
          unfold rScal; exact Continuous.inv₀ (by fun_prop) fun q => by
            have := denom_ge_one_sub_sq (s := q.2) (hspec k)
            nlinarith [abs_lt.mp (hspec k)]
        exact ((Complex.continuous_ofReal.comp hr_c).mul continuous_const).mul ((hcont_A k).comp continuous_fst)
  have hK_prod : Integrable (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × ℝ =>
      cWt q.1.1 * cWt q.1.2 *
        ((∑ k : Fin N, (rScal q.2 (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) q.1.1 * starRingEnd ℂ (Ahat (fRot k) q.1.2))) *
          starRingEnd ℂ (∑ k : Fin N, (rScal q.2 (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
            (Ahat (fRot k) q.1.1 * starRingEnd ℂ (Ahat (fRot k) q.1.2)))).re)
      ((volume.restrict S).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
    have hcomp := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    have hi := (hK_integrand_cont.continuousOn.integrableOn_compact
      (μ := (volume : Measure ((EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × ℝ))) hcomp).mono_set
      (Set.prod_mono (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
        Set.Ioo_subset_Icc_self)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have hI_K : IntegrableOn (fun p =>
      2 * (∫ s in Set.Ioo (-1 : ℝ) 1,
        ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef p k) *
         starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef p k)).re) / Real.pi) S volume := by
    have heq : (fun p => ∫ s in Set.Ioo (-1 : ℝ) 1,
        ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef p k) *
         starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef p k)).re) =
      fun p => ∫ s in Set.Ioo (-1 : ℝ) 1,
        cWt p.1 * cWt p.2 *
          ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
            starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re := funext fun p =>
      setIntegral_congr_fun measurableSet_Ioo fun s _ => by
        dsimp only [cCoef]
        set w : ℝ := Real.sqrt (cWt p.1) * Real.sqrt (cWt p.2)
        have h1 : ∑ k, (rScal s (hT.eigenvalues k) : ℂ) * ((w : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) =
            (w : ℂ) * ∑ k, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have h2 : ∑ k, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
              ((w : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) =
            (w : ℂ) * ∑ k, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hmul_eq : ((w : ℂ) * ∑ k, (rScal s (hT.eigenvalues k) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
            ((w : ℂ) * starRingEnd ℂ (∑ k, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))) =
          ((w ^ 2 : ℝ) : ℂ) * ((∑ k, (rScal s (hT.eigenvalues k) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
            starRingEnd ℂ (∑ k, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))) := by push_cast; ring
        rw [h1, h2, map_mul, Complex.conj_ofReal, hmul_eq, Complex.re_ofReal_mul, hsqrt_sq]
    have hI_K' : IntegrableOn (fun p => ∫ s in Set.Ioo (-1 : ℝ) 1,
        ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef p k) *
         starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef p k)).re) S volume := by
      rw [heq]; exact hK_prod.integral_prod_left
    exact (hI_K'.const_mul 2).div_const Real.pi
  -- Integrate `hpt_le` over `S = B₁ × B₁`!
  have hint_le := setIntegral_mono_on
    ((hI_X.add (hI_V.const_mul 2)).congr (Eventually.of_forall fun _ => rfl))
    (((hI_K.add hI_H).sub hI_M).congr (Eventually.of_forall fun _ => rfl))
    (hB_meas.prod hB_meas) fun p _ => hpt_le p
  have ha_L := integral_add hI_X (hI_V.const_mul 2)
  have hs_R := integral_sub (hI_K.add hI_H) hI_M
  have ha_R := integral_add hI_K hI_H
  dsimp only [Pi.add_apply, Pi.sub_apply] at hint_le ha_L hs_R ha_R
  rw [ha_L, integral_const_mul, hs_R, ha_R] at hint_le
  set fac : ℝ := (((2 * Real.pi) ^ m)⁻¹) ^ 2
  have hfac_nn : 0 ≤ fac := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hint_le hfac_nn
  -- Evaluate the 3 RHS integrals!
  have hM_val : fac * ∫ p in S, cWt p.1 * cWt p.2 *
      ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) *
        (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
        starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      normACP2 A D + normfACP2 T hT A D + (matQ T hT * gramACP A D * matQ T hT).trace := by
    have hrot_g : ∀ k : Fin N,
        fac * ∫ p in S, cWt p.1 * cWt p.2 *
          (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) *
            starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
        ∫ y in D, cFun (fRot k) y ^ 2 := fun k => by
      have h1 := gramACP_fourier_eq (fun _ : Fin 1 => fRot k) (fun _ => hf_int k) D hD hD_fin 0 0
      simpa [gramACP, sq, fac, S, B₁] using h1.symm
    have hrot_eq : ∫ p in S, cWt p.1 * cWt p.2 *
        ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) *
          (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
          starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
        ∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2) *
          ∫ p in S, cWt p.1 * cWt p.2 *
            (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) *
              starRingEnd ℂ (chiHat D (p.1 - p.2))).re := by
      have hpt : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m), cWt p.1 * cWt p.2 *
          ((∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℂ) *
            (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
            starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
          ∑ k : Fin N, (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2) *
            (cWt p.1 * cWt p.2 * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) *
              starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := fun p => by
        rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          have hr : (1 + (fScal (hT.eigenvalues k) : ℂ) ^ 2 + (qScal (hT.eigenvalues k) : ℂ) ^ 2) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
              ((1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2 : ℝ) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) := by
            push_cast; ring
          rw [hr, Complex.re_ofReal_mul]; ring
      simp_rw [hpt]
      have hki : ∀ k : Fin N, IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2) *
            (cWt p.1 * cWt p.2 * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) *
              starRingEnd ℂ (chiHat D (p.1 - p.2))).re)) S volume := fun k =>
        (hint_S (hcont_c.mul (Complex.continuous_re.comp
          ((hcont_A k).mul (Complex.continuous_conj.comp hcont_chi))))).const_mul _
      rw [integral_finsetSum _ fun k _ => hki k]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have htr_rot : ∀ (g : ℝ → ℝ),
        (symMatFun g T hT * gramACP A D * symMatFun g T hT).trace =
        ∑ k : Fin N, g (hT.eigenvalues k) ^ 2 * ∫ y in D, cFun (fRot k) y ^ 2 := fun g => by
      have hcf_rot : ∀ k y, cFun (fRot k) y = ∑ i : Fin N, U i k * cFun (A i) y := fun k y => by
        unfold cFun; simp_rw [hAhat_rot, Finset.mul_sum]
        have hi : ∀ i : Fin N, Integrable (fun ξ =>
            Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * ((U i k : ℂ) * Ahat (A i) ξ))) volume :=
          fun i => ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
            ((Complex.continuous_ofReal.comp cWt_continuous).mul (continuous_const.mul (Ahat_continuous (hA i))))).integrable_of_hasCompactSupport
            (((cWt_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).mul_left)
        have hrew : (fun ξ => ∑ i : Fin N,
            Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * ((U i k : ℂ) * Ahat (A i) ξ))) =
            fun ξ => ∑ i : Fin N, (U i k : ℂ) * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
              ((cWt ξ : ℂ) * Ahat (A i) ξ)) := by ext ξ; exact Finset.sum_congr rfl fun i _ => by ring
        rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (fun ξ => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * ((U i k : ℂ) * Ahat (A i) ξ))) =
          fun ξ => (U i k : ℂ) * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A i) ξ)) by
            ext ξ; ring, integral_const_mul,
          mul_left_comm, Complex.re_ofReal_mul]
      have hint_c : ∀ k : Fin N, ∫ y in D, cFun (fRot k) y ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, U i k * U j k * gramACP A D i j := fun k => by
        have hcm := fun i => (cFun_memLp_two_and_plancherel (hA i)).1
        have hci := fun i j => ((hcm i).integrable_mul (hcm j)).integrableOn (s := D)
        simp_rw [hcf_rot, sq, Finset.sum_mul, Finset.mul_sum]
        have hci' : ∀ i j : Fin N, IntegrableOn (fun y => U i k * cFun (A i) y * (U j k * cFun (A j) y)) D volume :=
          fun i j => ((hci i j).const_mul (U i k * U j k)).congr (Eventually.of_forall fun y => by
            dsimp only [Pi.mul_apply]; ring)
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci' i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hci' i j]
        refine Finset.sum_congr rfl fun j _ => by
          rw [show (fun y => U i k * cFun (A i) y * (U j k * cFun (A j) y)) =
            fun y => (U i k * U j k) * (cFun (A i) y * cFun (A j) y) by ext y; ring,
            integral_const_mul]
          dsimp only [gramACP, Matrix.of_apply]
      simp_rw [hint_c]
      have hcyc : (symMatFun g T hT * gramACP A D * symMatFun g T hT).trace =
          (Matrix.diagonal (fun k => g (hT.eigenvalues k) ^ 2) * (Uᵀ * gramACP A D * U)).trace := by
        unfold symMatFun
        calc (U * Matrix.diagonal (fun k => g (hT.eigenvalues k)) * Uᵀ * gramACP A D *
              (U * Matrix.diagonal (fun k => g (hT.eigenvalues k)) * Uᵀ)).trace
            = (U * (Matrix.diagonal (fun k => g (hT.eigenvalues k)) * Uᵀ * gramACP A D *
                U * Matrix.diagonal (fun k => g (hT.eigenvalues k))) * Uᵀ).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Uᵀ * U * (Matrix.diagonal (fun k => g (hT.eigenvalues k)) * Uᵀ * gramACP A D *
                U * Matrix.diagonal (fun k => g (hT.eigenvalues k)))).trace := by
                rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun k => g (hT.eigenvalues k)) *
                (Matrix.diagonal (fun k => g (hT.eigenvalues k)) * (Uᵀ * gramACP A D * U))).trace := by
                rw [hU_orth, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun k => g (hT.eigenvalues k) ^ 2) * (Uᵀ * gramACP A D * U)).trace := by
                rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
                congr 2; ext k l; by_cases hkl : k = l <;> simp [hkl, sq]
      rw [hcyc]; unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiag : ((Matrix.diagonal fun k => g (hT.eigenvalues k) ^ 2) * (Uᵀ * gramACP A D * U)) k k =
          g (hT.eigenvalues k) ^ 2 * (Uᵀ * gramACP A D * U) k k :=
        Matrix.diagonal_mul _ _ k k
      rw [hdiag]; congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hACP_eq : normACP2 A D = ∑ k : Fin N, ∫ y in D, cFun (fRot k) y ^ 2 := by
      have h1 := htr_rot (fun _ => 1)
      simp only [symMatFun_const, one_smul, Matrix.one_mul, Matrix.mul_one, one_pow, one_mul] at h1
      rw [← h1]; unfold normACP2 Matrix.trace Matrix.diag gramACP; simp [sq]
    have hF_eq : normfACP2 T hT A D = ∑ k : Fin N, fScal (hT.eigenvalues k) ^ 2 * ∫ y in D, cFun (fRot k) y ^ 2 := by
      rw [normfACP2_eq_trace T hT A hA D]; exact htr_rot fScal
    have hQ_eq' : (matQ T hT * gramACP A D * matQ T hT).trace =
        ∑ k : Fin N, qScal (hT.eigenvalues k) ^ 2 * ∫ y in D, cFun (fRot k) y ^ 2 := by
      rw [hQ_eq]; exact htr_rot qScal
    rw [hrot_eq, Finset.mul_sum, hACP_eq, hF_eq, hQ_eq',
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hrot_g k
    have hfac : fac * ((1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2) *
        ∫ p in S, cWt p.1 * cWt p.2 *
          (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) *
            starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      (1 + fScal (hT.eigenvalues k) ^ 2 + qScal (hT.eigenvalues k) ^ 2) *
        (fac * ∫ p in S, cWt p.1 * cWt p.2 *
          (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) *
            starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by ring
    rw [hfac, hk]; ring
  have hK_val : fac * (2 * (∫ p in S, ∫ s in Set.Ioo (-1 : ℝ) 1,
        ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef p k) *
         starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef p k)).re) / Real.pi) =
      2 * (Kmat T hT A * matQ T hT * gramC A).trace := by
    have hGU_entry : ∀ k l : Fin N,
        ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in B₁, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ)) =
        ((Uᵀ * gramC A * U) k l : ℂ) := fun k l => by
      have him : (∫ ξ in B₁, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))).im = 0 := by
        have hconj : starRingEnd ℂ (∫ ξ in B₁, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) =
            ∫ ξ in B₁, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ)) := by
          rw [← integral_conj, ← integral_indicator hB_meas, ← integral_indicator hB_meas]
          have hmp : MeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin m) => -ξ) volume volume :=
            Measure.measurePreserving_neg volume
          rw [← hmp.integral_comp (Homeomorph.neg _).measurableEmbedding]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          have hmem : (-ξ ∈ B₁) ↔ (ξ ∈ B₁) := by simp [B₁, Metric.mem_ball]
          by_cases hξ : ξ ∈ B₁
          · simp only [Set.indicator_of_mem hξ, Set.indicator_of_mem (hmem.mpr hξ)]
            have hA_neg : ∀ f, Ahat f (-ξ) = starRingEnd ℂ (Ahat f ξ) := fun f => by
              unfold Ahat fourierBar; rw [← integral_conj]
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              dsimp only; rw [map_mul, Complex.conj_ofReal, inner_neg_left]; push_cast
              rw [← Complex.exp_conj]; congr 2
              simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
            have hC_neg : cWt (-ξ) = cWt ξ := by unfold cWt; simp
            rw [map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, hC_neg,
              hA_neg (fRot k), hA_neg (fRot l), starRingEnd_self_apply]
          · simp [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (mt hmem.mp hξ)]
        have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
      apply Complex.ext
      · rw [Complex.ofReal_re]
        have hre_i : (((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in B₁, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))).re =
            ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ)).re := by
          rw [show ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * _ = _ from rfl, Complex.re_ofReal_mul]
          congr 1
          have hi_b : IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) B₁ volume :=
            (((Complex.continuous_ofReal.comp cWt_continuous).mul
              ((Ahat_continuous (hf_int k)).mul (Complex.continuous_conj.comp (Ahat_continuous (hf_int l))))).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
          rw [show (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))).re =
              ∫ ξ in B₁, ((cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))).re from
              (Complex.reCLM.integral_comp_comm hi_b).symm, ← integral_indicator hB_meas]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          by_cases hξ : ξ ∈ B₁
          · simp [Set.indicator_of_mem hξ, Complex.re_ofReal_mul]
          · have hge : 1 ≤ ‖ξ‖ := by rw [Metric.mem_ball, dist_zero_right, not_lt] at hξ; exact hξ
            simp [Set.indicator_of_notMem hξ, cWt_eq_zero_of_one_le hge]
        rw [hre_i]
        have hrot_g : ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ)).re =
            (Uᵀ * gramC A * U) k l := by
          have hci : ∀ i j : Fin N, Integrable (fun ξ => cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) volume :=
            fun i j => (cWt_continuous.mul (Complex.continuous_re.comp
              ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp (Ahat_continuous (hA j)))))).integrable_of_hasCompactSupport
              cWt_hasCompactSupport.mul_right
          have hpt : ∀ ξ, cWt ξ * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ)).re =
              ∑ i : Fin N, ∑ j : Fin N,
                U i k * U j l * (cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) := fun ξ => by
            rw [hAhat_rot k ξ, hAhat_rot l ξ, map_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, Complex.conj_ofReal,
              show (U i k : ℂ) * Ahat (A i) ξ * ((U j l : ℂ) * starRingEnd ℂ (Ahat (A j) ξ)) =
                ((U i k * U j l : ℝ) : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) by push_cast; ring,
              Complex.re_ofReal_mul]; ring
          simp_rw [hpt]
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hci i j).const_mul _,
            Finset.mul_sum]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, gramC, Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun i _ => (hci j i).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
        exact hrot_g
      · rw [Complex.im_ofReal_mul, him, mul_zero]; simp
    have hsw_K : ∫ p in S, ∫ s in Set.Ioo (-1 : ℝ) 1,
          ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef p k) *
           starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef p k)).re =
        ∫ s in Set.Ioo (-1 : ℝ) 1, ∫ p in S,
          cWt p.1 * cWt p.2 *
            ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
              starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
                (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re := by
      have heq_in : ∀ p, ∫ s in Set.Ioo (-1 : ℝ) 1,
          ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef p k) *
           starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef p k)).re =
          ∫ s in Set.Ioo (-1 : ℝ) 1,
            cWt p.1 * cWt p.2 *
              ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
                starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
                  (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re := fun p =>
        setIntegral_congr_fun measurableSet_Ioo fun s _ => by
          dsimp only [cCoef]
          set w : ℝ := Real.sqrt (cWt p.1) * Real.sqrt (cWt p.2)
          set S1 : ℂ := ∑ k, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))
          set S2 : ℂ := ∑ k, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
            (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))
          have h1 : ∑ k, (rScal s (hT.eigenvalues k) : ℂ) * ((w : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) =
              (w : ℂ) * S1 := by
            dsimp only [S1]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have h2 : ∑ k, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
                ((w : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) =
              (w : ℂ) * S2 := by
            dsimp only [S2]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [h1, h2, map_mul, Complex.conj_ofReal,
            show (w : ℂ) * S1 * ((w : ℂ) * starRingEnd ℂ S2) = ((w ^ 2 : ℝ) : ℂ) * (S1 * starRingEnd ℂ S2) by
              push_cast; ring,
            Complex.re_ofReal_mul, hsqrt_sq]
      simp_rw [heq_in]; exact MeasureTheory.integral_integral_swap hK_prod
    have hinner_s : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        fac * ∫ p in S, cWt p.1 * cWt p.2 *
          ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
            starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re =
        (matRes s T hT * gramC A * matRes s T hT * matQ T hT * gramC A).trace := fun s _ => by
      have hterm_int : ∀ k l : Fin N,
          fac * ∫ p in S, cWt p.1 * cWt p.2 *
            ((Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) *
              starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))).re =
          (Uᵀ * gramC A * U) k l * (Uᵀ * gramC A * U) l k := fun k l => by
        have h1 : ∀ c : Fin N → Fin N → ℝ, True := fun _ => trivial
        have hgi : ∀ a b : Fin N, Integrable (fun ξ =>
            (cWt ξ : ℂ) * (Ahat (fRot a) ξ * starRingEnd ℂ (Ahat (fRot b) ξ))) (volume.restrict B₁) :=
          fun a b => (((Complex.continuous_ofReal.comp cWt_continuous).mul
            ((Ahat_continuous (hf_int a)).mul (Complex.continuous_conj.comp (Ahat_continuous (hf_int b))))).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
        have hprod_c : ∫ p in S,
            ((cWt p.1 : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot l) p.1))) *
            ((cWt p.2 : ℂ) * (Ahat (fRot l) p.2 * starRingEnd ℂ (Ahat (fRot k) p.2))) =
            (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) *
            (∫ ζ in B₁, (cWt ζ : ℂ) * (Ahat (fRot l) ζ * starRingEnd ℂ (Ahat (fRot k) ζ))) := by
          change ∫ p, _ ∂((volume : Measure _).restrict S) = _
          rw [hvol_S]
          exact integral_prod_mul
            (f := fun ξ => (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ)))
            (g := fun ζ => (cWt ζ : ℂ) * (Ahat (fRot l) ζ * starRingEnd ℂ (Ahat (fRot k) ζ)))
        have hrew : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
              cWt p.1 * cWt p.2 * ((Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) *
                starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))).re) =
            fun p => (((cWt p.1 : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot l) p.1))) *
              ((cWt p.2 : ℂ) * (Ahat (fRot l) p.2 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re := by
          ext p; rw [map_mul, starRingEnd_self_apply]
          rw [show (cWt p.1 : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot l) p.1)) *
              ((cWt p.2 : ℂ) * (Ahat (fRot l) p.2 * starRingEnd ℂ (Ahat (fRot k) p.2))) =
            ((cWt p.1 * cWt p.2 : ℝ) : ℂ) *
              (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2) *
                (starRingEnd ℂ (Ahat (fRot l) p.1) * Ahat (fRot l) p.2)) by push_cast; ring,
            Complex.re_ofReal_mul]
        have hpi : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
              ((cWt p.1 : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot l) p.1))) *
              ((cWt p.2 : ℂ) * (Ahat (fRot l) p.2 * starRingEnd ℂ (Ahat (fRot k) p.2))))
            (volume.restrict S) := by
          rw [hvol_S]; exact (hgi k l).mul_prod (hgi l k)
        rw [hrew, show (∫ p in S, (((cWt p.1 : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot l) p.1))) *
              ((cWt p.2 : ℂ) * (Ahat (fRot l) p.2 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re) =
            (∫ p in S, ((cWt p.1 : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot l) p.1))) *
              ((cWt p.2 : ℂ) * (Ahat (fRot l) p.2 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re from
            Complex.reCLM.integral_comp_comm hpi, hprod_c]
        have hfac_c : fac * ((∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) *
              (∫ ζ in B₁, (cWt ζ : ℂ) * (Ahat (fRot l) ζ * starRingEnd ℂ (Ahat (fRot k) ζ)))).re =
            (((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) *
              (((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * (∫ ζ in B₁, (cWt ζ : ℂ) * (Ahat (fRot l) ζ * starRingEnd ℂ (Ahat (fRot k) ζ))))).re := by
          dsimp only [fac]
          have h1 : (((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) *
              (((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ζ in B₁, (cWt ζ : ℂ) * (Ahat (fRot l) ζ * starRingEnd ℂ (Ahat (fRot k) ζ))) =
            (((((2 * Real.pi) ^ m)⁻¹) ^ 2 : ℝ) : ℂ) *
              ((∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) *
               (∫ ζ in B₁, (cWt ζ : ℂ) * (Ahat (fRot l) ζ * starRingEnd ℂ (Ahat (fRot k) ζ)))) := by push_cast; ring
          rw [h1, Complex.re_ofReal_mul]
        rw [hfac_c]
        rw [show (((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (fRot k) ξ * starRingEnd ℂ (Ahat (fRot l) ξ))) *
              (((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ζ in B₁, (cWt ζ : ℂ) * (Ahat (fRot l) ζ * starRingEnd ℂ (Ahat (fRot k) ζ))) =
            ((Uᵀ * gramC A * U) k l : ℂ) * ((Uᵀ * gramC A * U) l k : ℂ) by
              have hkl := hGU_entry k l; have hlk := hGU_entry l k
              rw [hkl, hlk],
          ← Complex.ofReal_mul, Complex.ofReal_re]
      have hexp : ∫ p in S, cWt p.1 * cWt p.2 *
            ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
              starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
                (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re =
          ∑ k : Fin N, ∑ l : Fin N,
            (rScal s (hT.eigenvalues k) * rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) *
              ∫ p in S, cWt p.1 * cWt p.2 * ((Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) *
                starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))).re := by
        have hpt : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m), cWt p.1 * cWt p.2 *
              ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2))) *
                starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) *
                  (Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)))).re =
            ∑ k : Fin N, ∑ l : Fin N,
              (rScal s (hT.eigenvalues k) * rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) *
                (cWt p.1 * cWt p.2 * ((Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) *
                  starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))).re) := fun p => by
          rw [map_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          set z1 : ℂ := Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)
          set z2 : ℂ := starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))
          rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
            show (rScal s (hT.eigenvalues k) : ℂ) * z1 * ((rScal s (hT.eigenvalues l) : ℂ) * (qScal (hT.eigenvalues l) : ℂ) * z2) =
              ((rScal s (hT.eigenvalues k) * rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l) : ℝ) : ℂ) * (z1 * z2) by
                push_cast; ring, Complex.re_ofReal_mul]; ring
        simp_rw [hpt]
        have hkli : ∀ k l : Fin N, IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            (rScal s (hT.eigenvalues k) * rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) *
              (cWt p.1 * cWt p.2 * ((Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) *
                starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))).re)) S volume :=
          fun k l => (hint_S (hcont_c.mul (Complex.continuous_re.comp
            ((hcont_A k).mul (Complex.continuous_conj.comp (hcont_A l)))))).const_mul _
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hkli k l]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => hkli k l]
        exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      rw [hexp, Finset.mul_sum]
      -- Match with `tr(R_s G R_s q G) = tr(diag(r_s) G_U diag(r_s q) G_U)`.
      set GU := Uᵀ * gramC A * U
      have htr : (matRes s T hT * gramC A * matRes s T hT * matQ T hT * gramC A).trace =
          (Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * GU *
            Matrix.diagonal (fun l => rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) * GU).trace := by
        unfold matRes; rw [hQ_eq]; unfold symMatFun
        have hD : Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) *
            Matrix.diagonal (fun l => qScal (hT.eigenvalues l)) =
            Matrix.diagonal (fun l => rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) :=
          Matrix.diagonal_mul_diagonal _ _
        calc (U * Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * Uᵀ * gramC A *
              (U * Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * Uᵀ) *
              (U * Matrix.diagonal (fun l => qScal (hT.eigenvalues l)) * Uᵀ) * gramC A).trace
            = (U * (Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * GU *
                (Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * (Uᵀ * U) *
                  Matrix.diagonal (fun l => qScal (hT.eigenvalues l))) * Uᵀ * gramC A)).trace := by
                simp only [GU, Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * GU *
                Matrix.diagonal (fun l => rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) *
                (Uᵀ * gramC A * U)).trace := by
                rw [hU_orth, Matrix.mul_one, hD, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [htr]; unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show fac * ((rScal s (hT.eigenvalues k) * rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) *
          ∫ p in S, cWt p.1 * cWt p.2 * ((Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) *
            starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))).re) =
        (rScal s (hT.eigenvalues k) * rScal s (hT.eigenvalues l) * qScal (hT.eigenvalues l)) *
          (fac * ∫ p in S, cWt p.1 * cWt p.2 * ((Ahat (fRot k) p.1 * starRingEnd ℂ (Ahat (fRot k) p.2)) *
            starRingEnd ℂ (Ahat (fRot l) p.1 * starRingEnd ℂ (Ahat (fRot l) p.2))).re) by ring, hterm_int k l]
      simp only [Matrix.diagonal_apply, ite_mul, mul_ite, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hsw_K, show fac * (2 * (∫ s in Set.Ioo (-1 : ℝ) 1, _) / Real.pi) =
        2 * ((∫ s in Set.Ioo (-1 : ℝ) 1, fac * _) / Real.pi) by
          rw [integral_const_mul]; ring,
      setIntegral_congr_fun measurableSet_Ioo hinner_s]
    congr 1
    have hci : ∀ i j : Fin N, IntegrableOn (fun s => (matRes s T hT * gramC A * matRes s T hT) i j)
        (Set.Ioo (-1 : ℝ) 1) volume := fun i j =>
      (matRes_conj_entry_continuousOn T hT hspec (gramC A) i j).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    unfold Matrix.trace Matrix.diag
    have hRHS_eq : ∑ i : Fin N, ((Kmat T hT A * matQ T hT) * gramC A) i i =
        (∑ i : Fin N, ∑ l : Fin N, ∑ j : Fin N,
          (∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT) i j) *
            matQ T hT j l * gramC A l i) / Real.pi := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT) i j) / Real.pi) *
        matQ T hT j l * gramC A l i = _
      ring
    rw [hRHS_eq]; congr 1
    have h1 : ∀ i l j,
        (∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT) i j) *
          matQ T hT j l * gramC A l i =
        ∫ s in Set.Ioo (-1 : ℝ) 1,
          (matRes s T hT * gramC A * matRes s T hT) i j * matQ T hT j l * gramC A l i :=
      fun i l j => by rw [← integral_mul_const, ← integral_mul_const]
    simp_rw [h1]
    rw [show (∫ x in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin N, (matRes x T hT * gramC A * matRes x T hT * matQ T hT * gramC A) i i) =
        ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin N, ∑ l : Fin N, ∑ j : Fin N,
          (matRes x T hT * gramC A * matRes x T hT) i j * matQ T hT j l * gramC A l i from
      setIntegral_congr_fun measurableSet_Ioo fun s _ =>
        Finset.sum_congr rfl fun i _ => by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]]
    symm
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
      integrable_finsetSum _ fun j _ => ((hci i j).mul_const _).mul_const _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun l _ =>
      integrable_finsetSum _ fun j _ => ((hci i j).mul_const _).mul_const _]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (integral_finsetSum _ fun j _ => ((hci i j).mul_const _).mul_const _).symm
  have hH_val : fac * ∫ p in S, cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 =
      normPC2 m D - normPCQ2 m D := by
    have := normPC2_sub_normH0_eq hD hD_fin; linarith
  -- Exact expansion of `normE02 = ‖K A - q A C P‖²`!
  have hE0_eq : normE02 T hT A D =
      normKA2 T hT A - 2 * (Kmat T hT A * matQ T hT * gramC A).trace +
      (matQ T hT * gramACP A D * matQ T hT).trace := by
    set K := Kmat T hT A
    set Q := matQ T hT
    have hK_sym : Kᵀ = K := (Kmat_isSymm T hT A).eq
    have hQ_sym : Qᵀ = Q := by unfold Q matQ; rw [Matrix.transpose_smul]; congr 1; exact (symMatFun_isSymm _ hT).eq
    unfold normE02
    have hAi_D : ∀ j l, ∫ y in D, A j y * A l y = gram0 A j l := fun j l => by
      unfold gram0; simp only [Matrix.of_apply]
      rw [← integral_indicator hD]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ D
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, hsupp j y hy]
    have hAc_D : ∀ j l, ∫ y in D, A j y * cFun (A l) y = gramC A j l := fun j l => by
      unfold gramC; simp only [Matrix.of_apply]
      rw [← spatial_inner_cFun_eq (hA j) (hA2 j) (hA l), ← integral_indicator hD]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ D
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, hsupp j y hy]
    have hi_AA : ∀ j l, IntegrableOn (fun y => A j y * A l y) D volume :=
      fun j l => ((hA2 j).integrable_mul (hA2 l)).integrableOn
    have hi_AC : ∀ j l, IntegrableOn (fun y => A j y * cFun (A l) y) D volume :=
      fun j l => ((hA2 j).integrable_mul (cFun_memLp_two_and_plancherel (hA l)).1).integrableOn
    have hi_CC : ∀ j l, IntegrableOn (fun y => cFun (A j) y * cFun (A l) y) D volume :=
      fun j l => (((cFun_memLp_two_and_plancherel (hA j)).1).integrable_mul
        (cFun_memLp_two_and_plancherel (hA l)).1).integrableOn
    have hrow : ∀ i : Fin N, ∫ y in D,
        ((∑ j : Fin N, K i j * A j y) - (∑ l : Fin N, Q i l * cFun (A l) y)) ^ 2 =
        (∑ j, ∑ l, K i j * gram0 A j l * K l i) -
        2 * (∑ j, ∑ l, K i j * Q i l * gramC A j l) +
        (∑ j, ∑ l, Q i j * gramACP A D j l * Q l i) := fun i => by
      have h1 : IntegrableOn (fun y => ∑ j, ∑ l, K i j * K i l * (A j y * A l y)) D volume :=
        integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi_AA j l).const_mul _
      have h2 : IntegrableOn (fun y => ∑ j, ∑ l, K i j * Q i l * (A j y * cFun (A l) y)) D volume :=
        integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi_AC j l).const_mul _
      have h3 : IntegrableOn (fun y => ∑ j, ∑ l, Q i j * Q i l * (cFun (A j) y * cFun (A l) y)) D volume :=
        integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi_CC j l).const_mul _
      have hpt : ∀ y, ((∑ j, K i j * A j y) - (∑ l, Q i l * cFun (A l) y)) ^ 2 =
          ((∑ j, ∑ l, K i j * K i l * (A j y * A l y)) -
            2 * (∑ j, ∑ l, K i j * Q i l * (A j y * cFun (A l) y))) +
          (∑ j, ∑ l, Q i j * Q i l * (cFun (A j) y * cFun (A l) y)) := fun y => by
        rw [sub_sq]; congr 1
        · congr 1
          · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          · rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hpt]
      have ha1 := integral_add (h1.sub (h2.const_mul 2)) h3
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha1
      rw [ha1, integral_sub h1 (h2.const_mul 2), integral_const_mul]
      congr 1
      · congr 1
        · rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi_AA j l).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun l _ => (hi_AA j l).const_mul _]
          refine Finset.sum_congr rfl fun l _ => by
            rw [integral_const_mul, hAi_D j l, show K l i = K i l from congrFun (congrFun hK_sym i) l]; ring
        · congr 1
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi_AC j l).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun l _ => (hi_AC j l).const_mul _]
          refine Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, hAc_D j l]
      · rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi_CC j l).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun l _ => (hi_CC j l).const_mul _]
        refine Finset.sum_congr rfl fun l _ => by
          rw [integral_const_mul]
          have hqil : Q i l = Q l i := by
            have := congrFun (congrFun hQ_sym l) i
            rwa [Matrix.transpose_apply] at this
          rw [hqil]
          change Q i j * Q l i * gramACP A D j l = Q i j * gramACP A D j l * Q l i; ring
    rw [Finset.sum_congr rfl fun i _ => hrow i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      · unfold normKA2 Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · congr 1; unfold Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        have hKli : K l i = K i l := by have := congrFun (congrFun hK_sym i) l; rwa [Matrix.transpose_apply] at this
        have hGjl : gramC A l j = gramC A j l := by
          have := congrFun (congrFun (gramC_isSymm A).eq j) l; rwa [Matrix.transpose_apply] at this
        rw [hKli, hGjl]
    · unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hAC_split : normACP2 A D + normACQ2 A D = normAC2 A := by
    unfold normACP2 normACQ2 normAC2 Matrix.trace Matrix.diag
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (cFun_memLp_two_and_plancherel (hA i)).1.integrable_sq
    rw [integral_add_compl hD hi, (cFun_memLp_two_and_plancherel (hA i)).2]
    unfold gramC2; simp only [Matrix.of_apply]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [mul_add, mul_sub, mul_add,
    show fac * ∫ a in S, (2 * ∫ s in Set.Ioo (-1 : ℝ) 1,
          ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef a k) *
           starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef a k)).re) / Real.pi =
      fac * (2 * (∫ a in S, ∫ s in Set.Ioo (-1 : ℝ) 1,
          ((∑ k : Fin N, (rScal s (hT.eigenvalues k) : ℂ) * cCoef a k) *
           starRingEnd ℂ (∑ k : Fin N, (rScal s (hT.eigenvalues k) * qScal (hT.eigenvalues k) : ℂ) * cCoef a k)).re) / Real.pi) by
        rw [integral_div, integral_const_mul],
    hK_val, hH_val, hM_val] at hmul
  have hrew_v : fac * (2 * ∫ a in S, cWt a.1 * cWt a.2 * ‖vKer T hT A D a.1 a.2‖ ^ 2) =
      2 * fac * ∫ a in S, cWt a.1 * cWt a.2 * ‖vKer T hT A D a.1 a.2‖ ^ 2 := by ring
  rw [hrew_v] at hmul
  dsimp only [fac] at hmul ⊢
  rw [hE0_eq, ← hAC_split]
  linarith [hmul]


/-! ### 6. Compact operator `T_D = P L P` on `L²(D, ℝ)` and Section Inequality (`prop:section`) -/

section SectionIneq

/-- Real-valued symmetric low-frequency reproducing kernel
`lKer m y z = (2π)^{-m} ∫_{B₁} cos(⟨ξ, y - z⟩) dξ`. -/
noncomputable def lKer (m : ℕ) (y z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
    Real.cos (inner ℝ ξ (y - z))

theorem lKer_symm (m : ℕ) (y z : EuclideanSpace ℝ (Fin m)) : lKer m y z = lKer m z y := by
  unfold lKer; congr 1
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ _ => ?_
  rw [show z - y = -(y - z) by abel, inner_neg_right, Real.cos_neg]

theorem lKer_abs_le (m : ℕ) (y z : EuclideanSpace ℝ (Fin m)) :
    |lKer m y z| ≤ ((2 * Real.pi) ^ m)⁻¹ * unitBallVolume m := by
  unfold lKer
  rw [abs_mul, abs_of_nonneg (by positivity [Real.pi_pos])]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
  calc |∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, Real.cos (inner ℝ ξ (y - z))|
      ≤ ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, |Real.cos (inner ℝ ξ (y - z))| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))
            (fun ξ => Real.cos (inner ℝ ξ (y - z)))
    _ ≤ ∫ _ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 : ℝ) :=
        setIntegral_mono_on
          (((Real.continuous_cos.comp (continuous_id.inner continuous_const)).abs.continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall)
          (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))
          Metric.isOpen_ball.measurableSet fun _ _ => Real.abs_cos_le_one _
    _ = unitBallVolume m := by simp [unitBallVolume, Measure.real_def]

theorem lKer_continuous (m : ℕ) : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
    lKer m p.1 p.2) := by
  unfold lKer
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun p => (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))
    (Eventually.of_forall fun ξ =>
      Real.continuous_cos.comp (continuous_const.inner (continuous_fst.sub continuous_snd))))

/-- Every continuous kernel `K` on `ℝ^m × ℝ^m` bounded by `M` defines a bounded operator
`kernOp D K : L²(D, ℝ) →L[ℝ] L²(D, ℝ)` with `‖kernOp D K‖ ≤ M * |D|`. -/
noncomputable def kernOp {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_fin : volume D < ⊤) (K : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hK_cont : Continuous K) (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y z, |K (y, z)| ≤ M) :
    Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D) := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  let f (u : Lp ℝ 2 μD) (y : EuclideanSpace ℝ (Fin m)) : ℝ := ∫ z, K (y, z) * u z ∂μD
  have hmem : ∀ u : Lp ℝ 2 μD, MemLp (f u) 2 μD := fun u => by
    have hu1 : Integrable (fun z => u z) μD := (Lp.memLp u).integrable one_le_two
    have hsm : StronglyMeasurable (f u) := by
      have hsm_k : StronglyMeasurable (Function.uncurry fun y z =>
          K (y, z) * (Lp.aestronglyMeasurable u).mk u z) :=
        hK_cont.stronglyMeasurable.mul
          ((Lp.aestronglyMeasurable u).stronglyMeasurable_mk.comp_snd)
      have hsm_int : StronglyMeasurable (fun y =>
          ∫ z, K (y, z) * (Lp.aestronglyMeasurable u).mk u z ∂μD) :=
        hsm_k.integral_prod_right
      have hfu_eq : f u = fun y => ∫ z, K (y, z) * (Lp.aestronglyMeasurable u).mk u z ∂μD :=
        funext fun y => integral_congr_ae ((Lp.aestronglyMeasurable u).ae_eq_mk.mono fun z hz => by
          dsimp only; rw [hz])
      exact hfu_eq ▸ hsm_int
    refine MemLp.of_bound hsm.aestronglyMeasurable (M * ∫ z, ‖u z‖ ∂μD) ?_
    refine Eventually.of_forall fun y => ?_
    calc ‖∫ z, K (y, z) * u z ∂μD‖
        ≤ ∫ z, ‖K (y, z) * u z‖ ∂μD := norm_integral_le_integral_norm _
      _ ≤ ∫ z, M * ‖u z‖ ∂μD :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hu1.norm.const_mul M)
            (Eventually.of_forall fun z => by
              change ‖K (y, z) * u z‖ ≤ M * ‖u z‖
              rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hK_bd y z) (norm_nonneg _))
      _ = M * ∫ z, ‖u z‖ ∂μD := integral_const_mul _ _
  have hnorm_le : ∀ u : Lp ℝ 2 μD, ‖(hmem u).toLp (f u)‖ ≤ M * (volume D).toReal * ‖u‖ := fun u => by
    have hcs : ∫ z, ‖u z‖ ∂μD ≤ Real.sqrt (volume D).toReal * ‖u‖ := by
      have h1 : ∫ z, (1 : ℝ) * ‖u z‖ ∂μD ≤
          (∫ z, (1 : ℝ) ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) *
          (∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) :=
        MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
          (Real.HolderConjugate.two_two)
          (Eventually.of_forall fun _ => zero_le_one)
          (Eventually.of_forall fun _ => norm_nonneg _)
          (memLp_const (1 : ℝ)) (by simpa [ENNReal.ofReal_ofNat] using (Lp.memLp u).norm)
      simp only [one_mul, Real.one_rpow, integral_const, Measure.real_def, smul_eq_mul, mul_one,
        ← Real.sqrt_eq_rpow] at h1
      have h2 : Real.sqrt (∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD) = ‖u‖ := by
        have := lp_norm_rpow_two u
        try simp only [ENNReal.toReal_ofNat] at this
        rw [← this, Real.rpow_two, Real.sqrt_sq (norm_nonneg u)]
      rw [h2] at h1; simpa [μD, Measure.restrict_apply_univ] using h1
    have hpt : ∀ y, |f u y| ≤ M * (Real.sqrt (volume D).toReal * ‖u‖) := fun y => by
      have hu1 : Integrable (fun z => u z) μD := (Lp.memLp u).integrable one_le_two
      calc |f u y| ≤ ∫ z, ‖K (y, z) * u z‖ ∂μD := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μD) (fun z => K (y, z) * u z)
        _ ≤ ∫ z, M * ‖u z‖ ∂μD :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hu1.norm.const_mul M)
              (Eventually.of_forall fun z => by
                dsimp only
                rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hK_bd y z) (norm_nonneg _))
        _ = M * ∫ z, ‖u z‖ ∂μD := integral_const_mul _ _
        _ ≤ M * (Real.sqrt (volume D).toReal * ‖u‖) := mul_le_mul_of_nonneg_left hcs hM
    have hsq : ‖(hmem u).toLp (f u)‖ ^ 2 ≤ (M * (volume D).toReal * ‖u‖) ^ 2 := by
      have h1 := lp_norm_rpow_two
        ((hmem u).toLp (f u))
      try simp only [ENNReal.toReal_ofNat] at h1
      rw [show ‖(hmem u).toLp (f u)‖ ^ 2 = ∫ y, ‖f u y‖ ^ (2 : ℝ) ∂μD by
        rw [← Real.rpow_two, h1]; exact integral_congr_ae ((hmem u).coeFn_toLp.mono fun y hy => by
          dsimp only; rw [hy])]
      calc ∫ y, ‖f u y‖ ^ (2 : ℝ) ∂μD
          ≤ ∫ _y, (M * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2 ∂μD :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
              (integrable_const _) (Eventually.of_forall fun y => by
                dsimp only
                rw [Real.rpow_two, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hpt y) 2)
        _ = (volume D).toReal * (M * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2 := by
            simp [μD, Measure.real_def, Measure.restrict_apply_univ]
        _ = (M * (volume D).toReal * ‖u‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    nlinarith [norm_nonneg ((hmem u).toLp (f u)),
      mul_nonneg (mul_nonneg hM (ENNReal.toReal_nonneg (a := volume D))) (norm_nonneg u)]
  let L : Lp ℝ 2 μD →ₗ[ℝ] Lp ℝ 2 μD :=
    { toFun := fun u => (hmem u).toLp (f u)
      map_add' := fun u v => by
        refine Lp.ext ?_
        filter_upwards [(hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp (f u)) ((hmem v).toLp (f v)),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp] with y hy hadd hu hv
        rw [hy, hadd, Pi.add_apply, hu, hv]
        have hi : ∀ w : Lp ℝ 2 μD, Integrable (fun z => K (y, z) * w z) μD := fun w =>
          ((Lp.memLp w).integrable one_le_two).norm.const_mul M |>.mono'
            ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable w))
            (Eventually.of_forall fun z => by
              change ‖K (y, z) * w z‖ ≤ M * ‖w z‖
              rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hK_bd y z) (norm_nonneg _))
        rw [show f (u + v) y = ∫ z, K (y, z) * u z + K (y, z) * v z ∂μD from
          integral_congr_ae ((Lp.coeFn_add u v).mono fun z hz => by
            change K (y, z) * (u + v) z = K (y, z) * u z + K (y, z) * v z
            rw [hz, Pi.add_apply, mul_add]),
          integral_add (hi u) (hi v)]
      map_smul' := fun c u => by
        rw [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(hmem (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp (f u)), (hmem u).coeFn_toLp] with y hy hsm hu
        rw [hy, hsm, Pi.smul_apply, hu, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c u).mono fun z hz => by
          change K (y, z) * (c • u) z = c * (K (y, z) * u z)
          rw [hz, Pi.smul_apply, smul_eq_mul]; ring) }
  exact L.mkContinuous (M * (volume D).toReal) hnorm_le

/-- Pointwise a.e. formula for `kernOp`. -/
theorem kernOp_coeFn {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_fin : volume D < ⊤) (K : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hK_cont : Continuous K) (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y z, |K (y, z)| ≤ M)
    (u : Lp ℝ 2 (volume.restrict D)) :
    (kernOp hD_fin K hK_cont M hM hK_bd u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[volume.restrict D]
      fun y => ∫ z, K (y, z) * u z ∂(volume.restrict D) := by
  unfold kernOp
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Elementary rank-1 operator `u ↦ ⟪φ, u⟫_ℝ • φ` on any real Hilbert space is compact. -/
private theorem isCompactOperator_rankOne {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H) :
    IsCompactOperator ((innerSL ℝ φ).smulRight φ : H →L[ℝ] H) := by
  refine ⟨(fun t : ℝ => t • φ) '' Set.Icc (-‖φ‖) ‖φ‖,
    isCompact_Icc.image (continuous_id.smul continuous_const), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : H) zero_lt_one] with u hu
  refine ⟨⟪φ, u⟫_ℝ, abs_le.mp ?_, rfl⟩
  calc |⟪φ, u⟫_ℝ| ≤ ‖φ‖ * ‖u‖ := abs_real_inner_le_norm φ u
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Metric.mem_ball] using hu)) (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _

set_option maxHeartbeats 400000 in
/-- For any bounded measurable `S ⊆ D`, `PS ∘ lKerOp ∘ PS` is compact on `L²(D, ℝ)`, via a finite
disjoint measurable partition of `B₁` approximating `cos(⟨ξ, y - z⟩)` uniformly on `S × S`. -/
private theorem isCompactOperator_lKerOp {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    IsCompactOperator (kernOp hD_fin (fun p => lKer m p.1 p.2) (lKer_continuous m)
      (((2 * Real.pi) ^ m)⁻¹ * unitBallVolume m)
      (by unfold unitBallVolume; exact mul_nonneg (by positivity [Real.pi_pos]) ENNReal.toReal_nonneg)
      (lKer_abs_le m)) := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  set M₀ : ℝ := ((2 * Real.pi) ^ m)⁻¹ * unitBallVolume m
  have hM₀ : 0 ≤ M₀ := by unfold M₀ unitBallVolume; exact mul_nonneg (by positivity [Real.pi_pos]) ENNReal.toReal_nonneg
  set T := kernOp hD_fin (fun p => lKer m p.1 p.2) (lKer_continuous m) M₀ hM₀ (lKer_abs_le m)
  -- Helper: `PS` multiplication by indicator of `S = D ∩ ball 0 R`.
  let mkPS (R : ℝ) : Lp ℝ 2 μD →L[ℝ] Lp ℝ 2 μD :=
    let S := D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
    let hS_m : MeasurableSet S := hD.inter Metric.isOpen_ball.measurableSet
    LinearMap.mkContinuous
      { toFun := fun u => ((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp (S.indicator u)
        map_add' := fun u v => Lp.ext (by
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).indicator hS_m.nullMeasurableSet),
            Lp.coeFn_add (((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp _) (((Lp.memLp v).indicator hS_m.nullMeasurableSet).toLp _),
            MemLp.coeFn_toLp ((Lp.memLp u).indicator hS_m.nullMeasurableSet),
            MemLp.coeFn_toLp ((Lp.memLp v).indicator hS_m.nullMeasurableSet),
            Lp.coeFn_add u v] with y hy hadd hu hv huv
          rw [hy, hadd, Pi.add_apply, hu, hv]
          by_cases hS : y ∈ S
          · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS, Set.indicator_of_mem hS, huv, Pi.add_apply]
          · simp [Set.indicator_of_notMem hS])
        map_smul' := fun c u => Lp.ext (by
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • u)).indicator hS_m.nullMeasurableSet),
            Lp.coeFn_smul c (((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp _),
            MemLp.coeFn_toLp ((Lp.memLp u).indicator hS_m.nullMeasurableSet),
            Lp.coeFn_smul c u] with y hy hsm hu hcu
          simp only [RingHom.id_apply] at hsm ⊢
          rw [hy, hsm, Pi.smul_apply, hu, smul_eq_mul]
          by_cases hS : y ∈ S
          · simp [Set.indicator_of_mem hS, hcu]
          · simp [Set.indicator_of_notMem hS]) }
      1 fun u => by
        rw [one_mul]
        have h1 := lp_norm_rpow_two
          (((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp (S.indicator u))
        have h2 := lp_norm_rpow_two u
        have hle : ∫ y, ‖S.indicator u y‖ ^ (2 : ℝ) ∂μD ≤ ∫ y, ‖u y‖ ^ (2 : ℝ) ∂μD :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
            ((Lp.memLp u).integrable_norm_rpow two_ne_zero (by norm_num))
            (Eventually.of_forall fun y => by by_cases hS : y ∈ S <;> simp [Set.indicator, hS, sq_nonneg])
        have hn1 : ‖(((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp (S.indicator u))‖ ^ (2 : ℝ) =
            ∫ y, ‖S.indicator u y‖ ^ (2 : ℝ) ∂μD := by
          rw [h1]; exact integral_congr_ae ((MemLp.coeFn_toLp _).mono fun y hy => by dsimp only; rw [hy])
        rw [← hn1, ← h2] at hle
        rw [Real.rpow_two, Real.rpow_two] at hle
        change ‖(((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp (S.indicator u))‖ ≤ ‖u‖
        nlinarith [norm_nonneg (((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp (S.indicator u)), norm_nonneg u]
  -- Helper: `kernOp` has Hilbert–Schmidt bound `‖kernOp‖` when `K` is bounded by `ε` on `S × S`.
  have hdiff_le : ∀ (K₁ K₂ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ)
      (h1c : Continuous K₁) (h2c : Continuous K₂) (M1 M2 : ℝ) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
      (h1b : ∀ y z, |K₁ (y, z)| ≤ M1) (h2b : ∀ y z, |K₂ (y, z)| ≤ M2)
      (R ε : ℝ) (hε : 0 ≤ ε)
      (hclose : ∀ y ∈ D ∩ Metric.ball 0 R, ∀ z ∈ D ∩ Metric.ball 0 R, |K₁ (y, z) - K₂ (y, z)| ≤ ε),
      ‖(mkPS R).comp ((kernOp hD_fin K₁ h1c M1 hM1 h1b - kernOp hD_fin K₂ h2c M2 hM2 h2b).comp (mkPS R))‖ ≤
        ε * (volume D).toReal := fun K₁ K₂ h1c h2c M1 M2 hM1 hM2 h1b h2b R ε hε hclose => by
    let S := D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
    let hS_m : MeasurableSet S := hD.inter Metric.isOpen_ball.measurableSet
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [ENNReal.toReal_nonneg (a := volume D)]) fun u => ?_
    have hcs : ∫ z, ‖u z‖ ∂μD ≤ Real.sqrt (volume D).toReal * ‖u‖ := by
      have h1 : ∫ z, (1 : ℝ) * ‖u z‖ ∂μD ≤
          (∫ z, (1 : ℝ) ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) * (∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) :=
        MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
          (memLp_const (1 : ℝ)) (by simpa [ENNReal.ofReal_ofNat] using (Lp.memLp u).norm)
      simp only [one_mul, Real.one_rpow, integral_const, Measure.real_def, smul_eq_mul, mul_one,
        ← Real.sqrt_eq_rpow] at h1
      have h2 : Real.sqrt (∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD) = ‖u‖ := by
        have := lp_norm_rpow_two u
        try simp only [ENNReal.toReal_ofNat] at this
        rw [← this, Real.rpow_two, Real.sqrt_sq (norm_nonneg u)]
      rw [h2] at h1; simpa [μD, Measure.restrict_apply_univ] using h1
    set v := (mkPS R) ((kernOp hD_fin K₁ h1c M1 hM1 h1b - kernOp hD_fin K₂ h2c M2 hM2 h2b) ((mkPS R) u))
    have hv_pt : ∀ᵐ y ∂μD, |v y| ≤ ε * (Real.sqrt (volume D).toReal * ‖u‖) := by
      have hae_v := MemLp.coeFn_toLp ((Lp.memLp ((kernOp hD_fin K₁ h1c M1 hM1 h1b -
        kernOp hD_fin K₂ h2c M2 hM2 h2b) ((mkPS R) u))).indicator hS_m.nullMeasurableSet)
      have hae_sub := Lp.coeFn_sub (kernOp hD_fin K₁ h1c M1 hM1 h1b ((mkPS R) u))
        (kernOp hD_fin K₂ h2c M2 hM2 h2b ((mkPS R) u))
      have hae1 := kernOp_coeFn hD_fin K₁ h1c M1 hM1 h1b ((mkPS R) u)
      have hae2 := kernOp_coeFn hD_fin K₂ h2c M2 hM2 h2b ((mkPS R) u)
      filter_upwards [hae_v, hae_sub, hae1, hae2] with y hyv hsub h1y h2y
      have : v y = S.indicator (fun y => (kernOp hD_fin K₁ h1c M1 hM1 h1b ((mkPS R) u) -
          kernOp hD_fin K₂ h2c M2 hM2 h2b ((mkPS R) u)) y) y := hyv
      rw [this]
      by_cases hy : y ∈ S
      · simp only [Set.indicator_of_mem hy]
        have hK1_i : Integrable (fun z => K₁ (y, z) * ((mkPS R) u) z) μD :=
          ((Lp.memLp ((mkPS R) u)).integrable one_le_two).norm.const_mul M1 |>.mono'
            ((h1c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _))
            (Eventually.of_forall fun z => by
              rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (h1b y z) (norm_nonneg _))
        have hK2_i : Integrable (fun z => K₂ (y, z) * ((mkPS R) u) z) μD :=
          ((Lp.memLp ((mkPS R) u)).integrable one_le_two).norm.const_mul M2 |>.mono'
            ((h2c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _))
            (Eventually.of_forall fun z => by
              rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (h2b y z) (norm_nonneg _))
        -- Evaluate via `kernOp` definition (use `rfl`-level simp on `coeFn_toLp`).
        have hdiff_val : (kernOp hD_fin K₁ h1c M1 hM1 h1b ((mkPS R) u) -
            kernOp hD_fin K₂ h2c M2 hM2 h2b ((mkPS R) u)) y =
            ∫ z, (K₁ (y, z) - K₂ (y, z)) * ((mkPS R) u) z ∂μD := by
          have : (fun z => K₁ (y, z) * ((mkPS R) u) z - K₂ (y, z) * ((mkPS R) u) z) =
              fun z => (K₁ (y, z) - K₂ (y, z)) * ((mkPS R) u) z := funext fun _ => by ring
          rw [← this, integral_sub hK1_i hK2_i]
          rw [hsub, Pi.sub_apply, h1y, h2y]
        rw [hdiff_val]
        calc |∫ z, (K₁ (y, z) - K₂ (y, z)) * ((mkPS R) u) z ∂μD|
            ≤ ∫ z, ‖(K₁ (y, z) - K₂ (y, z)) * ((mkPS R) u) z‖ ∂μD := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm (μ := μD) _
          _ ≤ ∫ z, ε * ‖u z‖ ∂μD := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (((Lp.memLp u).integrable one_le_two).norm.const_mul ε) ?_
              filter_upwards [MemLp.coeFn_toLp ((Lp.memLp u).indicator hS_m.nullMeasurableSet)] with z hz
              change ‖(K₁ (y, z) - K₂ (y, z)) * (((Lp.memLp u).indicator hS_m.nullMeasurableSet).toLp (S.indicator u) z)‖ ≤ _
              rw [hz]
              by_cases hzS : z ∈ S
              · rw [Set.indicator_of_mem hzS, norm_mul, Real.norm_eq_abs (K₁ (y, z) - K₂ (y, z))]
                exact mul_le_mul_of_nonneg_right (hclose y hy z hzS) (norm_nonneg _)
              · simp only [Set.indicator_of_notMem hzS, mul_zero, norm_zero]
                exact mul_nonneg hε (norm_nonneg _)
          _ = ε * ∫ z, ‖u z‖ ∂μD := integral_const_mul _ _
          _ ≤ ε * (Real.sqrt (volume D).toReal * ‖u‖) := mul_le_mul_of_nonneg_left hcs hε
      · simp only [Set.indicator_of_notMem hy, abs_zero]
        exact mul_nonneg hε (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hsq : ‖v‖ ^ 2 ≤ (ε * (volume D).toReal * ‖u‖) ^ 2 := by
      have h1 := lp_norm_rpow_two v
      rw [← Real.rpow_two ‖v‖, h1]
      calc ∫ y, ‖v y‖ ^ (2 : ℝ) ∂μD
          ≤ ∫ _y, (ε * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2 ∂μD :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) (integrable_const _)
              (hv_pt.mono fun y hy => by
                dsimp only; rw [Real.rpow_two, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
        _ = (volume D).toReal * (ε * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2 := by
            simp [μD, Measure.real_def]
        _ = (ε * (volume D).toReal * ‖u‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    change ‖v‖ ≤ _
    nlinarith [norm_nonneg v,
      mul_nonneg (mul_nonneg hε (ENNReal.toReal_nonneg (a := volume D))) (norm_nonneg u)]
  -- Helper: given `R > 0` and `δ > 0`, build a compact finite-rank operator `A` approximating `PS R ∘ T ∘ PS R`.
  have happrox_PS : ∀ (R δ : ℝ), 0 < R → 0 < δ →
      ∃ A : Lp ℝ 2 μD →L[ℝ] Lp ℝ 2 μD,
        IsCompactOperator A ∧
        ‖(mkPS R).comp (T.comp (mkPS R)) - A‖ ≤ M₀ * (δ * R) * (volume D).toReal := by
    intro R δ hR hδ
    have hcov := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 |>.elim_finite_subcover
      (fun x : EuclideanSpace ℝ (Fin m) => Metric.ball x (δ / 2))
      (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith)⟩)
    obtain ⟨t, ht_cov⟩ := hcov
    let k := t.card
    let e : Fin k ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let ξc (i : Fin k) : EuclideanSpace ℝ (Fin m) := (e i).1
    let U (i : Fin k) : Set (EuclideanSpace ℝ (Fin m)) :=
      (B₁ ∩ Metric.ball (ξc i) (δ / 2)) \ ⋃ (j : Fin k) (_ : j < i), Metric.ball (ξc j) (δ / 2)
    have hU_m : ∀ i : Fin k, MeasurableSet (U i) := fun i =>
      (Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet).diff
        (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet)
    have hU_sub : ∀ i : Fin k, U i ⊆ B₁ := fun i _ h => h.1.1
    have hU_disj : Pairwise fun i j : Fin k => Disjoint (U i) (U j) := by
      intro i j hij
      rw [Set.disjoint_left]; intro ξ hξi hξj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hξj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hξi.1.2⟩)
      · exact hξi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hξj.1.2⟩)
    have hU_union : ⋃ i : Fin k, U i = B₁ := by
      ext ξ; constructor
      · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact h.1.1
      · intro hξ
        have hex : ∃ i : Fin k, ξ ∈ Metric.ball (ξc i) (δ / 2) := by
          have hm := ht_cov (Metric.ball_subset_closedBall hξ)
          obtain ⟨x, hx_t, hx_b⟩ := Set.mem_iUnion₂.mp hm
          exact ⟨e.symm ⟨x, hx_t⟩, by simpa [ξc] using hx_b⟩
        classical
        let i0 := Nat.find (show ∃ n : ℕ, ∃ h : n < k, ξ ∈ Metric.ball (ξc ⟨n, h⟩) (δ / 2) by
          obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩)
        have hi0 := Nat.find_spec (show ∃ n : ℕ, ∃ h : n < k, ξ ∈ Metric.ball (ξc ⟨n, h⟩) (δ / 2) by
          obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩)
        refine Set.mem_iUnion.mpr ⟨⟨i0, hi0.1⟩, ⟨hξ, hi0.2⟩, ?_⟩
        intro hmem; obtain ⟨j, hj_lt, hj_b⟩ := Set.mem_iUnion₂.mp hmem
        exact Nat.find_min (show ∃ n : ℕ, ∃ h : n < k, ξ ∈ Metric.ball (ξc ⟨n, h⟩) (δ / 2) by
          obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩) hj_lt ⟨j.2, hj_b⟩
    let w (i : Fin k) : ℝ := ((2 * Real.pi) ^ m)⁻¹ * (volume (U i)).toReal
    have hw_nn : ∀ i : Fin k, 0 ≤ w i := fun i =>
      mul_nonneg (by positivity [Real.pi_pos]) (ENNReal.toReal_nonneg (a := volume (U i)))
    have hw_sum : ∑ i : Fin k, w i = M₀ := by
      unfold w M₀ unitBallVolume; rw [← Finset.mul_sum]; congr 1
      have hfin_U : ∀ i : Fin k, volume (U i) < ⊤ := fun i =>
        lt_of_le_of_lt (measure_mono (hU_sub i)) measure_ball_lt_top
      have heq := measure_iUnion (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) hU_disj hU_m
      rw [hU_union, tsum_fintype] at heq
      rw [heq, ENNReal.toReal_sum fun i _ => (hfin_U i).ne]
    let Ka (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
      ∑ i : Fin k, w i * (Real.cos (inner ℝ (ξc i) p.1) * Real.cos (inner ℝ (ξc i) p.2) +
        Real.sin (inner ℝ (ξc i) p.1) * Real.sin (inner ℝ (ξc i) p.2))
    have hKa_eq : ∀ y z, Ka (y, z) = ∑ i : Fin k, w i * Real.cos (inner ℝ (ξc i) (y - z)) :=
      fun y z => Finset.sum_congr rfl fun i _ => by
        rw [inner_sub_right, Real.cos_sub]
    have hKa_cont : Continuous Ka :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        (((Real.continuous_cos.comp (continuous_const.inner continuous_fst)).mul
          (Real.continuous_cos.comp (continuous_const.inner continuous_snd))).add
        ((Real.continuous_sin.comp (continuous_const.inner continuous_fst)).mul
          (Real.continuous_sin.comp (continuous_const.inner continuous_snd))))
    have hKa_bd : ∀ y z, |Ka (y, z)| ≤ M₀ := fun y z => by
      rw [hKa_eq]
      calc |∑ i : Fin k, w i * Real.cos (inner ℝ (ξc i) (y - z))|
          ≤ ∑ i : Fin k, |w i * Real.cos (inner ℝ (ξc i) (y - z))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, w i := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hw_nn i)]
            exact mul_le_of_le_one_right (hw_nn i) (Real.abs_cos_le_one _)
        _ = M₀ := hw_sum
    let A := (mkPS R).comp ((kernOp hD_fin Ka hKa_cont M₀ hM₀ hKa_bd).comp (mkPS R))
    -- Express `A` as a finite sum of rank-1 operators `u ↦ ⟪φ_i, u⟫ • φ_i + ⟪ψ_i, u⟫ • ψ_i`.
    let S := D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
    let hS_m : MeasurableSet S := hD.inter Metric.isOpen_ball.measurableSet
    let mkPhi (i : Fin k) : Lp ℝ 2 μD :=
      (MemLp.of_bound
        (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.inner continuous_id))).stronglyMeasurable).indicator hS_m).aestronglyMeasurable
        (Real.sqrt (w i)) (Eventually.of_forall fun y => by
          change ‖S.indicator (fun y => Real.sqrt (w i) * Real.cos (inner ℝ (ξc i) y)) y‖ ≤ Real.sqrt (w i)
          by_cases hy : y ∈ S
          · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
          · simp [Set.indicator_of_notMem hy, Real.sqrt_nonneg])).toLp _
    let mkPsi (i : Fin k) : Lp ℝ 2 μD :=
      (MemLp.of_bound
        (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.inner continuous_id))).stronglyMeasurable).indicator hS_m).aestronglyMeasurable
        (Real.sqrt (w i)) (Eventually.of_forall fun y => by
          change ‖S.indicator (fun y => Real.sqrt (w i) * Real.sin (inner ℝ (ξc i) y)) y‖ ≤ Real.sqrt (w i)
          by_cases hy : y ∈ S
          · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
          · simp [Set.indicator_of_notMem hy, Real.sqrt_nonneg])).toLp _
    let A_rank : Lp ℝ 2 μD →L[ℝ] Lp ℝ 2 μD :=
      ∑ i : Fin k, ((innerSL ℝ (mkPhi i)).smulRight (mkPhi i) +
        (innerSL ℝ (mkPsi i)).smulRight (mkPsi i))
    have hA_eq : A = A_rank := by
      ext1 u; refine Lp.ext ?_
      -- Compare `A u` and `A_rank u` a.e. on `μD`.
      have hAr_coe : (A_rank u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[μD]
          fun y => ∑ i : Fin k, (⟪mkPhi i, u⟫_ℝ * mkPhi i y + ⟪mkPsi i, u⟫_ℝ * mkPsi i y) := by
        have hsum_ae : ∀ (s : Finset (Fin k)),
            ((∑ i ∈ s, ((innerSL ℝ (mkPhi i)).smulRight (mkPhi i) +
              (innerSL ℝ (mkPsi i)).smulRight (mkPsi i))) u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[μD]
            fun y => ∑ i ∈ s, (⟪mkPhi i, u⟫_ℝ * mkPhi i y + ⟪mkPsi i, u⟫_ℝ * mkPsi i y) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 2 μD] with y hy
            simpa [Pi.zero_apply] using hy
          | @insert a t ha ih =>
            simp only [Finset.sum_insert ha, ContinuousLinearMap.add_apply]
            filter_upwards [Lp.coeFn_add (((innerSL ℝ (mkPhi a)).smulRight (mkPhi a) u) +
                ((innerSL ℝ (mkPsi a)).smulRight (mkPsi a) u))
                ((∑ i ∈ t, ((innerSL ℝ (mkPhi i)).smulRight (mkPhi i) +
                  (innerSL ℝ (mkPsi i)).smulRight (mkPsi i))) u),
              Lp.coeFn_add ((innerSL ℝ (mkPhi a)).smulRight (mkPhi a) u)
                ((innerSL ℝ (mkPsi a)).smulRight (mkPsi a) u),
              Lp.coeFn_smul ⟪mkPhi a, u⟫_ℝ (mkPhi a),
              Lp.coeFn_smul ⟪mkPsi a, u⟫_ℝ (mkPsi a), ih] with y h1 h2 hs1 hs2 ht
            change (((innerSL ℝ (mkPhi a)).smulRight (mkPhi a) u +
              (innerSL ℝ (mkPsi a)).smulRight (mkPsi a) u) + _) y = _
            rw [h1, Pi.add_apply, h2, Pi.add_apply, ht]
            change ((⟪mkPhi a, u⟫_ℝ • mkPhi a) y + (⟪mkPsi a, u⟫_ℝ • mkPsi a) y) + _ = _
            rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact hsum_ae Finset.univ
      have hmk_ae : ∀ i : Fin k,
          (mkPhi i : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[μD]
            S.indicator (fun y => Real.sqrt (w i) * Real.cos (inner ℝ (ξc i) y)) :=
        fun _ => MemLp.coeFn_toLp _
      have hmk_ae2 : ∀ i : Fin k,
          (mkPsi i : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[μD]
            S.indicator (fun y => Real.sqrt (w i) * Real.sin (inner ℝ (ξc i) y)) :=
        fun _ => MemLp.coeFn_toLp _
      have hall_phi : ∀ᵐ y ∂μD, ∀ i : Fin k,
          mkPhi i y = S.indicator (fun y => Real.sqrt (w i) * Real.cos (inner ℝ (ξc i) y)) y :=
        ae_all_iff.mpr hmk_ae
      have hall_psi : ∀ᵐ y ∂μD, ∀ i : Fin k,
          mkPsi i y = S.indicator (fun y => Real.sqrt (w i) * Real.sin (inner ℝ (ξc i) y)) y :=
        ae_all_iff.mpr hmk_ae2
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (kernOp hD_fin Ka hKa_cont M₀ hM₀ hKa_bd ((mkPS R) u))).indicator hS_m.nullMeasurableSet), hAr_coe,
        kernOp_coeFn hD_fin Ka hKa_cont M₀ hM₀ hKa_bd ((mkPS R) u),
        hall_phi, hall_psi] with y hy hAr hKa_y hphi_y hpsi_y
      rw [hAr]
      -- Simplify `inner (mkPhi i) u` and `inner (mkPsi i) u`!
      have hterm : ∀ i : Fin k, ⟪mkPhi i, u⟫_ℝ * mkPhi i y + ⟪mkPsi i, u⟫_ℝ * mkPsi i y =
          S.indicator (fun y => ∫ z, w i * (Real.cos (inner ℝ (ξc i) y) * Real.cos (inner ℝ (ξc i) z) +
            Real.sin (inner ℝ (ξc i) y) * Real.sin (inner ℝ (ξc i) z)) * ((mkPS R) u) z ∂μD) y := fun i => by
        rw [hphi_y i, hpsi_y i]
        by_cases hyS : y ∈ S
        · simp only [Set.indicator_of_mem hyS]
          have h1 : ⟪mkPhi i, u⟫_ℝ = ∫ z, Real.sqrt (w i) * Real.cos (inner ℝ (ξc i) z) * ((mkPS R) u) z ∂μD := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hmk_ae i, MemLp.coeFn_toLp ((Lp.memLp u).indicator hS_m.nullMeasurableSet)] with z hz1 hz2
            change u z * mkPhi i z = _
            have hz2' : ((mkPS R) u) z = S.indicator u z := hz2
            rw [hz1, hz2']
            by_cases hzS : z ∈ S
            · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS]; ring
            · rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hzS]; ring
          have h2 : ⟪mkPsi i, u⟫_ℝ = ∫ z, Real.sqrt (w i) * Real.sin (inner ℝ (ξc i) z) * ((mkPS R) u) z ∂μD := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hmk_ae2 i, MemLp.coeFn_toLp ((Lp.memLp u).indicator hS_m.nullMeasurableSet)] with z hz1 hz2
            change u z * mkPsi i z = _
            have hz2' : ((mkPS R) u) z = S.indicator u z := hz2
            rw [hz1, hz2']
            by_cases hzS : z ∈ S
            · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS]; ring
            · rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hzS]; ring
          rw [h1, h2, ← integral_mul_const, ← integral_mul_const]
          have hi1 : Integrable (fun z => Real.sqrt (w i) * Real.cos (inner ℝ (ξc i) z) * ((mkPS R) u) z *
              (Real.sqrt (w i) * Real.cos (inner ℝ (ξc i) y))) μD :=
            (((Lp.memLp ((mkPS R) u)).integrable one_le_two).norm.const_mul (Real.sqrt (w i))).mono'
              ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.inner continuous_id))).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable _))
              (Eventually.of_forall fun z => by
                change ‖Real.sqrt (w i) * Real.cos (inner ℝ (ξc i) z) * ((mkPS R) u) z‖ ≤ Real.sqrt (w i) * ‖((mkPS R) u) z‖
                rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)) |>.mul_const _
          have hi2 : Integrable (fun z => Real.sqrt (w i) * Real.sin (inner ℝ (ξc i) z) * ((mkPS R) u) z *
              (Real.sqrt (w i) * Real.sin (inner ℝ (ξc i) y))) μD :=
            (((Lp.memLp ((mkPS R) u)).integrable one_le_two).norm.const_mul (Real.sqrt (w i))).mono'
              ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.inner continuous_id))).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable _))
              (Eventually.of_forall fun z => by
                change ‖Real.sqrt (w i) * Real.sin (inner ℝ (ξc i) z) * ((mkPS R) u) z‖ ≤ Real.sqrt (w i) * ‖((mkPS R) u) z‖
                rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)) (norm_nonneg _)) |>.mul_const _
          rw [← integral_add hi1 hi2]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw_nn i)
          linear_combination ((Real.cos (inner ℝ (ξc i) y) * Real.cos (inner ℝ (ξc i) z) +
            Real.sin (inner ℝ (ξc i) y) * Real.sin (inner ℝ (ξc i) z)) * ((mkPS R) u) z) * hsq
        · simp [Set.indicator_of_notMem hyS]
      have hsum_eq : ∑ i : Fin k, (⟪mkPhi i, u⟫_ℝ * mkPhi i y + ⟪mkPsi i, u⟫_ℝ * mkPsi i y) =
          S.indicator (fun y => ∫ z, Ka (y, z) * ((mkPS R) u) z ∂μD) y := by
        simp_rw [hterm]
        by_cases hyS : y ∈ S
        · simp only [Set.indicator_of_mem hyS]
          have hi : ∀ i : Fin k, Integrable (fun z =>
              w i * (Real.cos (inner ℝ (ξc i) y) * Real.cos (inner ℝ (ξc i) z) +
                Real.sin (inner ℝ (ξc i) y) * Real.sin (inner ℝ (ξc i) z)) * ((mkPS R) u) z) μD :=
            fun i => (((Lp.memLp ((mkPS R) u)).integrable one_le_two).norm.const_mul (w i)).mono'
              ((continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.inner continuous_id))).add
                (continuous_const.mul (Real.continuous_sin.comp (continuous_const.inner continuous_id))))).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable _))
              (Eventually.of_forall fun z => by
                rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn i)]
                have hc : |Real.cos (inner ℝ (ξc i) y) * Real.cos (inner ℝ (ξc i) z) +
                    Real.sin (inner ℝ (ξc i) y) * Real.sin (inner ℝ (ξc i) z)| ≤ 1 := by
                  rw [← Real.cos_sub]; exact Real.abs_cos_le_one _
                exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw_nn i) hc) (norm_nonneg _))
          rw [← integral_finsetSum _ fun i _ => hi i]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only [Ka]; rw [Finset.sum_mul]
        · simp [Set.indicator_of_notMem hyS]
      have hy' : (A u) y = S.indicator (fun y => ∫ z, Ka (y, z) * ((mkPS R) u) z ∂μD) y := by
        rw [show (A u) y = S.indicator (kernOp hD_fin Ka hKa_cont M₀ hM₀ hKa_bd ((mkPS R) u)) y from hy]
        by_cases hyS : y ∈ S
        · simp only [Set.indicator_of_mem hyS]; exact hKa_y
        · simp [Set.indicator_of_notMem hyS]
      exact hy'.trans hsum_eq.symm
    have hA_comp : IsCompactOperator A := by
      rw [hA_eq]
      have hsum_c : ∀ s : Finset (Fin k), IsCompactOperator
          ((∑ i ∈ s, ((innerSL ℝ (mkPhi i)).smulRight (mkPhi i) +
            (innerSL ℝ (mkPsi i)).smulRight (mkPsi i)) : Lp ℝ 2 μD →L[ℝ] Lp ℝ 2 μD) : _ → _) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using isCompactOperator_zero
        | @insert a u ha ih =>
          rw [Finset.sum_insert ha]
          exact IsCompactOperator.add
            (IsCompactOperator.add (isCompactOperator_rankOne (mkPhi a)) (isCompactOperator_rankOne (mkPsi a)))
            ih
      exact hsum_c Finset.univ
    have hclose : ∀ y ∈ S, ∀ z ∈ S, |lKer m y z - Ka (y, z)| ≤ M₀ * (δ * R) := fun y hy z hz => by
      have hcos_int : ∀ i : Fin k, IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin m) => Real.cos (inner ℝ ξ (y - z))) (U i) volume :=
        fun i => ((Real.continuous_cos.comp (continuous_id.inner continuous_const)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ((hU_sub i).trans Metric.ball_subset_closedBall)
      have hdiff : lKer m y z - Ka (y, z) = ((2 * Real.pi) ^ m)⁻¹ *
          ∑ i : Fin k, ∫ ξ in U i, (Real.cos (inner ℝ ξ (y - z)) - Real.cos (inner ℝ (ξc i) (y - z))) := by
        rw [hKa_eq]; unfold lKer w
        rw [show ∫ ξ in B₁, Real.cos (inner ℝ ξ (y - z)) =
            ∑ i : Fin k, ∫ ξ in U i, Real.cos (inner ℝ ξ (y - z)) by
          rw [← hU_union, integral_iUnion_fintype hU_m hU_disj hcos_int]]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfin_U : volume (U i) < ⊤ := lt_of_le_of_lt (measure_mono (hU_sub i)) measure_ball_lt_top
        have hc_U : IntegrableOn (fun _ξ : EuclideanSpace ℝ (Fin m) => Real.cos (inner ℝ (ξc i) (y - z))) (U i) volume :=
          integrableOn_const (hs := hfin_U.ne) (C := Real.cos (inner ℝ (ξc i) (y - z))) (hC := by simp)
        rw [show (volume (U i)).toReal * Real.cos (inner ℝ (ξc i) (y - z)) =
            ∫ _ξ in U i, Real.cos (inner ℝ (ξc i) (y - z)) by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def], ← integral_sub (hcos_int i) hc_U]
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity [Real.pi_pos])]
      have hnorm_yz : ‖y - z‖ ≤ 2 * R := by
        calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
          _ ≤ R + R := add_le_add (by have h := hy.2; rw [Metric.mem_ball, dist_zero_right] at h; exact h.le)
              (by have h := hz.2; rw [Metric.mem_ball, dist_zero_right] at h; exact h.le)
          _ = 2 * R := by ring
      calc ((2 * Real.pi) ^ m)⁻¹ * |∑ i : Fin k, ∫ ξ in U i,
              (Real.cos (inner ℝ ξ (y - z)) - Real.cos (inner ℝ (ξc i) (y - z)))|
          ≤ ((2 * Real.pi) ^ m)⁻¹ * ∑ i : Fin k, ∫ ξ in U i,
              |Real.cos (inner ℝ ξ (y - z)) - Real.cos (inner ℝ (ξc i) (y - z))| := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => ?_)) (by positivity [Real.pi_pos])
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict (U i))
              (fun ξ => Real.cos (inner ℝ ξ (y - z)) - Real.cos (inner ℝ (ξc i) (y - z)))
        _ ≤ ((2 * Real.pi) ^ m)⁻¹ * ∑ i : Fin k, (volume (U i)).toReal * (δ * R) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity [Real.pi_pos])
            have hfin_U : volume (U i) < ⊤ := lt_of_le_of_lt (measure_mono (hU_sub i)) measure_ball_lt_top
            have hpt : ∀ ξ ∈ U i, |Real.cos (inner ℝ ξ (y - z)) - Real.cos (inner ℝ (ξc i) (y - z))| ≤ δ * R :=
              fun ξ hξ => by
                have hlip := Real.abs_cos_sub_cos_le (inner ℝ ξ (y - z)) (inner ℝ (ξc i) (y - z))
                have h1 : |inner ℝ ξ (y - z) - inner ℝ (ξc i) (y - z)| ≤ ‖ξ - ξc i‖ * ‖y - z‖ := by
                  rw [← inner_sub_left]; exact abs_real_inner_le_norm _ _
                have h2 : ‖ξ - ξc i‖ ≤ δ / 2 :=
                  (by simpa [Metric.mem_ball, dist_eq_norm] using hξ.1.2 : ‖ξ - ξc i‖ < δ / 2).le
                exact hlip.trans (h1.trans (by nlinarith [norm_nonneg (y - z)]))
            calc ∫ ξ in U i, |Real.cos (inner ℝ ξ (y - z)) - Real.cos (inner ℝ (ξc i) (y - z))|
                ≤ ∫ _ξ in U i, (δ * R) :=
                setIntegral_mono_on
                  (by
                    have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin m) => |Real.cos (inner ℝ ξ (y - z)) - Real.cos (inner ℝ (ξc i) (y - z))|) :=
                      ((Real.continuous_cos.comp (continuous_id.inner continuous_const)).sub continuous_const).abs
                    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
                      ((hU_sub i).trans Metric.ball_subset_closedBall))
                  (integrableOn_const (hs := hfin_U.ne) (hC := eNorm_ne_top)) (hU_m i) hpt
              _ = (volume (U i)).toReal * (δ * R) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ = M₀ * (δ * R) := by
            rw [← Finset.sum_mul, ← mul_assoc]; congr 1
            have := hw_sum; unfold w M₀ at this; rwa [← Finset.mul_sum] at this
    refine ⟨A, hA_comp, ?_⟩
    have heq : (mkPS R).comp (T.comp (mkPS R)) - A =
        (mkPS R).comp ((T - kernOp hD_fin Ka hKa_cont M₀ hM₀ hKa_bd).comp (mkPS R)) := by
      ext1 u; simp [A, ContinuousLinearMap.comp_apply, map_sub]
    rw [heq]
    exact hdiff_le (fun p => lKer m p.1 p.2) Ka (lKer_continuous m) hKa_cont
      M₀ M₀ hM₀ hM₀ (lKer_abs_le m) hKa_bd R (M₀ * (δ * R)) (by positivity) hclose
  -- Step 2: Bound `‖T - PS R ∘ T ∘ PS R‖ ≤ 2 * M₀ * √(|D \ ball 0 R| * |D|)`.
  have htail_le : ∀ R : ℝ,
      ‖T - (mkPS R).comp (T.comp (mkPS R))‖ ≤
        2 * M₀ * Real.sqrt ((volume (D \ Metric.ball 0 R)).toReal * (volume D).toReal) := fun R => by
    let S := D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
    let Sc := D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
    have hSc_m : MeasurableSet Sc := hD.diff Metric.isOpen_ball.measurableSet
    have hS_m : MeasurableSet S := hD.inter Metric.isOpen_ball.measurableSet
    have hSc_fin : volume Sc < ⊤ := lt_of_le_of_lt (measure_mono Set.diff_subset) hD_fin
    have hnorm_T : ∀ u : Lp ℝ 2 μD,
        ‖(ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) (T u)‖ ≤
          M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖ := fun u => by
      have hcs : ∫ z, ‖u z‖ ∂μD ≤ Real.sqrt (volume D).toReal * ‖u‖ := by
        have h1 : ∫ z, (1 : ℝ) * ‖u z‖ ∂μD ≤
            (∫ z, (1 : ℝ) ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) * (∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) :=
          MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
            (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
            (memLp_const (1 : ℝ)) (by simpa [ENNReal.ofReal_ofNat] using (Lp.memLp u).norm)
        simp only [one_mul, Real.one_rpow, integral_const, Measure.real_def, smul_eq_mul, mul_one,
          ← Real.sqrt_eq_rpow] at h1
        have h2 : Real.sqrt (∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD) = ‖u‖ := by
          have := lp_norm_rpow_two u
          try simp only [ENNReal.toReal_ofNat] at this
          rw [← this, Real.rpow_two, Real.sqrt_sq (norm_nonneg u)]
        rw [h2] at h1; simpa [μD, Measure.restrict_apply_univ] using h1
      set v := (ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) (T u)
      have hv_sq : ‖v‖ ^ 2 ≤ (M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖) ^ 2 := by
        have h1 := lp_norm_rpow_two v
        try simp only [ENNReal.toReal_ofNat] at h1
        rw [← Real.rpow_two ‖v‖, h1]
        have hv_ae : ∀ᵐ y ∂μD, ‖v y‖ ^ (2 : ℝ) ≤
            Sc.indicator (fun _ => (M₀ * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2) y := by
          filter_upwards [Lp.coeFn_sub (T u) ((mkPS R) (T u)),
            MemLp.coeFn_toLp ((Lp.memLp (T u)).indicator hS_m.nullMeasurableSet),
            kernOp_coeFn hD_fin (fun p => lKer m p.1 p.2) (lKer_continuous m) M₀ hM₀ (lKer_abs_le m) u,
            ae_restrict_mem hD] with y hsub hps hT hyD
          have : v y = (T u) y - S.indicator (T u) y := by
            change (T u - (mkPS R) (T u)) y = _; rw [hsub, Pi.sub_apply]
            change (T u) y - (((Lp.memLp (T u)).indicator hS_m.nullMeasurableSet).toLp (S.indicator (T u))) y = _
            rw [hps]
          rw [this]
          by_cases hyB : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
          · have hyS : y ∈ S := ⟨hyD, hyB⟩
            have hySc : y ∉ Sc := fun h => h.2 hyB
            simp [Set.indicator_of_mem hyS, Set.indicator_of_notMem hySc]
          · have hyS : y ∉ S := fun h => hyB h.2
            have hySc : y ∈ Sc := ⟨hyD, hyB⟩
            simp only [Set.indicator_of_notMem hyS, sub_zero, Set.indicator_of_mem hySc, Real.rpow_two,
              Real.norm_eq_abs]
            have hbd : |(T u) y| ≤ M₀ * (Real.sqrt (volume D).toReal * ‖u‖) := by
              rw [hT]
              calc |∫ z, lKer m y z * u z ∂μD|
                  ≤ ∫ z, ‖lKer m y z * u z‖ ∂μD := by
                    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm (μ := μD) _
                _ ≤ ∫ z, M₀ * ‖u z‖ ∂μD :=
                    integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                      (((Lp.memLp u).integrable one_le_two).norm.const_mul M₀)
                      (Eventually.of_forall fun z => by
                        dsimp only; rw [norm_mul, Real.norm_eq_abs]
                        exact mul_le_mul_of_nonneg_right (lKer_abs_le m y z) (norm_nonneg _))
                _ = M₀ * ∫ z, ‖u z‖ ∂μD := integral_const_mul _ _
                _ ≤ M₀ * (Real.sqrt (volume D).toReal * ‖u‖) := mul_le_mul_of_nonneg_left hcs hM₀
            exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
        calc ∫ y, ‖v y‖ ^ (2 : ℝ) ∂μD
            ≤ ∫ y, Sc.indicator (fun _ => (M₀ * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2) y ∂μD :=
              integral_mono_ae (Lp.memLp v |>.integrable_norm_rpow two_ne_zero (by norm_num))
                ((integrableOn_const (hs := hSc_fin.ne) (C := (M₀ * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2) (hC := eNorm_ne_top)).integrable_indicator hSc_m |>.mono_measure Measure.restrict_le_self)
                hv_ae
          _ = (volume Sc).toReal * (M₀ * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2 := by
              rw [integral_indicator hSc_m, Measure.restrict_restrict hSc_m,
                Set.inter_eq_left.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul, Measure.real_def]
          _ = (M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖) ^ 2 := by
              have hsq1 : Real.sqrt (volume D).toReal ^ 2 = (volume D).toReal :=
                Real.sq_sqrt ENNReal.toReal_nonneg
              have hsq2 : Real.sqrt ((volume Sc).toReal * (volume D).toReal) ^ 2 =
                  (volume Sc).toReal * (volume D).toReal :=
                Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              calc (volume Sc).toReal * (M₀ * (Real.sqrt (volume D).toReal * ‖u‖)) ^ 2
                  = M₀ ^ 2 * ((volume Sc).toReal * Real.sqrt (volume D).toReal ^ 2) * ‖u‖ ^ 2 := by ring
                _ = M₀ ^ 2 * Real.sqrt ((volume Sc).toReal * (volume D).toReal) ^ 2 * ‖u‖ ^ 2 := by
                      rw [hsq1, hsq2]
                _ = (M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖) ^ 2 := by ring
      have hsq : ‖v‖ ^ 2 ≤ (M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖) ^ 2 := hv_sq
      have hR_nn : 0 ≤ M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖ :=
        mul_nonneg (mul_nonneg hM₀ (Real.sqrt_nonneg _)) (norm_nonneg u)
      nlinarith [norm_nonneg v, hR_nn]
    have hnorm_T2 : ∀ u : Lp ℝ 2 μD,
        ‖(mkPS R) (T ((ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) u))‖ ≤
          M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖ := fun u => by
      set w := (ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) u
      have hw_cs : ∫ z, ‖w z‖ ∂μD ≤ Real.sqrt (volume Sc).toReal * ‖u‖ := by
        have h1 : ∫ z, Sc.indicator (fun _ => (1 : ℝ)) z * ‖w z‖ ∂μD ≤
            (∫ z, Sc.indicator (fun _ => (1 : ℝ)) z ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) *
            (∫ z, ‖w z‖ ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) :=
          MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
            (Eventually.of_forall fun z => by by_cases h : z ∈ Sc <;> simp [Set.indicator, h])
            (Eventually.of_forall fun _ => norm_nonneg _)
            (by simpa only [ENNReal.ofReal_ofNat] using (memLp_indicator_const 2 hSc_m.nullMeasurableSet (1 : ℝ) (Or.inr hSc_fin.ne)).mono_measure Measure.restrict_le_self)
            (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp w).norm)
        have hlhs : ∫ z, ‖w z‖ ∂μD = ∫ z, Sc.indicator (fun _ => (1 : ℝ)) z * ‖w z‖ ∂μD := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub u ((mkPS R) u),
            MemLp.coeFn_toLp ((Lp.memLp u).indicator hS_m.nullMeasurableSet), ae_restrict_mem hD] with z hsub hps hzD
          have hwz : w z = u z - S.indicator u z := by
            change (u - (mkPS R) u) z = _; rw [hsub, Pi.sub_apply]
            exact congrArg (u z - ·) hps
          by_cases hzB : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
          · simp [Set.indicator_of_mem (show z ∈ S from ⟨hzD, hzB⟩),
              Set.indicator_of_notMem (show z ∉ Sc from fun h => h.2 hzB), hwz]
          · simp [Set.indicator_of_notMem (show z ∉ S from fun h => hzB h.2),
              Set.indicator_of_mem (show z ∈ Sc from ⟨hzD, hzB⟩), hwz]
        have hi1 : ∫ z, Sc.indicator (fun _ => (1 : ℝ)) z ^ (2 : ℝ) ∂μD = (volume Sc).toReal := by
          have : (fun z => Sc.indicator (fun _ => (1 : ℝ)) z ^ (2 : ℝ)) = Sc.indicator (fun _ => (1 : ℝ)) :=
            funext fun z => by by_cases h : z ∈ Sc <;> simp [Set.indicator, h]
          rw [this, integral_indicator hSc_m, Measure.restrict_restrict hSc_m,
            Set.inter_eq_left.mpr Set.diff_subset, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
        have hi2 : (∫ z, ‖w z‖ ^ (2 : ℝ) ∂μD) ^ (1 / 2 : ℝ) = ‖w‖ := by
          have := lp_norm_rpow_two w
          try simp only [ENNReal.toReal_ofNat] at this
          rw [← this, ← Real.rpow_mul (norm_nonneg w)]; norm_num
        have hw_le : ‖w‖ ≤ ‖u‖ := by
          have h1 := lp_norm_rpow_two w
          have h2 := lp_norm_rpow_two u
          try simp only [ENNReal.toReal_ofNat] at h1 h2
          have hle : ∫ z, ‖w z‖ ^ (2 : ℝ) ∂μD ≤ ∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD := by
            refine integral_mono_ae ((Lp.memLp w).integrable_norm_rpow two_ne_zero (by norm_num))
              ((Lp.memLp u).integrable_norm_rpow two_ne_zero (by norm_num)) ?_
            filter_upwards [Lp.coeFn_sub u ((mkPS R) u),
              MemLp.coeFn_toLp ((Lp.memLp u).indicator hS_m.nullMeasurableSet)] with z hsub hps
            change ‖(u - (mkPS R) u) z‖ ^ (2 : ℝ) ≤ _
            rw [hsub, Pi.sub_apply]
            have hps' : ((mkPS R) u : EuclideanSpace ℝ (Fin m) → ℝ) z = S.indicator u z := hps
            rw [hps']
            by_cases hz : z ∈ S
            · rw [Set.indicator_of_mem hz, sub_self, norm_zero, Real.zero_rpow two_ne_zero]; exact Real.rpow_nonneg (norm_nonneg _) _
            · rw [Set.indicator_of_notMem hz, sub_zero]
          have h1' : ‖w‖ ^ 2 = ∫ z, ‖w z‖ ^ (2 : ℝ) ∂μD := by rw [← Real.rpow_two ‖w‖]; exact h1
          have h2' : ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ (2 : ℝ) ∂μD := by rw [← Real.rpow_two ‖u‖]; exact h2
          exact le_of_sq_le_sq (by rw [h1', h2']; exact hle) (norm_nonneg u)
        rw [hlhs]; rw [hi1, hi2, ← Real.sqrt_eq_rpow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hw_le (Real.sqrt_nonneg _))
      have hps_le : ‖(mkPS R) (T w)‖ ≤ ‖T w‖ := by
        have h1 := lp_norm_rpow_two ((mkPS R) (T w))
        have h2 := lp_norm_rpow_two (T w)
        try simp only [ENNReal.toReal_ofNat] at h1 h2
        have hle : ∫ y, ‖((mkPS R) (T w)) y‖ ^ (2 : ℝ) ∂μD ≤ ∫ y, ‖(T w) y‖ ^ (2 : ℝ) ∂μD := by
          refine integral_mono_ae ((Lp.memLp _).integrable_norm_rpow two_ne_zero (by norm_num))
            ((Lp.memLp _).integrable_norm_rpow two_ne_zero (by norm_num)) ?_
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (T w)).indicator hS_m.nullMeasurableSet)] with y hy
          change ‖((Lp.memLp (T w)).indicator hS_m.nullMeasurableSet).toLp _ y‖ ^ (2 : ℝ) ≤ _
          rw [hy]; by_cases h : y ∈ S
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, norm_zero, Real.zero_rpow two_ne_zero]; positivity
        have h1' : ‖(mkPS R) (T w)‖ ^ 2 = ∫ y, ‖((mkPS R) (T w)) y‖ ^ (2 : ℝ) ∂μD := by
          rw [← Real.rpow_two]; exact h1
        have h2' : ‖T w‖ ^ 2 = ∫ y, ‖(T w) y‖ ^ (2 : ℝ) ∂μD := by
          rw [← Real.rpow_two]; exact h2
        exact le_of_sq_le_sq (by rw [h1', h2']; exact hle) (norm_nonneg (T w))
      have hTw_sq : ‖T w‖ ^ 2 ≤ (M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖) ^ 2 := by
        have h1 := lp_norm_rpow_two (T w)
        try simp only [ENNReal.toReal_ofNat] at h1
        rw [← Real.rpow_two ‖T w‖, h1]
        calc ∫ y, ‖(T w) y‖ ^ (2 : ℝ) ∂μD
            ≤ ∫ _y, (M₀ * (Real.sqrt (volume Sc).toReal * ‖u‖)) ^ 2 ∂μD := by
              refine integral_mono_ae ((Lp.memLp _).integrable_norm_rpow two_ne_zero (by norm_num))
                (integrable_const _) ?_
              filter_upwards [kernOp_coeFn hD_fin (fun p => lKer m p.1 p.2) (lKer_continuous m) M₀ hM₀ (lKer_abs_le m) w] with y hy
              rw [Real.rpow_two, Real.norm_eq_abs, hy]
              have hbd : |∫ z, lKer m y z * w z ∂μD| ≤ M₀ * (Real.sqrt (volume Sc).toReal * ‖u‖) :=
                calc |∫ z, lKer m y z * w z ∂μD|
                    ≤ ∫ z, ‖lKer m y z * w z‖ ∂μD :=
                      norm_integral_le_integral_norm (μ := μD) (fun z => lKer m y z * w z)
                  _ ≤ ∫ z, M₀ * ‖w z‖ ∂μD :=
                      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                        (((Lp.memLp w).integrable one_le_two).norm.const_mul M₀)
                        (Eventually.of_forall fun z => by
                          dsimp only; rw [norm_mul, Real.norm_eq_abs]
                          exact mul_le_mul_of_nonneg_right (lKer_abs_le m y z) (norm_nonneg _))
                  _ = M₀ * ∫ z, ‖w z‖ ∂μD := integral_const_mul _ _
                  _ ≤ M₀ * (Real.sqrt (volume Sc).toReal * ‖u‖) := mul_le_mul_of_nonneg_left hw_cs hM₀
              exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
          _ = (volume D).toReal * (M₀ * (Real.sqrt (volume Sc).toReal * ‖u‖)) ^ 2 := by
              simp [μD, Measure.real_def, Measure.restrict_apply_univ]
          _ = (M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖) ^ 2 := by
              simp only [M₀, mul_pow,
                Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
                Real.sq_sqrt ENNReal.toReal_nonneg]; ring
      have hR_nn : 0 ≤ M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖ :=
        mul_nonneg (mul_nonneg hM₀ (Real.sqrt_nonneg _)) (norm_nonneg u)
      exact hps_le.trans (by nlinarith [norm_nonneg (T w), hR_nn])
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [Real.sqrt_nonneg ((volume Sc).toReal * (volume D).toReal)]) fun u => ?_
    have hsplit : (T - (mkPS R).comp (T.comp (mkPS R))) u =
        (ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) (T u) +
        (mkPS R) (T ((ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) u)) := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [hsplit]
    calc ‖(ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) (T u) + (mkPS R) (T ((ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) u))‖
        ≤ ‖(ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) (T u)‖ +
          ‖(mkPS R) (T ((ContinuousLinearMap.id ℝ (Lp ℝ 2 μD) - mkPS R) u))‖ := norm_add_le _ _
      _ ≤ M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖ +
          M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖ :=
          add_le_add (hnorm_T u) (hnorm_T2 u)
      _ = 2 * M₀ * Real.sqrt ((volume Sc).toReal * (volume D).toReal) * ‖u‖ := by ring
  -- Step 3: `volume (D \ ball 0 n) → 0`, so choose `A_n` compact with `‖T - A_n‖ ≤ 2 / (n + 1)`!
  have hvol_tend : Tendsto (fun n : ℕ => (volume (D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ))).toReal)
      atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ => D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)) :=
      fun i j hij => Set.diff_subset_diff_right (Metric.ball_subset_ball (by exact_mod_cast hij))
    have hinter : ⋂ n : ℕ, D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ) = ∅ := by
      ext y; simp only [Set.mem_iInter, Set.mem_diff, Metric.mem_ball, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      exact ⟨n, fun h => h.2 hn⟩
    have hfin0 : volume (D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ((0 : ℕ) : ℝ)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.diff_subset) hD_fin).ne
    have hm_tend := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n => (hD.diff Metric.isOpen_ball.measurableSet).nullMeasurableSet) hanti ⟨0, hfin0⟩
    rw [hinter, measure_empty] at hm_tend
    simpa only [ENNReal.toReal_zero, Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hm_tend
  have hchoice : ∀ n : ℕ, ∃ A : Lp ℝ 2 μD →L[ℝ] Lp ℝ 2 μD,
      IsCompactOperator A ∧ ‖T - A‖ ≤ 2 / ((n : ℝ) + 1) := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsq_tend : Tendsto (fun k : ℕ => 2 * M₀ *
        Real.sqrt ((volume (D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (k : ℝ))).toReal * (volume D).toReal))
        atTop (𝓝 0) := by
      simpa using ((hvol_tend.mul_const (volume D).toReal).sqrt.const_mul (2 * M₀))
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hsq_tend (1 / ((n : ℝ) + 1)) hpos)
    let R : ℝ := max (k : ℝ) 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htail_k : ‖T - (mkPS R).comp (T.comp (mkPS R))‖ ≤ 1 / ((n : ℝ) + 1) := by
      refine (htail_le R).trans ?_
      have hsub : D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R ⊆
          D \ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (k : ℝ) :=
        Set.diff_subset_diff_right (Metric.ball_subset_ball (le_max_left _ _))
      have hle_m : (volume (D \ Metric.ball 0 R)).toReal ≤ (volume (D \ Metric.ball 0 (k : ℝ))).toReal :=
        ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono Set.diff_subset) hD_fin).ne (measure_mono hsub)
      have h1 : 2 * M₀ * Real.sqrt ((volume (D \ Metric.ball 0 R)).toReal * (volume D).toReal) ≤
          2 * M₀ * Real.sqrt ((volume (D \ Metric.ball 0 (k : ℝ))).toReal * (volume D).toReal) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hle_m ENNReal.toReal_nonneg)) (by positivity)
      have h2 := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact h1.trans h2.le
    let δ : ℝ := 1 / ((n : ℝ) + 1) / (M₀ * R * (volume D).toReal + 1)
    have hδ : 0 < δ := by positivity [ENNReal.toReal_nonneg (a := volume D)]
    obtain ⟨A, hA_c, hA_d⟩ := happrox_PS R δ hR hδ
    have hA_d' : ‖(mkPS R).comp (T.comp (mkPS R)) - A‖ ≤ 1 / ((n : ℝ) + 1) := by
      refine hA_d.trans ?_
      dsimp only [δ]
      have hden_pos : 0 < M₀ * R * (volume D).toReal + 1 := by positivity [ENNReal.toReal_nonneg (a := volume D)]
      rw [show M₀ * (1 / ((n : ℝ) + 1) / (M₀ * R * (volume D).toReal + 1) * R) * (volume D).toReal =
        1 / ((n : ℝ) + 1) * ((M₀ * R * (volume D).toReal) / (M₀ * R * (volume D).toReal + 1)) by ring]
      exact mul_le_of_le_one_right hpos.le ((div_le_one hden_pos).mpr (by linarith))
    refine ⟨A, hA_c, ?_⟩
    calc ‖T - A‖ = ‖(T - (mkPS R).comp (T.comp (mkPS R))) + ((mkPS R).comp (T.comp (mkPS R)) - A)‖ := by abel_nf
      _ ≤ ‖T - (mkPS R).comp (T.comp (mkPS R))‖ + ‖(mkPS R).comp (T.comp (mkPS R)) - A‖ := norm_add_le _ _
      _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add htail_k hA_d'
      _ = 2 / ((n : ℝ) + 1) := by ring
  choose A hA_c hA_d using hchoice
  refine isCompactOperator_of_tendsto (l := atTop) (F := A) ?_ (Eventually.of_forall hA_c)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => 2 / ((n : ℝ) + 1)) (fun _ => norm_nonneg _)
    (fun n => by rw [norm_sub_rev]; exact hA_d n) ?_
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at ht
  exact ht.congr fun n => by rw [mul_one_div]

end SectionIneq


section SectionKernel

/-- The low-frequency operator `T_D = P L P` on `L²(D, ℝ)`. -/
noncomputable def lKerOp {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_fin : volume D < ⊤) :
    Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  kernOp hD_fin (fun p => lKer m p.1 p.2) (lKer_continuous m)
    (((2 * Real.pi) ^ m)⁻¹ * unitBallVolume m)
    (by unfold unitBallVolume; exact mul_nonneg (by positivity [Real.pi_pos]) ENNReal.toReal_nonneg)
    (lKer_abs_le m)

/-- Exact Fourier representation of `⟪f, lKerOp g⟫_{L²(D, ℝ)}`:
`⟪f, lKerOp g⟫ = ((2π)^m)⁻¹ ∫_{B₁} (Ahat (D.indicator f) ξ * conj(Ahat (D.indicator g) ξ)).re dξ`. -/
theorem lKerOp_inner_eq_fourier {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (f g : Lp ℝ 2 (volume.restrict D)) :
    ⟪f, lKerOp hD_fin g⟫_ℝ =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        (Ahat (D.indicator f) ξ * starRingEnd ℂ (Ahat (D.indicator g) ξ)).re := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hf1 : Integrable (fun y => f y) μD := (Lp.memLp f).integrable one_le_two
  have hg1 : Integrable (fun z => g z) μD := (Lp.memLp g).integrable one_le_two
  -- Fubini on `(D × D) × B₁`
  have hprod : Integrable (fun p : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin m) =>
      f p.1.1 * g p.1.2 * Real.cos (inner ℝ p.2 (p.1.1 - p.1.2)))
      ((μD.prod μD).prod (volume.restrict B₁)) := by
    refine ((hf1.norm.mul_prod hg1.norm).mul_prod
      (integrableOn_const (hs := hB_fin.ne) (C := (1 : ℝ)) (hC := by simp))).mono' ?_ ?_
    · exact (((Lp.aestronglyMeasurable f).comp_fst.comp_fst).mul
        ((Lp.aestronglyMeasurable g).comp_snd.comp_fst)).mul
        (Real.continuous_cos.comp (continuous_snd.inner
          ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_one, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.abs_cos_le_one _)
  have hlhs : ⟪f, lKerOp hD_fin g⟫_ℝ = ((2 * Real.pi) ^ m)⁻¹ *
      ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        (∫ ξ in B₁, f p.1 * g p.2 * Real.cos (inner ℝ ξ (p.1 - p.2))) ∂(μD.prod μD) := by
    rw [L2.inner_def, ← integral_const_mul]
    rw [MeasureTheory.integral_prod (f := fun a : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in B₁, f a.1 * g a.2 * Real.cos (inner ℝ ξ (a.1 - a.2)))
      (by simpa [integral_const_mul] using hprod.integral_prod_left.const_mul (((2 * Real.pi) ^ m)⁻¹))]
    refine integral_congr_ae ?_
    filter_upwards [kernOp_coeFn hD_fin (fun p => lKer m p.1 p.2) (lKer_continuous m)
      (((2 * Real.pi) ^ m)⁻¹ * unitBallVolume m)
      (by unfold unitBallVolume; exact mul_nonneg (by positivity [Real.pi_pos]) ENNReal.toReal_nonneg)
      (lKer_abs_le m) g] with y hy
    change lKerOp hD_fin g y * f y = _
    rw [show (lKerOp hD_fin g : EuclideanSpace ℝ (Fin m) → ℝ) y = ∫ z, lKer m y z * g z ∂μD from hy]
    unfold lKer
    rw [show (∫ z, ((2 * Real.pi) ^ m)⁻¹ * (∫ ξ in B₁, Real.cos (inner ℝ ξ (y - z))) * g z ∂μD) * f y =
        ((2 * Real.pi) ^ m)⁻¹ * ∫ z, f y * g z * (∫ ξ in B₁, Real.cos (inner ℝ ξ (y - z))) ∂μD by
      rw [← integral_mul_const (r := f y), ← integral_const_mul (r := ((2 * Real.pi) ^ m)⁻¹)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change (((2 * Real.pi) ^ m)⁻¹ * (∫ ξ in B₁, Real.cos (inner ℝ ξ (y - z))) * g z) * f y =
        ((2 * Real.pi) ^ m)⁻¹ * (f y * g z * ∫ ξ in B₁, Real.cos (inner ℝ ξ (y - z)))
      ring]
    rw [← integral_const_mul (r := ((2 * Real.pi) ^ m)⁻¹)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_const_mul]
  -- Rewrite RHS via Fubini on `B₁ × (D × D)`
  have hcos_eq : ∀ (ξ y z : EuclideanSpace ℝ (Fin m)),
      Real.cos (inner ℝ ξ (y - z)) =
      (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)))).re := fun ξ y z => by
    have h1 : Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ))) =
        Complex.exp (((-(inner ℝ ξ (y - z)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_sub_right]
      push_cast; ring
    rw [h1, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hinner_ξ : ∀ ξ : EuclideanSpace ℝ (Fin m),
      ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        f p.1 * g p.2 * Real.cos (inner ℝ ξ (p.1 - p.2)) ∂(μD.prod μD) =
      (Ahat (D.indicator f) ξ * starRingEnd ℂ (Ahat (D.indicator g) ξ)).re := fun ξ => by
    have hfi : Integrable (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ)) μD :=
      (Complex.ofRealCLM.integrable_comp hf1).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          (Complex.ofRealCLM.integrable_comp hf1).aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl)
    have hgi : Integrable (fun z => Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * (g z : ℂ)) μD :=
      (Complex.ofRealCLM.integrable_comp hg1).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          (Complex.ofRealCLM.integrable_comp hg1).aestronglyMeasurable)
        (Eventually.of_forall fun z => by rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl)
    have hA_eq : ∀ h : Lp ℝ 2 μD, Ahat (D.indicator h) ξ =
        ∫ y, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (h y : ℂ) ∂μD := fun h => by
      unfold Ahat fourierBar; rw [← integral_indicator hD]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ D <;> simp [Set.indicator, hy]
    rw [hA_eq f, hA_eq g, ← integral_conj, ← integral_prod_mul]
    rw [show (∫ z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        Complex.exp (-Complex.I * (inner ℝ ξ z.1 : ℂ)) * (f z.1 : ℂ) *
          starRingEnd ℂ (Complex.exp (-Complex.I * (inner ℝ ξ z.2 : ℂ)) * (g z.2 : ℂ)) ∂μD.prod μD).re =
      ∫ z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        (Complex.exp (-Complex.I * (inner ℝ ξ z.1 : ℂ)) * (f z.1 : ℂ) *
          starRingEnd ℂ (Complex.exp (-Complex.I * (inner ℝ ξ z.2 : ℂ)) * (g z.2 : ℂ))).re ∂μD.prod μD from
      (Complex.reCLM.integral_comp_comm (hfi.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hgi))).symm]
    refine integral_congr_ae (Eventually.of_forall fun ⟨y, z⟩ => ?_)
    dsimp only; rw [hcos_eq ξ y z, map_mul, Complex.conj_ofReal]
    rw [show Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (f y : ℂ) *
        (starRingEnd ℂ (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ))) * (g z : ℂ)) =
      ((f y * g z : ℝ) : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)))) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap hprod]
  congr 1; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ _ => hinner_ξ ξ

end SectionKernel

section SectionBasis

private theorem lKerOp_isSymmetric {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    (lKerOp hD_fin).toLinearMap.IsSymmetric := fun f g => by
  change ⟪lKerOp hD_fin f, g⟫_ℝ = ⟪f, lKerOp hD_fin g⟫_ℝ
  rw [real_inner_comm, lKerOp_inner_eq_fourier hD hD_fin g f, lKerOp_inner_eq_fourier hD hD_fin f g]
  congr 1; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ _ => ?_
  rw [show Ahat (D.indicator g) ξ * starRingEnd ℂ (Ahat (D.indicator f) ξ) =
    starRingEnd ℂ (Ahat (D.indicator f) ξ * starRingEnd ℂ (Ahat (D.indicator g) ξ)) by simp [mul_comm]]
  exact Complex.conj_re _

private theorem lKerOp_self_inner_nonneg {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) (f : Lp ℝ 2 (volume.restrict D)) :
    0 ≤ ⟪f, lKerOp hD_fin f⟫_ℝ := by
  rw [lKerOp_inner_eq_fourier hD hD_fin f f]
  refine mul_nonneg (by positivity [Real.pi_pos]) ?_
  refine setIntegral_nonneg Metric.isOpen_ball.measurableSet fun ξ _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; exact sq_nonneg _

private theorem lKerOp_self_inner_le_norm_sq {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) (f : Lp ℝ 2 (volume.restrict D)) :
    ⟪f, lKerOp hD_fin f⟫_ℝ ≤ ‖f‖ ^ 2 := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  have hf2_r : MemLp (D.indicator (fun z => (f z : ℝ))) 2 volume :=
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp f)
  have hf1 : Integrable (fun y => ((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_indicator_of_lp hD hD_fin f)
  have hf2 : MemLp (fun y => ((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hf2_r
  have hpl := plancherel_fourierBar hf1 hf2
  rw [lKerOp_inner_eq_fourier hD hD_fin f f]
  have hB_le : ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        (Ahat (D.indicator (fun z => (f z : ℝ))) ξ * starRingEnd ℂ (Ahat (D.indicator (fun z => (f z : ℝ))) ξ)).re ≤
      ∫ ξ, ‖fourierBar (fun y => ((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)) ξ‖ ^ 2 := by
    have heq : (fun ξ => (Ahat (D.indicator (fun z => (f z : ℝ))) ξ * starRingEnd ℂ (Ahat (D.indicator (fun z => (f z : ℝ))) ξ)).re) =
        fun ξ => ‖fourierBar (fun y => ((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)) ξ‖ ^ 2 := funext fun ξ => by
      unfold Ahat; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [heq]
    have hft := fourierL2_ae_eq_fourierIntegral hf1 hf2
    have hF2 : Integrable (fun ξ => ‖fourierBar (fun y => ((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)) ξ‖ ^ 2) volume :=
      ((Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hf2.toLp _))).ae_eq hft |>.integrable_norm_pow
        two_ne_zero).comp_smul (by positivity [Real.pi_pos] : (2 * Real.pi)⁻¹ ≠ 0) |>.congr
        (Eventually.of_forall fun ξ => by dsimp only; rw [fourierBar_eq_fourierIntegral])
    exact setIntegral_le_integral hF2 (Eventually.of_forall fun _ => sq_nonneg _)
  have hnorm_eq : ∫ y, ‖((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)‖ ^ 2 = ‖f‖ ^ 2 := by
    have h1 := lp_norm_rpow_two f
    rw [← Real.rpow_two ‖f‖, h1, ← integral_indicator hD]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ D <;> simp [Set.indicator, hy, Real.rpow_two]
  calc ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
          (Ahat (D.indicator (fun z => (f z : ℝ))) ξ * starRingEnd ℂ (Ahat (D.indicator (fun z => (f z : ℝ))) ξ)).re
      ≤ ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, ‖fourierBar (fun y => ((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hB_le (by positivity [Real.pi_pos])
    _ = ∫ y, ‖((D.indicator (fun z => (f z : ℝ)) y : ℝ) : ℂ)‖ ^ 2 := hpl
    _ = ‖f‖ ^ 2 := hnorm_eq

/-- Spectral decomposition of `T_D = P L P` on `(ker T_D)ᗮ ⊆ L²(D, ℝ)`. -/
theorem exists_lKerOp_eigenbasis {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    ∃ (ι : Type) (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ),
      Orthonormal ℝ e ∧
      (∀ i, 0 < μ i ∧ μ i ≤ 1) ∧
      (∀ i, lKerOp hD_fin (e i) = μ i • e i) ∧
      (∀ f : Lp ℝ 2 (volume.restrict D),
        HasSum (fun i => μ i * ⟪e i, f⟫_ℝ ^ 2) ⟪f, lKerOp hD_fin f⟫_ℝ) ∧
      (∀ f : Lp ℝ 2 (volume.restrict D),
        (∀ i, ⟪e i, f⟫_ℝ = 0) → lKerOp hD_fin f = 0) := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  let T := lKerOp hD_fin
  have hsym := lKerOp_isSymmetric hD hD_fin
  have hcomp := isCompactOperator_lKerOp hD hD_fin
  let K : Submodule ℝ (Lp ℝ 2 μD) := (LinearMap.ker T.toLinearMap)ᗮ
  haveI : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hinv : ∀ u : K, T u.1 ∈ K := fun u => by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have h0 : T w = 0 := LinearMap.mem_ker.mp hw
    rw [show ⟪w, T u.1⟫_ℝ = ⟪T w, u.1⟫_ℝ from (hsym w u.1).symm, h0, inner_zero_left]
  let TK : K →L[ℝ] K :=
    LinearMap.mkContinuous
      { toFun := fun u => ⟨T u.1, hinv u⟩
        map_add' := fun u v => Subtype.ext (T.map_add u.1 v.1)
        map_smul' := fun c u => Subtype.ext (T.map_smul c u.1) }
      ‖T‖ (fun u => T.le_opNorm u.1)
  have hTK_sym : TK.toLinearMap.IsSymmetric := fun u v => hsym u.1 v.1
  have hTK_inj : Function.Injective TK := by
    intro u v huv
    have hsub : T (u.1 - v.1) = 0 := by
      have := congrArg Subtype.val huv; dsimp only [TK] at this; rw [map_sub, sub_eq_zero]; exact this
    have hker : u.1 - v.1 ∈ LinearMap.ker T.toLinearMap := LinearMap.mem_ker.mpr hsub
    have horth : u.1 - v.1 ∈ K := K.sub_mem u.2 v.2
    have h0 : ⟪u.1 - v.1, u.1 - v.1⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp horth _ hker
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp h0))
  have hTK_comp : IsCompactOperator TK := by
    have hT_c : IsCompactOperator (T.comp K.subtypeL) := hcomp.comp_clm K.subtypeL
    obtain ⟨S, hS_comp, hS_nhds⟩ := hT_c
    have hpre_comp : IsCompact (Subtype.val ⁻¹' S : Set K) :=
      ((Submodule.isClosed_orthogonal (LinearMap.ker T.toLinearMap)).isClosedEmbedding_subtypeVal.isProperMap).isCompact_preimage hS_comp
    refine ⟨Subtype.val ⁻¹' S, hpre_comp, ?_⟩
    filter_upwards [hS_nhds] with u hu
    exact hu
  obtain ⟨ι, b, μ, hμ_ne, heig, _⟩ := exists_hilbertBasis_compact_selfAdjoint TK hTK_comp hTK_sym hTK_inj
  let e : ι → Lp ℝ 2 μD := fun i => (b i).1
  have he_orth : Orthonormal ℝ e := by
    classical
    rw [orthonormal_iff_ite]; intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hμ_bd : ∀ i, 0 < μ i ∧ μ i ≤ 1 := fun i => by
    have hpos := eigenvalue_pos_of_nonneg TK (fun u => lKerOp_self_inner_nonneg hD hD_fin u.1)
      (b.orthonormal.1 i) (hμ_ne i) (heig i)
    have hle := lKerOp_self_inner_le_norm_sq hD hD_fin (e i)
    have hval : ⟪e i, T (e i)⟫_ℝ = μ i := by
      have hi : T (e i) = μ i • e i := congrArg Subtype.val (heig i)
      rw [hi, inner_smul_right, real_inner_self_eq_norm_sq, he_orth.1 i, one_pow, mul_one]
    rw [hval, he_orth.1 i, one_pow] at hle
    exact ⟨hpos, hle⟩
  have hker_proj : ∀ f : Lp ℝ 2 μD,
      let fK : K := ⟨K.starProjection f, K.starProjection_apply_mem f⟩
      f - fK.1 ∈ LinearMap.ker T.toLinearMap := fun f => by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := K) f
    have hcl : IsClosed (LinearMap.ker T.toLinearMap : Set (Lp ℝ 2 μD)) := T.isClosed_ker
    haveI : CompleteSpace (LinearMap.ker T.toLinearMap) := hcl.completeSpace_coe
    have heq : Kᗮ = LinearMap.ker T.toLinearMap :=
      Submodule.orthogonal_orthogonal (LinearMap.ker T.toLinearMap)
    rwa [heq] at h
  refine ⟨ι, e, μ, he_orth, hμ_bd, fun i => congrArg Subtype.val (heig i), ?_, ?_⟩
  · intro f
    let fK : K := ⟨K.starProjection f, K.starProjection_apply_mem f⟩
    have hf0 : T (f - fK.1) = 0 := LinearMap.mem_ker.mp (hker_proj f)
    have hTf : T f = T fK.1 := by rw [← sub_eq_zero, ← map_sub, hf0]
    have hinner_f : ⟪f, T f⟫_ℝ = ⟪fK, TK fK⟫_ℝ := by
      rw [hTf, show f = (f - fK.1) + fK.1 by abel, inner_add_left,
        show ⟪f - fK.1, T fK.1⟫_ℝ = ⟪T (f - fK.1), fK.1⟫_ℝ from (hsym _ _).symm,
        hf0, inner_zero_left, zero_add]; rfl
    have hcoeff : ∀ i, ⟪e i, f⟫_ℝ = ⟪b i, fK⟫_ℝ := fun i => by
      change ⟪(b i).1, f⟫_ℝ = ⟪(b i).1, fK.1⟫_ℝ
      rw [show f = (f - fK.1) + fK.1 by abel, inner_add_right,
        show ⟪(b i).1, f - fK.1⟫_ℝ = ⟪f - fK.1, (b i).1⟫_ℝ from real_inner_comm _ _,
        (Submodule.mem_orthogonal _ _).mp (b i).2 _ (hker_proj f), zero_add]
    rw [hinner_f]; simp_rw [hcoeff]
    have hsum_K : HasSum (fun i => ⟪b i, fK⟫_ℝ • b i) fK := by
      simpa only [b.repr_apply_apply] using b.hasSum_repr fK
    have hsum_T : HasSum (fun i => (⟪b i, fK⟫_ℝ * μ i) • b i) (TK fK) := by
      have := hsum_K.map TK TK.continuous
      refine this.congr_fun fun i => ?_
      dsimp only [Function.comp_apply]
      rw [map_smul, heig i, smul_smul]
    have hsum_in := hsum_T.map (innerSL ℝ fK) (innerSL ℝ fK).continuous
    refine hsum_in.congr_fun fun i => ?_
    dsimp only [Function.comp_apply, innerSL_apply_apply]
    rw [inner_smul_right, real_inner_comm fK (b i)]; ring
  · intro f horth
    let fK : K := ⟨K.starProjection f, K.starProjection_apply_mem f⟩
    have hf0 : T (f - fK.1) = 0 := LinearMap.mem_ker.mp (hker_proj f)
    have hfK_zero : fK = 0 := by
      refine b.repr.injective ?_
      ext i
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply]
      have hconn : ⟪b i, fK⟫_ℝ = ⟪e i, f⟫_ℝ := by
        change ⟪(b i).1, fK.1⟫_ℝ = ⟪(b i).1, f⟫_ℝ
        rw [show f = (f - fK.1) + fK.1 by abel, inner_add_right,
          show ⟪(b i).1, f - fK.1⟫_ℝ = ⟪f - fK.1, (b i).1⟫_ℝ from real_inner_comm _ _,
          (Submodule.mem_orthogonal _ _).mp (b i).2 _ (hker_proj f), zero_add]
      rw [hconn, horth i]
    have hf_mem : f = f - fK.1 := by simp [hfK_zero]
    rw [hf_mem, hf0]

end SectionBasis

section SectionIneqFinal

/-- Low-low pointwise square completion (`sec:midpoint`):
for `v ≥ 0`, `a > 0`, `b > 0`, and any `z, p : ℂ`,
`v ‖p‖² - 2 ω v Re(z conj p) + a b ‖z - α p‖² ≥ -((4 ω / π - 1) v + ω² v² / (a b)) ‖p‖²`. -/
theorem low_low_pointwise_ge {v a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z p : ℂ) :
    -((4 * omegaC / Real.pi - 1) * v + omegaC ^ 2 * v ^ 2 / (a * b)) * ‖p‖ ^ 2 ≤
      v * ‖p‖ ^ 2 - 2 * omegaC * v * (z * starRingEnd ℂ p).re +
        a * b * ‖z - (alphaC : ℂ) * p‖ ^ 2 := by
  have hab : 0 < a * b := mul_pos ha hb
  set c : ℝ := alphaC + omegaC * v / (a * b)
  have hsq : 0 ≤ a * b * ‖z - (c : ℂ) * p‖ ^ 2 := mul_nonneg hab.le (sq_nonneg _)
  have hexp : ∀ r : ℝ, ‖z - (r : ℂ) * p‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * r * (z * starRingEnd ℂ p).re + r ^ 2 * ‖p‖ ^ 2 := fun r => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hexp c] at hsq
  rw [hexp alphaC]
  have hal : 2 * omegaC * alphaC = 4 * omegaC / Real.pi := by unfold alphaC; ring
  have hdiff : (v * ‖p‖ ^ 2 - 2 * omegaC * v * (z * starRingEnd ℂ p).re +
        a * b * (‖z‖ ^ 2 - 2 * alphaC * (z * starRingEnd ℂ p).re + alphaC ^ 2 * ‖p‖ ^ 2)) -
      (-((4 * omegaC / Real.pi - 1) * v + omegaC ^ 2 * v ^ 2 / (a * b)) * ‖p‖ ^ 2) =
      a * b * (‖z‖ ^ 2 - 2 * c * (z * starRingEnd ℂ p).re + c ^ 2 * ‖p‖ ^ 2) := by
    simp only [c]; rw [← hal]; field_simp [hab.ne']; ring
  linarith

/-- Pointwise low-low integrand of `Uint`. -/
private noncomputable def uIntegrand (r s : ℝ) : ℝ :=
  (4 * omegaC / Real.pi - 1) * vFun r s +
    omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s)

private theorem uIntegrand_nonneg (r s : ℝ) : 0 ≤ uIntegrand r s :=
  add_nonneg
    (mul_nonneg (by unfold omegaC; rw [sub_nonneg, one_le_div Real.pi_pos]; linarith [Real.pi_lt_four]) (by unfold vFun; positivity))
    (div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private theorem tIntegrand_integrableOn_and_le {r : ℝ} (hr : 0 < r) :
    let S := {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r}
    IntegrableOn (fun s => aFun s ^ 3 / hFun r s) S volume ∧ Tint r ≤ 4 := by
  intro S
  have hS_m : MeasurableSet S :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_id.add_const r))
  set a0 : ℝ := max (-1 : ℝ) (1 - r)
  have hS_eq : S = Set.Ioo a0 1 := by
    ext s; simp only [S, Set.mem_ofPred_eq, Set.mem_Ioo, a0, max_lt_iff]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by linarith⟩
  have hbound : ∀ s ∈ S, aFun s ^ 3 / hFun r s ≤ (s + r - 1) ^ (-(1 / 2 : ℝ)) := fun s hs => by
    have ha1 : aFun s ≤ 1 := by
      unfold aFun
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])).trans_eq Real.sqrt_one
    have ha3 : aFun s ^ 3 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) ha1
    have hgt : 0 < s + r - 1 := by linarith [hs.2]
    have hh_ge : Real.sqrt (s + r - 1) ≤ hFun r s := by
      unfold hFun
      exact Real.sqrt_le_sqrt (by nlinarith [hs.2])
    calc aFun s ^ 3 / hFun r s ≤ 1 / hFun r s := div_le_div_of_nonneg_right ha3 (Real.sqrt_nonneg _)
      _ ≤ 1 / Real.sqrt (s + r - 1) :=
          div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hgt) hh_ge
      _ = (s + r - 1) ^ (-(1 / 2 : ℝ)) := by
          rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hgt.le]
  have hshift_int : IntegrableOn (fun s => (s + r - 1) ^ (-(1 / 2 : ℝ))) S volume := by
    by_cases hle : a0 < 1
    · have hlo : 0 ≤ a0 + r - 1 := by dsimp [a0]; linarith [le_max_right (-1 : ℝ) (1 - r)]
      have hhi : 1 + r - 1 ≤ a0 + r - 1 + 2 := by dsimp [a0]; linarith [le_max_left (-1 : ℝ) (1 - r)]
      have hi0 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 2) volume :=
        integrableOn_Ioo_rpow_of_lt (by norm_num : -(1 : ℝ) < -(1 / 2)) (by norm_num)
      have h1 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioo (a0 + r - 1) (r)) volume := by
        -- Use `∫_0^r` shifted by `s ↦ s + r - 1`.
        have : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 r) volume :=
          integrableOn_Ioo_rpow_of_lt (by norm_num : -(1 : ℝ) < -(1 / 2)) hr
        exact this.mono_set (Set.Ioo_subset_Ioo_left hlo)
      rw [hS_eq]
      have hcomp := (measurePreserving_add_right volume (r - 1)).integrableOn_comp_preimage
        (Homeomorph.addRight (r - 1)).measurableEmbedding (s := Set.Ioo (a0 + r - 1) r)
        (f := fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
      have hpre : (fun s : ℝ => s + (r - 1)) ⁻¹' Set.Ioo (a0 + r - 1) r = Set.Ioo a0 1 := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hpre] at hcomp
      exact (hcomp.mpr h1).congr_fun (fun s _ => by
        change (s + (r - 1)) ^ (-(1 / 2 : ℝ)) = (s + r - 1) ^ (-(1 / 2 : ℝ))
        congr 1; ring) measurableSet_Ioo
    · have hemp : S = ∅ := by rw [hS_eq, Set.Ioo_eq_empty hle]
      rw [hemp]; exact integrableOn_empty
  have hT_int : IntegrableOn (fun s => aFun s ^ 3 / hFun r s) S volume :=
    hshift_int.mono'
      (((by unfold aFun; fun_prop : Continuous fun s : ℝ => aFun s ^ 3).measurable.div
        (by unfold hFun; fun_prop : Continuous fun s : ℝ => hFun r s).measurable).aestronglyMeasurable)
      ((ae_restrict_mem hS_m).mono fun s hs => by
        rw [Real.norm_of_nonneg (by unfold aFun hFun; positivity)]
        exact hbound s hs)
  refine ⟨hT_int, ?_⟩
  unfold Tint
  by_cases hle : a0 < 1
  · have hlo : 0 ≤ a0 + r - 1 := by dsimp [a0]; linarith [le_max_right (-1 : ℝ) (1 - r)]
    have hhi : r - (a0 + r - 1) ≤ 2 := by dsimp [a0]; linarith [le_max_left (-1 : ℝ) (1 - r)]
    have h1 := setIntegral_mono_on hT_int hshift_int hS_m hbound
    have h2 : ∫ s in S, (s + r - 1) ^ (-(1 / 2 : ℝ)) =
        ∫ t in Set.Ioo (a0 + r - 1) r, t ^ (-(1 / 2 : ℝ)) := by
      rw [hS_eq]
      have hc := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun t : ℝ => (Set.Ioo (a0 + r - 1) r).indicator (fun t => t ^ (-(1 / 2 : ℝ))) t) (r - 1)
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo, ← hc]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have hm : s + (r - 1) ∈ Set.Ioo (a0 + r - 1) r ↔ s ∈ Set.Ioo a0 1 := by
        simp only [Set.mem_Ioo]; constructor <;> rintro ⟨u, v⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hs : s ∈ Set.Ioo a0 1
      · simp only [Set.indicator_of_mem hs, Set.indicator_of_mem (hm.mpr hs)]; congr 1; ring
      · simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hm.mp hs)]
    have h3 : ∫ t in Set.Ioo (a0 + r - 1) r, t ^ (-(1 / 2 : ℝ)) =
        2 * Real.sqrt r - 2 * Real.sqrt (a0 + r - 1) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hval := integral_rpow (a := a0 + r - 1) (b := r) (r := -(1 / 2 : ℝ))
        (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2)))
      rw [hval]
      simp only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
    have h4 : Real.sqrt r - Real.sqrt (a0 + r - 1) ≤ Real.sqrt (r - (a0 + r - 1)) := by
      have ha : 0 ≤ Real.sqrt (a0 + r - 1) := Real.sqrt_nonneg _
      have hb : Real.sqrt (r - (a0 + r - 1)) ≥ 0 := Real.sqrt_nonneg _
      have hsq : r ≤ (Real.sqrt (a0 + r - 1) + Real.sqrt (r - (a0 + r - 1))) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hlo, Real.sq_sqrt (by linarith)]; nlinarith [mul_nonneg ha hb]
      nlinarith [Real.sqrt_le_sqrt hsq, Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt (a0 + r - 1) + Real.sqrt (r - (a0 + r - 1)))]
    have h5 : Real.sqrt (r - (a0 + r - 1)) ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith : r - (a0 + r - 1) ≤ 4)).trans (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    linarith
  · have hemp : S = ∅ := by rw [hS_eq, Set.Ioo_eq_empty hle]
    rw [show {s | s ∈ Set.Ioo (-1 : ℝ) 1 ∧ 1 < s + r} = S from rfl, hemp, setIntegral_empty]; norm_num

private theorem uIntegrand_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (uIntegrand r) {s ∈ Set.Ioo (-1 : ℝ) 1 | s + r < 1} volume := by
  set S := {s ∈ Set.Ioo (-1 : ℝ) 1 | s + r < 1}
  have hS_m : MeasurableSet S :=
    measurableSet_Ioo.inter (measurableSet_lt (measurable_id.add_const r) measurable_const)
  by_cases hr2 : 2 ≤ r
  · have hemp : S = ∅ := by
      ext s; simp only [S, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, h2⟩; linarith
    rw [hemp]; exact integrableOn_empty
  push Not at hr2
  have hS_eq : S = Set.Ioo (-1 : ℝ) (1 - r) := by
    ext s; simp only [S, Set.mem_ofPred_eq, Set.mem_Ioo]; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
  have hpart1 : IntegrableOn (fun s => (4 * omegaC / Real.pi - 1) * vFun r s) S volume := by
    refine (integrableOn_const (hs := by rw [hS_eq]; exact measure_Ioo_lt_top.ne)
      (C := |4 * omegaC / Real.pi - 1|) (hC := eNorm_ne_top)).mono'
      ((continuous_const.mul (by unfold vFun aFun bFun; fun_prop)).aestronglyMeasurable)
      ((ae_restrict_mem hS_m).mono fun s _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have ha : 0 ≤ aFun s ∧ aFun s ≤ 1 := ⟨Real.sqrt_nonneg _,
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])).trans_eq Real.sqrt_one⟩
        have hb : 0 ≤ bFun r s ∧ bFun r s ≤ 1 := ⟨Real.sqrt_nonneg _,
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s + r)])).trans_eq Real.sqrt_one⟩
        have hv : 0 ≤ vFun r s ∧ vFun r s ≤ 1 := by
          unfold vFun; constructor <;> nlinarith
        rw [abs_of_nonneg hv.1]; exact mul_le_of_le_one_right (abs_nonneg _) hv.2)
  set c := -r / 2
  have hc1 : -1 < c := by dsimp [c]; linarith
  have hc2 : c < 1 - r := by dsimp [c]; linarith
  have hmid_pos : 0 < (2 - r) / 2 := by linarith
  have hinv_left : IntegrableOn (fun s : ℝ => (1 + s) ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1) c) volume := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 ((2 - r) / 2)) volume :=
      integrableOn_Ioo_rpow_of_lt (by norm_num) hmid_pos
    have hcomp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
      (Homeomorph.addRight (1 : ℝ)).measurableEmbedding (s := Set.Ioo 0 ((2 - r) / 2))
      (f := fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
    have hpre : (fun s : ℝ => s + 1) ⁻¹' Set.Ioo 0 ((2 - r) / 2) = Set.Ioo (-1) c := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioo, c]; constructor <;> rintro ⟨u, v⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hcomp
    exact (hcomp.mpr h0).congr_fun (fun s _ => by dsimp only [Function.comp_def]; congr 1; ring) measurableSet_Ioo
  have hinv_right : IntegrableOn (fun s : ℝ => (1 - r - s) ^ (-(1 / 2 : ℝ))) (Set.Ioo c (1 - r)) volume := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 ((2 - r) / 2)) volume :=
      integrableOn_Ioo_rpow_of_lt (by norm_num) hmid_pos
    have hmp : MeasurePreserving (fun s : ℝ => (1 - r) - s) volume volume := by
      have := (measurePreserving_add_left (volume : Measure ℝ) (1 - r)).comp
        (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, sub_eq_add_neg] using this
    have hcomp := hmp.integrableOn_comp_preimage (Homeomorph.subLeft (1 - r)).measurableEmbedding
      (s := Set.Ioo 0 ((2 - r) / 2)) (f := fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
    have hpre : (fun s : ℝ => (1 - r) - s) ⁻¹' Set.Ioo 0 ((2 - r) / 2) = Set.Ioo c (1 - r) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioo, c]; constructor <;> rintro ⟨u, v⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hcomp
    exact hcomp.mpr h0
  have hbd2 : ∀ s ∈ Set.Ioo (-1 : ℝ) (1 - r),
      omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s) ≤
        omegaC ^ 2 / r * ((1 + s) * (1 - r - s)) ^ (-(1 / 2 : ℝ)) := fun s hs => by
    have ha : 0 ≤ aFun s ∧ aFun s ≤ 1 := ⟨Real.sqrt_nonneg _,
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])).trans_eq Real.sqrt_one⟩
    have hb : 0 ≤ bFun r s ∧ bFun r s ≤ 1 := ⟨Real.sqrt_nonneg _,
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s + r)])).trans_eq Real.sqrt_one⟩
    have hv : 0 ≤ vFun r s ∧ vFun r s ≤ 1 := by unfold vFun; constructor <;> nlinarith
    have hprod_pos : 0 < (1 + s) * (1 - r - s) := mul_pos (by linarith [hs.1]) (by linarith [hs.2])
    have hab_ge : r * Real.sqrt ((1 + s) * (1 - r - s)) ≤ aFun s * bFun r s := by
      unfold aFun bFun
      rw [← Real.sqrt_mul (by nlinarith [hs.1, hs.2]),
        show r * Real.sqrt ((1 + s) * (1 - r - s)) = Real.sqrt (r ^ 2 * ((1 + s) * (1 - r - s))) by
          rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]]
      refine Real.sqrt_le_sqrt ?_
      have h1 : r ≤ 1 - s := by linarith [hs.2]
      have h2 : r ≤ 1 + s + r := by linarith [hs.1]
      have heq : (1 - s ^ 2) * (1 - (s + r) ^ 2) =
          (1 - s) * (1 + s + r) * ((1 + s) * (1 - r - s)) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right (by nlinarith) hprod_pos.le
    calc omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s)
        ≤ omegaC ^ 2 * 1 / (r * Real.sqrt ((1 + s) * (1 - r - s))) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (by nlinarith [hv.1, hv.2]) (sq_nonneg omegaC))
            (mul_pos hr (Real.sqrt_pos.mpr hprod_pos)) hab_ge
      _ = omegaC ^ 2 / r * ((1 + s) * (1 - r - s)) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_one, div_mul_eq_div_div, div_eq_mul_inv (omegaC ^ 2 / r),
            Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le]
  have hpart2_L : IntegrableOn (fun s => omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s))
      (Set.Ioo (-1) c) volume :=
    (hinv_left.const_mul (omegaC ^ 2 / r / Real.sqrt ((2 - r) / 2))).mono'
      (((continuous_const.mul ((by unfold vFun aFun bFun; fun_prop : Continuous fun s => vFun r s).pow 2)).measurable.div
        (by unfold aFun bFun; fun_prop : Continuous fun s => aFun s * bFun r s).measurable).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) : 0 ≤ omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s))]
        refine (hbd2 s ⟨hs.1, hs.2.trans hc2⟩).trans ?_
        have h1 : 0 < 1 + s := by linarith [hs.1]
        have h2 : (2 - r) / 2 ≤ 1 - r - s := by dsimp [c] at hs; linarith [hs.2]
        have hm : Real.sqrt ((2 - r) / 2) * Real.sqrt (1 + s) ≤ Real.sqrt ((1 + s) * (1 - r - s)) := by
          rw [← Real.sqrt_mul hmid_pos.le]; exact Real.sqrt_le_sqrt (by nlinarith)
        rw [Real.rpow_neg (mul_nonneg h1.le (by linarith)), ← Real.sqrt_eq_rpow,
          Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
        have hle := inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hmid_pos) (Real.sqrt_pos.mpr h1)) hm
        rw [show omegaC ^ 2 / r / Real.sqrt ((2 - r) / 2) * (Real.sqrt (1 + s))⁻¹ =
          omegaC ^ 2 / r * (Real.sqrt ((2 - r) / 2) * Real.sqrt (1 + s))⁻¹ by rw [mul_inv]; ring]
        exact mul_le_mul_of_nonneg_left hle (by positivity))
  have hpart2_R : IntegrableOn (fun s => omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s))
      (Set.Ioo c (1 - r)) volume :=
    (hinv_right.const_mul (omegaC ^ 2 / r / Real.sqrt ((2 - r) / 2))).mono'
      (((continuous_const.mul ((by unfold vFun aFun bFun; fun_prop : Continuous fun s => vFun r s).pow 2)).measurable.div
        (by unfold aFun bFun; fun_prop : Continuous fun s => aFun s * bFun r s).measurable).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) : 0 ≤ omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s))]
        refine (hbd2 s ⟨hc1.trans hs.1, hs.2⟩).trans ?_
        have h1 : 0 < 1 - r - s := by linarith [hs.2]
        have h2 : (2 - r) / 2 ≤ 1 + s := by dsimp [c] at hs; linarith [hs.1]
        have hm : Real.sqrt ((2 - r) / 2) * Real.sqrt (1 - r - s) ≤ Real.sqrt ((1 + s) * (1 - r - s)) := by
          rw [← Real.sqrt_mul hmid_pos.le]; exact Real.sqrt_le_sqrt (by nlinarith)
        rw [mul_comm (1 + s), Real.rpow_neg (mul_nonneg h1.le (by linarith)), ← Real.sqrt_eq_rpow,
          Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
        have hm' : Real.sqrt ((2 - r) / 2) * Real.sqrt (1 - r - s) ≤ Real.sqrt ((1 - r - s) * (1 + s)) := by
          rwa [mul_comm (1 - r - s) (1 + s)]
        have hle := inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hmid_pos) (Real.sqrt_pos.mpr h1)) hm'
        rw [show omegaC ^ 2 / r / Real.sqrt ((2 - r) / 2) * (Real.sqrt (1 - r - s))⁻¹ =
          omegaC ^ 2 / r * (Real.sqrt ((2 - r) / 2) * Real.sqrt (1 - r - s))⁻¹ by rw [mul_inv]; ring]
        exact mul_le_mul_of_nonneg_left hle (by positivity))
  have hpart2 : IntegrableOn (fun s => omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s)) S volume := by
    rw [hS_eq]
    have hsub : Set.Ioo (-1 : ℝ) (1 - r) =ᵐ[volume] Set.Ioo (-1) c ∪ Set.Ioo c (1 - r) := by
      have : Set.Ioo (-1 : ℝ) (1 - r) \ (Set.Ioo (-1) c ∪ Set.Ioo c (1 - r)) = {c} := by
        ext s; simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hno⟩; push Not at hno
          exact le_antisymm (not_lt.mp (fun hlt => (hno.2 hlt).not_gt h2)) (hno.1 h1)
        · rintro rfl; exact ⟨⟨hc1, hc2⟩, by simp⟩
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [this, Real.volume_singleton]
      · refine measure_mono_null (fun s hs => ?_) measure_empty
        exfalso; rcases hs.1 with h | h
        · exact hs.2 ⟨h.1, h.2.trans hc2⟩
        · exact hs.2 ⟨hc1.trans h.1, h.2⟩
    exact (hpart2_L.union hpart2_R).congr_set_ae hsub
  exact (hpart1.add hpart2).congr_fun (fun _ _ => rfl) hS_m

private theorem Uint_le_const {r : ℝ} (hr : 0 ≤ r) :
    Uint r ≤ 4 * (cC + |b2C| + |b3C|) := by
  by_cases hr0 : r = 0
  · subst hr0
    have h0 : Uint 0 = 0 := by
      unfold Uint
      have hm : MeasurableSet {s ∈ Set.Ioo (-1 : ℝ) 1 | s + 0 < 1} :=
        measurableSet_Ioo.inter (measurableSet_lt (measurable_id.add_const 0) measurable_const)
      rw [setIntegral_congr_fun hm (g := fun _ => (0 : ℝ)) fun s _ => by
        simp [uIntegrand, vFun, bFun, aFun, add_zero, sub_self, zero_pow two_ne_zero], integral_zero]
    rw [h0]; unfold cC; positivity
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hr2 : 2 ≤ r
  · rw [Uint_eq_zero_of_ge_two hr2]; unfold cC; positivity
  push Not at hr2
  set w : ℝ := r / 2
  have hw0 : 0 < w := by dsimp [w]; linarith
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have h := Uint_div_sq_le_poly hw0 hw1
  rw [show 2 * w = r by dsimp [w]; ring] at h
  have hmul := (div_le_iff₀ (sq_pos_of_pos hr_pos)).mp h
  have hlog : w * (-Real.log w) ≤ 1 := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hw0)
    rw [Real.log_inv] at hl
    have := mul_le_mul_of_nonneg_left hl hw0.le
    have hinv : w * (w⁻¹ - 1) = 1 - w := by field_simp [hw0.ne']
    linarith
  have hc_nn : 0 ≤ cC := by unfold cC; norm_num
  have hl0 : 0 ≤ 1 - w := by linarith
  have hl1 : 1 - w ≤ 1 := by linarith
  have hterm1 : cC * (w ^ 2 * (-Real.log w - (1 - w))) ≤ cC := by
    have h1 : w ^ 2 * (-Real.log w - (1 - w)) ≤ w ^ 2 * (-Real.log w) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w)
    have h2 : w ^ 2 * (-Real.log w) ≤ w * (-Real.log w) := by
      have hln : 0 ≤ -Real.log w := neg_nonneg.mpr (Real.log_nonpos hw0.le hw1)
      nlinarith
    nlinarith
  have hterm2 : b2C * (1 - w) ^ 2 * w ^ 2 ≤ |b2C| := by
    calc b2C * (1 - w) ^ 2 * w ^ 2 ≤ |b2C| * ((1 - w) ^ 2 * w ^ 2) := by
          have := le_abs_self b2C; nlinarith [mul_nonneg (sq_nonneg (1 - w)) (sq_nonneg w)]
      _ ≤ |b2C| * 1 := mul_le_mul_of_nonneg_left
          (mul_le_one₀ (pow_le_one₀ hl0 hl1) (sq_nonneg _) (pow_le_one₀ hw0.le hw1)) (abs_nonneg _)
      _ = |b2C| := mul_one _
  have hterm3 : b3C * (1 - w) ^ 3 * w ^ 2 ≤ |b3C| := by
    calc b3C * (1 - w) ^ 3 * w ^ 2 ≤ |b3C| * ((1 - w) ^ 3 * w ^ 2) := by
          have := le_abs_self b3C; nlinarith [mul_nonneg (pow_nonneg hl0 3) (sq_nonneg w)]
      _ ≤ |b3C| * 1 := mul_le_mul_of_nonneg_left
          (mul_le_one₀ (pow_le_one₀ hl0 hl1) (sq_nonneg _) (pow_le_one₀ hw0.le hw1)) (abs_nonneg _)
      _ = |b3C| := mul_one _
  have hr_eq : r ^ 2 = 4 * w ^ 2 := by dsimp [w]; ring
  rw [hr_eq] at hmul
  linarith

/-- Pair form of the low-low `Uint` weight. -/
noncomputable def uIntegrand_pair {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (4 * omegaC / Real.pi - 1) * ((cWt p.1 - cWt p.2) ^ 2 / 2) +
    omegaC ^ 2 * ((cWt p.1 - cWt p.2) ^ 2 / 2) ^ 2 / (cWt p.1 * cWt p.2)

set_option maxHeartbeats 400000 in
/-- Exact Tonelli/Fubini coordinate evaluation of the `κ V - U - β T` integrals over
`B₁ × B₁` and `B₁ × B₁ᶜ`! -/
private theorem Fint_pair_integral_eq_succ {k : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    let B₁ : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball 0 1
    let gLow (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
      uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2
    let gV (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
      cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2
    let gT (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
      (cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2
    IntegrableOn gLow (B₁ ×ˢ B₁) volume ∧
    IntegrableOn gV (B₁ ×ˢ {ζ | 1 < ‖ζ‖}) volume ∧
    IntegrableOn gT (B₁ ×ˢ B₁ᶜ) volume ∧
    (∫ p in B₁ ×ˢ B₁, -gLow p) + (∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖}, kappaC * gV p) -
        (∫ p in B₁ ×ˢ B₁ᶜ, betaC * gT p) =
      ∫ δ : EuclideanSpace ℝ (Fin (k + 1)), ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
  intro B₁ gLow gV gT
  have hχ_neg : ∀ δ, ‖chiHat D (-δ)‖ = ‖chiHat D δ‖ := fun δ => by
    unfold chiHat fourierBar; rw [← Complex.norm_conj, ← integral_conj]
    refine congrArg norm (integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only; rw [map_mul, inner_neg_left, ← Complex.exp_conj]
    by_cases hy : y ∈ D
    · simp only [Set.indicator_of_mem hy, map_one, mul_one]; congr 1
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    · simp [Set.indicator_of_notMem hy]
  -- Concrete evaluation for each of the 3 nonnegative kernels (`gLow`, `gV`, `gT`).
  have hbase_eval : ∀ (H : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
      (S : Set (EuclideanSpace ℝ (Fin (k + 1))))
      (φ : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (C : ℝ),
      Measurable H → MeasurableSet S → (∀ p, 0 ≤ H p) → 0 ≤ C →
      (∀ r s, 0 ≤ φ r s) → Measurable (Function.uncurry φ) → Measurable Φ →
      (∀ r, 0 < r → ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (φ r s) = ENNReal.ofReal (Φ r)) →
      (∀ r, 0 ≤ r → 0 ≤ Φ r ∧ Φ r ≤ C) →
      (∀ (δ : EuclideanSpace ℝ (Fin (k + 1))) (hδ : δ ≠ 0)
        (y : EuclideanSpace ℝ (Fin k)) (hy : ‖y‖ < 1) (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 1),
        let elast : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (Fin.last k) 1
        let u := (‖δ‖)⁻¹ • δ
        let U := householderEquiv elast u (by simp [elast]) (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hδ)])
        let ξ := U (euclSnocEquiv k (y, Real.sqrt (1 - ‖y‖ ^ 2) * s))
        S.indicator (fun ζ => H (ξ, ζ)) (ξ + δ) =
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 2 * φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) s * ‖chiHat D δ‖ ^ 2) →
      IntegrableOn H (B₁ ×ˢ S) volume ∧
      ∫ p in B₁ ×ˢ S, H p = ∫ δ : EuclideanSpace ℝ (Fin (k + 1)), ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
    intro H S φ Φ C hHm hSm hHnn hC hφnn hφm hΦ_m hΦ_eq hΦ_bd hfiber
    have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
    have hlin : ∫⁻ p in B₁ ×ˢ S, ENNReal.ofReal (H p) =
        ∫⁻ δ : EuclideanSpace ℝ (Fin (k + 1)),
          ENNReal.ofReal (‖chiHat D δ‖ ^ 2) *
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
            ENNReal.ofReal (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) := by
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))).restrict (B₁ ×ˢ S) =
          (volume.restrict B₁).prod (volume.restrict S) := by rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [hvol]
      change ∫⁻ p, (ENNReal.ofReal ∘ H) p ∂((volume.restrict B₁).prod (volume.restrict S)) = _
      rw [MeasureTheory.lintegral_prod _ (ENNReal.measurable_ofReal.comp hHm).aemeasurable]
      have hshift : ∀ ξ : EuclideanSpace ℝ (Fin (k + 1)),
          ∫⁻ ζ in S, ENNReal.ofReal (H (ξ, ζ)) =
          ∫⁻ δ : EuclideanSpace ℝ (Fin (k + 1)), ENNReal.ofReal (S.indicator (fun ζ => H (ξ, ζ)) (ξ + δ)) := fun ξ => by
        rw [← lintegral_indicator hSm, ← lintegral_add_left_eq_self (μ := volume)
          (fun ζ => S.indicator (fun ζ => ENNReal.ofReal (H (ξ, ζ))) ζ) ξ]
        refine lintegral_congr fun δ => ?_
        by_cases h : ξ + δ ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
      conv_lhs =>
        arg 2; ext ξ
        dsimp only [Function.comp_apply]
        rw [hshift ξ]
      have hsw_m : AEMeasurable (Function.uncurry fun ξ δ =>
          ENNReal.ofReal (S.indicator (fun ζ => H (ξ, ζ)) (ξ + δ))) ((volume.restrict B₁).prod volume) :=
        (ENNReal.measurable_ofReal.comp ((hHm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).indicator
          (measurableSet_preimage (measurable_fst.add measurable_snd) hSm))).aemeasurable
      rw [MeasureTheory.lintegral_lintegral_swap hsw_m]
      refine lintegral_congr_ae ?_
      have hne0 : ∀ᵐ δ : EuclideanSpace ℝ (Fin (k + 1)) ∂volume, δ ≠ 0 := by
        rw [ae_iff]
        have heq : {δ : EuclideanSpace ℝ (Fin (k + 1)) | ¬ δ ≠ 0} = {0} := by ext δ; simp
        rw [heq]; exact measure_singleton (0 : EuclideanSpace ℝ (Fin (k + 1)))
      filter_upwards [hne0] with δ hδ
      let elast : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (Fin.last k) 1
      let u := (‖δ‖)⁻¹ • δ
      let U := householderEquiv elast u (by simp [elast]) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hδ)])
      let fδ (ξ : EuclideanSpace ℝ (Fin (k + 1))) : ENNReal :=
        ENNReal.ofReal (S.indicator (fun ζ => H (ξ, ζ)) (ξ + δ))
      rw [← lintegral_indicator hB_m,
        ← U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding (B₁.indicator fδ),
        ← (euclSnocEquiv_measurePreserving k).lintegral_comp_emb (euclSnocEquiv k).measurableEmbedding
          (fun ξ => B₁.indicator fδ (U ξ))]
      have hprod_m : AEMeasurable (Function.uncurry fun y t =>
          B₁.indicator fδ (U (euclSnocEquiv k (y, t)))) (volume.prod volume) :=
        ((ENNReal.measurable_ofReal.comp ((hHm.comp (measurable_id.prodMk (measurable_id.add_const δ))).indicator
          (measurableSet_preimage (measurable_id.add_const δ) hSm))).indicator hB_m |>.comp
          (U.continuous.measurable.comp (euclSnocEquiv k).measurable)).aemeasurable
      change ∫⁻ a : EuclideanSpace ℝ (Fin k) × ℝ,
          Function.uncurry (fun y t => B₁.indicator fδ (U (euclSnocEquiv k (y, t)))) a ∂volume.prod volume = _
      rw [MeasureTheory.lintegral_prod _ hprod_m, ← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1
      · rw [Set.indicator_of_mem hy]
        have hyn : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        set K : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
        have hK_pos : 0 < K := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
        have hK_sq : K ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
        have hchg : ∫⁻ t : ℝ, B₁.indicator fδ (U (euclSnocEquiv k (y, t))) =
            ENNReal.ofReal K * ∫⁻ s : ℝ, B₁.indicator fδ (U (euclSnocEquiv k (y, K * s))) := by
          let eK := (Homeomorph.smul (α := ℝ) (isUnit_iff_ne_zero.mpr hK_pos.ne').unit).toMeasurableEquiv
          have h1 := MeasureTheory.lintegral_map_equiv
            (fun t : ℝ => B₁.indicator fδ (U (euclSnocEquiv k (y, t)))) eK (μ := volume)
          change ∫⁻ t : ℝ, B₁.indicator fδ (U (euclSnocEquiv k (y, t))) ∂(Measure.map (K • ·) volume) =
            ∫⁻ s : ℝ, B₁.indicator fδ (U (euclSnocEquiv k (y, K * s))) ∂volume at h1
          rw [Measure.map_addHaar_smul volume hK_pos.ne', Module.finrank_self, pow_one,
            lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr hK_pos)] at h1
          rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hK_pos.le, mul_inv_cancel₀ hK_pos.ne',
            ENNReal.ofReal_one, one_mul]
        dsimp only [Function.uncurry]
        rw [hchg]
        have hs_eq : ∫⁻ s : ℝ, B₁.indicator fδ (U (euclSnocEquiv k (y, K * s))) =
            ENNReal.ofReal (K ^ 2 * ‖chiHat D δ‖ ^ 2) *
              ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (φ (‖δ‖ / K) s) := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun s => ?_
          have hmem : U (euclSnocEquiv k (y, K * s)) ∈ B₁ ↔ s ∈ Set.Ioo (-1 : ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, U.norm_map, ← sq_lt_one_iff₀ (norm_nonneg _),
              euclSnocEquiv_norm_sq, mul_pow, hK_sq]
            constructor
            · intro h; have : s ^ 2 < 1 := by nlinarith
              exact abs_lt.mp (by nlinarith [sq_abs s])
            · intro h; have h1 : s ^ 2 < 1 := by nlinarith [h.1, h.2]
              have h2 : K ^ 2 * s ^ 2 < K ^ 2 := by nlinarith [sq_pos_of_pos hK_pos]
              have h3 : ‖y‖ ^ 2 + K ^ 2 * s ^ 2 = 1 - K ^ 2 + K ^ 2 * s ^ 2 := by linarith [hK_sq]
              change ‖y‖ ^ 2 + (1 - ‖y‖ ^ 2) * s ^ 2 < 1
              rw [← hK_sq]; linarith [h2, h3]
          by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
          · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs]
            dsimp only [fδ]; rw [hfiber δ hδ y hyn s hs,
              ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs, mul_zero]
        rw [hs_eq, hΦ_eq (‖δ‖ / K) (div_pos (norm_pos_iff.mpr hδ) hK_pos),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ 2 * ‖chiHat D δ‖ ^ 2),
          ← ENNReal.ofReal_mul hK_pos.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hyn : 1 ≤ ‖y‖ := by rw [Metric.mem_ball, dist_zero_right, not_lt] at hy; exact hy
        have hz : ∀ t : ℝ, B₁.indicator fδ (U (euclSnocEquiv k (y, t))) = 0 := fun t => by
          have hnot : U (euclSnocEquiv k (y, t)) ∉ B₁ := by
            rw [Metric.mem_ball, dist_zero_right, U.norm_map, not_lt, ← one_le_sq_iff₀ (norm_nonneg _),
              euclSnocEquiv_norm_sq]; nlinarith [sq_nonneg t]
          exact Set.indicator_of_notMem hnot _
        dsimp only [Function.uncurry]; simp_rw [hz]; exact lintegral_zero
    have hfin : ∫⁻ p in B₁ ×ˢ S, ENNReal.ofReal (H p) < ⊤ := by
      rw [hlin]
      have hle : ∫⁻ δ, ENNReal.ofReal (‖chiHat D δ‖ ^ 2) *
            ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
              ENNReal.ofReal (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) ≤
          ENNReal.ofReal (C * unitBallVolume k) * ∫⁻ δ, ENNReal.ofReal (‖chiHat D δ‖ ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun δ => ?_
        rw [mul_comm (ENNReal.ofReal (C * unitBallVolume k))]
        gcongr
        calc ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
                ENNReal.ofReal (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))
            ≤ ∫⁻ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, ENNReal.ofReal C :=
              lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by
                have h1 : Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 ≤ 1 :=
                  pow_le_one₀ (Real.sqrt_nonneg _)
                    ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one)
                exact (mul_le_of_le_one_left (hΦ_bd _ (by positivity)).1 h1).trans (hΦ_bd _ (by positivity)).2)
          _ = ENNReal.ofReal (C * unitBallVolume k) := by
              rw [setLIntegral_const, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
                ← ENNReal.ofReal_mul hC]; rfl
      refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      have hi := (chiHat_norm_sq_integrable hD hD_fin).hasFiniteIntegral
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp hi
    have hH_int : IntegrableOn H (B₁ ×ˢ S) volume :=
      ⟨hHm.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hHnn)).mpr hfin⟩
    refine ⟨hH_int, ?_⟩
    have hsq_m : Measurable (fun y : EuclideanSpace ℝ (Fin k) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
    have hin_eq : ∀ δ : EuclideanSpace ℝ (Fin (k + 1)),
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          ENNReal.ofReal (Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) =
        ENNReal.ofReal (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) := fun δ => by
      have hpt_bd : ∀ y : EuclideanSpace ℝ (Fin k),
          ‖Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))‖ ≤ C := fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (hΦ_bd _ (by positivity)).1)]
        have h1 : Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 ≤ 1 :=
          pow_le_one₀ (Real.sqrt_nonneg _)
            ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one)
        exact (mul_le_of_le_one_left (hΦ_bd _ (by positivity)).1 h1).trans (hΦ_bd _ (by positivity)).2
      have hi : IntegrableOn (fun y : EuclideanSpace ℝ (Fin k) =>
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) (Metric.ball 0 1) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C) (hC := eNorm_ne_top)).mono'
          (((hsq_m.pow_const 3).mul (hΦ_m.comp (measurable_const.div hsq_m))).aestronglyMeasurable)
          (Eventually.of_forall hpt_bd)
      exact (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun y => mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (hΦ_bd _ (by positivity)).1)).symm
    have houter_nn : ∀ δ : EuclideanSpace ℝ (Fin (k + 1)),
        0 ≤ ‖chiHat D δ‖ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) := fun δ =>
      mul_nonneg (sq_nonneg _) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
        mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (hΦ_bd _ (by positivity)).1)
    have houter_m : Measurable (fun δ : EuclideanSpace ℝ (Fin (k + 1)) =>
        ‖chiHat D δ‖ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) :=
      (((chiHat_continuous hD hD_fin).norm.pow 2).measurable).mul
        (StronglyMeasurable.integral_prod_right
          (ν := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1))
          (f := fun δ y => Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))
          ((((hsq_m.comp measurable_snd).pow_const 3).mul
            (hΦ_m.comp ((continuous_norm.measurable.comp measurable_fst).div
              (hsq_m.comp measurable_snd)))).stronglyMeasurable)).measurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hHnn) hHm.aestronglyMeasurable, hlin,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall houter_nn) houter_m.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun δ => ?_
    rw [hin_eq δ, ← ENNReal.ofReal_mul (sq_nonneg _)]
  -- Apply `hbase_eval` to `gLow`, `gV`, `gT`!
  have hfiber_geom : ∀ (δ : EuclideanSpace ℝ (Fin (k + 1))) (hδ : δ ≠ 0)
      (y : EuclideanSpace ℝ (Fin k)) (hy : ‖y‖ < 1) (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 1),
      let r := ‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)
      let elast : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (Fin.last k) 1
      let u := (‖δ‖)⁻¹ • δ
      let U := householderEquiv elast u (by simp [elast]) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hδ)])
      let ξ := U (euclSnocEquiv k (y, Real.sqrt (1 - ‖y‖ ^ 2) * s))
      cWt ξ = Real.sqrt (1 - ‖y‖ ^ 2) * aFun s ∧
      ‖chiHat D (ξ - (ξ + δ))‖ = ‖chiHat D δ‖ ∧
      ((ξ + δ ∈ B₁) ↔ s + r < 1) ∧
      ((ξ + δ ∈ B₁ᶜ) ↔ 1 ≤ s + r) ∧
      ((1 < ‖ξ + δ‖) ↔ 1 < s + r) ∧
      (s + r < 1 → cWt (ξ + δ) = Real.sqrt (1 - ‖y‖ ^ 2) * bFun r s) ∧
      (1 < s + r → sWt (ξ + δ) = Real.sqrt (1 - ‖y‖ ^ 2) * hFun r s) ∧
      (s + r = 1 → sWt (ξ + δ) = 0) := by
    intro δ hδ y hy s hs r elast u U ξ
    set K := Real.sqrt (1 - ‖y‖ ^ 2)
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
    have hK_sq : K ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
    have hξ_norm : ‖ξ‖ ^ 2 = ‖y‖ ^ 2 + K ^ 2 * s ^ 2 := by
      dsimp only [ξ]; rw [U.norm_map, euclSnocEquiv_norm_sq, mul_pow]
    have hξδ : ξ + δ = U (euclSnocEquiv k (y, K * (s + r))) := by
      have hδ_eq : δ = U (‖δ‖ • elast) := by
        rw [map_smul, householderEquiv_apply]; dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hδ), one_smul]
      rw [hδ_eq, ← map_add]; congr 1
      rw [euclSnocEquiv_apply, euclSnocEquiv_apply]; ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hs : (EuclideanSpace.single (Fin.last k) (1 : ℝ)).ofLp (Fin.last k) = 1 := by simp [EuclideanSpace.single]
        simp only [elast, Pi.add_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Fin.snoc_last, mul_add, r, hs, mul_one]
        congr 1; exact (mul_div_cancel₀ ‖δ‖ hK_pos.ne').symm
      · simp [elast, Fin.snoc_castSucc, Fin.castSucc_ne_last i]
    have hξδ_norm : ‖ξ + δ‖ ^ 2 = ‖y‖ ^ 2 + K ^ 2 * (s + r) ^ 2 := by
      rw [hξδ, U.norm_map, euclSnocEquiv_norm_sq, mul_pow]
    have hsr_gt : -1 < s + r := by linarith [hs.1, div_pos (norm_pos_iff.mpr hδ) hK_pos]
    have hin : ξ + δ ∈ B₁ ↔ s + r < 1 := by
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _), hξδ_norm]
      constructor
      · intro h; have : (s + r) ^ 2 < 1 := by nlinarith [hK_sq]
        have hab := abs_lt.mp (by nlinarith [sq_abs (s + r)] : |s + r| < 1)
        exact hab.2
      · intro h
        have hK2_pos : 0 < K ^ 2 := sq_pos_of_pos hK_pos
        have hsr_sq : (s + r) ^ 2 < 1 := by nlinarith [hsr_gt, h]
        have hmul : K ^ 2 * (s + r) ^ 2 < K ^ 2 * 1 := mul_lt_mul_of_pos_left hsr_sq hK2_pos
        nlinarith [hK_sq]
    have hgt1 : 1 < ‖ξ + δ‖ ↔ 1 < s + r := by
      rw [← one_lt_sq_iff₀ (norm_nonneg _), hξδ_norm]
      constructor
      · intro h; have : 1 < (s + r) ^ 2 := by nlinarith [hK_sq]
        exact by nlinarith [hsr_gt, this]
      · intro h
        have hK2_pos : 0 < K ^ 2 := sq_pos_of_pos hK_pos
        have hsr_sq : 1 < (s + r) ^ 2 := by nlinarith [h]
        have hmul : K ^ 2 * 1 < K ^ 2 * (s + r) ^ 2 := mul_lt_mul_of_pos_left hsr_sq hK2_pos
        nlinarith [hK_sq]
    refine ⟨?_, ?_, hin, by rw [Set.mem_compl_iff, hin, not_lt], hgt1, ?_, ?_, ?_⟩
    · unfold cWt aFun
      rw [hξ_norm, show 1 - (‖y‖ ^ 2 + K ^ 2 * s ^ 2) = K ^ 2 * (1 - s ^ 2) by nlinarith [hK_sq],
        max_eq_left (mul_nonneg (sq_nonneg _) (by nlinarith [hs.1, hs.2])),
        Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_pos.le]
    · rw [show ξ - (ξ + δ) = -δ by abel, hχ_neg]
    · intro hlt; unfold cWt bFun
      rw [hξδ_norm, show 1 - (‖y‖ ^ 2 + K ^ 2 * (s + r) ^ 2) = K ^ 2 * (1 - (s + r) ^ 2) by nlinarith [hK_sq],
        max_eq_left (mul_nonneg (sq_nonneg _) (by nlinarith [hsr_gt, hlt])),
        Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_pos.le]
    · intro hgt; unfold sWt hFun
      rw [hξδ_norm, show (‖y‖ ^ 2 + K ^ 2 * (s + r) ^ 2) - 1 = K ^ 2 * ((s + r) ^ 2 - 1) by nlinarith [hK_sq],
        max_eq_left (mul_nonneg (sq_nonneg _) (by nlinarith [hgt])),
        Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_pos.le]
    · intro heq; unfold sWt
      rw [hξδ_norm, heq]; simp [hK_sq]
  have hchi_m : Measurable (fun p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)) =>
      ‖chiHat D (p.1 - p.2)‖ ^ 2) :=
    (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2).measurable
  have hcWt_m : Measurable (cWt (m := k + 1)) := cWt_continuous.measurable
  have hsWt_m : Measurable (sWt (m := k + 1)) :=
    (Real.continuous_sqrt.comp ((continuous_norm.pow 2 |>.sub continuous_const).max continuous_const)).measurable
  -- Measurability of `Vint`, `Tint`, `Uint`
  have hVm : Measurable Vint := by
    have heq : Vint = fun r => ∫ s in Set.Ioo (-1 : ℝ) 1, if 1 < s + r then aFun s ^ 2 else 0 :=
      funext fun r => by
        unfold Vint
        have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r}) :=
          measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_id.add continuous_const)).measurableSet
        rw [show {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r} = Set.Ioo (-1 : ℝ) 1 ∩ {s | 1 < s + r} from rfl,
          ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (Eventually.of_forall fun s => by
          by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
          · by_cases h2 : 1 < s + r
            · rw [Set.indicator_of_mem (show s ∈ Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r} from ⟨hs, h2⟩),
                Set.indicator_of_mem hs, if_pos h2]
            · rw [Set.indicator_of_notMem (by simp [h2]), Set.indicator_of_mem hs, if_neg h2]
          · rw [Set.indicator_of_notMem (by simp [hs]), Set.indicator_of_notMem hs])
    rw [heq]
    exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (f := fun r s => if 1 < s + r then aFun s ^ 2 else 0)
      (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.add measurable_fst))
        (by unfold aFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 ^ 2).measurable measurable_const).stronglyMeasurable).measurable
  have hTm : Measurable Tint := by
    have heq : Tint = fun r => ∫ s in Set.Ioo (-1 : ℝ) 1, if 1 < s + r then aFun s ^ 3 / hFun r s else 0 :=
      funext fun r => by
        unfold Tint
        have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r}) :=
          measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_id.add continuous_const)).measurableSet
        rw [show {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r} = Set.Ioo (-1 : ℝ) 1 ∩ {s | 1 < s + r} from rfl,
          ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (Eventually.of_forall fun s => by
          by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
          · by_cases h2 : 1 < s + r
            · rw [Set.indicator_of_mem (show s ∈ Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r} from ⟨hs, h2⟩),
                Set.indicator_of_mem hs, if_pos h2]
            · rw [Set.indicator_of_notMem (by simp [h2]), Set.indicator_of_mem hs, if_neg h2]
          · rw [Set.indicator_of_notMem (by simp [hs]), Set.indicator_of_notMem hs])
    rw [heq]
    have hTm_meas : Measurable (Function.uncurry fun r s => if 1 < s + r then aFun s ^ 3 / hFun r s else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_snd.add measurable_fst))
        ((by unfold aFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 ^ 3).measurable.div
          (by unfold hFun; fun_prop : Continuous fun q : ℝ × ℝ => hFun q.1 q.2).measurable) measurable_const
    exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      hTm_meas.stronglyMeasurable).measurable
  have hUm : Measurable Uint := by
    have heq : Uint = fun r => ∫ s in Set.Ioo (-1 : ℝ) 1, if s + r < 1 then uIntegrand r s else 0 :=
      funext fun r => by
        unfold Uint uIntegrand
        have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | s + r < 1}) :=
          measurableSet_Ioo.inter (isOpen_lt (continuous_id.add continuous_const) continuous_const).measurableSet
        rw [show {s ∈ Set.Ioo (-1 : ℝ) 1 | s + r < 1} = Set.Ioo (-1 : ℝ) 1 ∩ {s | s + r < 1} from rfl,
          ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (Eventually.of_forall fun s => by
          by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
          · by_cases h2 : s + r < 1
            · rw [Set.indicator_of_mem (show s ∈ Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | s + r < 1} from ⟨hs, h2⟩),
                Set.indicator_of_mem hs, if_pos h2]
            · rw [Set.indicator_of_notMem (by simp [h2]), Set.indicator_of_mem hs, if_neg h2]
          · rw [Set.indicator_of_notMem (by simp [hs]), Set.indicator_of_notMem hs])
    rw [heq]
    have hv_m : Measurable (fun q : ℝ × ℝ => vFun q.1 q.2) :=
      (by unfold vFun aFun bFun; fun_prop : Continuous fun q : ℝ × ℝ => vFun q.1 q.2).measurable
    have hab_m : Measurable (fun q : ℝ × ℝ => aFun q.2 * bFun q.1 q.2) :=
      (by unfold aFun bFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 * bFun q.1 q.2).measurable
    exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (f := fun r s => if s + r < 1 then uIntegrand r s else 0)
      (Measurable.ite (measurableSet_lt (measurable_snd.add measurable_fst) measurable_const)
        ((measurable_const.mul hv_m).add ((measurable_const.mul (hv_m.pow_const 2)).div hab_m)) measurable_const).stronglyMeasurable).measurable
  -- Apply `hbase_eval` to `gLow`
  have hLow := hbase_eval gLow B₁ (fun r s => if s + r < 1 then uIntegrand r s else 0) Uint
    (4 * (cC + |b2C| + |b3C|))
    (by
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)) =>
          (cWt p.1 - cWt p.2) ^ 2 / 2) := (((hcWt_m.comp measurable_fst).sub (hcWt_m.comp measurable_snd)).pow_const 2).div_const 2
      exact (((measurable_const.mul h1).add ((measurable_const.mul (h1.pow_const 2)).div
        ((hcWt_m.comp measurable_fst).mul (hcWt_m.comp measurable_snd)))).mul hchi_m))
    Metric.isOpen_ball.measurableSet
    (fun p => mul_nonneg (add_nonneg
      (mul_nonneg (by unfold omegaC; rw [sub_nonneg, one_le_div Real.pi_pos]; linarith [Real.pi_lt_four]) (by positivity))
      (div_nonneg (by positivity) (mul_nonneg (cWt_nonneg _) (cWt_nonneg _)))) (sq_nonneg _))
    (by unfold cC; positivity)
    (fun r s => by split_ifs; exact uIntegrand_nonneg r s; exact le_rfl)
    (by
      have hv_m : Measurable (fun q : ℝ × ℝ => vFun q.1 q.2) :=
        (by unfold vFun aFun bFun; fun_prop : Continuous fun q : ℝ × ℝ => vFun q.1 q.2).measurable
      have hab_m : Measurable (fun q : ℝ × ℝ => aFun q.2 * bFun q.1 q.2) :=
        (by unfold aFun bFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 * bFun q.1 q.2).measurable
      exact Measurable.ite (measurableSet_lt (measurable_snd.add measurable_fst) measurable_const)
        ((measurable_const.mul hv_m).add ((measurable_const.mul (hv_m.pow_const 2)).div hab_m)) measurable_const)
    hUm
    (fun r hr => by
      have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | s + r < 1}) :=
        measurableSet_Ioo.inter (isOpen_lt (continuous_id.add continuous_const) continuous_const).measurableSet
      have hi : IntegrableOn (fun s => if s + r < 1 then uIntegrand r s else 0) (Set.Ioo (-1 : ℝ) 1) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioo]
        have := (uIntegrand_integrableOn hr).integrable_indicator hm1
        exact this.congr (Eventually.of_forall fun s => by
          by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
          · rw [Set.indicator_of_mem hs]; by_cases h2 : s + r < 1
            · simp only [Set.indicator, Set.mem_setOf_eq, hs, true_and, h2, ↓reduceIte]
            · simp only [Set.indicator, Set.mem_setOf_eq, hs, true_and, h2, ↓reduceIte]
          · simp only [Set.indicator, Set.mem_setOf_eq, hs, false_and, ↓reduceIte])
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => by
        dsimp only; split_ifs; exact uIntegrand_nonneg r s; exact le_rfl)]
      congr 1; unfold Uint uIntegrand
      rw [show {s ∈ Set.Ioo (-1 : ℝ) 1 | s + r < 1} = Set.Ioo (-1 : ℝ) 1 ∩ {s | s + r < 1} from rfl,
        ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (Eventually.of_forall fun s => by by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [Set.indicator, hs]))
    (fun r hr => ⟨setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt (measurable_id.add_const r) measurable_const))
        fun s _ => uIntegrand_nonneg r s, Uint_le_const hr⟩)
    (fun δ hδ y hy s hs => by
      have ⟨h1, h2, h3, _, _, h5, _, _⟩ := hfiber_geom δ hδ y hy s hs
      set K := Real.sqrt (1 - ‖y‖ ^ 2)
      have hK_pos : 0 < K := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
      by_cases hlt : s + ‖δ‖ / K < 1
      · simp only [Set.indicator_of_mem (h3.mpr hlt), if_pos hlt]
        dsimp only [gLow, uIntegrand_pair, uIntegrand, vFun]
        rw [h1, h5 hlt, h2]
        have hKne : K ≠ 0 := hK_pos.ne'
        field_simp [hKne]
      · simp only [Set.indicator_of_notMem (mt h3.mp hlt), if_neg hlt, mul_zero, zero_mul])
  -- Apply `hbase_eval` to `gV`
  have hV := hbase_eval gV {ζ | 1 < ‖ζ‖} (fun r s => if 1 < s + r then aFun s ^ 2 else 0) Vint 2
    ((cSqWt_continuous.comp continuous_fst).measurable.mul hchi_m)
    (isOpen_lt continuous_const continuous_norm).measurableSet
    (fun _ => mul_nonneg (cSqWt_nonneg _) (sq_nonneg _))
    (by norm_num)
    (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
    (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.add measurable_fst))
      (by unfold aFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 ^ 2).measurable measurable_const)
    hVm
    (fun r _ => by
      have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r}) :=
        measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_id.add continuous_const)).measurableSet
      have hi : IntegrableOn (fun s => if 1 < s + r then aFun s ^ 2 else 0) (Set.Ioo (-1 : ℝ) 1) volume :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)) (hC := by simp)).mono'
          (Measurable.ite (measurableSet_lt measurable_const (measurable_id.add_const r))
            (by unfold aFun; fun_prop : Continuous fun s => aFun s ^ 2).measurable measurable_const).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
            split_ifs
            · rw [Real.norm_of_nonneg (sq_nonneg _)]; unfold aFun
              rw [Real.sq_sqrt (by nlinarith [hs.1, hs.2])]; nlinarith [sq_nonneg s]
            · simp)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by dsimp only; split_ifs; exact sq_nonneg _; exact le_rfl)]
      congr 1; unfold Vint
      rw [show {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r} = Set.Ioo (-1 : ℝ) 1 ∩ {s | 1 < s + r} from rfl,
        ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (Eventually.of_forall fun s => by by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [Set.indicator, hs]))
    (fun r hr => by
      rw [Vint_eq hr]; split_ifs with h2
      · exact ⟨mul_nonneg (sq_nonneg _) (by linarith), by nlinarith [sq_nonneg (r - 2), sq_nonneg r]⟩
      · norm_num)
    (fun δ hδ y hy s hs => by
      have ⟨h1, h2, _, _, hgt1, _, _, _⟩ := hfiber_geom δ hδ y hy s hs
      set K := Real.sqrt (1 - ‖y‖ ^ 2)
      by_cases hgt : 1 < s + ‖δ‖ / K
      · simp only [Set.indicator_of_mem (show _ ∈ {ζ : EuclideanSpace ℝ (Fin (k + 1)) | 1 < ‖ζ‖} from hgt1.mpr hgt), if_pos hgt]
        dsimp only [gV]; rw [← cWt_sq, h1, h2]; ring
      · simp only [Set.indicator_of_notMem (show _ ∉ {ζ : EuclideanSpace ℝ (Fin (k + 1)) | 1 < ‖ζ‖} from mt hgt1.mp hgt), if_neg hgt, mul_zero, zero_mul])
  -- Apply `hbase_eval` to `gT`
  have hT := hbase_eval gT B₁ᶜ (fun r s => if 1 < s + r then aFun s ^ 3 / hFun r s else 0) Tint 4
    (((hcWt_m.comp measurable_fst).pow_const 3 |>.div (hsWt_m.comp measurable_snd)).mul hchi_m)
    Metric.isOpen_ball.measurableSet.compl
    (fun _ => mul_nonneg (div_nonneg (pow_nonneg (cWt_nonneg _) 3) (sWt_nonneg _)) (sq_nonneg _))
    (by norm_num)
    (fun _ _ => by split_ifs; exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (Real.sqrt_nonneg _); exact le_rfl)
    (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.add measurable_fst))
      ((by unfold aFun; fun_prop : Continuous fun q : ℝ × ℝ => aFun q.2 ^ 3).measurable.div
        (by unfold hFun; fun_prop : Continuous fun q : ℝ × ℝ => hFun q.1 q.2).measurable) measurable_const)
    hTm
    (fun r hr => by
      have hm1 : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 1 < s + r}) :=
        measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_id.add continuous_const)).measurableSet
      have hi : IntegrableOn (fun s => if 1 < s + r then aFun s ^ 3 / hFun r s else 0) (Set.Ioo (-1 : ℝ) 1) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioo]
        have := (tIntegrand_integrableOn_and_le hr).1.integrable_indicator hm1
        exact this.congr (Eventually.of_forall fun s => by
          by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
          · rw [Set.indicator_of_mem hs]; by_cases h2 : 1 < s + r
            · simp only [Set.indicator, Set.mem_setOf_eq, hs, true_and, h2, ↓reduceIte]
            · simp only [Set.indicator, Set.mem_setOf_eq, hs, true_and, h2, ↓reduceIte]
          · simp only [Set.indicator, Set.mem_setOf_eq, hs, false_and, ↓reduceIte])
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by
        dsimp only; split_ifs; exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (Real.sqrt_nonneg _); exact le_rfl)]
      congr 1; unfold Tint
      rw [show {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r} = Set.Ioo (-1 : ℝ) 1 ∩ {s | 1 < s + r} from rfl,
        ← integral_indicator hm1, ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (Eventually.of_forall fun s => by by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [Set.indicator, hs]))
    (fun r hr => by
      by_cases hr0 : r = 0
      · subst hr0; unfold Tint
        have hempty : {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + 0} = ∅ := by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, add_zero, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h2⟩, h3⟩; linarith
        rw [hempty, setIntegral_empty]; norm_num
      · exact ⟨setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_id.add_const r)))
            fun _ _ => div_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (Real.sqrt_nonneg _),
          (tIntegrand_integrableOn_and_le (lt_of_le_of_ne hr (Ne.symm hr0))).2⟩)
    (fun δ hδ y hy s hs => by
      have ⟨h1, h2, _, h4, _, _, h6, h7⟩ := hfiber_geom δ hδ y hy s hs
      set K := Real.sqrt (1 - ‖y‖ ^ 2)
      have hK_pos : 0 < K := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
      by_cases hgt : 1 < s + ‖δ‖ / K
      · simp only [Set.indicator_of_mem (h4.mpr hgt.le), if_pos hgt]
        dsimp only [gT]; rw [h1, h6 hgt, h2]
        have hKne : K ≠ 0 := hK_pos.ne'
        field_simp [hKne]
      · by_cases heq : s + ‖δ‖ / K = 1
        · simp only [Set.indicator_of_mem (h4.mpr heq.ge), if_neg hgt, gT, h7 heq, div_zero, zero_mul, mul_zero]
        · simp only [Set.indicator_of_notMem (by rw [h4]; linarith [lt_of_le_of_ne (not_lt.mp hgt) heq]), if_neg hgt, mul_zero, zero_mul])
  refine ⟨hLow.1, hV.1, hT.1, ?_⟩
  rw [integral_neg, integral_const_mul, integral_const_mul, hLow.2, hV.2, hT.2]
  have hout_int : ∀ (Φ : ℝ → ℝ) (C : ℝ), 0 ≤ C → Measurable Φ → (∀ r, 0 ≤ r → 0 ≤ Φ r ∧ Φ r ≤ C) →
      Integrable (fun δ : EuclideanSpace ℝ (Fin (k + 1)) => ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) volume :=
    fun Φ C hC hΦ_m hΦ_bd => by
      have hsq_m : Measurable (fun y : EuclideanSpace ℝ (Fin k) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
      refine ((chiHat_norm_sq_integrable hD hD_fin).mul_const (C * unitBallVolume k)).mono'
        ((((chiHat_continuous hD hD_fin).norm.pow 2).measurable).mul
          (StronglyMeasurable.integral_prod_right
            (ν := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1))
            (f := fun δ y => Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))
            ((((hsq_m.comp measurable_snd).pow_const 3).mul
              (hΦ_m.comp ((continuous_norm.measurable.comp measurable_fst).div
                (hsq_m.comp measurable_snd)))).stronglyMeasurable)).measurable).aestronglyMeasurable
        (Eventually.of_forall fun δ => by
          have hin_nn : 0 ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
              Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) :=
            setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ =>
              mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (hΦ_bd _ (by positivity)).1
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hin_nn)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc _ ≤ ∫ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, C := by
                have hpt_bd : ∀ y : EuclideanSpace ℝ (Fin k),
                    ‖Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))‖ ≤ C := fun y => by
                  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (hΦ_bd _ (by positivity)).1)]
                  have h1 : Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 ≤ 1 :=
                    pow_le_one₀ (Real.sqrt_nonneg _)
                      ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one)
                  exact (mul_le_of_le_one_left (hΦ_bd _ (by positivity)).1 h1).trans (hΦ_bd _ (by positivity)).2
                exact setIntegral_mono_on
                  ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := C) (hC := eNorm_ne_top)).mono'
                    (((hsq_m.pow_const 3).mul (hΦ_m.comp (measurable_const.div hsq_m))).aestronglyMeasurable)
                    (Eventually.of_forall hpt_bd))
                  (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C) (hC := eNorm_ne_top))
                  Metric.isOpen_ball.measurableSet fun y _ =>
                    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hpt_bd y)
            _ = C * unitBallVolume k := by simp [unitBallVolume, Measure.real_def, mul_comm])
  have hiU := hout_int Uint (4 * (cC + |b2C| + |b3C|)) (by unfold cC; positivity) hUm
    (fun r hr => ⟨setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt (measurable_id.add_const r) measurable_const))
      fun s _ => uIntegrand_nonneg r s, Uint_le_const hr⟩)
  have hiV := hout_int Vint 2 (by norm_num) hVm
    (fun r hr => by
      rw [Vint_eq hr]; split_ifs with h2
      · exact ⟨mul_nonneg (sq_nonneg _) (by linarith), by nlinarith [sq_nonneg (r - 2), sq_nonneg r]⟩
      · norm_num)
  have hiT := hout_int Tint 4 (by norm_num) hTm
    (fun r hr => by
      by_cases hr0 : r = 0
      · subst hr0; unfold Tint
        have hempty : {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + 0} = ∅ := by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, add_zero, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h2⟩, h3⟩; linarith
        rw [hempty, setIntegral_empty]; norm_num
      · exact ⟨setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_id.add_const r)))
            fun _ _ => div_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (Real.sqrt_nonneg _),
          (tIntegrand_integrableOn_and_le (lt_of_le_of_ne hr (Ne.symm hr0))).2⟩)
  have hVsubT := integral_sub (hiV.const_mul kappaC) (hiT.const_mul betaC)
  have hUadd := integral_add hiU.neg ((hiV.const_mul kappaC).sub (hiT.const_mul betaC))
  rw [← integral_neg, ← integral_const_mul kappaC, ← integral_const_mul betaC,
    add_sub_assoc, ← hVsubT]
  refine (hUadd.symm).trans (integral_congr_ae (Eventually.of_forall fun δ => ?_))
  dsimp only
  have hin : ∀ (Φ : ℝ → ℝ) (C : ℝ), 0 ≤ C → Measurable Φ → (∀ r, 0 ≤ r → 0 ≤ Φ r ∧ Φ r ≤ C) →
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin k) =>
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Φ (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) (Metric.ball 0 1) volume :=
    fun Φ C hC hΦ_m hΦ_bd => by
      have hsq_m : Measurable (fun y : EuclideanSpace ℝ (Fin k) => Real.sqrt (1 - ‖y‖ ^ 2)) :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable
      exact (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C) (hC := eNorm_ne_top)).mono'
        (((hsq_m.pow_const 3).mul (hΦ_m.comp (measurable_const.div hsq_m))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (hΦ_bd _ (by positivity)).1)]
          have h1 : Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 ≤ 1 :=
            pow_le_one₀ (Real.sqrt_nonneg _)
              ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq Real.sqrt_one)
          exact (mul_le_of_le_one_left (hΦ_bd _ (by positivity)).1 h1).trans (hΦ_bd _ (by positivity)).2)
  have h1 := hin Uint (4 * (cC + |b2C| + |b3C|)) (by unfold cC; positivity) hUm
    (fun r hr => ⟨setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt (measurable_id.add_const r) measurable_const))
      fun s _ => uIntegrand_nonneg r s, Uint_le_const hr⟩)
  have h2 := hin Vint 2 (by norm_num) hVm
    (fun r hr => by
      rw [Vint_eq hr]; split_ifs with h2
      · exact ⟨mul_nonneg (sq_nonneg _) (by linarith), by nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) hr]⟩
      · norm_num)
  have h3 := hin Tint 4 (by norm_num) hTm
    (fun r hr => by
      by_cases hr0 : r = 0
      · subst hr0; unfold Tint
        have hempty : {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + 0} = ∅ := by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, add_zero, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h2⟩, h3⟩; linarith
        rw [hempty, setIntegral_empty]; norm_num
      · exact ⟨setIntegral_nonneg (measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_id.add_const r)))
            fun _ _ => div_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (Real.sqrt_nonneg _),
          (tIntegrand_integrableOn_and_le (lt_of_le_of_ne hr (Ne.symm hr0))).2⟩)
  dsimp only [Pi.neg_apply, Pi.sub_apply]
  rw [show -(‖chiHat D δ‖ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Uint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) +
      (kappaC * (‖chiHat D δ‖ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Vint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) -
       betaC * (‖chiHat D δ‖ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Tint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))) =
      ‖chiHat D δ‖ ^ 2 *
        ((kappaC * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Vint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) -
         (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Uint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) -
         (betaC * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
            Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Tint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)))) by ring]
  congr 1
  have hsub21 := integral_sub (h2.const_mul kappaC) h1
  have hsub213 := integral_sub ((h2.const_mul kappaC).sub h1) (h3.const_mul betaC)
  dsimp only [Pi.sub_apply] at hsub21 hsub213
  rw [← integral_const_mul kappaC, ← integral_const_mul betaC, ← hsub21, ← hsub213]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
  unfold Fint; ring

theorem Fint_pair_integral_eq {m : ℕ} (hm : 1 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    let gLow (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
      uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2
    let gV (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
      cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2
    let gT (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
      (cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2
    IntegrableOn gLow (B₁ ×ˢ B₁) volume ∧
    IntegrableOn gV (B₁ ×ˢ {ζ | 1 < ‖ζ‖}) volume ∧
    IntegrableOn gT (B₁ ×ˢ B₁ᶜ) volume ∧
    (∫ p in B₁ ×ˢ B₁, -gLow p) + (∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖}, kappaC * gV p) -
        (∫ p in B₁ ×ˢ B₁ᶜ, betaC * gT p) =
      ∫ δ : EuclideanSpace ℝ (Fin m), ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact Fint_pair_integral_eq_succ (k := k) hD hD_fin

/-- `gammaC * (((2π)^m)⁻¹ * sectionRem m D) ≤ normPC2 m D` (elementary corollary of
`indicator_Fint_ge_sectionRem` and `Fint_pair_integral_eq`). -/
theorem sectionRem_le_normPC2 {m : ℕ} (hm : 1 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    gammaC * (((2 * Real.pi) ^ m)⁻¹ * sectionRem m D) ≤ normPC2 m D := by
  have hc_nn : 0 ≤ ((2 * Real.pi) ^ m)⁻¹ := by positivity [Real.pi_pos]
  have h1 := mul_le_mul_of_nonneg_left (indicator_Fint_ge_sectionRem hm hD hD_fin) hc_nn
  have ⟨hLow, hV, hT, heq⟩ := Fint_pair_integral_eq hm hD hD_fin
  rw [show ((2 * Real.pi) ^ m)⁻¹ * (((2 * Real.pi) ^ m)⁻¹ * ∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) =
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ∫ δ, ‖chiHat D δ‖ ^ 2 *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
          Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) by ring,
    ← heq] at h1
  have hLow_le : ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, -(uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤ 0 :=
    setIntegral_nonpos (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun p _ =>
      neg_nonpos.mpr (mul_nonneg (add_nonneg
        (mul_nonneg (by unfold omegaC; rw [sub_nonneg, one_le_div Real.pi_pos]; linarith [Real.pi_lt_four]) (by positivity))
        (div_nonneg (by positivity) (mul_nonneg (cWt_nonneg _) (cWt_nonneg _)))) (sq_nonneg _))
  have hT_nn : 0 ≤ ∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ,
      betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2) :=
    setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl) fun _ _ =>
      mul_nonneg (by unfold betaC; norm_num)
        (mul_nonneg (div_nonneg (pow_nonneg (cWt_nonneg _) 3) (sWt_nonneg _)) (sq_nonneg _))
  have hV_le : ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
      Metric.ball 0 1 ×ˢ {ζ : EuclideanSpace ℝ (Fin m) | 1 < ‖ζ‖},
      kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤
      ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in
        Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 := by
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    let O₁ : Set (EuclideanSpace ℝ (Fin m)) := {ζ | 1 < ‖ζ‖}
    have hsub : B₁ ×ˢ O₁ ⊆ B₁ ×ˢ B₁ᶜ :=
      Set.prod_mono le_rfl fun ζ hζ => by
        simp only [B₁, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        exact le_of_lt (show 1 < ‖ζ‖ from hζ)
    have hκ : kappaC ≤ 1 := by unfold kappaC; norm_num
    have hV_compl : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) (B₁ ×ˢ B₁ᶜ) volume := by
      haveI : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
        ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp ⟨0, by omega⟩) h
          simp [EuclideanSpace.single] at this⟩⟩
      have hsp : (volume : Measure (EuclideanSpace ℝ (Fin m))) (Metric.sphere 0 1) = 0 :=
        Measure.addHaar_sphere volume 0 1
      have hae : (B₁ ×ˢ B₁ᶜ) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))]
          (B₁ ×ˢ O₁) := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hdiff_sub : (B₁ ×ˢ B₁ᶜ) \ (B₁ ×ˢ O₁) ⊆ B₁ ×ˢ Metric.sphere 0 1 := by
            rintro ⟨ξ, ζ⟩ ⟨⟨hξ, hζc⟩, hnot⟩
            refine ⟨hξ, ?_⟩
            simp only [Metric.mem_sphere, dist_zero_right]
            simp only [B₁, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hζc
            exact le_antisymm (not_lt.mp fun hlt => hnot ⟨hξ, hlt⟩) hζc
          refine measure_mono_null hdiff_sub ?_
          rw [Measure.volume_eq_prod, Measure.prod_prod, hsp, mul_zero]
        · exact measure_mono_null (fun p hp => False.elim (hp.2 (hsub hp.1))) measure_empty
      exact hV.congr_set_ae hae
    change ∫ p in B₁ ×ˢ O₁, kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤
      ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2
    calc ∫ p in B₁ ×ˢ O₁, kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)
        ≤ ∫ p in B₁ ×ˢ O₁, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 :=
          setIntegral_mono_on (hV.const_mul kappaC) hV
            (Metric.isOpen_ball.measurableSet.prod (isOpen_lt continuous_const continuous_norm).measurableSet)
            fun p _ => mul_le_of_le_one_left (mul_nonneg (cSqWt_nonneg _) (sq_nonneg _)) hκ
      _ ≤ ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 :=
          setIntegral_mono_set hV_compl
            (Eventually.of_forall fun _ => mul_nonneg (cSqWt_nonneg _) (sq_nonneg _))
            (ae_of_all _ fun _ hp => hsub hp)
  have hnorm_ge : (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
      ∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ,
        cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 ≤ normPC2 m D := by
    have hdiff := normPC2_sub_normH0_eq hD hD_fin
    have hH0_nn : 0 ≤ (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cWt p.1 * cWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (setIntegral_nonneg
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun _ _ =>
          mul_nonneg (mul_nonneg (cWt_nonneg _) (cWt_nonneg _)) (sq_nonneg _))
    have hPCQ_ge : (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        ∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ,
          cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 ≤ normPCQ2 m D := by
      unfold normPCQ2
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1_nn : 0 ≤ (1 / 2 : ℝ) * ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1,
          (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2 :=
        mul_nonneg (by norm_num) (setIntegral_nonneg
          (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun _ _ =>
            mul_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    linarith
  have hcomb : (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
      ((∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, -(uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2)) +
        (∫ p in Metric.ball 0 1 ×ˢ {ζ | 1 < ‖ζ‖}, kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)) -
        (∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ, betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2))) ≤
      (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
      ∫ p in Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith [hLow_le, hV_le, hT_nn]) (sq_nonneg _)
  dsimp only at h1
  linarith [h1, hcomb, hnorm_ge]

end SectionIneqFinal

section SectionIneqMain

/-- Inverse Fourier lift of a conjugate-symmetric `L²` function `g` (`g(-ξ) = conj (g ξ)`),
giving a real `L²(ℝ^m, ℝ)` function with exact Plancherel norm and inner product! -/
theorem exists_real_inv_fourier {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℂ)
    (hg2 : MemLp g 2 volume)
    (hg_sym : ∀ ξ, g (-ξ) = starRingEnd ℂ (g ξ)) :
    ∃ h : EuclideanSpace ℝ (Fin m) → ℝ,
      MemLp h 2 volume ∧
      ∫ y : EuclideanSpace ℝ (Fin m), h y ^ 2 =
        ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m), ‖g ξ‖ ^ 2 ∧
      (∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Integrable f volume → MemLp f 2 volume →
        ∫ y : EuclideanSpace ℝ (Fin m), h y * f y =
          ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
            (starRingEnd ℂ (g ξ) * Ahat f ξ).re) ∧
      (∀ (g₂ : EuclideanSpace ℝ (Fin m) → ℂ), Integrable g₂ volume → MemLp g₂ 2 volume →
        (∀ ξ, g ξ = 0 ∨ g₂ ξ = 0) →
        ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), MemLp f 2 volume →
          (∀ y, (f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g₂ (-y)) →
          ∫ y : EuclideanSpace ℝ (Fin m), h y * f y = 0) := by
  set c : ℝ := 2 * Real.pi
  have hc : 0 < c := by positivity [Real.pi_pos]
  let gsc (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := g (c • ξ)
  have hgsc2 : MemLp gsc 2 volume := memLp_two_comp_smul hg2 hc.ne'
  let Finv : L2C m := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).symm (hgsc2.toLp gsc)
  have hinner : ∀ (f : EuclideanSpace ℝ (Fin m) → ℂ) (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume),
      ⟪Finv, hf2.toLp f⟫_ℂ =
        ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m), starRingEnd ℂ (g ξ) * fourierBar f ξ := by
    intro f hf1 hf2
    rw [← (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).inner_map_map Finv (hf2.toLp f),
      LinearIsometryEquiv.apply_symm_apply, L2.inner_def]
    have hft := fourierL2_ae_eq_fourierIntegral hf1 hf2
    have hcongr : ∫ ξ, ⟪(hgsc2.toLp gsc) ξ, (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hf2.toLp f)) ξ⟫_ℂ =
        ∫ ξ, starRingEnd ℂ (g (c • ξ)) * 𝓕 f ξ :=
      integral_congr_ae (by
        filter_upwards [hgsc2.coeFn_toLp, hft] with ξ h1 h2
        rw [h1, h2]; simp [RCLike.inner_apply, gsc, mul_comm])
    rw [hcongr]
    have hch := Measure.integral_comp_smul (μ := volume)
      (fun ξ => starRingEnd ℂ (g ξ) * fourierBar f ξ) c
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc m)), Complex.real_smul] at hch
    have heq_f : ∀ ξ, 𝓕 f ξ = fourierBar f (c • ξ) := fun ξ => by
      rw [fourierBar_eq_fourierIntegral, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    simp_rw [heq_f]
    exact hch
  have him_zero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume, (Finv y).im = 0 := by
    have hR : ∀ n : ℕ, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ), (Finv y).im ^ 2 = 0 := by
      intro n
      let f (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
        (Metric.ball 0 (n : ℝ)).indicator (fun y => (Finv y).im) y
      have hf2 : MemLp f 2 volume :=
        ((Complex.imCLM.comp_memLp' (Lp.memLp Finv)).indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      have hf1 : Integrable f volume := by
        rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ))) :=
          ⟨by simp [measure_ball_lt_top]⟩
        exact ((Complex.imCLM.comp_memLp' (Lp.memLp Finv)).mono_measure Measure.restrict_le_self).integrable one_le_two
      have hi := hinner (fun y => (f y : ℂ)) (Complex.ofRealCLM.integrable_comp hf1)
        (Complex.ofRealCLM.comp_memLp' hf2)
      have hrhs_im : ((((2 * Real.pi) ^ m)⁻¹ : ℂ) * ∫ ξ, starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ).im = 0 := by
        have hconj : starRingEnd ℂ (∫ ξ, starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ) =
            ∫ ξ, starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ := by
          rw [← integral_conj, ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only; rw [map_mul, starRingEnd_self_apply, hg_sym]
          congr 1; unfold fourierBar; rw [← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
          congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        have h0 : (∫ ξ, starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ).im = 0 := by
          have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
        rw [show (((2 * Real.pi) ^ m)⁻¹ : ℂ) = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.im_ofReal_mul, h0, mul_zero]
      have hlhs_im : (⟪Finv, (Complex.ofRealCLM.comp_memLp' hf2).toLp (fun y => (f y : ℂ))⟫_ℂ).im =
          -∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ), (Finv y).im ^ 2 := by
        rw [L2.inner_def, show (∫ a, ⟪Finv a, ((Complex.ofRealCLM.comp_memLp' hf2).toLp (fun y => (f y : ℂ))) a⟫_ℂ).im =
            ∫ a, (⟪Finv a, ((Complex.ofRealCLM.comp_memLp' hf2).toLp (fun y => (f y : ℂ))) a⟫_ℂ).im from
            (Complex.imCLM.integral_comp_comm (L2.integrable_inner Finv _)).symm]
        rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_neg]
        refine integral_congr_ae ((Complex.ofRealCLM.comp_memLp' hf2).coeFn_toLp.mono fun y hy => ?_)
        have hy' : (((Complex.ofRealCLM.comp_memLp' hf2).toLp (fun y => (f y : ℂ))) : _ → _) y = (f y : ℂ) := hy
        dsimp only; rw [hy']; change ((f y : ℂ) * starRingEnd ℂ (Finv y)).im = _
        rw [Complex.im_ofReal_mul, Complex.conj_im]
        by_cases hm : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)
        · simp [f, Set.indicator_of_mem hm, sq]
        · simp [f, Set.indicator_of_notMem hm]
      have him_eq := congrArg Complex.im hi
      rw [hlhs_im] at him_eq
      have h0 : ((((2 * Real.pi) ^ m)⁻¹ : ℂ) *
          ∫ ξ, starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ).im = 0 := hrhs_im
      rw [show (((2 * Real.pi) ^ m)⁻¹ : ℂ) = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) by push_cast; rfl] at h0
      linarith [him_eq, h0]
    have hae_n : ∀ n : ℕ, ∀ᵐ y ∂volume, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ) → (Finv y).im = 0 := by
      intro n
      have hint : IntegrableOn (fun y => (Finv y).im ^ 2) (Metric.ball 0 (n : ℝ)) volume :=
        (by simpa [Real.rpow_two] using (Complex.imCLM.comp_memLp' (Lp.memLp Finv)).integrable_norm_pow two_ne_zero :
          Integrable (fun y => (Finv y).im ^ 2) volume).integrableOn
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp (hR n)
      rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet] at h0
      exact h0.mono fun y hy hmem => sq_eq_zero_iff.mp (hy hmem)
    filter_upwards [ae_all_iff.mpr hae_n] with y hy
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    exact hy n (by rwa [Metric.mem_ball, dist_zero_right])
  refine ⟨fun y => (Finv y).re, Complex.reCLM.comp_memLp' (Lp.memLp Finv), ?_, ?_, ?_⟩
  · have hnorm : ‖Finv‖ ^ 2 = ∫ y, (Finv y).re ^ 2 := by
      have h1 := lp_norm_rpow_two Finv
      try simp only [ENNReal.toReal_ofNat] at h1
      rw [← Real.rpow_two ‖Finv‖, h1]
      refine integral_congr_ae (him_zero.mono fun y hy => ?_)
      simp [Real.rpow_two, Complex.sq_norm, Complex.normSq_apply, hy]; ring
    rw [← hnorm]
    have hmap : ‖Finv‖ = ‖hgsc2.toLp gsc‖ := (Lp.fourierTransformₗᵢ _ _).symm.norm_map _
    rw [hmap]
    have h1 := lp_norm_rpow_two (hgsc2.toLp gsc)
    try simp only [ENNReal.toReal_ofNat] at h1
    rw [← Real.rpow_two, h1]
    have hch := Measure.integral_comp_smul (μ := volume) (fun ξ => ‖g ξ‖ ^ 2) c
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc m)), smul_eq_mul] at hch
    exact (integral_congr_ae (hgsc2.coeFn_toLp.mono fun ξ hξ => by simp [Real.rpow_two, hξ, gsc])).trans hch
  · intro f hf1 hf2
    have hi := hinner (fun y => (f y : ℂ)) (Complex.ofRealCLM.integrable_comp hf1)
      (Complex.ofRealCLM.comp_memLp' hf2)
    have hre := congrArg Complex.re hi
    rw [Complex.re_ofReal_mul] at hre
    rw [L2.inner_def, show (∫ a, ⟪Finv a, _⟫_ℂ).re = ∫ a, (⟪Finv a, _⟫_ℂ).re from
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner Finv _)).symm] at hre
    have hg_int : Integrable (fun ξ => starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ) volume :=
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg2).integrable_mul
        (memLp_two_comp_smul ((Lp.memLp (Lp.fourierTransformₗᵢ _ _ ((Complex.ofRealCLM.comp_memLp' hf2).toLp _))).ae_eq
          (fourierL2_ae_eq_fourierIntegral (Complex.ofRealCLM.integrable_comp hf1)
            (Complex.ofRealCLM.comp_memLp' hf2))) (inv_ne_zero hc.ne') |>.ae_eq
          (Eventually.of_forall fun ξ => (fourierBar_eq_fourierIntegral _ ξ).symm))
    rw [show (∫ ξ, starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ).re =
      ∫ ξ, (starRingEnd ℂ (g ξ) * fourierBar (fun y => (f y : ℂ)) ξ).re from
      (Complex.reCLM.integral_comp_comm hg_int).symm] at hre
    rw [show (∫ y, (Finv y).re * f y) =
      ∫ a, (⟪Finv a, ((Complex.ofRealCLM.comp_memLp' hf2).toLp (fun y => (f y : ℂ))) a⟫_ℂ).re from
      integral_congr_ae ((Complex.ofRealCLM.comp_memLp' hf2).coeFn_toLp.mono fun y hy => by
        have hy' : (((Complex.ofRealCLM.comp_memLp' hf2).toLp (fun y => (f y : ℂ))) : _ → _) y = (f y : ℂ) := hy
        dsimp only; rw [hy']; change _ = ((f y : ℂ) * starRingEnd ℂ (Finv y)).re
        rw [Complex.re_ofReal_mul, Complex.conj_re]; ring)]
    exact hre
  · intro g₂ hg2_1 hg2_2 hdisj f hf2 hrel
    let g2sc (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := g₂ (c • ξ)
    have hg2sc2 : MemLp g2sc 2 volume := memLp_two_comp_smul hg2_2 hc.ne'
    let F2 : L2C m := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).symm (hg2sc2.toLp g2sc)
    have hF2_eq : (F2 : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] fun y => (f y : ℂ) := by
      have hR : ∀ n : ℕ, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ),
          ‖F2 y - (f y : ℂ)‖ ^ 2 = 0 := fun n => by
        let φ (y : EuclideanSpace ℝ (Fin m)) : ℂ :=
          (Metric.ball 0 (n : ℝ)).indicator (fun y => F2 y - (f y : ℂ)) y
        have hdiff2 : MemLp (fun y => F2 y - (f y : ℂ)) 2 volume :=
          (Lp.memLp F2).sub (Complex.ofRealCLM.comp_memLp' hf2)
        have hφ2 : MemLp φ 2 volume := hdiff2.indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
        have hφ1 : Integrable φ volume := by
          rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
          haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ))) :=
            ⟨by simp [measure_ball_lt_top]⟩
          exact (hdiff2.mono_measure Measure.restrict_le_self).integrable one_le_two
        have hin1 : ⟪F2, hφ2.toLp φ⟫_ℂ = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, starRingEnd ℂ (g₂ ξ) * fourierBar φ ξ := by
          rw [← (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).inner_map_map F2 (hφ2.toLp φ),
            LinearIsometryEquiv.apply_symm_apply, L2.inner_def]
          have hft := fourierL2_ae_eq_fourierIntegral hφ1 hφ2
          have hc1 : ∫ ξ, ⟪hg2sc2.toLp g2sc ξ, Lp.fourierTransformₗᵢ _ ℂ (hφ2.toLp φ) ξ⟫_ℂ =
              ∫ ξ, starRingEnd ℂ (g₂ (c • ξ)) * fourierBar φ (c • ξ) :=
            integral_congr_ae (by
              filter_upwards [hg2sc2.coeFn_toLp, hft] with ξ h1 h2
              rw [h1, h2, fourierBar_eq_fourierIntegral, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
              simp [RCLike.inner_apply, g2sc, mul_comm])
          have hch := Measure.integral_comp_smul (μ := volume) (fun ξ => starRingEnd ℂ (g₂ ξ) * fourierBar φ ξ) c
          rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc m)), Complex.real_smul] at hch
          exact hc1.trans hch
        have hin2 : ∫ y, φ y * starRingEnd ℂ (f y : ℂ) =
            ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, starRingEnd ℂ (g₂ ξ) * fourierBar φ ξ := by
          have hswap : ∫ y, φ y * starRingEnd ℂ (fourierBar g₂ (-y)) =
              ∫ ξ, starRingEnd ℂ (g₂ ξ) * fourierBar φ ξ := by
            have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
                φ p.1 * (Complex.exp (-Complex.I * (inner ℝ p.2 p.1 : ℂ)) * starRingEnd ℂ (g₂ p.2)))
                (volume.prod volume) :=
              (hφ1.norm.mul_prod hg2_1.norm).mono'
                ((hφ1.aestronglyMeasurable.comp_fst).mul
                  ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                    (continuous_snd.inner continuous_fst)))).aestronglyMeasurable.mul
                    (Complex.continuous_conj.comp_aestronglyMeasurable (hg2_1.aestronglyMeasurable.comp_snd))))
                (Eventually.of_forall fun p => by rw [norm_mul, norm_mul, norm_exp_neg_I_mul, one_mul, RCLike.norm_conj])
            have hl : ∫ y, φ y * starRingEnd ℂ (fourierBar g₂ (-y)) =
                ∫ y, ∫ ξ, φ y * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * starRingEnd ℂ (g₂ ξ)) :=
              integral_congr_ae (Eventually.of_forall fun y => by
                dsimp only; unfold fourierBar; rw [← integral_conj, ← integral_const_mul]
                refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                dsimp only; rw [map_mul, ← Complex.exp_conj, inner_neg_left, real_inner_comm y ξ]
                congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal])
            rw [hl, MeasureTheory.integral_integral_swap hprod]
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only; unfold fourierBar; rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun y => by ring)
          have hrel_c : ∀ y, starRingEnd ℂ (f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * starRingEnd ℂ (fourierBar g₂ (-y)) :=
            fun y => by rw [hrel y, map_mul, Complex.conj_ofReal]
          rw [show (fun y => φ y * starRingEnd ℂ (f y : ℂ)) =
            fun y => ((2 * Real.pi) ^ m)⁻¹ * (φ y * starRingEnd ℂ (fourierBar g₂ (-y))) by
              ext y; rw [hrel_c y]; ring, integral_const_mul, hswap]
        have hsub0 : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ), ‖F2 y - (f y : ℂ)‖ ^ 2 =
            (⟪F2, hφ2.toLp φ⟫_ℂ - ∫ y, φ y * starRingEnd ℂ (f y : ℂ)).re := by
          rw [L2.inner_def]
          have h1 : ∫ y, ⟪F2 y, (hφ2.toLp φ) y⟫_ℂ = ∫ y, φ y * starRingEnd ℂ (F2 y) :=
            integral_congr_ae (hφ2.coeFn_toLp.mono fun y hy => by dsimp only; rw [hy]; simp [RCLike.inner_apply])
          have hi1 : Integrable (fun y => φ y * starRingEnd ℂ (F2 y)) volume :=
            hφ2.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp F2))
          have hi2 : Integrable (fun y => φ y * starRingEnd ℂ (f y : ℂ)) volume :=
            hφ2.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Complex.ofRealCLM.comp_memLp' hf2))
          rw [h1, ← integral_sub hi1 hi2,
            show (∫ y, φ y * starRingEnd ℂ (F2 y) - φ y * starRingEnd ℂ (f y : ℂ)).re =
              ∫ y, (φ y * starRingEnd ℂ (F2 y) - φ y * starRingEnd ℂ (f y : ℂ)).re from
              (Complex.reCLM.integral_comp_comm (hi1.sub hi2)).symm,
            ← integral_indicator Metric.isOpen_ball.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)
          · simp only [φ, Set.indicator_of_mem hy, ← mul_sub, ← map_sub,
              Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          · simp [φ, Set.indicator_of_notMem hy]
        rw [hsub0, hin1, hin2, sub_self, Complex.zero_re]
      have hae_n : ∀ n : ℕ, ∀ᵐ y ∂volume, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ) → F2 y = (f y : ℂ) := by
        intro n
        have hint : IntegrableOn (fun y => ‖F2 y - (f y : ℂ)‖ ^ 2) (Metric.ball 0 (n : ℝ)) volume :=
          (by simpa [Real.rpow_two] using ((Lp.memLp F2).sub (Complex.ofRealCLM.comp_memLp' hf2)).integrable_norm_pow two_ne_zero :
            Integrable (fun y => ‖F2 y - (f y : ℂ)‖ ^ 2) volume).integrableOn
        have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp (hR n)
        rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet] at h0
        exact h0.mono fun y hy hm => sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hy hm)))
      filter_upwards [ae_all_iff.mpr hae_n] with y hy
      obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      exact hy n (by rwa [Metric.mem_ball, dist_zero_right])
    have h0 : ⟪Finv, F2⟫_ℂ = 0 := by
      rw [← (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).inner_map_map Finv F2,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hgsc2.coeFn_toLp, hg2sc2.coeFn_toLp] with ξ h1 h2
      rw [h1, h2]; rcases hdisj (c • ξ) with h | h <;> simp [RCLike.inner_apply, gsc, g2sc, h]
    have hre0 := congrArg Complex.re h0
    rw [L2.inner_def, show (∫ y, ⟪Finv y, F2 y⟫_ℂ).re = ∫ y, (⟪Finv y, F2 y⟫_ℂ).re from
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner Finv F2)).symm] at hre0
    refine (integral_congr_ae (hF2_eq.mono fun y hy => ?_)).trans hre0
    change (Finv y).re * f y = (⟪Finv y, F2 y⟫_ℂ).re
    rw [hy]; simp [RCLike.inner_apply, Complex.re_ofReal_mul, Complex.conj_re]; ring

end SectionIneqMain

section SectionIneqFinalProof

/-- Weighted Gram matrix `A S A*` (with weight `S(ξ) = √((‖ξ‖² - 1)_+)`). -/
noncomputable def gramS1 {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
      sWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re

private lemma sWt_mul_Ahat_integrable {m : ℕ} {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume)
    (hfS : MemLp (fun ξ => (sWt ξ : ℂ) * Ahat f ξ) 2 volume)
    (hgS : MemLp (fun ξ => (sWt ξ : ℂ) * Ahat g ξ) 2 volume)
    (hf1 : Integrable f volume) (hg1 : Integrable g volume) :
    Integrable (fun ξ => sWt ξ * (Ahat f ξ * starRingEnd ℂ (Ahat g ξ)).re) volume := by
  have hA_L2 : MemLp (Ahat g) 2 volume := by
    have hft := fourierL2_ae_eq_fourierIntegral (Complex.ofRealCLM.integrable_comp hg1)
      (Complex.ofRealCLM.comp_memLp' hg2)
    have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ
      ((Complex.ofRealCLM.comp_memLp' hg2).toLp _))
    have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hsm : MemLp (fun ξ => 𝓕 (fun y => (g y : ℂ)) ((2 * Real.pi)⁻¹ • ξ)) 2 volume :=
      memLp_two_comp_smul (hL2.ae_eq hft) (inv_ne_zero hc)
    exact hsm.ae_eq (Eventually.of_forall fun ξ => (fourierBar_eq_fourierIntegral _ ξ).symm)
  have hprod : Integrable (fun ξ => ((sWt ξ : ℂ) * Ahat f ξ) * starRingEnd ℂ (Ahat g ξ)) volume :=
    hfS.integrable_mul (memLp_conj hA_L2)
  refine (Complex.reCLM.integrable_comp hprod).congr (Eventually.of_forall fun ξ => ?_)
  dsimp only [Complex.reCLM_apply]
  rw [mul_assoc, Complex.re_ofReal_mul]

theorem gramS1_isSymm {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    (gramS1 A).IsSymm := by
  ext i j; unfold gramS1; simp only [Matrix.transpose_apply, Matrix.of_apply]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only; congr 1
  rw [show Ahat (A j) ξ * starRingEnd ℂ (Ahat (A i) ξ) =
    starRingEnd ℂ (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) by simp [mul_comm]]
  exact Complex.conj_re _

theorem gramS1_posSemidef {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hAS : ∀ i, MemLp (fun ξ => (sWt ξ : ℂ) * Ahat (A i) ξ) 2 volume) :
    (gramS1 A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gramS1_isSymm A).eq, fun v => ?_⟩
  have hint := fun i j => sWt_mul_Ahat_integrable (hA2 i) (hA2 j) (hAS i) (hAS j) (hA i) (hA j)
  have heq : star v ⬝ᵥ (gramS1 A).mulVec v =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
        sWt ξ * ‖∑ i : Fin N, (v i : ℂ) * Ahat (A i) ξ‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, gramS1, Matrix.of_apply]
    rw [show ∑ i : Fin N, v i * ∑ j : Fin N, (((2 * Real.pi) ^ m)⁻¹ *
          ∫ ξ, sWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) * v j =
        ((2 * Real.pi) ^ m)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          ∫ ξ, v i * v j * (sWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring]
    congr 1
    rw [show ∑ i : Fin N, ∑ j : Fin N,
          ∫ ξ, v i * v j * (sWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) =
        ∫ ξ, ∑ i : Fin N, ∑ j : Fin N,
          v i * v j * (sWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_finsetSum _ fun j _ => (hint i j).const_mul _).symm]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    set z : ℂ := ∑ i : Fin N, (v i : ℂ) * Ahat (A i) ξ
    have hnorm : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm]; simp only [z, map_sum, map_mul, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show ((v i : ℂ) * Ahat (A i) ξ * ((v j : ℂ) * starRingEnd ℂ (Ahat (A j) ξ))) =
      ((v i * v j : ℝ) : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) by push_cast; ring,
      Complex.re_ofReal_mul]; ring
  rw [heq]
  exact mul_nonneg (by positivity [Real.pi_pos])
    (integral_nonneg fun ξ => mul_nonneg (sWt_nonneg ξ) (sq_nonneg _))

/-- Finite-sum `W` inequality (elementary replacement for `W^{-1/2}`!):
for any `h ∈ L²(ℝ^m, ℝ)` orthogonal to `lCheck i` on `ℝ^m`,
`2 ∑_{i ∈ F} c_i * ⟪h, e_i⟫_D ≤ (∫ h² - (2/3) ∫_D h²) + ∑_{i ∈ F} (3 * (1 - μ_i) / (1 + 2 * μ_i)) * c_i²`! -/
theorem W_finite_ineq {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {ι : Type} [DecidableEq ι] (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (he_orth : Orthonormal ℝ e) (hμ_bd : ∀ i, 0 < μ i ∧ μ i ≤ 1)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh2 : MemLp h 2 volume)
    (lCheck : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (hlCheck2 : ∀ i, MemLp (lCheck i) 2 volume)
    (hlCheck_orth_h : ∀ i, ∫ y, h y * lCheck i y = 0)
    (hlCheck_in_l : ∀ i j, ∫ y, lCheck i y * lCheck j y = if i = j then μ i else 0)
    (hlCheck_D_eq : ∀ i, lCheck i =ᵐ[volume.restrict D] fun y => μ i * e i y)
    (F : Finset ι) (c : ι → ℝ) :
    2 * ∑ i ∈ F, c i * ∫ y in D, e i y * h y ≤
      ((∫ y, h y ^ 2) - (2 / 3 : ℝ) * (∫ y in D, h y ^ 2)) +
      ∑ i ∈ F, (3 * (1 - μ i) / (1 + 2 * μ i)) * c i ^ 2 := by
  let α (i : ι) : ℝ := 3 / (1 + 2 * μ i)
  let g (i : ι) (y : EuclideanSpace ℝ (Fin m)) : ℝ := D.indicator (e i) y - lCheck i y
  have he_mem : ∀ i, MemLp (D.indicator (e i)) 2 volume := fun i =>
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp (e i))
  have hg2 : ∀ i, MemLp (g i) 2 volume := fun i => (he_mem i).sub (hlCheck2 i)
  have he_in_e : ∀ i j, ∫ y in D, e i y * e j y = if i = j then 1 else 0 := fun i j => by
    have h := orthonormal_iff_ite.mp he_orth i j
    rw [L2.inner_def] at h
    exact (integral_congr_ae (Eventually.of_forall fun y => by
      change e i y * e j y = e j y * e i y; ring)).trans h
  have hlCheck_in_e : ∀ i j, ∫ y in D, e i y * lCheck j y = if i = j then μ i else 0 := fun i j => by
    have hcongr : ∫ y in D, e i y * lCheck j y = ∫ y in D, μ j * (e i y * e j y) :=
      integral_congr_ae ((hlCheck_D_eq j).mono fun y hy => by dsimp only; rw [hy]; ring)
    rw [hcongr, integral_const_mul, he_in_e i j]
    by_cases hij : i = j <;> simp [hij]
  have hg_pair : ∀ i j, ∫ y, g i y * g j y = if i = j then 1 - μ i else 0 := fun i j => by
    have h1 := (he_mem i).integrable_mul (he_mem j)
    have h2 := (he_mem i).integrable_mul (hlCheck2 j)
    have h3 := (hlCheck2 i).integrable_mul (he_mem j)
    have h4 := (hlCheck2 i).integrable_mul (hlCheck2 j)
    have he1 : ∫ y, D.indicator (e i) y * D.indicator (e j) y = if i = j then 1 else 0 := by
      have : (fun y => D.indicator (e i) y * D.indicator (e j) y) = D.indicator (fun y => e i y * e j y) :=
        funext fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator, hy]
      rw [this, integral_indicator hD, he_in_e i j]
    have he2 : ∫ y, D.indicator (e i) y * lCheck j y = if i = j then μ i else 0 := by
      have : (fun y => D.indicator (e i) y * lCheck j y) = D.indicator (fun y => e i y * lCheck j y) :=
        funext fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator, hy]
      rw [this, integral_indicator hD, hlCheck_in_e i j]
    have he3 : ∫ y, lCheck i y * D.indicator (e j) y = if i = j then μ i else 0 := by
      have : (fun y => lCheck i y * D.indicator (e j) y) = D.indicator (fun y => e j y * lCheck i y) :=
        funext fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator, hy, mul_comm]
      rw [this, integral_indicator hD, hlCheck_in_e j i]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hpt : (fun y => g i y * g j y) =
        fun y => (D.indicator (e i) y * D.indicator (e j) y - D.indicator (e i) y * lCheck j y) -
          (lCheck i y * D.indicator (e j) y - lCheck i y * lCheck j y) := funext fun y => by dsimp [g]; ring
    have hs1 := integral_sub (h1.sub h2) (h3.sub h4)
    have hs2 := integral_sub h1 h2
    have hs3 := integral_sub h3 h4
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hs1 hs2 hs3
    rw [hpt, hs1, hs2, hs3, he1, he2, he3, hlCheck_in_l i j]
    by_cases hij : i = j <;> simp [hij]
  have hg_D_ae : ∀ i, g i =ᵐ[volume.restrict D] fun y => (1 - μ i) * e i y := fun i => by
    filter_upwards [ae_restrict_mem hD, hlCheck_D_eq i] with y hy hl
    dsimp only [g]; rw [Set.indicator_of_mem hy, hl]; ring
  have hg_D_pair : ∀ i j, ∫ y in D, g i y * g j y = if i = j then (1 - μ i) ^ 2 else 0 := fun i j => by
    have hcongr : ∫ y in D, g i y * g j y = ∫ y in D, ((1 - μ i) * (1 - μ j)) * (e i y * e j y) :=
      integral_congr_ae (by
        filter_upwards [hg_D_ae i, hg_D_ae j] with y hi hj; rw [hi, hj]; ring)
    rw [hcongr, integral_const_mul, he_in_e i j]
    by_cases hij : i = j <;> simp [hij, sq]
  have hhg : ∀ i, ∫ y, h y * g i y = ∫ y in D, e i y * h y := fun i => by
    have h1 := hh2.integrable_mul (he_mem i)
    have h2 := hh2.integrable_mul (hlCheck2 i)
    have hs := integral_sub h1 h2
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hs
    rw [show (fun y => h y * g i y) = fun y => h y * D.indicator (e i) y - h y * lCheck i y from
      funext fun y => by dsimp [g]; ring, hs, hlCheck_orth_h i, sub_zero]
    rw [show (fun y => h y * D.indicator (e i) y) = D.indicator (fun y => e i y * h y) from
      funext fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator, hy, mul_comm],
      integral_indicator hD]
  have hhg_D : ∀ i, ∫ y in D, h y * g i y = (1 - μ i) * ∫ y in D, e i y * h y := fun i => by
    have hc : ∫ y in D, h y * g i y = ∫ y in D, (1 - μ i) * (e i y * h y) :=
      integral_congr_ae ((hg_D_ae i).mono fun y hy => by dsimp only; rw [hy]; ring)
    rw [hc, integral_const_mul]
  let w (y : EuclideanSpace ℝ (Fin m)) : ℝ := h y - ∑ i ∈ F, α i * c i * g i y
  have hsum_g2 : MemLp (fun y => ∑ i ∈ F, α i * c i * g i y) 2 volume := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      exact MemLp.ae_eq (Eventually.of_forall fun y =>
        (Finset.sum_insert (f := fun i => α i * c i * g i y) ha).symm)
        (((hg2 a).const_mul (α a * c a)).add ih)
  have hw2 : MemLp w 2 volume := hh2.sub hsum_g2
  have hnn : 0 ≤ (∫ y, w y ^ 2) - (2 / 3 : ℝ) * ∫ y in D, w y ^ 2 := by
    have hi_w := hw2.integrable_sq
    have hle : ∫ y in D, w y ^ 2 ≤ ∫ y, w y ^ 2 :=
      setIntegral_le_integral hi_w (Eventually.of_forall fun _ => sq_nonneg _)
    linarith [setIntegral_nonneg (μ := volume) hD fun y _ => sq_nonneg (w y)]
  let Ih : ℝ := ∫ y, h y ^ 2
  let IhD : ℝ := ∫ y in D, h y ^ 2
  let SL : ℝ := ∑ i ∈ F, α i * c i * ∫ y in D, e i y * h y
  let SLD : ℝ := ∑ i ∈ F, α i * c i * (1 - μ i) * ∫ y in D, e i y * h y
  let SQ : ℝ := ∑ i ∈ F, (α i * c i) ^ 2 * (1 - μ i)
  let SQD : ℝ := ∑ i ∈ F, (α i * c i) ^ 2 * (1 - μ i) ^ 2
  have hexp_all : ∫ y, w y ^ 2 = Ih - 2 * SL + SQ := by
    have hsum_sq : ∫ y, (∑ i ∈ F, α i * c i * g i y) ^ 2 = SQ := by
      have hpt : (fun y => (∑ i ∈ F, α i * c i * g i y) ^ 2) =
          fun y => ∑ i ∈ F, ∑ j ∈ F, (α i * c i) * (α j * c j) * (g i y * g j y) := funext fun y => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have hi_g : ∀ i j : ι, Integrable (fun y => α i * c i * (α j * c j) * (g i y * g j y)) volume :=
        fun i j => ((hg2 i).integrable_mul (hg2 j)).const_mul _
      rw [hpt, integral_finsetSum (μ := volume) _ fun i _ => integrable_finsetSum (μ := volume) _ fun j _ => hi_g i j]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum (μ := volume) _ fun j _ => hi_g i j]
      have : ∑ j ∈ F, ∫ y, α i * c i * (α j * c j) * (g i y * g j y) =
          ∑ j ∈ F, if i = j then (α i * c i) ^ 2 * (1 - μ i) else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [integral_const_mul, hg_pair i j]; by_cases hij : i = j <;> simp [hij, sq]
      rw [this, Finset.sum_ite_eq F i]; simp [hi]
    have hcross : ∫ y, h y * ∑ i ∈ F, α i * c i * g i y = SL := by
      have hpt : (fun y => h y * ∑ i ∈ F, α i * c i * g i y) =
          fun y => ∑ i ∈ F, α i * c i * (h y * g i y) := funext fun y => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hi_hg : ∀ i : ι, Integrable (fun y => α i * c i * (h y * g i y)) volume :=
        fun i => (hh2.integrable_mul (hg2 i)).const_mul _
      rw [hpt, integral_finsetSum _ fun i _ => hi_hg i]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hhg i]
    have hpt : (fun y => w y ^ 2) = fun y => (h y ^ 2 - 2 * (h y * ∑ i ∈ F, α i * c i * g i y)) +
        (∑ i ∈ F, α i * c i * g i y) ^ 2 := funext fun y => by dsimp [w]; ring
    have ha1 := integral_add (hh2.integrable_sq.sub ((hh2.integrable_mul hsum_g2).const_mul 2))
      hsum_g2.integrable_sq
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at ha1
    have hs1 := integral_sub hh2.integrable_sq ((hh2.integrable_mul hsum_g2).const_mul 2)
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hs1
    rw [hpt, ha1, hs1, integral_const_mul, hcross, hsum_sq]
  have hexp_D : ∫ y in D, w y ^ 2 = IhD - 2 * SLD + SQD := by
    have hsum_sq : ∫ y in D, (∑ i ∈ F, α i * c i * g i y) ^ 2 = SQD := by
      have hpt : (fun y => (∑ i ∈ F, α i * c i * g i y) ^ 2) =
          fun y => ∑ i ∈ F, ∑ j ∈ F, (α i * c i) * (α j * c j) * (g i y * g j y) := funext fun y => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have hi_gD : ∀ i j : ι, IntegrableOn (fun y => α i * c i * (α j * c j) * (g i y * g j y)) D volume :=
        fun i j => (((hg2 i).mono_measure Measure.restrict_le_self).integrable_mul
          ((hg2 j).mono_measure Measure.restrict_le_self)).const_mul _
      symm; rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi_gD i j]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum _ fun j _ => hi_gD i j]
      have : ∑ j ∈ F, ∫ y in D, α i * c i * (α j * c j) * (g i y * g j y) =
          ∑ j ∈ F, if i = j then (α i * c i) ^ 2 * (1 - μ i) ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [integral_const_mul, hg_D_pair i j]; by_cases hij : i = j <;> simp [hij, sq]
      rw [this, Finset.sum_ite_eq F i]; simp [hi]
    have hcross : ∫ y in D, h y * ∑ i ∈ F, α i * c i * g i y = SLD := by
      have hpt : (fun y => h y * ∑ i ∈ F, α i * c i * g i y) =
          fun y => ∑ i ∈ F, α i * c i * (h y * g i y) := funext fun y => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hi_hgD : ∀ i : ι, IntegrableOn (fun y => α i * c i * (h y * g i y)) D volume :=
        fun i => ((hh2.mono_measure Measure.restrict_le_self).integrable_mul
          ((hg2 i).mono_measure Measure.restrict_le_self)).const_mul _
      rw [hpt, integral_finsetSum _ fun i _ => hi_hgD i]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hhg_D i]; ring
    have hpt : (fun y => w y ^ 2) = fun y => (h y ^ 2 - 2 * (h y * ∑ i ∈ F, α i * c i * g i y)) +
        (∑ i ∈ F, α i * c i * g i y) ^ 2 := funext fun y => by dsimp [w]; ring
    have ha1 := integral_add (μ := volume.restrict D)
      ((hh2.integrable_sq.integrableOn).sub (((hh2.mono_measure Measure.restrict_le_self).integrable_mul
        (hsum_g2.mono_measure Measure.restrict_le_self)).const_mul 2))
      (hsum_g2.integrable_sq.integrableOn)
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at ha1
    have hs1 := integral_sub (μ := volume.restrict D) hh2.integrable_sq.integrableOn
      (((hh2.mono_measure Measure.restrict_le_self).integrable_mul
        (hsum_g2.mono_measure Measure.restrict_le_self)).const_mul 2)
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hs1
    rw [hpt, ha1, hs1, integral_const_mul, hcross, hsum_sq]
  rw [hexp_all, hexp_D] at hnn
  have hlin_cancel : 2 * SL - (2 / 3 : ℝ) * (2 * SLD) =
      2 * ∑ i ∈ F, c i * ∫ y in D, e i y * h y := by
    dsimp only [SL, SLD]
    rw [show (2 / 3 : ℝ) * (2 * ∑ i ∈ F, α i * c i * (1 - μ i) * ∫ y in D, e i y * h y) =
        2 * ∑ i ∈ F, (2 / 3 : ℝ) * α i * (1 - μ i) * (c i * ∫ y in D, e i y * h y) by
      rw [← mul_assoc (2 / 3 : ℝ) 2, mul_comm (2 / 3 : ℝ) 2, mul_assoc]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [show 2 * ∑ i ∈ F, α i * c i * ∫ y in D, e i y * h y =
        2 * ∑ i ∈ F, α i * (c i * ∫ y in D, e i y * h y) by
      congr 1; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hden : 1 + 2 * μ i ≠ 0 := by linarith [(hμ_bd i).1]
    have hα : α i - (2 / 3 : ℝ) * α i * (1 - μ i) = 1 := by
      dsimp only [α]; field_simp [hden]; ring
    linear_combination (c i * ∫ y in D, e i y * h y) * hα
  have hquad_cancel : SQ - (2 / 3 : ℝ) * SQD =
      ∑ i ∈ F, (3 * (1 - μ i) / (1 + 2 * μ i)) * c i ^ 2 := by
    dsimp only [SQ, SQD]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hden : 1 + 2 * μ i ≠ 0 := by linarith [(hμ_bd i).1]
    dsimp only [α]; field_simp [hden]; ring
  rw [show (2 * ∑ i ∈ F, c i * ∫ y in D, e i y * h y) = 2 * ∑ i ∈ F, c i * ∫ y in D, e i y * h y from rfl]
  linarith [hnn, hlin_cancel, hquad_cancel]

/-- Continuous bounded real low-frequency projection `(L f)(y) = ∫_D lKer m y z * f z dz`. -/
noncomputable def lCheckFun {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (f : Lp ℝ 2 (volume.restrict D)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ z in D, lKer m y z * f z

theorem lCheckFun_eq_fourier {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (f : Lp ℝ 2 (volume.restrict D)) (y : EuclideanSpace ℝ (Fin m)) :
    lCheckFun f y = ((2 * Real.pi) ^ m)⁻¹ *
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * Ahat (D.indicator f) ξ).re := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hf1 : Integrable (fun z => f z) μD := (Lp.memLp f).integrable one_le_two
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      f p.1 * Real.cos (inner ℝ p.2 (y - p.1))) (μD.prod (volume.restrict B₁)) := by
    refine (hf1.norm.mul_prod (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)) (hC := by simp))).mono'
      (((Lp.aestronglyMeasurable f).comp_fst).mul
        (Real.continuous_cos.comp (continuous_snd.inner (continuous_const.sub continuous_fst))).aestronglyMeasurable)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, mul_one, ← Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
  have hlhs : lCheckFun f y = ((2 * Real.pi) ^ m)⁻¹ *
      ∫ z, (∫ ξ in B₁, f z * Real.cos (inner ℝ ξ (y - z))) ∂μD := by
    unfold lCheckFun lKer
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; rw [show ((2 * Real.pi) ^ m)⁻¹ * (∫ ξ in B₁, Real.cos (inner ℝ ξ (y - z))) * f z =
      ((2 * Real.pi) ^ m)⁻¹ * (f z * ∫ ξ in B₁, Real.cos (inner ℝ ξ (y - z))) by ring, ← integral_const_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap
    (f := fun z ξ => f z * Real.cos (inner ℝ ξ (y - z))) hprod]
  congr 1; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ _ => ?_
  have hfi : Integrable (fun z => Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * (f z : ℂ)) μD :=
    (Complex.ofRealCLM.integrable_comp hf1).norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp hf1).aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [norm_mul, norm_exp_neg_I_mul, one_mul]; simp)
  have hA_eq : Ahat (D.indicator f) ξ = ∫ z, Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * (f z : ℂ) ∂μD := by
    unfold Ahat fourierBar; rw [← integral_indicator hD]
    exact integral_congr_ae (Eventually.of_forall fun z => by by_cases hz : z ∈ D <;> simp [Set.indicator, hz])
  rw [hA_eq, ← integral_const_mul,
    show (∫ a, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        (Complex.exp (-Complex.I * (inner ℝ ξ a : ℂ)) * (f a : ℂ)) ∂μD).re =
      ∫ a, (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        (Complex.exp (-Complex.I * (inner ℝ ξ a : ℂ)) * (f a : ℂ))).re ∂μD from
      (Complex.reCLM.integral_comp_comm (hfi.const_mul _)).symm]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  have he : Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
      (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * (f z : ℂ)) =
      (f z : ℂ) * Complex.exp (((inner ℝ ξ (y - z) : ℝ) : ℂ) * Complex.I) := by
    rw [show Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * (f z : ℂ)) =
      (f z : ℂ) * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ))) by ring,
      ← Complex.exp_add, inner_sub_right]
    congr 2; push_cast; ring
  rw [he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem lCheckFun_memLp_and_inner {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (f g : Lp ℝ 2 (volume.restrict D)) :
    MemLp (lCheckFun f) 2 volume ∧
    ∫ y : EuclideanSpace ℝ (Fin m), lCheckFun f y * lCheckFun g y = ⟪f, lKerOp hD_fin g⟫_ℝ := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hmk : ∀ h : Lp ℝ 2 μD,
      let gh (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := B₁.indicator (Ahat (D.indicator h)) ξ
      Integrable gh volume ∧ MemLp gh 2 volume ∧
      (∀ y, (lCheckFun h y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar gh (-y)) ∧
      (∀ ξ, gh (-ξ) = starRingEnd ℂ (gh ξ)) := fun h => by
    intro gh
    have hD1 : Integrable (D.indicator h) volume :=
      integrable_indicator_of_lp hD hD_fin h
    have hcont : Continuous (Ahat (D.indicator h)) := Ahat_continuous hD1
    have hbd : ∀ ξ, ‖Ahat (D.indicator h) ξ‖ ≤ ∫ z, ‖D.indicator h z‖ := Ahat_norm_le hD1
    have hg1 : Integrable gh volume :=
      (integrableOn_const (s := B₁) (hs := measure_ball_lt_top.ne) (C := ∫ z, ‖D.indicator h z‖) (hC := by simp)).integrable_indicator Metric.isOpen_ball.measurableSet |>.mono'
        (hcont.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
        (Eventually.of_forall fun ξ => by
          by_cases hξ : ξ ∈ B₁
          · rw [show gh ξ = Ahat (D.indicator h) ξ from Set.indicator_of_mem hξ _,
              show B₁.indicator (fun _ => ∫ z, ‖D.indicator h z‖) ξ = ∫ z, ‖D.indicator h z‖ from
                Set.indicator_of_mem hξ _]
            exact hbd ξ
          · simp [gh, Set.indicator_of_notMem hξ])
    have hg2 : MemLp gh 2 volume :=
      (memLp_indicator_const (s := B₁) 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet (∫ z, ‖D.indicator h z‖) (Or.inr measure_ball_lt_top.ne)).mono'
        (hcont.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
        (Eventually.of_forall fun ξ => by
          by_cases hξ : ξ ∈ B₁
          · rw [show gh ξ = Ahat (D.indicator h) ξ from Set.indicator_of_mem hξ _,
              show B₁.indicator (fun _ => ∫ z, ‖D.indicator h z‖) ξ = ∫ z, ‖D.indicator h z‖ from
                Set.indicator_of_mem hξ _]
            exact hbd ξ
          · simp [gh, Set.indicator_of_notMem hξ])
    have hsym : ∀ ξ, gh (-ξ) = starRingEnd ℂ (gh ξ) := fun ξ => by
      have hm : -ξ ∈ B₁ ↔ ξ ∈ B₁ := by simp [B₁, Metric.mem_ball]
      by_cases hξ : ξ ∈ B₁
      · simp only [gh, Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hξ]
        unfold Ahat fourierBar; rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only; rw [map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
        congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      · simp [gh, Set.indicator_of_notMem (mt hm.mp hξ), Set.indicator_of_notMem hξ]
    have hrel : ∀ y, (lCheckFun h y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar gh (-y) := fun y => by
      have hconj : starRingEnd ℂ (fourierBar gh (-y)) = fourierBar gh (-y) := by
        unfold fourierBar; rw [← integral_conj,
          ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [map_mul, hsym, starRingEnd_self_apply, inner_neg_left, inner_neg_right, neg_neg, ← Complex.exp_conj]
        congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have him : (fourierBar gh (-y)).im = 0 := by
        have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
      have hre : (fourierBar gh (-y)).re = ∫ ξ in B₁, (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * Ahat (D.indicator h) ξ).re := by
        have hi : Integrable (fun ξ => Complex.exp (-Complex.I * (inner ℝ ξ (-y) : ℂ)) * gh ξ) volume :=
          hg1.norm.mono'
            ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul hg1.aestronglyMeasurable)
            (Eventually.of_forall fun ξ => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
        unfold fourierBar
        rw [show (∫ ξ, Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * gh ξ).re =
            ∫ ξ, (Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * gh ξ).re from
          (Complex.reCLM.integral_comp_comm (hi.congr (Eventually.of_forall fun ξ => by
            dsimp only; rw [real_inner_comm]))).symm,
          ← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        by_cases hξ : ξ ∈ B₁
        · rw [show gh ξ = Ahat (D.indicator h) ξ from Set.indicator_of_mem hξ _,
            Set.indicator_of_mem (show ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 from hξ),
            inner_neg_left, real_inner_comm y ξ]
          congr 2; push_cast; ring
        · rw [show gh ξ = 0 from Set.indicator_of_notMem hξ _, mul_zero, Complex.zero_re,
            Set.indicator_of_notMem (show ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 from hξ)]
      rw [lCheckFun_eq_fourier hD hD_fin h y]
      change _ = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * _
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.ofReal_re, hre]
      · rw [Complex.im_ofReal_mul, Complex.ofReal_im, him, mul_zero]
    exact ⟨hg1, hg2, hrel, hsym⟩
  have ⟨hf1, hf2, hfr, hfs⟩ := hmk f
  have ⟨hg1, hg2, hgr, hgs⟩ := hmk g
  have hmem_of : ∀ (h : Lp ℝ 2 μD) (gh : EuclideanSpace ℝ (Fin m) → ℂ)
      (h1 : Integrable gh volume) (h2 : MemLp gh 2 volume)
      (hr : ∀ y, (lCheckFun h y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar gh (-y)),
      MemLp (lCheckFun h) 2 volume := fun h gh h1 h2 hr => by
    have hft := fourierL2_ae_eq_fourierIntegral h1 h2
    have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (h2.toLp gh))
    have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hF2 : MemLp (fun y => fourierBar gh (-y)) 2 volume := by
      have hm := hL2.ae_eq hft
      have hsm : MemLp (fun y => 𝓕 gh ((2 * Real.pi)⁻¹ • (-y))) 2 volume := by
        simpa only [smul_neg, neg_smul] using memLp_two_comp_smul hm (neg_ne_zero.mpr (inv_ne_zero hc))
      exact hsm.ae_eq (Eventually.of_forall fun y => (fourierBar_eq_fourierIntegral gh (-y)).symm)
    exact (Complex.reCLM.comp_memLp' (hF2.const_mul (((2 * Real.pi) ^ m)⁻¹ : ℂ))).ae_eq
      (Eventually.of_forall fun y => by
        change ((((2 * Real.pi) ^ m)⁻¹ : ℂ) * fourierBar gh (-y)).re = lCheckFun h y
        rw [show (((2 * Real.pi) ^ m)⁻¹ : ℂ) = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          ← hr y, Complex.ofReal_re])
  have hfL := hmem_of f _ hf1 hf2 hfr
  have hgL := hmem_of g _ hg1 hg2 hgr
  refine ⟨hfL, ?_⟩
  -- Polarization from `plancherel_fourierBar` on `f ± g`!
  have hsq : ∀ (h : Lp ℝ 2 μD),
      ∫ y, lCheckFun h y ^ 2 = ⟪h, lKerOp hD_fin h⟫_ℝ := fun h => by
    have ⟨hh1, hh2, hhr, _⟩ := hmk h
    have hpl := plancherel_fourierBar hh1 hh2
    rw [lKerOp_inner_eq_fourier hD hD_fin h h]
    have hneg_eq : ∫ y, ‖fourierBar (B₁.indicator (Ahat (D.indicator h))) (-y)‖ ^ 2 =
        ∫ y, ‖fourierBar (B₁.indicator (Ahat (D.indicator h))) y‖ ^ 2 :=
      (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding
        (fun y => ‖fourierBar (B₁.indicator (Ahat (D.indicator h))) y‖ ^ 2)
    have hrew : ∫ y, lCheckFun h y ^ 2 =
        (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ∫ y, ‖fourierBar (B₁.indicator (Ahat (D.indicator h))) (-y)‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hhr y)
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, mul_pow] at this
      simpa [mul_pow] using this
    rw [hrew, hneg_eq]
    rw [show (((2 * Real.pi) ^ m)⁻¹) ^ 2 *
        (∫ y, ‖fourierBar (B₁.indicator (Ahat (D.indicator h))) y‖ ^ 2) =
      ((2 * Real.pi) ^ m)⁻¹ * (((2 * Real.pi) ^ m)⁻¹ *
        (∫ y, ‖fourierBar (B₁.indicator (Ahat (D.indicator h))) y‖ ^ 2)) by ring, hpl]
    congr 1; rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ B₁
    · simp only [B₁] at hξ ⊢
      simp only [Set.indicator_of_mem hξ, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · simp only [B₁] at hξ ⊢
      simp [Set.indicator_of_notMem hξ]
  have hadd : ∀ y, lCheckFun (f + g) y = lCheckFun f y + lCheckFun g y := fun y => by
    unfold lCheckFun
    have hi : ∀ h : Lp ℝ 2 μD, Integrable (fun z => lKer m y z * h z) μD := fun h =>
      ((Lp.memLp h).integrable one_le_two).norm.const_mul (((2 * Real.pi) ^ m)⁻¹ * unitBallVolume m) |>.mono'
        (((lKer_continuous m).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable h))
        (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (lKer_abs_le m y z) (norm_nonneg _))
    rw [← integral_add (hi f) (hi g)]
    exact integral_congr_ae ((Lp.coeFn_add f g).mono fun z hz => by dsimp only; rw [hz, Pi.add_apply, mul_add])
  have hfg_sq := hsq (f + g)
  simp_rw [hadd] at hfg_sq
  have hL_exp : ∫ y, (lCheckFun f y + lCheckFun g y) ^ 2 =
      (∫ y, lCheckFun f y ^ 2) + 2 * (∫ y, lCheckFun f y * lCheckFun g y) + (∫ y, lCheckFun g y ^ 2) := by
    have hi1 : Integrable (fun y => lCheckFun f y ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using hfL.integrable_norm_pow two_ne_zero
    have hi2 : Integrable (fun y => lCheckFun f y * lCheckFun g y) volume := hfL.integrable_mul hgL
    have hi3 : Integrable (fun y => lCheckFun g y ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using hgL.integrable_norm_pow two_ne_zero
    rw [show (fun y => (lCheckFun f y + lCheckFun g y) ^ 2) =
      fun y => (lCheckFun f y ^ 2 + 2 * (lCheckFun f y * lCheckFun g y)) + lCheckFun g y ^ 2 from
        funext fun _ => by ring]
    have ha1 := integral_add (hi1.add (hi2.const_mul 2)) hi3
    have ha2 := integral_add hi1 (hi2.const_mul 2)
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, integral_const_mul]
  have hR_exp : ⟪f + g, lKerOp hD_fin (f + g)⟫_ℝ =
      ⟪f, lKerOp hD_fin f⟫_ℝ + 2 * ⟪f, lKerOp hD_fin g⟫_ℝ + ⟪g, lKerOp hD_fin g⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      show ⟪g, lKerOp hD_fin f⟫_ℝ = ⟪f, lKerOp hD_fin g⟫_ℝ by
        rw [real_inner_comm]; exact lKerOp_isSymmetric hD hD_fin f g]
    ring
  linarith [hfg_sq, hL_exp, hR_exp, hsq f, hsq g]

/-- `Ahat f ∈ L²(ℝ^m, ℂ)` for any `f ∈ L¹ ∩ L²`. -/
theorem Ahat_memLp {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (Ahat f) 2 volume := by
  have hft := fourierL2_ae_eq_fourierIntegral (Complex.ofRealCLM.integrable_comp hf1)
    (Complex.ofRealCLM.comp_memLp' hf2)
  have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ
    ((Complex.ofRealCLM.comp_memLp' hf2).toLp _))
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hsm : MemLp (fun ξ => 𝓕 (fun y => (f y : ℂ)) ((2 * Real.pi)⁻¹ • ξ)) 2 volume :=
    memLp_two_comp_smul (hL2.ae_eq hft) (inv_ne_zero hc)
  exact hsm.ae_eq (Eventually.of_forall fun ξ => (fourierBar_eq_fourierIntegral _ ξ).symm)

/-- Reproducing identity for functions supported in `D`:
`((2π)^m)⁻¹ ∫ chiHat D (ξ - ζ) * Ahat f ζ dζ = Ahat f ξ`. -/
theorem conv_chiHat_Ahat_eq {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hsupp : ∀ y, y ∉ D → f y = 0) (ξ : EuclideanSpace ℝ (Fin m)) :
    (((2 * Real.pi) ^ m)⁻¹ : ℂ) * ∫ ζ : EuclideanSpace ℝ (Fin m), chiHat D (ξ - ζ) * Ahat f ζ =
      Ahat f ξ := by
  let fξ (y : EuclideanSpace ℝ (Fin m)) : ℂ :=
    Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) y
  have hfξ_1 : Integrable fξ volume :=
    (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℂ))).integrable_indicator hD |>.norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
        ((integrableOn_const (hs := hD_fin.ne) (C := (1 : ℂ))).integrable_indicator hD).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = -Complex.I * ((-inner ℝ ξ y : ℝ) : ℂ) by push_cast; ring,
          norm_exp_neg_I_mul, one_mul])
  have hfξ_2 : MemLp fξ 2 volume :=
    ((memLp_indicator_const 2 hD.nullMeasurableSet (1 : ℂ) (Or.inr hD_fin.ne)).norm).mono' hfξ_1.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = -Complex.I * ((-inner ℝ ξ y : ℝ) : ℂ) by push_cast; ring,
          norm_exp_neg_I_mul, one_mul])
  have hfξ_hat : ∀ ζ, starRingEnd ℂ (fourierBar fξ ζ) = chiHat D (ξ - ζ) := fun ζ => by
    unfold fourierBar chiHat fξ; rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ D
    · simp only [Set.indicator_of_mem hy, mul_one, map_mul, ← Complex.exp_conj, ← Complex.exp_add]
      congr 2; rw [inner_sub_left]; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    · simp [Set.indicator_of_notMem hy]
  have hin := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ).inner_map_map
    (hfξ_2.toLp fξ) ((Complex.ofRealCLM.comp_memLp' hf2).toLp _)
  have hft1 := fourierL2_ae_eq_fourierIntegral hfξ_1 hfξ_2
  have hft2 := fourierL2_ae_eq_fourierIntegral (Complex.ofRealCLM.integrable_comp hf1)
    (Complex.ofRealCLM.comp_memLp' hf2)
  have hc : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hch := Measure.integral_comp_smul (μ := volume)
    (fun ζ => starRingEnd ℂ (fourierBar fξ ζ) * fourierBar (fun y => (f y : ℂ)) ζ) (2 * Real.pi)
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc m)), Complex.real_smul] at hch
  rw [L2.inner_def, L2.inner_def] at hin
  have hl : ∫ ζ, ⟪Lp.fourierTransformₗᵢ _ ℂ (hfξ_2.toLp fξ) ζ,
        Lp.fourierTransformₗᵢ _ ℂ ((Complex.ofRealCLM.comp_memLp' hf2).toLp _) ζ⟫_ℂ =
      ∫ ζ, starRingEnd ℂ (fourierBar fξ ((2 * Real.pi) • ζ)) *
        fourierBar (fun y => (f y : ℂ)) ((2 * Real.pi) • ζ) :=
    integral_congr_ae (by
      filter_upwards [hft1, hft2] with ζ h1 h2
      rw [h1]
      rw [show ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ)
          ((Complex.ofRealCLM.comp_memLp' hf2).toLp (⇑Complex.ofRealCLM ∘ f)) : _ → _) ζ =
          𝓕 (fun a => Complex.ofRealCLM (f a)) ζ from h2]
      rw [fourierBar_eq_fourierIntegral fξ _, fourierBar_eq_fourierIntegral (fun y => (f y : ℂ)) _]
      simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      change 𝓕 (fun y => (f y : ℂ)) ζ * starRingEnd ℂ (𝓕 fξ ζ) =
        starRingEnd ℂ (𝓕 fξ ζ) * 𝓕 (fun y => (f y : ℂ)) ζ
      exact mul_comm _ _)
  have hr : ∫ y, ⟪hfξ_2.toLp fξ y, (Complex.ofRealCLM.comp_memLp' hf2).toLp _ y⟫_ℂ = Ahat f ξ := by
    unfold Ahat fourierBar; refine integral_congr_ae (by
      filter_upwards [hfξ_2.coeFn_toLp, (Complex.ofRealCLM.comp_memLp' hf2).coeFn_toLp] with y h1 h2
      rw [h1, h2]; simp only [RCLike.inner_apply, fξ, map_mul, ← Complex.exp_conj]
      by_cases hy : y ∈ D
      · simp [Set.indicator_of_mem hy, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_comm]
      · simp [Set.indicator_of_notMem hy, hsupp y hy])
  have hL : (((2 * Real.pi) ^ m)⁻¹ : ℂ) * ∫ ζ : EuclideanSpace ℝ (Fin m),
        chiHat D (ξ - ζ) * Ahat f ζ =
      ∫ ζ : EuclideanSpace ℝ (Fin m),
        starRingEnd ℂ (fourierBar fξ ((2 * Real.pi) • ζ)) *
          fourierBar (fun y => (f y : ℂ)) ((2 * Real.pi) • ζ) := by
    simp_rw [← hfξ_hat]
    have hch' := hch.symm
    push_cast at hch'
    exact hch'
  exact hL.trans (hl.symm.trans (hin.trans hr))

theorem cFun_bounded {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Integrable f volume) :
    ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin m), |cFun f y| ≤ M := by
  refine ⟨((2 * Real.pi) ^ m)⁻¹ * (∫ ξ, cWt ξ * ‖Ahat f ξ‖), fun y => ?_⟩
  unfold cFun
  have hre : ∀ z : ℂ, |z.re| ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
  calc |(((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)).re|
      ≤ ‖((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)‖ := hre _
    _ = ((2 * Real.pi) ^ m)⁻¹ * ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
    _ ≤ ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, ‖Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity [Real.pi_pos])
    _ = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, cWt ξ * ‖Ahat f ξ‖ := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = -Complex.I * ((-inner ℝ ξ y : ℝ) : ℂ) by push_cast; ring,
            norm_exp_neg_I_mul, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _)]

theorem cFun_memLp {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Integrable f volume) :
    MemLp (cFun f) 2 volume :=
  (cFun_memLp_two_and_plancherel hf).1

/-- General Plancherel identity for two functions given as inverse Fourier bars of `g₁, g₂ ∈ L¹ ∩ L²`. -/
private theorem inv_fourierBar_inner_eq {m : ℕ}
    (g₁ g₂ : EuclideanSpace ℝ (Fin m) → ℂ)
    (h1 : Integrable g₁ volume) (h12 : MemLp g₁ 2 volume)
    (h2 : Integrable g₂ volume) (h22 : MemLp g₂ 2 volume)
    (f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf1 : ∀ y, (f₁ y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g₁ (-y))
    (hf2 : ∀ y, (f₂ y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g₂ (-y)) :
    ∫ y : EuclideanSpace ℝ (Fin m), f₁ y * f₂ y =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m), (g₁ ξ * starRingEnd ℂ (g₂ ξ)).re := by
  have hsq : ∀ (g : EuclideanSpace ℝ (Fin m) → ℂ) (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume)
      (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ∀ y, (f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g (-y)),
      ∫ y, f y ^ 2 = ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, ‖g ξ‖ ^ 2 := fun g hg1 hg2 f hf => by
    have hpl := plancherel_fourierBar hg1 hg2
    have hrew : ∫ y, f y ^ 2 = (((2 * Real.pi) ^ m)⁻¹) ^ 2 * ∫ y, ‖fourierBar g (-y)‖ ^ 2 := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hf y)
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, mul_pow] at this
      simpa [mul_pow] using this
    have hneg := (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin m) => ‖fourierBar g y‖ ^ 2)
    rw [hrew, hneg]
    rw [show (((2 * Real.pi) ^ m)⁻¹) ^ 2 * (∫ y, ‖fourierBar g y‖ ^ 2) =
      ((2 * Real.pi) ^ m)⁻¹ * (((2 * Real.pi) ^ m)⁻¹ * (∫ y, ‖fourierBar g y‖ ^ 2)) by ring, hpl]
  have hf_mem : ∀ (g : EuclideanSpace ℝ (Fin m) → ℂ) (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume)
      (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ∀ y, (f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g (-y)),
      MemLp f 2 volume := fun g hg1 hg2 f hf => by
    have hft := fourierL2_ae_eq_fourierIntegral hg1 hg2
    have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ (hg2.toLp g))
    have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hF2 : MemLp (fun y => fourierBar g (-y)) 2 volume := by
      have hm := hL2.ae_eq hft
      have hsm : MemLp (fun y => 𝓕 g ((2 * Real.pi)⁻¹ • (-y))) 2 volume := by
        simpa only [smul_neg, neg_smul] using memLp_two_comp_smul hm (neg_ne_zero.mpr (inv_ne_zero hc))
      exact hsm.ae_eq (Eventually.of_forall fun y => (fourierBar_eq_fourierIntegral g (-y)).symm)
    exact (Complex.reCLM.comp_memLp' (hF2.const_mul (((2 * Real.pi) ^ m)⁻¹ : ℂ))).ae_eq
      (Eventually.of_forall fun y => by
        change ((((2 * Real.pi) ^ m)⁻¹ : ℂ) * fourierBar g (-y)).re = f y
        rw [show (((2 * Real.pi) ^ m)⁻¹ : ℂ) = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          ← hf y, Complex.ofReal_re])
  have hm1 := hf_mem g₁ h1 h12 f₁ hf1
  have hm2 := hf_mem g₂ h2 h22 f₂ hf2
  have hadd_eq : ∀ y, ((f₁ y + f₂ y : ℝ) : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar (fun ξ => g₁ ξ + g₂ ξ) (-y) := fun y => by
    rw [Complex.ofReal_add, hf1 y, hf2 y, ← mul_add]; congr 1
    unfold fourierBar
    have hi : ∀ (g : EuclideanSpace ℝ (Fin m) → ℂ), Integrable g volume →
        Integrable (fun ξ => Complex.exp (-Complex.I * (inner ℝ ξ (-y) : ℂ)) * g ξ) volume := fun g hg =>
      hg.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    rw [show (fun ξ => Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * (g₁ ξ + g₂ ξ)) =
      fun ξ => Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * g₁ ξ +
        Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * g₂ ξ by ext ξ; ring,
      integral_add ((hi g₁ h1).congr (Eventually.of_forall fun ξ => by dsimp only; rw [real_inner_comm]))
        ((hi g₂ h2).congr (Eventually.of_forall fun ξ => by dsimp only; rw [real_inner_comm]))]
  have h12_sq := hsq (fun ξ => g₁ ξ + g₂ ξ) (h1.add h2) (h12.add h22) (fun y => f₁ y + f₂ y) hadd_eq
  have h1_sq := hsq g₁ h1 h12 f₁ hf1
  have h2_sq := hsq g₂ h2 h22 f₂ hf2
  have hexp_l : ∫ y, (f₁ y + f₂ y) ^ 2 = (∫ y, f₁ y ^ 2) + 2 * (∫ y, f₁ y * f₂ y) + (∫ y, f₂ y ^ 2) := by
    have hi1 : Integrable (fun y => f₁ y ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using hm1.integrable_norm_pow two_ne_zero
    have hi2 : Integrable (fun y => f₁ y * f₂ y) volume := hm1.integrable_mul hm2
    have hi3 : Integrable (fun y => f₂ y ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using hm2.integrable_norm_pow two_ne_zero
    rw [show (fun y => (f₁ y + f₂ y) ^ 2) = fun y => (f₁ y ^ 2 + 2 * (f₁ y * f₂ y)) + f₂ y ^ 2 by ext y; ring]
    have ha1 := integral_add (hi1.add (hi2.const_mul 2)) hi3
    have ha2 := integral_add hi1 (hi2.const_mul 2)
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, integral_const_mul]
  have hexp_r : ∫ ξ, ‖g₁ ξ + g₂ ξ‖ ^ 2 =
      (∫ ξ, ‖g₁ ξ‖ ^ 2) + 2 * (∫ ξ, (g₁ ξ * starRingEnd ℂ (g₂ ξ)).re) + (∫ ξ, ‖g₂ ξ‖ ^ 2) := by
    have hi_re : Integrable (fun ξ => (g₁ ξ * starRingEnd ℂ (g₂ ξ)).re) volume :=
      Complex.reCLM.integrable_comp (h12.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' h22))
    have hi1n : Integrable (fun ξ => ‖g₁ ξ‖ ^ 2) volume := h12.integrable_norm_pow two_ne_zero
    have hi2n : Integrable (fun ξ => ‖g₂ ξ‖ ^ 2) volume := h22.integrable_norm_pow two_ne_zero
    rw [show (fun ξ => ‖g₁ ξ + g₂ ξ‖ ^ 2) =
      fun ξ => (‖g₁ ξ‖ ^ 2 + 2 * (g₁ ξ * starRingEnd ℂ (g₂ ξ)).re) + ‖g₂ ξ‖ ^ 2 by
        ext ξ; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]
    have hb1 := integral_add (hi1n.add (hi_re.const_mul 2)) hi2n
    have hb2 := integral_add hi1n (hi_re.const_mul 2)
    dsimp only [Pi.add_apply] at hb1 hb2
    rw [hb1, hb2, integral_const_mul]
  rw [hexp_l, hexp_r, h1_sq, h2_sq] at h12_sq
  have hscale : ((2 * Real.pi) ^ m)⁻¹ * (∫ ξ, ‖g₁ ξ‖ ^ 2) +
      2 * (((2 * Real.pi) ^ m)⁻¹ * ∫ ξ, (g₁ ξ * starRingEnd ℂ (g₂ ξ)).re) +
      ((2 * Real.pi) ^ m)⁻¹ * (∫ ξ, ‖g₂ ξ‖ ^ 2) =
    ((2 * Real.pi) ^ m)⁻¹ * ((∫ ξ, ‖g₁ ξ‖ ^ 2) + 2 * (∫ ξ, (g₁ ξ * starRingEnd ℂ (g₂ ξ)).re) + ∫ ξ, ‖g₂ ξ‖ ^ 2) := by ring
  linarith [h12_sq, hscale]

theorem cFun_inner_lCheck_eq {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Integrable f volume)
    (w : Lp ℝ 2 (volume.restrict D)) :
    ∫ y : EuclideanSpace ℝ (Fin m), cFun f y * lCheckFun w y =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        cWt ξ * (Ahat (D.indicator w) ξ * starRingEnd ℂ (Ahat f ξ)).re := by
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hw1 : Integrable (D.indicator w) volume :=
    integrable_indicator_of_lp hD hD_fin w
  let g₁ (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := (cWt ξ : ℂ) * Ahat f ξ
  let g₂ (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := B₁.indicator (Ahat (D.indicator w)) ξ
  have hg1_cont : Continuous g₁ := (Complex.continuous_ofReal.comp cWt_continuous).mul (Ahat_continuous hf)
  have hg1_cs : HasCompactSupport g₁ := (cWt_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hg2_1 : Integrable g₂ volume :=
    ((integrableOn_const (hs := hB_fin.ne) (C := ∫ z, ‖D.indicator w z‖) (hC := by simp)).integrable_indicator hB_m).mono'
      ((Ahat_continuous hw1).aestronglyMeasurable.indicator hB_m)
      (Eventually.of_forall fun ξ => by
        by_cases hξ : ξ ∈ B₁
        · simp only [g₂, Set.indicator_of_mem hξ, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact Ahat_norm_le hw1 ξ
        · simp [g₂, Set.indicator_of_notMem hξ])
  have hg2_2 : MemLp g₂ 2 volume :=
    (memLp_indicator_const 2 hB_m.nullMeasurableSet (∫ z, ‖D.indicator w z‖) (Or.inr hB_fin.ne)).mono'
      ((Ahat_continuous hw1).aestronglyMeasurable.indicator hB_m)
      (Eventually.of_forall fun ξ => by
        by_cases hξ : ξ ∈ B₁
        · simp only [g₂, Set.indicator_of_mem hξ, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact Ahat_norm_le hw1 ξ
        · simp [g₂, Set.indicator_of_notMem hξ])
  have hf1 : ∀ y, (cFun f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g₁ (-y) := fun y => by
    rw [cFun_eq_real hf y]; congr 1; unfold fourierBar
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [g₁]; rw [inner_neg_left, real_inner_comm y ξ]; push_cast; ring_nf
  have hf2 : ∀ y, (lCheckFun w y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ * fourierBar g₂ (-y) := fun y => by
    have hconj : starRingEnd ℂ (fourierBar g₂ (-y)) = fourierBar g₂ (-y) := by
      unfold fourierBar; rw [← integral_conj,
        ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hm : -ξ ∈ B₁ ↔ ξ ∈ B₁ := by simp [B₁, Metric.mem_ball]
      have hneg : Ahat (D.indicator w) (-ξ) = starRingEnd ℂ (Ahat (D.indicator w) ξ) := by
        unfold Ahat fourierBar; rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ D
        · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
          congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        · simp [Set.indicator_of_notMem hz]
      by_cases hξ : ξ ∈ B₁
      · simp only [g₂, Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hξ, map_mul,
          hneg, starRingEnd_self_apply, inner_neg_left, inner_neg_right, neg_neg, ← Complex.exp_conj]
        congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      · simp [g₂, Set.indicator_of_notMem (mt hm.mp hξ), Set.indicator_of_notMem hξ]
    have him : (fourierBar g₂ (-y)).im = 0 := by
      have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
    have hi : Integrable (fun ξ => Complex.exp (-Complex.I * (inner ℝ ξ (-y) : ℂ)) * g₂ ξ) volume :=
      hg2_1.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul hg2_1.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    have hre : (fourierBar g₂ (-y)).re = ∫ ξ in B₁, (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * Ahat (D.indicator w) ξ).re := by
      unfold fourierBar
      rw [show (∫ ξ, Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * g₂ ξ).re =
        ∫ ξ, (Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * g₂ ξ).re from
        (Complex.reCLM.integral_comp_comm (hi.congr (Eventually.of_forall fun ξ => by
          dsimp only; rw [real_inner_comm]))).symm,
        ← integral_indicator hB_m]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ B₁
      · simp only [g₂, Set.indicator_of_mem hξ, inner_neg_left, real_inner_comm y ξ]; congr 2; push_cast; ring
      · simp [g₂, Set.indicator_of_notMem hξ]
    rw [lCheckFun_eq_fourier hD hD_fin w y]
    change _ = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * _
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.ofReal_re, hre]
    · rw [Complex.im_ofReal_mul, Complex.ofReal_im, him, mul_zero]
  rw [inv_fourierBar_inner_eq g₁ g₂ (hg1_cont.integrable_of_hasCompactSupport hg1_cs)
    (hg1_cont.memLp_of_hasCompactSupport hg1_cs) hg2_1 hg2_2 (cFun f) (lCheckFun w) hf1 hf2]
  congr 1; rw [← integral_indicator hB_m]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ B₁
  · simp only [g₁, g₂, Set.indicator_of_mem hξ, mul_assoc, Complex.re_ofReal_mul]
    congr 1
    rw [show Ahat f ξ * starRingEnd ℂ (Ahat (D.indicator w) ξ) =
      starRingEnd ℂ (Ahat (D.indicator w) ξ * starRingEnd ℂ (Ahat f ξ)) by simp [mul_comm]]
    exact Complex.conj_re _
  · have h0 : cWt ξ = 0 := cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)
    simp [g₁, g₂, Set.indicator_of_notMem hξ, h0]

/-- Auxiliary Parseval helper: for an orthonormal family `e` in a real Hilbert space,
if `f` satisfies `⟪w, f⟫ = 0` for every `w` orthogonal to all `e i`, then
`HasSum (fun i => ⟪e i, f⟫ * ⟪e i, g⟫) ⟪f, g⟫` for every `g`. -/
theorem orthonormal_hasSum_inner_of_orth_zero {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ι → H) (he : Orthonormal ℝ e) (f g : H)
    (horth : ∀ w : H, (∀ i, ⟪e i, w⟫_ℝ = 0) → ⟪w, f⟫_ℝ = 0) :
    HasSum (fun i => ⟪e i, f⟫_ℝ * ⟪e i, g⟫_ℝ) ⟪f, g⟫_ℝ := by
  let S : Submodule ℝ H := (Submodule.span ℝ (Set.range e)).topologicalClosure
  haveI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmem : f ∈ S := by
    rw [← Submodule.orthogonal_orthogonal S]
    intro w hw
    exact horth w fun i => by
      exact hw (e i) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  let v : ι → S := fun i => ⟨e i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have h0 : ∀ i, ⟪e i, w.1⟫_ℝ = 0 := fun i => hw (v i) (Submodule.subset_span ⟨i, rfl⟩)
    have hmem_orth : w.1 ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hcl : ∀ x ∈ Submodule.span ℝ (Set.range e), ⟪x, w.1⟫_ℝ = 0 := fun x hx =>
        Submodule.span_induction (fun y ⟨i, hi⟩ => by rw [← hi]; exact h0 i)
          (inner_zero_left _)
          (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hx
      have hclosed : IsClosed {x : H | ⟪x, w.1⟫_ℝ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact closure_minimal (fun x hx => hcl x hx) hclosed hu
    exact Subtype.ext (inner_self_eq_zero.mp (hmem_orth w.1 w.2))
  let b : HilbertBasis ι ℝ S := HilbertBasis.mkOfOrthogonalEqBot (v := v) he hsp
  have hb_coe : ∀ i, (b i).1 = e i := fun i =>
    congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (v := v) he hsp) i)
  let gS : S := ⟨S.starProjection g, S.starProjection_apply_mem g⟩
  have h1 := b.hasSum_inner_mul_inner ⟨f, hmem⟩ gS
  have hinner_fg : ⟪(⟨f, hmem⟩ : S), gS⟫_ℝ = ⟪f, g⟫_ℝ := by
    change ⟪f, S.starProjection g⟫_ℝ = ⟪f, g⟫_ℝ
    have hdiff : ⟪f, g - S.starProjection g⟫_ℝ = 0 := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := S) g
      exact this f hmem
    rw [inner_sub_right] at hdiff; linarith
  have hinner_eg : ∀ i, ⟪b i, gS⟫_ℝ = ⟪e i, g⟫_ℝ := fun i => by
    have hei : e i ∈ S := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    have hdiff : ⟪e i, g - S.starProjection g⟫_ℝ = 0 := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := S) g
      exact this (e i) hei
    rw [inner_sub_right] at hdiff
    change ⟪(b i).1, S.starProjection g⟫_ℝ = ⟪e i, g⟫_ℝ
    rw [hb_coe i]; linarith
  rw [hinner_fg] at h1
  refine h1.congr_fun fun i => ?_
  rw [hinner_eg i]
  have hb_eq : ⟪(⟨f, hmem⟩ : S), b i⟫_ℝ = ⟪e i, f⟫_ℝ := by
    change ⟪f, (b i).1⟫_ℝ = ⟪e i, f⟫_ℝ; rw [hb_coe i, real_inner_comm]
  rw [hb_eq]

/-- Spatial inner product `∫_D w(y) * cFun f y dy = ((2π)^m)⁻¹ ∫_{B₁} cWt ξ (Ahat (D.indicator w) ξ * conj(Ahat f ξ)).re dξ`. -/
theorem spatial_inner_cFun_eq_D {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (w : Lp ℝ 2 (volume.restrict D)) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Integrable f volume) :
    ∫ y in D, w y * cFun f y =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        cWt ξ * (Ahat (D.indicator w) ξ * starRingEnd ℂ (Ahat f ξ)).re := by
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hw1 : Integrable (fun y => w y) μD := (Lp.memLp w).integrable one_le_two
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      Complex.exp (Complex.I * (inner ℝ p.2 p.1 : ℂ)) * ((cWt p.2 : ℂ) * Ahat f p.2) * (w p.1 : ℂ))
      (μD.prod volume) := by
    have h1 : Integrable (fun ξ => cWt ξ * ‖Ahat f ξ‖) volume :=
      (cWt_continuous.mul (Ahat_continuous hf).norm).integrable_of_hasCompactSupport
        cWt_hasCompactSupport.mul_right
    refine (hw1.norm.mul_prod h1).mono'
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.inner continuous_fst)))).mul
        ((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd |>.mul
          ((Ahat_continuous hf).comp continuous_snd))).aestronglyMeasurable.mul
        ((Complex.ofRealCLM.integrable_comp hw1).aestronglyMeasurable.comp_fst))
      (Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_mul,
          show Complex.I * (inner ℝ p.2 p.1 : ℂ) = -Complex.I * ((-inner ℝ p.2 p.1 : ℝ) : ℂ) by push_cast; ring,
          norm_exp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _),
          Complex.norm_real, mul_comm])
  have hc_real : ∀ y, (cFun f y : ℂ) = ((2 * Real.pi) ^ m)⁻¹ *
      ∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ) := fun y =>
    cFun_eq_real hf y
  have hlhs_c : ((∫ y in D, w y * cFun f y : ℝ) : ℂ) =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ y, (∫ ξ,
        Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ) * (w y : ℂ)) ∂μD := by
    have hwc_int : Integrable (fun y => w y * cFun f y) μD :=
      (Lp.memLp w).integrable_mul ((cFun_memLp_two_and_plancherel hf).1.mono_measure Measure.restrict_le_self)
    rw [show ((∫ y in D, w y * cFun f y : ℝ) : ℂ) = ∫ y, ((w y * cFun f y : ℝ) : ℂ) ∂μD from
      (Complex.ofRealCLM.integral_comp_comm hwc_int).symm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [Complex.ofReal_mul, hc_real y, ← mul_assoc, mul_comm (w y : ℂ), mul_assoc, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; ring)
  rw [MeasureTheory.integral_integral_swap
    (f := fun y ξ => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat f ξ) * (w y : ℂ)) hprod] at hlhs_c
  have hrhs_c : ∫ ξ, ∫ y, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) *
        ((cWt ξ : ℂ) * Ahat f ξ) * (w y : ℂ) ∂μD =
      ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat f ξ * starRingEnd ℂ (Ahat (D.indicator w) ξ)) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ B₁
    · rw [Set.indicator_of_mem hξ]
      have hA_conj : starRingEnd ℂ (Ahat (D.indicator w) ξ) =
          ∫ y, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * (w y : ℂ) ∂μD := by
        unfold Ahat fourierBar; rw [← integral_indicator hD, ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ D
        · simp only [Set.indicator_of_mem hy, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        · simp [Set.indicator_of_notMem hy]
      rw [hA_conj, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    · rw [Set.indicator_of_notMem hξ]
      have h0 : cWt ξ = 0 := cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)
      simp [h0]
  rw [hrhs_c] at hlhs_c
  have hre := congrArg Complex.re hlhs_c
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  rw [hre]; congr 1
  have hint_c : IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat f ξ * starRingEnd ℂ (Ahat (D.indicator w) ξ))) B₁ volume :=
    (((Complex.continuous_ofReal.comp cWt_continuous).mul ((Ahat_continuous hf).mul
      (Complex.continuous_conj.comp (Ahat_continuous (integrable_indicator_of_lp hD hD_fin w))))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  rw [show (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat f ξ * starRingEnd ℂ (Ahat (D.indicator w) ξ))).re =
    ∫ ξ in B₁, ((cWt ξ : ℂ) * (Ahat f ξ * starRingEnd ℂ (Ahat (D.indicator w) ξ))).re from
    (Complex.reCLM.integral_comp_comm hint_c).symm]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ _ => ?_
  rw [Complex.re_ofReal_mul]
  congr 1
  rw [show Ahat f ξ * starRingEnd ℂ (Ahat (D.indicator w) ξ) =
    starRingEnd ℂ (Ahat (D.indicator w) ξ * starRingEnd ℂ (Ahat f ξ)) by simp [mul_comm]]
  exact Complex.conj_re _


end SectionIneqFinalProof

end DirichletHalfOrder
