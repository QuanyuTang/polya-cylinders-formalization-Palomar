module

public import Mathlib
public import NeumannHalfOrder.Defs
public import NeumannHalfOrder.Constants
public import NeumannHalfOrder.LinePotential
public import NeumannHalfOrder.LineTrace
public import NeumannHalfOrder.Transverse

/-!
# Slice potential, trial operator, and the strict Neumann half-order bound for `d ≥ 2`

This module formalizes:
* `slicePotential` (`def:trial`, Lemma `lem:trace-slice`):
  `U_{jk}(x) = (p_j · p_k - L) ∫_{Ω_x} conj(φ_j(y)) φ_k(y) dy`,
  with `-I(U) = |Ω| b^{-n} F(θ)`.
* `trialOp` (`def:trial`, Lemma `lem:trial`):
  `T f = (∑_{k ∈ S} f_k(x) φ_k(y))|_Ω`, satisfying `T f ∈ H¹(Ω)`,
  `‖T f‖_Ω² ≤ ‖f‖₂²`, and `ℰ_Ω[T f] - L ‖T f‖_Ω² ≤ q_U[f]`.
* `shift_bound` (Proposition `prop:shift`): `4 R_Ω(L) ≥ |Ω| b^{-n} F(θ)`.
* `half_order_dim_ge_two` (Proposition `prop:high`): Theorem `thm:half` for `d ≥ 2`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Complex Topology

namespace NeumannHalfOrder

/-- Splitting `ℝ^{n+1} ≃ₗᵢ[ℝ] ℝ × ℝ^n` into first coordinate `x` and last `n` coordinates `y`. -/
def splitFirstEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  { toFun := fun z => WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n => z i.succ))
    invFun := fun p => WithLp.toLp 2 (Fin.cons p.fst (fun i : Fin n => p.snd i))
    left_inv := fun z => by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    right_inv := fun p => by
      apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective
      ext i <;> simp
    map_add' := fun _ _ => by
      apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective
      ext i <;> simp
    map_smul' := fun _ _ => by
      apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective
      ext i <;> simp
    norm_map' := fun z => by
      have hsq : ‖WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n => z i.succ))‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_succ]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Slice `Ω_x = {y ∈ ℝ^n : (x, y) ∈ Ω}` of `Ω ⊂ ℝ^{n+1}` at first coordinate `x`. -/
def sliceSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (x : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (splitFirstEquiv n).symm (WithLp.toLp 2 (x, y)) ∈ Ω}

/-- Measure-preserving map `ℝ^{n+1} ≃ᵐ ℝ × ℝ^n`. -/
noncomputable def splitFirstMeasEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (splitFirstEquiv n).toHomeomorph.toMeasurableEquiv.trans
    (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

lemma splitFirstMeasEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (splitFirstMeasEquiv n) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → (Fin (n + 1) → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have h3 : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      ((PiLp.volume_preserving_ofLp (Fin n)).symm (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
  have hcomp := h3.comp (h2.comp h1)
  have heq : (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ∘
      WithLp.ofLp) = splitFirstMeasEquiv n := by
    funext x
    refine Prod.ext ?_ ?_
    · simp [splitFirstMeasEquiv, splitFirstEquiv, MeasurableEquiv.piFinSuccAbove_apply]
    · exact congr_arg (WithLp.toLp 2) (funext fun i => by
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        rfl)
  rw [← heq]; exact hcomp

/-- Helper: partial derivative of `planeWave b p` in direction `i` equals `i p_i planeWave b p`. -/
lemma hasFDerivAt_planeWave {n : ℕ} (b : ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (planeWave b p)
      ((Complex.I * planeWave b p y) • (Complex.ofRealCLM.comp (innerSL ℝ p))) y := by
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Complex.I * (inner ℝ p z : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ p))) y := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (inner ℝ p z : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ p)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (innerSL ℝ p).hasFDerivAt
    exact h1.const_mul Complex.I
  have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Complex.exp (Complex.I * (inner ℝ p z : ℂ)))
      (Complex.exp (Complex.I * (inner ℝ p y : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ p)))) y :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt y hlin
  have hmul := hexp.const_mul ((b ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
  refine hmul.congr_fderiv ?_
  ext v; simp [planeWave, smul_eq_mul]; ring

/-- Helper: `∑_i conj(∂_i φ_j) ∂_i φ_k = (p_j · p_k) conj(φ_j) φ_k` (Lemma `lem:waves`). -/
lemma planeWave_grad_inner {n : ℕ} (b : ℝ) (pj pk y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n,
      starRingEnd ℂ (fderiv ℝ (planeWave b pj) y (EuclideanSpace.single i 1)) *
        fderiv ℝ (planeWave b pk) y (EuclideanSpace.single i 1) =
    (inner ℝ pj pk : ℂ) * (starRingEnd ℂ (planeWave b pj y) * planeWave b pk y) := by
  have hd : ∀ (p : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      fderiv ℝ (planeWave b p) y (EuclideanSpace.single i 1) =
        Complex.I * (p i : ℂ) * planeWave b p y := fun p i => by
    rw [(hasFDerivAt_planeWave b p y).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    have hinner : inner ℝ p (EuclideanSpace.single i 1) = p i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hinner]; ring
  simp_rw [hd]
  have hterm : ∀ i : Fin n,
      starRingEnd ℂ (Complex.I * (pj i : ℂ) * planeWave b pj y) *
        (Complex.I * (pk i : ℂ) * planeWave b pk y) =
      ((pj i * pk i : ℝ) : ℂ) * (starRingEnd ℂ (planeWave b pj y) * planeWave b pk y) := by
    intro i
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
    have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    linear_combination (pj i : ℂ) * (pk i : ℂ) * starRingEnd ℂ (planeWave b pj y) * planeWave b pk y * hI
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Helper: `‖planeWave b p y‖ = b^{-n/2}` for `b > 0`. -/
lemma norm_planeWave {n : ℕ} {b : ℝ} (hb : 0 < b) (p y : EuclideanSpace ℝ (Fin n)) :
    ‖planeWave b p y‖ = b ^ (-(n : ℝ) / 2) := by
  unfold planeWave
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hb _),
    Complex.norm_exp]
  have hre : (Complex.I * (inner ℝ p y : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]

/-- Helper: `volume (transBox n b) = ENNReal.ofReal (b ^ n)` for `b > 0`. -/
lemma volume_transBox {n : ℕ} {b : ℝ} (hb : 0 < b) :
    volume (transBox n b) = ENNReal.ofReal (b ^ n) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_ofLp (ι := Fin n)
  have hpre : transBox n b = e.symm ⁻¹' Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-b / 2) (b / 2)) := by
    ext y; simp [transBox, e]
  rw [hpre, hmp.measure_preimage_equiv,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => volume) from rfl,
    Measure.pi_pi]
  simp only [Real.volume_Ioo, show b / 2 - (-b / 2) = b by ring, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow hb.le n).symm

private lemma norm_single_eq_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

private lemma testFunction_diff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : TestFunction Ω ψ) :
    Differentiable ℝ ψ ∧ Continuous (fderiv ℝ ψ) := by
  have h1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  exact ⟨h1.differentiable one_ne_zero, h1.continuous_fderiv one_ne_zero⟩

private lemma continuous_planeWave {n : ℕ} (b : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    Continuous (planeWave b p) := by
  unfold planeWave
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ p).continuous)))

private lemma memLp_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ S, f i x) p μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (S : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_coord {m : ℕ} {f : ℝ → Vec m} (hf : MemLp f 2 volume) (j : Fin m) :
    MemLp (fun x : ℝ => f x j) 2 volume :=
  hf.norm.mono'
    ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => PiLp.norm_apply_le (f x) j)

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (F : ι → α → ℂ) (hF : ∀ i ∈ S, Integrable (F i) μ) :
    ∫ y, ∑ i ∈ S, F i y ∂μ = ∑ i ∈ S, ∫ y, F i y ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrest := integrable_finset_sum' s F fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s)) hrest,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma differentiableAt_sliceTerm {n m : ℕ} {b : ℝ}
    {f : ℝ → Vec m} (hf : ContDiff ℝ 1 f) (p : EuclideanSpace ℝ (Fin n)) (j : Fin m)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      f (z 0) j * planeWave b p (WithLp.toLp 2 (fun i : Fin n => z i.succ))) w := by
  let projℂ : Vec m →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
  let proj0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let projTail : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n => EuclideanSpace.proj (𝕜 := ℝ) i.succ)
  have d1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) => f (proj0 z) j)
      (projℂ.comp ((fderiv ℝ f (proj0 w)).comp proj0)) w :=
    projℂ.hasFDerivAt.comp w ((hf.differentiable (by norm_num) (proj0 w)).hasFDerivAt.comp w proj0.hasFDerivAt)
  have d2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) => planeWave b p (projTail z))
      ((fderiv ℝ (planeWave b p) (projTail w)).comp projTail) w :=
    (hasFDerivAt_planeWave b p (projTail w)).differentiableAt.hasFDerivAt.comp w projTail.hasFDerivAt
  exact (d1.mul d2).differentiableAt

private lemma slice_U_measurable {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    {b L : ℝ} (hb : 0 < b) (pvec : Fin m → EuclideanSpace ℝ (Fin n)) (j k : Fin m) :
    AEStronglyMeasurable
      (fun x : ℝ => ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
        ∫ y in sliceSet Ω x, starRingEnd ℂ (planeWave b (pvec j) y) * planeWave b (pvec k) y)
      volume := by
  have hslice_meas : ∀ x : ℝ, MeasurableSet (sliceSet Ω x) := fun x =>
    hΩ_meas.preimage ((splitFirstEquiv n).symm.continuous.comp
      ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.continuous.comp
        (continuous_const.prodMk continuous_id))).measurable
  refine AEStronglyMeasurable.const_mul ?_ _
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ :=
    ((splitFirstMeasEquiv n).symm ⁻¹' Ω).indicator fun p =>
      starRingEnd ℂ (planeWave b (pvec j) p.2) * planeWave b (pvec k) p.2
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((Complex.continuous_conj.comp (continuous_planeWave b (pvec j))).comp continuous_snd).mul
      ((continuous_planeWave b (pvec k)).comp continuous_snd)).aestronglyMeasurable.indicator
      (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable)
  have hF_int : Integrable F (volume.prod volume) := by
    have hfin_pre : (volume.prod volume) ((splitFirstMeasEquiv n).symm ⁻¹' Ω) < ⊤ := by
      rw [(splitFirstMeasEquiv_measurePreserving n).symm.measure_preimage_equiv]
      exact hΩ_fin
    have hdom := integrableOn_const (hs := hfin_pre.ne) (C := b ^ (-(n : ℝ)))
    refine (hdom.integrable_indicator (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable)).mono' hF_meas ?_
    filter_upwards with p
    by_cases hp : p ∈ (splitFirstMeasEquiv n).symm ⁻¹' Ω
    · simp only [F, Set.indicator_of_mem hp]
      rw [norm_mul, Complex.norm_conj, norm_planeWave hb, norm_planeWave hb, ← Real.rpow_add hb]
      rw [show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring]
    · simp [F, hp]
  have hslice_eq : ∀ x, ∫ y in sliceSet Ω x,
        starRingEnd ℂ (planeWave b (pvec j) y) * planeWave b (pvec k) y =
      ∫ y, F (x, y) := fun x => by
    rw [← integral_indicator (hslice_meas x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hmem_iff : (x, y) ∈ (splitFirstMeasEquiv n).symm ⁻¹' Ω ↔ y ∈ sliceSet Ω x := by
      simp [sliceSet, splitFirstMeasEquiv]
    by_cases hy : y ∈ sliceSet Ω x
    · rw [Set.indicator_of_mem hy]
      exact (Set.indicator_of_mem (hmem_iff.mpr hy)
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
          starRingEnd ℂ (planeWave b (pvec j) p.2) * planeWave b (pvec k) p.2)).symm
    · rw [Set.indicator_of_notMem hy]
      exact (Set.indicator_of_notMem (mt hmem_iff.mp hy)
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
          starRingEnd ℂ (planeWave b (pvec j) p.2) * planeWave b (pvec k) p.2)).symm
  simp_rw [hslice_eq]
  exact hF_int.aestronglyMeasurable.integral_prod_right'

private lemma slice_U_hermitian {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_meas : MeasurableSet Ω)
    {b L : ℝ} (hb : 0 < b) (hslice_sub : ∀ x : ℝ, sliceSet Ω x ⊆ transBox n b)
    (pvec : Fin m → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    (Matrix.of fun j k =>
      ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
        ∫ y in sliceSet Ω x, starRingEnd ℂ (planeWave b (pvec j) y) * planeWave b (pvec k) y).conjTranspose =
    Matrix.of fun j k =>
      ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
        ∫ y in sliceSet Ω x, starRingEnd ℂ (planeWave b (pvec j) y) * planeWave b (pvec k) y := by
  have hslice_meas : MeasurableSet (sliceSet Ω x) :=
    hΩ_meas.preimage ((splitFirstEquiv n).symm.continuous.comp
      ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.continuous.comp
        (continuous_const.prodMk continuous_id))).measurable
  ext j k
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_mul,
    Complex.conj_ofReal, real_inner_comm (pvec k) (pvec j)]
  congr 1
  have hint : IntegrableOn (fun y => starRingEnd ℂ (planeWave b (pvec k) y) * planeWave b (pvec j) y)
      (sliceSet Ω x) volume := by
    have hfin_sl : volume (sliceSet Ω x) < ⊤ :=
      lt_of_le_of_lt (measure_mono (hslice_sub x)) (by rw [volume_transBox hb]; exact ENNReal.ofReal_lt_top)
    refine (integrableOn_const (hs := hfin_sl.ne) (C := b ^ (-(n : ℝ)))).mono' ?_ ?_
    · exact ((Complex.continuous_conj.comp (continuous_planeWave b (pvec k))).mul
        (continuous_planeWave b (pvec j))).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul, Complex.norm_conj, norm_planeWave hb, norm_planeWave hb, ← Real.rpow_add hb]
      rw [show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring]
  have hcc := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
  change (starRingEnd ℂ) (∫ y in sliceSet Ω x,
    starRingEnd ℂ (planeWave b (pvec k) y) * planeWave b (pvec j) y) = _
  refine hcc.trans (setIntegral_congr_fun hslice_meas fun y _ => ?_)
  simp [mul_comm]

set_option maxHeartbeats 800000 in
/-- Proposition `prop:shift`: for every `n ≥ 1`, nonempty bounded Lipschitz open set
`Ω ⊂ ℝ^{n+1}`, `L > 0`, box `(-a, a) × (-b/2, b/2)^n ⊇ Ω`, and shift `θ ∈ ℝ^n`,
`4 R_Ω(L) ≥ |Ω| b^{-n} F(θ)`. -/
theorem shift_bound {n : ℕ} (_hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hbox : ∀ z ∈ Ω, |z 0| < a ∧ WithLp.toLp 2 (fun i : Fin n => z i.succ) ∈ transBox n b)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal ((volume Ω).toReal * b ^ (-(n : ℤ)) * shiftedSum (2 * Real.pi / b) L θ) ≤
      ENNReal.ofReal 4 * neumannRieszMean Ω L := by
  set h : ℝ := 2 * Real.pi / b
  have hh : 0 < h := by positivity
  have hS_fin : (activeSet h L θ).Finite := activeSet_finite hh hL θ
  let S : Finset (Fin n → ℤ) := hS_fin.toFinset
  by_cases hS_empty : S = ∅
  · have hF0 : shiftedSum h L θ = 0 := by
      unfold shiftedSum
      have hzero : (fun k : Fin n → ℤ => max (L - ‖shiftedMom h θ k‖ ^ 2) 0) = fun _ => 0 :=
        funext fun k => by
          have hnot : k ∉ activeSet h L θ := fun hk => by
            have : k ∈ S := hS_fin.mem_toFinset.mpr hk
            rw [hS_empty] at this; simp at this
          simp only [activeSet, Set.mem_ofPred_eq, not_lt] at hnot
          exact max_eq_right (sub_nonpos.mpr hnot)
      rw [hzero, tsum_zero]
    rw [hF0, mul_zero, ENNReal.ofReal_zero]; exact bot_le
  set m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS_empty)
  have hcard : Fintype.card S = m := Fintype.card_coe S
  let enum : Fin m ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let pvec (j : Fin m) : EuclideanSpace ℝ (Fin n) := shiftedMom h θ (enum j).1
  let φ (j : Fin m) : EuclideanSpace ℝ (Fin n) → ℂ := planeWave b (pvec j)
  have hp_lt : ∀ j : Fin m, ‖pvec j‖ ^ 2 < L := fun j => hS_fin.mem_toFinset.mp (enum j).2
  have hΩ_meas : MeasurableSet Ω := hopen.measurableSet
  have hΩ_fin : volume Ω < ⊤ := hbdd.measure_lt_top
  have hbox_meas : MeasurableSet (transBox n b) := by
    have : transBox n b = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-b / 2) (b / 2)) := by
      ext y; simp [transBox]
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
  have hslice_sub : ∀ x : ℝ, sliceSet Ω x ⊆ transBox n b := fun x y hy => (hbox _ hy).2
  have hslice_meas : ∀ x : ℝ, MeasurableSet (sliceSet Ω x) := fun x =>
    hΩ_meas.preimage ((splitFirstEquiv n).symm.continuous.comp
      ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.continuous.comp
        (continuous_const.prodMk continuous_id))).measurable
  have hφ_cont : ∀ j : Fin m, Continuous (φ j) := fun j => continuous_planeWave b (pvec j)
  -- Define the slice potential `U` (Definition `def:trial`, Lemma `lem:trace-slice`).
  let Ufun (x : ℝ) : Mat m := Matrix.of fun j k =>
    ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
      ∫ y in sliceSet Ω x, starRingEnd ℂ (φ j y) * φ k y
  have hU_entry_bd : ∀ x j k, ‖Ufun x j k‖ ≤ 2 * L := by
    intro x j k
    simp only [Ufun, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : |inner ℝ (pvec j) (pvec k) - L| ≤ 2 * L := by
      have h1 : |inner ℝ (pvec j) (pvec k)| ≤ L := by
        calc |inner ℝ (pvec j) (pvec k)|
            ≤ ‖pvec j‖ * ‖pvec k‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul
              ((Real.lt_sqrt (norm_nonneg _)).mpr (hp_lt j)).le
              ((Real.lt_sqrt (norm_nonneg _)).mpr (hp_lt k)).le
              (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = L := Real.mul_self_sqrt hL.le
      rw [abs_le] at h1 ⊢; constructor <;> linarith
    have hint_bd : ‖∫ y in sliceSet Ω x, starRingEnd ℂ (φ j y) * φ k y‖ ≤ 1 := by
      have hfin_s : volume (sliceSet Ω x) ≤ ENNReal.ofReal (b ^ n) :=
        (measure_mono (hslice_sub x)).trans_eq (volume_transBox hb)
      have hpt : ∀ y, ‖starRingEnd ℂ (φ j y) * φ k y‖ = b ^ (-(n : ℝ)) := fun y => by
        rw [norm_mul, Complex.norm_conj, norm_planeWave hb, norm_planeWave hb,
          ← Real.rpow_add hb]; congr 1; ring
      have hfin_sl : volume (sliceSet Ω x) < ⊤ := lt_of_le_of_lt hfin_s ENNReal.ofReal_lt_top
      calc ‖∫ y in sliceSet Ω x, starRingEnd ℂ (φ j y) * φ k y‖
          ≤ ∫ y in sliceSet Ω x, ‖starRingEnd ℂ (φ j y) * φ k y‖ := norm_integral_le_integral_norm _
        _ = (volume (sliceSet Ω x)).toReal * b ^ (-(n : ℝ)) := by
            simp_rw [hpt]; simp [Measure.real_def]
        _ ≤ b ^ n * b ^ (-(n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hb _).le
            rw [← ENNReal.toReal_ofReal (pow_nonneg hb.le n)]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin_s
        _ = 1 := by rw [← Real.rpow_natCast b n, ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
    calc |inner ℝ (pvec j) (pvec k) - L| * ‖∫ y in sliceSet Ω x, starRingEnd ℂ (φ j y) * φ k y‖
        ≤ (2 * L) * 1 := mul_le_mul hcoeff hint_bd (norm_nonneg _) (by positivity)
      _ = 2 * L := mul_one _
  have hP_ex : ∃ P : MatrixPotential m, P.U = Ufun := ⟨
    { U := Ufun
      measurable := fun j k => slice_U_measurable hΩ_meas hΩ_fin hb pvec j k
      hermitian := fun x => slice_U_hermitian hΩ_meas hb hslice_sub pvec x
      a := a
      a_pos := ha
      support := fun x hx => by
        have hemp : sliceSet Ω x = ∅ := by
          ext y; simp only [sliceSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hmem
          have := (hbox _ hmem).1
          have h0 : ((splitFirstEquiv n).symm (WithLp.toLp 2 (x, y))) 0 = x := by
            change (Fin.cons (α := fun _ => ℝ) x (fun i : Fin n => y i)) 0 = x; rfl
          rw [h0] at this; linarith
        ext j k; simp [Ufun, hemp]
      M := 2 * L * (m : ℝ)
      M_pos := by positivity
      bound := fun x => by
        unfold matOpNorm
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have hsq : ‖Matrix.toEuclideanLin (Ufun x) v‖ ^ 2 ≤ (2 * L * (m : ℝ) * ‖v‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin m, ‖(Matrix.toEuclideanLin (Ufun x) v) j‖ ^ 2
              ≤ ∑ _j : Fin m, ((m : ℝ) * (2 * L) ^ 2 * ‖v‖ ^ 2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hcoord : ‖∑ k : Fin m, Ufun x j k * v k‖ ≤ (2 * L) * ∑ k : Fin m, ‖v k‖ := by
                  calc ‖∑ k : Fin m, Ufun x j k * v k‖
                      ≤ ∑ k : Fin m, ‖Ufun x j k * v k‖ := norm_sum_le Finset.univ _
                    _ = ∑ k : Fin m, ‖Ufun x j k‖ * ‖v k‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
                    _ ≤ ∑ k : Fin m, (2 * L) * ‖v k‖ :=
                        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hU_entry_bd x j k) (norm_nonneg _)
                    _ = (2 * L) * ∑ k : Fin m, ‖v k‖ := (Finset.mul_sum _ _ _).symm
                have hcs : (∑ k : Fin m, ‖v k‖) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, ‖v k‖ ^ 2 := by
                  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun k : Fin m => ‖v k‖)
                  rwa [Finset.card_fin] at h
                calc ‖(Matrix.toEuclideanLin (Ufun x) v) j‖ ^ 2
                    ≤ ((2 * L) * ∑ k : Fin m, ‖v k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcoord 2
                  _ = (2 * L) ^ 2 * (∑ k : Fin m, ‖v k‖) ^ 2 := mul_pow _ _ _
                  _ ≤ (2 * L) ^ 2 * ((m : ℝ) * ∑ k : Fin m, ‖v k‖ ^ 2) :=
                      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
                  _ = (m : ℝ) * (2 * L) ^ 2 * ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; ring
            _ = (2 * L * (m : ℝ) * ‖v‖) ^ 2 := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq }, rfl⟩
  obtain ⟨P, hPU⟩ := hP_ex
  -- Trace identity: `-P.traceIntegral.re = |Ω| * b^{-n} * shiftedSum h L θ` (Lemma `lem:trace-slice`).
  have htrace : -P.traceIntegral.re = (volume Ω).toReal * b ^ (-(n : ℤ)) * shiftedSum h L θ := by
    have hdiag : ∀ x j, Ufun x j j =
        (((‖pvec j‖ ^ 2 - L) * b ^ (-(n : ℤ)) * (volume (sliceSet Ω x)).toReal : ℝ) : ℂ) := fun x j => by
      simp only [Ufun, Matrix.of_apply, real_inner_self_eq_norm_sq]
      have hpt : ∀ y, starRingEnd ℂ (φ j y) * φ j y = ((b ^ (-(n : ℤ)) : ℝ) : ℂ) := fun y => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        change ((‖planeWave b (pvec j) y‖ ^ 2 : ℝ) : ℂ) = _
        rw [norm_planeWave hb, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le]
        rw [show (-(n : ℝ) / 2 * (2 : ℕ)) = -(n : ℝ) by push_cast; ring,
          Real.rpow_neg hb.le, Real.rpow_natCast, zpow_neg, zpow_natCast]
      simp_rw [hpt]; simp [Measure.real_def]; push_cast; ring
    have hsum_F : shiftedSum h L θ = ∑ j : Fin m, (L - ‖pvec j‖ ^ 2) := by
      have h1 : shiftedSum h L θ = ∑ k ∈ S, (L - ‖shiftedMom h θ k‖ ^ 2) := by
        unfold shiftedSum
        rw [tsum_eq_sum fun k hk => by
          have hnot : k ∉ activeSet h L θ := fun hmem => hk (hS_fin.mem_toFinset.mpr hmem)
          simp only [activeSet, Set.mem_ofPred_eq, not_lt] at hnot
          exact max_eq_right (sub_nonpos.mpr hnot)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : ‖shiftedMom h θ k‖ ^ 2 < L := hS_fin.mem_toFinset.mp hk
        exact max_eq_left (sub_nonneg.mpr hlt.le)
      rw [h1]
      exact (Finset.sum_nbij (fun j : Fin m => (enum j).1) (fun j _ => (enum j).2)
        (fun a _ b _ heq => enum.injective (Subtype.ext heq))
        (fun k hk => ⟨enum.symm ⟨k, hk⟩, Finset.mem_univ _, by simp [enum.apply_symm_apply]⟩)
        (fun _ _ => rfl)).symm
    have hvol_fubini : ∫ x : ℝ, (volume (sliceSet Ω x)).toReal = (volume Ω).toReal := by
      have hpre_fin : (volume.prod volume) ((splitFirstMeasEquiv n).symm ⁻¹' Ω) < ⊤ := by
        rw [(splitFirstMeasEquiv_measurePreserving n).symm.measure_preimage_equiv]; exact hΩ_fin
      have h1 := Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable)
      rw [(splitFirstMeasEquiv_measurePreserving n).symm.measure_preimage_equiv] at h1
      have heq_sl : ∀ x, Prod.mk x ⁻¹' ((splitFirstMeasEquiv n).symm ⁻¹' Ω) = sliceSet Ω x := fun x => by
        ext y; simp [sliceSet, splitFirstMeasEquiv]
      simp_rw [heq_sl] at h1
      have hfin_ae : ∀ᵐ x : ℝ ∂volume, volume (sliceSet Ω x) < ⊤ :=
        Eventually.of_forall fun x =>
          lt_of_le_of_lt (measure_mono (hslice_sub x))
            (by rw [volume_transBox hb]; exact ENNReal.ofReal_lt_top)
      have hmeas_sl : AEMeasurable (fun x => volume (sliceSet Ω x)) volume :=
        (measurable_measure_prodMk_left (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable)).aemeasurable.congr
          (Eventually.of_forall fun x => by dsimp only; rw [heq_sl x])
      rw [h1, integral_toReal hmeas_sl hfin_ae]
    have htr_eq : P.traceIntegral.re =
        ∫ x : ℝ, (∑ j : Fin m, (‖pvec j‖ ^ 2 - L)) * b ^ (-(n : ℤ)) * (volume (sliceSet Ω x)).toReal := by
      unfold MatrixPotential.traceIntegral
      have hint : Integrable (fun x : ℝ => Matrix.trace (P.U x)) volume := by
        change Integrable (fun x : ℝ => ∑ j : Fin m, P.U x j j) volume
        exact integrable_finset_sum' Finset.univ _ fun a _ => P.entry_integrable a a
      have hcomm := Complex.reCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum, hPU]
      have hterm : ∑ j : Fin m, (Ufun x j j).re =
          ∑ j : Fin m, (‖pvec j‖ ^ 2 - L) * b ^ (-(n : ℤ)) * (volume (sliceSet Ω x)).toReal :=
        Finset.sum_congr rfl fun j _ => by rw [hdiag x j, Complex.ofReal_re]
      rw [hterm, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [htr_eq, integral_const_mul, hvol_fubini, hsum_F]
    rw [show -((∑ j : Fin m, (‖pvec j‖ ^ 2 - L)) * b ^ (-(n : ℤ)) * (volume Ω).toReal) =
        (volume Ω).toReal * b ^ (-(n : ℤ)) * ∑ j : Fin m, (-(‖pvec j‖ ^ 2 - L)) by
      rw [Finset.sum_neg_distrib]; ring]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  -- Define the trial operator `T : (ℝ → Vec m) →ₗ[ℂ] L2 Ω` and verify `eq:transfer`!
  -- `w_f(z) = ∑_j f_j(z 0) φ_j(z_tail)`.
  let wf (f : ℝ → Vec m) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
    ∑ j : Fin m, f (z 0) j * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ))
  have hwf_mem : ∀ f, IsLineTrial f → MemLp (wf f) 2 (volume.restrict Ω) := by
    intro f hf
    refine memLp_finset_sum' Finset.univ _ fun j _ => ?_
    have hf_j : MemLp (fun x : ℝ => f x j) 2 volume := memLp_coord hf.2.1 j
    have hprod_mem : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        f p.1 j * φ j p.2) 2 (volume.prod (volume.restrict (transBox n b))) := by
      haveI : IsFiniteMeasure (volume.restrict (transBox n b)) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_transBox hb]; exact ENNReal.ofReal_lt_top⟩
      have hf1 : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) => f p.1 j) 2
          (volume.prod (volume.restrict (transBox n b))) :=
        hf_j.comp_fst (volume.restrict (transBox n b))
      exact (hf1.norm.const_mul (b ^ (-(n : ℝ) / 2))).mono'
        (hf1.aestronglyMeasurable.mul ((hφ_cont j).comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [norm_mul]; change ‖f p.1 j‖ * ‖planeWave b (pvec j) p.2‖ ≤ _
          rw [norm_planeWave hb, mul_comm])
    have hmp_sub : MeasurePreserving (splitFirstMeasEquiv n) (volume.restrict Ω)
        ((volume.prod (volume.restrict (transBox n b))).restrict ((splitFirstMeasEquiv n).symm ⁻¹' Ω)) := by
      have hpre_sub : (splitFirstMeasEquiv n).symm ⁻¹' Ω ⊆ Set.univ ×ˢ transBox n b := fun p hp =>
        ⟨Set.mem_univ _, (hbox _ hp).2⟩
      have heq_pre : (splitFirstMeasEquiv n) ⁻¹' ((splitFirstMeasEquiv n).symm ⁻¹' Ω) = Ω := by
        ext z; simp
      refine ⟨(splitFirstMeasEquiv n).measurable, ?_⟩
      rw [show (volume : Measure ℝ).prod (volume.restrict (transBox n b)) =
          (volume.prod volume).restrict (Set.univ ×ˢ transBox n b) by
        rw [← Measure.prod_restrict, Measure.restrict_univ],
        Measure.restrict_restrict (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable),
        Set.inter_eq_self_of_subset_left hpre_sub]
      rw [← heq_pre]
      exact ((splitFirstMeasEquiv_measurePreserving n).restrict_preimage_emb
        (splitFirstMeasEquiv n).measurableEmbedding ((splitFirstMeasEquiv n).symm ⁻¹' Ω)).map_eq
    have hcomp := (hprod_mem.mono_measure Measure.restrict_le_self).comp_measurePreserving hmp_sub
    exact hcomp.ae_eq (Eventually.of_forall fun z => rfl)
  -- Submodule of trial functions `𝒳_m` and the linear extension `T : (ℝ → Vec m) →ₗ[ℂ] L2 Ω`.
  let trialSub : Submodule ℂ (ℝ → Vec m) :=
    { carrier := {f | IsLineTrial f}
      zero_mem' := ⟨contDiff_const, MemLp.zero, by simp⟩
      add_mem' := fun {f g} hf hg =>
        ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
          by
            have heq : deriv (f + g) = deriv f + deriv g := funext fun x => by
              change deriv (fun t => f t + g t) x = deriv f x + deriv g x
              exact ((hf.1.differentiable (by norm_num) x).hasDerivAt.add
                (hg.1.differentiable (by norm_num) x).hasDerivAt).deriv
            rw [heq]; exact hf.2.2.add hg.2.2⟩
      smul_mem' := fun c {f} hf =>
        ⟨contDiff_const.smul hf.1, hf.2.1.const_smul c,
          by
            have heq : deriv (c • f) = c • deriv f := funext fun x => by
              change deriv (fun t => c • f t) x = c • deriv f x
              exact ((hf.1.differentiable (by norm_num) x).hasDerivAt.const_smul c).deriv
            rw [heq]; exact hf.2.2.const_smul c⟩ }
  -- Helper: `L²(Ω)` membership for `z ↦ ∑ j, g j (z 0) * φ j (z_tail)` whenever `g j ∈ L²(ℝ)`.
  have hsum_mem_L2 : ∀ (g : Fin m → ℝ → ℂ), (∀ j, MemLp (g j) 2 volume) →
      MemLp (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ∑ j : Fin m, g j (z 0) * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ)))
        2 (volume.restrict Ω) := fun g hg => by
    have hmp_sub : MeasurePreserving (splitFirstMeasEquiv n) (volume.restrict Ω)
        ((volume.prod (volume.restrict (transBox n b))).restrict ((splitFirstMeasEquiv n).symm ⁻¹' Ω)) := by
      have hpre_sub : (splitFirstMeasEquiv n).symm ⁻¹' Ω ⊆ Set.univ ×ˢ transBox n b := fun p hp =>
        ⟨Set.mem_univ _, (hbox _ hp).2⟩
      refine ⟨(splitFirstMeasEquiv n).measurable, ?_⟩
      rw [show (volume : Measure ℝ).prod (volume.restrict (transBox n b)) =
          (volume.prod volume).restrict (Set.univ ×ˢ transBox n b) by
        rw [← Measure.prod_restrict, Measure.restrict_univ],
        Measure.restrict_restrict (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable),
        Set.inter_eq_self_of_subset_left hpre_sub]
      have heq_pre : (splitFirstMeasEquiv n) ⁻¹' ((splitFirstMeasEquiv n).symm ⁻¹' Ω) = Ω := by
        ext z; simp
      rw [← heq_pre]
      exact ((splitFirstMeasEquiv_measurePreserving n).restrict_preimage_emb
        (splitFirstMeasEquiv n).measurableEmbedding ((splitFirstMeasEquiv n).symm ⁻¹' Ω)).map_eq
    haveI : IsFiniteMeasure (volume.restrict (transBox n b)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_transBox hb]; exact ENNReal.ofReal_lt_top⟩
    refine memLp_finset_sum' Finset.univ _ fun j _ => ?_
    have hg1 : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) => g j p.1) 2
        (volume.prod (volume.restrict (transBox n b))) :=
      (hg j).comp_fst (volume.restrict (transBox n b))
    have hprod_mem : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) => g j p.1 * φ j p.2) 2
        (volume.prod (volume.restrict (transBox n b))) :=
      (hg1.norm.const_mul (b ^ (-(n : ℝ) / 2))).mono'
        (hg1.aestronglyMeasurable.mul ((hφ_cont j).comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [norm_mul]; change ‖g j p.1‖ * ‖planeWave b (pvec j) p.2‖ ≤ _
          rw [norm_planeWave hb, mul_comm])
    exact (hprod_mem.mono_measure Measure.restrict_le_self).comp_measurePreserving hmp_sub
  -- Helper: Parseval/orthogonality bound `∫_Ω |∑ j, g j (z 0) * φ j (z_tail)|² ≤ ∫_ℝ ∑ j, |g j x|²`.
  have hparseval_le : ∀ (g : Fin m → ℝ → ℂ) (hg : ∀ j, MemLp (g j) 2 volume),
      ∫ z in Ω, ‖∑ j : Fin m, g j (z 0) * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ))‖ ^ 2 ≤
        ∫ x : ℝ, ∑ j : Fin m, ‖g j x‖ ^ 2 := fun g hg => by
    haveI : IsFiniteMeasure (volume.restrict (transBox n b)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_transBox hb]; exact ENNReal.ofReal_lt_top⟩
    let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => ‖∑ j : Fin m, g j p.1 * φ j p.2‖ ^ 2
    have hG_int : Integrable G (volume.prod (volume.restrict (transBox n b))) := by
      have hmem : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ∑ j : Fin m, g j p.1 * φ j p.2) 2
          (volume.prod (volume.restrict (transBox n b))) :=
        memLp_finset_sum' Finset.univ _ fun j _ => by
          have hg1 : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) => g j p.1) 2
              (volume.prod (volume.restrict (transBox n b))) :=
            (hg j).comp_fst (volume.restrict (transBox n b))
          exact (hg1.norm.const_mul (b ^ (-(n : ℝ) / 2))).mono'
            (hg1.aestronglyMeasurable.mul ((hφ_cont j).comp continuous_snd).aestronglyMeasurable)
            (Eventually.of_forall fun p => by
              rw [norm_mul]; change ‖g j p.1‖ * ‖planeWave b (pvec j) p.2‖ ≤ _
              rw [norm_planeWave hb, mul_comm])
      exact (hmem.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun p => by simp [G])
    have h1 : ∫ z in Ω, G (splitFirstMeasEquiv n z) ≤
        ∫ p : ℝ × EuclideanSpace ℝ (Fin n), G p ∂(volume.prod (volume.restrict (transBox n b))) := by
      have hpre := (splitFirstMeasEquiv_measurePreserving n).setIntegral_preimage_emb
        (splitFirstMeasEquiv n).measurableEmbedding G (splitFirstMeasEquiv n '' Ω)
      rw [Set.preimage_image_eq _ (splitFirstMeasEquiv n).injective] at hpre
      rw [hpre]
      have hpre_sub : splitFirstMeasEquiv n '' Ω ⊆ Set.univ ×ˢ transBox n b := by
        rintro _ ⟨z, hz, rfl⟩; exact ⟨Set.mem_univ _, (hbox z hz).2⟩
      have hres_eq : ∫ p in Set.univ ×ˢ transBox n b, G p ∂(volume.prod volume) =
          ∫ p, G p ∂(volume.prod (volume.restrict (transBox n b))) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [← hres_eq]
      exact setIntegral_mono_set
        (by rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]; exact hG_int)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ hx => hpre_sub hx)
    have h2 : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), G p ∂(volume.prod (volume.restrict (transBox n b))) =
        ∫ x : ℝ, ∑ j : Fin m, ‖g j x‖ ^ 2 := by
      rw [MeasureTheory.integral_prod _ hG_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hslice_C : ∫ y in transBox n b, ((G (x, y) : ℝ) : ℂ) =
          ((∑ j : Fin m, ‖g j x‖ ^ 2 : ℝ) : ℂ) := by
        have hpt : ∀ y, ((G (x, y) : ℝ) : ℂ) =
            ∑ j : Fin m, ∑ k : Fin m, (starRingEnd ℂ (g j x) * g k x) *
              (starRingEnd ℂ (φ j y) * φ k y) := fun y => by
          change ((‖∑ j : Fin m, g j x * φ j y‖ ^ 2 : ℝ) : ℂ) = _
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [map_mul]; ring
        have hφ_int : ∀ j k : Fin m, IntegrableOn (fun y => starRingEnd ℂ (φ j y) * φ k y) (transBox n b) volume := by
          intro j k
          have hfin_b : volume (transBox n b) < ⊤ := by rw [volume_transBox hb]; exact ENNReal.ofReal_lt_top
          refine (integrableOn_const (hs := hfin_b.ne) (C := b ^ (-(n : ℝ)))).mono' ?_ ?_
          · exact ((Complex.continuous_conj.comp (hφ_cont j)).mul (hφ_cont k)).aestronglyMeasurable
          · filter_upwards with y
            rw [norm_mul, Complex.norm_conj]
            change ‖planeWave b (pvec j) y‖ * ‖planeWave b (pvec k) y‖ ≤ _
            rw [norm_planeWave hb, norm_planeWave hb, ← Real.rpow_add hb]
            have : -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) := by ring
            rw [this]
        simp_rw [hpt]
        rw [integral_finset_sum' Finset.univ _ fun j _ =>
          integrable_finset_sum' Finset.univ _ fun k _ => (hφ_int j k).const_mul _]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum' Finset.univ _ fun k _ => (hφ_int j k).const_mul _,
          Finset.sum_eq_single j]
        · rw [integral_const_mul, show (∫ y in transBox n b, starRingEnd ℂ (φ j y) * φ j y) =
            if (enum j).1 = (enum j).1 then (1 : ℂ) else 0 from
            planeWave_orthonormal hb θ (enum j).1 (enum j).1]
          simp [mul_comm (starRingEnd ℂ (g j x)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro k _ hkj
          rw [integral_const_mul]
          have hne : (enum j).1 ≠ (enum k).1 := fun h => hkj (enum.injective (Subtype.ext h)).symm
          rw [show (∫ y in transBox n b, starRingEnd ℂ (φ j y) * φ k y) =
            if (enum j).1 = (enum k).1 then (1 : ℂ) else 0 from
            planeWave_orthonormal hb θ (enum j).1 (enum k).1, ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hre := congr_arg Complex.re hslice_C
      have hcomm : ∫ y in transBox n b, G (x, y) = (∫ y in transBox n b, ((G (x, y) : ℝ) : ℂ)).re := by
        have hG_x : IntegrableOn (fun y => G (x, y)) (transBox n b) volume := by
          refine (integrableOn_const (hs := by rw [volume_transBox hb]; exact ENNReal.ofReal_lt_top.ne)
            (C := (∑ j : Fin m, ‖g j x‖ * b ^ (-(n : ℝ) / 2)) ^ 2)).mono' ?_ (Eventually.of_forall fun y => ?_)
          · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) => ∑ j : Fin m, g j x * φ j y) :=
              continuous_finset_sum' Finset.univ (fun j y => g j x * φ j y)
                fun j _ => continuous_const.mul (hφ_cont j)
            exact ((hc.norm).pow 2).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            exact (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul]; change ‖g j x‖ * ‖planeWave b (pvec j) y‖ ≤ _
              rw [norm_planeWave hb])
        have hc := Complex.reCLM.integral_comp_comm hG_x.ofReal
        simp only [Complex.reCLM_apply] at hc
        exact hc
      dsimp only
      rw [hcomm, hre, Complex.ofReal_re]
    exact (by simpa [G, splitFirstMeasEquiv, splitFirstEquiv] using h1.trans_eq h2)
  let T₀ : trialSub →ₗ[ℂ] L2 Ω :=
    { toFun := fun f => (hwf_mem f.1 f.2).toLp (wf f.1)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hwf_mem (f + g).1 (f + g).2),
          Lp.coeFn_add ((hwf_mem f.1 f.2).toLp _) ((hwf_mem g.1 g.2).toLp _),
          MemLp.coeFn_toLp (hwf_mem f.1 f.2), MemLp.coeFn_toLp (hwf_mem g.1 g.2)]
          with z h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        change ∑ j : Fin m, (f.1 (z 0) j + g.1 (z 0) j) * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ)) =
          (∑ j : Fin m, f.1 (z 0) j * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ))) +
          (∑ j : Fin m, g.1 (z 0) j * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ)))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hwf_mem (c • f).1 (c • f).2),
          Lp.coeFn_smul c ((hwf_mem f.1 f.2).toLp _),
          MemLp.coeFn_toLp (hwf_mem f.1 f.2)]
          with z h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        change ∑ j : Fin m, (c * f.1 (z 0) j) * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ)) =
          c * ∑ j : Fin m, f.1 (z 0) j * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _ }
  have hT_ex : ∃ T : (ℝ → Vec m) →ₗ[ℂ] L2 Ω, ∀ f (hf : IsLineTrial f), T f = (hwf_mem f hf).toLp (wf f) := by
    obtain ⟨Csub, hcompl⟩ := Submodule.exists_isCompl trialSub
    refine ⟨T₀.comp (trialSub.projectionOnto Csub hcompl), fun f hf => ?_⟩
    change T₀ (trialSub.projectionOnto Csub hcompl f) = T₀ ⟨f, hf⟩
    congr 1; exact Submodule.projectionOnto_apply_left hcompl ⟨f, hf⟩
  obtain ⟨T, hT_eq⟩ := hT_ex
  have hT_norm : ∀ f, IsLineTrial f → ‖T f‖ ^ 2 ≤ lineNormSq f := fun f hf => by
    rw [hT_eq f hf]
    have hsq : ‖(hwf_mem f hf).toLp (wf f)‖ ^ 2 = ∫ z in Ω, ‖wf f z‖ ^ 2 := by
      have h := congr_arg Complex.re (L2.inner_def (𝕜 := ℂ) ((hwf_mem f hf).toLp (wf f)) ((hwf_mem f hf).toLp (wf f)))
      have hcomm := Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (𝕜 := ℂ) ((hwf_mem f hf).toLp (wf f)) ((hwf_mem f hf).toLp (wf f)))
      simp only [Complex.reCLM_apply] at hcomm
      have hself : ∀ (u : L2 Ω), (inner ℂ u u).re = ‖u‖ ^ 2 := fun u => by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hself, ← hcomm] at h; rw [h]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hwf_mem f hf)] with z hz
      rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hsq]
    have hf_j : ∀ j : Fin m, MemLp (fun x : ℝ => f x j) 2 volume := fun j => memLp_coord hf.2.1 j
    refine (hparseval_le (fun j x => f x j) hf_j).trans_eq ?_
    unfold lineNormSq
    exact integral_congr_ae (Eventually.of_forall fun x => (EuclideanSpace.norm_sq_eq (f x)).symm)
  -- Classical partial derivatives of `wf f` give its weak gradient in `L²(Ω)`.
  have hT_grad : ∀ f (hf : IsLineTrial f),
      ∃ g : Fin (n + 1) → L2 Ω, IsWeakGradient Ω (T f) g ∧
        ∑ k : Fin (n + 1), ‖g k‖ ^ 2 - L * ‖T f‖ ^ 2 ≤ lineQuad P f := by
    intro f hf
    let g_fn (k : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
      Fin.cases
        (∑ j : Fin m, deriv f (z 0) j * φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ)))
        (fun i => ∑ j : Fin m, (Complex.I * (pvec j i : ℂ) * f (z 0) j) *
          φ j (WithLp.toLp 2 (fun l : Fin n => z l.succ))) k
    have hg_mem : ∀ k : Fin (n + 1), MemLp (g_fn k) 2 (volume.restrict Ω) := fun k => by
      refine Fin.cases ?_ ?_ k
      · exact hsum_mem_L2 (fun j x => deriv f x j) fun j => memLp_coord hf.2.2 j
      · intro i
        exact hsum_mem_L2 (fun j x => Complex.I * (pvec j i : ℂ) * f x j) fun j =>
          (memLp_coord hf.2.1 j).const_mul _
    let g (k : Fin (n + 1)) : L2 Ω := (hg_mem k).toLp (g_fn k)
    have hwg : IsWeakGradient Ω (T f) g := by
      rw [hT_eq f hf]
      intro ψ hψ k
      let projℂ (j : Fin m) : Vec m →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
      let proj0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
      let projTail : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin n => EuclideanSpace.proj (𝕜 := ℝ) i.succ)
      have hfd_wf : ∀ z, fderiv ℝ (wf f) z (EuclideanSpace.single k 1) = g_fn k z := fun z => by
        have hterm : ∀ j : Fin m,
            HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
              f (w 0) j * φ j (WithLp.toLp 2 (fun i : Fin n => w i.succ)))
              (f (z 0) j •
                ((fderiv ℝ (φ j) (WithLp.toLp 2 (fun i : Fin n => z i.succ))).comp projTail) +
               φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ)) •
                ((projℂ j).comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f (z 0))).comp proj0))) z := by
          intro j
          have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) => f (w 0) j)
              ((projℂ j).comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f (z 0))).comp proj0)) z :=
            (projℂ j).hasFDerivAt.comp z
              (((hf.1.differentiable (by norm_num) (z 0)).hasDerivAt.hasFDerivAt).comp z proj0.hasFDerivAt)
          have hd2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
              φ j (WithLp.toLp 2 (fun i : Fin n => w i.succ)))
              ((fderiv ℝ (φ j) (WithLp.toLp 2 (fun i : Fin n => z i.succ))).comp projTail) z :=
            ((hasFDerivAt_planeWave b (pvec j) _).differentiableAt.hasFDerivAt).comp z projTail.hasFDerivAt
          exact hd1.mul hd2
        rw [show wf f = fun w => ∑ j : Fin m, f (w 0) j * φ j (WithLp.toLp 2 (fun i : Fin n => w i.succ)) from rfl,
          (HasFDerivAt.fun_sum fun j _ => hterm j).fderiv]
        refine Fin.cases ?_ ?_ k
        · rw [sum_apply]
          change (∑ j : Fin m, _) = ∑ j : Fin m, _
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have h0 : proj0 (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = 1 := by simp [proj0]
          have ht : projTail (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = 0 := by
            ext i; simp [projTail, Fin.succ_ne_zero]
          rw [h0, ht, map_zero, mul_zero, zero_add, one_smul]
          change φ j _ * (deriv f (z 0)).ofLp j = _
          ring
        · intro i
          rw [sum_apply]
          change (∑ j : Fin m, _) = ∑ j : Fin m, _
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have h0 : proj0 (EuclideanSpace.single i.succ (1 : ℝ)) = 0 := by simp [proj0, Fin.succ_ne_zero]
          have htail : projTail (EuclideanSpace.single i.succ (1 : ℝ)) =
              EuclideanSpace.single i (1 : ℝ) := by
            ext l; simp [projTail, PiLp.single_apply]
          have hφd : fderiv ℝ (φ j) (WithLp.toLp 2 fun l : Fin n => z l.succ) (EuclideanSpace.single i (1 : ℝ)) =
              Complex.I * (pvec j i : ℂ) * φ j (WithLp.toLp 2 fun l : Fin n => z l.succ) := by
            rw [(hasFDerivAt_planeWave b (pvec j) _).fderiv]
            simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
              innerSL_apply_apply, smul_eq_mul]
            have hinner : inner ℝ (pvec j) (EuclideanSpace.single i (1 : ℝ)) = pvec j i := by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            rw [hinner]; ring
          rw [h0, htail, hφd, zero_smul, map_zero, mul_zero, add_zero]; ring
      -- Integrate by parts along coordinate `k` on the full space `ℝ^{n+1}`!
      have hzero_compl : ∀ (F : EuclideanSpace ℝ (Fin (n + 1)) → ℂ),
          (∀ z ∉ Ω, F z = 0) → ∫ z in Ω, F z = ∫ z, F z :=
        fun F hF => setIntegral_eq_integral_of_forall_compl_eq_zero hF
      have hL_ae : (fun z => (hwf_mem f hf).toLp (wf f) z * fderiv ℝ ψ z (EuclideanSpace.single k 1)) =ᵐ[volume.restrict Ω]
          fun z => wf f z * fderiv ℝ ψ z (EuclideanSpace.single k 1) := by
        filter_upwards [MemLp.coeFn_toLp (hwf_mem f hf)] with z hz; rw [hz]
      have hR_ae : (fun z => g k z * ψ z) =ᵐ[volume.restrict Ω] fun z => g_fn k z * ψ z := by
        filter_upwards [MemLp.coeFn_toLp (hg_mem k)] with z hz; rw [hz]
      rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
      -- Note `wf f * fderiv ψ` and `g_fn k * ψ` vanish outside `Ω` (since `tsupport ψ ⊆ Ω`).
      have hL_full : ∫ z in Ω, wf f z * fderiv ℝ ψ z (EuclideanSpace.single k 1) =
          ∫ z, wf f z * fderiv ℝ ψ z (EuclideanSpace.single k 1) :=
        hzero_compl _ fun z hz => by
          have hnot : z ∉ tsupport ψ := fun ht => hz (hψ.2.2 ht)
          have heq : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          simp [(hasFDerivAt_const (0 : ℂ) z |>.congr_of_eventuallyEq heq).fderiv]
      have hR_full : ∫ z in Ω, g_fn k z * ψ z = ∫ z, g_fn k z * ψ z :=
        hzero_compl _ fun z hz => by
          simp [image_eq_zero_of_notMem_tsupport fun ht => hz (hψ.2.2 ht)]
      rw [hL_full, hR_full]
      -- Split off coordinate `k` via the isometry `EuclideanSpace ℝ (Fin (n+1)) ≃ᵐ ℝ × (Fin n → ℝ)`.
      let ek := EuclideanSpace.single k (1 : ℝ)
      have hibp_line : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
          ∫ t : ℝ, wf f (z + t • ek) * fderiv ℝ ψ (z + t • ek) ek =
            -∫ t : ℝ, g_fn k (z + t • ek) * ψ (z + t • ek) := by
        intro z
        obtain ⟨Rψ, hRψ⟩ := hψ.2.1.isCompact.isBounded.subset_ball z
        let R : ℝ := max Rψ 0 + 1
        have hsupp_line : ∀ t : ℝ, R ≤ |t| → ψ (z + t • ek) = 0 ∧ fderiv ℝ ψ (z + t • ek) ek = 0 := by
          intro t ht
          have hnorm_ek : ‖ek‖ = 1 := norm_single_eq_one k
          have hnot_t : z + t • ek ∉ tsupport ψ := fun hmem => by
            have := hRψ hmem
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm_ek, mul_one,
              Real.norm_eq_abs] at this
            linarith [le_max_left Rψ 0]
          refine ⟨image_eq_zero_of_notMem_tsupport hnot_t, ?_⟩
          have heq : ψ =ᶠ[𝓝 (z + t • ek)] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot_t] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          simp [(hasFDerivAt_const (0 : ℂ) _ |>.congr_of_eventuallyEq heq).fderiv]
        have hL_I : ∫ t : ℝ, wf f (z + t • ek) * fderiv ℝ ψ (z + t • ek) ek =
            ∫ t in (-R)..R, wf f (z + t • ek) * fderiv ℝ ψ (z + t • ek) ek := by
          rw [intervalIntegral.integral_of_le (by linarith [le_max_right Rψ 0] : -R ≤ R),
            setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro t ht
          have hgt : R ≤ |t| := by
            by_contra hlt; push Not at hlt
            have hab := abs_lt.mp hlt; exact ht ⟨hab.1, hab.2.le⟩
          simp [(hsupp_line t hgt).2]
        have hR_I : ∫ t : ℝ, g_fn k (z + t • ek) * ψ (z + t • ek) =
            ∫ t in (-R)..R, g_fn k (z + t • ek) * ψ (z + t • ek) := by
          rw [intervalIntegral.integral_of_le (by linarith [le_max_right Rψ 0] : -R ≤ R),
            setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro t ht
          have hgt : R ≤ |t| := by
            by_contra hlt; push Not at hlt
            have hab := abs_lt.mp hlt; exact ht ⟨hab.1, hab.2.le⟩
          simp [(hsupp_line t hgt).1]
        rw [hL_I, hR_I]
        have hlin_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • ek) ek t := fun t => by
          have h := ((hasDerivAt_id t).smul_const ek).const_add z
          rwa [one_smul] at h
        have hd_u : ∀ t, HasDerivAt (fun s : ℝ => wf f (z + s • ek)) (g_fn k (z + t • ek)) t := fun t => by
          have hwf_d : DifferentiableAt ℝ (wf f) (z + t • ek) :=
            DifferentiableAt.fun_sum fun j _ => differentiableAt_sliceTerm hf.1 (pvec j) j (z + t • ek)
          have hcomp := hwf_d.hasFDerivAt.comp_hasDerivAt t (hlin_d t)
          rwa [hfd_wf (z + t • ek)] at hcomp
        have ⟨hψ_diff, hψ_cd⟩ := testFunction_diff hψ
        have hd_v : ∀ t, HasDerivAt (fun s : ℝ => ψ (z + s • ek)) (fderiv ℝ ψ (z + t • ek) ek) t := fun t =>
          (hψ_diff (z + t • ek)).hasFDerivAt.comp_hasDerivAt t (hlin_d t)
        have hlin : Continuous (fun s : ℝ => z + s • ek) :=
          continuous_iff_continuousAt.mpr fun t => (hlin_d t).continuousAt
        have hcont_g : Continuous (fun t : ℝ => g_fn k (z + t • ek)) := by
          refine Fin.cases ?_ ?_ k
          · exact continuous_finset_sum' Finset.univ
              (fun a t => (deriv f (proj0 (z + t • ek))).ofLp a * φ a (projTail (z + t • ek)))
              fun a _ =>
                (((projℂ a).continuous.comp (hf.1.continuous_deriv (by norm_num))).comp (proj0.continuous.comp hlin)).mul
                  ((hφ_cont a).comp (projTail.continuous.comp hlin))
          · intro i
            exact continuous_finset_sum' Finset.univ
              (fun a t => Complex.I * ((pvec a).ofLp i : ℂ) * (f (proj0 (z + t • ek))).ofLp a * φ a (projTail (z + t • ek)))
              fun a _ =>
                (continuous_const.mul (((projℂ a).continuous.comp hf.1.continuous).comp (proj0.continuous.comp hlin))).mul
                  ((hφ_cont a).comp (projTail.continuous.comp hlin))
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun t _ => hd_u t) (fun t _ => hd_v t)
          (hcont_g.intervalIntegrable (-R) R)
          (((hψ_cd.clm_apply continuous_const).comp hlin).intervalIntegrable (-R) R)
        have h0R : ψ (z + R • ek) = 0 := (hsupp_line R (by rw [abs_of_pos (by positivity)])).1
        have h0nR : ψ (z + (-R) • ek) = 0 := (hsupp_line (-R) (by rw [abs_neg, abs_of_pos (by positivity)])).1
        simp only [h0R, h0nR, mul_zero, sub_self, zero_sub] at hibp
        exact hibp
      -- Finish by Fubini splitting coordinate `k` from the other `n` coordinates!
      let eSwap : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin (n + 1)) k)
      let eFull : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin n)) :=
        eSwap.toHomeomorph.toMeasurableEquiv.trans (splitFirstMeasEquiv n)
      have hmp_full : MeasurePreserving eFull volume (volume.prod volume) :=
        eSwap.measurePreserving.trans (splitFirstMeasEquiv_measurePreserving n)
      have hshift_eq : ∀ (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          eFull.symm (t, y) = eFull.symm (0, y) + t • ek := fun y t => by
        ext i
        have hcoe : ∀ (s : ℝ), (eFull.symm (s, y)).ofLp i =
            Fin.cons (α := fun _ => ℝ) s (fun j : Fin n => y.ofLp j) (Equiv.swap (0 : Fin (n + 1)) k i) := fun s => by
          have hs : eFull.symm (s, y) = eSwap.symm ((splitFirstMeasEquiv n).symm (s, y)) := rfl
          rw [hs]
          have he : eSwap.symm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin (n + 1)) k).symm :=
            LinearIsometryEquiv.piLpCongrLeft_symm _
          rw [he, LinearIsometryEquiv.piLpCongrLeft_apply]
          simp only [Equiv.piCongrLeft'_apply, Equiv.symm_symm]
          change ((splitFirstEquiv n).symm (WithLp.toLp 2 (s, y))).ofLp (Equiv.swap (0 : Fin (n + 1)) k i) = _
          rfl
        rw [hcoe t, PiLp.add_apply, PiLp.smul_apply, hcoe 0]
        simp only [ek, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hi : i = k
        · subst hi; simp [Equiv.swap_apply_right]
        · have hne0 : Equiv.swap (0 : Fin (n + 1)) k i ≠ 0 := fun heq => hi (by
            have := congr_arg (Equiv.swap (0 : Fin (n + 1)) k) heq
            simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using this)
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
          rw [← hj]; simp [hi]
      have hF_int : ∀ (F : EuclideanSpace ℝ (Fin (n + 1)) → ℂ), Continuous F → HasCompactSupport F →
          Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F (eFull.symm p)) (volume.prod volume) :=
        fun F hF hcs => (hmp_full.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr
          (hF.integrable_of_hasCompactSupport hcs)
      have hL_cont : Continuous (fun z => wf f z * fderiv ℝ ψ z ek) :=
        (continuous_finset_sum' Finset.univ _ fun a _ =>
          (((projℂ a).continuous.comp hf.1.continuous).comp proj0.continuous).mul
            ((hφ_cont a).comp projTail.continuous)).mul
          ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hL_cs : HasCompactSupport (fun z => wf f z * fderiv ℝ ψ z ek) :=
        HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun z hz => by
          by_contra hnot
          have heq : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hz (by simp [(hasFDerivAt_const (0 : ℂ) z |>.congr_of_eventuallyEq heq).fderiv])
      have hR_cont : Continuous (fun z => g_fn k z * ψ z) := by
        refine Continuous.mul ?_ hψ.1.continuous
        refine Fin.cases ?_ ?_ k
        · exact continuous_finset_sum' Finset.univ _ fun a _ =>
            (((projℂ a).continuous.comp (hf.1.continuous_deriv (by norm_num))).comp proj0.continuous).mul
              ((hφ_cont a).comp projTail.continuous)
        · intro i
          exact continuous_finset_sum' Finset.univ _ fun a _ =>
            (continuous_const.mul (((projℂ a).continuous.comp hf.1.continuous).comp proj0.continuous)).mul
              ((hφ_cont a).comp projTail.continuous)
      have hR_cs : HasCompactSupport (fun z => g_fn k z * ψ z) :=
        hψ.2.1.mul_left
      rw [← hmp_full.symm.integral_comp' (g := fun z => wf f z * fderiv ℝ ψ z ek),
          ← hmp_full.symm.integral_comp' (g := fun z => g_fn k z * ψ z),
          MeasureTheory.integral_prod_symm _ (hF_int _ hL_cont hL_cs),
          MeasureTheory.integral_prod_symm _ (hF_int _ hR_cont hR_cs),
          ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hL_y : ∫ t : ℝ, wf f (eFull.symm (t, y)) * fderiv ℝ ψ (eFull.symm (t, y)) ek =
          ∫ t : ℝ, wf f (eFull.symm (0, y) + t • ek) * fderiv ℝ ψ (eFull.symm (0, y) + t • ek) ek :=
        integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hshift_eq y t])
      have hR_y : ∫ t : ℝ, g_fn k (eFull.symm (t, y)) * ψ (eFull.symm (t, y)) =
          ∫ t : ℝ, g_fn k (eFull.symm (0, y) + t • ek) * ψ (eFull.symm (0, y) + t • ek) :=
        integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hshift_eq y t])
      exact (hL_y.trans (hibp_line (eFull.symm (0, y)))).trans (congr_arg Neg.neg hR_y.symm)
    refine ⟨g, hwg, ?_⟩
    -- Energy inequality: `∑_k ‖g k‖² - L ‖T f‖² ≤ lineQuad P f` (Lemma `lem:trial`).
    have hg0_le : ‖g 0‖ ^ 2 ≤ ∫ x : ℝ, ‖deriv f x‖ ^ 2 := by
      have hsq : ‖g 0‖ ^ 2 = ∫ z in Ω, ‖g_fn 0 z‖ ^ 2 := by
        have h := congr_arg Complex.re (L2.inner_def (g 0) (g 0))
        have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner (g 0) (g 0))
        simp only [Complex.reCLM_apply] at hcomm
        have hself : ∀ (u : L2 Ω), (inner ℂ u u).re = ‖u‖ ^ 2 := fun u => by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hself, ← hcomm] at h; rw [h]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (hg_mem 0)] with z hz
        rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hsq]
      refine (hparseval_le (fun j x => deriv f x j) fun j => memLp_coord hf.2.2 j).trans_eq ?_
      exact integral_congr_ae (Eventually.of_forall fun x => (EuclideanSpace.norm_sq_eq (deriv f x)).symm)
    have htrans_eq : ∑ i : Fin n, ‖g i.succ‖ ^ 2 - L * ‖T f‖ ^ 2 =
        ∫ x : ℝ, (inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))).re := by
      have hsq_g : ∀ i : Fin n, ‖g i.succ‖ ^ 2 = ∫ z in Ω, ‖g_fn i.succ z‖ ^ 2 := fun i => by
        have h := congr_arg Complex.re (L2.inner_def (g i.succ) (g i.succ))
        have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner (g i.succ) (g i.succ))
        simp only [Complex.reCLM_apply] at hcomm
        have hself : ∀ (u : L2 Ω), (inner ℂ u u).re = ‖u‖ ^ 2 := fun u => by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hself, ← hcomm] at h; rw [h]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (hg_mem i.succ)] with z hz
        rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast
      have hsq_T : ‖T f‖ ^ 2 = ∫ z in Ω, ‖wf f z‖ ^ 2 := by
        rw [hT_eq f hf]
        have h := congr_arg Complex.re (L2.inner_def ((hwf_mem f hf).toLp (wf f)) ((hwf_mem f hf).toLp (wf f)))
        have hcomm := Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) ((hwf_mem f hf).toLp (wf f)) ((hwf_mem f hf).toLp (wf f)))
        simp only [Complex.reCLM_apply] at hcomm
        have hself : ∀ (u : L2 Ω), (inner ℂ u u).re = ‖u‖ ^ 2 := fun u => by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hself, ← hcomm] at h; rw [h]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (hwf_mem f hf)] with z hz
        rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast
      have hpt_z : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
          ((∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2 : ℝ) : ℂ) =
          ∑ j : Fin m, ∑ k : Fin m,
            ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
              (starRingEnd ℂ (f (z 0) j) * f (z 0) k) *
              (starRingEnd ℂ (φ j (WithLp.toLp 2 (fun i : Fin n => z i.succ))) *
                φ k (WithLp.toLp 2 (fun i : Fin n => z i.succ))) := fun z => by
        set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n => z i.succ)
        have h1 : ∀ i : Fin n, ((‖g_fn i.succ z‖ ^ 2 : ℝ) : ℂ) =
            ∑ j : Fin m, ∑ k : Fin m,
              ((pvec j i * pvec k i : ℝ) : ℂ) *
                (starRingEnd ℂ (f (z 0) j) * f (z 0) k) *
                (starRingEnd ℂ (φ j y) * φ k y) := fun i => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          simp only [g_fn, Fin.cases_succ, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
          have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
          linear_combination (pvec j i : ℂ) * (pvec k i : ℂ) *
            starRingEnd ℂ (f (z 0) j) * f (z 0) k * starRingEnd ℂ (φ j y) * φ k y * hI
        have h2 : ((‖wf f z‖ ^ 2 : ℝ) : ℂ) =
            ∑ j : Fin m, ∑ k : Fin m,
              (starRingEnd ℂ (f (z 0) j) * f (z 0) k) *
                (starRingEnd ℂ (φ j y) * φ k y) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          simp only [wf, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [map_mul]; ring
        rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, h2]
        simp_rw [h1]
        have hswap1 : ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m,
            ((pvec j i * pvec k i : ℝ) : ℂ) *
              (starRingEnd ℂ (f (z 0) j) * f (z 0) k) *
              (starRingEnd ℂ (φ j y) * φ k y) =
            ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin n,
            ((pvec j i * pvec k i : ℝ) : ℂ) *
              (starRingEnd ℂ (f (z 0) j) * f (z 0) k) *
              (starRingEnd ℂ (φ j y) * φ k y) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap1, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
          show (∑ i : Fin n, pvec j i * pvec k i) = inner ℝ (pvec j) (pvec k) by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]]
        push_cast; ring
      have hΩ_int_eq : ∫ z in Ω, (∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2) =
          ∫ x : ℝ, (inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))).re := by
        have hLHS_C : ∫ z in Ω, ((∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2 : ℝ) : ℂ) =
            ∫ x : ℝ, inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x)) := by
          have hpre_eq : ∫ z in Ω, ((∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2 : ℝ) : ℂ) =
              ∫ p in (splitFirstMeasEquiv n).symm ⁻¹' Ω,
                ∑ j : Fin m, ∑ k : Fin m,
                  ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
                    (starRingEnd ℂ (f p.1 j) * f p.1 k) *
                    (starRingEnd ℂ (φ j p.2) * φ k p.2) ∂(volume.prod volume) := by
            have := (splitFirstMeasEquiv_measurePreserving n).symm.setIntegral_preimage_emb
              (splitFirstMeasEquiv n).symm.measurableEmbedding
              (fun z => ((∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2 : ℝ) : ℂ)) Ω
            rw [← this]
            exact setIntegral_congr_fun (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable)
              fun p _ => by
                have hp := hpt_z ((splitFirstMeasEquiv n).symm p)
                have h0 : ((splitFirstMeasEquiv n).symm p).ofLp 0 = p.1 := rfl
                have hs : (WithLp.toLp 2 fun i : Fin n => ((splitFirstMeasEquiv n).symm p).ofLp i.succ) = p.2 := by
                  ext i; rfl
                rwa [h0, hs] at hp
          rw [hpre_eq]
          let H (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
            ((splitFirstMeasEquiv n).symm ⁻¹' Ω).indicator (fun p =>
              ∑ j : Fin m, ∑ k : Fin m,
                ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
                  (starRingEnd ℂ (f p.1 j) * f p.1 k) *
                  (starRingEnd ℂ (φ j p.2) * φ k p.2)) p
          have hH_int : Integrable H (volume.prod volume) := by
            have hterm_int : ∀ j k : Fin m, Integrable
                (((splitFirstMeasEquiv n).symm ⁻¹' Ω).indicator fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
                  ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
                    (starRingEnd ℂ (f p.1 j) * f p.1 k) *
                    (starRingEnd ℂ (φ j p.2) * φ k p.2)) (volume.prod volume) := by
              intro j k
              have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
                  (2 * L * b ^ (-(n : ℝ))) * (transBox n b).indicator (fun _ => (1 : ℝ)) p.2 *
                    (‖f p.1 j‖ * ‖f p.1 k‖)) (volume.prod volume) := by
                have h1 : Integrable (fun x : ℝ => ‖f x j‖ * ‖f x k‖) volume :=
                  (memLp_coord hf.2.1 j).norm.integrable_mul (memLp_coord hf.2.1 k).norm
                have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
                    (2 * L * b ^ (-(n : ℝ))) * (transBox n b).indicator (fun _ => (1 : ℝ)) y) volume :=
                  ((integrableOn_const (hs := by rw [volume_transBox hb]; exact ENNReal.ofReal_lt_top.ne)
                    (C := (1 : ℝ))).integrable_indicator hbox_meas).const_mul _
                simpa [mul_comm] using h1.mul_prod h2
              refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
              · refine AEStronglyMeasurable.indicator ?_ (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable)
                exact (continuous_const.mul ((Complex.continuous_conj.comp
                  (((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hf.1.continuous).comp continuous_fst)).mul
                  (((EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hf.1.continuous).comp continuous_fst)) |>.mul
                  ((Complex.continuous_conj.comp (hφ_cont j)).comp continuous_snd |>.mul
                   ((hφ_cont k).comp continuous_snd))).aestronglyMeasurable
              · by_cases hp : p ∈ (splitFirstMeasEquiv n).symm ⁻¹' Ω
                · have hy : p.2 ∈ transBox n b := (hbox _ hp).2
                  simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hy, mul_one,
                    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
                    φ, norm_planeWave hb]
                  have hcoeff : |inner ℝ (pvec j) (pvec k) - L| ≤ 2 * L := by
                    have h1 : |inner ℝ (pvec j) (pvec k)| ≤ L := by
                      calc |inner ℝ (pvec j) (pvec k)|
                          ≤ ‖pvec j‖ * ‖pvec k‖ := abs_real_inner_le_norm _ _
                        _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul
                            ((Real.lt_sqrt (norm_nonneg _)).mpr (hp_lt j)).le
                            ((Real.lt_sqrt (norm_nonneg _)).mpr (hp_lt k)).le
                            (norm_nonneg _) (Real.sqrt_nonneg _)
                        _ = L := Real.mul_self_sqrt hL.le
                    rw [abs_le] at h1 ⊢; constructor <;> linarith
                  have hbpow : b ^ (-(n : ℝ) / 2) * b ^ (-(n : ℝ) / 2) = b ^ (-(n : ℝ)) := by
                    rw [← Real.rpow_add hb]; congr 1; ring
                  calc |inner ℝ (pvec j) (pvec k) - L| * (‖f p.1 j‖ * ‖f p.1 k‖) *
                        (b ^ (-(n : ℝ) / 2) * b ^ (-(n : ℝ) / 2))
                      = |inner ℝ (pvec j) (pvec k) - L| * b ^ (-(n : ℝ)) * (‖f p.1 j‖ * ‖f p.1 k‖) := by
                        rw [hbpow]; ring
                    _ ≤ 2 * L * b ^ (-(n : ℝ)) * (‖f p.1 j‖ * ‖f p.1 k‖) := by gcongr
                · simp only [Set.indicator_of_notMem hp, norm_zero]
                  exact mul_nonneg (mul_nonneg (by positivity)
                    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity)
            have heq_H : H = fun p => ∑ j : Fin m, ∑ k : Fin m,
                ((splitFirstMeasEquiv n).symm ⁻¹' Ω).indicator (fun p =>
                  ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
                    (starRingEnd ℂ (f p.1 j) * f p.1 k) *
                    (starRingEnd ℂ (φ j p.2) * φ k p.2)) p := by
              ext p; by_cases hp : p ∈ (splitFirstMeasEquiv n).symm ⁻¹' Ω <;> simp [H, hp]
            rw [heq_H]
            exact integrable_finset_sum' Finset.univ _ fun a _ =>
              integrable_finset_sum' Finset.univ _ fun c _ => hterm_int a c
          rw [← integral_indicator (hΩ_meas.preimage (splitFirstMeasEquiv n).symm.measurable),
            show _ = ∫ p, H p ∂(volume.prod volume) from rfl,
            MeasureTheory.integral_prod _ hH_int]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          have hslice_eq : ∫ y, H (x, y) = ∫ y in sliceSet Ω x,
              ∑ j : Fin m, ∑ k : Fin m,
                ((inner ℝ (pvec j) (pvec k) - L : ℝ) : ℂ) *
                  (starRingEnd ℂ (f x j) * f x k) *
                  (starRingEnd ℂ (φ j y) * φ k y) := by
            rw [← integral_indicator (hslice_meas x)]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            have hiff : (x, y) ∈ (splitFirstMeasEquiv n).symm ⁻¹' Ω ↔ y ∈ sliceSet Ω x := Iff.rfl
            by_cases hm : y ∈ sliceSet Ω x
            · dsimp only [H]
              rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
            · dsimp only [H]
              rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
          rw [hslice_eq]
          have hφ_int : ∀ j k : Fin m, IntegrableOn (fun y => starRingEnd ℂ (φ j y) * φ k y) (sliceSet Ω x) volume := by
            intro j k
            have hfin_sl : volume (sliceSet Ω x) < ⊤ :=
              lt_of_le_of_lt (measure_mono (hslice_sub x)) (by rw [volume_transBox hb]; exact ENNReal.ofReal_lt_top)
            refine (integrableOn_const (hs := hfin_sl.ne) (C := b ^ (-(n : ℝ)))).mono' ?_ ?_
            · exact ((Complex.continuous_conj.comp (hφ_cont j)).mul (hφ_cont k)).aestronglyMeasurable
            · filter_upwards with y
              rw [norm_mul, Complex.norm_conj]
              change ‖planeWave b (pvec j) y‖ * ‖planeWave b (pvec k) y‖ ≤ _
              rw [norm_planeWave hb, norm_planeWave hb, ← Real.rpow_add hb]
              have : -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) := by ring
              rw [this]
          rw [integral_finset_sum' Finset.univ _ fun j _ =>
            integrable_finset_sum' Finset.univ _ fun k _ => (hφ_int j k).const_mul _]
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          change _ = (Matrix.mulVec (P.U x) (f x).ofLp) ⬝ᵥ star (f x).ofLp
          rw [hPU]
          simp only [dotProduct, Matrix.mulVec, Ufun, Matrix.of_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum' Finset.univ _ fun k _ => (hφ_int j k).const_mul _]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul]
          rw [show star (f x).ofLp j = starRingEnd ℂ ((f x).ofLp j) from rfl]
          ring
        have hre := congr_arg Complex.re hLHS_C
        have hL_real_int : Integrable (fun z => ∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2)
            (volume.restrict Ω) := by
          have h1 : Integrable (fun z => ∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2) (volume.restrict Ω) :=
            integrable_finset_sum' Finset.univ _ fun a _ =>
              ((hg_mem a.succ).integrable_norm_rpow (by norm_num) (by norm_num)).congr
                (Eventually.of_forall fun z => by simp)
          have h2 : Integrable (fun z => L * ‖wf f z‖ ^ 2) (volume.restrict Ω) :=
            (((hwf_mem f hf).integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Eventually.of_forall fun z => by simp)).const_mul L
          exact h1.sub h2
        have hcomm_L : (∫ z in Ω, ((∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2 : ℝ) : ℂ)).re =
            ∫ z in Ω, (∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 - L * ‖wf f z‖ ^ 2) := by
          have h := Complex.reCLM.integral_comp_comm hL_real_int.ofReal
          simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub] using h.symm
        have hinner_meas : AEStronglyMeasurable
            (fun x : ℝ => inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))) volume := by
          have heq_f : (fun x : ℝ => inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))) =
              fun x : ℝ => ∑ a : Fin m, ∑ c : Fin m,
                P.U x a c * ((f x).ofLp c * starRingEnd ℂ ((f x).ofLp a)) := by
            funext x
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            change (Matrix.mulVec (P.U x) (f x).ofLp) ⬝ᵥ star (f x).ofLp = _
            simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, mul_assoc]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
          rw [heq_f]
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
            Finset.aestronglyMeasurable_fun_sum Finset.univ fun c _ =>
              (P.measurable a c).mul
                ((((EuclideanSpace.proj (𝕜 := ℂ) c).continuous.comp hf.1.continuous).mul
                  (Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp hf.1.continuous))).aestronglyMeasurable)
        have hinner_int : Integrable (fun x : ℝ => inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))) volume := by
          have hdom : Integrable (fun x : ℝ => P.M * ‖f x‖ ^ 2) volume :=
            ((hf.2.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Eventually.of_forall fun x => by simp)).const_mul P.M
          refine hdom.mono' hinner_meas (Eventually.of_forall fun x => ?_)
          calc ‖inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))‖
                ≤ ‖f x‖ * ‖Matrix.toEuclideanLin (P.U x) (f x)‖ := norm_inner_le_norm _ _
              _ ≤ ‖f x‖ * (P.M * ‖f x‖) := mul_le_mul_of_nonneg_left
                  ((ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right (P.bound x) (norm_nonneg _))) (norm_nonneg _)
              _ = P.M * ‖f x‖ ^ 2 := by ring
        have hcomm_R : (∫ x : ℝ, inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))).re =
            ∫ x : ℝ, (inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))).re := by
          have h := Complex.reCLM.integral_comp_comm hinner_int
          simpa [Complex.reCLM_apply] using h.symm
        rw [hcomm_L, hcomm_R] at hre
        exact hre
      have hsum_g : ∑ i : Fin n, ‖g i.succ‖ ^ 2 = ∫ z in Ω, ∑ i : Fin n, ‖g_fn i.succ z‖ ^ 2 := by
        simp_rw [hsq_g]
        have hsum_r : ∀ (S : Finset (Fin n)),
            ∑ i ∈ S, ∫ z in Ω, ‖g_fn i.succ z‖ ^ 2 = ∫ z in Ω, ∑ i ∈ S, ‖g_fn i.succ z‖ ^ 2 := by
          intro S; classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            have h1 : Integrable (fun z => ‖g_fn a.succ z‖ ^ 2) (volume.restrict Ω) :=
              ((hg_mem a.succ).integrable_norm_rpow (by norm_num) (by norm_num)).congr
                (Eventually.of_forall fun z => by simp)
            have h2 : Integrable (fun z => ∑ i ∈ s, ‖g_fn i.succ z‖ ^ 2) (volume.restrict Ω) :=
              integrable_finset_sum' s _ fun c _ =>
                ((hg_mem c.succ).integrable_norm_rpow (by norm_num) (by norm_num)).congr
                  (Eventually.of_forall fun z => by simp)
            simp_rw [Finset.sum_insert ha]; rw [integral_add h1 h2, ih]
        exact hsum_r Finset.univ
      rw [hsum_g, hsq_T, ← integral_const_mul, ← integral_sub
        (integrable_finset_sum' Finset.univ _ fun a _ =>
          ((hg_mem a.succ).integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun z => by simp))
        ((((hwf_mem f hf).integrable_norm_rpow (by norm_num) (by norm_num)).congr
          (Eventually.of_forall fun z => by simp)).const_mul L)]
      exact hΩ_int_eq
    have hq_split : lineQuad P f = (∫ x : ℝ, ‖deriv f x‖ ^ 2) +
        ∫ x : ℝ, (inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))).re := by
      unfold lineQuad
      exact integral_add
        ((hf.2.2.integrable_norm_rpow (by norm_num) (by norm_num)).congr
          (Eventually.of_forall fun x => by simp))
        (by
          have hdom : Integrable (fun x : ℝ => P.M * ‖f x‖ ^ 2) volume :=
            ((hf.2.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Eventually.of_forall fun x => by simp)).const_mul P.M
          refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
          · refine Complex.continuous_re.comp_aestronglyMeasurable ?_
            have heq_f : (fun x : ℝ => inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))) =
                fun x : ℝ => ∑ a : Fin m, ∑ c : Fin m,
                  P.U x a c * ((f x).ofLp c * starRingEnd ℂ ((f x).ofLp a)) := by
              funext x
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              change (Matrix.mulVec (P.U x) (f x).ofLp) ⬝ᵥ star (f x).ofLp = _
              simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, mul_assoc]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
            rw [heq_f]
            refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
              Finset.aestronglyMeasurable_fun_sum Finset.univ fun c _ =>
                (P.measurable a c).mul
                  ((((EuclideanSpace.proj (𝕜 := ℂ) c).continuous.comp hf.1.continuous).mul
                    (Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp hf.1.continuous))).aestronglyMeasurable)
          · calc |(inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))).re|
                ≤ ‖inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))‖ := Complex.abs_re_le_norm _
              _ ≤ ‖f x‖ * (P.M * ‖f x‖) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                  ((ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right (P.bound x) (norm_nonneg _))) (norm_nonneg _))
              _ = P.M * ‖f x‖ ^ 2 := by ring)
    rw [Fin.sum_univ_succ, hq_split]
    linarith [hg0_le, htrans_eq]
  rw [← htrace]
  exact trace_comparison T (fun f hf => by obtain ⟨g, hg, _⟩ := hT_grad f hf; exact ⟨g, hg⟩) hT_norm
    fun f hf => by
      obtain ⟨g, hg, hle⟩ := hT_grad f hf
      have he_le : (neumannEnergy Ω (T f)).toReal ≤ ∑ k : Fin (n + 1), ‖g k‖ ^ 2 := by
        have h1 : neumannEnergy Ω (T f) ≤ ∑ k : Fin (n + 1), (‖g k‖₊ : ENNReal) ^ 2 :=
          iInf₂_le g hg
        have h2 : (∑ k : Fin (n + 1), (‖g k‖₊ : ENNReal) ^ 2) =
            ENNReal.ofReal (∑ k : Fin (n + 1), ‖g k‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          exact Finset.sum_congr rfl fun k _ => by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        rw [h2] at h1
        exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
          ENNReal.ofReal_ne_top).mpr h1 |>.trans_eq
          (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      linarith

/-- Theorem `thm:half` for `d ≥ 2`, needing only `IsOpen Ω` and `Bornology.IsBounded Ω`. -/
theorem half_order_dim_ge_two_of_open_bdd {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {L : ℝ} (hL_pos : 0 < L) :
    ENNReal.ofReal (semiclassicalConstant (1 / 2) d * (volume Ω).toReal *
      L ^ (((d : ℝ) + 1) / 2)) <
      neumannRieszMean Ω L := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨R, hR⟩ := hbdd.subset_ball 0
  set a : ℝ := max R 0 + 1
  set b : ℝ := 2 * (max R 0 + 1)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hbox : ∀ z ∈ Ω, |z 0| < a ∧ WithLp.toLp 2 (fun i : Fin n => z i.succ) ∈ transBox n b := by
    intro z hz
    have hnorm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hz
    have hcoord : ∀ i : Fin (n + 1), |z i| < max R 0 + 1 := fun i => by
      have := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at this
      exact (this.trans_lt hnorm).trans_le (by linarith [le_max_left R 0])
    refine ⟨hcoord 0, fun i => ?_⟩
    have := abs_lt.mp (hcoord i.succ)
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  set h : ℝ := 2 * Real.pi / b
  have hh : 0 < h := by positivity
  obtain ⟨θ, hθ_mem, hθ_gt⟩ := exists_strict_shift hn hh hL_pos
  have hΩ_pos : 0 < (volume Ω).toReal := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hsub : volume (Metric.ball x r) ≤ volume Ω := measure_mono hball
    have hball_pos : 0 < volume (Metric.ball x r) := by
      rw [EuclideanSpace.volume_ball]
      exact pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
        (ENNReal.ofReal_pos.mpr (by
          have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (Fintype.card (Fin (n + 1)) : ℝ) / 2 + 1 by positivity)
          positivity)).ne')
    exact ENNReal.toReal_pos (lt_of_lt_of_le hball_pos hsub).ne' hbdd.measure_lt_top.ne
  have havg := shiftedSum_average (n := n) hh hL_pos
  have hbh : b * h = 2 * Real.pi := by dsimp [h]; field_simp [hb.ne']
  have hvol_eq : (volume Ω).toReal * b ^ (-(n : ℤ)) * (h ^ (-(n : ℤ)) *
      ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0) =
      4 * (semiclassicalConstant (1 / 2) (n + 1) * (volume Ω).toReal *
        L ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2)) := by
    have hbh_pow : b ^ (-(n : ℤ)) * h ^ (-(n : ℤ)) = ((2 * Real.pi) ^ n)⁻¹ := by
      rw [← mul_zpow, hbh, zpow_neg, zpow_natCast]
    have hball := integral_posPart_sub_sq n L hL_pos
    have h2pi_ne : (2 * Real.pi) ^ n ≠ 0 := by positivity
    calc (volume Ω).toReal * b ^ (-(n : ℤ)) * (h ^ (-(n : ℤ)) *
            ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0)
        = (volume Ω).toReal * (b ^ (-(n : ℤ)) * h ^ (-(n : ℤ))) *
            ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0 := by ring
      _ = 4 * (volume Ω).toReal * ((1 / (4 * (2 * Real.pi) ^ n)) *
            ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0) := by
          rw [hbh_pow]; field_simp [h2pi_ne]
      _ = 4 * (volume Ω).toReal * (semiclassicalConstant (1 / 2) (n + 1) * L ^ (1 + (n : ℝ) / 2)) := by
          rw [hball]
      _ = 4 * (semiclassicalConstant (1 / 2) (n + 1) * (volume Ω).toReal *
            L ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2)) := by
          rw [show (1 + (n : ℝ) / 2) = ((((n + 1 : ℕ) : ℝ) + 1) / 2) by push_cast; ring]; ring
  have hstrict : 4 * (semiclassicalConstant (1 / 2) (n + 1) * (volume Ω).toReal *
      L ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2)) <
      (volume Ω).toReal * b ^ (-(n : ℤ)) * shiftedSum h L θ := by
    rw [← hvol_eq]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact havg.symm ▸ hθ_gt
  have hshift := shift_bound hn hopen hbdd hL_pos ha hb hbox θ
  have hlt_enn : ENNReal.ofReal 4 *
      ENNReal.ofReal (semiclassicalConstant (1 / 2) (n + 1) * (volume Ω).toReal *
        L ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2)) <
      ENNReal.ofReal 4 * neumannRieszMean Ω L := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact lt_of_lt_of_le
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by
        have := semiclassicalConstant_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)
        positivity) hstrict) |>.mpr hstrict)
      hshift
  exact (ENNReal.mul_lt_mul_iff_right (by norm_num : ENNReal.ofReal 4 ≠ 0) ENNReal.ofReal_ne_top).mp hlt_enn

/-- Proposition `prop:high`: Theorem `thm:half` for `d ≥ 2`. -/
theorem half_order_dim_ge_two {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen d Ω) {L : ℝ} (hL_pos : 0 < L) :
    ENNReal.ofReal (semiclassicalConstant (1 / 2) d * (volume Ω).toReal *
      L ^ (((d : ℝ) + 1) / 2)) <
      neumannRieszMean Ω L :=
  half_order_dim_ge_two_of_open_bdd hd hne hL.1 hL.2.1 hL_pos

end NeumannHalfOrder
