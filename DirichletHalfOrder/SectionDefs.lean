module

public import DirichletHalfOrder.Fourier
public import DirichletHalfOrder.Constants
public import DirichletHalfOrder.SectionRes
public import DirichletHalfOrder.SectionWeight
public import DirichletHalfOrder.SectionPointwise
public import DirichletHalfOrder.Parity

/-!
# Section operators, Gram matrix `K(T, A)`, and positive remainder `sectionRem`

This module defines the shared objects used across `Section.lean`, `Path.lean`, and `Finish.lean`:
* `cWt ξ = √((1 - ‖ξ‖²)_+)`, `sWt ξ = √((‖ξ‖² - 1)_+)`, `cSqWt ξ = (1 - ‖ξ‖²)_+`.
* `Ahat f ξ = fourierBar (fun y => (f y : ℂ)) ξ`, `chiHat D δ = fourierBar (D.indicator 1) δ`.
* `gramC A i j = (2π)^{-m} ∫ cWt ξ * (Ahat (A i) ξ * conj (Ahat (A j) ξ)).re dξ`
  (representing the `N × N` matrix `A C A*`, where `C(ξ) = √((1 - ‖ξ‖²)_+)`!).
* `gramC2 A i j = (2π)^{-m} ∫ cSqWt ξ * (Ahat (A i) ξ * conj (Ahat (A j) ξ)).re dξ`
  (representing `A C² A*`, so `tr (gramC2 A) = ‖A C‖²`!).
* `Kmat T hT A = (∫_{-1}^1 matRes s T hT * gramC A * matRes s T hT ds) / π`.
* `trace_Kmat_ge`: `8 π * (Kmat T hT A).trace ≥ (gramC2 A).trace` (`lem:shoot`).
* `Kmat_equiv`: `Kmat (signDiag s * T * signDiag s) _ (signDiag s * A) = signDiag s * Kmat T hT A * signDiag s`.
* `sectionRem m D`: the strictly positive, `T, A`-independent remainder of `prop:section`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Matrix InnerProductSpace Topology

namespace DirichletHalfOrder

/-- Low-frequency multiplier weight `C(ξ) = √((1 - ‖ξ‖²)_+)`. -/
noncomputable def cWt {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (max (1 - ‖ξ‖ ^ 2) 0)

/-- High-frequency multiplier weight `S(ξ) = √((‖ξ‖² - 1)_+)`. -/
noncomputable def sWt {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (max (‖ξ‖ ^ 2 - 1) 0)

/-- Squared low-frequency weight `C(ξ)² = (1 - ‖ξ‖²)_+`. -/
noncomputable def cSqWt {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  max (1 - ‖ξ‖ ^ 2) 0

theorem cWt_nonneg {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : 0 ≤ cWt ξ := Real.sqrt_nonneg _
theorem sWt_nonneg {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : 0 ≤ sWt ξ := Real.sqrt_nonneg _
theorem cSqWt_nonneg {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : 0 ≤ cSqWt ξ := le_max_right _ _

theorem cWt_sq {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : cWt ξ ^ 2 = cSqWt ξ :=
  Real.sq_sqrt (cSqWt_nonneg ξ)

theorem cWt_le_one {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : cWt ξ ≤ 1 := by
  unfold cWt
  calc Real.sqrt (max (1 - ‖ξ‖ ^ 2) 0) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (max_le (by nlinarith [sq_nonneg ‖ξ‖]) zero_le_one)
    _ = 1 := Real.sqrt_one

theorem cSqWt_le_cWt {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) : cSqWt ξ ≤ cWt ξ := by
  rw [← cWt_sq]
  have h0 := cWt_nonneg ξ
  have h1 := cWt_le_one ξ
  nlinarith

theorem cWt_eq_zero_of_one_le {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (h : 1 ≤ ‖ξ‖) :
    cWt ξ = 0 := by
  unfold cWt
  have : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith
  rw [max_eq_right this, Real.sqrt_zero]

theorem cWt_continuous {m : ℕ} : Continuous (cWt (m := m)) :=
  Real.continuous_sqrt.comp ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const)

theorem cSqWt_continuous {m : ℕ} : Continuous (cSqWt (m := m)) :=
  (continuous_const.sub (continuous_norm.pow 2)).max continuous_const

theorem cWt_hasCompactSupport {m : ℕ} : HasCompactSupport (cWt (m := m)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) fun ξ hξ => ?_
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact hξ (cWt_eq_zero_of_one_le hnot.le)

theorem cWt_integrable {m : ℕ} : Integrable (cWt (m := m)) volume :=
  cWt_continuous.integrable_of_hasCompactSupport cWt_hasCompactSupport

theorem cSqWt_integrable {m : ℕ} : Integrable (cSqWt (m := m)) volume :=
  cWt_integrable.mono' cSqWt_continuous.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cSqWt_nonneg ξ)]; exact cSqWt_le_cWt ξ)

/-- Scaled Fourier transform of a real function `f : ℝ^m → ℝ`. -/
noncomputable def Ahat {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  fourierBar (fun y => (f y : ℂ)) ξ

/-- Scaled Fourier transform of the indicator `1_D`. -/
noncomputable def chiHat {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (δ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  fourierBar (D.indicator fun _ => (1 : ℂ)) δ

/-- `Ahat f` is continuous and uniformly bounded by `∫ |f|` for `f ∈ L¹(ℝ^m)`. -/
theorem Ahat_continuous {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Integrable f volume) :
    Continuous (Ahat f) := by
  unfold Ahat fourierBar
  refine continuous_of_dominated (bound := fun y => ‖f y‖)
    (fun ξ => ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable).mul
      (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable)
    (fun ξ => Eventually.of_forall fun y => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I_eq_one_aux]
      simp)
    hf.norm
    (Eventually.of_forall fun y =>
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul continuous_const)
where
  Complex.norm_exp_ofReal_mul_I_eq_one_aux (a : ℝ) :
      ‖Complex.exp (-Complex.I * (a : ℂ))‖ = 1 := by
    rw [show -Complex.I * (a : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- Wait: prove `norm_exp_neg_I_mul` cleanly without `where` dot-name! -/
theorem norm_exp_neg_I_mul (a : ℝ) : ‖Complex.exp (-Complex.I * (a : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem Ahat_norm_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖Ahat f ξ‖ ≤ ∫ y, ‖f y‖ := by
  unfold Ahat fourierBar
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
  dsimp only; rw [norm_mul, norm_exp_neg_I_mul, one_mul, Complex.norm_real]

theorem chiHat_continuous {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤) :
    Continuous (chiHat D) := by
  have hint : Integrable (D.indicator fun _ => (1 : ℂ)) volume :=
    (integrableOn_const (hs := hD_fin.ne) (C := (1 : ℂ))).integrable_indicator hD
  unfold chiHat fourierBar
  refine continuous_of_dominated (bound := fun y => ‖D.indicator (fun _ => (1 : ℂ)) y‖)
    (fun δ => (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
      hint.aestronglyMeasurable)
    (fun δ => Eventually.of_forall fun y => by
      rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    hint.norm
    (Eventually.of_forall fun y =>
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul continuous_const)

theorem chiHat_zero {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) :
    chiHat D 0 = ((volume D).toReal : ℂ) := by
  unfold chiHat fourierBar
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [integral_indicator hD]; simp [Measure.real_def]

/-- Weighted Gram matrix `A C A*` (with weight `C(ξ) = √((1 - ‖ξ‖²)_+)`). -/
noncomputable def gramC {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
      cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re

/-- Weighted Gram matrix `A C² A*` (with weight `C(ξ)² = (1 - ‖ξ‖²)_+`). -/
noncomputable def gramC2 {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
      cSqWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re

theorem gramC_isSymm {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    (gramC A).IsSymm := by
  ext i j; unfold gramC; simp only [Matrix.transpose_apply, Matrix.of_apply]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only; congr 1
  rw [show (Ahat (A j) ξ * starRingEnd ℂ (Ahat (A i) ξ)) =
    starRingEnd ℂ (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) by simp [mul_comm]]
  exact Complex.conj_re _

theorem gramC_posSemidef {m N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume) :
    (gramC A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gramC_isSymm A).eq, fun v => ?_⟩
  have hcont : ∀ i j, Continuous (fun ξ => cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) :=
    fun i j => cWt_continuous.mul (Complex.continuous_re.comp
      ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp (Ahat_continuous (hA j)))))
  have hint : ∀ i j, Integrable (fun ξ => cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) volume :=
    fun i j => (hcont i j).integrable_of_hasCompactSupport
      (cWt_hasCompactSupport.mul_right)
  have heq : star v ⬝ᵥ (gramC A).mulVec v =
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m),
        cWt ξ * ‖∑ i : Fin N, (v i : ℂ) * Ahat (A i) ξ‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, gramC, Matrix.of_apply]
    have hsum_in : ∀ (s : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ),
        (∀ i ∈ s, Integrable (f i) volume) →
        ∑ i ∈ s, ∫ ξ, f i ξ = ∫ ξ, ∑ i ∈ s, f i ξ := fun s f hf => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
        have hi_t : Integrable (fun ξ => ∑ i ∈ t, f i ξ) volume := by
          have hsub : ∀ i ∈ t, Integrable (f i) volume := fun i hi => hf i (Finset.mem_insert_of_mem hi)
          clear ih ha hf
          induction t using Finset.induction_on with
          | empty => simp
          | @insert b u hb ihu =>
            have hb_int := hsub b (Finset.mem_insert_self b u)
            have hu_int := ihu (fun i hi => hsub i (Finset.mem_insert_of_mem hi))
            have hcongr : (f b + fun ξ => ∑ i ∈ u, f i ξ) =ᵐ[volume]
                fun ξ => ∑ i ∈ insert b u, f i ξ :=
              Eventually.of_forall fun ξ => by
                dsimp only [Pi.add_apply]
                exact (Finset.sum_insert (f := fun i => f i ξ) hb).symm
            exact (hb_int.add hu_int).congr hcongr
        rw [← integral_add (hf a (Finset.mem_insert_self a t)) hi_t]
        exact integral_congr_ae (Eventually.of_forall fun ξ => by
          change f a ξ + ∑ i ∈ t, f i ξ = ∑ i ∈ insert a t, f i ξ
          exact (Finset.sum_insert (f := fun i => f i ξ) ha).symm)
    rw [show ∑ i : Fin N, v i * ∑ j : Fin N, (((2 * Real.pi) ^ m)⁻¹ *
          ∫ ξ, cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) * v j =
        ((2 * Real.pi) ^ m)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          ∫ ξ, v i * v j * (cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring]
    congr 1
    calc ∑ i : Fin N, ∑ j : Fin N,
            ∫ ξ, v i * v j * (cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re)
        = ∑ i : Fin N, ∫ ξ, ∑ j : Fin N,
            v i * v j * (cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) :=
          Finset.sum_congr rfl fun i _ => hsum_in Finset.univ _ fun j _ => (hint i j).const_mul _
      _ = ∫ ξ, ∑ i : Fin N, ∑ j : Fin N,
            v i * v j * (cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re) :=
          hsum_in Finset.univ _ fun i _ => by
            clear hsum_in
            induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              exact (((hint i a).const_mul _).add ih).congr (Eventually.of_forall fun ξ => by
                exact (Finset.sum_insert (f := fun j =>
                  v i * v j * (cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re)) ha).symm)
      _ = ∫ ξ, cWt ξ * ‖∑ i : Fin N, (v i : ℂ) * Ahat (A i) ξ‖ ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun ξ => by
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
              Complex.re_ofReal_mul]; ring)
  rw [heq]
  exact mul_nonneg (by positivity [Real.pi_pos])
    (integral_nonneg fun ξ => mul_nonneg (cWt_nonneg ξ) (sq_nonneg _))

/-- Matrix `K(T, A) = (∫_{-1}^1 R_s(T) (gramC A) R_s(T) ds) / π`. -/
noncomputable def Kmat {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    (∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT) i j) / Real.pi

theorem Kmat_isSymm {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) : (Kmat T hT A).IsSymm := by
  ext i j; unfold Kmat; simp only [Matrix.transpose_apply, Matrix.of_apply]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  have hs : (matRes s T hT * gramC A * matRes s T hT)ᵀ =
      matRes s T hT * gramC A * matRes s T hT := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (matRes_isSymm s T hT).eq,
      (gramC_isSymm A).eq, Matrix.mul_assoc]
  exact (congrFun (congrFun hs j) i).symm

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

private lemma sum_integrableOn_Ioo {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ i : Fin N, IntegrableOn (f i) (Set.Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn (fun s => ∑ i : Fin N, f i s) (Set.Ioo (-1 : ℝ) 1) volume ∧
    ∑ i : Fin N, ∫ s in Set.Ioo (-1 : ℝ) 1, f i s =
      ∫ s in Set.Ioo (-1 : ℝ) 1, ∑ i : Fin N, f i s := by
  have h : ∀ t : Finset (Fin N),
      IntegrableOn (fun s => ∑ i ∈ t, f i s) (Set.Ioo (-1 : ℝ) 1) volume ∧
      ∑ i ∈ t, ∫ s in Set.Ioo (-1 : ℝ) 1, f i s =
        ∫ s in Set.Ioo (-1 : ℝ) 1, ∑ i ∈ t, f i s := fun t => by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      have hadd : IntegrableOn (fun s => f a s + ∑ i ∈ u, f i s) (Set.Ioo (-1 : ℝ) 1) volume :=
        ((hf a).add ih.1).congr (Eventually.of_forall fun _ => rfl)
      refine ⟨hadd.congr (Eventually.of_forall fun s =>
        (Finset.sum_insert (f := fun i => f i s) ha).symm), ?_⟩
      rw [Finset.sum_insert ha, ih.2, ← integral_add (hf a) ih.1]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ =>
        (Finset.sum_insert (f := fun i => f i s) ha).symm
  exact h Finset.univ

/-- Trace lower bound `8 π * tr K(T, A) ≥ tr (gramC2 A)` (`lem:shoot`). -/
theorem trace_Kmat_ge {m N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume) :
    (gramC2 A).trace ≤ 8 * Real.pi * (Kmat T hT A).trace := by
  have hG_psd := gramC_posSemidef A hA
  have hG2_le_G : (gramC2 A).trace ≤ (gramC A).trace := by
    unfold Matrix.trace Matrix.diag gramC2 gramC
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.of_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
    have hcont : Continuous (fun ξ => cWt ξ * ‖Ahat (A i) ξ‖ ^ 2) :=
      cWt_continuous.mul ((Ahat_continuous (hA i)).norm.pow 2)
    have hcont2 : Continuous (fun ξ => cSqWt ξ * ‖Ahat (A i) ξ‖ ^ 2) :=
      cSqWt_continuous.mul ((Ahat_continuous (hA i)).norm.pow 2)
    have hi1 : Integrable (fun ξ => cWt ξ * ‖Ahat (A i) ξ‖ ^ 2) volume :=
      hcont.integrable_of_hasCompactSupport cWt_hasCompactSupport.mul_right
    have hi2 : Integrable (fun ξ => cSqWt ξ * ‖Ahat (A i) ξ‖ ^ 2) volume :=
      hi1.mono' hcont2.aestronglyMeasurable (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cSqWt_nonneg ξ) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (cSqWt_le_cWt ξ) (sq_nonneg _))
    have hre : ∀ ξ, (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A i) ξ)).re = ‖Ahat (A i) ξ‖ ^ 2 :=
      fun ξ => by rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hre]
    exact integral_mono hi2 hi1 fun ξ => mul_le_mul_of_nonneg_right (cSqWt_le_cWt ξ) (sq_nonneg _)
  have htr_K : (gramC A).trace ≤ 8 * Real.pi * (Kmat T hT A).trace := by
    have hpt : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        (1 / 16 : ℝ) * (gramC A).trace ≤ (matRes s T hT * gramC A * matRes s T hT).trace := by
      intro s hs
      have hsq : (matRes s T hT * matRes s T hT - (1 / 16 : ℝ) • 1).PosSemidef := by
        rw [show (1 / 16 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) =
          symMatFun (fun _ => 1 / 16) T hT by rw [symMatFun_const]]
        unfold matRes; rw [symMatFun_mul, symMatFun_sub]
        refine symMatFun_posSemidef_of_nonneg _ hT fun j => ?_
        have hden := denom_pos (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) (hspec j)
        have hle : 1 - 2 * s * hT.eigenvalues j + s ^ 2 ≤ 4 := by
          have hs' := Set.Ioo_subset_Icc_self hs
          have ht' := abs_lt.mp (hspec j)
          nlinarith [sq_nonneg (s - hT.eigenvalues j), sq_nonneg (s + hT.eigenvalues j),
            hs'.1, hs'.2, ht'.1, ht'.2]
        unfold rScal
        have hge : 1 / 4 ≤ (1 - 2 * s * hT.eigenvalues j + s ^ 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ hden hle
        nlinarith
      have htr_le := trace_mul_le_of_posSemidef hsq hG_psd
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at htr_le
      have hcyc : (matRes s T hT * gramC A * matRes s T hT).trace =
          (matRes s T hT * matRes s T hT * gramC A).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      linarith
    have hsum_int := sum_integrableOn_Ioo (fun i s => (matRes s T hT * gramC A * matRes s T hT) i i)
      fun i => (matRes_conj_entry_continuousOn T hT hspec (gramC A) i i).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hK_eq : (Kmat T hT A).trace =
        (∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT).trace) / Real.pi := by
      unfold Matrix.trace Matrix.diag Kmat; simp only [Matrix.of_apply]
      rw [← Finset.sum_div]; congr 1
      exact hsum_int.2
    have htr_int : IntegrableOn (fun s => (matRes s T hT * gramC A * matRes s T hT).trace)
        (Set.Ioo (-1 : ℝ) 1) volume := hsum_int.1
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      htr_int measurableSet_Ioo hpt
    simp only [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo] at hmono
    have hvol : (ENNReal.ofReal (1 - -1)).toReal = 2 := by
      rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rw [hvol] at hmono
    rw [hK_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmul : 8 * Real.pi * ((∫ s in Set.Ioo (-1 : ℝ) 1,
        (matRes s T hT * gramC A * matRes s T hT).trace) / Real.pi) =
        8 * ∫ s in Set.Ioo (-1 : ℝ) 1, (matRes s T hT * gramC A * matRes s T hT).trace := by
      field_simp [hpi]
    linarith
  exact hG2_le_G.trans htr_K

/-- Strictly positive, `T, A`-independent remainder of `prop:section`. -/
noncomputable def sectionRem (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ((2 * Real.pi) ^ m)⁻¹ * ∫ δ : EuclideanSpace ℝ (Fin m),
    ‖chiHat D δ‖ ^ 2 *
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 *
          min ((‖δ‖ / (a0C * Real.sqrt (1 - ‖y‖ ^ 2))) ^ 2) 1

theorem sectionRem_nonneg (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin m))) :
    0 ≤ sectionRem m D :=
  mul_nonneg (by positivity [Real.pi_pos]) <|
    integral_nonneg fun δ => mul_nonneg (sq_nonneg _) <|
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
        mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (le_min (sq_nonneg _) zero_le_one)

end DirichletHalfOrder
