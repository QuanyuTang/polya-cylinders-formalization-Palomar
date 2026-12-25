module

public import Mathlib
public import NeumannHalfOrder.Defs

/-!
# Matrix potentials on the line and the product rule for primitives

This module implements (completely sorry-free):
* `MatrixPotential m`: measurable Hermitian `m × m` complex matrix potential
  `U : ℝ → Matrix (Fin m) (Fin m) ℂ` with uniform operator-norm bound `M > 0`
  and support in `[-a, a]` (`a > 0`) (Definition `def:line`).
* `IsLineTrial m`: `𝒳_m = {f ∈ C¹(ℝ; ℂ^m) : f, f' ∈ L²(ℝ; ℂ^m)}`.
* `lineInner`, `lineNormSq`, `lineQuad`, `lineForm`, `HasFamily`.
* `intervalIntegral_mul_eq_sub_of_primitives`: product rule for primitives of integrable
  matrix functions on any compact interval (Lemma `lem:primitives`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Matrix BigOperators

namespace NeumannHalfOrder

/-- Complex Euclidean space `ℂ^m`, represented as `EuclideanSpace ℂ (Fin m)`. -/
abbrev Vec (m : ℕ) := EuclideanSpace ℂ (Fin m)

/-- An `m × m` complex matrix. -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

/-- Operator norm of an `m × m` complex matrix acting on `ℂ^m`. -/
noncomputable def matOpNorm {m : ℕ} (A : Mat m) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- A bounded compactly supported measurable Hermitian matrix potential on `ℝ`
(Definition `def:line`). -/
structure MatrixPotential (m : ℕ) where
  /-- Matrix-valued potential `U(x)`. -/
  U : ℝ → Mat m
  /-- Entrywise strong measurability. -/
  measurable : ∀ i j, AEStronglyMeasurable (fun x => U x i j) volume
  /-- Pointwise Hermitian symmetry `U(x)* = U(x)`. -/
  hermitian : ∀ x, (U x).conjTranspose = U x
  /-- Support half-width `a > 0`. -/
  a : ℝ
  a_pos : 0 < a
  /-- Vanishing outside `[-a, a]`. -/
  support : ∀ x, a < |x| → U x = 0
  /-- Uniform operator-norm bound `M > 0`. -/
  M : ℝ
  M_pos : 0 < M
  /-- `‖U(x)‖_op ≤ M` for all `x ∈ ℝ`. -/
  bound : ∀ x, matOpNorm (U x) ≤ M

namespace MatrixPotential

variable {m : ℕ} (P : MatrixPotential m)

lemma entry_norm_le (x : ℝ) (i j : Fin m) : ‖P.U x i j‖ ≤ P.M := by
  have h1 : ‖P.U x i j‖ ≤ matOpNorm (P.U x) := by
    let ej : Vec m := EuclideanSpace.single j (1 : ℂ)
    have hv : ‖ej‖ = 1 := by
      have hsq : ‖ej‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro k _ hk; simp [ej, hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    have happly : ‖Matrix.toEuclideanLin (P.U x) ej‖ ≤ matOpNorm (P.U x) * ‖ej‖ :=
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (P.U x)).toContinuousLinearMap ej
    rw [hv, mul_one] at happly
    have hcoord : ‖(Matrix.toEuclideanLin (P.U x) ej) i‖ ≤ ‖Matrix.toEuclideanLin (P.U x) ej‖ :=
      PiLp.norm_apply_le _ i
    have heq : (Matrix.toEuclideanLin (P.U x) ej) i = P.U x i j := by
      change (Matrix.mulVec (P.U x) (Pi.single j (1 : ℂ))) i = P.U x i j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq] at hcoord
    exact hcoord.trans happly
  exact h1.trans (P.bound x)

lemma entry_integrable (i j : Fin m) : Integrable (fun x => P.U x i j) volume := by
  have hfin : volume (Set.Icc (-P.a) P.a) ≠ ⊤ := measure_Icc_lt_top.ne
  have hind : Integrable (Set.indicator (Set.Icc (-P.a) P.a) (fun _ : ℝ => P.M)) volume :=
    (integrableOn_const hfin (C := P.M)).integrable_indicator measurableSet_Icc
  refine hind.mono' (P.measurable i j) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Icc (-P.a) P.a
  · simp [hx, P.entry_norm_le x i j]
  · simp only [Set.indicator_of_notMem hx]
    have hgt : P.a < |x| := by
      rw [Set.mem_Icc] at hx
      by_cases h1 : -P.a ≤ x
      · have h2 : P.a < x := lt_of_not_ge (fun h => hx ⟨h1, h⟩)
        rw [abs_of_pos (lt_trans P.a_pos h2)]; exact h2
      · have h2 : x < -P.a := lt_of_not_ge h1
        rw [abs_of_neg (by linarith [P.a_pos])]; linarith
    simp [P.support x hgt]

/-- `I(U) = ∫_ℝ tr U(x) dx`. -/
noncomputable def traceIntegral : ℂ :=
  ∫ x : ℝ, Matrix.trace (P.U x)

lemma traceIntegral_im_eq_zero : (P.traceIntegral).im = 0 := by
  have hreal : ∀ x : ℝ, (Matrix.trace (P.U x)).im = 0 := by
    intro x
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hh : (starRingEnd ℂ) (P.U x i i) = P.U x i i := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (P.hermitian x) i) i
    have him := congr_arg Complex.im hh
    simp only [Complex.conj_im] at him
    linarith
  have hint : Integrable (fun x : ℝ => Matrix.trace (P.U x)) volume := by
    change Integrable (fun x : ℝ => ∑ i : Fin m, P.U x i i) volume
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simp) fun a s ha ih => ?_
    simp_rw [Finset.sum_insert ha]
    exact (P.entry_integrable a a).add ih
  have h := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at h
  rw [traceIntegral, ← h]
  simp [hreal]

lemma traceIntegral_eq_real : P.traceIntegral = ((P.traceIntegral.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [P.traceIntegral_im_eq_zero]

end MatrixPotential

/-- The space `𝒳_m = {f ∈ C¹(ℝ; ℂ^m) : f, f' ∈ L²(ℝ; ℂ^m)}` (Definition `def:line`). -/
def IsLineTrial {m : ℕ} (f : ℝ → Vec m) : Prop :=
  ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume

/-- `L²` inner product `(f, g)_ℝ = ∫_ℝ ⟪f(x), g(x)⟫ dx` (conjugate-linear in `f`). -/
noncomputable def lineInner {m : ℕ} (f g : ℝ → Vec m) : ℂ :=
  ∫ x : ℝ, inner ℂ (f x) (g x)

/-- Squared `L²` norm `‖f‖₂² = ∫_ℝ ‖f(x)‖² dx`. -/
noncomputable def lineNormSq {m : ℕ} (f : ℝ → Vec m) : ℝ :=
  ∫ x : ℝ, ‖f x‖ ^ 2

/-- Quadratic form `q_U[f] = ∫_ℝ (‖f'(x)‖² + Re ⟪f(x), U(x) f(x)⟫) dx`. -/
noncomputable def lineQuad {m : ℕ} (P : MatrixPotential m) (f : ℝ → Vec m) : ℝ :=
  ∫ x : ℝ, (‖deriv f x‖ ^ 2 + (inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (f x))).re)

/-- Sesquilinear form `q_U(f, g) = ∫_ℝ (⟪f'(x), g'(x)⟫ + ⟪f(x), U(x) g(x)⟫) dx`. -/
noncomputable def lineForm {m : ℕ} (P : MatrixPotential m) (f g : ℝ → Vec m) : ℂ :=
  ∫ x : ℝ, (inner ℂ (deriv f x) (deriv g x) +
    inner ℂ (f x) (Matrix.toEuclideanLin (P.U x) (g x)))

/-- Property `ℬ(U, δ)` from Definition `def:line` (equation `eq:family`). -/
def HasFamily {m : ℕ} (P : MatrixPotential m) (δ : ℝ) : Prop :=
  0 ≤ δ ∧
  ∃ (r : ℕ) (f : Fin r → ℝ → Vec m) (α : Fin r → ℝ),
    (∀ i, IsLineTrial (f i)) ∧
    (∀ i j, lineInner (f i) (f j) = if i = j then 1 else 0) ∧
    (∀ i, 0 < α i) ∧
    Antitone α ∧
    (∀ c : Fin r → ℂ,
      lineQuad P (fun x => ∑ i : Fin r, c i • f i x) ≤
        - ∑ i : Fin r, α i ^ 2 * ‖c i‖ ^ 2) ∧
    - P.traceIntegral.re ≤ 4 * (∑ i : Fin r, α i) + δ

/-- Scalar product rule for primitives of integrable functions on `[a, b]` (any order of `a, b`). -/
theorem scalar_intervalIntegral_mul_eq_sub {a b : ℝ}
    {u v U V : ℝ → ℂ}
    (hu : IntervalIntegrable u volume a b) (hv : IntervalIntegrable v volume a b)
    (hU : ∀ x ∈ Set.uIcc a b, U x = U a + ∫ t in a..x, u t)
    (hV : ∀ x ∈ Set.uIcc a b, V x = V a + ∫ t in a..x, v t) :
    U b * V b - U a * V a = ∫ t in a..b, (u t * V t + U t * v t) := by
  -- Core Fubini identity for `c ≤ d`.
  suffices hle : ∀ {c d : ℝ}, c ≤ d →
      ∀ {u v U V : ℝ → ℂ},
      IntervalIntegrable u volume c d → IntervalIntegrable v volume c d →
      (∀ x ∈ Set.Icc c d, U x = U c + ∫ t in c..x, u t) →
      (∀ x ∈ Set.Icc c d, V x = V c + ∫ t in c..x, v t) →
      U d * V d - U c * V c = ∫ t in c..d, (u t * V t + U t * v t) by
    by_cases hab : a ≤ b
    · exact hle hab hu hv
        (fun x hx => hU x (by rwa [Set.uIcc_of_le hab]))
        (fun x hx => hV x (by rwa [Set.uIcc_of_le hab]))
    · have hba : b ≤ a := le_of_not_ge hab
      have hU' : ∀ x ∈ Set.Icc b a, U x = U b + ∫ t in b..x, u t := by
        intro x hx
        have hx' : x ∈ Set.uIcc a b := by rwa [Set.uIcc_of_ge hba]
        rw [hU x hx', hU b Set.right_mem_uIcc]
        have h1 : IntervalIntegrable u volume b x :=
          hu.mono_set (by
            rw [Set.uIcc_of_le hx.1, Set.uIcc_of_ge hba]
            exact fun y hy => ⟨hy.1, hy.2.trans hx.2⟩)
        have h2 : IntervalIntegrable u volume x a :=
          hu.mono_set (by
            rw [Set.uIcc_of_le hx.2, Set.uIcc_of_ge hba]
            exact fun y hy => ⟨hx.1.trans hy.1, hy.2⟩)
        have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
        have hs1 := intervalIntegral.integral_symm x b (f := u) (μ := volume)
        have hs2 := intervalIntegral.integral_symm a x (f := u) (μ := volume)
        have hs3 := intervalIntegral.integral_symm a b (f := u) (μ := volume)
        linear_combination -hadj + hs2 - hs3
      have hV' : ∀ x ∈ Set.Icc b a, V x = V b + ∫ t in b..x, v t := by
        intro x hx
        have hx' : x ∈ Set.uIcc a b := by rwa [Set.uIcc_of_ge hba]
        rw [hV x hx', hV b Set.right_mem_uIcc]
        have h1 : IntervalIntegrable v volume b x :=
          hv.mono_set (by
            rw [Set.uIcc_of_le hx.1, Set.uIcc_of_ge hba]
            exact fun y hy => ⟨hy.1, hy.2.trans hx.2⟩)
        have h2 : IntervalIntegrable v volume x a :=
          hv.mono_set (by
            rw [Set.uIcc_of_le hx.2, Set.uIcc_of_ge hba]
            exact fun y hy => ⟨hx.1.trans hy.1, hy.2⟩)
        have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
        have hs2 := intervalIntegral.integral_symm a x (f := v) (μ := volume)
        have hs3 := intervalIntegral.integral_symm a b (f := v) (μ := volume)
        linear_combination -hadj + hs2 - hs3
      have hres := hle hba hu.symm hv.symm hU' hV'
      have hs := intervalIntegral.integral_symm a b (f := fun t => u t * V t + U t * v t) (μ := volume)
      linear_combination -hres - hs
  intro c d hcd u v U V hu hv hU hV
  have hui : IntegrableOn u (Set.Ioc c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hu
  have hvi : IntegrableOn v (Set.Ioc c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hv
  have hu_intOn : IntegrableOn u (Set.uIcc c d) volume := by
    rw [Set.uIcc_of_le hcd, integrableOn_Icc_iff_integrableOn_Ioc]; exact hui
  have hv_intOn : IntegrableOn v (Set.uIcc c d) volume := by
    rw [Set.uIcc_of_le hcd, integrableOn_Icc_iff_integrableOn_Ioc]; exact hvi
  have hprimU_cont : ContinuousOn (fun x => ∫ t in c..x, u t) (Set.uIcc c d) :=
    intervalIntegral.continuousOn_primitive_interval hu_intOn
  have hprimV_cont : ContinuousOn (fun x => ∫ t in c..x, v t) (Set.uIcc c d) :=
    intervalIntegral.continuousOn_primitive_interval hv_intOn
  have hU_cont : ContinuousOn U (Set.uIcc c d) :=
    (continuousOn_const.add hprimU_cont).congr fun x hx =>
      hU x (by rwa [Set.uIcc_of_le hcd] at hx)
  have hV_cont : ContinuousOn V (Set.uIcc c d) :=
    (continuousOn_const.add hprimV_cont).congr fun x hx =>
      hV x (by rwa [Set.uIcc_of_le hcd] at hx)
  have hprod_int : Integrable (fun p : ℝ × ℝ => u p.1 * v p.2)
      ((volume.restrict (Set.Ioc c d)).prod (volume.restrict (Set.Ioc c d))) :=
    hui.mul_prod hvi
  set T1 : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  set T2 : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hT1_meas : MeasurableSet T1 := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hT2_meas : MeasurableSet T2 := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hunion : T1 ∪ T2 = Set.univ := by
    ext p; simp only [T1, T2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt p.2 p.1
  have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun p h1 h2 => by
    exact not_lt_of_ge (show p.2 ≤ p.1 from h1) (show p.1 < p.2 from h2)
  have hsplit : (∫ s in c..d, u s) * (∫ t in c..d, v t) =
      (∫ s in c..d, u s * ∫ t in c..s, v t) +
      (∫ t in c..d, (∫ s in c..t, u s) * v t) := by
    have hsq : (∫ s in c..d, u s) * (∫ t in c..d, v t) =
        (∫ p in T1, u p.1 * v p.2 ∂((volume.restrict (Set.Ioc c d)).prod (volume.restrict (Set.Ioc c d)))) +
        (∫ p in T2, u p.1 * v p.2 ∂((volume.restrict (Set.Ioc c d)).prod (volume.restrict (Set.Ioc c d)))) := by
      rw [← setIntegral_union hdisj hT2_meas hprod_int.integrableOn hprod_int.integrableOn,
        hunion, Measure.restrict_univ, MeasureTheory.integral_prod_mul,
        intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
    rw [hsq]
    congr 1
    · rw [← integral_indicator hT1_meas,
        MeasureTheory.integral_prod _ (hprod_int.indicator hT1_meas),
        intervalIntegral.integral_of_le hcd]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul]
      have heq : (fun t => Set.indicator T1 (fun p : ℝ × ℝ => u p.1 * v p.2) (s, t)) =
          Set.indicator (Set.Iic s) (fun t => u s * v t) := by
        ext t; by_cases hts : t ≤ s <;> simp [T1, hts]
      rw [heq, setIntegral_indicator measurableSet_Iic]
      have hcap : Set.Ioc c d ∩ Set.Iic s = Set.Ioc c s := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩
      rw [hcap]
    · rw [← integral_indicator hT2_meas,
        MeasureTheory.integral_prod_symm _ (hprod_int.indicator hT2_meas),
        intervalIntegral.integral_of_le hcd]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [intervalIntegral.integral_of_le ht.1.le, ← integral_mul_const]
      have heq : (fun s => Set.indicator T2 (fun p : ℝ × ℝ => u p.1 * v p.2) (s, t)) =
          Set.indicator (Set.Iio t) (fun s => u s * v t) := by
        ext s; by_cases hst : s < t <;> simp [T2, hst]
      rw [heq, setIntegral_indicator measurableSet_Iio]
      have hcap : Set.Ioc c d ∩ Set.Iio t = Set.Ioo c t := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le.trans ht.2⟩, h2⟩⟩
      rw [hcap, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have h1_int : IntervalIntegrable (fun t => u t * V t) volume c d :=
    (hu.continuousOn_mul hV_cont).congr fun t _ => mul_comm _ _
  have h2_int : IntervalIntegrable (fun t => U t * v t) volume c d :=
    hv.continuousOn_mul hU_cont
  rw [intervalIntegral.integral_add h1_int h2_int]
  have h1' : ∫ t in c..d, u t * V t =
      (∫ t in c..d, u t * V c) + ∫ t in c..d, u t * ∫ s in c..t, v s := by
    rw [← intervalIntegral.integral_add (hu.mul_const (V c))
      ((hu.continuousOn_mul hprimV_cont).congr fun t _ => mul_comm _ _)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hcd] at ht
    rw [hV t ht, mul_add]
  have h2' : ∫ t in c..d, U t * v t =
      (∫ t in c..d, U c * v t) + ∫ t in c..d, (∫ s in c..t, u s) * v t := by
    rw [← intervalIntegral.integral_add (hv.const_mul (U c))
      (hv.continuousOn_mul hprimU_cont)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hcd] at ht
    rw [hU t ht, add_mul]
  rw [h1', h2', hU d ⟨hcd, le_rfl⟩, hV d ⟨hcd, le_rfl⟩,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  linear_combination hsplit

/-- Helper: interval integral of a finite sum equals the sum of interval integrals. -/
lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (by
        exact (IntervalIntegrable.sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr fun _ _ => by simp),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Matrix product rule for primitives of integrable functions on a compact interval
(Lemma `lem:primitives`). -/
theorem intervalIntegral_mul_eq_sub_of_primitives {p q r : ℕ} {a b : ℝ}
    {f : ℝ → Matrix (Fin p) (Fin r) ℂ} {g : ℝ → Matrix (Fin r) (Fin q) ℂ}
    {F : ℝ → Matrix (Fin p) (Fin r) ℂ} {G : ℝ → Matrix (Fin r) (Fin q) ℂ}
    (hf : ∀ i k, IntervalIntegrable (fun t => f t i k) volume a b)
    (hg : ∀ k j, IntervalIntegrable (fun t => g t k j) volume a b)
    (hF : ∀ x ∈ Set.uIcc a b, F x = F a + Matrix.of (fun i k => ∫ t in a..x, f t i k))
    (hG : ∀ x ∈ Set.uIcc a b, G x = G a + Matrix.of (fun k j => ∫ t in a..x, g t k j)) :
    ∀ i j, (F b * G b) i j - (F a * G a) i j =
      ∫ t in a..b, ((f t * G t) i j + (F t * g t) i j) := by
  intro i j
  simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
  have hsum : ∀ k : Fin r,
      F b i k * G b k j - F a i k * G a k j =
        ∫ t in a..b, (f t i k * G t k j + F t i k * g t k j) := fun k =>
    scalar_intervalIntegral_mul_eq_sub (hf i k) (hg k j)
      (fun x hx => by have := congr_fun (congr_fun (hF x hx) i) k; simpa using this)
      (fun x hx => by have := congr_fun (congr_fun (hG x hx) k) j; simpa using this)
  simp_rw [hsum]
  have hF_cont : ∀ k : Fin r, ContinuousOn (fun x => F x i k) (Set.uIcc a b) := fun k => by
    have hfi : IntegrableOn (fun t => f t i k) (Set.uIcc a b) volume := by
      rcases le_total a b with hab | hba
      · rw [Set.uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf i k)
      · rw [Set.uIcc_of_ge hba, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mp (hf i k).symm
    exact (continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hfi)).congr
      fun x hx => by have := congr_fun (congr_fun (hF x hx) i) k; simpa using this
  have hG_cont : ∀ k : Fin r, ContinuousOn (fun x => G x k j) (Set.uIcc a b) := fun k => by
    have hgi : IntegrableOn (fun t => g t k j) (Set.uIcc a b) volume := by
      rcases le_total a b with hab | hba
      · rw [Set.uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hg k j)
      · rw [Set.uIcc_of_ge hba, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mp (hg k j).symm
    exact (continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hgi)).congr
      fun x hx => by have := congr_fun (congr_fun (hG x hx) k) j; simpa using this
  rw [← intervalIntegral_sum Finset.univ (fun k _ =>
    ((hf i k).continuousOn_mul (hG_cont k) |>.congr fun t _ => mul_comm _ _).add
      ((hg k j).continuousOn_mul (hF_cont k)))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Finset.sum_add_distrib]

end NeumannHalfOrder
