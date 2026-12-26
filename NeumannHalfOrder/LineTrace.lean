module

public import Mathlib
public import NeumannHalfOrder.Defs
public import NeumannHalfOrder.Constants
public import NeumannHalfOrder.LinePotential
public import NeumannHalfOrder.LineODE
public import NeumannHalfOrder.LineAsymp

/-!
# A variational trace inequality and comparison with the Neumann Riesz mean

`direct_trace_family` uses the scattering estimates to construct a finite orthonormal
family satisfying `HasFamily P 0`. For a trial map with the required norm and energy
bounds, `termwise_trace_comparison` transfers this estimate by the min–max principle.
The resulting `trace_comparison` gives `-Re ∫ tr U ≤ 4 R_Ω(L)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Matrix BigOperators Complex Topology

namespace NeumannHalfOrder

/-- The Wronskian bracket `[u, v](x) = u(x)* v'(x) - u'(x)* v(x)` of two matrix functions. -/
def matWronskian {m : ℕ} (u u' v v' : ℝ → Mat m) (x : ℝ) : Mat m :=
  (u x).conjTranspose * v' x - (u' x).conjTranspose * v x

private lemma integrable_sum' {X ι : Type} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum' {α ι : Type} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum' {X ι : Type} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_t : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      integrable_sum' t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a t)) hsum_t,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_sum' {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y]
    (s : Finset ι) (f : ι → X → Y) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_sum' {X E ι : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hii_sum {a b : ℝ} {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum' {a b : ℝ} {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    have ht : IntervalIntegrable (fun u => ∑ i ∈ t, f i u) volume a b :=
      hii_sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x t)) ht,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_conj' {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, starRingEnd ℂ (f t) = starRingEnd ℂ (∫ t in a..b, f t) := by
  exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf

private lemma intervalIntegrable_conj' {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => starRingEnd ℂ (f t)) volume a b :=
  ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1),
   (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2)⟩

private lemma memLp_vec_integrable_inner {m : ℕ} {f g : ℝ → Vec m}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℂ (f x) (g x)) volume := by
  have h := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  refine h.congr ?_
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x h1 h2
  rw [h1, h2]

private lemma inner_conjTranspose_mul_eq {m : ℕ} (M N : Mat m) (a b : Vec m) :
    inner ℂ a (Matrix.toEuclideanLin (M.conjTranspose * N) b) =
      inner ℂ (Matrix.toEuclideanLin M a) (Matrix.toEuclideanLin N b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (M.conjTranspose * N).mulVec b.ofLp ⬝ᵥ star a.ofLp =
    N.mulVec b.ofLp ⬝ᵥ star (M.mulVec a.ofLp)
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    show star a.ofLp ᵥ* M.conjTranspose = star (M.mulVec a.ofLp) from by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]]
  exact dotProduct_comm _ _

private lemma inner_sub_mat_eq {m : ℕ} (M N : Mat m) (a b : Vec m) :
    inner ℂ a (Matrix.toEuclideanLin (M - N) b) =
      inner ℂ a (Matrix.toEuclideanLin M b) - inner ℂ a (Matrix.toEuclideanLin N b) := by
  rw [← inner_sub_right]
  congr 1; ext i; change ((M - N).mulVec b.ofLp) i = (M.mulVec b.ofLp) i - (N.mulVec b.ofLp) i
  rw [Matrix.sub_mulVec]; rfl

private lemma det_ne_zero_of_mulVec_injective {m : ℕ} (A : Mat m)
    (hinj : Function.Injective A.mulVec) : A.det ≠ 0 := by
  intro hd
  have hinj_lin : Function.Injective (Matrix.toLin' A) := fun x y h => hinj h
  have hsurj : Function.Surjective (Matrix.toLin' A) :=
    (LinearMap.injective_iff_surjective (f := Matrix.toLin' A)).mp hinj_lin
  let e : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) := LinearEquiv.ofBijective (Matrix.toLin' A) ⟨hinj_lin, hsurj⟩
  let B : Mat m := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x; ext i
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
    have hB : Matrix.toLin' B x = e.symm x := by
      simp [B, Matrix.toLin'_toMatrix']
    rw [hB]
    exact congr_fun (e.apply_symm_apply x) i
  have hdet1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  rw [hd, zero_mul] at hdet1
  exact zero_ne_one hdet1

/-- Helper: FTC primitive form `F(y) = F(z) + ∫_z^y f(t) dt` for a continuous derivative. -/
private lemma eq_add_integral_of_hasDerivAt {F f : ℝ → ℂ} (z y : ℝ)
    (hd : ∀ t, HasDerivAt F (f t) t) (hf : Continuous f) :
    F y = F z + ∫ t in z..y, f t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hf.intervalIntegrable z y)
  linear_combination -h

/-- Lemma `lem:wronskian` (Lagrange identity) for matrix solutions `u` at `k` and `v` at `l`:
`[u, v](x) - [u, v](z) = (conj(k)² - l²) ∫_z^x u(t)* v(t) dt`. -/
theorem matWronskian_sub {m : ℕ} (P : MatrixPotential m) {k l : ℂ}
    {u u' v v' : ℝ → Mat m}
    (hu : IsIntegralMatSol P k u u') (hv : IsIntegralMatSol P l v v')
    (x z : ℝ) (i j : Fin m) :
    matWronskian u u' v v' x i j - matWronskian u u' v v' z i j =
      ((starRingEnd ℂ k) ^ 2 - l ^ 2) * ∫ t in z..x, ((u t).conjTranspose * v t) i j := by
  have hu_cont : ∀ r c, Continuous (fun t => u t r c) := fun r c =>
    continuous_iff_continuousAt.mpr fun t => (hu.deriv_eq t r c).continuousAt
  have hv_cont : ∀ r c, Continuous (fun t => v t r c) := fun r c =>
    continuous_iff_continuousAt.mpr fun t => (hv.deriv_eq t r c).continuousAt
  have hpot_int : ∀ (M : ℝ → Mat m) (hM : ∀ r c, Continuous fun t => M t r c) (α : ℂ) (r c : Fin m),
      IntervalIntegrable (fun t => ((P.U t - α • (1 : Mat m)) * M t) r c) volume z x := by
    intro M hM α r c
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact hii_sum Finset.univ
      (fun s t => (P.U t r s - α * (1 : Mat m) r s) * M t s c) fun s _ =>
      (((P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
        (hM s c).continuousOn).congr fun _ _ => mul_comm _ _
  have hpot_int_y : ∀ (y : ℝ) (M : ℝ → Mat m) (hM : ∀ r c, Continuous fun t => M t r c)
      (α : ℂ) (r c : Fin m),
      IntervalIntegrable (fun t => ((P.U t - α • (1 : Mat m)) * M t) r c) volume z y := by
    intro y M hM α r c
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact hii_sum Finset.univ
      (fun s t => (P.U t r s - α * (1 : Mat m) r s) * M t s c) fun s _ =>
      (((P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
        (hM s c).continuousOn).congr fun _ _ => mul_comm _ _
  have h1 : ((u x).conjTranspose * v' x - (u z).conjTranspose * v' z) i j =
      ∫ t in z..x, ((u' t).conjTranspose * v' t +
        (u t).conjTranspose * ((P.U t - l ^ 2 • (1 : Mat m)) * v t)) i j := by
    have h := intervalIntegral_mul_eq_sub_of_primitives (a := z) (b := x)
      (f := fun t => (u' t).conjTranspose)
      (g := fun t => (P.U t - l ^ 2 • (1 : Mat m)) * v t)
      (F := fun t => (u t).conjTranspose) (G := v')
      (fun r c => (Complex.continuous_conj.comp (hu.cont_deriv c r)).intervalIntegrable z x)
      (fun r c => hpot_int v hv_cont (l ^ 2) r c)
      (fun y _ => by
        ext r c
        simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hu.deriv_eq t c r) ((hu.cont_deriv c r).intervalIntegrable z y)
        have hconj := intervalIntegral_conj' ((hu.cont_deriv c r).intervalIntegrable z y)
        rw [hconj, hftc, map_sub]; ring)
      (fun y _ => by
        ext r c
        simp only [Matrix.add_apply, Matrix.of_apply]
        have hi := hv.integral_eq y z r c
        linear_combination hi)
    rw [Matrix.sub_apply, h i j]
    exact intervalIntegral.integral_congr fun _ _ => rfl
  have h2 : ((u' x).conjTranspose * v x - (u' z).conjTranspose * v z) i j =
      ∫ t in z..x, (((P.U t - k ^ 2 • (1 : Mat m)) * u t).conjTranspose * v t +
        (u' t).conjTranspose * v' t) i j := by
    have h := intervalIntegral_mul_eq_sub_of_primitives (a := z) (b := x)
      (f := fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * u t).conjTranspose)
      (g := v')
      (F := fun t => (u' t).conjTranspose) (G := v)
      (fun r c => intervalIntegrable_conj' (hpot_int u hu_cont (k ^ 2) c r))
      (fun r c => (hv.cont_deriv r c).intervalIntegrable z x)
      (fun y _ => by
        ext r c
        simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
        have hconj := intervalIntegral_conj' (hpot_int_y y u hu_cont (k ^ 2) c r)
        rw [hconj, ← hu.integral_eq y z c r, map_sub]; ring)
      (fun y _ => by
        ext r c
        simp only [Matrix.add_apply, Matrix.of_apply]
        exact eq_add_integral_of_hasDerivAt z y (fun t => hv.deriv_eq t r c) (hv.cont_deriv r c))
    rw [Matrix.sub_apply, h i j]
    exact intervalIntegral.integral_congr fun _ _ => rfl
  have hlhs : matWronskian u u' v v' x i j - matWronskian u u' v v' z i j =
      ((u x).conjTranspose * v' x - (u z).conjTranspose * v' z) i j -
      ((u' x).conjTranspose * v x - (u' z).conjTranspose * v z) i j := by
    simp only [matWronskian, Matrix.sub_apply]; ring
  have hi1 : IntervalIntegrable
      (fun t => ((u' t).conjTranspose * v' t +
        (u t).conjTranspose * ((P.U t - l ^ 2 • (1 : Mat m)) * v t)) i j) volume z x := by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    refine (hii_sum Finset.univ (fun s t => (u' t).conjTranspose i s * v' t s j) fun s _ =>
      ((Complex.continuous_conj.comp (hu.cont_deriv s i)).mul (hv.cont_deriv s j)).intervalIntegrable z x).add ?_
    exact hii_sum Finset.univ (fun s t => (u t).conjTranspose i s * ((P.U t - l ^ 2 • (1 : Mat m)) * v t) s j) fun s _ =>
      (hpot_int v hv_cont (l ^ 2) s j).continuousOn_mul
        (Complex.continuous_conj.comp (hu_cont s i)).continuousOn
  have hi2 : IntervalIntegrable
      (fun t => (((P.U t - k ^ 2 • (1 : Mat m)) * u t).conjTranspose * v t +
        (u' t).conjTranspose * v' t) i j) volume z x := by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    refine (hii_sum Finset.univ (fun s t => ((P.U t - k ^ 2 • (1 : Mat m)) * u t).conjTranspose i s * v t s j) fun s _ => ?_).add
      (hii_sum Finset.univ (fun s t => (u' t).conjTranspose i s * v' t s j) fun s _ =>
        ((Complex.continuous_conj.comp (hu.cont_deriv s i)).mul (hv.cont_deriv s j)).intervalIntegrable z x)
    have hc : IntervalIntegrable (fun t => starRingEnd ℂ (((P.U t - k ^ 2 • (1 : Mat m)) * u t) s i)) volume z x :=
      intervalIntegrable_conj' (hpot_int u hu_cont (k ^ 2) s i)
    exact (hc.continuousOn_mul (hv_cont s j).continuousOn).congr fun _ _ => mul_comm _ _
  rw [hlhs, h1, h2, ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have halg : ((u' t).conjTranspose * v' t +
        (u t).conjTranspose * ((P.U t - l ^ 2 • (1 : Mat m)) * v t)) -
      (((P.U t - k ^ 2 • (1 : Mat m)) * u t).conjTranspose * v t +
        (u' t).conjTranspose * v' t) =
      ((starRingEnd ℂ k) ^ 2 - l ^ 2) • ((u t).conjTranspose * v t) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, P.hermitian t]
    simp only [star_pow, Complex.star_def, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hpt := congr_fun (congr_fun halg i) j
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hpt

/-- Corollary of Lemma `lem:wronskian` for `k = l ∈ ℝ`: `[M_-, M_-]` is constant. -/
theorem rightCoeff_unitary {m : ℕ} (P : MatrixPotential m) {k : ℝ} (hk : k ≠ 0) :
    (rightCoeffA P k).conjTranspose * rightCoeffA P k -
      (rightCoeffB P k).conjTranspose * rightCoeffB P k = 1 := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hsol := isIntegralMatSol_solM P (k : ℂ)
  have hconst : matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) P.a =
      matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-P.a) := by
    ext i j
    have h := matWronskian_sub P hsol hsol P.a (-P.a) i j
    simp only [Complex.conj_ofReal, sub_self, zero_mul] at h
    exact sub_eq_zero.mp h
  have hleft : matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-P.a) =
      (-(2 * Complex.I * k)) • (1 : Mat m) := by
    have hL := solM_eq_left P (k : ℂ) (le_rfl : -P.a ≤ -P.a)
    rw [matWronskian, hL.1, hL.2]
    have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ)))) =
        Complex.exp (Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, hconj]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    have hsum : ∀ s : Fin m, (if s = i then (1 : ℂ) else 0) * (if s = j then (1 : ℂ) else 0) =
        if s = i ∧ i = j then 1 else 0 := fun s => by split_ifs <;> simp_all
    have hterm_s : ∀ s : Fin m,
        Complex.exp (Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ)) * (if s = i then 1 else 0) *
          (-(Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ))) * (if s = j then 1 else 0)) -
        (-(-(Complex.I * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ)) * (if s = i then 1 else 0)) *
          (Complex.exp (-(Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ))) * (if s = j then 1 else 0)) =
        -(2 * Complex.I * (k : ℂ)) * ((if s = i then 1 else 0) * (if s = j then 1 else 0)) :=
      fun s => by linear_combination -(2 * Complex.I * (k : ℂ)) *
        (if s = i then (1 : ℂ) else 0) * (if s = j then (1 : ℂ) else 0) * hexp
    rw [← Finset.sum_sub_distrib]
    conv_lhs =>
      arg 2; ext s
      rw [show (if s = i then (1 : ℂ) else 0) = if s = i then 1 else 0 from rfl]
    have hrew_sum : ∑ s : Fin m,
        (Complex.exp (Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ)) * (if s = i then 1 else 0) *
          (-(Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ))) * (if s = j then 1 else 0)) -
        (-(-Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ)) * (if s = i then 1 else 0)) *
          (Complex.exp (-(Complex.I * (k : ℂ) * ((-P.a : ℝ) : ℂ))) * (if s = j then 1 else 0))) =
        ∑ s : Fin m, -(2 * Complex.I * (k : ℂ)) * ((if s = i then 1 else 0) * (if s = j then 1 else 0)) :=
      Finset.sum_congr rfl fun s _ => by have := hterm_s s; linear_combination this
    have hmul_sum : ∑ s : Fin m, -(2 * Complex.I * (k : ℂ)) * ((if s = i then 1 else 0) * (if s = j then 1 else 0)) =
        -(2 * Complex.I * (k : ℂ)) * ∑ s : Fin m, (if s = i then 1 else 0) * (if s = j then 1 else 0) :=
      (Finset.mul_sum _ _ _).symm
    have hsum_val : ∑ s : Fin m, (if s = i then (1 : ℂ) else 0) * (if s = j then (1 : ℂ) else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [apply_ite (starRingEnd ℂ), map_one, map_zero]
    rw [hrew_sum, hmul_sum, hsum_val]
  have hright : matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) P.a =
      (-(2 * Complex.I * k)) •
        ((rightCoeffA P k).conjTranspose * rightCoeffA P k -
         (rightCoeffB P k).conjTranspose * rightCoeffB P k) := by
    have hR := solM_eq_right P hkC (le_rfl : P.a ≤ P.a)
    rw [matWronskian, hR.1, hR.2]
    set e1 := Complex.exp (-(Complex.I * (k : ℂ) * P.a))
    set e2 := Complex.exp (Complex.I * (k : ℂ) * P.a)
    set A := rightCoeffA P k
    set B := rightCoeffB P k
    have he1c : starRingEnd ℂ e1 = e2 := by
      dsimp [e1, e2]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    have he2c : starRingEnd ℂ e2 = e1 := by
      dsimp [e1, e2]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    have he12 : e1 * e2 = 1 := by dsimp [e1, e2]; rw [← Complex.exp_add]; simp
    have he21 : e2 * e1 = 1 := by rw [mul_comm, he12]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
    have hsc1 : star (-(Complex.I * (k : ℂ)) * e1) = Complex.I * (k : ℂ) * e2 := by
      simp [he1c, Complex.conj_I, Complex.conj_ofReal]
    have hsc2 : star (Complex.I * (k : ℂ) * e2) = -(Complex.I * (k : ℂ)) * e1 := by
      simp [he2c, Complex.conj_I, Complex.conj_ofReal]
    rw [show star e1 = e2 from he1c, show star e2 = e1 from he2c, hsc1, hsc2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    have h11 : e2 * (-(Complex.I * k) * e1) = -(Complex.I * k) := by linear_combination -(Complex.I * k) * he21
    have h22 : e1 * (Complex.I * k * e2) = Complex.I * k := by linear_combination Complex.I * k * he12
    have h33 : Complex.I * k * e2 * e1 = Complex.I * k := by linear_combination Complex.I * k * he21
    have h44 : -(Complex.I * k) * e1 * e2 = -(Complex.I * k) := by linear_combination -(Complex.I * k) * he12
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -2 * Complex.I * (k : ℂ) *
      ((A.conjTranspose * A) i j - (B.conjTranspose * B) i j) * he12
  rw [hright, hleft] at hconst
  have h2ik : -(2 * Complex.I * (k : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hkC)
  ext i j
  have := congr_fun (congr_fun hconst i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ h2ik this

/-- Lemma `lem:boundary` (real axis): for `k ∈ ℝ \ {0}`, `|det A(k)| ≥ 1`. -/
theorem norm_det_rightCoeffA_ge_one {m : ℕ} (P : MatrixPotential m) {k : ℝ} (hk : k ≠ 0) :
    1 ≤ ‖(rightCoeffA P k).det‖ := by
  set A := rightCoeffA P k
  set B := rightCoeffB P k
  have hunit := rightCoeff_unitary P hk
  -- For every `v : Fin m → ℂ`, `‖Av‖² = ‖v‖² + ‖Bv‖² ≥ ‖v‖²`.
  have hnorm_ge : ∀ v : Vec m, ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖ := by
    intro v
    have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 = ‖v‖ ^ 2 + ‖Matrix.toEuclideanLin B v‖ ^ 2 := by
      have hquad : ∀ M : Mat m, (inner ℂ v (Matrix.toEuclideanLin (M.conjTranspose * M) v)).re =
          ‖Matrix.toEuclideanLin M v‖ ^ 2 := fun M => by
        have h : inner ℂ v (Matrix.toEuclideanLin (M.conjTranspose * M) v) =
            inner ℂ (Matrix.toEuclideanLin M v) (Matrix.toEuclideanLin M v) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
          change (M.conjTranspose * M).mulVec v.ofLp ⬝ᵥ star v.ofLp =
            M.mulVec v.ofLp ⬝ᵥ star (M.mulVec v.ofLp)
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
            show star v.ofLp ᵥ* M.conjTranspose = star (M.mulVec v.ofLp) from by
              ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]]
          exact dotProduct_comm _ _
        rw [h, inner_self_eq_norm_sq_to_K]; norm_cast
      have hA := hquad A
      have hB := hquad B
      have hdiff : inner ℂ v (Matrix.toEuclideanLin (A.conjTranspose * A) v) -
          inner ℂ v (Matrix.toEuclideanLin (B.conjTranspose * B) v) = inner ℂ v v := by
        rw [← inner_sub_right]
        have : Matrix.toEuclideanLin (A.conjTranspose * A) v -
            Matrix.toEuclideanLin (B.conjTranspose * B) v =
            Matrix.toEuclideanLin (A.conjTranspose * A - B.conjTranspose * B) v := by
          ext i; change ((A.conjTranspose * A).mulVec v) i - ((B.conjTranspose * B).mulVec v) i =
            ((A.conjTranspose * A - B.conjTranspose * B).mulVec v) i
          rw [Matrix.sub_mulVec]; rfl
        rw [this, hunit]; simp
      have hre := congr_arg Complex.re hdiff
      simp only [Complex.sub_re, hA, hB] at hre
      rw [show (inner ℂ v v).re = ‖v‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; norm_cast] at hre
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖Matrix.toEuclideanLin B v‖])
  -- `A` is injective, hence invertible, and `‖A⁻¹ w‖ ≤ ‖w‖` for all `w`.
  have hdet_ne : A.det ≠ 0 := by
    refine det_ne_zero_of_mulVec_injective A fun x y h => ?_
    have hv : Matrix.toEuclideanLin A (WithLp.toLp 2 (x - y)) = 0 := by
      ext i; change (A.mulVec (x - y)) i = 0
      rw [Matrix.mulVec_sub, h, sub_self]; rfl
    have h0 := hnorm_ge (WithLp.toLp 2 (x - y))
    rw [hv, norm_zero] at h0
    have hxy : WithLp.toLp 2 (x - y) = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    ext i; exact sub_eq_zero.mp (congr_fun (congr_arg WithLp.ofLp hxy) i)
  let Ainv : Mat m := A⁻¹
  have hinv_norm : ∀ w : Vec m, ‖Matrix.toEuclideanLin Ainv w‖ ≤ ‖w‖ := by
    intro w
    have hmul : Matrix.toEuclideanLin A (Matrix.toEuclideanLin Ainv w) = w := by
      ext i
      have : A * Ainv = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne)
      change (A.mulVec (Ainv.mulVec w)) i = w i
      rw [Matrix.mulVec_mulVec, this, Matrix.one_mulVec]
    simpa [hmul] using hnorm_ge (Matrix.toEuclideanLin Ainv w)
  have hpow_entry : ∀ (q : ℕ) (i j : Fin m), ‖(Ainv ^ q) i j‖ ≤ 1 := by
    intro q i j
    have hpow_norm : ∀ w : Vec m, ‖Matrix.toEuclideanLin (Ainv ^ q) w‖ ≤ ‖w‖ := by
      induction q with
      | zero => intro w; simp
      | succ q ih =>
        intro w
        have hcomp : Matrix.toEuclideanLin (Ainv ^ (q + 1)) w =
            Matrix.toEuclideanLin Ainv (Matrix.toEuclideanLin (Ainv ^ q) w) := by
          ext r; change ((Ainv ^ (q + 1)).mulVec w) r = (Ainv.mulVec ((Ainv ^ q).mulVec w)) r
          rw [pow_succ', Matrix.mulVec_mulVec]
        rw [hcomp]; exact (hinv_norm _).trans (ih w)
    let ej : Vec m := EuclideanSpace.single j 1
    have hej_norm : ‖ej‖ = 1 := by
      have hsq : ‖ej‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
        · simp [ej]
        · intro r _ hr; simp [ej, hr]
        · intro h; exact absurd (Finset.mem_univ j) h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    have hcol : ‖(Ainv ^ q) i j‖ ≤ ‖Matrix.toEuclideanLin (Ainv ^ q) ej‖ := by
      have hval : (Matrix.toEuclideanLin (Ainv ^ q) ej) i = (Ainv ^ q) i j := by
        change ((Ainv ^ q).mulVec ej) i = _
        simp [Matrix.mulVec, dotProduct, ej, PiLp.single_apply]
      rw [← hval]; exact PiLp.norm_apply_le _ i
    exact hcol.trans ((hpow_norm ej).trans_eq hej_norm)
  -- Leibniz gives `‖A.det‖⁻¹ ^ q = ‖(Ainv ^ q).det‖ ≤ m!` for all `q : ℕ`, forcing `‖A.det‖ ≥ 1`.
  have hbound_q : ∀ q : ℕ, (‖A.det‖⁻¹) ^ q ≤ (m.factorial : ℝ) := by
    intro q
    have hdet_pow : (Ainv ^ q).det = A.det⁻¹ ^ q := by
      rw [Matrix.det_pow, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    calc (‖A.det‖⁻¹) ^ q
        = ‖(Ainv ^ q).det‖ := by rw [hdet_pow, norm_pow, norm_inv]
      _ = ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, (Ainv ^ q) (σ i) i‖ := by
          rw [Matrix.det_apply]
      _ ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • ∏ i : Fin m, (Ainv ^ q) (σ i) i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin m, (Ainv ^ q) (σ i) i‖ =
              ‖∏ i : Fin m, (Ainv ^ q) (σ i) i‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
          rw [hsign, norm_prod]
          exact by
            have haux : ∀ s : Finset (Fin m), ∏ i ∈ s, ‖(Ainv ^ q) (σ i) i‖ ≤ 1 := by
              intro s; classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a u ha ih =>
                rw [Finset.prod_insert ha]
                calc ‖(Ainv ^ q) (σ a) a‖ * ∏ i ∈ u, ‖(Ainv ^ q) (σ i) i‖
                    ≤ 1 * 1 := mul_le_mul (hpow_entry q (σ a) a) ih
                      (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
            exact haux _
      _ = (m.factorial : ℝ) := by simp [Fintype.card_perm]
  by_contra hlt; push Not at hlt
  have hpos : 0 < ‖A.det‖ := norm_pos_iff.mpr hdet_ne
  have hgt1 : 1 < ‖A.det‖⁻¹ := one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (m.factorial : ℝ) hgt1
  linarith [hbound_q q]

/-- Lemma `lem:transfer`: if `T` maps a `(j+1)`-dimensional subspace `E` of `𝒳_m` into `H¹(Ω)`
satisfying `‖Tf‖_Ω ≤ ‖f‖₂` and `ℰ_Ω[Tf] - L ‖Tf‖_Ω² ≤ q_U[f]`, and `q_U[f] ≤ -s ‖f‖₂²` on `E`
with `s > 0`, then `s ≤ L` and `μ_j(Ω) ≤ L - s`. -/
theorem transfer_negative_subspace {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {P : MatrixPotential m} {L s : ℝ} (hs : 0 < s) (j : ℕ)
    (T : (ℝ → Vec m) →ₗ[ℂ] L2 Ω)
    (hH1 : ∀ f, IsLineTrial f → T f ∈ H1 Ω)
    (hnorm : ∀ f, IsLineTrial f → ‖T f‖ ^ 2 ≤ lineNormSq f)
    (hform : ∀ f, IsLineTrial f →
      (neumannEnergy Ω (T f)).toReal - L * ‖T f‖ ^ 2 ≤ lineQuad P f)
    (E : Submodule ℂ (ℝ → Vec m)) (hdim : Module.finrank ℂ E = j + 1)
    (hE_trial : ∀ f ∈ E, IsLineTrial f)
    (hE_neg : ∀ f ∈ E, lineQuad P f ≤ -s * lineNormSq f) :
    s ≤ L ∧ neumannEigenvalue Ω j ≤ ENNReal.ofReal (L - s) := by
  have hnorm_pos : ∀ f ∈ E, f ≠ 0 → 0 < lineNormSq f := by
    intro f hf hne
    have hcont : Continuous f := (hE_trial f hf).1.continuous
    have ⟨x0, hx0⟩ : ∃ x0, f x0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hpos : 0 < ‖f x0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hnhds : ∀ᶠ x in 𝓝 x0, ‖f x0‖ ^ 2 / 2 < ‖f x‖ ^ 2 :=
      (hcont.norm.pow 2).continuousAt.eventually (lt_mem_nhds (show ‖f x0‖ ^ 2 / 2 < ‖f x0‖ ^ 2 by linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hint : Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume :=
      ((hE_trial f hf).2.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun x => by simp)
    have h1 : (‖f x0‖ ^ 2 / 2) * (volume (Metric.ball x0 δ)).toReal ≤
        ∫ x in Metric.ball x0 δ, ‖f x‖ ^ 2 := by
      calc (‖f x0‖ ^ 2 / 2) * (volume (Metric.ball x0 δ)).toReal
          = ∫ _x in Metric.ball x0 δ, (‖f x0‖ ^ 2 / 2) := by
            rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Metric.ball x0 δ, ‖f x‖ ^ 2 :=
            setIntegral_mono_on (integrableOn_const (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top))
              hint.integrableOn measurableSet_ball (fun x hx => (hball hx).le)
    have h2 : ∫ x in Metric.ball x0 δ, ‖f x‖ ^ 2 ≤ lineNormSq f :=
      setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
    have hvol : 0 < (volume (Metric.ball x0 δ)).toReal := by
      rw [Real.volume_ball]
      exact ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
    linarith [mul_pos (by linarith : 0 < ‖f x0‖ ^ 2 / 2) hvol]
  have hfin : ∀ f ∈ E, neumannEnergy Ω (T f) ≠ ⊤ := by
    intro f hf
    obtain ⟨g, hg⟩ := hH1 f (hE_trial f hf)
    refine ne_top_of_le_ne_top ?_ (iInf₂_le g hg)
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hinj : Function.Injective (T.domRestrict E) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨f, hf⟩ hzero
    apply Subtype.ext
    by_contra hne
    have hf0 : T f = 0 := hzero
    have h1 := hform f (hE_trial f hf)
    have h2 := hE_neg f hf
    have h3 := hnorm_pos f hf hne
    rw [hf0] at h1
    have he0 : neumannEnergy Ω (0 : L2 Ω) = 0 := by
      have hg0 : IsWeakGradient Ω (0 : L2 Ω) (fun _ => 0) := by
        intro ψ _ i
        have h1' : (fun x => (0 : L2 Ω) x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict Ω] fun _ => (0 : ℂ) := by
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx; rw [hx]; simp
        have h2' : (fun x => (0 : L2 Ω) x * ψ x) =ᵐ[volume.restrict Ω] fun _ => (0 : ℂ) := by
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx; rw [hx]; simp
        rw [integral_congr_ae h1', integral_congr_ae h2']; simp
      exact le_antisymm ((iInf₂_le (fun _ => 0) hg0).trans (by simp)) bot_le
    rw [he0, ENNReal.toReal_zero, norm_zero] at h1
    nlinarith
  let W : Submodule ℂ (L2 Ω) := Submodule.map T E
  have hW_dim : Module.finrank ℂ W = j + 1 := by
    have : W = LinearMap.range (T.domRestrict E) := by
      ext y; simp [W, Submodule.mem_map]
    rw [this, LinearMap.finrank_range_of_inj hinj, hdim]
  have hs_le_L : s ≤ L := by
    have hW_ne : ∃ w : W, w ≠ 0 := by
      by_contra hall; push Not at hall
      have : Subsingleton W := ⟨fun a b => by rw [hall a, hall b]⟩
      have h0 : Module.finrank ℂ W = 0 := Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨⟨u, hu⟩, hune⟩ := hW_ne
    obtain ⟨f, hfE, rfl⟩ := hu
    have h1 := hform f (hE_trial f hfE)
    have h2 := hE_neg f hfE
    have h3 := hnorm f (hE_trial f hfE)
    have hpos : 0 < ‖T f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h => hune (Subtype.ext h))
    have hnn : 0 ≤ (neumannEnergy Ω (T f)).toReal := ENNReal.toReal_nonneg
    nlinarith
  refine ⟨hs_le_L, ?_⟩
  refine iInf₂_le_of_le W hW_dim ?_
  refine iSup₂_le fun u hu => iSup_le fun hune => ?_
  obtain ⟨f, hfE, rfl⟩ := hu
  have h1 := hform f (hE_trial f hfE)
  have h2 := hE_neg f hfE
  have h3 := hnorm f (hE_trial f hfE)
  have hle_real : (neumannEnergy Ω (T f)).toReal ≤ (L - s) * ‖T f‖ ^ 2 := by nlinarith
  have hLs_nn : 0 ≤ L - s := by
    have hpos : 0 < ‖T f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hune)
    have hnn : 0 ≤ (neumannEnergy Ω (T f)).toReal := ENNReal.toReal_nonneg
    nlinarith
  unfold rayleigh
  refine ENNReal.div_le_of_le_mul ?_
  calc neumannEnergy Ω (T f)
      = ENNReal.ofReal (neumannEnergy Ω (T f)).toReal := (ENNReal.ofReal_toReal (hfin f hfE)).symm
    _ ≤ ENNReal.ofReal ((L - s) * ‖T f‖ ^ 2) := ENNReal.ofReal_le_ofReal hle_real
    _ = ENNReal.ofReal (L - s) * (‖T f‖₊ : ENNReal) ^ 2 := by
        rw [ENNReal.ofReal_mul hLs_nn, ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

/-- Lemma `lem:termwise`: under `eq:transfer`, any family in `HasFamily P δ` implies
`4 R_Ω(L) + δ ≥ -I(U)`. -/
theorem termwise_trace_comparison {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {P : MatrixPotential m} {L δ : ℝ}
    (T : (ℝ → Vec m) →ₗ[ℂ] L2 Ω)
    (hH1 : ∀ f, IsLineTrial f → T f ∈ H1 Ω)
    (hnorm : ∀ f, IsLineTrial f → ‖T f‖ ^ 2 ≤ lineNormSq f)
    (hform : ∀ f, IsLineTrial f →
      (neumannEnergy Ω (T f)).toReal - L * ‖T f‖ ^ 2 ≤ lineQuad P f)
    (hfam : HasFamily P δ) :
    ENNReal.ofReal (-P.traceIntegral.re - δ) ≤
      ENNReal.ofReal 4 * neumannRieszMean Ω L := by
  obtain ⟨_, r, f, α, htrial, horth, hα_pos, hα_anti, hform_fam, htrace⟩ := hfam
  have hterm : ∀ j : Fin r,
      ENNReal.ofReal (α j) ≤ (ENNReal.ofReal L - neumannEigenvalue Ω j.val) ^ ((1 : ℝ) / 2) := by
    intro j
    let E : Submodule ℂ (ℝ → Vec m) :=
      Submodule.span ℂ (Set.range fun i : Fin (j.val + 1) => f ⟨i.val, by omega⟩)
    have hli : LinearIndependent ℂ (fun i : Fin (j.val + 1) => f ⟨i.val, by omega⟩) := by
      refine Fintype.linearIndependent_iff.mpr fun g hsum i => ?_
      have h0 : lineInner (f ⟨i.val, by omega⟩) (∑ l : Fin (j.val + 1), g l • f ⟨l.val, by omega⟩) = 0 := by
        rw [hsum]; simp [lineInner]
      -- Expand `lineInner` using `horth`.
      have hlin : lineInner (f ⟨i.val, by omega⟩) (∑ l : Fin (j.val + 1), g l • f ⟨l.val, by omega⟩) = g i := by
        have hpt : (fun x : ℝ => inner ℂ (f ⟨i.val, by omega⟩ x)
            ((∑ l : Fin (j.val + 1), g l • f ⟨l.val, by omega⟩) x)) =
            fun x : ℝ => ∑ l : Fin (j.val + 1), g l * inner ℂ (f ⟨i.val, by omega⟩ x) (f ⟨l.val, by omega⟩ x) := by
          ext x; simp only [Finset.sum_apply, Pi.smul_apply, inner_sum, inner_smul_right]
        unfold lineInner
        rw [hpt, integral_sum' Finset.univ _ fun l _ =>
          (memLp_vec_integrable_inner (htrial ⟨i.val, by omega⟩).2.1 (htrial ⟨l.val, by omega⟩).2.1).const_mul (g l)]
        rw [Finset.sum_eq_single i]
        · rw [integral_const_mul]
          have h1 := horth ⟨i.val, by omega⟩ ⟨i.val, by omega⟩
          simp only [lineInner, ↓reduceIte] at h1
          rw [h1, mul_one]
        · intro l _ hli'
          rw [integral_const_mul]
          have hne : (⟨i.val, by omega⟩ : Fin r) ≠ ⟨l.val, by omega⟩ := fun h =>
            hli' (Fin.ext (congr_arg Fin.val h).symm)
          have := horth ⟨i.val, by omega⟩ ⟨l.val, by omega⟩
          simp [lineInner, hne] at this; simp [this]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hlin] at h0
    have hdim : Module.finrank ℂ E = j.val + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hE_trial : ∀ g ∈ E, IsLineTrial g := fun g hg => by
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
      have heq : (c.sum fun i a => a • f ⟨i.val, by omega⟩) =
          ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ := by
        simp [Finsupp.sum_fintype]
      rw [heq]
      refine ⟨?_, ?_, ?_⟩
      · have hcd_sum : ∀ s : Finset (Fin (j.val + 1)),
            ContDiff ℝ 1 (fun x => ∑ i ∈ s, c i • f ⟨i.val, by omega⟩ x) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using contDiff_const
          | insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hterm_cd : ContDiff ℝ 1 (fun x => c a • f ⟨a.val, by omega⟩ x) :=
              (htrial ⟨a.val, by omega⟩).1.const_smul (c a)
            exact hterm_cd.add ih
        have hfn : (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) =
            fun x => ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ x := by
          ext x; simp [Finset.sum_apply]
        rw [hfn]; exact hcd_sum Finset.univ
      · have hfn : (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) =
            fun x => ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ x := by
          ext x; simp [Finset.sum_apply]
        rw [hfn]
        exact memLp_sum' Finset.univ (fun i x => c i • f ⟨i.val, by omega⟩ x)
          fun i _ => (htrial ⟨i.val, by omega⟩).2.1.const_smul (c i)
      · have hderiv_sum : deriv (fun x => ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ x) =
            fun x => ∑ i : Fin (j.val + 1), c i • deriv (f ⟨i.val, by omega⟩) x := by
          ext x i
          have h := HasDerivAt.fun_sum (u := Finset.univ)
            (fun (l : Fin (j.val + 1)) _ =>
              (((htrial ⟨l.val, by omega⟩).1.differentiable one_ne_zero x).hasDerivAt).const_smul (c l))
          exact congr_fun (congr_arg WithLp.ofLp h.deriv) i
        have hfn : (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) =
            fun x => ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ x := by
          ext x; simp [Finset.sum_apply]
        rw [hfn, hderiv_sum]
        exact memLp_sum' Finset.univ (fun i x => c i • deriv (f ⟨i.val, by omega⟩) x)
          fun i _ => (htrial ⟨i.val, by omega⟩).2.2.const_smul (c i)
    have hE_neg : ∀ g ∈ E, lineQuad P g ≤ -(α j ^ 2) * lineNormSq g := by
      intro g hg
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
      have heq : (c.sum fun i a => a • f ⟨i.val, by omega⟩) =
          ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ := by
        simp [Finsupp.sum_fintype]
      rw [heq]
      have hnorm_c : lineNormSq (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) =
          ∑ i : Fin (j.val + 1), ‖c i‖ ^ 2 := by
        have hself : lineInner (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩)
            (∑ l : Fin (j.val + 1), c l • f ⟨l.val, by omega⟩) =
            ∑ i : Fin (j.val + 1), ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
          unfold lineInner
          have hpt : (fun x => inner ℂ ((∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) x)
              ((∑ l : Fin (j.val + 1), c l • f ⟨l.val, by omega⟩) x)) =
              fun x => ∑ i : Fin (j.val + 1), ∑ l : Fin (j.val + 1),
                (starRingEnd ℂ (c i) * c l) *
                  inner ℂ (f ⟨i.val, by omega⟩ x) (f ⟨l.val, by omega⟩ x) := by
            ext x
            simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, inner_sum,
              inner_smul_left, inner_smul_right, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun l _ => by ring
          rw [hpt, integral_sum' Finset.univ _ fun i _ =>
            integrable_sum' Finset.univ _ fun l _ =>
              (memLp_vec_integrable_inner (htrial _).2.1 (htrial _).2.1).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_sum' Finset.univ _ fun l _ =>
            (memLp_vec_integrable_inner (htrial _).2.1 (htrial _).2.1).const_mul _,
            Finset.sum_eq_single i]
          · rw [integral_const_mul]
            have h1 := horth ⟨i.val, by omega⟩ ⟨i.val, by omega⟩
            simp only [lineInner, ↓reduceIte] at h1
            rw [h1, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro l _ hli'
            rw [integral_const_mul]
            have hne : (⟨i.val, by omega⟩ : Fin r) ≠ ⟨l.val, by omega⟩ := fun h =>
              hli' (Fin.ext (congr_arg Fin.val h).symm)
            have h1 := horth ⟨i.val, by omega⟩ ⟨l.val, by omega⟩
            simp only [lineInner, hne, ↓reduceIte] at h1
            rw [h1, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hre := congr_arg Complex.re hself
        have hlhs_re : (lineInner (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩)
            (∑ l : Fin (j.val + 1), c l • f ⟨l.val, by omega⟩)).re =
            lineNormSq (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) := by
          unfold lineInner lineNormSq
          have hg_L2 : MemLp (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) 2 volume := by
            have hfn : (∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) =
                fun x => ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ x := by
              ext x; simp [Finset.sum_apply]
            rw [hfn]
            exact memLp_sum' Finset.univ (fun i x => c i • f ⟨i.val, by omega⟩ x)
              fun i _ => (htrial ⟨i.val, by omega⟩).2.1.const_smul (c i)
          have hcomm := Complex.reCLM.integral_comp_comm (memLp_vec_integrable_inner hg_L2 hg_L2)
          simp only [Complex.reCLM_apply] at hcomm
          rw [← hcomm]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change (inner ℂ ((∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) x)
            ((∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩) x)).re = _
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hlhs_re, Complex.re_sum] at hre
        refine hre.trans (Finset.sum_congr rfl fun i _ => ?_)
        norm_cast
      have hq_le := hform_fam (fun i => if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0)
      have hrhs_le : -∑ i : Fin r, α i ^ 2 * ‖if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0‖ ^ 2 ≤
          -(α j ^ 2) * ∑ i : Fin (j.val + 1), ‖c i‖ ^ 2 := by
        rw [neg_mul, neg_le_neg_iff, Finset.mul_sum]
        have hsub : ∑ i : Fin r, α i ^ 2 * ‖if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0‖ ^ 2 =
            ∑ i : Fin (j.val + 1), α ⟨i.val, by omega⟩ ^ 2 * ‖c i‖ ^ 2 := by
          have : ∑ i : Fin r, α i ^ 2 * ‖if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0‖ ^ 2 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j.val + 1), α i ^ 2 * ‖if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0‖ ^ 2 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          rw [this]
          refine Finset.sum_nbij (fun i : Fin r => if h : i.val < j.val + 1 then ⟨i.val, h⟩ else ⟨0, by omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              dsimp only at h
              rw [dite_eq_left ha, dite_eq_left hb] at h
              exact Fin.ext (congr_arg (Fin.val : Fin (j.val + 1) → ℕ) h))
            (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩),
              by dsimp only; rw [dite_eq_left i.isLt]⟩)
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi])
        rw [hsub]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hα_pos j).le (hα_anti (show (⟨i.val, by omega⟩ : Fin r) ≤ j from
              Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.isLt))) 2) (sq_nonneg _)
      have hsum_eq' : (fun x => ∑ i : Fin r, (if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0) • f i x) =
          ∑ i : Fin (j.val + 1), c i • f ⟨i.val, by omega⟩ := by
        funext x; rw [Finset.sum_apply]
        have : ∑ i : Fin r, (if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0) • f i x =
            ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j.val + 1),
              (if h : i.val < j.val + 1 then c ⟨i.val, h⟩ else 0) • f i x := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
        rw [this]
        symm
        refine Finset.sum_nbij (fun i : Fin (j.val + 1) => (⟨i.val, by omega⟩ : Fin r))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun a _ b _ h => Fin.ext (congr_arg (Fin.val : Fin r → ℕ) h))
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by dsimp only; rw [dite_eq_left i.isLt]; rfl)
      rw [hnorm_c, ← hsum_eq']
      exact hq_le.trans hrhs_le
    obtain ⟨hs_le_L, hμ⟩ := transfer_negative_subspace (sq_pos_of_pos (hα_pos j)) j.val T hH1 hnorm hform
      E hdim hE_trial hE_neg
    calc ENNReal.ofReal (α j)
        = ENNReal.ofReal ((α j ^ 2) ^ ((1 : ℝ) / 2)) := by
          rw [← Real.rpow_natCast (α j) 2, ← Real.rpow_mul (hα_pos j).le]; norm_num
      _ = (ENNReal.ofReal (α j ^ 2)) ^ ((1 : ℝ) / 2) :=
          (ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (α j)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
      _ ≤ (ENNReal.ofReal L - neumannEigenvalue Ω j.val) ^ ((1 : ℝ) / 2) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          have hμ_ne_top : neumannEigenvalue Ω j.val ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμ
          refine ENNReal.le_sub_of_add_le_right hμ_ne_top ?_
          calc ENNReal.ofReal (α j ^ 2) + neumannEigenvalue Ω j.val
              ≤ ENNReal.ofReal (α j ^ 2) + ENNReal.ofReal (L - α j ^ 2) :=
                add_le_add le_rfl hμ
            _ = ENNReal.ofReal L := by
                rw [← ENNReal.ofReal_add (sq_nonneg _) (sub_nonneg.mpr hs_le_L)]; ring_nf
  calc ENNReal.ofReal (-P.traceIntegral.re - δ)
      ≤ ENNReal.ofReal (4 * ∑ j : Fin r, α j) := ENNReal.ofReal_le_ofReal (by linarith [htrace])
    _ = ENNReal.ofReal 4 * ∑ j : Fin r, ENNReal.ofReal (α j) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_sum_of_nonneg fun j _ => (hα_pos j).le]
    _ ≤ ENNReal.ofReal 4 *
          ∑ j : Fin r, (ENNReal.ofReal L - neumannEigenvalue Ω j.val) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) bot_le
    _ ≤ ENNReal.ofReal 4 * neumannRieszMean Ω L := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        unfold neumannRieszMean
        let S : Finset ℕ := (Finset.univ : Finset (Fin r)).image Fin.val
        have hsum_eq : ∑ j : Fin r, (ENNReal.ofReal L - neumannEigenvalue Ω j.val) ^ ((1 : ℝ) / 2) =
            ∑ n ∈ S, (ENNReal.ofReal L - neumannEigenvalue Ω n) ^ ((1 : ℝ) / 2) := by
          symm; exact Finset.sum_image fun a _ b _ h => Fin.ext h
        rw [hsum_eq]
        exact sum_le_tsum S

/-- Helper: for any `κ ∈ ℝ`, `k = iκ`, a vector solution `u(x) = M_-(x, iκ) v` with `A(iκ) v = 0`
and `κ > 0` decays exponentially together with `u'` on both half-lines, hence lies in `𝒳_m`. -/
lemma isLineTrial_of_ker {m : ℕ} (P : MatrixPotential m) {κ : ℝ} (hκ : 0 < κ)
    {v : Vec m} (hv : Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) v = 0) :
    let u : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v
    let u' : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM' P (Complex.I * κ) x) v
    IsLineTrial u ∧ (∀ x, HasDerivAt u (u' x) x) ∧
    (∀ x, x ≤ -P.a → u x = (Real.exp (κ * x) : ℂ) • v ∧ u' x = ((κ * Real.exp (κ * x) : ℝ) : ℂ) • v) ∧
    (∀ x, P.a ≤ x →
      u x = (Real.exp (-κ * x) : ℂ) • Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v ∧
      u' x = ((-κ * Real.exp (-κ * x) : ℝ) : ℂ) • Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v) := by
  intro u u'
  have hk_ne : (Complex.I * (κ : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
  have hIκ : -(Complex.I * (Complex.I * (κ : ℂ))) = (κ : ℂ) := by
    have := Complex.I_sq; linear_combination -(κ : ℂ) * this
  have hIκ' : Complex.I * (Complex.I * (κ : ℂ)) = -(κ : ℂ) := by linear_combination -hIκ
  have hleft : ∀ x, x ≤ -P.a →
      u x = (Real.exp (κ * x) : ℂ) • v ∧ u' x = ((κ * Real.exp (κ * x) : ℝ) : ℂ) • v := by
    intro x hx
    have hL := solM_eq_left P (Complex.I * κ) hx
    have he : Complex.exp (-(Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ))) = (Real.exp (κ * x) : ℂ) := by
      rw [show -(Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ)) = ((κ * x : ℝ) : ℂ) by
        push_cast; linear_combination (x : ℂ) * hIκ, Complex.ofReal_exp]
    constructor
    · ext i; simp [u, hL.1, he]
    · ext i; simp [u', hL.2, he,
        show -(Complex.I * (Complex.I * (κ : ℂ))) = (κ : ℂ) from hIκ]
  have hright : ∀ x, P.a ≤ x →
      u x = (Real.exp (-κ * x) : ℂ) • Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v ∧
      u' x = ((-κ * Real.exp (-κ * x) : ℝ) : ℂ) • Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v := by
    intro x hx
    have hR := solM_eq_right P hk_ne hx
    have he : Complex.exp (Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ)) = (Real.exp (-κ * x) : ℂ) := by
      rw [show Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ) = ((-κ * x : ℝ) : ℂ) by
        push_cast; linear_combination (x : ℂ) * hIκ', Complex.ofReal_exp]
    constructor
    · ext i
      have hAi : (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) v) i = 0 := congr_fun (congr_arg WithLp.ofLp hv) i
      change ((solM P (Complex.I * κ) x).mulVec v) i = _
      rw [hR.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply]
      change _ * (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) v) i + _ = _
      rw [hAi, mul_zero, zero_add, he]; rfl
    · ext i
      have hAi : (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) v) i = 0 := congr_fun (congr_arg WithLp.ofLp hv) i
      change ((solM' P (Complex.I * κ) x).mulVec v) i = _
      rw [hR.2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply]
      change _ * (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) v) i + _ = _
      rw [hAi, mul_zero, zero_add, he, hIκ']; push_cast; rfl
  have hderiv : ∀ x, HasDerivAt u (u' x) x := by
    intro x
    have hsol := isIntegralMatSol_solM P (Complex.I * κ)
    have hcoord : ∀ i : Fin m, HasDerivAt (fun t => u t i) (u' x i) x := fun i => by
      have hi : (fun t => u t i) = fun t => ∑ j : Fin m, solM P (Complex.I * κ) t i j * v j := by
        ext t; simp [u, Matrix.mulVec, dotProduct]
      have hi' : u' x i = ∑ j : Fin m, solM' P (Complex.I * κ) x i j * v j := by
        simp [u', Matrix.mulVec, dotProduct]
      rw [hi, hi']
      exact HasDerivAt.fun_sum fun j _ => (hsol.deriv_eq x i j).mul_const (v j)
    have hpi : HasDerivAt (fun t => WithLp.ofLp (u t)) (WithLp.ofLp (u' x)) x :=
      hasDerivAt_pi.mpr hcoord
    exact ((WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hpi
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hu'_cont : Continuous u' := by
    have hpi : Continuous (fun t => WithLp.ofLp (u' t)) := continuous_pi fun i => by
      have hi : (fun t => u' t i) = fun t => ∑ j : Fin m, solM' P (Complex.I * κ) t i j * v j := by
        ext t; simp [u', Matrix.mulVec, dotProduct]
      rw [hi]
      exact continuous_sum' Finset.univ (fun j t => solM' P (Complex.I * κ) t i j * v j) fun j _ =>
        ((continuous_solM' P i j).comp (continuous_id.prodMk continuous_const)).mul continuous_const
    exact (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toContinuousLinearMap.continuous.comp hpi
  -- Exponential decay yields `MemLp u 2 volume` and `MemLp u' 2 volume`!
  have hmemLp_exp : ∀ (w : ℝ → Vec m), Continuous w →
      ∀ (C : ℝ), 0 ≤ C → (∀ x, ‖w x‖ ≤ C * Real.exp (-κ * |x|)) → MemLp w 2 volume := by
    intro w hw C hC hbd
    refine (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr ?_
    have hint_exp : Integrable (fun x : ℝ => C ^ 2 * Real.exp (-(2 * κ) * |x|)) volume := by
      have hpos : IntegrableOn (fun x : ℝ => Real.exp (-(2 * κ) * x)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hneg : IntegrableOn (fun x : ℝ => Real.exp ((2 * κ) * x)) (Set.Iic 0) volume :=
        integrableOn_exp_mul_Iic (by linarith) 0
      have h1 : Integrable (fun x : ℝ => Real.exp (-(2 * κ) * |x|)) volume := by
        rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 from (Set.Iic_union_Ioi).symm]
        exact (hneg.congr_fun (fun x hx => by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic).union
          (hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi)
      exact h1.const_mul (C ^ 2)
    refine hint_exp.mono' (hw.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2
    refine this.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hdec : ∀ (w : ℝ → Vec m), Continuous w →
      ∀ (C1 C2 : ℝ), (∀ x, x ≤ -P.a → ‖w x‖ ≤ C1 * Real.exp (κ * x)) →
      (∀ x, P.a ≤ x → ‖w x‖ ≤ C2 * Real.exp (-κ * x)) →
      ∃ C, 0 ≤ C ∧ ∀ x, ‖w x‖ ≤ C * Real.exp (-κ * |x|) := by
    intro w hw C1 C2 h1 h2
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := -P.a) (b := P.a)).exists_isMaxOn
      ⟨0, by linarith [P.a_pos], by linarith [P.a_pos]⟩ hw.norm.continuousOn
    refine ⟨max (max (max C1 0) (max C2 0)) (‖w t0‖ * Real.exp (κ * P.a)), by positivity, fun x => ?_⟩
    by_cases hx1 : x ≤ -P.a
    · rw [abs_of_nonpos (hx1.trans (by linarith [P.a_pos]))]
      calc ‖w x‖ ≤ C1 * Real.exp (κ * x) := h1 x hx1
        _ ≤ max (max (max C1 0) (max C2 0)) (‖w t0‖ * Real.exp (κ * P.a)) * Real.exp (-κ * -x) := by
            rw [show -κ * -x = κ * x by ring]
            exact mul_le_mul_of_nonneg_right ((le_max_left C1 0).trans ((le_max_left _ _).trans (le_max_left _ _)))
              (Real.exp_pos _).le
    · by_cases hx2 : P.a ≤ x
      · rw [abs_of_nonneg (hx2.trans' P.a_pos.le)]
        exact (h2 x hx2).trans (mul_le_mul_of_nonneg_right
          ((le_max_left C2 0).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (Real.exp_pos _).le)
      · have hxI : x ∈ Set.Icc (-P.a) P.a := ⟨le_of_not_ge hx1, le_of_not_ge hx2⟩
        have habs : |x| ≤ P.a := abs_le.mpr hxI
        have hle := ht0 hxI
        calc ‖w x‖ ≤ ‖w t0‖ := hle
          _ = ‖w t0‖ * Real.exp (κ * P.a) * Real.exp (-κ * P.a) := by
              rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ max (max (max C1 0) (max C2 0)) (‖w t0‖ * Real.exp (κ * P.a)) * Real.exp (-κ * |x|) :=
              mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
                (Real.exp_pos _).le (by positivity)
  obtain ⟨Cu, hCu_nn, hCu⟩ := hdec u hu_cont ‖v‖ ‖Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v‖
    (fun x hx => by rw [(hleft x hx).1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring_nf; rfl)
    (fun x hx => by rw [(hright x hx).1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring_nf; rfl)
  obtain ⟨Cu', hCu'_nn, hCu'⟩ := hdec u' hu'_cont (κ * ‖v‖) (κ * ‖Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v‖)
    (fun x hx => by rw [(hleft x hx).2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, abs_of_pos (Real.exp_pos _)]; ring_nf; rfl)
    (fun x hx => by rw [(hright x hx).2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hκ, abs_of_pos (Real.exp_pos _)]; ring_nf; rfl)
  refine ⟨⟨?_, hmemLp_exp u hu_cont Cu hCu_nn hCu, ?_⟩,
    hderiv, hleft, hright⟩
  · exact contDiff_one_iff_deriv.mpr ⟨fun x => (hderiv x).differentiableAt,
      hu'_cont.congr fun x => (hderiv x).deriv.symm⟩
  · have heq : deriv u = u' := funext fun x => (hderiv x).deriv
    rw [heq]; exact hmemLp_exp u' hu'_cont Cu' hCu'_nn hCu'

/-- Lemma `lem:zeros` (part 1): every zero of `det A(k)` in the open upper half-plane `Im k > 0`
lies on the positive imaginary axis (`k.re = 0`). -/
theorem zero_of_det_rightCoeffA_re_eq_zero {m : ℕ} (P : MatrixPotential m) {k : ℂ}
    (him : 0 < k.im) (hdet : (rightCoeffA P k).det = 0) :
    k.re = 0 := by
  have hk_ne : k ≠ 0 := fun h => by simp [h] at him
  -- Choose `0 ≠ v ∈ ker A(k)`.
  have hnot_inj : ¬ Function.Injective (Matrix.toEuclideanLin (rightCoeffA P k)) := fun hinj => by
    have hmul : Function.Injective (rightCoeffA P k).mulVec := fun x y h =>
      congr_arg WithLp.ofLp (hinj (show Matrix.toEuclideanLin (rightCoeffA P k) (WithLp.toLp 2 x) =
        Matrix.toEuclideanLin (rightCoeffA P k) (WithLp.toLp 2 y) by ext i; exact congr_fun h i))
    exact det_ne_zero_of_mulVec_injective (rightCoeffA P k) hmul hdet
  obtain ⟨v, hv_ker, hv_ne⟩ : ∃ v : Vec m, Matrix.toEuclideanLin (rightCoeffA P k) v = 0 ∧ v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnot_inj ((injective_iff_map_eq_zero _).mpr fun v hv => hall v hv)
  let u : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM P k x) v
  let u' : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM' P k x) v
  -- Apply `matWronskian_sub` on `[-R, R]` with `u = v = solM P k`, sandwiching with `v`.
  have hsol := isIntegralMatSol_solM P k
  have hW_sub : ∀ R : ℝ, P.a ≤ R →
      inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R) v) -
      inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R)) v) =
      ((starRingEnd ℂ k) ^ 2 - k ^ 2) * ∫ t in (-R)..R, ((‖u t‖ ^ 2 : ℝ) : ℂ) := by
    intro R _
    have hmat : ∀ i j,
        matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R i j -
        matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R) i j =
        ((starRingEnd ℂ k) ^ 2 - k ^ 2) * ∫ t in (-R)..R, ((solM P k t).conjTranspose * solM P k t) i j :=
      fun i j => matWronskian_sub P hsol hsol R (-R) i j
    have hcont : ∀ i j, Continuous (fun t => solM P k t i j) := fun i j =>
      (continuous_solM P i j).comp (continuous_id.prodMk continuous_const)
    have hsum : ∑ i : Fin m, ∑ j : Fin m,
        star (v i) * ((matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R i j -
          matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R) i j) * v j) =
        ((starRingEnd ℂ k) ^ 2 - k ^ 2) * ∫ t in (-R)..R,
          ∑ i : Fin m, ∑ j : Fin m, star (v i) * (((solM P k t).conjTranspose * solM P k t) i j * v j) := by
      simp_rw [hmat]
      have hterm_cont : ∀ i j : Fin m,
          Continuous (fun t => star (v i) * (((solM P k t).conjTranspose * solM P k t) i j * v j)) :=
        fun i j =>
          continuous_const.mul
            ((continuous_sum' Finset.univ (fun s t => starRingEnd ℂ (solM P k t s i) * solM P k t s j)
              fun s _ => (Complex.continuous_conj.comp (hcont s i)).mul (hcont s j)).mul continuous_const)
      rw [intervalIntegral_sum' Finset.univ _ fun i _ =>
        hii_sum Finset.univ _ fun j _ => (hterm_cont i j).intervalIntegrable _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral_sum' Finset.univ _ fun j _ => (hterm_cont i j).intervalIntegrable _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; ring
    have heq_l : ∑ i : Fin m, (∑ j : Fin m,
          star (v i) * (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R i j * v j) -
        ∑ j : Fin m,
          star (v i) * (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R) i j * v j)) =
        ∑ i : Fin m, ∑ j : Fin m,
          star (v i) * ((matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R i j -
            matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R) i j) * v j) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have hnorm_pt : ∀ t, ∑ i : Fin m, ∑ j : Fin m,
        star (v i) * (((solM P k t).conjTranspose * solM P k t) i j * v j) = ((‖u t‖ ^ 2 : ℝ) : ℂ) := by
      intro t
      have h : inner ℂ v (Matrix.toEuclideanLin ((solM P k t).conjTranspose * solM P k t) v) =
          inner ℂ (u t) (u t) := inner_conjTranspose_mul_eq (solM P k t) (solM P k t) v v
      rw [inner_self_eq_norm_sq_to_K] at h
      have hterm : ∀ M : Mat m,
          inner ℂ v (Matrix.toEuclideanLin M v) = ∑ i : Fin m, ∑ j : Fin m, star (v i) * (M i j * v j) := fun M => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change (M.mulVec v.ofLp) ⬝ᵥ star v.ofLp = _
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [← hterm ((solM P k t).conjTranspose * solM P k t), h]; norm_cast
    have hLHS_eq : inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R) v) -
        inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R)) v) =
        ∑ i : Fin m, (∑ j : Fin m,
            star (v i) * (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R i j * v j) -
          ∑ j : Fin m,
            star (v i) * (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R) i j * v j)) := by
      have hterm : ∀ M : Mat m,
          inner ℂ v (Matrix.toEuclideanLin M v) = ∑ i : Fin m, ∑ j : Fin m, star (v i) * (M i j * v j) := fun M => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change (M.mulVec v.ofLp) ⬝ᵥ star v.ofLp = _
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hterm, hterm, ← Finset.sum_sub_distrib]
    rw [hLHS_eq, heq_l, hsum]
    congr 1; exact intervalIntegral.integral_congr fun t _ => hnorm_pt t
  -- As `R → +∞`, the boundary brackets decay like `e^{-2 (Im k) R} → 0` while the integral stays `> 0`.
  have hbd_decay : Tendsto (fun R : ℝ =>
      inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R) v) -
      inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R)) v))
      atTop (𝓝 0) := by
    have hpair : ∀ (R : ℝ), P.a ≤ R →
        inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R) v) =
          inner ℂ (u R) (u' R) - inner ℂ (u' R) (u R) ∧
        inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R)) v) =
          inner ℂ (u (-R)) (u' (-R)) - inner ℂ (u' (-R)) (u (-R)) := fun R _ => by
      have hid : ∀ x, inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) x) v) =
          inner ℂ (u x) (u' x) - inner ℂ (u' x) (u x) := fun x => by
        rw [matWronskian, inner_sub_mat_eq, inner_conjTranspose_mul_eq, inner_conjTranspose_mul_eq]
      exact ⟨hid R, hid (-R)⟩
    have hdecay_R : Tendsto (fun R : ℝ =>
        ‖inner ℂ (u R) (u' R) - inner ℂ (u' R) (u R)‖) atTop (𝓝 0) := by
      let w := Matrix.toEuclideanLin (rightCoeffB P k) v
      have hbd : ∀ᶠ R in atTop, ‖inner ℂ (u R) (u' R) - inner ℂ (u' R) (u R)‖ ≤
          2 * ‖k‖ * ‖w‖ ^ 2 * Real.exp (-2 * k.im * R) := by
        filter_upwards [eventually_ge_atTop P.a] with R hR
        have hRt := solM_eq_right P hk_ne hR
        have huR : u R = Complex.exp (Complex.I * k * R) • w := by
          ext i
          have hAi : (Matrix.toEuclideanLin (rightCoeffA P k) v) i = 0 := congr_fun (congr_arg WithLp.ofLp hv_ker) i
          change ((solM P k R).mulVec v) i = _
          rw [hRt.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
            Pi.smul_apply, Pi.smul_apply]
          change _ * (Matrix.toEuclideanLin (rightCoeffA P k) v) i + _ = _
          rw [hAi, mul_zero, zero_add]; rfl
        have hu'R : u' R = (Complex.I * k * Complex.exp (Complex.I * k * R)) • w := by
          ext i
          have hAi : (Matrix.toEuclideanLin (rightCoeffA P k) v) i = 0 := congr_fun (congr_arg WithLp.ofLp hv_ker) i
          change ((solM' P k R).mulVec v) i = _
          rw [hRt.2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
            Pi.smul_apply, Pi.smul_apply]
          change _ * (Matrix.toEuclideanLin (rightCoeffA P k) v) i + _ = _
          rw [hAi, mul_zero, zero_add]; rfl
        have hexp : ‖Complex.exp (Complex.I * k * R)‖ = Real.exp (-k.im * R) := by
          rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
        have hnorm1 : ‖u R‖ = Real.exp (-k.im * R) * ‖w‖ := by rw [huR, norm_smul, hexp]
        have hnorm2 : ‖u' R‖ = ‖k‖ * Real.exp (-k.im * R) * ‖w‖ := by
          rw [hu'R, norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, hexp]
        calc ‖inner ℂ (u R) (u' R) - inner ℂ (u' R) (u R)‖
            ≤ ‖inner ℂ (u R) (u' R)‖ + ‖inner ℂ (u' R) (u R)‖ := norm_sub_le _ _
          _ ≤ ‖u R‖ * ‖u' R‖ + ‖u' R‖ * ‖u R‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ = 2 * ‖k‖ * ‖w‖ ^ 2 * Real.exp (-2 * k.im * R) := by
              rw [hnorm1, hnorm2, show Real.exp (-2 * k.im * R) = Real.exp (-k.im * R) * Real.exp (-k.im * R) by
                rw [← Real.exp_add]; congr 1; ring]; ring
      have h0 : Tendsto (fun R : ℝ => 2 * ‖k‖ * ‖w‖ ^ 2 * Real.exp (-2 * k.im * R)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * k.im < 0))).const_mul (2 * ‖k‖ * ‖w‖ ^ 2)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd h0
    have hdecay_L : Tendsto (fun R : ℝ =>
        ‖inner ℂ (u (-R)) (u' (-R)) - inner ℂ (u' (-R)) (u (-R))‖) atTop (𝓝 0) := by
      have hbd : ∀ᶠ R in atTop, ‖inner ℂ (u (-R)) (u' (-R)) - inner ℂ (u' (-R)) (u (-R))‖ ≤
          2 * ‖k‖ * ‖v‖ ^ 2 * Real.exp (-2 * k.im * R) := by
        filter_upwards [eventually_ge_atTop P.a] with R hR
        have hLt := solM_eq_left P k (by linarith : -R ≤ -P.a)
        have huL : u (-R) = Complex.exp (-(Complex.I * k * (-R : ℝ))) • v := by
          ext i; simp [u, hLt.1]
        have hu'L : u' (-R) = (-(Complex.I * k) * Complex.exp (-(Complex.I * k * (-R : ℝ)))) • v := by
          ext i; simp [u', hLt.2]
        have hexp : ‖Complex.exp (-(Complex.I * k * (-R : ℝ)))‖ = Real.exp (-k.im * R) := by
          rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
        have hnorm1 : ‖u (-R)‖ = Real.exp (-k.im * R) * ‖v‖ := by rw [huL, norm_smul, hexp]
        have hnorm2 : ‖u' (-R)‖ = ‖k‖ * Real.exp (-k.im * R) * ‖v‖ := by
          rw [hu'L, norm_smul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, hexp]
        calc ‖inner ℂ (u (-R)) (u' (-R)) - inner ℂ (u' (-R)) (u (-R))‖
            ≤ ‖u (-R)‖ * ‖u' (-R)‖ + ‖u' (-R)‖ * ‖u (-R)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
          _ = 2 * ‖k‖ * ‖v‖ ^ 2 * Real.exp (-2 * k.im * R) := by
              rw [hnorm1, hnorm2, show Real.exp (-2 * k.im * R) = Real.exp (-k.im * R) * Real.exp (-k.im * R) by
                rw [← Real.exp_add]; congr 1; ring]; ring
      have h0 : Tendsto (fun R : ℝ => 2 * ‖k‖ * ‖v‖ ^ 2 * Real.exp (-2 * k.im * R)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * k.im < 0))).const_mul (2 * ‖k‖ * ‖v‖ ^ 2)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd h0
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mpr hdecay_R
    have h2 := tendsto_zero_iff_norm_tendsto_zero.mpr hdecay_L
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    exact hsub.congr' (by
      filter_upwards [eventually_ge_atTop P.a] with R hR
      rw [(hpair R hR).1, (hpair R hR).2])
  -- The integral over `[-a-1, -a]` is strictly positive since `‖u(-a)‖ > 0`!
  have hu_cont : Continuous (fun t => ‖u t‖ ^ 2) := by
    have hpi : Continuous (fun t => WithLp.ofLp (u t)) := continuous_pi fun i => by
      have hi : (fun t => u t i) = fun t => ∑ j : Fin m, solM P k t i j * v j := by
        ext t; simp [u, Matrix.mulVec, dotProduct]
      rw [hi]
      exact continuous_sum' Finset.univ (fun j t => solM P k t i j * v j) fun j _ =>
        ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const)).mul continuous_const
    exact (((WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toContinuousLinearMap.continuous.comp hpi).norm).pow 2
  have hI_pos : 0 < ∫ t in (-P.a - 1)..(-P.a), ‖u t‖ ^ 2 := by
    have hmono : ∀ t ∈ Set.Icc (-P.a - 1) (-P.a),
        Real.exp (2 * k.im * (-P.a - 1)) * ‖v‖ ^ 2 ≤ ‖u t‖ ^ 2 := fun t ht => by
      have hL := (solM_eq_left P k ht.2).1
      have huL : u t = Complex.exp (-(Complex.I * k * (t : ℝ))) • v := by
        ext i; simp [u, hL]
      have hexp : ‖Complex.exp (-(Complex.I * k * (t : ℝ)))‖ = Real.exp (k.im * t) := by
        rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
      rw [huL, norm_smul, hexp, mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      push_cast; nlinarith [ht.1]
    calc 0 < Real.exp (2 * k.im * (-P.a - 1)) * ‖v‖ ^ 2 := by positivity [norm_pos_iff.mpr hv_ne]
      _ = ∫ _t in (-P.a - 1)..(-P.a), Real.exp (2 * k.im * (-P.a - 1)) * ‖v‖ ^ 2 := by
          simp [intervalIntegral.integral_const]
      _ ≤ ∫ t in (-P.a - 1)..(-P.a), ‖u t‖ ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hu_cont.intervalIntegrable _ _) hmono
  have hlim_pos : ∀ R : ℝ, P.a + 1 ≤ R →
      ‖((starRingEnd ℂ k) ^ 2 - k ^ 2)‖ * (∫ t in (-P.a - 1)..(-P.a), ‖u t‖ ^ 2) ≤
      ‖inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) R) v) -
        inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P k) (solM' P k) (solM P k) (solM' P k) (-R)) v)‖ := by
    intro R hR
    rw [hW_sub R (by linarith), norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcongr : ∫ t in (-R)..R, ((‖u t‖ ^ 2 : ℝ) : ℂ) = ((∫ t in (-R)..R, ‖u t‖ ^ 2 : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hcongr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (intervalIntegral.integral_nonneg (by linarith [P.a_pos]) fun _ _ => sq_nonneg _)]
    rw [intervalIntegral.integral_of_le (by linarith : -P.a - 1 ≤ -P.a),
      intervalIntegral.integral_of_le (by linarith [P.a_pos] : -R ≤ R)]
    exact setIntegral_mono_set (hu_cont.integrableOn_Ioc) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, P.a_pos]⟩)
  have hsq_eq : (starRingEnd ℂ k) ^ 2 - k ^ 2 = 0 := by
    have hle : ‖(starRingEnd ℂ k) ^ 2 - k ^ 2‖ * (∫ t in (-P.a - 1)..(-P.a), ‖u t‖ ^ 2) ≤ 0 :=
      ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mp hbd_decay)
        (eventually_atTop.mpr ⟨P.a + 1, hlim_pos⟩)
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  have him_eq : ((starRingEnd ℂ k) ^ 2 - k ^ 2).im = -4 * k.re * k.im := by
    simp [sq, Complex.mul_im]; ring
  rw [hsq_eq, Complex.zero_im] at him_eq
  nlinarith

/-! ### Boundary extension at `0`, finite zeros, crossing form, order, and maximum modulus -/

/-- Entirety of `k ↦ det(k A(k))`. -/
theorem differentiable_det_rightCoeffKA {m : ℕ} (P : MatrixPotential m) :
    Differentiable ℂ (fun k : ℂ => (rightCoeffKA P k).det) := by
  have heq : (fun k : ℂ => (rightCoeffKA P k).det) = fun k =>
      ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, rightCoeffKA P k (σ i) i := by
    ext k; exact Matrix.det_apply _
  rw [heq]
  refine Differentiable.fun_sum fun σ _ => ?_
  rw [show (fun k : ℂ => Equiv.Perm.sign σ • ∏ i : Fin m, rightCoeffKA P k (σ i) i) =
      fun k => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, rightCoeffKA P k (σ i) i by
    ext k; simp [Units.smul_def, zsmul_eq_mul]]
  have hprod_diff : ∀ s : Finset (Fin m),
      Differentiable ℂ (fun k : ℂ => ∏ i ∈ s, rightCoeffKA P k (σ i) i) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using differentiable_const (1 : ℂ)
    | insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (differentiable_rightCoeffKA P (σ a) a).mul ih
  exact (hprod_diff Finset.univ).const_mul _

/-- Holomorphy of `k ↦ det(A(k))` away from `0`. -/
theorem differentiableAt_det_rightCoeffA {m : ℕ} (P : MatrixPotential m) {k : ℂ} (hk : k ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => (rightCoeffA P z).det) k := by
  have hrel : (fun z : ℂ => (rightCoeffA P z).det) =ᶠ[𝓝 k]
      fun z => (z ^ m)⁻¹ * (rightCoeffKA P z).det := by
    filter_upwards [isOpen_ne.mem_nhds hk] with z hz
    rw [rightCoeffKA_eq_smul P hz, Matrix.det_smul, Fintype.card_fin]
    field_simp [pow_ne_zero m hz]
  exact (((differentiable_pow m k).inv (pow_ne_zero m hk)).mul
    (differentiable_det_rightCoeffKA P k)).congr_of_eventuallyEq hrel

/-- Lemma `lem:boundary` (extension across `0`): `1 / det A(k)` extends holomorphically across
`0` with modulus at most `1` at `0`. -/
theorem det_rightCoeffA_inv_extends_at_zero {m : ℕ} (P : MatrixPotential m) :
    ∃ (r : ℝ) (G : ℂ → ℂ), 0 < r ∧ DifferentiableOn ℂ G (Metric.ball 0 r) ∧
      (∀ k ∈ Metric.ball (0 : ℂ) r, k ≠ 0 → G k = (rightCoeffA P k).det⁻¹) ∧ ‖G 0‖ ≤ 1 := by
  let E : ℂ → ℂ := fun k => (rightCoeffKA P k).det
  have hE_diff : Differentiable ℂ E := differentiable_det_rightCoeffKA P
  have hE_an : AnalyticOnNhd ℂ E Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hE_diff.differentiableOn
  -- `E` is not identically zero by `det_rightCoeffA_asymptotic`.
  obtain ⟨C, hC_nn, hC⟩ := det_rightCoeffA_asymptotic P
  have hE_ne0 : ∃ k : ℂ, E k ≠ 0 := by
    set R : ℝ := max (1 : ℝ) (max (2 * (‖P.traceIntegral‖ + 1)) (Real.sqrt (4 * C + 1)))
    let k : ℂ := Complex.I * (R : ℂ)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hknorm : ‖k‖ = R := by simp [k, abs_of_pos (by linarith : 0 < R)]
    have hkim : 0 ≤ k.im := by simp [k]; linarith
    have hk_ne : k ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have herr := hC k hkim (by linarith)
    have hterm1 : ‖P.traceIntegral / (2 * Complex.I * k)‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hknorm]
      have hR2 : 2 * (‖P.traceIntegral‖ + 1) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      have : ‖P.traceIntegral‖ ≤ (1 / 4) * (2 * R) := by linarith
      exact (div_le_iff₀ (by positivity)).mpr this
    have hterm2 : C / ‖k‖ ^ 2 ≤ 1 / 4 := by
      rw [hknorm]
      have hR3 : 4 * C + 1 ≤ R ^ 2 := by
        have hle : Real.sqrt (4 * C + 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
        calc 4 * C + 1 = (Real.sqrt (4 * C + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hD_ge : 1 / 2 ≤ ‖(rightCoeffA P k).det‖ := by
      have htri : 1 - ‖P.traceIntegral / (2 * Complex.I * k)‖ -
          ‖(rightCoeffA P k).det - (1 - P.traceIntegral / (2 * Complex.I * k))‖ ≤
          ‖(rightCoeffA P k).det‖ := by
        have h1 : ‖(1 : ℂ) - P.traceIntegral / (2 * Complex.I * k)‖ ≤
            ‖(rightCoeffA P k).det‖ +
            ‖(rightCoeffA P k).det - (1 - P.traceIntegral / (2 * Complex.I * k))‖ := by
          have := norm_sub_le (rightCoeffA P k).det ((rightCoeffA P k).det - (1 - P.traceIntegral / (2 * Complex.I * k)))
          simpa using this
        have h2 : 1 - ‖P.traceIntegral / (2 * Complex.I * k)‖ ≤
            ‖(1 : ℂ) - P.traceIntegral / (2 * Complex.I * k)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (P.traceIntegral / (2 * Complex.I * k))
          simpa using this
        linarith
      linarith
    have hD_ne : (rightCoeffA P k).det ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    refine ⟨k, ?_⟩
    rw [show E k = k ^ m * (rightCoeffA P k).det by
      dsimp [E]; rw [rightCoeffKA_eq_smul P hk_ne, Matrix.det_smul, Fintype.card_fin]]
    exact mul_ne_zero (pow_ne_zero m hk_ne) hD_ne
  have hnot_loc0 : ¬ ∀ᶠ k in 𝓝 (0 : ℂ), E k = 0 := fun h0 => by
    obtain ⟨k, hk⟩ := hE_ne0
    exact hk (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hE_an isPreconnected_univ
      (Set.mem_univ 0) h0 (Set.mem_univ k))
  obtain ⟨s, H, hH_an, hH0_ne, hE_fac⟩ :=
    (hE_an 0 (Set.mem_univ 0)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_loc0
  -- Choose `r > 0` where `H k ≠ 0`, `H` is analytic, and `E k = k^s * H k`.
  have hev : ∀ᶠ k in 𝓝 (0 : ℂ),
      AnalyticAt ℂ H k ∧ H k ≠ 0 ∧ E k = k ^ s * H k := by
    have h1 : ∀ᶠ k in 𝓝 (0 : ℂ), AnalyticAt ℂ H k := hH_an.eventually_analyticAt
    have h2 : ∀ᶠ k in 𝓝 (0 : ℂ), H k ≠ 0 := hH_an.continuousAt.eventually_ne hH0_ne
    filter_upwards [h1, h2, hE_fac] with k hk1 hk2 hk3
    exact ⟨hk1, hk2, by simpa [smul_eq_mul] using hk3⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  -- On the punctured real axis, `|D(t)| ≥ 1` forces `s ≤ m`.
  have hs_le_m : s ≤ m := by
    by_contra hgt; push Not at hgt
    have htend : Tendsto (fun t : ℝ => |t| ^ (s - m) * ‖H t‖) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => |t| ^ (s - m)) (𝓝[>] 0) (𝓝 0) := by
        have hpos : 0 < s - m := by omega
        have := (tendsto_id.abs.pow (s - m) : Tendsto (fun t : ℝ => |t| ^ (s - m)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (s - m))))
        simp only [abs_zero, zero_pow hpos.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ => ‖H t‖) (𝓝[>] 0) (𝓝 ‖H 0‖) := by
        have hct : ContinuousAt (fun t : ℝ => ‖H t‖) 0 :=
          ContinuousAt.comp (g := fun z : ℂ => ‖H z‖) (f := Complex.ofReal)
            (by simpa using hH_an.continuousAt.norm) Complex.continuous_ofReal.continuousAt
        exact hct.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.mul h2
    have hge1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |t| ^ (s - m) * ‖H t‖ := by
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ⟨ht0, htr⟩
      have hmem : dist (t : ℂ) 0 < r := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact htr
      have hfac := (hr_ball hmem).2.2
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hD_eq : (rightCoeffA P t).det = (t : ℂ) ^ (s - m) * H t := by
        have hE_eq : (t : ℂ) ^ m * (rightCoeffA P t).det = (t : ℂ) ^ s * H t := by
          rw [← hfac]; dsimp [E]; rw [rightCoeffKA_eq_smul P htC, Matrix.det_smul, Fintype.card_fin]
        have hsplit : (t : ℂ) ^ s = (t : ℂ) ^ m * (t : ℂ) ^ (s - m) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [hsplit, mul_assoc] at hE_eq
        exact mul_left_cancel₀ (pow_ne_zero m htC) hE_eq
      have h1 := norm_det_rightCoeffA_ge_one P ht0.ne'
      rw [hD_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    have := ge_of_tendsto htend hge1
    linarith
  let G : ℂ → ℂ := fun k => k ^ (m - s) / H k
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 r) := fun k hk => by
    have hmem := hr_ball (by simpa [Metric.mem_ball] using hk)
    exact ((differentiable_pow (m - s) k).div hmem.1.differentiableAt hmem.2.1).differentiableWithinAt
  have hG_eq : ∀ k ∈ Metric.ball (0 : ℂ) r, k ≠ 0 → G k = (rightCoeffA P k).det⁻¹ := by
    intro k hk hkne
    have hmem := hr_ball (by simpa [Metric.mem_ball] using hk)
    have hE_eq : k ^ m * (rightCoeffA P k).det = k ^ s * H k := by
      rw [← hmem.2.2]; dsimp [E]; rw [rightCoeffKA_eq_smul P hkne, Matrix.det_smul, Fintype.card_fin]
    have hsplit : k ^ m = k ^ s * k ^ (m - s) := by rw [← pow_add, Nat.add_sub_of_le hs_le_m]
    rw [hsplit, mul_assoc] at hE_eq
    have hmul : k ^ (m - s) * (rightCoeffA P k).det = H k := mul_left_cancel₀ (pow_ne_zero s hkne) hE_eq
    dsimp [G]
    have hD_ne : (rightCoeffA P k).det ≠ 0 := fun hd => hmem.2.1 (by rw [← hmul, hd, mul_zero])
    exact (div_eq_iff hmem.2.1).mpr (by rw [← hmul]; field_simp [hD_ne])
  have hG0_le : ‖G 0‖ ≤ 1 := by
    have hlim : Tendsto (fun t : ℝ => ‖G t‖) (𝓝[>] 0) (𝓝 ‖G 0‖) := by
      have hct : ContinuousAt (fun t : ℝ => ‖G t‖) 0 :=
        ContinuousAt.comp (g := fun z : ℂ => ‖G z‖) (f := Complex.ofReal)
          (by simpa using (hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).continuousAt.norm)
          Complex.continuous_ofReal.continuousAt
      exact hct.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ⟨ht0, htr⟩
    have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact htr
    rw [hG_eq t hmem (Complex.ofReal_ne_zero.mpr ht0.ne'), norm_inv]
    exact inv_le_one_of_one_le₀ (norm_det_rightCoeffA_ge_one P ht0.ne')
  exact ⟨r, G, hr_pos, hG_diff, hG_eq, hG0_le⟩

/-- Lemma `lem:zeros` (finiteness): `{κ > 0 : det A(iκ) = 0}` is finite. -/
theorem finite_upper_zeros {m : ℕ} (P : MatrixPotential m) :
    {κ : ℝ | 0 < κ ∧ (rightCoeffA P (Complex.I * κ)).det = 0}.Finite := by
  let E : ℂ → ℂ := fun k => (rightCoeffKA P k).det
  have hE_diff : Differentiable ℂ E := differentiable_det_rightCoeffKA P
  have hE_an : AnalyticOnNhd ℂ E Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hE_diff.differentiableOn
  obtain ⟨C, hC_nn, hC⟩ := det_rightCoeffA_asymptotic P
  set R : ℝ := max (1 : ℝ) (max (2 * (‖P.traceIntegral‖ + 1)) (Real.sqrt (4 * C + 1)))
  have hbdd : ∀ κ : ℝ, 0 < κ → (rightCoeffA P (Complex.I * κ)).det = 0 → κ ≤ R := by
    intro κ hκ hd
    by_contra hgt; push Not at hgt
    have hR1 : 1 ≤ R := le_max_left _ _
    have hknorm : ‖Complex.I * (κ : ℂ)‖ = κ := by simp [abs_of_pos hκ]
    have hkim : 0 ≤ (Complex.I * (κ : ℂ)).im := by simp; linarith
    have herr := hC (Complex.I * κ) hkim (by linarith)
    have hterm1 : ‖P.traceIntegral / (2 * Complex.I * (Complex.I * κ))‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hknorm]
      have hR2 : 2 * (‖P.traceIntegral‖ + 1) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hterm2 : C / ‖Complex.I * (κ : ℂ)‖ ^ 2 ≤ 1 / 4 := by
      rw [hknorm]
      have hR3 : 4 * C + 1 ≤ κ ^ 2 :=
        ((Real.sq_sqrt (by positivity)).symm.le.trans
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 2)).trans
          (pow_le_pow_left₀ (by linarith) hgt.le 2)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [hd, zero_sub, norm_neg] at herr
    have h2 : 1 - ‖P.traceIntegral / (2 * Complex.I * (Complex.I * κ))‖ ≤
        ‖(1 : ℂ) - P.traceIntegral / (2 * Complex.I * (Complex.I * κ))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (P.traceIntegral / (2 * Complex.I * (Complex.I * κ)))
      simpa using this
    linarith
  have hE_ne0 : ∃ k : ℂ, E k ≠ 0 := by
    let k : ℂ := Complex.I * (R : ℂ)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hknorm : ‖k‖ = R := by simp [k, abs_of_pos (by linarith : 0 < R)]
    have hkim : 0 ≤ k.im := by simp [k]; linarith
    have hk_ne : k ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have herr := hC k hkim (by linarith)
    have hterm1 : ‖P.traceIntegral / (2 * Complex.I * k)‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hknorm]
      have hR2 : 2 * (‖P.traceIntegral‖ + 1) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hterm2 : C / ‖k‖ ^ 2 ≤ 1 / 4 := by
      rw [hknorm]
      have hR3 : 4 * C + 1 ≤ R ^ 2 := by
        have hle : Real.sqrt (4 * C + 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
        calc 4 * C + 1 = (Real.sqrt (4 * C + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hD_ne : (rightCoeffA P k).det ≠ 0 := by
      intro hd; rw [hd, zero_sub, norm_neg] at herr
      have h2 : 1 - ‖P.traceIntegral / (2 * Complex.I * k)‖ ≤
          ‖(1 : ℂ) - P.traceIntegral / (2 * Complex.I * k)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (P.traceIntegral / (2 * Complex.I * k))
        simpa using this
      linarith
    exact ⟨k, by rw [show E k = k ^ m * (rightCoeffA P k).det by
      dsimp [E]; rw [rightCoeffKA_eq_smul P hk_ne, Matrix.det_smul, Fintype.card_fin]]; exact mul_ne_zero (pow_ne_zero m hk_ne) hD_ne⟩
  -- Every point `κ ∈ [0, R]` has an open neighborhood containing at most one zero of `E(i·)`.
  have hloc_fin : ∀ κ ∈ Set.Icc (0 : ℝ) R, ∃ ε > 0,
      ∀ α ∈ Metric.ball κ ε, α ≠ κ → E (Complex.I * α) ≠ 0 := by
    intro κ _
    have hnot0 : ¬ ∀ᶠ k in 𝓝 (Complex.I * (κ : ℂ)), E k = 0 := fun h0 => by
      obtain ⟨k, hk⟩ := hE_ne0
      exact hk (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hE_an isPreconnected_univ
        (Set.mem_univ _) h0 (Set.mem_univ k))
    obtain ⟨s, H, hH_an, hH0_ne, hE_fac⟩ :=
      (hE_an _ (Set.mem_univ _)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot0
    have hev : ∀ᶠ k in 𝓝 (Complex.I * (κ : ℂ)), H k ≠ 0 ∧ E k = (k - Complex.I * κ) ^ s * H k := by
      filter_upwards [hH_an.continuousAt.eventually_ne hH0_ne, hE_fac] with k hk1 hk2
      exact ⟨hk1, by simpa [smul_eq_mul] using hk2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε, hε, fun α hα hne => ?_⟩
    have hmem : dist (Complex.I * (α : ℂ)) (Complex.I * (κ : ℂ)) < ε := by
      rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
        show (α : ℂ) - κ = ((α - κ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
      simpa [Metric.mem_ball, Real.dist_eq] using hα
    have ⟨hHne, hfac⟩ := hball hmem
    rw [hfac]
    have hsub_ne : Complex.I * (α : ℂ) - Complex.I * (κ : ℂ) ≠ 0 := by
      rw [← mul_sub]; exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
    exact mul_ne_zero (pow_ne_zero s hsub_ne) hHne
  choose ε hε_pos hε_iso using fun κ : Set.Icc (0 : ℝ) R => hloc_fin κ.1 κ.2
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover (fun κ : Set.Icc (0 : ℝ) R => Metric.ball κ.1 (ε κ))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε_pos ⟨x, hx⟩)⟩)
  refine (S.finite_toSet.image Subtype.val).subset fun κ ⟨hκ, hd⟩ => ?_
  have hmem : κ ∈ Set.Icc (0 : ℝ) R := ⟨hκ.le, hbdd κ hκ hd⟩
  obtain ⟨c, hcS, hball⟩ := Set.mem_iUnion₂.mp (hS hmem)
  refine ⟨c, hcS, ?_⟩
  by_contra hne
  have hE0 : E (Complex.I * κ) = 0 := by
    have hk_ne : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
    dsimp [E]; rw [rightCoeffKA_eq_smul P hk_ne, Matrix.det_smul, Fintype.card_fin, hd, mul_zero]
  exact hε_iso c κ hball (Ne.symm hne) hE0

/-- Helper: vector uniqueness from zero value and derivative at one point (Lemma `lem:ode`). -/
lemma eq_zero_of_vec_init_zero {m : ℕ} (P : MatrixPotential m) {k : ℂ}
    {v : Vec m} {z : ℝ}
    (hMz : Matrix.toEuclideanLin (solM P k z) v = 0)
    (hM'z : Matrix.toEuclideanLin (solM' P k z) v = 0) :
    v = 0 := by
  by_cases hm : m = 0
  · subst hm; ext i; exact Fin.elim0 i
  let c0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hsol := isIntegralMatSol_solM P k
  let N : ℝ → Mat m := fun t => Matrix.of fun i _ => (Matrix.toEuclideanLin (solM P k t) v) i
  let N' : ℝ → Mat m := fun t => Matrix.of fun i _ => (Matrix.toEuclideanLin (solM' P k t) v) i
  have hN_sol : IsIntegralMatSol P k N N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro t i _
      have hi : (fun s => N s i c0) = fun s => ∑ j : Fin m, solM P k s i j * v j := by
        ext s; simp [N, Matrix.mulVec, dotProduct]
      have h' : N' t i c0 = ∑ j : Fin m, solM' P k t i j * v j := by
        simp [N', Matrix.mulVec, dotProduct]
      change HasDerivAt (fun s => ∑ j : Fin m, solM P k s i j * v j)
        (∑ j : Fin m, solM' P k t i j * v j) t
      exact HasDerivAt.fun_sum fun j _ => (hsol.deriv_eq t i j).mul_const (v j)
    · intro i _
      change Continuous (fun t => ∑ j : Fin m, solM' P k t i j * v j)
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) continuous_const fun a s ha ih => ?_
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_solM' P i a).comp (continuous_id.prodMk continuous_const)).mul continuous_const).add ih
    · intro x y i _
      change (∑ j : Fin m, solM' P k x i j * v j) - (∑ j : Fin m, solM' P k y i j * v j) =
        ∫ t in y..x, ∑ s : Fin m, (P.U t - k ^ 2 • (1 : Mat m)) i s * (∑ j : Fin m, solM P k t s j * v j)
      rw [← Finset.sum_sub_distrib]
      have hL : ∑ j : Fin m, (solM' P k x i j * v j - solM' P k y i j * v j) =
          ∑ j : Fin m, (∫ t in y..x, ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) i j * v j) :=
        Finset.sum_congr rfl fun j _ => by
          rw [← sub_mul, hsol.integral_eq x y i j, intervalIntegral.integral_mul_const]
      rw [hL]
      have hint_j : ∀ j : Fin m, IntervalIntegrable
          (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) i j * v j) volume y x := fun j => by
        have hm_cont : ∀ s, Continuous (fun t => solM P k t s j) := fun s =>
          (continuous_solM P s j).comp (continuous_id.prodMk continuous_const)
        have h1 : IntervalIntegrable (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) i j) volume y x := by
          simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          classical
          refine Finset.induction_on (Finset.univ : Finset (Fin m)) intervalIntegrable_const fun a s ha ih => ?_
          simp_rw [Finset.sum_insert ha]
          exact ((((P.entry_integrable i a).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
            (hm_cont a).continuousOn).congr fun _ _ => mul_comm _ _).add ih
        exact h1.mul_const (v j)
      have hsum_int : ∀ (S : Finset (Fin m)),
          ∑ j ∈ S, ∫ t in y..x, ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) i j * v j =
          ∫ t in y..x, ∑ j ∈ S, ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) i j * v j := fun S => by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hrest : IntervalIntegrable (fun t => ∑ j ∈ s,
              ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) i j * v j) volume y x := by
            clear ih ha a
            induction s using Finset.induction_on with
            | empty => simp
            | insert b r hb ihr => simp_rw [Finset.sum_insert hb]; exact (hint_j b).add ihr
          simp_rw [Finset.sum_insert ha]; rw [intervalIntegral.integral_add (hint_j a) hrest, ih]
      rw [hsum_int Finset.univ]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  have hNz : N z = 0 := by ext i _; exact congr_fun (congr_arg WithLp.ofLp hMz) i
  have hN'z : N' z = 0 := by ext i _; exact congr_fun (congr_arg WithLp.ofLp hM'z) i
  have h_left : N (-P.a) = 0 := (hN_sol.eq_zero_of_init_zero P hNz hN'z (-P.a)).1
  have hL := (solM_eq_left P k (le_rfl : -P.a ≤ -P.a)).1
  ext i
  have hi := congr_fun (congr_fun h_left i) c0
  simp only [N, Matrix.of_apply, Matrix.zero_apply] at hi
  change ((solM P k (-P.a)).mulVec v) i = 0 at hi
  rw [hL, Matrix.smul_mulVec, Matrix.one_mulVec] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Complex.exp_ne_zero _)

/-- Lemma `lem:complement`: for `κ > 0` with `A = A(iκ)`, `B = B(iκ)`, `H = ker A`,
`B` maps `H` bijectively onto `(ran A)⊥`. -/
theorem complement_bijective {m : ℕ} (P : MatrixPotential m) {κ : ℝ} (hκ : 0 < κ) :
    let A := Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ))
    let B := Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ))
    let H := LinearMap.ker A
    (∀ v ∈ H, B v ∈ (LinearMap.range A)ᗮ) ∧
    (∀ v ∈ H, B v = 0 → v = 0) ∧
    (∀ y ∈ (LinearMap.range A)ᗮ, ∃ v ∈ H, B v = y) := by
  intro A B H
  have hk_ne : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
  have hIκ : Complex.I * (Complex.I * (κ : ℂ)) = -(κ : ℂ) := by
    have := Complex.I_sq; linear_combination (κ : ℂ) * this
  have hsol := isIntegralMatSol_solM P (Complex.I * κ)
  have hW_const : matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
      (solM P (Complex.I * κ)) (solM' P (Complex.I * κ)) P.a =
      matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
      (solM P (Complex.I * κ)) (solM' P (Complex.I * κ)) (-P.a) := by
    ext i j
    have h := matWronskian_sub P hsol hsol P.a (-P.a) i j
    have h0 : (starRingEnd ℂ (Complex.I * (κ : ℂ))) ^ 2 - (Complex.I * (κ : ℂ)) ^ 2 = 0 := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [h0, zero_mul] at h; exact sub_eq_zero.mp h
  have horth : ∀ v ∈ H, B v ∈ (LinearMap.range A)ᗮ := by
    intro v hv y hy
    obtain ⟨c, rfl⟩ := hy
    -- Evaluate `⟪v, W(x) c⟫ = ⟪u_v(x), u_c'(x)⟫ - ⟪u_v'(x), u_c(x)⟫` at `x = -P.a` and `x = P.a`.
    have hid : ∀ x, inner ℂ v (Matrix.toEuclideanLin
        (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * κ)) (solM' P (Complex.I * κ)) x) c) =
        inner ℂ (Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v)
          (Matrix.toEuclideanLin (solM' P (Complex.I * κ) x) c) -
        inner ℂ (Matrix.toEuclideanLin (solM' P (Complex.I * κ) x) v)
          (Matrix.toEuclideanLin (solM P (Complex.I * κ) x) c) := fun x => by
      rw [matWronskian, inner_sub_mat_eq, inner_conjTranspose_mul_eq, inner_conjTranspose_mul_eq]
    have hL_zero : inner ℂ v (Matrix.toEuclideanLin
        (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * κ)) (solM' P (Complex.I * κ)) (-P.a)) c) = 0 := by
      rw [hid (-P.a)]
      have hL := solM_eq_left P (Complex.I * κ) (le_rfl : -P.a ≤ -P.a)
      have he : Complex.exp (-(Complex.I * (Complex.I * (κ : ℂ)) * ((-P.a : ℝ) : ℂ))) =
          (Real.exp (-κ * P.a) : ℂ) := by
        rw [show -(Complex.I * (Complex.I * (κ : ℂ)) * ((-P.a : ℝ) : ℂ)) = ((-κ * P.a : ℝ) : ℂ) by
          push_cast; linear_combination (P.a : ℂ) * hIκ, Complex.ofReal_exp]
      have hnegIκ : -(Complex.I * (Complex.I * (κ : ℂ))) = (κ : ℂ) := by linear_combination -hIκ
      have hv1 : Matrix.toEuclideanLin (solM P (Complex.I * κ) (-P.a)) v = (Real.exp (-κ * P.a) : ℂ) • v := by
        ext i; change ((solM P (Complex.I * κ) (-P.a)).mulVec v.ofLp) i = _
        rw [hL.1, Matrix.smul_mulVec, Matrix.one_mulVec, he]; rfl
      have hv2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) (-P.a)) v =
          ((κ : ℂ) * (Real.exp (-κ * P.a) : ℂ)) • v := by
        ext i; change ((solM' P (Complex.I * κ) (-P.a)).mulVec v.ofLp) i = _
        rw [hL.2, Matrix.smul_mulVec, Matrix.one_mulVec, hnegIκ, he]; rfl
      have hc1 : Matrix.toEuclideanLin (solM P (Complex.I * κ) (-P.a)) c = (Real.exp (-κ * P.a) : ℂ) • c := by
        ext i; change ((solM P (Complex.I * κ) (-P.a)).mulVec c.ofLp) i = _
        rw [hL.1, Matrix.smul_mulVec, Matrix.one_mulVec, he]; rfl
      have hc2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) (-P.a)) c =
          ((κ : ℂ) * (Real.exp (-κ * P.a) : ℂ)) • c := by
        ext i; change ((solM' P (Complex.I * κ) (-P.a)).mulVec c.ofLp) i = _
        rw [hL.2, Matrix.smul_mulVec, Matrix.one_mulVec, hnegIκ, he]; rfl
      rw [hv1, hv2, hc1, hc2, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [map_mul, Complex.conj_ofReal]; ring
    have hR_eq : inner ℂ v (Matrix.toEuclideanLin
        (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * κ)) (solM' P (Complex.I * κ)) P.a) c) =
        (2 * (κ : ℂ)) * inner ℂ (B v) (A c) := by
      rw [hid P.a]
      have hR := solM_eq_right P hk_ne (le_rfl : P.a ≤ P.a)
      have he1 : Complex.exp (-(Complex.I * (Complex.I * (κ : ℂ)) * (P.a : ℂ))) =
          (Real.exp (κ * P.a) : ℂ) := by
        rw [show -(Complex.I * (Complex.I * (κ : ℂ)) * (P.a : ℂ)) = ((κ * P.a : ℝ) : ℂ) by
          push_cast; linear_combination -(P.a : ℂ) * hIκ, Complex.ofReal_exp]
      have he2 : Complex.exp (Complex.I * (Complex.I * (κ : ℂ)) * (P.a : ℂ)) =
          (Real.exp (-κ * P.a) : ℂ) := by
        rw [show Complex.I * (Complex.I * (κ : ℂ)) * (P.a : ℂ) = ((-κ * P.a : ℝ) : ℂ) by
          push_cast; linear_combination (P.a : ℂ) * hIκ, Complex.ofReal_exp]
      have hnegIκ : -(Complex.I * (Complex.I * (κ : ℂ))) = (κ : ℂ) := by linear_combination -hIκ
      have hv_pair := (isLineTrial_of_ker P hκ hv).2.2.2 P.a le_rfl
      have hc1 : Matrix.toEuclideanLin (solM P (Complex.I * κ) P.a) c =
          (Real.exp (κ * P.a) : ℂ) • A c + (Real.exp (-κ * P.a) : ℂ) • B c := by
        ext i; change ((solM P (Complex.I * κ) P.a).mulVec c) i = _
        rw [hR.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, he1, he2]; rfl
      have hc2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) P.a) c =
          ((κ : ℂ) * (Real.exp (κ * P.a) : ℂ)) • A c +
          (-(κ : ℂ) * (Real.exp (-κ * P.a) : ℂ)) • B c := by
        ext i; change ((solM' P (Complex.I * κ) P.a).mulVec c) i = _
        rw [hR.2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, he1, he2, hnegIκ, hIκ]; rfl
      have hvp1 : Matrix.toEuclideanLin (solM P (Complex.I * κ) P.a) v =
          (Real.exp (-κ * P.a) : ℂ) • Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v := hv_pair.1
      have hvp2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) P.a) v =
          ((-κ * Real.exp (-κ * P.a) : ℝ) : ℂ) • Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v := hv_pair.2
      rw [hvp1, hvp2, hc1, hc2, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal]
      have hexp1 : (Real.exp (-κ * P.a) : ℂ) * (Real.exp (κ * P.a) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      linear_combination (2 * (κ : ℂ) * inner ℂ (B v) (A c)) * hexp1
    have h0 : (2 * (κ : ℂ)) * inner ℂ (B v) (A c) = 0 := by
      rw [← hR_eq, hW_const, hL_zero]
    have h2κ : (2 * (κ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
    exact (inner_eq_zero_symm.mp (mul_eq_zero.mp h0 |>.resolve_left h2κ))
  have hinj : ∀ v ∈ H, B v = 0 → v = 0 := by
    intro v hv hBv
    have hr := (isLineTrial_of_ker P hκ hv).2.2.2 P.a le_rfl
    have h1 : Matrix.toEuclideanLin (solM P (Complex.I * κ) P.a) v = 0 := by
      have hr1 : Matrix.toEuclideanLin (solM P (Complex.I * κ) P.a) v =
          (Real.exp (-κ * P.a) : ℂ) • B v := hr.1
      rw [hr1, hBv, smul_zero]
    have h2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) P.a) v = 0 := by
      have hr2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) P.a) v =
          ((-κ * Real.exp (-κ * P.a) : ℝ) : ℂ) • B v := hr.2
      rw [hr2, hBv, smul_zero]
    exact eq_zero_of_vec_init_zero P h1 h2
  refine ⟨horth, hinj, ?_⟩
  -- Bijectivity by equal finite dimensions: `finrank H = finrank (ran A)⊥`.
  let f : H →ₗ[ℂ] (LinearMap.range A)ᗮ :=
    { toFun := fun ⟨v, hv⟩ => ⟨B v, horth v hv⟩
      map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ => Subtype.ext (map_add B v₁ v₂)
      map_smul' := fun c ⟨v, _⟩ => Subtype.ext (map_smul B c v) }
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun ⟨v, hv⟩ h0 =>
    Subtype.ext (hinj v hv (congr_arg Subtype.val h0))
  have hdim_eq : Module.finrank ℂ H = Module.finrank ℂ (LinearMap.range A)ᗮ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range A)
    have hker : Module.finrank ℂ H = Module.finrank ℂ (LinearMap.ker A) := rfl
    omega
  have hf_surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hf_inj
  intro y hy
  obtain ⟨⟨v, hv⟩, heq⟩ := hf_surj ⟨y, hy⟩
  exact ⟨v, hv, congr_arg Subtype.val heq⟩

private lemma tendsto_intervalIntegral_of_joint_continuous {F : ℝ → ℝ → ℂ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) {a b κ : ℝ} (hab : a ≤ b) :
    Tendsto (fun α : ℝ => ∫ t in a..b, F α t) (𝓝[≠] κ) (𝓝 (∫ t in a..b, F κ t)) := by
  have hrew : (fun α : ℝ => ∫ t in a..b, F α t) = fun α => ∫ t in Set.Ioc a b, F α t := by
    funext α; exact intervalIntegral.integral_of_le hab
  rw [hrew, intervalIntegral.integral_of_le hab]
  have hK_cpt : IsCompact (Set.Icc (κ - 1) (κ + 1) ×ˢ Set.Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨p0, _, hp0⟩ := hK_cpt.exists_isMaxOn
    ⟨(κ, a), ⟨by linarith, by linarith⟩, ⟨le_rfl, hab⟩⟩
    hF.norm.continuousOn
  let M0 : ℝ := ‖F p0.1 p0.2‖
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M0) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun α =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by linarith : κ - 1 < κ) (by linarith : κ < κ + 1))] with α hα
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact isMaxOn_iff.mp hp0 (α, t) ⟨hα, ⟨ht.1.le, ht.2⟩⟩
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · filter_upwards with t
    exact (hF.tendsto (κ, t)).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)

/-- Lemma `lem:crossing`: for `κ > 0` and `v, w ∈ ker A(iκ)`,
`⟪B(iκ) v, Ȧ w⟫ = ∫_ℝ ⟪u_v(x), u_w(x)⟫ dx` where `Ȧ = d/dα A(iα)|_{α=κ}`. -/
theorem crossing_form {m : ℕ} (P : MatrixPotential m) {κ : ℝ} (hκ : 0 < κ)
    {v w : Vec m}
    (hv : Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) v = 0)
    (hw : Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) w = 0) :
    let Adot : Mat m := Matrix.of fun i j => deriv (fun α : ℝ => rightCoeffA P (Complex.I * α) i j) κ
    inner ℂ (Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v)
      (Matrix.toEuclideanLin Adot w) =
      lineInner (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v)
                (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) w) := by
  intro Adot
  let A_fn (α : ℝ) : Mat m := rightCoeffA P (Complex.I * α)
  let B_fn (α : ℝ) : Mat m := rightCoeffB P (Complex.I * α)
  let u_v (x : ℝ) : Vec m := Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v
  let u_w (x : ℝ) : Vec m := Matrix.toEuclideanLin (solM P (Complex.I * κ) x) w
  have hA_diff : ∀ i j, DifferentiableAt ℝ (fun α : ℝ => A_fn α i j) κ := by
    intro i j
    have h1 : DifferentiableAt ℂ (fun k : ℂ => rightCoeffA P k i j) (Complex.I * κ) := by
      have hk_ne : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
      have hrel : (fun k : ℂ => rightCoeffA P k i j) =ᶠ[𝓝 (Complex.I * κ)]
          fun k => k⁻¹ * rightCoeffKA P k i j := by
        filter_upwards [isOpen_ne.mem_nhds hk_ne] with k hk
        have := congr_fun (congr_fun (rightCoeffKA_eq_smul P hk) i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at this
        rw [this, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
      have hf : DifferentiableAt ℂ (fun k : ℂ => k⁻¹ * rightCoeffKA P k i j) (Complex.I * κ) :=
        (differentiableAt_inv hk_ne).fun_mul (differentiable_rightCoeffKA P i j _)
      exact hf.congr_of_eventuallyEq hrel
    have hg : HasDerivAt (fun α : ℝ => Complex.I * (α : ℂ)) Complex.I κ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := κ)).const_mul Complex.I
    exact (h1.hasDerivAt.comp κ hg).differentiableAt
  -- For every `α > 0` with `α ≠ κ`, apply `matWronskian_sub` on `[-a, a]` and divide by `α - κ`.
  have hquot : ∀ α : ℝ, 0 < α → α ≠ κ →
      (((α + κ : ℝ) : ℂ) * (Real.exp ((α - κ) * P.a) : ℂ)) *
        inner ℂ (Matrix.toEuclideanLin (B_fn κ) v)
          (Matrix.toEuclideanLin (Matrix.of fun i j => (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ)) w) -
      (Real.exp (-(α + κ) * P.a) : ℂ) *
        (inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn α) w) +
         inner ℂ v w) =
      ((α + κ : ℝ) : ℂ) *
        ∫ t in (-P.a)..P.a, inner ℂ (u_v t) (Matrix.toEuclideanLin (solM P (Complex.I * α) t) w) := by
    intro α hα hne
    have hα_ne : Complex.I * (α : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne')
    have hκ_ne : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
    have hIα : Complex.I * (Complex.I * (α : ℂ)) = -(α : ℂ) := by
      have := Complex.I_sq; linear_combination (α : ℂ) * this
    have hIκ : Complex.I * (Complex.I * (κ : ℂ)) = -(κ : ℂ) := by
      have := Complex.I_sq; linear_combination (κ : ℂ) * this
    have hW := fun i j => matWronskian_sub P (isIntegralMatSol_solM P (Complex.I * κ))
      (isIntegralMatSol_solM P (Complex.I * α)) P.a (-P.a) i j
    have hcoeff : (starRingEnd ℂ (Complex.I * (κ : ℂ))) ^ 2 - (Complex.I * (α : ℂ)) ^ 2 =
        (((α - κ : ℝ) : ℂ) * ((α + κ : ℝ) : ℂ)) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast; linear_combination (α ^ 2 - κ ^ 2 : ℂ) * (-hI2)
    have hsand :
        inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * α)) (solM' P (Complex.I * α)) P.a) w) -
        inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * α)) (solM' P (Complex.I * α)) (-P.a)) w) =
        (((α - κ : ℝ) : ℂ) * ((α + κ : ℝ) : ℂ)) *
          ∫ t in (-P.a)..P.a, inner ℂ (u_v t) (Matrix.toEuclideanLin (solM P (Complex.I * α) t) w) := by
      have hcont_k : ∀ i j, Continuous (fun t => solM P (Complex.I * κ) t i j) := fun i j =>
        (continuous_solM P i j).comp (continuous_id.prodMk continuous_const)
      have hcont_a : ∀ i j, Continuous (fun t => solM P (Complex.I * α) t i j) := fun i j =>
        (continuous_solM P i j).comp (continuous_id.prodMk continuous_const)
      have hLHS : inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
            (solM P (Complex.I * α)) (solM' P (Complex.I * α)) P.a) w) -
          inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
            (solM P (Complex.I * α)) (solM' P (Complex.I * α)) (-P.a)) w) =
          ∑ i : Fin m, ∑ j : Fin m, star (v i) *
            ((matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
                (solM P (Complex.I * α)) (solM' P (Complex.I * α)) P.a i j -
              matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
                (solM P (Complex.I * α)) (solM' P (Complex.I * α)) (-P.a) i j) * w j) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (∑ j : Fin m, matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
              (solM P (Complex.I * α)) (solM' P (Complex.I * α)) P.a i j * w j) * star (v i) -
            (∑ j : Fin m, matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
              (solM P (Complex.I * α)) (solM' P (Complex.I * α)) (-P.a) i j * w j) * star (v i) = _
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Complex.star_def]; ring
      rw [hLHS]; simp_rw [hW, hcoeff]
      have hpull : ∀ i j, star (v i) * ((((α - κ : ℝ) : ℂ) * ((α + κ : ℝ) : ℂ)) *
            (∫ t in (-P.a)..P.a, ((solM P (Complex.I * κ) t).conjTranspose * solM P (Complex.I * α) t) i j) * w j) =
          (((α - κ : ℝ) : ℂ) * ((α + κ : ℝ) : ℂ)) *
            ∫ t in (-P.a)..P.a, star (v i) * (((solM P (Complex.I * κ) t).conjTranspose * solM P (Complex.I * α) t) i j * w j) := by
        intro i j; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; ring
      simp_rw [hpull, ← Finset.mul_sum]; congr 1
      have hsum_int : ∀ {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ),
          (∀ i ∈ S, Continuous (f i)) →
          ∑ i ∈ S, ∫ t in (-P.a)..P.a, f i t = ∫ t in (-P.a)..P.a, ∑ i ∈ S, f i t := by
        intro ι S f hf; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have h1 : IntervalIntegrable (f a) volume (-P.a) P.a :=
            (hf a (Finset.mem_insert_self a s)).intervalIntegrable (-P.a) P.a
          have h2 : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume (-P.a) P.a :=
            (continuous_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable (-P.a) P.a
          simp_rw [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
      have hcont_ij : ∀ i j, Continuous (fun t => star (v i) *
          (((solM P (Complex.I * κ) t).conjTranspose * solM P (Complex.I * α) t) i j * w j)) := fun i j => by
        refine continuous_const.mul (Continuous.mul ?_ continuous_const)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
        exact continuous_sum' Finset.univ _ fun a _ =>
          (Complex.continuous_conj.comp (hcont_k a i)).mul (hcont_a a j)
      rw [Finset.sum_congr rfl fun i _ => hsum_int Finset.univ _ fun j _ => hcont_ij i j,
        hsum_int Finset.univ _ fun i _ => continuous_sum' Finset.univ _ fun a _ => hcont_ij i a]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hpt : inner ℂ (u_v t) (Matrix.toEuclideanLin (solM P (Complex.I * α) t) w) =
          inner ℂ v (Matrix.toEuclideanLin ((solM P (Complex.I * κ) t).conjTranspose * solM P (Complex.I * α) t) w) :=
        (inner_conjTranspose_mul_eq (solM P (Complex.I * κ) t) (solM P (Complex.I * α) t) v w).symm
      rw [hpt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ∑ j : Fin m, star (v.ofLp i) * (((solM P (Complex.I * κ) t).conjTranspose * solM P (Complex.I * α) t) i j * w.ofLp j) =
        (∑ j : Fin m, ((solM P (Complex.I * κ) t).conjTranspose * solM P (Complex.I * α) t) i j * w.ofLp j) * star (v.ofLp i)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hid : ∀ x, inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * α)) (solM' P (Complex.I * α)) x) w) =
        inner ℂ (u_v x) (Matrix.toEuclideanLin (solM' P (Complex.I * α) x) w) -
        inner ℂ (Matrix.toEuclideanLin (solM' P (Complex.I * κ) x) v)
          (Matrix.toEuclideanLin (solM P (Complex.I * α) x) w) := fun x => by
      rw [matWronskian, inner_sub_mat_eq, inner_conjTranspose_mul_eq, inner_conjTranspose_mul_eq]
    have hL_val : inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * α)) (solM' P (Complex.I * α)) (-P.a)) w) =
        ((α - κ : ℝ) : ℂ) * (Real.exp (-(α + κ) * P.a) : ℂ) * inner ℂ v w := by
      rw [hid (-P.a)]
      have hLk := solM_eq_left P (Complex.I * κ) (le_rfl : -P.a ≤ -P.a)
      have hLa := solM_eq_left P (Complex.I * α) (le_rfl : -P.a ≤ -P.a)
      have hek : Complex.exp (-(Complex.I * (Complex.I * (κ : ℂ)) * ((-P.a : ℝ) : ℂ))) = (Real.exp (-κ * P.a) : ℂ) := by
        rw [show -(Complex.I * (Complex.I * (κ : ℂ)) * ((-P.a : ℝ) : ℂ)) = ((-κ * P.a : ℝ) : ℂ) by
          push_cast; linear_combination (P.a : ℂ) * hIκ, Complex.ofReal_exp]
      have hea : Complex.exp (-(Complex.I * (Complex.I * (α : ℂ)) * ((-P.a : ℝ) : ℂ))) = (Real.exp (-α * P.a) : ℂ) := by
        rw [show -(Complex.I * (Complex.I * (α : ℂ)) * ((-P.a : ℝ) : ℂ)) = ((-α * P.a : ℝ) : ℂ) by
          push_cast; linear_combination (P.a : ℂ) * hIα, Complex.ofReal_exp]
      have hnegIκ : -(Complex.I * (Complex.I * (κ : ℂ))) = (κ : ℂ) := by linear_combination -hIκ
      have hnegIα : -(Complex.I * (Complex.I * (α : ℂ))) = (α : ℂ) := by linear_combination -hIα
      have h1 : u_v (-P.a) = (Real.exp (-κ * P.a) : ℂ) • v := by
        ext i; change ((solM P (Complex.I * κ) (-P.a)).mulVec v.ofLp) i = _
        rw [hLk.1, Matrix.smul_mulVec, Matrix.one_mulVec, hek]; rfl
      have h2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) (-P.a)) v = ((κ : ℂ) * (Real.exp (-κ * P.a) : ℂ)) • v := by
        ext i; change ((solM' P (Complex.I * κ) (-P.a)).mulVec v.ofLp) i = _
        rw [hLk.2, Matrix.smul_mulVec, Matrix.one_mulVec, hnegIκ, hek]; rfl
      have h3 : Matrix.toEuclideanLin (solM P (Complex.I * α) (-P.a)) w = (Real.exp (-α * P.a) : ℂ) • w := by
        ext i; change ((solM P (Complex.I * α) (-P.a)).mulVec w.ofLp) i = _
        rw [hLa.1, Matrix.smul_mulVec, Matrix.one_mulVec, hea]; rfl
      have h4 : Matrix.toEuclideanLin (solM' P (Complex.I * α) (-P.a)) w = ((α : ℂ) * (Real.exp (-α * P.a) : ℂ)) • w := by
        ext i; change ((solM' P (Complex.I * α) (-P.a)).mulVec w.ofLp) i = _
        rw [hLa.2, Matrix.smul_mulVec, Matrix.one_mulVec, hnegIα, hea]; rfl
      rw [h1, h2, h3, h4, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [map_mul, Complex.conj_ofReal]
      have hexp : (Real.exp (-κ * P.a) : ℂ) * (Real.exp (-α * P.a) : ℂ) = (Real.exp (-(α + κ) * P.a) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      rw [show ((α - κ : ℝ) : ℂ) = (α : ℂ) - κ by push_cast; rfl]
      linear_combination ((α : ℂ) - κ) * inner ℂ v w * hexp
    have hR_val : inner ℂ v (Matrix.toEuclideanLin (matWronskian (solM P (Complex.I * κ)) (solM' P (Complex.I * κ))
          (solM P (Complex.I * α)) (solM' P (Complex.I * α)) P.a) w) =
        (((α + κ : ℝ) : ℂ) * (Real.exp ((α - κ) * P.a) : ℂ)) *
          inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (A_fn α) w) -
        (((α - κ : ℝ) : ℂ) * (Real.exp (-(α + κ) * P.a) : ℂ)) *
          inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn α) w) := by
      rw [hid P.a]
      have hvp := (isLineTrial_of_ker P hκ hv).2.2.2 P.a le_rfl
      have hRa := solM_eq_right P hα_ne (le_rfl : P.a ≤ P.a)
      have hea1 : Complex.exp (-(Complex.I * (Complex.I * (α : ℂ)) * (P.a : ℂ))) = (Real.exp (α * P.a) : ℂ) := by
        rw [show -(Complex.I * (Complex.I * (α : ℂ)) * (P.a : ℂ)) = ((α * P.a : ℝ) : ℂ) by
          push_cast; linear_combination -(P.a : ℂ) * hIα, Complex.ofReal_exp]
      have hea2 : Complex.exp (Complex.I * (Complex.I * (α : ℂ)) * (P.a : ℂ)) = (Real.exp (-α * P.a) : ℂ) := by
        rw [show Complex.I * (Complex.I * (α : ℂ)) * (P.a : ℂ) = ((-α * P.a : ℝ) : ℂ) by
          push_cast; linear_combination (P.a : ℂ) * hIα, Complex.ofReal_exp]
      have hnegIα : -(Complex.I * (Complex.I * (α : ℂ))) = (α : ℂ) := by linear_combination -hIα
      have hw1 : Matrix.toEuclideanLin (solM P (Complex.I * α) P.a) w =
          (Real.exp (α * P.a) : ℂ) • Matrix.toEuclideanLin (A_fn α) w +
          (Real.exp (-α * P.a) : ℂ) • Matrix.toEuclideanLin (B_fn α) w := by
        ext i; change ((solM P (Complex.I * α) P.a).mulVec w) i = _
        rw [hRa.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hea1, hea2]; rfl
      have hw2 : Matrix.toEuclideanLin (solM' P (Complex.I * α) P.a) w =
          ((α : ℂ) * (Real.exp (α * P.a) : ℂ)) • Matrix.toEuclideanLin (A_fn α) w +
          (-(α : ℂ) * (Real.exp (-α * P.a) : ℂ)) • Matrix.toEuclideanLin (B_fn α) w := by
        ext i; change ((solM' P (Complex.I * α) P.a).mulVec w) i = _
        rw [hRa.2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hea1, hea2, hnegIα, hIα]; rfl
      have hvp1 : u_v P.a =
          (Real.exp (-κ * P.a) : ℂ) • Matrix.toEuclideanLin (B_fn κ) v := hvp.1
      have hvp2 : Matrix.toEuclideanLin (solM' P (Complex.I * κ) P.a) v =
          ((-κ * Real.exp (-κ * P.a) : ℝ) : ℂ) • Matrix.toEuclideanLin (B_fn κ) v := hvp.2
      rw [hvp1, hvp2, hw1, hw2, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal]
      have hexp1 : (Real.exp (-κ * P.a) : ℂ) * (Real.exp (α * P.a) : ℂ) = (Real.exp ((α - κ) * P.a) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      have hexp2 : (Real.exp (-κ * P.a) : ℂ) * (Real.exp (-α * P.a) : ℂ) = (Real.exp (-(α + κ) * P.a) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      rw [show ((α - κ : ℝ) : ℂ) = (α : ℂ) - κ by push_cast; rfl,
        show ((α + κ : ℝ) : ℂ) = (α : ℂ) + κ by push_cast; rfl]
      linear_combination (((α : ℂ) + κ) * inner ℂ (Matrix.toEuclideanLin (B_fn κ) v)
          (Matrix.toEuclideanLin (A_fn α) w)) * hexp1 +
        ((-(α : ℂ) + κ) * inner ℂ (Matrix.toEuclideanLin (B_fn κ) v)
          (Matrix.toEuclideanLin (B_fn α) w)) * hexp2
    rw [hR_val, hL_val] at hsand
    have hsub_ne : ((α - κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hA_sub : Matrix.toEuclideanLin (Matrix.of fun i j => (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ)) w =
        (((α - κ : ℝ) : ℂ))⁻¹ • Matrix.toEuclideanLin (A_fn α) w := by
      ext i
      have hwi : (Matrix.toEuclideanLin (A_fn κ) w) i = 0 := congr_fun (congr_arg WithLp.ofLp hw) i
      change ∑ j : Fin m, (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ) * w j =
        (((α - κ : ℝ) : ℂ))⁻¹ * ∑ j : Fin m, A_fn α i j * w j
      have : ∑ j : Fin m, (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ) * w j =
          ((α - κ : ℝ) : ℂ)⁻¹ * (∑ j : Fin m, A_fn α i j * w j - ∑ j : Fin m, A_fn κ i j * w j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, show ∑ j : Fin m, A_fn κ i j * w j = 0 from hwi, sub_zero]
    rw [hA_sub, inner_smul_right]
    apply mul_left_cancel₀ hsub_ne
    have hsimp_l : ((α - κ : ℝ) : ℂ) *
        ((((α + κ : ℝ) : ℂ) * (Real.exp ((α - κ) * P.a) : ℂ)) *
          ((((α - κ : ℝ) : ℂ))⁻¹ * inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (A_fn α) w)) -
        (Real.exp (-(α + κ) * P.a) : ℂ) *
          (inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn α) w) + inner ℂ v w)) =
        (((α + κ : ℝ) : ℂ) * (Real.exp ((α - κ) * P.a) : ℂ)) *
          inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (A_fn α) w) -
        ((α - κ : ℝ) : ℂ) * (Real.exp (-(α + κ) * P.a) : ℂ) *
          inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn α) w) -
        ((α - κ : ℝ) : ℂ) * (Real.exp (-(α + κ) * P.a) : ℂ) * inner ℂ v w := by
      field_simp [hsub_ne]; ring
    rw [hsimp_l]
    linear_combination hsand
  -- Pass to the limit `α → κ` (`α ≠ κ`)!
  have hLHS_lim : Tendsto (fun α : ℝ =>
      (((α + κ : ℝ) : ℂ) * (Real.exp ((α - κ) * P.a) : ℂ)) *
        inner ℂ (Matrix.toEuclideanLin (B_fn κ) v)
          (Matrix.toEuclideanLin (Matrix.of fun i j => (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ)) w) -
      (Real.exp (-(α + κ) * P.a) : ℂ) *
        (inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn α) w) +
         inner ℂ v w))
      (𝓝[≠] κ)
      (𝓝 ((2 * (κ : ℂ)) * inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin Adot w) -
        (Real.exp (-2 * κ * P.a) : ℂ) *
          (inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn κ) w) + inner ℂ v w))) := by
    have hcoeff1 : Tendsto (fun α : ℝ => ((α + κ : ℝ) : ℂ) * (Real.exp ((α - κ) * P.a) : ℂ)) (𝓝[≠] κ) (𝓝 (2 * (κ : ℂ))) := by
      have hc : Continuous (fun α : ℝ => ((α + κ : ℝ) : ℂ) * (Real.exp ((α - κ) * P.a) : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_id.sub continuous_const).mul continuous_const)))
      simpa [show κ + κ = 2 * κ by ring] using (hc.continuousAt (x := κ)).tendsto.mono_left nhdsWithin_le_nhds
    have hA_lim : Tendsto (fun α : ℝ =>
        inner ℂ (Matrix.toEuclideanLin (B_fn κ) v)
          (Matrix.toEuclideanLin (Matrix.of fun i j => (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ)) w))
        (𝓝[≠] κ)
        (𝓝 (inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin Adot w))) := by
      have hvec_lim : Tendsto (fun α : ℝ =>
          Matrix.toEuclideanLin (Matrix.of fun i j => (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ)) w)
          (𝓝[≠] κ) (𝓝 (Matrix.toEuclideanLin Adot w)) := by
        have hpi : Tendsto (fun α : ℝ => WithLp.ofLp
            (Matrix.toEuclideanLin (Matrix.of fun i j => (A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ)) w))
            (𝓝[≠] κ) (𝓝 (WithLp.ofLp (Matrix.toEuclideanLin Adot w))) := by
          rw [tendsto_pi_nhds]
          intro i
          change Tendsto (fun α : ℝ => ∑ j : Fin m, ((A_fn α i j - A_fn κ i j) / ((α - κ : ℝ) : ℂ)) * w j)
            (𝓝[≠] κ) (𝓝 (∑ j : Fin m, deriv (fun α : ℝ => A_fn α i j) κ * w j))
          refine tendsto_sum' Finset.univ _ _ fun j _ => Tendsto.mul_const (w j) ?_
          have hd := (hA_diff i j).hasDerivAt.tendsto_slope
          exact hd.congr fun α => by
            rw [slope_def_module, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv, Complex.ofReal_sub]
        exact ((WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toContinuousLinearMap.continuous.tendsto _).comp hpi
      exact tendsto_const_nhds.inner hvec_lim
    have hB_cont : ContinuousAt (fun α : ℝ => B_fn α) κ := by
      -- Entrywise continuity at `κ` since `κ > 0`.
      have hcont_entry : ∀ i j, ContinuousAt (fun α : ℝ => B_fn α i j) κ := fun i j => by
        have hk_ne : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
        have hrel : (fun k : ℂ => rightCoeffB P k i j) =ᶠ[𝓝 (Complex.I * κ)]
            fun k => k⁻¹ * rightCoeffKB P k i j := by
          filter_upwards [isOpen_ne.mem_nhds hk_ne] with k hk
          have := congr_fun (congr_fun (rightCoeffKB_eq_smul P hk) i) j
          simp only [Matrix.smul_apply, smul_eq_mul] at this
          rw [this, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
        have hf : DifferentiableAt ℂ (fun k : ℂ => k⁻¹ * rightCoeffKB P k i j) (Complex.I * κ) :=
          (differentiableAt_inv hk_ne).fun_mul (differentiable_rightCoeffKB P i j _)
        have hcd := (hf.congr_of_eventuallyEq hrel).continuousAt
        exact ContinuousAt.comp (g := fun k : ℂ => rightCoeffB P k i j)
          (f := fun α : ℝ => Complex.I * (α : ℂ)) hcd
          (continuous_const.mul Complex.continuous_ofReal).continuousAt
      exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hcont_entry i j
    have hterm2 : Tendsto (fun α : ℝ => (Real.exp (-(α + κ) * P.a) : ℂ) *
        (inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn α) w) + inner ℂ v w))
        (𝓝[≠] κ)
        (𝓝 ((Real.exp (-2 * κ * P.a) : ℂ) *
          (inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn κ) w) + inner ℂ v w))) := by
      have hc1 : Tendsto (fun α : ℝ => (Real.exp (-(α + κ) * P.a) : ℂ)) (𝓝[≠] κ)
          (𝓝 (Real.exp (-2 * κ * P.a) : ℂ)) := by
        have hc : Continuous (fun α : ℝ => (Real.exp (-(α + κ) * P.a) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp (((continuous_id.add continuous_const).neg).mul continuous_const))
        simpa [show -(κ + κ) = -2 * κ by ring] using (hc.continuousAt (x := κ)).tendsto.mono_left nhdsWithin_le_nhds
      have hBv_lim : Tendsto (fun α : ℝ => Matrix.toEuclideanLin (B_fn α) w) (𝓝[≠] κ)
          (𝓝 (Matrix.toEuclideanLin (B_fn κ) w)) := by
        have hpi : Tendsto (fun α : ℝ => WithLp.ofLp (Matrix.toEuclideanLin (B_fn α) w)) (𝓝[≠] κ)
            (𝓝 (WithLp.ofLp (Matrix.toEuclideanLin (B_fn κ) w))) := by
          rw [tendsto_pi_nhds]; intro i
          change Tendsto (fun α : ℝ => ∑ j : Fin m, B_fn α i j * w j) (𝓝[≠] κ) (𝓝 (∑ j : Fin m, B_fn κ i j * w j))
          exact tendsto_sum' Finset.univ _ _ fun j _ =>
            (((continuousAt_pi.mp (continuousAt_pi.mp hB_cont i) j).tendsto).mono_left nhdsWithin_le_nhds).mul_const (w j)
        exact ((WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toContinuousLinearMap.continuous.tendsto _).comp hpi
      exact hc1.mul ((tendsto_const_nhds.inner hBv_lim).add tendsto_const_nhds)
    exact (hcoeff1.mul hA_lim).sub hterm2
  have hRHS_lim : Tendsto (fun α : ℝ => ((α + κ : ℝ) : ℂ) *
      ∫ t in (-P.a)..P.a, inner ℂ (u_v t) (Matrix.toEuclideanLin (solM P (Complex.I * α) t) w))
      (𝓝[≠] κ)
      (𝓝 ((2 * (κ : ℂ)) * ∫ t in (-P.a)..P.a, inner ℂ (u_v t) (u_w t))) := by
    have hc1 : Tendsto (fun α : ℝ => ((α + κ : ℝ) : ℂ)) (𝓝[≠] κ) (𝓝 (2 * (κ : ℂ))) := by
      have hc : Continuous (fun α : ℝ => ((α + κ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.add continuous_const)
      have ht := (hc.continuousAt (x := κ)).tendsto.mono_left (nhdsWithin_le_nhds (s := {κ}ᶜ))
      have heq : ((κ + κ : ℝ) : ℂ) = 2 * (κ : ℂ) := by push_cast; ring
      rwa [heq] at ht
    have hint_lim : Tendsto (fun α : ℝ =>
        ∫ t in (-P.a)..P.a, inner ℂ (u_v t) (Matrix.toEuclideanLin (solM P (Complex.I * α) t) w))
        (𝓝[≠] κ) (𝓝 (∫ t in (-P.a)..P.a, inner ℂ (u_v t) (u_w t))) := by
      let F : ℝ → ℝ → ℂ := fun α t =>
        ∑ i : Fin m, (∑ j : Fin m, solM P (Complex.I * α) t i j * w.ofLp j) * starRingEnd ℂ ((u_v t).ofLp i)
      have hF_eq : ∀ (α t : ℝ), inner ℂ (u_v t) (Matrix.toEuclideanLin (solM P (Complex.I * α) t) w) = F α t := by
        intro α t; rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
      have hu_cont : ∀ i : Fin m, Continuous (fun t : ℝ => (u_v t).ofLp i) := fun i => by
        have hi : (fun t : ℝ => (u_v t).ofLp i) = fun t => ∑ j : Fin m, solM P (Complex.I * κ) t i j * v.ofLp j := by
          ext t; rfl
        rw [hi]
        exact continuous_sum' Finset.univ _ fun j _ =>
          ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const)).mul continuous_const
      have hF_joint : Continuous (fun p : ℝ × ℝ => F p.1 p.2) :=
        continuous_sum' Finset.univ _ fun i _ =>
          (continuous_sum' Finset.univ _ fun j _ =>
            ((continuous_solM P i j).comp
              (continuous_snd.prodMk (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))).mul
              continuous_const).mul
            (Complex.continuous_conj.comp ((hu_cont i).comp continuous_snd))
      have hle : -P.a ≤ P.a := by linarith [P.a_pos]
      have hrew : (fun α : ℝ => ∫ t in (-P.a)..P.a,
            inner ℂ (u_v t) (Matrix.toEuclideanLin (solM P (Complex.I * α) t) w)) =
          fun α => ∫ t in (-P.a)..P.a, F α t := by
        funext α; exact intervalIntegral.integral_congr fun t _ => hF_eq α t
      have hrew0 : ∫ t in (-P.a)..P.a, inner ℂ (u_v t) (u_w t) =
          ∫ t in (-P.a)..P.a, F κ t :=
        intervalIntegral.integral_congr fun t _ => hF_eq κ t
      rw [hrew, hrew0]
      exact tendsto_intervalIntegral_of_joint_continuous hF_joint hle
    exact hc1.mul hint_lim
  have heq_lim := tendsto_nhds_unique (hLHS_lim.congr' (by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hκ), self_mem_nhdsWithin] with α hα hne
    exact hquot α hα hne)) hRHS_lim
  -- Split `lineInner u_v u_w = ∫_{-∞}^{-a} + ∫_{-a}^a + ∫_a^∞`!
  have hsplit_line : lineInner u_v u_w =
      (∫ t in (-P.a)..P.a, inner ℂ (u_v t) (u_w t)) +
      (Real.exp (-2 * κ * P.a) : ℂ) / (2 * (κ : ℂ)) *
        (inner ℂ v w + inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn κ) w)) := by
    have hv_tr := isLineTrial_of_ker P hκ hv
    have hw_tr := isLineTrial_of_ker P hκ hw
    have hint : Integrable (fun t : ℝ => inner ℂ (u_v t) (u_w t)) volume :=
      memLp_vec_integrable_inner hv_tr.1.2.1 hw_tr.1.2.1
    have hsplit : ∫ t : ℝ, inner ℂ (u_v t) (u_w t) =
        (∫ t in Set.Iic (-P.a), inner ℂ (u_v t) (u_w t)) +
        (∫ t in Set.Ioc (-P.a) P.a, inner ℂ (u_v t) (u_w t)) +
        (∫ t in Set.Ioi P.a, inner ℂ (u_v t) (u_w t)) := by
      have h1 : ∫ t : ℝ, inner ℂ (u_v t) (u_w t) =
          (∫ t in Set.Iic P.a, inner ℂ (u_v t) (u_w t)) + (∫ t in Set.Ioi P.a, inner ℂ (u_v t) (u_w t)) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
          Set.Iic_union_Ioi, setIntegral_univ]
      have h2 : ∫ t in Set.Iic P.a, inner ℂ (u_v t) (u_w t) =
          (∫ t in Set.Iic (-P.a), inner ℂ (u_v t) (u_w t)) + (∫ t in Set.Ioc (-P.a) P.a, inner ℂ (u_v t) (u_w t)) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn,
          Set.Iic_union_Ioc_eq_Iic (by linarith [P.a_pos])]
      rw [h1, h2]
    have hleft_int : ∫ t in Set.Iic (-P.a), inner ℂ (u_v t) (u_w t) =
        (Real.exp (-2 * κ * P.a) : ℂ) / (2 * (κ : ℂ)) * inner ℂ v w := by
      have heq : ∀ t ∈ Set.Iic (-P.a), inner ℂ (u_v t) (u_w t) = (Real.exp (2 * κ * t) : ℂ) * inner ℂ v w := by
        intro t ht
        have h1 : u_v t = (Real.exp (κ * t) : ℂ) • v := (hv_tr.2.2.1 t ht).1
        have h2 : u_w t = (Real.exp (κ * t) : ℂ) • w := (hw_tr.2.2.1 t ht).1
        rw [h1, h2, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Iic heq, integral_mul_const,
        show (∫ t in Set.Iic (-P.a), (Real.exp (2 * κ * t) : ℂ)) =
          ((∫ t in Set.Iic (-P.a), Real.exp (2 * κ * t) : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_mul_Iic (by linarith : 0 < 2 * κ) (-P.a)),
        integral_exp_mul_Iic (by linarith : 0 < 2 * κ) (-P.a)]
      push_cast; congr 1; congr 1; ring
    have hright_int : ∫ t in Set.Ioi P.a, inner ℂ (u_v t) (u_w t) =
        (Real.exp (-2 * κ * P.a) : ℂ) / (2 * (κ : ℂ)) *
          inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn κ) w) := by
      have heq : ∀ t ∈ Set.Ioi P.a, inner ℂ (u_v t) (u_w t) =
          (Real.exp (-2 * κ * t) : ℂ) *
            inner ℂ (Matrix.toEuclideanLin (B_fn κ) v) (Matrix.toEuclideanLin (B_fn κ) w) := by
        intro t ht
        have h1 : u_v t = (Real.exp (-κ * t) : ℂ) • Matrix.toEuclideanLin (B_fn κ) v := (hv_tr.2.2.2 t ht.le).1
        have h2 : u_w t = (Real.exp (-κ * t) : ℂ) • Matrix.toEuclideanLin (B_fn κ) w := (hw_tr.2.2.2 t ht.le).1
        rw [h1, h2, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_mul_const,
        show (∫ t in Set.Ioi P.a, (Real.exp (-2 * κ * t) : ℂ)) =
          ((∫ t in Set.Ioi P.a, Real.exp (-2 * κ * t) : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_mul_Ioi (by linarith : -2 * κ < 0) P.a),
        integral_exp_mul_Ioi (by linarith : -2 * κ < 0) P.a]
      push_cast; ring
    unfold lineInner
    rw [hsplit, hleft_int, hright_int, ← intervalIntegral.integral_of_le (by linarith [P.a_pos] : -P.a ≤ P.a)]
    ring
  rw [hsplit_line]
  have h2κ : (2 * (κ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
  apply mul_left_cancel₀ h2κ
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2κ]
  dsimp only [B_fn, u_v, u_w] at heq_lim ⊢
  linear_combination heq_lim

/-- Lemma `lem:order`: for `κ > 0`, letting `r = finrank (ker A(iκ))`, near `k = iκ` we have
`det A(k) = (k - iκ)^r * G(k)` with `G` analytic and nonzero at `iκ`. -/
theorem order_of_zero {m : ℕ} (P : MatrixPotential m) {κ : ℝ} (hκ : 0 < κ) :
    let H := LinearMap.ker (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)))
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (Complex.I * κ) ∧ G (Complex.I * κ) ≠ 0 ∧
      ∀ᶠ k in 𝓝 (Complex.I * κ),
        (rightCoeffA P k).det = (k - Complex.I * κ) ^ Module.finrank ℂ H * G k := by
  intro H
  let A_c : ℂ → Mat m := fun k => rightCoeffA P k
  let A0 : Mat m := A_c (Complex.I * κ)
  let A0L := Matrix.toEuclideanLin A0
  let B0L := Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ))
  let Adot : Mat m := Matrix.of fun i j => deriv (fun α : ℝ => A_c (Complex.I * α) i j) κ
  let AdotL := Matrix.toEuclideanLin Adot
  have hk0_ne : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
  -- Holomorphy of `A_c` near `iκ`.
  have hA_an : ∀ i j, AnalyticAt ℂ (fun k => A_c k i j) (Complex.I * κ) := by
    intro i j
    have hdiff : DifferentiableOn ℂ (fun k => A_c k i j) {k : ℂ | k ≠ 0} := fun k hk => by
      have hrel : (fun z => A_c z i j) =ᶠ[𝓝 k] fun z => z⁻¹ * rightCoeffKA P z i j := by
        filter_upwards [isOpen_ne.mem_nhds hk] with z hz
        have := congr_fun (congr_fun (rightCoeffKA_eq_smul P hz) i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at this
        rw [this, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
      have hf : DifferentiableAt ℂ (fun z : ℂ => z⁻¹ * rightCoeffKA P z i j) k :=
        ((differentiableAt_id (𝕜 := ℂ)).inv hk).fun_mul (differentiable_rightCoeffKA P i j k)
      exact (hf.congr_of_eventuallyEq hrel).differentiableWithinAt
    exact ((Complex.analyticOnNhd_iff_differentiableOn isOpen_ne).mpr hdiff) (Complex.I * κ) hk0_ne
  -- Key consequence of `crossing_form` + `complement_bijective`: `w ∈ H ∧ AdotL w ∈ range A0L → w = 0`.
  have htransv : ∀ w ∈ H, AdotL w ∈ LinearMap.range A0L → w = 0 := by
    intro w hw hmem
    have hBw_orth : B0L w ∈ (LinearMap.range A0L)ᗮ := (complement_bijective P hκ).1 w hw
    have hinner0 : inner ℂ (B0L w) (AdotL w) = 0 := inner_eq_zero_symm.mp (hBw_orth (AdotL w) hmem)
    have hcf := crossing_form P hκ hw hw
    change inner ℂ (B0L w) (AdotL w) = _ at hcf
    rw [hinner0] at hcf
    have hre0 : lineNormSq (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) w) = 0 := by
      have := congr_arg Complex.re hcf
      unfold lineInner at this
      unfold lineNormSq
      have hcomm := Complex.reCLM.integral_comp_comm
        (memLp_vec_integrable_inner (isLineTrial_of_ker P hκ hw).1.2.1 (isLineTrial_of_ker P hκ hw).1.2.1)
      simp only [Complex.reCLM_apply] at hcomm
      have hre_int : ∫ x : ℝ, (inner ℂ (Matrix.toEuclideanLin (solM P (Complex.I * κ) x) w)
          (Matrix.toEuclideanLin (solM P (Complex.I * κ) x) w)).re = 0 := by
        rw [hcomm, ← this, Complex.zero_re]
      rw [← hre_int]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        dsimp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast)
    -- On `(-∞, -a]`, `‖u_w(t)‖² = e^{2κt} ‖w‖²`, whose integral is `e^{-2κa}/(2κ) ‖w‖²`.
    have hw_tr := isLineTrial_of_ker P hκ hw
    have hint : Integrable (fun t : ℝ => ‖Matrix.toEuclideanLin (solM P (Complex.I * κ) t) w‖ ^ 2) volume :=
      (hw_tr.1.2.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun t => by simp [Real.rpow_two])
    have hge : (Real.exp (-2 * κ * P.a) / (2 * κ)) * ‖w‖ ^ 2 ≤
        lineNormSq (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) w) := by
      have hleft_int : ∫ t in Set.Iic (-P.a), ‖Matrix.toEuclideanLin (solM P (Complex.I * κ) t) w‖ ^ 2 =
          (Real.exp (-2 * κ * P.a) / (2 * κ)) * ‖w‖ ^ 2 := by
        have heq : ∀ t ∈ Set.Iic (-P.a), ‖Matrix.toEuclideanLin (solM P (Complex.I * κ) t) w‖ ^ 2 =
            Real.exp (2 * κ * t) * ‖w‖ ^ 2 := fun t ht => by
          have ht_eq := (hw_tr.2.2.1 t ht).1
          dsimp only at ht_eq
          rw [ht_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        rw [setIntegral_congr_fun measurableSet_Iic heq, integral_mul_const,
          integral_exp_mul_Iic (by linarith : 0 < 2 * κ) (-P.a)]
        congr 2; ring
      rw [← hleft_int]
      exact setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
    rw [hre0] at hge
    have hpos : 0 < Real.exp (-2 * κ * P.a) / (2 * κ) := by positivity
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  -- Pick a complement `K` of `H` and a basis `v : Fin m → Vec m` with the first `r` vectors in `H`.
  set r := Module.finrank ℂ H
  obtain ⟨K, hcompl⟩ := Submodule.exists_isCompl H
  have hdim_sum : r + Module.finrank ℂ K = m := by
    have := Submodule.finrank_sup_add_finrank_inf_eq H K
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_euclideanSpace_fin] at this
    exact this.symm
  let bH : Module.Basis (Fin r) ℂ H := Module.finBasis ℂ H
  let bK : Module.Basis (Fin (Module.finrank ℂ K)) ℂ K := Module.finBasis ℂ K
  let v : Fin m → Vec m := fun j =>
    if h : j.val < r then (bH ⟨j.val, h⟩).1 else (bK ⟨j.val - r, by omega⟩).1
  have hv_mem_H : ∀ j : Fin m, j.val < r → v j ∈ H := fun j hj => by
    simp only [v, hj, ↓reduceDIte]; exact (bH ⟨j.val, hj⟩).2
  have hv_li : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    -- Cleanly split `∑ c_j v_j = h + k` with `h ∈ H, k ∈ K`!
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), c j • v j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r), c j • v j) = 0 := by
      rwa [Finset.sum_filter_add_sum_filter_not]
    have hh_mem : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), c j • v j ∈ H :=
      Submodule.sum_mem H fun j hj => Submodule.smul_mem H _ (hv_mem_H j (Finset.mem_filter.mp hj).2)
    have hk_mem : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r), c j • v j ∈ K :=
      Submodule.sum_mem K fun j hj => Submodule.smul_mem K _ (by
        have hn := (Finset.mem_filter.mp hj).2
        simp only [v, hn, ↓reduceDIte]; exact (bK _).2)
    have hh0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), c j • v j = 0 := by
      have hmem_bot : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), c j • v j) ∈ H ⊓ K :=
        ⟨hh_mem, by
          have : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), c j • v j =
              -(∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r), c j • v j) := eq_neg_of_add_eq_zero_left hsplit
          rw [this]; exact K.neg_mem hk_mem⟩
      rw [hcompl.inf_eq_bot] at hmem_bot; exact hmem_bot
    have hk0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r), c j • v j = 0 := by
      rwa [hh0, zero_add] at hsplit
    intro j
    by_cases hj : j.val < r
    · have hsumH : ∑ i : Fin r, c ⟨i.val, by omega⟩ • bH i = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hh0]
        refine Finset.sum_nbij (fun i : Fin r => (⟨i.val, by omega⟩ : Fin m))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun a _ b _ h => Fin.ext (congr_arg (Fin.val : Fin m → ℕ) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp [v, i.isLt])
      have := Fintype.linearIndependent_iff.mp bH.linearIndependent (fun i => c ⟨i.val, by omega⟩) hsumH ⟨j.val, hj⟩
      exact this
    · have hsumK : ∑ i : Fin (Module.finrank ℂ K), c ⟨i.val + r, by omega⟩ • bK i = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hk0]
        refine Finset.sum_nbij (fun i : Fin (Module.finrank ℂ K) => (⟨i.val + r, by omega⟩ : Fin m))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ (i.val + r < r) by omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congr_arg (Fin.val : Fin m → ℕ) h; dsimp at this; omega))
          (fun l hl => by
            have hge : ¬ l.val < r := (Finset.mem_filter.mp hl).2
            exact ⟨⟨l.val - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
          (fun i _ => by simp only [v, show ¬ i.val + r < r by omega, ↓reduceDIte, Nat.add_sub_cancel]; rfl)
      have := Fintype.linearIndependent_iff.mp bK.linearIndependent
        (fun i => c ⟨i.val + r, by omega⟩) hsumK ⟨j.val - r, by omega⟩
      simpa [Nat.sub_add_cancel (le_of_not_gt hj)] using this
  -- Change-of-basis matrix `Pmat` with columns `v j`.
  let Pmat : Mat m := Matrix.of fun i j => v j i
  have hPmat_det : Pmat.det ≠ 0 := by
    have hmul_inj : Function.Injective Pmat.mulVec := (injective_iff_map_eq_zero Pmat.mulVecLin).mpr fun c hc => by
      have hsum : ∑ j : Fin m, c j • v j = 0 := by
        ext i; simpa [Pmat, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hc i
      ext j; exact Fintype.linearIndependent_iff.mp hv_li c hsum j
    exact det_ne_zero_of_mulVec_injective Pmat hmul_inj
  -- Build the analytic matrix `M(k)` with column `j` equal to:
  -- `dslope (fun z => (A_c z).mulVec (v j)) (iκ) k` for `j < r`, and `(A_c k).mulVec (v j)` for `j ≥ r`.
  let M : ℂ → Mat m := fun k => Matrix.of fun i j =>
    if j.val < r then dslope (fun z => (A_c z * Pmat) i j) (Complex.I * κ) k
    else (A_c k * Pmat) i j
  have hAP_an : ∀ i j, AnalyticAt ℂ (fun z => (A_c z * Pmat) i j) (Complex.I * κ) := fun i j => by
    have heq : (fun z => (A_c z * Pmat) i j) = fun z => ∑ s : Fin m, A_c z i s * Pmat s j := by
      ext z; exact Matrix.mul_apply
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun s _ => (hA_an i s).mul analyticAt_const
  have hA_diff_on : ∀ i j, DifferentiableOn ℂ (fun z => A_c z i j) ({0}ᶜ) := fun i j k hk => by
    have hk' : k ≠ 0 := Set.mem_compl_singleton_iff.mp hk
    have hrel : (fun z : ℂ => A_c z i j) =ᶠ[𝓝 k] fun z => z⁻¹ * rightCoeffKA P z i j := by
      filter_upwards [isOpen_ne.mem_nhds hk'] with z hz
      have := congr_fun (congr_fun (rightCoeffKA_eq_smul P hz) i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      rw [this, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have hf : DifferentiableAt ℂ (fun z : ℂ => z⁻¹ * rightCoeffKA P z i j) k :=
      (differentiableAt_inv hk').fun_mul (differentiable_rightCoeffKA P i j k)
    exact (hf.congr_of_eventuallyEq hrel).differentiableWithinAt
  have hM_an : ∀ i j, AnalyticAt ℂ (fun k => M k i j) (Complex.I * κ) := fun i j => by
    dsimp only [M, Matrix.of_apply]; split_ifs
    · have hball_sub : Metric.ball (Complex.I * (κ : ℂ)) (κ / 2) ⊆ ({0}ᶜ : Set ℂ) := by
        intro z hz h0; subst h0
        simp only [Metric.mem_ball, dist_zero_left, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ] at hz
        linarith
      have hAP_diff_ball : DifferentiableOn ℂ (fun z => (A_c z * Pmat) i j)
          (Metric.ball (Complex.I * κ) (κ / 2)) := by
        have heq : (fun z => (A_c z * Pmat) i j) = fun z => ∑ s : Fin m, A_c z i s * Pmat s j := by
          ext z; exact Matrix.mul_apply
        rw [heq]
        exact fun z hz => (DifferentiableAt.fun_sum fun s _ =>
          ((hA_diff_on i s).differentiableAt (isOpen_ne.mem_nhds (hball_sub hz))).mul_const _).differentiableWithinAt
      have hdslope_diff : DifferentiableOn ℂ (dslope (fun z => (A_c z * Pmat) i j) (Complex.I * κ))
          (Metric.ball (Complex.I * κ) (κ / 2)) :=
        (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).mpr hAP_diff_ball
      exact ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hdslope_diff)
        (Complex.I * κ) (Metric.mem_ball_self (by linarith))
    · exact hAP_an i j
  have hM_det_an : AnalyticAt ℂ (fun k => (M k).det) (Complex.I * κ) := by
    have heq : (fun k => (M k).det) = fun k =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, M k (σ i) i := by
      ext k; rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hM_an (σ i) i)
  -- Key identity: `(A_c k * Pmat).det = (k - iκ)^r * (M k).det` for all `k`!
  have hdet_fac : ∀ k : ℂ, (A_c k * Pmat).det = (k - Complex.I * κ) ^ r * (M k).det := by
    intro k
    have hzero_col : ∀ i j, j.val < r → (A_c (Complex.I * κ) * Pmat) i j = 0 := fun i j hj => by
      have hv0 : A0L (v j) = 0 := hv_mem_H j hj
      simpa [A0L, Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congr_fun (congr_arg WithLp.ofLp hv0) i
    have hcol : ∀ i j, (A_c k * Pmat) i j =
        (if j.val < r then k - Complex.I * κ else 1) * M k i j := by
      intro i j; dsimp only [M, Matrix.of_apply]; split_ifs with hj
      · by_cases hk : k = Complex.I * κ
        · subst hk; simp [hzero_col i j hj]
        · rw [dslope_of_ne _ hk, slope, smul_eq_mul, vsub_eq_sub, ← mul_assoc,
            mul_inv_cancel₀ (sub_ne_zero.mpr hk), one_mul, hzero_col i j hj, sub_zero]
      · simp
    let D : Mat m := Matrix.diagonal fun j : Fin m => if j.val < r then k - Complex.I * κ else 1
    have hmat : A_c k * Pmat = M k * D := by
      ext i j; rw [Matrix.mul_diagonal, hcol i j, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    have hprod_D : ∏ j : Fin m, (if j.val < r then k - Complex.I * κ else 1) = (k - Complex.I * κ) ^ r := by
      have hfilt : ∏ j : Fin m, (if j.val < r then k - Complex.I * κ else 1) =
          ∏ _j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), (k - Complex.I * κ) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      rw [hfilt, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun j : Fin m => j.val < r)).card = Fintype.card (Fin r) :=
        Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin r))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congr_arg (Fin.val : Fin r → ℕ) h))
          (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      simpa using hcard
    rw [hprod_D, mul_comm]
  -- Nonvanishing of `(M (iκ)).det`!
  have hM_det_ne : (M (Complex.I * κ)).det ≠ 0 := by
    have hcol_val : ∀ i j, M (Complex.I * κ) i j =
        if j.val < r then (-Complex.I) * (AdotL (v j)) i else (A0L (v j)) i := by
      intro i j; dsimp only [M, Matrix.of_apply]; split_ifs with hj
      · rw [dslope_same]
        have hd_real : HasDerivAt (fun α : ℝ => (A_c (Complex.I * α) * Pmat) i j)
            (Complex.I * deriv (fun z => (A_c z * Pmat) i j) (Complex.I * κ)) κ := by
          have hd_c : HasDerivAt (fun z => (A_c z * Pmat) i j)
              (deriv (fun z => (A_c z * Pmat) i j) (Complex.I * κ)) (Complex.I * κ) :=
            (hAP_an i j).differentiableAt.hasDerivAt
          have hlin : HasDerivAt (fun α : ℝ => Complex.I * (α : ℂ)) Complex.I κ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := κ)).const_mul Complex.I
          have hcomp := hd_c.scomp κ hlin
          change HasDerivAt (fun α : ℝ => (A_c (Complex.I * α) * Pmat) i j) _ κ at hcomp
          simpa [smul_eq_mul, mul_comm] using hcomp
        have hd_eq : deriv (fun z => (A_c z * Pmat) i j) (Complex.I * κ) =
            (-Complex.I) * deriv (fun α : ℝ => (A_c (Complex.I * α) * Pmat) i j) κ := by
          rw [hd_real.deriv, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        rw [hd_eq]; congr 1
        have heq : (fun α : ℝ => (A_c (Complex.I * α) * Pmat) i j) =
            fun α : ℝ => ∑ s : Fin m, A_c (Complex.I * α) i s * Pmat s j := by
          ext α; exact Matrix.mul_apply
        have hdiff_s : ∀ s : Fin m, DifferentiableAt ℝ (fun α : ℝ => A_c (Complex.I * α) i s) κ := fun s => by
          have hd_s : HasDerivAt (fun z => A_c z i s) (deriv (fun z => A_c z i s) (Complex.I * κ)) (Complex.I * κ) :=
            (hA_an i s).differentiableAt.hasDerivAt
          have hlin : HasDerivAt (fun α : ℝ => Complex.I * (α : ℂ)) Complex.I κ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := κ)).const_mul Complex.I
          exact (hd_s.scomp κ hlin).differentiableAt
        rw [heq, deriv_fun_sum fun s _ => (hdiff_s s).mul_const (Pmat s j)]
        simp only [AdotL, Adot, Matrix.mulVec, dotProduct, Matrix.of_apply, Pmat]
        exact Finset.sum_congr rfl fun s _ => deriv_mul_const (hdiff_s s) (v j s)
      · rfl
    have hmul_inj : Function.Injective (M (Complex.I * κ)).mulVec :=
      (injective_iff_map_eq_zero (M (Complex.I * κ)).mulVecLin).mpr fun c hc => by
        let w : Vec m := ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), c j • v j
        let u : Vec m := ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r), c j • v j
        have hw_mem : w ∈ H :=
          Submodule.sum_mem H fun j hj => Submodule.smul_mem H _ (hv_mem_H j (Finset.mem_filter.mp hj).2)
        have heq_vec : (-Complex.I) • AdotL w + A0L u = 0 := by
          ext i
          have hi : (M (Complex.I * κ)).mulVec c i = 0 := congr_fun hc i
          simp only [Matrix.mulVec, dotProduct, hcol_val] at hi
          have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin m => j.val < r)
            (f := fun j => (if j.val < r then -Complex.I * (AdotL (v j)) i else (A0L (v j)) i) * c j)
          rw [← hsplit] at hi
          have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r),
              (if j.val < r then -Complex.I * (AdotL (v j)) i else (A0L (v j)) i) * c j =
              (-Complex.I) * (AdotL w) i := by
            simp only [w, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt := (Finset.mem_filter.mp hj).2
            simp [hlt]; ring
          have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r),
              (if j.val < r then -Complex.I * (AdotL (v j)) i else (A0L (v j)) i) * c j =
              (A0L u) i := by
            simp only [u, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt := (Finset.mem_filter.mp hj).2
            simp [hlt]; ring
          rw [h1, h2] at hi; exact hi
        have hAw_ran : AdotL w ∈ LinearMap.range A0L := by
          refine ⟨(-Complex.I) • u, ?_⟩
          have : (-Complex.I) • (A0L u + (-Complex.I) • AdotL w) = 0 := by rw [add_comm, heq_vec, smul_zero]
          have hI2 : (-Complex.I) * (-Complex.I) = -1 := by simp [Complex.I_mul_I]
          rw [smul_add, smul_smul, hI2, neg_one_smul] at this
          rw [map_smul]
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
        have hw0 : w = 0 := htransv w hw_mem hAw_ran
        have hu_ker : u ∈ H := by
          rw [hw0, map_zero, smul_zero, zero_add] at heq_vec; exact heq_vec
        have hu_K : u ∈ K := Submodule.sum_mem K fun j hj =>
          Submodule.smul_mem K _ (by
            have hn := (Finset.mem_filter.mp hj).2
            simp only [v, hn, ↓reduceDIte]; exact (bK _).2)
        have hu0 : u = 0 := by
          have : u ∈ H ⊓ K := ⟨hu_ker, hu_K⟩
          rwa [hcompl.inf_eq_bot] at this
        have hsum_c : ∑ j : Fin m, c j • v j = 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin m => j.val < r)]
          change w + u = 0; rw [hw0, hu0, add_zero]
        ext j; exact Fintype.linearIndependent_iff.mp hv_li c hsum_c j
    exact det_ne_zero_of_mulVec_injective (M (Complex.I * κ)) hmul_inj
  refine ⟨fun k => (M k).det / Pmat.det, hM_det_an.div analyticAt_const hPmat_det,
    div_ne_zero hM_det_ne hPmat_det, Eventually.of_forall fun k => ?_⟩
  have h := hdet_fac k
  rw [Matrix.det_mul] at h
  rw [mul_div_assoc', eq_div_iff hPmat_det]
  exact h

private lemma diffAt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ) (k : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) k) :
    DifferentiableAt ℂ (fun z => ∏ i ∈ s, f i z) k := by
  induction s using Finset.induction_on with
  | empty => simpa using differentiableAt_const (1 : ℂ)
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Lemma `lem:max`: `4 ∑_{κ ∈ K} r_κ κ ≥ -I(U)`. -/
theorem half_plane_max_estimate {m : ℕ} (P : MatrixPotential m) :
    let K := (finite_upper_zeros P).toFinset;
    let r : ℝ → ℕ := fun κ => Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ))));
    -P.traceIntegral.re ≤ 4 * ∑ κ ∈ K, (r κ : ℝ) * κ := by
  intro K r
  classical
  let bl : ℂ → ℂ := fun k => ∏ κ ∈ K, ((k - Complex.I * κ) / (k + Complex.I * κ)) ^ r κ
  obtain ⟨r0, G0, hr0_pos, hG0_diff, hG0_eq, hG0_le⟩ := det_rightCoeffA_inv_extends_at_zero P
  have hG_data : ∀ κ ∈ K, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (Complex.I * κ) ∧ G (Complex.I * κ) ≠ 0 ∧
      ∀ᶠ k in 𝓝 (Complex.I * κ), (rightCoeffA P k).det = (k - Complex.I * κ) ^ r κ * G k :=
    fun κ _ => by
      have hκ : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp ‹_›).1
      exact order_of_zero P hκ
  choose G_of hG_an hG_ne hG_fac using hG_data
  -- Construct the holomorphic extension `g` on the closed upper half-plane `{k | 0 ≤ k.im}`.
  let g : ℂ → ℂ := fun k =>
    if k = 0 then G0 0 * bl 0
    else if h : ∃ κ ∈ K, k = Complex.I * (κ : ℂ) then
      let κ := h.choose
      let hκ := h.choose_spec.1
      (G_of κ hκ (Complex.I * κ))⁻¹ * ((2 * Complex.I * κ)⁻¹) ^ r κ *
        ∏ κ' ∈ K.erase κ, ((Complex.I * κ - Complex.I * κ') / (Complex.I * κ + Complex.I * κ')) ^ r κ'
    else (rightCoeffA P k).det⁻¹ * bl k
  have hbl_diff : ∀ k : ℂ, 0 ≤ k.im → DifferentiableAt ℂ bl k := fun k hkim => by
    have hterm : ∀ κ ∈ K, DifferentiableAt ℂ (fun z : ℂ => ((z - Complex.I * κ) / (z + Complex.I * κ)) ^ r κ) k := by
      intro κ hκ
      have hκ_pos : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp hκ).1
      have hden_ne : k + Complex.I * (κ : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.im h0; simp at this; linarith
      exact (((differentiableAt_id (𝕜 := ℂ)).sub_const _).div
        ((differentiableAt_id (𝕜 := ℂ)).add_const _) hden_ne).pow (r κ)
    exact diffAt_prod K _ k hterm
  have hbl_eq_one_real : ∀ t : ℝ, ‖bl t‖ = 1 := fun t => by
    simp only [bl, norm_prod, norm_pow, norm_div]
    refine Finset.prod_eq_one fun κ _ => ?_
    have heq : ‖(t : ℂ) - Complex.I * κ‖ = ‖(t : ℂ) + Complex.I * κ‖ := by
      have : starRingEnd ℂ ((t : ℂ) - Complex.I * κ) = (t : ℂ) + Complex.I * κ := by
        simp [Complex.conj_ofReal, Complex.conj_I]
      rw [← this, Complex.norm_conj]
    by_cases hz : ‖(t : ℂ) + Complex.I * κ‖ = 0
    · rw [heq, hz, zero_div]
      -- If `t + iκ = 0` then `κ = 0`, contradicting `κ ∈ K`.
      have hκ_pos : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp ‹_›).1
      have : ((t : ℂ) + Complex.I * κ).im = 0 := by rw [norm_eq_zero.mp hz]; rfl
      simp at this; linarith
    · rw [heq, div_self hz, one_pow]
  -- Local agreement of `g` near `0`, near each `iκ ∈ K`, and elsewhere on `0 ≤ k.im`.
  have hg_near_zero : ∀ᶠ k in 𝓝 (0 : ℂ), g k = G0 k * bl k := by
    have hdisj : ∀ᶠ k in 𝓝 (0 : ℂ), ∀ κ ∈ K, k ≠ Complex.I * (κ : ℂ) := by
      refine (Filter.eventually_all_finset K).mpr fun κ hκ => ?_
      have hκ_pos : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp hκ).1
      exact isOpen_ne.mem_nhds (by
        intro h0; have := congr_arg Complex.im h0; simp at this; linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0_pos, hdisj] with k hk hneK
    by_cases hk0 : k = 0
    · simp [g, hk0]
    · have hnot : ¬ ∃ κ ∈ K, k = Complex.I * (κ : ℂ) := fun ⟨κ, hκ, heq⟩ => hneK κ hκ heq
      simp only [g, hk0, hnot, ↓reduceIte, ↓reduceDIte, hG0_eq k hk hk0]
  have hg_near_zero_pos : ∀ (κ : ℝ) (hκ : κ ∈ K), ∀ᶠ k in 𝓝 (Complex.I * (κ : ℂ)),
      g k = (G_of κ hκ k)⁻¹ * ((k + Complex.I * κ)⁻¹) ^ r κ *
        ∏ κ' ∈ K.erase κ, ((k - Complex.I * κ') / (k + Complex.I * κ')) ^ r κ' := by
    intro κ hκ
    have hκ_pos : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp hκ).1
    have hne0 : ∀ᶠ k in 𝓝 (Complex.I * (κ : ℂ)), k ≠ 0 :=
      isOpen_ne.mem_nhds (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ_pos.ne'))
    have hne_other : ∀ᶠ k in 𝓝 (Complex.I * (κ : ℂ)), ∀ κ' ∈ K.erase κ, k ≠ Complex.I * (κ' : ℂ) := by
      refine (Filter.eventually_all_finset (K.erase κ)).mpr fun κ' hκ' => ?_
      have hne' : κ' ≠ κ := (Finset.mem_erase.mp hκ').1
      exact isOpen_ne.mem_nhds fun heq => hne' (by
        have := mul_left_cancel₀ Complex.I_ne_zero heq
        exact (Complex.ofReal_injective this).symm)
    filter_upwards [hne0, hne_other, hG_fac κ hκ] with k hk0 hoth hfac
    by_cases hk_eq : k = Complex.I * (κ : ℂ)
    · have hex : ∃ κ' ∈ K, k = Complex.I * (κ' : ℂ) := ⟨κ, hκ, hk_eq⟩
      have hchoose_eq : hex.choose = κ := by
        have h1 : Complex.I * (hex.choose : ℂ) = Complex.I * (κ : ℂ) :=
          hex.choose_spec.2.symm.trans hk_eq
        exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
      simp only [g, hk0, hex, ↓reduceIte, ↓reduceDIte]
      subst hk_eq
      have hrew : hex.choose = κ := hchoose_eq
      simp only [hrew, show Complex.I * (κ : ℂ) + Complex.I * (κ : ℂ) = 2 * Complex.I * (κ : ℂ) by ring]
    · have hnot : ¬ ∃ κ' ∈ K, k = Complex.I * (κ' : ℂ) := fun ⟨κ', hκ', heq⟩ =>
        if h : κ' = κ then hk_eq (h ▸ heq)
        else hoth κ' (Finset.mem_erase.mpr ⟨h, hκ'⟩) heq
      simp only [g, hk0, hnot, ↓reduceIte, ↓reduceDIte, hfac]
      have hsplit : bl k = ((k - Complex.I * κ) / (k + Complex.I * κ)) ^ r κ *
          ∏ κ' ∈ K.erase κ, ((k - Complex.I * κ') / (k + Complex.I * κ')) ^ r κ' :=
        (Finset.mul_prod_erase K _ hκ).symm
      rw [hsplit, div_pow, mul_inv]
      have hpow_ne : (k - Complex.I * (κ : ℂ)) ^ r κ ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hk_eq)
      field_simp [hpow_ne]; rw [one_div_pow]; ring
  have hg_diff_upper : ∀ k : ℂ, 0 < k.im → DifferentiableAt ℂ g k := by
    intro k hkim
    by_cases hmem : ∃ κ ∈ K, k = Complex.I * (κ : ℂ)
    · obtain ⟨κ, hκ, rfl⟩ := hmem
      have hκ_pos : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp hκ).1
      have hden_ne : Complex.I * (κ : ℂ) + Complex.I * (κ : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.im h0; simp at this; linarith
      have hprod_diff : DifferentiableAt ℂ
          (fun z => ∏ κ' ∈ K.erase κ, ((z - Complex.I * κ') / (z + Complex.I * κ')) ^ r κ')
          (Complex.I * κ) := by
        refine diffAt_prod (K.erase κ) _ (Complex.I * κ) fun κ' hκ' => ?_
        have hκ'_pos : 0 < κ' := ((finite_upper_zeros P).mem_toFinset.mp (Finset.mem_erase.mp hκ').2).1
        have hden' : Complex.I * (κ : ℂ) + Complex.I * (κ' : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.im h0; simp at this; linarith
        exact (((differentiableAt_id (𝕜 := ℂ)).sub_const _).div
          ((differentiableAt_id (𝕜 := ℂ)).add_const _) hden').pow _
      have hadd_diff : DifferentiableAt ℂ (fun z : ℂ => z + Complex.I * (κ : ℂ)) (Complex.I * κ) :=
        (differentiableAt_id (𝕜 := ℂ)).fun_add (differentiableAt_const _)
      have hrhs_diff : DifferentiableAt ℂ
          (fun z => (G_of κ hκ z)⁻¹ * ((z + Complex.I * κ)⁻¹) ^ r κ *
            ∏ κ' ∈ K.erase κ, ((z - Complex.I * κ') / (z + Complex.I * κ')) ^ r κ')
          (Complex.I * κ) :=
        (((hG_an κ hκ).differentiableAt.fun_inv (hG_ne κ hκ)).fun_mul
          ((hadd_diff.fun_inv hden_ne).fun_pow (r κ))).fun_mul hprod_diff
      exact hrhs_diff.congr_of_eventuallyEq (hg_near_zero_pos κ hκ)
    · have hk0 : k ≠ 0 := fun h => by simp [h] at hkim
      have hdet_ne : (rightCoeffA P k).det ≠ 0 := by
        intro hd
        have hre0 := zero_of_det_rightCoeffA_re_eq_zero P hkim hd
        have hk_eq : k = Complex.I * (k.im : ℂ) := by apply Complex.ext <;> simp [hre0]
        exact hmem ⟨k.im, (finite_upper_zeros P).mem_toFinset.mpr ⟨hkim, by rwa [← hk_eq]⟩, hk_eq⟩
      have hloc : g =ᶠ[𝓝 k] fun z => (rightCoeffA P z).det⁻¹ * bl z := by
        have hne0 := isOpen_ne.mem_nhds hk0
        have hneK : ∀ᶠ z in 𝓝 k, ∀ κ ∈ K, z ≠ Complex.I * (κ : ℂ) :=
          (Filter.eventually_all_finset K).mpr fun κ hκ =>
            isOpen_ne.mem_nhds fun heq => hmem ⟨κ, hκ, heq⟩
        filter_upwards [hne0, hneK] with z hz0 hzK
        have hnot : ¬ ∃ κ ∈ K, z = Complex.I * (κ : ℂ) := fun ⟨κ, hκ, heq⟩ => hzK κ hκ heq
        simp only [g, hz0, hnot, ↓reduceIte, ↓reduceDIte]
      exact (((differentiableAt_det_rightCoeffA P hk0).inv hdet_ne).mul
        (hbl_diff k hkim.le)).congr_of_eventuallyEq hloc
  have hg_cont_cl : ContinuousOn g {k : ℂ | 0 ≤ k.im} := by
    intro k hkim
    rcases eq_or_lt_of_le (show 0 ≤ k.im from hkim) with him0 | him_pos
    · by_cases hk0 : k = 0
      · subst hk0
        exact (((hG0_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0_pos))).mul
          (hbl_diff 0 le_rfl)).congr_of_eventuallyEq hg_near_zero).continuousAt.continuousWithinAt
      · have hre_eq : k = (k.re : ℂ) := by apply Complex.ext <;> simp [← him0]
        have hdet_ne : (rightCoeffA P k).det ≠ 0 := by
          have h1 := norm_det_rightCoeffA_ge_one P (k := k.re) (by
            intro hr; apply hk0; rw [hre_eq, hr]; simp)
          rw [hre_eq]
          exact norm_ne_zero_iff.mp (by linarith)
        have hloc : g =ᶠ[𝓝 k] fun z => (rightCoeffA P z).det⁻¹ * bl z := by
          have hne0 := isOpen_ne.mem_nhds hk0
          have hneK : ∀ᶠ z in 𝓝 k, ∀ κ ∈ K, z ≠ Complex.I * (κ : ℂ) :=
            (Filter.eventually_all_finset K).mpr fun κ hκ => by
              have hκ_pos : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp hκ).1
              exact isOpen_ne.mem_nhds fun heq => by
                have := congr_arg Complex.im heq; simp at this; linarith
          filter_upwards [hne0, hneK] with z hz0 hzK
          have hnot : ¬ ∃ κ ∈ K, z = Complex.I * (κ : ℂ) := fun ⟨κ, hκ, heq⟩ => hzK κ hκ heq
          simp only [g, hz0, hnot, ↓reduceIte, ↓reduceDIte]
        exact ((((differentiableAt_det_rightCoeffA P hk0).inv hdet_ne).mul
          (hbl_diff k hkim)).congr_of_eventuallyEq hloc).continuousAt.continuousWithinAt
    · exact (hg_diff_upper k him_pos).continuousAt.continuousWithinAt
  have hg_real_le : ∀ k : ℂ, k.im = 0 → ‖g k‖ ≤ 1 := by
    intro k him0
    by_cases hk0 : k = 0
    · subst hk0
      simp only [g, ↓reduceIte, norm_mul]
      have hbl0 : ‖bl 0‖ = 1 := by simpa using hbl_eq_one_real 0
      rw [hbl0, mul_one]; exact hG0_le
    · have hnot : ¬ ∃ κ ∈ K, k = Complex.I * (κ : ℂ) := fun ⟨κ, hκ, heq⟩ => by
        have hκ_pos : 0 < κ := ((finite_upper_zeros P).mem_toFinset.mp hκ).1
        have := congr_arg Complex.im heq; simp at this; linarith
      simp only [g, hk0, hnot, ↓reduceIte, ↓reduceDIte, norm_mul, norm_inv]
      have hre_eq : k = (k.re : ℂ) := by apply Complex.ext <;> simp [him0]
      rw [hre_eq, hbl_eq_one_real k.re, mul_one]
      exact inv_le_one_of_one_le₀ (norm_det_rightCoeffA_ge_one P fun hr => hk0 (by rw [hre_eq, hr]; simp))
  -- Asymptotics as `‖k‖ → ∞` in `0 ≤ k.im`: `g(k) → 1`.
  obtain ⟨C, hC_nn, hC⟩ := det_rightCoeffA_asymptotic P
  have hg_tend_one : ∀ ε > 0, ∃ R > 0, ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖g k - 1‖ ≤ ε := by
    intro ε hε
    have hD_tend : ∀ δ > 0, ∃ R > 0, ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖(rightCoeffA P k).det⁻¹ - 1‖ ≤ δ := by
      intro δ hδ
      set R := max 1 (max (2 * (‖P.traceIntegral‖ + 1)) (max (Real.sqrt (4 * C + 1))
        (max (2 * (‖P.traceIntegral‖ + 1) / δ) (Real.sqrt (4 * C / δ + 1)))))
      refine ⟨R, by positivity, fun k hkim hkR => ?_⟩
      have hR1 : 1 ≤ R := le_max_left _ _
      have hk1 : 1 ≤ ‖k‖ := hR1.trans hkR
      have herr := hC k hkim hk1
      have hterm1 : ‖P.traceIntegral / (2 * Complex.I * k)‖ ≤ min (1 / 4) (δ / 4) := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        refine le_min ?_ ?_
        · have : 2 * (‖P.traceIntegral‖ + 1) ≤ ‖k‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hkR
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
        · have : 2 * (‖P.traceIntegral‖ + 1) / δ ≤ ‖k‖ :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hkR
          have hmul : 2 * (‖P.traceIntegral‖ + 1) ≤ δ * ‖k‖ := by
            have := (div_le_iff₀ hδ).mp this; linarith
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hterm2 : C / ‖k‖ ^ 2 ≤ min (1 / 4) (δ / 4) := by
        refine le_min ?_ ?_
        · have hR3 : 4 * C + 1 ≤ ‖k‖ ^ 2 :=
            ((Real.sq_sqrt (by positivity)).symm.le.trans
              (pow_le_pow_left₀ (Real.sqrt_nonneg _)
                ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) 2)).trans
              (pow_le_pow_left₀ (by linarith) hkR 2)
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
        · have hR4 : 4 * C / δ + 1 ≤ ‖k‖ ^ 2 :=
            ((Real.sq_sqrt (by positivity)).symm.le.trans
              (pow_le_pow_left₀ (Real.sqrt_nonneg _)
                ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) 2)).trans
              (pow_le_pow_left₀ (by linarith) hkR 2)
          have hmul : 4 * C ≤ δ * ‖k‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hR4 hδ.le
            rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this; linarith
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hDm1 : ‖(rightCoeffA P k).det - 1‖ ≤ min (1 / 2) (δ / 2) := by
        have htri : ‖(rightCoeffA P k).det - 1‖ ≤
            ‖(rightCoeffA P k).det - (1 - P.traceIntegral / (2 * Complex.I * k))‖ +
            ‖P.traceIntegral / (2 * Complex.I * k)‖ := by
          have := norm_add_le ((rightCoeffA P k).det - (1 - P.traceIntegral / (2 * Complex.I * k)))
            (-(P.traceIntegral / (2 * Complex.I * k)))
          have heq : ((rightCoeffA P k).det - (1 - P.traceIntegral / (2 * Complex.I * k))) +
              -(P.traceIntegral / (2 * Complex.I * k)) = (rightCoeffA P k).det - 1 := by ring
          rw [heq, norm_neg] at this; exact this
        refine le_min ?_ ?_ <;> linarith [hterm1.trans (min_le_left _ _), hterm1.trans (min_le_right _ _),
          hterm2.trans (min_le_left _ _), hterm2.trans (min_le_right _ _)]
      have hD_ge : 1 / 2 ≤ ‖(rightCoeffA P k).det‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - (rightCoeffA P k).det)
        simp only [norm_one, sub_sub_cancel, norm_sub_rev] at this
        linarith [hDm1.trans (min_le_left _ _)]
      have hD_ne : (rightCoeffA P k).det ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [show (rightCoeffA P k).det⁻¹ - 1 = (1 - (rightCoeffA P k).det) / (rightCoeffA P k).det by
        field_simp [hD_ne], norm_div, norm_sub_rev]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [hD_ge, hDm1.trans (min_le_right _ _)])
    have hbl_tend : ∀ δ > 0, ∃ R > 0, ∀ k : ℂ, R ≤ ‖k‖ → ‖bl k - 1‖ ≤ δ := by
      intro δ hδ
      have hfac : ∀ κ : ℝ, Tendsto (fun k : ℂ => ((k - Complex.I * κ) / (k + Complex.I * κ)) ^ r κ)
          (Filter.comap norm atTop) (𝓝 1) := by
        intro κ
        suffices h : Tendsto (fun k : ℂ => (k - Complex.I * κ) / (k + Complex.I * κ))
            (Filter.comap norm atTop) (𝓝 1) by simpa using h.pow (r κ)
        refine Metric.tendsto_nhds.mpr fun η hη => ?_
        filter_upwards [Filter.preimage_mem_comap (Ici_mem_atTop (max 1 (2 * |κ| + 4 * |κ| / η + 1)))] with k hk
        change max 1 (2 * |κ| + 4 * |κ| / η + 1) ≤ ‖k‖ at hk
        have hden_ge : ‖k‖ / 2 ≤ ‖k + Complex.I * κ‖ := by
          have := norm_sub_norm_le k (-(Complex.I * κ))
          simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
          have hpos_div : 0 ≤ 4 * |κ| / η := by positivity
          linarith [(le_max_right _ _).trans hk]
        have hden_ne : k + Complex.I * (κ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by
          have : 1 ≤ ‖k‖ := (le_max_left _ _).trans hk; linarith)
        rw [dist_eq_norm, show (k - Complex.I * κ) / (k + Complex.I * κ) - 1 =
            (-2 * Complex.I * κ) / (k + Complex.I * κ) by field_simp [hden_ne]; ring,
          norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hk_gt : 4 * |κ| / η < ‖k‖ := by
          have := (le_max_right _ _).trans hk
          have : 0 ≤ |κ| := abs_nonneg κ; linarith
        exact (div_lt_iff₀ (by linarith [(le_max_left _ _).trans hk])).mpr (by
          have := (div_lt_iff₀ hη).mp hk_gt; nlinarith)
      have hprod_lim : ∀ (s : Finset ℝ),
          Tendsto (fun k : ℂ => ∏ κ ∈ s, ((k - Complex.I * κ) / (k + Complex.I * κ)) ^ r κ)
            (Filter.comap norm atTop) (𝓝 1) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          simpa using (hfac a).mul ih
      have hall : Tendsto bl (Filter.comap norm atTop) (𝓝 1) := hprod_lim K
      obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp hall δ hδ)
      obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hs
      refine ⟨max R 1, by positivity, fun k hkR => ?_⟩
      exact (by simpa [dist_eq_norm] using hsub (hR ‖k‖ ((le_max_left R 1).trans hkR)) : ‖bl k - 1‖ < δ).le
    obtain ⟨R1, hR1, h1⟩ := hD_tend (min (1 / 2) (ε / 4)) (by positivity)
    obtain ⟨R2, hR2, h2⟩ := hbl_tend (min (1 / 2) (ε / 4)) (by positivity)
    set R3 : ℝ := ((K.sup fun κ => Nat.ceil |κ| : ℕ) : ℝ) + 1
    -- For `‖k‖ > R3` we are outside `{0} ∪ iK`!
    refine ⟨max (max R1 R2) R3, by positivity, fun k hkim hkR => ?_⟩
    have hk0 : k ≠ 0 := norm_ne_zero_iff.mp (by
      have hR3_pos : (0 : ℝ) < R3 := by dsimp [R3]; positivity
      linarith [le_max_right (max R1 R2) R3])
    have hnot : ¬ ∃ κ ∈ K, k = Complex.I * (κ : ℂ) := fun ⟨κ, hκ, heq⟩ => by
      have : ‖k‖ = |κ| := by rw [heq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle : |κ| ≤ ((K.sup fun κ => Nat.ceil |κ| : ℕ) : ℝ) :=
        (Nat.le_ceil |κ|).trans (by exact_mod_cast Finset.le_sup (f := fun κ => Nat.ceil |κ|) hκ)
      linarith [le_max_right (max R1 R2) R3]
    simp only [g, hk0, hnot, ↓reduceIte, ↓reduceDIte]
    have hd1 := h1 k hkim (((le_max_left R1 R2).trans (le_max_left _ _)).trans hkR)
    have hb1 := h2 k (((le_max_right R1 R2).trans (le_max_left _ _)).trans hkR)
    have hsplit : (rightCoeffA P k).det⁻¹ * bl k - 1 =
        ((rightCoeffA P k).det⁻¹ - 1) * bl k + (bl k - 1) := by ring
    rw [hsplit]
    have hb_le : ‖bl k‖ ≤ 2 := by
      have h : ‖bl k‖ ≤ ‖bl k - 1‖ + ‖(1 : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (bl k - 1) (1 : ℂ)
      simp only [norm_one] at h
      linarith [hb1.trans (min_le_left _ _)]
    calc ‖((rightCoeffA P k).det⁻¹ - 1) * bl k + (bl k - 1)‖
        ≤ ‖(rightCoeffA P k).det⁻¹ - 1‖ * ‖bl k‖ + ‖bl k - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (ε / 4) * 2 + ε / 4 := by
          gcongr
          · exact hd1.trans (min_le_right _ _)
          · exact hb1.trans (min_le_right _ _)
      _ ≤ ε := by linarith
  -- Maximum modulus principle on upper half-disks gives `‖g k‖ ≤ 1` for all `0 < k.im`.
  have hg_le_one : ∀ k : ℂ, 0 < k.im → ‖g k‖ ≤ 1 := by
    intro k hkim
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨R0, hR0, hR0_bd⟩ := hg_tend_one ε hε
    set R := max R0 (‖k‖ + 1)
    let U : Set ℂ := {z : ℂ | 0 < z.im ∧ ‖z‖ < R}
    have hU_bdd : Bornology.IsBounded U :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]; exact hz.2
    have hU_cl : closure U ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R} :=
      closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le continuous_norm continuous_const))
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt continuous_norm continuous_const)
    have hdc : DiffContOnCl ℂ g U :=
      ⟨fun z hz => (hg_diff_upper z hz.1).differentiableWithinAt,
        hg_cont_cl.mono (fun z hz => (hU_cl hz).1)⟩
    have hfr : ∀ z ∈ frontier U, ‖g z‖ ≤ 1 + ε := by
      intro z hz
      have hcl := hU_cl hz.1
      have hnot : ¬ (0 < z.im ∧ ‖z‖ < R) := fun h => hz.2 (by rw [hU_open.interior_eq]; exact h)
      by_cases him0 : z.im = 0
      · linarith [hg_real_le z him0]
      · have hnorm_eq : ‖z‖ = R := by
          have : 0 < z.im := lt_of_le_of_ne hcl.1 (Ne.symm him0)
          exact le_antisymm hcl.2 (le_of_not_gt fun hlt => hnot ⟨this, hlt⟩)
        have hbd := hR0_bd z hcl.1 (by rw [hnorm_eq]; exact le_max_left _ _)
        have htri : ‖g z‖ ≤ ‖g z - 1‖ + ‖(1 : ℂ)‖ := by
          simpa [sub_add_cancel] using norm_add_le (g z - 1) (1 : ℂ)
        simp only [norm_one] at htri; linarith
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdc hfr
      (subset_closure ⟨hkim, by linarith [le_max_right R0 (‖k‖ + 1)]⟩)
  -- Take `k = iτ` as `τ → +∞`: `0 ≤ lim τ * (1 - Re g(iτ)) = ½ I(U) + 2 ∑_{κ ∈ K} r_κ κ`.
  have hlim_rhs : Tendsto (fun τ : ℝ => τ * (1 - (g (Complex.I * τ)).re)) atTop
      (𝓝 (P.traceIntegral.re / 2 + 2 * ∑ κ ∈ K, (r κ : ℝ) * κ)) := by
    have hmul_lim : ∀ {f₁ f₂ : ℝ → ℂ} {a b : ℂ},
        Tendsto (fun τ : ℝ => (τ : ℂ) * (f₁ τ - 1)) atTop (𝓝 a) →
        Tendsto (fun τ : ℝ => (τ : ℂ) * (f₂ τ - 1)) atTop (𝓝 b) →
        Tendsto (fun τ : ℝ => (τ : ℂ) * (f₁ τ * f₂ τ - 1)) atTop (𝓝 (a + b)) := by
      intro f₁ f₂ a b h1 h2
      have hf2_lim : Tendsto f₂ atTop (𝓝 1) := by
        have h0 : Tendsto (fun τ : ℝ => ((τ : ℂ)⁻¹) * ((τ : ℂ) * (f₂ τ - 1))) atTop (𝓝 (0 * b)) :=
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr
            fun τ => by simp).mul h2
        rw [zero_mul] at h0
        have hsub := h0.congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
          rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hτ.ne'), one_mul])
        simpa using hsub.add_const (1 : ℂ)
      simpa [mul_one] using (h1.mul hf2_lim).add h2 |>.congr fun τ => by ring
    have hD_sub_lim : Tendsto (fun τ : ℝ => (τ : ℂ) * ((rightCoeffA P (Complex.I * τ)).det - 1)) atTop
        (𝓝 (P.traceIntegral / 2)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hbd : ∀ᶠ τ : ℝ in atTop,
          ‖(τ : ℂ) * ((rightCoeffA P (Complex.I * τ)).det - 1) - P.traceIntegral / 2‖ ≤ C / τ := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
        have herr := hC (Complex.I * τ) (by simp; linarith) (by simp [abs_of_pos (by linarith : 0 < τ)]; exact hτ)
        have hrew : (τ : ℂ) * ((rightCoeffA P (Complex.I * τ)).det - 1) - P.traceIntegral / 2 =
            (τ : ℂ) * ((rightCoeffA P (Complex.I * τ)).det - (1 - P.traceIntegral / (2 * Complex.I * (Complex.I * τ)))) := by
          have h2τ : 2 * Complex.I * (Complex.I * (τ : ℂ)) = -(2 * (τ : ℂ)) := by
            have := Complex.I_sq; linear_combination (2 * (τ : ℂ)) * this
          rw [h2τ]; field_simp [Complex.ofReal_ne_zero.mpr (by linarith : τ ≠ 0)]; ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < τ)]
        have hnorm : ‖Complex.I * (τ : ℂ)‖ = τ := by simp [abs_of_pos (by linarith : 0 < τ)]
        rw [hnorm] at herr
        calc τ * ‖(rightCoeffA P (Complex.I * τ)).det - (1 - P.traceIntegral / (2 * Complex.I * (Complex.I * τ)))‖
            ≤ τ * (C / τ ^ 2) := mul_le_mul_of_nonneg_left herr (by linarith)
          _ = C / τ := by field_simp [show τ ≠ 0 by linarith]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd
        (tendsto_const_nhds.div_atTop tendsto_id)
    have hD_val_lim : Tendsto (fun τ : ℝ => (rightCoeffA P (Complex.I * τ)).det) atTop (𝓝 1) := by
      have h0 : Tendsto (fun τ : ℝ => ((τ : ℂ)⁻¹) * ((τ : ℂ) * ((rightCoeffA P (Complex.I * τ)).det - 1)))
          atTop (𝓝 (0 * (P.traceIntegral / 2))) :=
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr
          fun τ => by simp).mul hD_sub_lim
      rw [zero_mul] at h0
      have hsub := h0.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hτ.ne'), one_mul])
      simpa using hsub.add_const (1 : ℂ)
    have hD_lim : Tendsto (fun τ : ℝ => (τ : ℂ) * ((rightCoeffA P (Complex.I * τ)).det⁻¹ - 1)) atTop
        (𝓝 (-(P.traceIntegral / 2))) := by
      have hlim := (hD_sub_lim.neg.div hD_val_lim one_ne_zero)
      simp only [div_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [Metric.tendsto_nhds.mp hD_val_lim (1 / 2) (by norm_num)] with τ hτ
      have hne : (rightCoeffA P (Complex.I * τ)).det ≠ 0 := by
        intro h0; rw [h0, dist_eq_norm, zero_sub, norm_neg, norm_one] at hτ; linarith
      dsimp only [Pi.div_apply]
      set D := (rightCoeffA P (Complex.I * τ)).det
      field_simp [hne]; ring
    have hfac_lim : ∀ (κ : ℝ) (n : ℕ),
        Tendsto (fun τ : ℝ => (τ : ℂ) * (((Complex.I * τ - Complex.I * κ) / (Complex.I * τ + Complex.I * κ)) ^ n - 1))
          atTop (𝓝 (-((2 * (n : ℝ) * κ : ℝ) : ℂ))) := by
      intro κ n; induction n with
      | zero => simp
      | succ n ih =>
        have h1 : Tendsto (fun τ : ℝ => (τ : ℂ) * ((Complex.I * τ - Complex.I * κ) / (Complex.I * τ + Complex.I * κ) - 1))
            atTop (𝓝 (-((2 * κ : ℝ) : ℂ))) := by
          have hreal : Tendsto (fun τ : ℝ => -2 * κ * (τ / (τ + κ))) atTop (𝓝 (-2 * κ * 1)) := by
            refine Tendsto.const_mul (-2 * κ) ?_
            have : Tendsto (fun τ : ℝ => (1 + κ / τ)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
              (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
            simp only [add_zero, inv_one] at this
            exact this.congr' (by
              filter_upwards [eventually_gt_atTop (max 0 (-κ))] with τ hτ
              have hτ0 : τ ≠ 0 := by linarith [le_max_left 0 (-κ)]
              have hadd : τ + κ ≠ 0 := by linarith [le_max_right 0 (-κ)]
              field_simp [hτ0, hadd])
          have hC := (Complex.continuous_ofReal.continuousAt (x := -2 * κ * 1)).tendsto.comp hreal
          have heq_lim : ((-2 * κ * 1 : ℝ) : ℂ) = -((2 * κ : ℝ) : ℂ) := by push_cast; ring
          rw [heq_lim] at hC
          refine hC.congr' ?_
          filter_upwards [eventually_gt_atTop (max 0 (-κ))] with τ hτ
          have hadd : Complex.I * (τ : ℂ) + Complex.I * (κ : ℂ) ≠ 0 := by
            rw [← mul_add]; exact mul_ne_zero Complex.I_ne_zero (by
              intro h0; have := Complex.ofReal_injective (by simpa using h0 : ((τ + κ : ℝ) : ℂ) = 0)
              linarith [le_max_right 0 (-κ)])
          dsimp only [Function.comp_apply]
          push_cast
          have hadd' : (τ : ℂ) + (κ : ℂ) ≠ 0 := by
            intro h0; have := Complex.ofReal_injective (by simpa using h0 : ((τ + κ : ℝ) : ℂ) = 0)
            linarith [le_max_right 0 (-κ)]
          field_simp [hadd, hadd', Complex.I_ne_zero]; ring
        have hm := hmul_lim ih h1
        have hsum : -((2 * (n : ℝ) * κ : ℝ) : ℂ) + -((2 * κ : ℝ) : ℂ) = -((2 * ((n + 1 : ℕ) : ℝ) * κ : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsum] at hm
        exact hm.congr fun τ => by rw [pow_succ]
    have hbl_lim : Tendsto (fun τ : ℝ => (τ : ℂ) * (bl (Complex.I * τ) - 1)) atTop
        (𝓝 (-((2 * ∑ κ ∈ K, (r κ : ℝ) * κ : ℝ) : ℂ))) := by
      suffices h : ∀ (S : Finset ℝ),
          Tendsto (fun τ : ℝ => (τ : ℂ) * ((∏ κ ∈ S, ((Complex.I * τ - Complex.I * κ) / (Complex.I * τ + Complex.I * κ)) ^ r κ) - 1))
            atTop (𝓝 (-((2 * ∑ κ ∈ S, (r κ : ℝ) * κ : ℝ) : ℂ))) from h K
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hm := hmul_lim (hfac_lim a (r a)) ih
        have hsum : -((2 * (r a : ℝ) * a : ℝ) : ℂ) + -((2 * ∑ κ ∈ s, (r κ : ℝ) * κ : ℝ) : ℂ) =
            -((2 * ∑ κ ∈ insert a s, (r κ : ℝ) * κ : ℝ) : ℂ) := by
          rw [Finset.sum_insert ha]; push_cast; ring
        rw [hsum] at hm
        exact hm.congr fun τ => by rw [Finset.prod_insert ha]
    have hg_prod_lim := hmul_lim hD_lim hbl_lim
    have hre := Complex.reCLM.continuous.continuousAt.tendsto.comp hg_prod_lim.neg
    have hrhs_eq : Complex.reCLM (-( -(P.traceIntegral / 2) + -((2 * ∑ κ ∈ K, (r κ : ℝ) * κ : ℝ) : ℂ))) =
        P.traceIntegral.re / 2 + 2 * ∑ κ ∈ K, (r κ : ℝ) * κ := by
      simp [Complex.reCLM_apply]; ring
    rw [hrhs_eq] at hre
    refine hre.congr' ?_
    set R3 : ℝ := ((K.sup fun κ => Nat.ceil |κ| : ℕ) : ℝ) + 1
    filter_upwards [eventually_gt_atTop R3] with τ hτ
    have hτ_pos : 0 < τ := by linarith [show (0 : ℝ) ≤ ((K.sup fun κ => Nat.ceil |κ| : ℕ) : ℝ) by positivity]
    have hk0 : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ_pos.ne')
    have hnot : ¬ ∃ κ ∈ K, Complex.I * (τ : ℂ) = Complex.I * (κ : ℂ) := fun ⟨κ, hκ, heq⟩ => by
      have htk : τ = κ := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero heq)
      have hle : |κ| ≤ ((K.sup fun κ => Nat.ceil |κ| : ℕ) : ℝ) :=
        (Nat.le_ceil |κ|).trans (by exact_mod_cast Finset.le_sup (f := fun κ => Nat.ceil |κ|) hκ)
      linarith [le_abs_self κ]
    simp only [Function.comp_def, Complex.reCLM_apply, g, hk0, hnot, ↓reduceIte, ↓reduceDIte]
    simp [mul_sub, Complex.mul_re]
  have hnn : ∀ᶠ τ : ℝ in atTop, 0 ≤ τ * (1 - (g (Complex.I * τ)).re) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have h1 := hg_le_one (Complex.I * τ) (by simp [hτ])
    have hre : (g (Complex.I * τ)).re ≤ 1 := (Complex.re_le_norm _).trans h1
    exact mul_nonneg hτ.le (sub_nonneg.mpr hre)
  have hge0 := ge_of_tendsto hlim_rhs hnn
  linarith

/-- Integration by parts for bound-state solutions: if `κ, ν > 0`, `v ∈ ker A(iκ)`, `w ∈ ker A(iν)`,
then `q_U(u_v, u_w) = -ν² (u_v, u_w)_ℝ` (and symmetrically `= -κ² (u_v, u_w)_ℝ`). -/
private lemma lineForm_of_ker {m : ℕ} (P : MatrixPotential m) {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν)
    {v w : Vec m}
    (hv : Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) v = 0)
    (hw : Matrix.toEuclideanLin (rightCoeffA P (Complex.I * ν)) w = 0) :
    lineForm P (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v)
               (fun x => Matrix.toEuclideanLin (solM P (Complex.I * ν) x) w) =
      -((ν ^ 2 : ℝ) : ℂ) *
        lineInner (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v)
                  (fun x => Matrix.toEuclideanLin (solM P (Complex.I * ν) x) w) := by
  let u : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v
  let u' : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM' P (Complex.I * κ) x) v
  let z : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM P (Complex.I * ν) x) w
  let z' : ℝ → Vec m := fun x => Matrix.toEuclideanLin (solM' P (Complex.I * ν) x) w
  have hu := isLineTrial_of_ker P hκ hv
  have hz := isLineTrial_of_ker P hν hw
  have hdu : deriv u = u' := funext fun x => (hu.2.1 x).deriv
  have hdz : deriv z = z' := funext fun x => (hz.2.1 x).deriv
  have hsol_ν := isIntegralMatSol_solM P (Complex.I * ν)
  have hIν_sq : (Complex.I * (ν : ℂ)) ^ 2 = -((ν ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hcont_u : Continuous u := hu.1.1.continuous
  have hcont_u' : Continuous u' := hdu ▸ (hu.1.1.continuous_deriv (by norm_num))
  have hcont_z : Continuous z := hz.1.1.continuous
  have hcont_z' : Continuous z' := hdz ▸ (hz.1.1.continuous_deriv (by norm_num))
  -- For every `R ≥ P.a`, integrate by parts on `[-R, R]`.
  have hIBP : ∀ R : ℝ, P.a ≤ R →
      ∫ t in (-R)..R, (inner ℂ (u' t) (z' t) + inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))) =
      inner ℂ (u R) (z' R) - inner ℂ (u (-R)) (z' (-R)) -
        ((ν ^ 2 : ℝ) : ℂ) * ∫ t in (-R)..R, inner ℂ (u t) (z t) := by
    intro R _
    have hcoord : ∀ i : Fin m,
        starRingEnd ℂ (u R i) * z' R i - starRingEnd ℂ (u (-R) i) * z' (-R) i =
        ∫ t in (-R)..R, (starRingEnd ℂ (u' t i) * z' t i +
          starRingEnd ℂ (u t i) * (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i) := by
      intro i
      have hfu : ∀ t, starRingEnd ℂ (u t i) = starRingEnd ℂ (u (-R) i) +
          ∫ s in (-R)..t, starRingEnd ℂ (u' s i) := fun t => by
        have h1 : ∀ s, HasDerivAt (fun x => u x i) (u' s i) s := fun s =>
          (hasDerivAt_pi.mp (((WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu.2.1 s))) i
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
          (((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_u').intervalIntegrable (μ := volume) (-R) t)
        have hconj := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
          (((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_u').intervalIntegrable (μ := volume) (-R) t)
        have hconj' : ∫ s in (-R)..t, (starRingEnd ℂ) ((u' s).ofLp i) =
            (starRingEnd ℂ) (∫ s in (-R)..t, (u' s).ofLp i) := hconj
        rw [hconj', hftc, map_sub]; ring
      have hgz' : ∀ t, z' t i = z' (-R) i +
          ∫ s in (-R)..t, (Matrix.toEuclideanLin (P.U s + (ν ^ 2 : ℝ) • (1 : Mat m)) (z s)) i := fun t => by
        have hsum : z' t i - z' (-R) i = ∑ j : Fin m, (solM' P (Complex.I * ν) t i j - solM' P (Complex.I * ν) (-R) i j) * w j := by
          simp [z', Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
        have heq_s : z' t i - z' (-R) i =
            ∫ s in (-R)..t, (Matrix.toEuclideanLin (P.U s + (ν ^ 2 : ℝ) • (1 : Mat m)) (z s)) i := by
          rw [hsum]
          simp_rw [hsol_ν.integral_eq t (-R) i]
          have hpull : ∀ j : Fin m,
              (∫ s in (-R)..t, ((P.U s - (Complex.I * ν) ^ 2 • (1 : Mat m)) * solM P (Complex.I * ν) s) i j) * w j =
              ∫ s in (-R)..t, ((P.U s - (Complex.I * ν) ^ 2 • (1 : Mat m)) * solM P (Complex.I * ν) s) i j * w j :=
            fun j => (intervalIntegral.integral_mul_const _ _).symm
          simp_rw [hpull]
          have hint_j : ∀ j : Fin m, IntervalIntegrable
              (fun s => ((P.U s - (Complex.I * ν) ^ 2 • (1 : Mat m)) * solM P (Complex.I * ν) s) i j * w j)
              volume (-R) t := fun j => by
            have h1 : IntervalIntegrable
                (fun s => ((P.U s - (Complex.I * ν) ^ 2 • (1 : Mat m)) * solM P (Complex.I * ν) s) i j)
                volume (-R) t := by
              simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              classical
              refine Finset.induction_on (Finset.univ : Finset (Fin m)) intervalIntegrable_const fun a s ha ih => ?_
              simp_rw [Finset.sum_insert ha]
              exact ((((P.entry_integrable i a).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
                ((continuous_solM P a j).comp (continuous_id.prodMk continuous_const)).continuousOn).congr
                fun _ _ => mul_comm _ _).add ih
            exact h1.mul_const (w j)
          have hsum_i : ∀ S : Finset (Fin m),
              ∑ j ∈ S, ∫ s in (-R)..t,
                ((P.U s - (Complex.I * ν) ^ 2 • (1 : Mat m)) * solM P (Complex.I * ν) s) i j * w j =
              ∫ s in (-R)..t, ∑ j ∈ S,
                ((P.U s - (Complex.I * ν) ^ 2 • (1 : Mat m)) * solM P (Complex.I * ν) s) i j * w j := by
            intro S; classical
            induction S using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              have hrest : IntervalIntegrable (fun x => ∑ j ∈ s,
                  ((P.U x - (Complex.I * ν) ^ 2 • (1 : Mat m)) * solM P (Complex.I * ν) x) i j * w j)
                  volume (-R) t := by
                clear ih ha a; induction s using Finset.induction_on with
                | empty => simp
                | insert b r hb ihr => simp_rw [Finset.sum_insert hb]; exact (hint_j b).add ihr
              simp_rw [Finset.sum_insert ha]; rw [intervalIntegral.integral_add (hint_j a) hrest, ih]
          rw [hsum_i Finset.univ]
          refine intervalIntegral.integral_congr fun s _ => ?_
          have hmat : P.U s - (Complex.I * (ν : ℂ)) ^ 2 • (1 : Mat m) = P.U s + (ν ^ 2 : ℝ) • (1 : Mat m) := by
            rw [hIν_sq]; ext r c; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
          rw [hmat]
          change ∑ j : Fin m, ((P.U s + (ν ^ 2 : ℝ) • (1 : Mat m)) * solM P (Complex.I * ν) s) i j * w.ofLp j =
            ∑ a : Fin m, (P.U s + (ν ^ 2 : ℝ) • (1 : Mat m)) i a * (∑ j : Fin m, solM P (Complex.I * ν) s a j * w.ofLp j)
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
        linear_combination heq_s
      have hint_g : IntervalIntegrable
          (fun t => (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i) volume (-R) R := by
        have hrew : (fun t => (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i) =
            fun t => ∑ a : Fin m, (P.U t i a + (ν ^ 2 : ℝ) * (1 : Mat m) i a) * z t a := by
          ext t; rfl
        rw [hrew]
        classical
        refine Finset.induction_on (Finset.univ : Finset (Fin m)) intervalIntegrable_const fun a s ha ih => ?_
        simp_rw [Finset.sum_insert ha]
        exact ((((P.entry_integrable i a).intervalIntegrable.add intervalIntegrable_const).continuousOn_mul
          ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp hcont_z).continuousOn).congr fun _ _ => mul_comm _ _).add ih
      exact scalar_intervalIntegral_mul_eq_sub
        ((Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_u')).intervalIntegrable (-R) R)
        hint_g (fun y _ => hfu y) (fun y _ => hgz' y)
    have hsum_all := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl fun (i : Fin m) _ => hcoord i
    have hint_i : ∀ i : Fin m, IntervalIntegrable
        (fun t => starRingEnd ℂ (u' t i) * z' t i +
          starRingEnd ℂ (u t i) * (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i)
        volume (-R) R := fun i => by
      refine ((Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_u')).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_z')).intervalIntegrable (-R) R |>.add ?_
      have hrew : (fun t => starRingEnd ℂ (u t i) *
            (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i) =
          fun t => ∑ a : Fin m, (P.U t i a + (ν ^ 2 : ℝ) * (1 : Mat m) i a) *
            (starRingEnd ℂ (u t i) * z t a) := by
        ext t
        change starRingEnd ℂ (u t i) * ∑ a : Fin m, (P.U t i a + (ν ^ 2 : ℝ) * (1 : Mat m) i a) * z t a = _
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [hrew]
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) (intervalIntegrable_const (c := (0 : ℂ))) fun a s ha ih => ?_
      simp_rw [Finset.sum_insert ha]
      have ht : IntervalIntegrable (fun t => (P.U t i a + (ν ^ 2 : ℝ) * (1 : Mat m) i a) *
          (starRingEnd ℂ (u t i) * z t a)) volume (-R) R :=
        (((P.entry_integrable i a).intervalIntegrable.add intervalIntegrable_const).continuousOn_mul
          ((Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_u)).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp hcont_z)).continuousOn).congr fun _ _ => mul_comm _ _
      exact ht.add ih
    have hsum_int : ∀ S : Finset (Fin m),
        ∑ i ∈ S, ∫ t in (-R)..R, (starRingEnd ℂ (u' t i) * z' t i +
          starRingEnd ℂ (u t i) * (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i) =
        ∫ t in (-R)..R, ∑ i ∈ S, (starRingEnd ℂ (u' t i) * z' t i +
          starRingEnd ℂ (u t i) * (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hrest : IntervalIntegrable (fun t => ∑ i ∈ s, (starRingEnd ℂ (u' t i) * z' t i +
            starRingEnd ℂ (u t i) * (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i))
            volume (-R) R := by
          clear ih ha a; induction s using Finset.induction_on with
          | empty => simp
          | insert b r hb ihr => simp_rw [Finset.sum_insert hb]; exact (hint_i b).add ihr
        simp_rw [Finset.sum_insert ha]; rw [intervalIntegral.integral_add (hint_i a) hrest, ih]
    rw [hsum_int Finset.univ] at hsum_all
    have hLHS_eq : ∑ i : Fin m, (starRingEnd ℂ (u R i) * z' R i - starRingEnd ℂ (u (-R) i) * z' (-R) i) =
        inner ℂ (u R) (z' R) - inner ℂ (u (-R)) (z' (-R)) := by
      rw [Finset.sum_sub_distrib]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hRHS_eq : (∫ t in (-R)..R, ∑ i : Fin m, (starRingEnd ℂ (u' t i) * z' t i +
          starRingEnd ℂ (u t i) * (Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) (z t)) i)) =
        (∫ t in (-R)..R, (inner ℂ (u' t) (z' t) + inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t)))) +
        ((ν ^ 2 : ℝ) : ℂ) * ∫ t in (-R)..R, inner ℂ (u t) (z t) := by
      have hi1 : IntervalIntegrable (fun t => inner ℂ (u' t) (z' t) +
          inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))) volume (-R) R := by
        refine (hcont_u'.inner hcont_z').intervalIntegrable (-R) R |>.add ?_
        have hrew : (fun t => inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))) =
            fun t => ∑ i : Fin m, ∑ j : Fin m,
              P.U t i j * (z t j * starRingEnd ℂ (u t i)) := by
          ext t; rw [EuclideanSpace.inner_eq_star_dotProduct]
          change ∑ i : Fin m, (∑ j : Fin m, P.U t i j * z t j) * starRingEnd ℂ (u t i) = _
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        have hsum_ii : ∀ (S : Finset (Fin m)) (g : Fin m → ℝ → ℂ),
            (∀ k ∈ S, IntervalIntegrable (g k) volume (-R) R) →
            IntervalIntegrable (fun t => ∑ k ∈ S, g k t) volume (-R) R := by
          intro S g hg; classical
          induction S using Finset.induction_on with
          | empty => simpa using intervalIntegrable_const (c := (0 : ℂ))
          | insert k s hk ih =>
            simp_rw [Finset.sum_insert hk]
            exact (hg k (Finset.mem_insert_self k s)).add
              (ih fun k' hk' => hg k' (Finset.mem_insert_of_mem hk'))
        exact hsum_ii Finset.univ _ fun i _ =>
          hsum_ii Finset.univ _ fun j _ =>
            (((P.entry_integrable i j).intervalIntegrable.continuousOn_mul
              (((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hcont_z).mul
                (Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_u))).continuousOn).congr
              fun t _ => by
                dsimp only [Pi.mul_apply, Function.comp_apply]
                change (z t).ofLp j * (starRingEnd ℂ) ((u t).ofLp i) * P.U t i j =
                  P.U t i j * ((z t).ofLp j * (starRingEnd ℂ) ((u t).ofLp i))
                ring)
      have hi2 : IntervalIntegrable (fun t => ((ν ^ 2 : ℝ) : ℂ) * inner ℂ (u t) (z t)) volume (-R) R :=
        (continuous_const.mul (hcont_u.inner hcont_z)).intervalIntegrable (-R) R
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Finset.sum_add_distrib, Finset.mul_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def]
      have hA : ∑ x : Fin m, (starRingEnd ℂ) ((u' t).ofLp x) * (z' t).ofLp x =
          ∑ x : Fin m, (z' t).ofLp x * (starRingEnd ℂ) ((u' t).ofLp x) :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      have hB : ∑ x : Fin m, (starRingEnd ℂ) ((u t).ofLp x) * (P.U t *ᵥ (z t).ofLp) x =
          ∑ x : Fin m, (P.U t *ᵥ (z t).ofLp) x * (starRingEnd ℂ) ((u t).ofLp x) :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      have hC : ∑ x : Fin m, (starRingEnd ℂ) ((u t).ofLp x) * ((ν : ℂ) ^ 2 * (z t).ofLp x) =
          ∑ x : Fin m, (ν : ℂ) ^ 2 * ((z t).ofLp x * (starRingEnd ℂ) ((u t).ofLp x)) :=
        Finset.sum_congr rfl fun x _ => by ring
      have hsplit_u : ∑ x : Fin m, (starRingEnd ℂ) ((u t).ofLp x) *
            ((Matrix.toEuclideanLin (P.U t + (ν ^ 2 : ℝ) • (1 : Mat m))) (z t)).ofLp x =
          ∑ x : Fin m, (starRingEnd ℂ) ((u t).ofLp x) * (P.U t *ᵥ (z t).ofLp) x +
          ∑ x : Fin m, (starRingEnd ℂ) ((u t).ofLp x) * ((ν : ℂ) ^ 2 * (z t).ofLp x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_add]; congr 1
        change ((P.U t + (ν ^ 2 : ℝ) • (1 : Mat m)) *ᵥ (z t).ofLp) x = _
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [Complex.real_smul, Complex.ofReal_pow]
      rw [hsplit_u, hA, hB, hC]
      change _ = ∑ i, (z' t).ofLp i * (starRingEnd ℂ) ((u' t).ofLp i) +
          ∑ i, (P.U t *ᵥ (z t).ofLp) i * (starRingEnd ℂ) ((u t).ofLp i) +
          ∑ i, (ν : ℂ) ^ 2 * ((z t).ofLp i * (starRingEnd ℂ) ((u t).ofLp i))
      ring
    rw [hLHS_eq, hRHS_eq] at hsum_all
    linear_combination -hsum_all
  -- Let `R → +∞`!
  have hbd_0 : Tendsto (fun R : ℝ => inner ℂ (u R) (z' R) - inner ℂ (u (-R)) (z' (-R))) atTop (𝓝 0) := by
    let Bv := Matrix.toEuclideanLin (rightCoeffB P (Complex.I * κ)) v
    let Bw := Matrix.toEuclideanLin (rightCoeffB P (Complex.I * ν)) w
    have hg1 : Tendsto (fun R : ℝ => ν * ‖Bv‖ * ‖Bw‖ * Real.exp (-(κ + ν) * R)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(κ + ν) < 0))).const_mul (ν * ‖Bv‖ * ‖Bw‖)
      simpa [mul_zero] using h
    have hg2 : Tendsto (fun R : ℝ => ν * ‖v‖ * ‖w‖ * Real.exp (-(κ + ν) * R)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(κ + ν) < 0))).const_mul (ν * ‖v‖ * ‖w‖)
      simpa [mul_zero] using h
    have h1 : Tendsto (fun R : ℝ => ‖inner ℂ (u R) (z' R)‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by
        filter_upwards [eventually_ge_atTop P.a] with R hR
        have huR : u R = (Real.exp (-κ * R) : ℂ) • Bv := (hu.2.2.2 R hR).1
        have hzR : z' R = ((-ν * Real.exp (-ν * R) : ℝ) : ℂ) • Bw := (hz.2.2.2 R hR).2
        rw [huR, hzR]
        refine (norm_inner_le_norm _ _).trans_eq ?_
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hν, abs_of_pos (Real.exp_pos _)]
        rw [show ν * Real.exp (-ν * R) * ‖Bw‖ = Real.exp (-ν * R) * (ν * ‖Bw‖) by ring,
          show Real.exp (-κ * R) * ‖Bv‖ * (Real.exp (-ν * R) * (ν * ‖Bw‖)) =
            ν * ‖Bv‖ * ‖Bw‖ * (Real.exp (-κ * R) * Real.exp (-ν * R)) by ring,
          ← Real.exp_add]
        congr 2; ring) hg1
    have h2 : Tendsto (fun R : ℝ => ‖inner ℂ (u (-R)) (z' (-R))‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by
        filter_upwards [eventually_ge_atTop P.a] with R hR
        have huL : u (-R) = (Real.exp (κ * (-R)) : ℂ) • v := (hu.2.2.1 (-R) (by linarith)).1
        have hzL : z' (-R) = ((ν * Real.exp (ν * (-R)) : ℝ) : ℂ) • w := (hz.2.2.1 (-R) (by linarith)).2
        rw [huL, hzL]
        refine (norm_inner_le_norm _ _).trans_eq ?_
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos hν, abs_of_pos (Real.exp_pos _)]
        rw [show ν * Real.exp (ν * (-R)) * ‖w‖ = Real.exp (ν * (-R)) * (ν * ‖w‖) by ring,
          show Real.exp (κ * (-R)) * ‖v‖ * (Real.exp (ν * (-R)) * (ν * ‖w‖)) =
            ν * ‖v‖ * ‖w‖ * (Real.exp (κ * (-R)) * Real.exp (ν * (-R))) by ring,
          ← Real.exp_add]
        congr 2; ring) hg2
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr h1).sub (tendsto_zero_iff_norm_tendsto_zero.mpr h2)
  have hconv_I : ∀ (f : ℝ → ℂ), Integrable f volume →
      Tendsto (fun R : ℝ => ∫ t in (-R)..R, f t) atTop (𝓝 (∫ t : ℝ, f t)) := fun f hf => by
    have hind : ∀ R : ℝ, 0 ≤ R → ∫ t in (-R)..R, f t = ∫ t : ℝ, (Set.Ioc (-R) R).indicator f t :=
      fun R hR => by rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
    refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
      (Eventually.of_forall fun R => hf.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun R => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Set.Ioc (-R) R
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
      hf.norm
      (Eventually.of_forall fun t => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop |t|] with R hR
        have hmem : t ∈ Set.Ioc (-R) R := ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hR.le⟩
        rw [Set.indicator_of_mem hmem]))).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (hind R hR).symm)
  have hint_form : Integrable (fun t : ℝ =>
      inner ℂ (u' t) (z' t) + inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))) volume := by
    have h1 : Integrable (fun t : ℝ => inner ℂ (u' t) (z' t)) volume :=
      memLp_vec_integrable_inner (hdu ▸ hu.1.2.2) (hdz ▸ hz.1.2.2)
    have h2 : Integrable (fun t : ℝ => inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))) volume := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))) volume := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
        have hfn : (fun t : ℝ => (∑ j : Fin m, P.U t i j * z t j) * star (u t i)) =
            fun t => ∑ j : Fin m, P.U t i j * (z t j * star (u t i)) := by
          ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        change AEStronglyMeasurable (fun t => (∑ j : Fin m, P.U t i j * z t j) * star (u t i)) volume
        rw [hfn]
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
          (P.measurable i j).mul (((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hcont_z).mul
            (Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_u))).aestronglyMeasurable
      have hdom2 : Integrable (fun t : ℝ => P.M * (‖u t‖ * ‖z t‖)) volume :=
        (hu.1.2.1.norm.integrable_mul hz.1.2.1.norm).const_mul P.M
      refine hdom2.mono' hmeas (Eventually.of_forall fun t => ?_)
      calc ‖inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))‖
          ≤ ‖u t‖ * ‖Matrix.toEuclideanLin (P.U t) (z t)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u t‖ * (P.M * ‖z t‖) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (P.U t)).toContinuousLinearMap (z t)).trans
              (mul_le_mul_of_nonneg_right (P.bound t) (norm_nonneg _))) (norm_nonneg _)
        _ = P.M * (‖u t‖ * ‖z t‖) := by ring
    exact h1.add h2
  have hint_in : Integrable (fun t : ℝ => inner ℂ (u t) (z t)) volume :=
    memLp_vec_integrable_inner hu.1.2.1 hz.1.2.1
  have hL_lim : Tendsto (fun R : ℝ =>
      ∫ t in (-R)..R, (inner ℂ (u' t) (z' t) + inner ℂ (u t) (Matrix.toEuclideanLin (P.U t) (z t))))
      atTop (𝓝 (lineForm P u z)) := by
    simpa [lineForm, hdu, hdz] using hconv_I _ hint_form
  have hR_lim : Tendsto (fun R : ℝ =>
      (inner ℂ (u R) (z' R) - inner ℂ (u (-R)) (z' (-R))) -
        ((ν ^ 2 : ℝ) : ℂ) * ∫ t in (-R)..R, inner ℂ (u t) (z t))
      atTop (𝓝 (-((ν ^ 2 : ℝ) : ℂ) * lineInner u z)) := by
    have h := hbd_0.sub ((hconv_I _ hint_in).const_mul ((ν ^ 2 : ℝ) : ℂ))
    simpa [lineInner, zero_sub] using h
  exact tendsto_nhds_unique (hL_lim.congr' (by
    filter_upwards [eventually_ge_atTop P.a] with R hR
    exact hIBP R hR)) hR_lim

/-- Theorem `thm:direct`: every bounded compactly supported measurable Hermitian matrix potential
`U` satisfies `ℬ(U, 0)` (equation `eq:family` with `δ = 0`). -/
theorem direct_trace_family {m : ℕ} (P : MatrixPotential m) : HasFamily P 0 := by
  classical
  refine ⟨le_rfl, ?_⟩
  let K : Finset ℝ := (finite_upper_zeros P).toFinset
  let r (κ : ℝ) : ℕ :=
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ))))
  have hK_pos : ∀ κ ∈ K, 0 < κ := fun κ hκ => ((finite_upper_zeros P).mem_toFinset.mp hκ).1
  -- For each `κ ∈ K`, choose an `L²`-orthonormal basis of `ℒ_κ`.
  have hbasis : ∀ κ ∈ K, ∃ v : Fin (r κ) → Vec m,
      (∀ i, Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)) (v i) = 0) ∧
      (∀ i j, lineInner (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) (v i))
                        (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) (v j)) =
        if i = j then 1 else 0) := by
    intro κ hκ
    have hκ_pos : 0 < κ := hK_pos κ hκ
    let H := LinearMap.ker (Matrix.toEuclideanLin (rightCoeffA P (Complex.I * κ)))
    have hmem : ∀ v : H, MemLp (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v.1) 2 volume :=
      fun v => (isLineTrial_of_ker P hκ_pos v.2).1.2.1
    let toL2 : H →ₗ[ℂ] Lp (Vec m) 2 volume :=
      { toFun := fun v => (hmem v).toLp _
        map_add' := fun v₁ v₂ => by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmem (v₁ + v₂)), Lp.coeFn_add (hmem v₁ |>.toLp _) (hmem v₂ |>.toLp _),
            MemLp.coeFn_toLp (hmem v₁), MemLp.coeFn_toLp (hmem v₂)]
            with x hx hadd h1 h2
          rw [hx, hadd, Pi.add_apply, h1, h2]; exact map_add _ v₁.1 v₂.1
        map_smul' := fun c v => by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmem (c • v)), Lp.coeFn_smul c ((hmem v).toLp _),
            MemLp.coeFn_toLp (hmem v)]
            with x hx hsm h1
          simp only [RingHom.id_apply]
          rw [hx, hsm, Pi.smul_apply, h1]; exact map_smul _ c v.1 }
    have htoL2_inj : Function.Injective toL2 := (injective_iff_map_eq_zero toL2).mpr fun v h0 => by
      apply Subtype.ext
      have hae : (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v.1) =ᵐ[volume] 0 := by
        filter_upwards [MemLp.coeFn_toLp (hmem v), (h0 ▸ Lp.coeFn_zero (Vec m) 2 volume)] with x hx hz
        exact hx.symm.trans hz
      have hcont : Continuous (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v.1) :=
        (isLineTrial_of_ker P hκ_pos v.2).1.1.continuous
      have heq0 : (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) v.1) = 0 :=
        Continuous.ae_eq_iff_eq volume hcont continuous_const |>.mp hae
      have hl := congr_fun heq0 (-P.a)
      have hle_eq : (Matrix.toEuclideanLin (solM P (Complex.I * κ) (-P.a))) v.1 =
          (Real.exp (κ * (-P.a)) : ℂ) • v.1 := ((isLineTrial_of_ker P hκ_pos v.2).2.2.1 (-P.a) le_rfl).1
      rw [hle_eq] at hl
      exact (smul_eq_zero.mp hl).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    let S : Submodule ℂ (Lp (Vec m) 2 volume) := LinearMap.range toL2
    have hdimS : Module.finrank ℂ S = r κ := LinearMap.finrank_range_of_inj htoL2_inj
    let ob : OrthonormalBasis (Fin (r κ)) ℂ S := (stdOrthonormalBasis ℂ S).reindex (finCongr hdimS)
    have hex_v : ∀ i : Fin (r κ), ∃ v : H, toL2 v = (ob i).1 := fun i => (ob i).2
    choose vv hvv using hex_v
    refine ⟨fun i => (vv i).1, fun i => (vv i).2, fun i j => ?_⟩
    have hinner : lineInner (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) (vv i).1)
                            (fun x => Matrix.toEuclideanLin (solM P (Complex.I * κ) x) (vv j).1) =
        inner ℂ (toL2 (vv i)) (toL2 (vv j)) := by
      rw [L2.inner_def]; unfold lineInner
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hmem (vv i)), MemLp.coeFn_toLp (hmem (vv j))] with x hx1 hx2
      change inner ℂ _ _ = inner ℂ (((hmem (vv i)).toLp _) x) (((hmem (vv j)).toLp _) x)
      rw [hx1, hx2]
    rw [hinner, hvv i, hvv j]
    exact (orthonormal_iff_ite.mp ob.orthonormal) i j
  choose bvec hb_ker hb_orth using fun κ : K => hbasis κ.1 κ.2
  -- Flatten `Σ κ : K, Fin (r κ)` sorted by decreasing `κ`.
  let Ksort : List ℝ := K.toList.mergeSort (fun a b => decide (b ≤ a))
  have hKsort_pw : Ksort.Pairwise (fun a b => b ≤ a) :=
    (List.pairwise_mergeSort (l := K.toList) (le := fun a b => decide (b ≤ a))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b a)).imp
      fun h => of_decide_eq_true h
  have hKsort_mem : ∀ κ, κ ∈ Ksort ↔ κ ∈ K := fun κ => by
    rw [(List.mergeSort_perm K.toList _).mem_iff, Finset.mem_toList]
  have hKsort_nd : Ksort.Nodup :=
    (List.mergeSort_perm K.toList _).nodup_iff.mpr K.nodup_toList
  -- Build flat list of `(κ, i)` pairs with `κ ∈ K` and `i ∈ Fin (r κ)`.
  let pairs : List (Σ κ : K, Fin (r κ.1)) :=
    Ksort.flatMap fun κ =>
      if h : κ ∈ K then (List.finRange (r κ)).map fun i => ⟨⟨κ, h⟩, i⟩ else []
  let N := pairs.length
  let pairAt (j : Fin N) : Σ κ : K, Fin (r κ.1) := pairs[j.val]'j.isLt
  let f (j : Fin N) (x : ℝ) : Vec m :=
    Matrix.toEuclideanLin (solM P (Complex.I * (pairAt j).1.1) x) (bvec (pairAt j).1 (pairAt j).2)
  let α (j : Fin N) : ℝ := (pairAt j).1.1
  have hpairs_pw : pairs.Pairwise (fun p q => q.1.1 ≤ p.1.1) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun κ _ => by
      split_ifs with h
      · rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ => le_rfl
      · exact List.Pairwise.nil,
      hKsort_pw.imp fun {a b} hab x hx y hy => by
        split_ifs at hx with ha
        · split_ifs at hy with hb
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
            exact hab
          · simp at hy
        · simp at hx⟩
  have hα_anti : Antitone α := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpairs_pw i.val j.val i.isLt j.isLt hlt
  have hpair_nd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun κ _ => by
      split_ifs with h
      · exact (List.nodup_finRange (r κ)).map fun a b heq =>
          Fin.ext (by simpa using congr_arg (fun p : Σ c : K, Fin (r c.1) => p.2.val) heq)
      · exact List.nodup_nil,
      hKsort_nd.imp fun {a b} hab x hx hy => by
        by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
        · simp only [ha, hb, ↓reduceDIte] at hx hy
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hy
          exact hab (congr_arg (fun p : Σ c : K, Fin (r c.1) => p.1.1) heq).symm
        · simp [hb] at hy
        · simp [ha] at hx
        · simp [ha] at hx⟩
  have horth : ∀ i j : Fin N, lineInner (f i) (f j) = if i = j then 1 else 0 := by
    intro i j
    by_cases hκ_eq : (pairAt i).1 = (pairAt j).1
    · have hij_iff : i = j ↔ (pairAt i).2.val = (pairAt j).2.val := by
        constructor
        · intro h; subst h; rfl
        · intro hv
          have hp_eq : pairAt i = pairAt j := by
            rcases hpi : pairAt i with ⟨ci, ii⟩
            rcases hpj : pairAt j with ⟨cj, ij⟩
            rw [hpi, hpj] at hκ_eq hv; dsimp at hκ_eq hv
            subst hκ_eq; have : ii = ij := Fin.ext hv; subst this; rfl
          exact List.nodup_iff_injective_getElem.mp hpair_nd hp_eq
      rcases hpi : pairAt i with ⟨ci, ii⟩
      rcases hpj : pairAt j with ⟨cj, ij⟩
      rw [hpi, hpj] at hκ_eq; dsimp at hκ_eq; subst hκ_eq
      have hfi : f i = fun x => Matrix.toEuclideanLin (solM P (Complex.I * ci.1) x) (bvec ci ii) := by
        funext x; dsimp only [f]; rw [hpi]
      have hfj : f j = fun x => Matrix.toEuclideanLin (solM P (Complex.I * ci.1) x) (bvec ci ij) := by
        funext x; dsimp only [f]; rw [hpj]
      rw [hfi, hfj, hb_orth ci ii ij]
      by_cases he : i = j
      · have hv := hij_iff.mp he; rw [hpi, hpj] at hv; simp only [he, ↓reduceIte]; rw [ite_eq_left (Fin.ext hv)]
      · have hv : ii ≠ ij := fun h' => he (hij_iff.mpr (by rw [hpi, hpj]; exact congr_arg Fin.val h'))
        simp [he, hv]
    · have hij : i ≠ j := fun h => hκ_eq (by rw [h])
      have hne_val : (pairAt i).1.1 ≠ (pairAt j).1.1 := fun h => hκ_eq (Subtype.ext h)
      have h1 := lineForm_of_ker P (hK_pos _ (pairAt i).1.2) (hK_pos _ (pairAt j).1.2)
        (hb_ker (pairAt i).1 (pairAt i).2) (hb_ker (pairAt j).1 (pairAt j).2)
      have h2 := lineForm_of_ker P (hK_pos _ (pairAt j).1.2) (hK_pos _ (pairAt i).1.2)
        (hb_ker (pairAt j).1 (pairAt j).2) (hb_ker (pairAt i).1 (pairAt i).2)
      -- Hermitian symmetry: `lineForm P (f i) (f j) = conj (lineForm P (f j) (f i))`.
      have hsymm : lineForm P (f i) (f j) = starRingEnd ℂ (lineForm P (f j) (f i)) := by
        unfold lineForm
        have hint : Integrable (fun x : ℝ => inner ℂ (deriv (f j) x) (deriv (f i) x) +
            inner ℂ (f j x) (Matrix.toEuclideanLin (P.U x) (f i x))) volume := by
          have hi := isLineTrial_of_ker P (hK_pos _ (pairAt i).1.2) (hb_ker (pairAt i).1 (pairAt i).2)
          have hj := isLineTrial_of_ker P (hK_pos _ (pairAt j).1.2) (hb_ker (pairAt j).1 (pairAt j).2)
          refine (memLp_vec_integrable_inner hj.1.2.2 hi.1.2.2).add ?_
          have hdom := (hj.1.2.1.norm.integrable_mul hi.1.2.1.norm).const_mul P.M
          have hmeas : AEStronglyMeasurable (fun x : ℝ =>
              inner ℂ (f j x) (Matrix.toEuclideanLin (P.U x) (f i x))) volume := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => ?_
            have hfn : (fun x : ℝ => (∑ b : Fin m, P.U x a b * f i x b) * star (f j x a)) =
                fun x => ∑ b : Fin m, P.U x a b * (f i x b * star (f j x a)) := by
              ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
            change AEStronglyMeasurable (fun x => (∑ b : Fin m, P.U x a b * f i x b) * star (f j x a)) volume
            rw [hfn]
            exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ =>
              (P.measurable a b).mul ((((EuclideanSpace.proj (𝕜 := ℂ) b).continuous.comp hi.1.1.continuous).mul
                (Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp hj.1.1.continuous))).aestronglyMeasurable)
          refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
          calc ‖inner ℂ (f j x) (Matrix.toEuclideanLin (P.U x) (f i x))‖
              ≤ ‖f j x‖ * ‖Matrix.toEuclideanLin (P.U x) (f i x)‖ := norm_inner_le_norm _ _
            _ ≤ ‖f j x‖ * (P.M * ‖f i x‖) := mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (P.bound x) (norm_nonneg _))) (norm_nonneg _)
            _ = P.M * (‖f j x‖ * ‖f i x‖) := by ring
        have hcc := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
        symm
        change (starRingEnd ℂ) (∫ x, inner ℂ (deriv (f j) x) (deriv (f i) x) +
            inner ℂ (f j x) (Matrix.toEuclideanLin (P.U x) (f i x))) = _
        refine hcc.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
        dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
        rw [map_add]
        congr 1
        · exact inner_conj_symm _ _
        · have hU : inner ℂ (Matrix.toEuclideanLin (P.U x) (f i x)) (f j x) =
              inner ℂ (f i x) (Matrix.toEuclideanLin (P.U x) (f j x)) := by
            have := inner_conjTranspose_mul_eq (P.U x) (1 : Mat m) (f i x) (f j x)
            rw [P.hermitian x, Matrix.mul_one] at this
            simpa using this.symm
          exact (inner_conj_symm _ _).trans hU
      have hin_symm : starRingEnd ℂ (lineInner (f j) (f i)) = lineInner (f i) (f j) := by
        unfold lineInner
        have hi := isLineTrial_of_ker P (hK_pos _ (pairAt i).1.2) (hb_ker (pairAt i).1 (pairAt i).2)
        have hj := isLineTrial_of_ker P (hK_pos _ (pairAt j).1.2) (hb_ker (pairAt j).1 (pairAt j).2)
        have hcc := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
          (memLp_vec_integrable_inner hj.1.2.1 hi.1.2.1)).symm
        change (starRingEnd ℂ) (∫ x, inner ℂ (f j x) (f i x)) = ∫ x, inner ℂ (f i x) (f j x)
        refine hcc.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
        simp only [Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe, inner_conj_symm, f]
      change lineForm P (f i) (f j) = -(((pairAt j).1.1 ^ 2 : ℝ) : ℂ) * lineInner (f i) (f j) at h1
      change lineForm P (f j) (f i) = -(((pairAt i).1.1 ^ 2 : ℝ) : ℂ) * lineInner (f j) (f i) at h2
      rw [h1, h2, map_mul, map_neg, Complex.conj_ofReal, hin_symm] at hsymm
      have hsq_ne : -(((pairAt j).1.1 ^ 2 : ℝ) : ℂ) - (-(((pairAt i).1.1 ^ 2 : ℝ) : ℂ)) ≠ 0 := by
        intro h0
        have : (pairAt i).1.1 ^ 2 = (pairAt j).1.1 ^ 2 := by
          have := Complex.ofReal_injective (by linear_combination h0 : (((pairAt i).1.1 ^ 2 : ℝ) : ℂ) = ((pairAt j).1.1 ^ 2 : ℝ))
          exact this
        have h1p := hK_pos _ (pairAt i).1.2
        have h2p := hK_pos _ (pairAt j).1.2
        exact hne_val (by nlinarith)
      have hzero : lineInner (f i) (f j) = 0 :=
        (mul_eq_zero.mp (by linear_combination hsymm)).resolve_left hsq_ne
      simp [hij, hzero]
  have hsum_α : ∑ j : Fin N, α j = ∑ κ ∈ K, (r κ : ℝ) * κ := by
    have hlist : (pairs.map fun p => p.1.1).sum = ∑ κ ∈ K, (r κ : ℝ) * κ := by
      rw [show pairs.map (fun p => p.1.1) = Ksort.flatMap fun κ =>
          (if h : κ ∈ K then List.replicate (r κ) κ else []) by
        simp only [pairs, List.map_flatMap]
        congr 1; funext κ; split_ifs with h
        · rw [List.map_map]
          change List.map (fun _ => κ) (List.finRange (r κ)) = List.replicate (r κ) κ
          rw [List.map_const', List.length_finRange]
        · simp]
      have hsum_flat : ∀ (L : List ℝ) (g : ℝ → List ℝ),
          (L.flatMap g).sum = (L.map fun x => (g x).sum).sum := by
        intro L g; induction L with
        | nil => simp
        | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [hsum_flat]
      have hterm : ∀ κ ∈ Ksort,
          (if h : κ ∈ K then List.replicate (r κ) κ else []).sum = (r κ : ℝ) * κ := by
        intro κ hκ; simp [(hKsort_mem κ).mp hκ, List.sum_replicate]
      rw [List.map_congr_left hterm]
      have : (Ksort.map fun κ => (r κ : ℝ) * κ).sum = ∑ κ ∈ Ksort.toFinset, (r κ : ℝ) * κ :=
        (List.sum_toFinset _ hKsort_nd).symm
      rw [this]; congr 1; ext κ; simp [hKsort_mem]
    have hlhs : ∑ j : Fin N, α j = (pairs.map fun p => p.1.1).sum := by
      rw [← List.sum_ofFn]
      have : List.ofFn α = pairs.map (fun p => p.1.1) := by
        apply List.ext_getElem (by simp [N])
        intro i h1 h2; simp [α, pairAt]
      rw [this]
    rw [hlhs, hlist]
  refine ⟨N, f, α,
    fun i => (isLineTrial_of_ker P (hK_pos _ (pairAt i).1.2) (hb_ker (pairAt i).1 (pairAt i).2)).1,
    horth, fun i => hK_pos _ (pairAt i).1.2, hα_anti, ?_, ?_⟩
  · -- Quadratic form equality: `q_U[∑ c_i f_i] = -∑ α_i² |c_i|²`!
    intro c
    have htr : ∀ i, IsLineTrial (f i) :=
      fun i => (isLineTrial_of_ker P (hK_pos _ (pairAt i).1.2) (hb_ker (pairAt i).1 (pairAt i).2)).1
    have hderiv_sum : ∀ x, deriv (fun t => ∑ i : Fin N, c i • f i t) x =
        ∑ i : Fin N, c i • deriv (f i) x := fun x => by
      have hd : ∀ i : Fin N, HasDerivAt (fun t => c i • f i t) (c i • deriv (f i) x) x :=
        fun i => ((htr i).1.differentiable (by norm_num) x).hasDerivAt.const_smul (c i)
      exact (HasDerivAt.fun_sum fun i _ => hd i).deriv
    have hq_eq : lineQuad P (fun x => ∑ i : Fin N, c i • f i x) =
        (∑ i : Fin N, ∑ j : Fin N, (starRingEnd ℂ (c i) * c j) * lineForm P (f i) (f j)).re := by
      have hre_pt : ∀ x, ‖deriv (fun t => ∑ i : Fin N, c i • f i t) x‖ ^ 2 +
            (inner ℂ (∑ i : Fin N, c i • f i x)
              (Matrix.toEuclideanLin (P.U x) (∑ j : Fin N, c j • f j x))).re =
          (∑ i : Fin N, ∑ j : Fin N, (starRingEnd ℂ (c i) * c j) *
            (inner ℂ (deriv (f i) x) (deriv (f j) x) +
              inner ℂ (f i x) (Matrix.toEuclideanLin (P.U x) (f j x)))).re := fun x => by
        rw [hderiv_sum x]
        have h1 : ((‖∑ i : Fin N, c i • deriv (f i) x‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : Fin N, ∑ j : Fin N, (starRingEnd ℂ (c i) * c j) * inner ℂ (deriv (f i) x) (deriv (f j) x) := by
          rw [Complex.ofReal_pow,
            show (↑‖∑ i : Fin N, c i • deriv (f i) x‖ : ℂ) ^ 2 =
              inner ℂ (∑ i : Fin N, c i • deriv (f i) x) (∑ i : Fin N, c i • deriv (f i) x) from
              (inner_self_eq_norm_sq_to_K (E := Vec m) (𝕜 := ℂ) _).symm,
            sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left, inner_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]; ring
        have h2 : inner ℂ (∑ i : Fin N, c i • f i x)
              (Matrix.toEuclideanLin (P.U x) (∑ j : Fin N, c j • f j x)) =
            ∑ i : Fin N, ∑ j : Fin N, (starRingEnd ℂ (c i) * c j) *
              inner ℂ (f i x) (Matrix.toEuclideanLin (P.U x) (f j x)) := by
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left, inner_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_smul, inner_smul_right]; ring
        have h1re := congr_arg Complex.re h1
        simp only [Complex.ofReal_re] at h1re
        rw [h1re, h2, ← Complex.add_re, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have hint_ij : ∀ i j : Fin N, Integrable (fun x : ℝ =>
          inner ℂ (deriv (f i) x) (deriv (f j) x) +
            inner ℂ (f i x) (Matrix.toEuclideanLin (P.U x) (f j x))) volume := fun i j => by
        refine (memLp_vec_integrable_inner (htr i).2.2 (htr j).2.2).add ?_
        have hdom := ((htr i).2.1.norm.integrable_mul (htr j).2.1.norm).const_mul P.M
        have hmeas : AEStronglyMeasurable (fun x : ℝ =>
            inner ℂ (f i x) (Matrix.toEuclideanLin (P.U x) (f j x))) volume := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => ?_
          have hfn : (fun x : ℝ => (∑ b : Fin m, P.U x a b * f j x b) * star (f i x a)) =
              fun x => ∑ b : Fin m, P.U x a b * (f j x b * star (f i x a)) := by
            ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
          change AEStronglyMeasurable (fun x => (∑ b : Fin m, P.U x a b * f j x b) * star (f i x a)) volume
          rw [hfn]
          exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ =>
            (P.measurable a b).mul ((((EuclideanSpace.proj (𝕜 := ℂ) b).continuous.comp (htr j).1.continuous).mul
              (Complex.continuous_conj.comp ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp (htr i).1.continuous))).aestronglyMeasurable)
        refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
        calc ‖inner ℂ (f i x) (Matrix.toEuclideanLin (P.U x) (f j x))‖
            ≤ ‖f i x‖ * ‖Matrix.toEuclideanLin (P.U x) (f j x)‖ := norm_inner_le_norm _ _
          _ ≤ ‖f i x‖ * (P.M * ‖f j x‖) := mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (P.bound x) (norm_nonneg _))) (norm_nonneg _)
          _ = P.M * (‖f i x‖ * ‖f j x‖) := by ring
      have hcomm := Complex.reCLM.integral_comp_comm
        (integrable_sum' Finset.univ _ fun i _ =>
          integrable_sum' Finset.univ _ fun j _ => (hint_ij i j).const_mul (starRingEnd ℂ (c i) * c j))
      simp only [Complex.reCLM_apply] at hcomm
      unfold lineQuad
      rw [integral_congr_ae (Eventually.of_forall hre_pt), hcomm]
      congr 1
      rw [integral_sum' Finset.univ _ fun i _ => integrable_sum' Finset.univ _ fun j _ => (hint_ij i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sum' Finset.univ _ fun j _ => (hint_ij i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    rw [hq_eq]
    have hdiag : ∑ i : Fin N, ∑ j : Fin N, (starRingEnd ℂ (c i) * c j) * lineForm P (f i) (f j) =
        -((∑ i : Fin N, α i ^ 2 * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ i j : Fin N, lineForm P (f i) (f j) =
          if i = j then -((α i ^ 2 : ℝ) : ℂ) else 0 := fun i j => by
        rw [lineForm_of_ker P (hK_pos _ (pairAt i).1.2) (hK_pos _ (pairAt j).1.2)
          (hb_ker (pairAt i).1 (pairAt i).2) (hb_ker (pairAt j).1 (pairAt j).2)]
        change -(((α j ^ 2 : ℝ) : ℂ)) * lineInner (f i) (f j) = _
        rw [horth i j]; by_cases hij : i = j <;> simp [hij]
      simp_rw [hterm]
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji.symm]) (fun h => absurd (Finset.mem_univ i) h)]
      simp only [↓reduceIte, mul_neg, neg_inj]
      rw [mul_comm (starRingEnd ℂ (c i)) (c i), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hdiag, Complex.neg_re, Complex.ofReal_re]
  · -- Trace bound from `half_plane_max_estimate`!
    rw [add_zero, hsum_α]; exact half_plane_max_estimate P

/-- Theorem `thm:trace`: trace comparison `4 R_Ω(L) ≥ -I(U)` from Theorem `thm:direct` and
Lemma `lem:termwise`. -/
theorem trace_comparison {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {P : MatrixPotential m} {L : ℝ}
    (T : (ℝ → Vec m) →ₗ[ℂ] L2 Ω)
    (hH1 : ∀ f, IsLineTrial f → T f ∈ H1 Ω)
    (hnorm : ∀ f, IsLineTrial f → ‖T f‖ ^ 2 ≤ lineNormSq f)
    (hform : ∀ f, IsLineTrial f →
      (neumannEnergy Ω (T f)).toReal - L * ‖T f‖ ^ 2 ≤ lineQuad P f) :
    ENNReal.ofReal (-P.traceIntegral.re) ≤ ENNReal.ofReal 4 * neumannRieszMean Ω L := by
  simpa using termwise_trace_comparison T hH1 hnorm hform (direct_trace_family P)

end NeumannHalfOrder
