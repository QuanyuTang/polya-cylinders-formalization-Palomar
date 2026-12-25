module

public import Mathlib
public import FunctionSpaces.Domains.Spectral.NeumannEigenbasis
public import NeumannHalfOrder.Defs

/-!
# Neumann eigenbasis, variational comparison, and separation by test functions

This module bridges `NeumannHalfOrder.Defs` to `mario-ullrich/Lean-FunctionSpaces`
(`Rd.BoundedLipschitzDomain.neumannCompactEmbedding`, `neumannEigenvalue`,
`neumannEigenfunction_weak`, `exists_neumannEigenvalue_eq_zero`), and proves:
* `ae_eq_zero_of_integral_test_eq_zero`: separation by test functions (Lemma `lem:test`).
* `exists_monotone_equiv_nat`: enumerating a countably infinite index type with nonnegative
  values and finite sublevel sets into a nondecreasing sequence indexed by `ℕ`
  (Lemma `lem:enumerate`).
* `NeumannEigenbasis Ω`: an ordered Hilbert basis `(e_j)_{j ∈ ℕ}` of `L²(Ω; ℂ)` with
  nondecreasing eigenvalues `0 = μ_0 ≤ μ_1 ≤ ⋯` and weak eigenfunctions `e_j ∈ H¹(Ω)`.
* `NeumannEigenbasis.finite_projection_le` and `rayleigh_ge_of_orth` (Lemma `lem:projection`).
* `NeumannEigenbasis.neumannEigenvalue_eq`: `neumannEigenvalue Ω j = ENNReal.ofReal (B.eig j)`
  (Lemma `lem:variational`).
* `exists_neumannEigenbasis`: existence for every `d ≥ 1` and nonempty bounded Lipschitz open set `Ω`.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology LineDeriv Distributions

namespace NeumannHalfOrder

/-- Helper: `L²(G)` norm of a real function `f` equals `√(∫_G f²)`. -/
lemma norm_toLp_real_eq_sqrt {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict G)) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x in G, f x ^ 2) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x in G, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]; simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans (Real.sq_sqrt
    (integral_nonneg fun _ => sq_nonneg _)).symm)

/-- Helper: `ENNReal.ofReal (‖x‖ ^ 2) = (‖x‖₊ : ℝ≥0∞) ^ 2`. -/
private lemma ofReal_norm_sq_eq_nnnorm_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal (‖x‖ ^ 2) = (‖x‖₊ : ℝ≥0∞) ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

/-- Helper: linearity of Bochner integral over finite sums. -/
private lemma integrable_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := integrable_sum' t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Helper: `(starRingEnd ℂ) z * z = (‖z‖ ^ 2 : ℂ)`. -/
private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Helper: `‖u‖² = (⟪u, u⟫_ℂ).re` for complex inner product spaces. -/
private lemma inner_self_re_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u : E) :
    (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
  have h : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h, Complex.ofReal_re]

/-- Lemma `lem:test`: if `G ⊂ ℝ^d` is bounded and open, and `z ∈ L²(G; ℂ)` satisfies
`∫_G z ψ = 0` for all `ψ ∈ C_c^∞(G; ℂ)`, then `z = 0` in `L²(G; ℂ)`. -/
theorem ae_eq_zero_of_integral_test_eq_zero {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG_open : IsOpen G) (hG_bdd : Bornology.IsBounded G) {z : L2 G}
    (hz : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℂ, TestFunction G ψ → ∫ x in G, z x * ψ x = 0) :
    z = 0 := by
  have hG_meas : MeasurableSet G := hG_open.measurableSet
  have hG_fin : volume G < ⊤ := hG_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG_fin⟩
  have hz_int : IntegrableOn z G volume := (Lp.memLp z).integrable one_le_two
  -- First show `∫_A z = 0` for every measurable `A ⊆ G`.
  have hset_zero : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → A ⊆ G →
      ∫ x in A, z x = 0 := by
    intro A hA hAG
    have hA_fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono hAG) hG_fin
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    set δ : ℝ := (ε / (‖z‖ + 1)) ^ 2
    have hδ : 0 < δ := by positivity
    obtain ⟨K, hKA, hK_comp, hAK⟩ :=
      hA.exists_isCompact_sdiff_lt hA_fin.ne (ENNReal.ofReal_pos.mpr (by linarith : 0 < δ / 2)).ne'
    obtain ⟨O', hAO', hO'_open, _, hO'A⟩ :=
      hA.exists_isOpen_sdiff_lt hA_fin.ne (ENNReal.ofReal_pos.mpr (by linarith : 0 < δ / 2)).ne'
    set O : Set (EuclideanSpace ℝ (Fin d)) := O' ∩ G
    have hO_open : IsOpen O := hO'_open.inter hG_open
    have hAO : A ⊆ O := Set.subset_inter hAO' hAG
    have hOG : O ⊆ G := Set.inter_subset_right
    have hOK_lt : volume (O \ K) < ENNReal.ofReal δ := by
      have hsub : O \ K ⊆ (O' \ A) ∪ (A \ K) := fun x ⟨hxO, hxK⟩ =>
        (em (x ∈ A)).elim (fun hxA => Or.inr ⟨hxA, hxK⟩) (fun hxA => Or.inl ⟨hxO.1, hxA⟩)
      calc volume (O \ K)
          ≤ volume ((O' \ A) ∪ (A \ K)) := measure_mono hsub
        _ ≤ volume (O' \ A) + volume (A \ K) := measure_union_le _ _
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hO'A hAK
        _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    -- Smooth cutoff `ψ : ℝ^d → [0, 1]` equal to `1` on `K` with `tsupport ψ ⊆ O ⊆ G`.
    have hex_cutoff : ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) := by
      choose r hr_pos hr_sub using fun x : K =>
        Metric.isOpen_iff.mp hO_open x.1 (hKA.trans hAO x.2)
      obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x / 2))
        (fun x => Metric.isOpen_ball)
        (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hr_pos ⟨x, hx⟩])⟩)
      let bump (x : K) : ContDiffBump (x.1 : EuclideanSpace ℝ (Fin d)) :=
        ⟨r x / 2, 3 * r x / 4, by linarith [hr_pos x], by linarith [hr_pos x]⟩
      let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => 1 - ∏ x ∈ s, (1 - bump x y)
      refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
      · have hprod_cd : ∀ t : Finset K, ContDiff ℝ (⊤ : ℕ∞) (fun y => ∏ x ∈ t, (1 - bump x y)) := by
          intro t
          classical
          induction t using Finset.induction_on with
          | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ => (1 : ℝ)))
          | insert a t ha ih =>
            have : (fun y => ∏ x ∈ insert a t, (1 - bump x y)) =
                fun y => (1 - bump a y) * ∏ x ∈ t, (1 - bump x y) := by
              ext y; exact Finset.prod_insert ha
            rw [this]
            exact (contDiff_const.sub (bump a).contDiff).mul ih
        exact contDiff_const.sub (hprod_cd s)
      · refine HasCompactSupport.of_support_subset_isCompact
          (s.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (3 * r x / 4)) fun y hy => ?_
        simp only [Function.mem_support, ψ, ne_eq, sub_eq_zero] at hy
        by_contra hnot; apply hy
        refine (Finset.prod_eq_one fun x hx => ?_).symm
        have hdist : 3 * r x / 4 ≤ dist y x.1 :=
          not_lt.mp fun hlt => hnot (Set.mem_biUnion hx (Metric.mem_closedBall.mpr hlt.le))
        rw [(bump x).zero_of_le_dist hdist, sub_zero]
      · refine (closure_minimal (fun y hy => ?_)
          (isClosed_biUnion_finset (s := s) fun x _ => Metric.isClosed_closedBall)).trans
          (Set.iUnion₂_subset fun x _ =>
            (Metric.closedBall_subset_ball (show 3 * r x / 4 < r x by linarith [hr_pos x])).trans
              (hr_sub x))
        simp only [Function.mem_support, ψ, ne_eq, sub_eq_zero] at hy
        by_contra hnot; apply hy
        refine (Finset.prod_eq_one fun x hx => ?_).symm
        have hdist : 3 * r x / 4 ≤ dist y x.1 :=
          not_lt.mp fun hlt => hnot (Set.mem_biUnion hx (Metric.mem_closedBall.mpr hlt.le))
        rw [(bump x).zero_of_le_dist hdist, sub_zero]
      · intro y
        have hprod_nn : 0 ≤ ∏ x ∈ s, (1 - bump x y) :=
          Finset.prod_nonneg fun x _ => sub_nonneg.mpr (bump x).le_one
        have hprod_le : ∏ x ∈ s, (1 - bump x y) ≤ 1 := by
          have haux : ∀ t : Finset _, ∏ x ∈ t, (1 - bump x y) ≤ 1 := fun t => by
            classical
            induction t using Finset.induction_on with
            | empty => simp
            | insert a u ha ih =>
              rw [Finset.prod_insert ha]
              have h1 : 0 ≤ 1 - bump a y := sub_nonneg.mpr (bump a).le_one
              have h2 : 1 - bump a y ≤ 1 := sub_le_self 1 (bump a).nonneg
              have h3 : 0 ≤ ∏ x ∈ u, (1 - bump x y) :=
                Finset.prod_nonneg fun x _ => sub_nonneg.mpr (bump x).le_one
              calc (1 - bump a y) * ∏ x ∈ u, (1 - bump x y)
                  ≤ 1 * 1 := mul_le_mul h2 ih h3 zero_le_one
                _ = 1 := one_mul 1
          exact haux s
        have h1_sub : 0 ≤ 1 - ∏ x ∈ s, (1 - bump x y) := sub_nonneg.mpr hprod_le
        have hle_1 : 1 - ∏ x ∈ s, (1 - bump x y) ≤ 1 := sub_le_self 1 hprod_nn
        exact ⟨h1_sub, hle_1⟩
      · intro y hy
        obtain ⟨x, hxs, hball⟩ := Set.mem_iUnion₂.mp (hs hy)
        have h1 : bump x y = 1 := (bump x).one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
        have hprod0 : ∏ x' ∈ s, (1 - bump x' y) = 0 :=
          Finset.prod_eq_zero hxs (by rw [h1, sub_self])
        change 1 - ∏ x' ∈ s, (1 - bump x' y) = 1
        rw [hprod0, sub_zero]
    obtain ⟨ψ, hψ_smooth, hψ_supp, hψ_tsupp, hψ_bd, hψ_one⟩ := hex_cutoff
    let ψC : EuclideanSpace ℝ (Fin d) → ℂ := fun y => (ψ y : ℂ)
    have hψC_test : TestFunction G ψC :=
      ⟨Complex.ofRealCLM.contDiff.comp hψ_smooth, hψ_supp.comp_left Complex.ofReal_zero,
        (closure_mono fun y hy => by simpa [ψC] using hy).trans (hψ_tsupp.trans hOG)⟩
    have hdiff : ∫ x in A, z x = ∫ x in G, z x * (A.indicator (fun _ => (1 : ℂ)) x - ψC x) := by
      have h1 : ∫ x in G, z x * A.indicator (fun _ => (1 : ℂ)) x = ∫ x in A, z x := by
        have heq : (fun x => z x * A.indicator (fun _ => (1 : ℂ)) x) = A.indicator z := by
          ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [heq, setIntegral_indicator hA, Set.inter_eq_self_of_subset_right hAG]
      have h2_int : IntegrableOn (fun x => z x * ψC x) G volume :=
        hz_int.mul_bdd (Complex.continuous_ofReal.comp hψ_smooth.continuous).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            simp only [ψC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_bd x).1]
            exact (hψ_bd x).2)
      have h1_int : IntegrableOn (fun x => z x * A.indicator (fun _ => (1 : ℂ)) x) G volume := by
        have heq : (fun x => z x * A.indicator (fun _ => (1 : ℂ)) x) = A.indicator z := by
          ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [heq]; exact hz_int.indicator hA
      simp_rw [mul_sub]
      rw [integral_sub h1_int h2_int, h1, hz ψC hψC_test, sub_zero]
    rw [hdiff]
    have hOK_meas : MeasurableSet (O \ K) := hO_open.measurableSet.diff hK_comp.isClosed.measurableSet
    have hpt_bd : ∀ x, ‖A.indicator (fun _ => (1 : ℂ)) x - ψC x‖ ≤
        (O \ K).indicator (fun _ => (1 : ℝ)) x := fun x => by
      by_cases hxK : x ∈ K
      · simp only [Set.indicator_of_mem (hKA hxK), hψ_one x hxK, ψC, Complex.ofReal_one,
          sub_self, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
      · by_cases hxO : x ∈ O
        · simp only [Set.indicator_of_mem (Set.mem_sdiff_of_mem hxO hxK)]
          by_cases hxA : x ∈ A
          · simp only [Set.indicator_of_mem hxA, ψC]
            rw [show (1 : ℂ) - (ψ x : ℂ) = ((1 - ψ x : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hψ_bd x).2)]
            linarith [(hψ_bd x).1]
          · simp only [Set.indicator_of_notMem hxA, zero_sub, norm_neg, ψC,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_bd x).1]
            exact (hψ_bd x).2
        · have hxA : x ∉ A := fun h => hxO (hAO h)
          have hxψ : ψ x = 0 := by
            by_contra hne; exact hxO (hψ_tsupp (subset_tsupport ψ (Function.mem_support.mpr hne)))
          simp [hxA, hxO, hxψ, ψC]
    -- Cauchy–Schwarz in `L²(G; ℝ)` using `‖z‖` and `1_{O \ K}`.
    have hzu : MemLp (fun x => ‖z x‖) 2 (volume.restrict G) := (Lp.memLp z).norm
    have hvu : MemLp ((O \ K).indicator (fun _ => (1 : ℝ))) 2 (volume.restrict G) :=
      MemLp.indicator hOK_meas.nullMeasurableSet (memLp_const (1 : ℝ))
    have hnorm_u : ‖hzu.toLp (fun x => ‖z x‖)‖ = ‖z‖ := by
      rw [norm_toLp_real_eq_sqrt hzu]
      have hsq : ‖z‖ ^ 2 = ∫ x in G, ‖z x‖ ^ 2 := by
        have h := congr_arg Complex.re (L2.inner_def z z)
        have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner z z)
        simp only [Complex.reCLM_apply] at hcomm
        rw [inner_self_re_eq_norm_sq, ← hcomm] at h
        rw [h]
        exact integral_congr_ae (Eventually.of_forall fun x => inner_self_re_eq_norm_sq (z x))
      exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg z)).mp
        ((Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).trans hsq.symm)
    have hnorm_v : ‖hvu.toLp ((O \ K).indicator (fun _ => (1 : ℝ)))‖ =
        Real.sqrt (volume (O \ K)).toReal := by
      rw [norm_toLp_real_eq_sqrt hvu]
      congr 1
      have heq : (fun x => ((O \ K).indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          (O \ K).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ O \ K <;> simp [hx]
      rw [heq, setIntegral_indicator hOK_meas,
        Set.inter_eq_self_of_subset_right (Set.sdiff_subset.trans hOG)]
      simp [Measure.real_def]
    have hCS : ‖∫ x in G, z x * (A.indicator (fun _ => (1 : ℂ)) x - ψC x)‖ ≤
        ‖z‖ * Real.sqrt (volume (O \ K)).toReal := by
      have h1 : ‖∫ x in G, z x * (A.indicator (fun _ => (1 : ℂ)) x - ψC x)‖ ≤
          ∫ x in G, ‖z x‖ * (O \ K).indicator (fun _ => (1 : ℝ)) x := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((hz_int.norm.indicator hOK_meas).congr
            (Eventually.of_forall fun x => by by_cases hx : x ∈ O \ K <;> simp [hx]))
          (Eventually.of_forall fun x => by
            dsimp only
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpt_bd x) (norm_nonneg _))
      have h2 : ∫ x in G, ‖z x‖ * (O \ K).indicator (fun _ => (1 : ℝ)) x =
          inner ℝ (hzu.toLp (fun x => ‖z x‖)) (hvu.toLp ((O \ K).indicator (fun _ => (1 : ℝ)))) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hzu.coeFn_toLp, hvu.coeFn_toLp] with x hxu hxv
        rw [hxu, hxv]; simp [mul_comm]
      calc ‖∫ x in G, z x * (A.indicator (fun _ => (1 : ℂ)) x - ψC x)‖
          ≤ inner ℝ (hzu.toLp (fun x => ‖z x‖)) (hvu.toLp ((O \ K).indicator (fun _ => (1 : ℝ)))) := by
            rwa [← h2]
        _ ≤ ‖hzu.toLp (fun x => ‖z x‖)‖ * ‖hvu.toLp ((O \ K).indicator (fun _ => (1 : ℝ)))‖ :=
            real_inner_le_norm _ _
        _ = ‖z‖ * Real.sqrt (volume (O \ K)).toReal := by rw [hnorm_u, hnorm_v]
    have hsqrt_lt : Real.sqrt (volume (O \ K)).toReal < ε / (‖z‖ + 1) := by
      have hto : (volume (O \ K)).toReal < δ := by
        rw [← ENNReal.toReal_ofReal hδ.le]
        exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hOK_lt
      calc Real.sqrt (volume (O \ K)).toReal
          < Real.sqrt δ := Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hto
        _ = ε / (‖z‖ + 1) := Real.sqrt_sq (by positivity)
    calc ‖∫ x in G, z x * (A.indicator (fun _ => (1 : ℂ)) x - ψC x)‖
        ≤ ‖z‖ * Real.sqrt (volume (O \ K)).toReal := hCS
      _ ≤ (‖z‖ + 1) * (ε / (‖z‖ + 1)) :=
          mul_le_mul (by linarith) hsqrt_lt.le (Real.sqrt_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Use a measurable representative `z0` of `z` to test on `{Re z0 > 0}`, `{Re z0 < 0}`, etc.
  let z0 := (Lp.aestronglyMeasurable z).mk z
  have hz0_ae : (z : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict G] z0 :=
    (Lp.aestronglyMeasurable z).ae_eq_mk
  have hz0_meas : Measurable z0 := (Lp.aestronglyMeasurable z).stronglyMeasurable_mk.measurable
  have hz0_int : IntegrableOn z0 G volume := hz_int.congr hz0_ae
  have hpos_zero : ∀ (f : ℂ → ℝ), Measurable f →
      (∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S → S ⊆ G → ∫ x in S, f (z0 x) = 0) →
      (IntegrableOn (fun x => f (z0 x)) G volume) →
      ∀ᵐ x ∂(volume.restrict G), f (z0 x) ≤ 0 := by
    intro f hf_meas hf_lin hf_int
    let A := G ∩ {x | 0 < f (z0 x)}
    have hA_meas : MeasurableSet A :=
      hG_meas.inter (measurableSet_lt measurable_const (hf_meas.comp hz0_meas))
    have hA_zero : ∫ x in A, f (z0 x) = 0 := hf_lin A hA_meas Set.inter_subset_left
    have hA_nn : 0 ≤ᵐ[volume.restrict A] fun x => f (z0 x) := by
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      exact hx.2.le
    have hA_ae := (integral_eq_zero_iff_of_nonneg_ae hA_nn (hf_int.mono_set Set.inter_subset_left)).mp hA_zero
    have hnull : volume A = 0 := by
      have : ∀ᵐ x ∂(volume.restrict A), False := by
        filter_upwards [hA_ae, ae_restrict_mem hA_meas] with x hx0 hxA
        exact hxA.2.ne' hx0
      exact by simpa [ae_iff] using this
    rw [ae_restrict_iff' hG_meas, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    simp only [Set.mem_ofPred_eq, not_imp, not_le] at hx
    exact hx
  have hre_int : ∀ S, MeasurableSet S → S ⊆ G → ∫ x in S, (z0 x).re = 0 := fun S hS hSG => by
    have h1 := congr_arg Complex.re (hset_zero S hS hSG)
    have hz0_S : (z : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict S] z0 :=
      ae_restrict_of_ae_restrict_of_subset hSG hz0_ae
    rw [setIntegral_congr_ae hS (by
      filter_upwards [ae_restrict_iff' hS |>.mp hz0_S] with x hx hxS; exact hx hxS)] at h1
    have hcomm := Complex.reCLM.integral_comp_comm (hz0_int.mono_set hSG)
    simp only [Complex.reCLM_apply] at hcomm
    rw [hcomm]; simpa using h1
  have him_int : ∀ S, MeasurableSet S → S ⊆ G → ∫ x in S, (z0 x).im = 0 := fun S hS hSG => by
    have h1 := congr_arg Complex.im (hset_zero S hS hSG)
    have hz0_S : (z : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict S] z0 :=
      ae_restrict_of_ae_restrict_of_subset hSG hz0_ae
    rw [setIntegral_congr_ae hS (by
      filter_upwards [ae_restrict_iff' hS |>.mp hz0_S] with x hx hxS; exact hx hxS)] at h1
    have hcomm := Complex.imCLM.integral_comp_comm (hz0_int.mono_set hSG)
    simp only [Complex.imCLM_apply] at hcomm
    rw [hcomm]; simpa using h1
  have hre_le : ∀ᵐ x ∂(volume.restrict G), (z0 x).re ≤ 0 :=
    hpos_zero Complex.re Complex.continuous_re.measurable hre_int (Complex.reCLM.integrable_comp hz0_int)
  have hre_ge : ∀ᵐ x ∂(volume.restrict G), -(z0 x).re ≤ 0 :=
    hpos_zero (fun w => -w.re) Complex.continuous_re.measurable.neg
      (fun S hS hSG => by rw [integral_neg, hre_int S hS hSG, neg_zero])
      (Complex.reCLM.integrable_comp hz0_int).neg
  have him_le : ∀ᵐ x ∂(volume.restrict G), (z0 x).im ≤ 0 :=
    hpos_zero Complex.im Complex.continuous_im.measurable him_int (Complex.imCLM.integrable_comp hz0_int)
  have him_ge : ∀ᵐ x ∂(volume.restrict G), -(z0 x).im ≤ 0 :=
    hpos_zero (fun w => -w.im) Complex.continuous_im.measurable.neg
      (fun S hS hSG => by rw [integral_neg, him_int S hS hSG, neg_zero])
      (Complex.imCLM.integrable_comp hz0_int).neg
  have hre : ∀ᵐ x ∂(volume.restrict G), (z0 x).re = 0 := by
    filter_upwards [hre_le, hre_ge] with x h1 h2; linarith
  have him : ∀ᵐ x ∂(volume.restrict G), (z0 x).im = 0 := by
    filter_upwards [him_le, him_ge] with x h1 h2; linarith
  apply Lp.ext
  filter_upwards [hz0_ae, hre, him, Lp.coeFn_zero ℂ 2 (volume.restrict G)] with x hx hr hi h0
  rw [hx, h0]
  exact Complex.ext hr hi

/-- Lemma `lem:enumerate`: any infinite type `I` equipped with a function `f : I → ℝ`
bounded below by `0` and having finite sublevel sets `{i | f i < t}` can be enumerated as
`e : ℕ ≃ I` such that `f ∘ e` is nondecreasing. -/
theorem exists_monotone_equiv_nat {I : Type*} [Infinite I] (f : I → ℝ)
    (hf_nn : ∀ i, 0 ≤ f i) (hf_fin : ∀ t : ℝ, {i : I | f i < t}.Finite) :
    ∃ e : ℕ ≃ I, Monotone (f ∘ e) := by
  classical
  -- Partition `I` into finite shells `shell m = {i | m ≤ f i ∧ f i < m + 1}` sorted by `f`.
  let shell (m : ℕ) : Finset I :=
    ((hf_fin ((m : ℝ) + 1)).subset fun i hi => hi).toFinset.filter fun i => (m : ℝ) ≤ f i
  have hmem_shell : ∀ m i, i ∈ shell m ↔ (m : ℝ) ≤ f i ∧ f i < (m : ℝ) + 1 := fun m i => by
    simp only [shell, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_comm]
  have hshell_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (shell m₁) (shell m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [hmem_shell] at h1 h2
    have hlt1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := h1.1.trans_lt h2.2
    have hlt2 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := h2.1.trans_lt h1.2
    exact hne (by
      have : m₁ < m₂ + 1 := by exact_mod_cast hlt1
      have : m₂ < m₁ + 1 := by exact_mod_cast hlt2
      omega)
  have hshell_cover : ∀ i : I, i ∈ shell ⌊f i⌋₊ := fun i => by
    rw [hmem_shell]
    exact ⟨Nat.floor_le (hf_nn i), Nat.lt_floor_add_one (f i)⟩
  -- For each `m`, choose a sorted list `L m` containing exactly the elements of `shell m`.
  have hsorted_shell : ∀ m : ℕ, ∃ L : List I, L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ shell m) ∧
      L.Pairwise (fun a b => f a ≤ f b) := fun m => by
    let L0 := (shell m).toList
    let r : I → I → Bool := fun a b => decide (f a ≤ f b)
    let L := L0.mergeSort (le := r)
    refine ⟨L, ?_, ?_, ?_⟩
    · exact ((List.mergeSort_perm L0 r).nodup_iff).mpr (Finset.nodup_toList _)
    · intro i
      rw [(List.mergeSort_perm L0 r).mem_iff, Finset.mem_toList]
    · have hpw := List.pairwise_mergeSort (l := L0) (le := r)
        (fun a b c hab hbc => by
          simp only [r, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
        (fun a b => by
          by_cases h : f a ≤ f b
          · simp [r, h]
          · simp [r, le_of_not_ge h])
      exact hpw.imp fun h => by simpa [r] using h
  choose L hL_nd hL_mem hL_pw using hsorted_shell
  -- Cumulative shell lengths `cum m = ∑_{k < m} (L k).length`.
  let cum : ℕ → ℕ := fun m => ∑ k ∈ Finset.range m, (L k).length
  have hcum_zero : cum 0 = 0 := by simp [cum]
  have hcum_succ : ∀ m, cum (m + 1) = cum m + (L m).length := fun m => by
    simp [cum, Finset.sum_range_succ]
  have hcum_mono : Monotone cum := fun m₁ m₂ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hcum_unbdd : ∀ n : ℕ, ∃ m : ℕ, n < cum m := by
    intro n
    by_contra hbdd; push Not at hbdd
    have hsub : Set.univ ⊆ (Finset.biUnion (Finset.range (n + 1)) shell : Set I) := by
      -- Since `cum m ≤ n` for all `m`, `L k` is empty for all sufficiently large `k`.
      have hcard_le : ∀ m, (Finset.biUnion (Finset.range m) shell).card = cum m := fun m => by
        rw [Finset.card_biUnion fun a _ b _ hab => hshell_disj a b hab]
        refine Finset.sum_congr rfl fun k _ => ?_
        have heq : (L k).toFinset = shell k := by
          ext i; rw [List.mem_toFinset, hL_mem]
        rw [← heq, List.toFinset_card_of_nodup (hL_nd k)]
      -- Pick any `n + 1` distinct elements of `I`.
      obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq I (n + 1)
      let M := F.sup (fun i => ⌊f i⌋₊ + 1)
      have hFsub : F ⊆ Finset.biUnion (Finset.range M) shell := fun i hi =>
        Finset.mem_biUnion.mpr ⟨⌊f i⌋₊,
          Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
            (Finset.le_sup (f := fun x => ⌊f x⌋₊ + 1) hi)),
          hshell_cover i⟩
      have hle := (Finset.card_le_card hFsub).trans_eq (hcard_le M)
      rw [hF] at hle
      exact absurd hle (not_le_of_gt (Nat.lt_succ_of_le (hbdd M)))
    exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
  -- For each `n : ℕ`, let `idxShell n` be the unique `m` with `cum m ≤ n < cum (m + 1)`.
  have hex_shell : ∀ n : ℕ, ∃ m : ℕ, cum m ≤ n ∧ n < cum (m + 1) := fun n => by
    let P : ℕ → Prop := fun m => n < cum m
    have hP : ∃ m, P m := hcum_unbdd n
    classical
    let m1 := Nat.find hP
    have hm1 : n < cum m1 := Nat.find_spec hP
    have hm1_pos : 0 < m1 := by
      by_contra h0; push Not at h0
      have : m1 = 0 := by omega
      rw [this, hcum_zero] at hm1; omega
    refine ⟨m1 - 1, ?_, ?_⟩
    · have hlt : m1 - 1 < m1 := by omega
      exact not_lt.mp (Nat.find_min hP hlt)
    · rwa [Nat.sub_add_cancel hm1_pos]
  choose mOf hmOf_le hmOf_lt using hex_shell
  have hmOf_unique : ∀ n m, cum m ≤ n → n < cum (m + 1) → m = mOf n := by
    intro n m h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : cum (m + 1) ≤ cum (mOf n) := hcum_mono hlt
      linarith [hmOf_le n]
    · have : cum (mOf n + 1) ≤ cum m := hcum_mono hgt
      linarith [hmOf_lt n]
  have hmOf_mono : Monotone mOf := fun n₁ n₂ h => by
    by_contra hlt; push Not at hlt
    have : cum (mOf n₂ + 1) ≤ cum (mOf n₁) := hcum_mono hlt
    linarith [hmOf_le n₁, hmOf_lt n₂]
  let toFun : ℕ → I := fun n => (L (mOf n))[n - cum (mOf n)]'(by
    have hlt := hmOf_lt n; have hle := hmOf_le n; rw [hcum_succ] at hlt; omega)
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro n₁ n₂ heq
      have hmem1 : toFun n₁ ∈ shell (mOf n₁) := (hL_mem _ _).mp (List.getElem_mem _)
      have hmem2 : toFun n₂ ∈ shell (mOf n₂) := (hL_mem _ _).mp (List.getElem_mem _)
      rw [heq] at hmem1
      have hm_eq : mOf n₁ = mOf n₂ := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hshell_disj _ _ hne)) hmem1 hmem2
      have hget : (L (mOf n₁))[n₁ - cum (mOf n₁)]'(by have hlt := hmOf_lt n₁; have hle := hmOf_le n₁; rw [hcum_succ] at hlt; omega) =
          (L (mOf n₁))[n₂ - cum (mOf n₁)]'(by rw [hm_eq]; have hlt := hmOf_lt n₂; have hle := hmOf_le n₂; rw [hcum_succ] at hlt; omega) := by
        simpa [toFun, hm_eq] using heq
      have hidx_fin := (List.nodup_iff_injective_getElem.mp (hL_nd (mOf n₁)))
        (a₁ := ⟨n₁ - cum (mOf n₁), by have hlt := hmOf_lt n₁; have hle := hmOf_le n₁; rw [hcum_succ] at hlt; omega⟩)
        (a₂ := ⟨n₂ - cum (mOf n₁), by rw [hm_eq]; have hlt := hmOf_lt n₂; have hle := hmOf_le n₂; rw [hcum_succ] at hlt; omega⟩)
        hget
      have hidx' : n₁ - cum (mOf n₁) = n₂ - cum (mOf n₁) := congr_arg Fin.val hidx_fin
      have h1 := hmOf_le n₁
      have h2 := hmOf_le n₂; rw [← hm_eq] at h2
      omega
    · intro i
      let m := ⌊f i⌋₊
      have hi : i ∈ L m := (hL_mem m i).mpr (hshell_cover i)
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hi
      let n := cum m + j
      have h1 : cum m ≤ n := Nat.le_add_right _ _
      have h2 : n < cum (m + 1) := by rw [hcum_succ]; omega
      have hm : m = mOf n := hmOf_unique n m h1 h2
      refine ⟨n, ?_⟩
      simpa [toFun, ← hm, n] using hget
  refine ⟨Equiv.ofBijective toFun hbij, fun n₁ n₂ h => ?_⟩
  change f (toFun n₁) ≤ f (toFun n₂)
  rcases eq_or_lt_of_le (hmOf_mono h) with hm_eq | hm_lt
  · have hidx_le : n₁ - cum (mOf n₁) ≤ n₂ - cum (mOf n₁) := Nat.sub_le_sub_right h _
    rcases eq_or_lt_of_le hidx_le with hi_eq | hi_lt
    · have : toFun n₁ = toFun n₂ := by
        simp only [toFun, ← hm_eq, hi_eq]
      rw [this]
    · have hpw := List.pairwise_iff_getElem.mp (hL_pw (mOf n₁))
      have := hpw (n₁ - cum (mOf n₁)) (n₂ - cum (mOf n₁))
        (by have hlt := hmOf_lt n₁; have hle := hmOf_le n₁; rw [hcum_succ] at hlt; omega)
        (by rw [hm_eq]; have hlt := hmOf_lt n₂; have hle := hmOf_le n₂; rw [hcum_succ] at hlt; omega) hi_lt
      simpa [toFun, ← hm_eq] using this
  · have h1 : f (toFun n₁) < (mOf n₁ : ℝ) + 1 :=
      ((hmem_shell _ _).mp ((hL_mem _ _).mp (List.getElem_mem _))).2
    have h2 : (mOf n₂ : ℝ) ≤ f (toFun n₂) :=
      ((hmem_shell _ _).mp ((hL_mem _ _).mp (List.getElem_mem _))).1
    have hm1 : (mOf n₁ : ℝ) + 1 ≤ (mOf n₂ : ℝ) := by exact_mod_cast hm_lt
    exact (h1.le.trans hm1).trans h2

/-- An ordered Neumann eigenbasis of `Ω ⊂ ℝ^d` (Definition `def:form`, Lemma `lem:enumerate`). -/
structure NeumannEigenbasis {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Orthonormal basis of `L²(Ω; ℂ)`. -/
  basis : HilbertBasis ℕ ℂ (L2 Ω)
  /-- Nondecreasing eigenvalue sequence `0 = μ_0 ≤ μ_1 ≤ ⋯`. -/
  eig : ℕ → ℝ
  eig_nonneg : ∀ j, 0 ≤ eig j
  eig_zero : eig 0 = 0
  eig_mono : Monotone eig
  /-- Weak gradient of each basis eigenfunction. -/
  grad : ℕ → Fin d → L2 Ω
  isWeakGrad : ∀ j, IsWeakGradient Ω (basis j) (grad j)
  weak_eq : ∀ j (v : L2 Ω) (hv : Fin d → L2 Ω), IsWeakGradient Ω v hv →
    ∑ i : Fin d, ⟪grad j i, hv i⟫_ℂ = (eig j : ℂ) * ⟪basis j, v⟫_ℂ
  /-- Every sublevel set `{j | eig j < t}` is finite. -/
  finite_sublevel : ∀ t : ℝ, {j : ℕ | eig j < t}.Finite

/-- Helper: linearity of `IsWeakGradient` under finite linear combinations. -/
lemma isWeakGradient_finset_sum {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (u : ι → L2 Ω) (g : ι → Fin d → L2 Ω)
    (hg : ∀ i ∈ s, IsWeakGradient Ω (u i) (g i)) :
    IsWeakGradient Ω (∑ i ∈ s, c i • u i) (fun k => ∑ i ∈ s, c i • g i k) := by
  intro ψ hψ k
  have hmul_int : ∀ (w : L2 Ω) (φ : EuclideanSpace ℝ (Fin d) → ℂ),
      Continuous φ → HasCompactSupport φ → IntegrableOn (fun x => w x * φ x) Ω volume := by
    intro w φ hφ_cont hφ_supp
    have hφ_L2 : MemLp φ 2 (volume.restrict Ω) :=
      (hφ_cont.memLp_of_hasCompactSupport hφ_supp).mono_measure Measure.restrict_le_self
    exact (Lp.memLp w).integrable_mul hφ_L2
  have hd_cont : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single k 1)) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd_supp : HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single k 1)) :=
    HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun x hx => by
      by_contra hnot
      have hf0 : fderiv ℝ ψ x = 0 := by
        have hcompl : IsOpen (tsupport ψ)ᶜ := isClosed_tsupport ψ |>.isOpen_compl
        have heq : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hcompl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact (hasFDerivAt_const (0 : ℂ) x |>.congr_of_eventuallyEq heq).fderiv
      exact hx (by simp [hf0])
  have hsum_coe : ∀ (w : ι → L2 Ω),
      ((∑ i ∈ s, c i • w i : L2 Ω) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
        fun x => ∑ i ∈ s, c i * w i x := by
    intro w
    classical
    refine Finset.induction_on s (by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx
      simpa using hx) fun a t ha ih => ?_
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • w a) (∑ i ∈ t, c i • w i),
      Lp.coeFn_smul (c a) (w a), ih] with x h1 h2 h3
    change ((c a • w a + ∑ i ∈ t, c i • w i : L2 Ω) : _ → ℂ) x = _
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]
  have hL : ∫ x in Ω, (∑ i ∈ s, c i • u i) x * fderiv ℝ ψ x (EuclideanSpace.single k 1) =
      ∑ i ∈ s, c i * ∫ x in Ω, u i x * fderiv ℝ ψ x (EuclideanSpace.single k 1) := by
    have hae : (fun x => (∑ i ∈ s, c i • u i) x * fderiv ℝ ψ x (EuclideanSpace.single k 1)) =ᵐ[volume.restrict Ω]
        fun x => ∑ i ∈ s, c i * (u i x * fderiv ℝ ψ x (EuclideanSpace.single k 1)) := by
      filter_upwards [hsum_coe u] with x hx
      rw [hx, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae hae, integral_sum' s _ fun i _ => (hmul_int (u i) _ hd_cont hd_supp).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hR : ∫ x in Ω, (∑ i ∈ s, c i • g i k) x * ψ x =
      ∑ i ∈ s, c i * ∫ x in Ω, g i k x * ψ x := by
    have hae : (fun x => (∑ i ∈ s, c i • g i k) x * ψ x) =ᵐ[volume.restrict Ω]
        fun x => ∑ i ∈ s, c i * (g i k x * ψ x) := by
      filter_upwards [hsum_coe (fun i => g i k)] with x hx
      rw [hx, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae hae, integral_sum' s _ fun i _ => (hmul_int (g i k) _ hψ.1.continuous hψ.2.1).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [hL, hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hg i hi ψ hψ k, mul_neg]

/-- Lemma `lem:projection`: for any Neumann eigenbasis and `u ∈ H¹(Ω)` with weak gradient `g`,
for any finite set `S ⊆ ℕ`, `∑_{i ∈ S} μ_i |⟪e_i, u⟫|² ≤ ∑_k ‖g_k‖²`. -/
theorem NeumannEigenbasis.finite_projection_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (B : NeumannEigenbasis Ω) {u : L2 Ω} {g : Fin d → L2 Ω} (hg : IsWeakGradient Ω u g)
    (S : Finset ℕ) :
    ∑ i ∈ S, B.eig i * ‖⟪B.basis i, u⟫_ℂ‖ ^ 2 ≤ ∑ k : Fin d, ‖g k‖ ^ 2 := by
  let c : ℕ → ℂ := fun i => ⟪B.basis i, u⟫_ℂ
  let gS : Fin d → L2 Ω := fun k => ∑ i ∈ S, c i • B.grad i k
  have hcross : ∑ k : Fin d, ⟪gS k, g k⟫_ℂ = ∑ i ∈ S, ((B.eig i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [gS, sum_inner, inner_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, B.weak_eq i u g hg]
    calc (starRingEnd ℂ) (c i) * ((B.eig i : ℂ) * c i)
        = (B.eig i : ℂ) * ((starRingEnd ℂ) (c i) * c i) := by ring
      _ = ((B.eig i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
          rw [conj_mul_self_eq_norm_sq]; push_cast; ring
  have hdiag : ∑ k : Fin d, ⟪gS k, gS k⟫_ℂ = ∑ i ∈ S, ((B.eig i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    have hPS_grad : IsWeakGradient Ω (∑ i ∈ S, c i • B.basis i) gS :=
      isWeakGradient_finset_sum S c B.basis B.grad fun i _ => B.isWeakGrad i
    simp only [gS, sum_inner, inner_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, B.weak_eq i _ gS hPS_grad]
    have hinner : ⟪B.basis i, ∑ j ∈ S, c j • B.basis j⟫_ℂ = c i := by
      rw [inner_sum, Finset.sum_eq_single i]
      · simp [inner_smul_right, B.basis.orthonormal.1 i]
      · intro j _ hji; simp [inner_smul_right, B.basis.orthonormal.2 hji.symm]
      · intro hnot; exact absurd hi hnot
    rw [hinner]
    calc (starRingEnd ℂ) (c i) * ((B.eig i : ℂ) * c i)
        = (B.eig i : ℂ) * ((starRingEnd ℂ) (c i) * c i) := by ring
      _ = ((B.eig i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
          rw [conj_mul_self_eq_norm_sq]; push_cast; ring
  have hnn : 0 ≤ ∑ k : Fin d, ‖g k - gS k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hre1 : ∑ k : Fin d, (⟪gS k, g k⟫_ℂ).re = ∑ i ∈ S, B.eig i * ‖c i‖ ^ 2 := by
    have h := congr_arg Complex.re hcross
    simp only [Complex.re_sum, Complex.ofReal_re] at h
    exact h
  have hre2 : ∑ k : Fin d, ‖gS k‖ ^ 2 = ∑ i ∈ S, B.eig i * ‖c i‖ ^ 2 := by
    have h := congr_arg Complex.re hdiag
    simp only [Complex.re_sum, Complex.ofReal_re, inner_self_re_eq_norm_sq] at h
    exact h
  have hexp : ∑ k : Fin d, ‖g k - gS k‖ ^ 2 =
      (∑ k : Fin d, ‖g k‖ ^ 2) - ∑ i ∈ S, B.eig i * ‖c i‖ ^ 2 := by
    have h1 : ∀ k : Fin d, ‖g k - gS k‖ ^ 2 =
        ‖g k‖ ^ 2 - 2 * (⟪gS k, g k⟫_ℂ).re + ‖gS k‖ ^ 2 := fun k => by
      have h := norm_sub_sq (𝕜 := ℂ) (g k) (gS k)
      rw [inner_re_symm] at h; exact h
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  linarith

/-- Second part of Lemma `lem:projection`: if `⟪e_i, u⟫ = 0` for `i < j`, then
`μ_j ‖u‖² ≤ ∑_k ‖g_k‖²`. -/
theorem NeumannEigenbasis.rayleigh_ge_of_orth {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (B : NeumannEigenbasis Ω) {u : L2 Ω} {g : Fin d → L2 Ω} (hg : IsWeakGradient Ω u g)
    {j : ℕ} (horth : ∀ i < j, ⟪B.basis i, u⟫_ℂ = 0) :
    B.eig j * ‖u‖ ^ 2 ≤ ∑ k : Fin d, ‖g k‖ ^ 2 := by
  have hbound : ∀ N : ℕ, j ≤ N →
      B.eig j * (∑ i ∈ Finset.range N, ‖⟪B.basis i, u⟫_ℂ‖ ^ 2) ≤ ∑ k : Fin d, ‖g k‖ ^ 2 := by
    intro N _
    calc B.eig j * (∑ i ∈ Finset.range N, ‖⟪B.basis i, u⟫_ℂ‖ ^ 2)
        = ∑ i ∈ Finset.range N, B.eig j * ‖⟪B.basis i, u⟫_ℂ‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range N, B.eig i * ‖⟪B.basis i, u⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            by_cases hij : i < j
            · simp [horth i hij]
            · exact mul_le_mul_of_nonneg_right (B.eig_mono (le_of_not_gt hij)) (sq_nonneg _)
      _ ≤ ∑ k : Fin d, ‖g k‖ ^ 2 := B.finite_projection_le hg (Finset.range N)
  have hparseval : HasSum (fun i : ℕ => ‖⟪B.basis i, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
    have h := B.basis.hasSum_inner_mul_inner u u
    have hre := Complex.reCLM.hasSum h
    have hlhs : ∀ i : ℕ, Complex.reCLM (⟪u, B.basis i⟫_ℂ * ⟪B.basis i, u⟫_ℂ) =
        ‖⟪B.basis i, u⟫_ℂ‖ ^ 2 := fun i => by
      have : ⟪u, B.basis i⟫_ℂ = (starRingEnd ℂ) ⟪B.basis i, u⟫_ℂ := (inner_conj_symm _ _).symm
      rw [this, conj_mul_self_eq_norm_sq, Complex.reCLM_apply, Complex.ofReal_re]
    have hrhs : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := inner_self_re_eq_norm_sq u
    simpa only [hlhs, hrhs] using hre
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (B.eig j))
    (eventually_atTop.mpr ⟨j, hbound⟩)

/-- Bridge between an ordered `NeumannEigenbasis` and the Courant–Fischer min–max definition:
`neumannEigenvalue Ω j = ENNReal.ofReal (B.eig j)` (Lemmas `lem:projection` and `lem:variational`). -/
theorem NeumannEigenbasis.neumannEigenvalue_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (B : NeumannEigenbasis Ω) (j : ℕ) :
    neumannEigenvalue Ω j = ENNReal.ofReal (B.eig j) := by
  apply le_antisymm
  · let W : Submodule ℂ (L2 Ω) := Submodule.span ℂ (Set.range fun i : Fin (j + 1) => B.basis i.val)
    have hli : LinearIndependent ℂ (fun i : Fin (j + 1) => B.basis i.val) :=
      B.basis.orthonormal.linearIndependent.comp _ Fin.val_injective
    have hdim : Module.finrank ℂ W = j + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    refine iInf₂_le_of_le W hdim ?_
    refine iSup₂_le fun u hu => iSup_le fun hune => ?_
    have ⟨c, hc⟩ : ∃ c : Fin (j + 1) → ℂ, u = ∑ i : Fin (j + 1), c i • B.basis i.val := by
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
      exact ⟨fun i => c i, by simp [Finsupp.sum_fintype]⟩
    let g : Fin d → L2 Ω := fun k => ∑ i : Fin (j + 1), c i • B.grad i.val k
    have hg : IsWeakGradient Ω u g := by
      rw [hc]
      exact isWeakGradient_finset_sum Finset.univ c (fun i => B.basis i.val)
        (fun i => B.grad i.val) fun i _ => B.isWeakGrad i.val
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin (j + 1), ‖c i‖ ^ 2 := by
      have h : ⟪u, u⟫_ℂ = ∑ i : Fin (j + 1), ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hc]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, B.basis.orthonormal.1 i.val]
          simp [conj_mul_self_eq_norm_sq]
        · intro k _ hki
          have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          rw [inner_smul_right, B.basis.orthonormal.2 hne, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hre := congr_arg Complex.re h
      simp only [inner_self_re_eq_norm_sq, Complex.re_sum, Complex.ofReal_re] at hre
      exact hre
    have henergy_eq : ∑ k : Fin d, ‖g k‖ ^ 2 =
        ∑ i : Fin (j + 1), B.eig i.val * ‖c i‖ ^ 2 := by
      have h : ∑ k : Fin d, ⟪g k, g k⟫_ℂ =
          ∑ i : Fin (j + 1), ((B.eig i.val * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [g, sum_inner, inner_smul_left]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, B.weak_eq i.val _ g hg, hc, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, B.basis.orthonormal.1 i.val]
          change (starRingEnd ℂ) (c i) * ((B.eig i.val : ℂ) * (c i * ((1 : ℝ) : ℂ) ^ 2)) = _
          simp only [Complex.ofReal_one, one_pow, mul_one]
          calc (starRingEnd ℂ) (c i) * ((B.eig i.val : ℂ) * c i)
              = (B.eig i.val : ℂ) * ((starRingEnd ℂ) (c i) * c i) := by ring
            _ = ((B.eig i.val * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
                rw [conj_mul_self_eq_norm_sq]; push_cast; ring
        · intro k _ hki
          have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          rw [inner_smul_right, B.basis.orthonormal.2 hne, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hre := congr_arg Complex.re h
      simp only [inner_self_re_eq_norm_sq, Complex.re_sum, Complex.ofReal_re] at hre
      exact hre
    have hle_real : ∑ k : Fin d, ‖g k‖ ^ 2 ≤ B.eig j * ‖u‖ ^ 2 := by
      rw [henergy_eq, hnorm_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (B.eig_mono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)
    unfold rayleigh
    refine ENNReal.div_le_of_le_mul ?_
    refine (iInf₂_le g hg).trans ?_
    calc ∑ k : Fin d, (‖g k‖₊ : ℝ≥0∞) ^ 2
        = ENNReal.ofReal (∑ k : Fin d, ‖g k‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          exact Finset.sum_congr rfl fun k _ => (ofReal_norm_sq_eq_nnnorm_sq (g k)).symm
      _ ≤ ENNReal.ofReal (B.eig j * ‖u‖ ^ 2) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (B.eig j) * (‖u‖₊ : ℝ≥0∞) ^ 2 := by
          rw [ENNReal.ofReal_mul (B.eig_nonneg j), ofReal_norm_sq_eq_nnnorm_sq u]
  · refine le_iInf₂ fun W hdim => ?_
    let Lmap : W →ₗ[ℂ] (Fin j → ℂ) :=
      { toFun := fun u i => ⟪B.basis i.val, u.1⟫_ℂ
        map_add' := fun u v => by ext i; simp [inner_add_right]
        map_smul' := fun c u => by ext i; simp [inner_smul_right] }
    have hker_nontriv : ∃ u : W, u ≠ 0 ∧ Lmap u = 0 := by
      by_contra htriv; push Not at htriv
      have hinj : Function.Injective Lmap := (injective_iff_map_eq_zero _).mpr fun u hu => by
        by_contra hne; exact htriv u hne hu
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp [hdim] at hle
    obtain ⟨⟨u, huW⟩, hune, hker⟩ := hker_nontriv
    have hune' : u ≠ 0 := fun h => hune (Subtype.ext h)
    have horth : ∀ i < j, ⟪B.basis i, u⟫_ℂ = 0 := fun i hi => congr_fun hker ⟨i, hi⟩
    refine le_iSup₂_of_le u huW (le_iSup_of_le hune' ?_)
    unfold rayleigh neumannEnergy
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by simp [hune'])) (Or.inl (by simp))).mpr ?_
    refine le_iInf₂ fun g hg => ?_
    have hge := B.rayleigh_ge_of_orth hg horth
    calc ENNReal.ofReal (B.eig j) * (‖u‖₊ : ℝ≥0∞) ^ 2
        = ENNReal.ofReal (B.eig j * ‖u‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (B.eig_nonneg j), ofReal_norm_sq_eq_nnnorm_sq u]
      _ ≤ ENNReal.ofReal (∑ k : Fin d, ‖g k‖ ^ 2) := ENNReal.ofReal_le_ofReal hge
      _ = ∑ k : Fin d, (‖g k‖₊ : ℝ≥0∞) ^ 2 := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          exact Finset.sum_congr rfl fun k _ => ofReal_norm_sq_eq_nnnorm_sq (g k)

private lemma reindex_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b0 : HilbertBasis ι ℂ H) (enum : ℕ ≃ ι) :
    ∃ bn : HilbertBasis ℕ ℂ H, ∀ n, bn n = b0 (enum n) := by
  have hbn_orth : Orthonormal ℂ (fun n : ℕ => b0 (enum n)) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, b0.orthonormal.1 (enum i)]
      norm_num
    · simp only [hij, ↓reduceIte]
      exact b0.orthonormal.2 (fun h => hij (enum.injective h))
  have hbn_bot : (Submodule.span ℂ (Set.range (fun n : ℕ => b0 (enum n))))ᗮ = ⊥ := by
    have hrange : Set.range (fun n : ℕ => b0 (enum n)) = Set.range b0 := by
      ext x; constructor
      · rintro ⟨n, rfl⟩; exact ⟨enum n, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨enum.symm i, congr_arg b0 (enum.apply_symm_apply i)⟩
    rw [hrange, Submodule.eq_bot_iff]
    intro x hx
    have h0 : ∀ i, ⟪b0 i, x⟫_ℂ = 0 := fun i => hx (b0 i) (Submodule.subset_span ⟨i, rfl⟩)
    exact b0.repr.injective (by
      ext i
      rw [b0.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, h0 i])
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hbn_orth hbn_bot, fun n => ?_⟩
  simp [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- `L²(Ω; ℂ)` is infinite-dimensional for every nonempty bounded open set `Ω ⊂ ℝ^d` (`d ≥ 1`). -/
private lemma infinite_of_nonempty_open {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ¬ FiniteDimensional ℂ (L2 Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  intro hfd
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x0 hx0
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i0]
      · simp [e0]
      · intro i _ hi; simp [e0, hi]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  -- Sequence of pairwise disjoint open balls inside `Metric.ball x0 r ⊆ Ω`.
  let c (n : ℕ) : EuclideanSpace ℝ (Fin d) := x0 + ((r / 2) * (2 : ℝ)⁻¹ ^ n) • e0
  let ρ (n : ℕ) : ℝ := (r / 8) * (2 : ℝ)⁻¹ ^ n
  let B (n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (c n) (ρ n)
  have hρ_pos : ∀ n, 0 < ρ n := fun n => by positivity
  have hB_sub : ∀ n, B n ⊆ Ω := fun n y hy => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcn : ‖c n - x0‖ = (r / 2) * (2 : ℝ)⁻¹ ^ n := by
      simp [c, norm_smul, he0_norm, abs_of_pos hr]
    calc ‖y - x0‖ ≤ ‖y - c n‖ + ‖c n - x0‖ := norm_sub_le_norm_sub_add_norm_sub y (c n) x0
      _ < ρ n + (r / 2) * (2 : ℝ)⁻¹ ^ n := by linarith
      _ = (5 * r / 8) * (2 : ℝ)⁻¹ ^ n := by dsimp [ρ]; ring
      _ ≤ 5 * r / 8 := mul_le_of_le_one_right (by positivity) hpow
      _ < r := by linarith
  have hB_disj : ∀ m n, m < n → Disjoint (B m) (B n) := fun m n hmn => by
    rw [Set.disjoint_left]
    intro y hm hn
    rw [Metric.mem_ball, dist_eq_norm] at hm hn
    have hpow_le : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
    have hsub : c m - c n = ((r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ n)) • e0 := by
      simp [c, sub_smul, mul_sub]
    have hpos : 0 < (r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ n) := by
      have : (2 : ℝ)⁻¹ ^ n < (2 : ℝ)⁻¹ ^ m :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn
      nlinarith
    have hdist : ‖c m - c n‖ = (r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ n) := by
      rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    have htri : ‖c m - c n‖ ≤ ‖c m - y‖ + ‖y - c n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (c m) y] at htri
    have hhalf : (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ m / 2 := by rw [pow_succ]; ring
    have hpm : 0 < (2 : ℝ)⁻¹ ^ m := by positivity
    have hpn : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ m / 2 := by linarith [hpow_le, hhalf]
    have : ρ m + ρ n < (r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ n) := by
      dsimp [ρ]; nlinarith [hr, hpm, hpn]
    linarith
  have hB_fin : ∀ n, volume (B n) < ⊤ := fun n => Metric.isBounded_ball.measure_lt_top
  have hB_pos : ∀ n, 0 < volume (B n) := fun n =>
    Metric.isOpen_ball.measure_pos volume ⟨c n, Metric.mem_ball_self (hρ_pos n)⟩
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ => Metric.isOpen_ball.measurableSet
  let f : ℕ → L2 Ω := fun n =>
    (memLp_const (μ := volume.restrict Ω) (p := 2) (1 : ℂ)
      |>.indicator (hB_meas n).nullMeasurableSet).toLp ((B n).indicator fun _ => (1 : ℂ))
  have hf_ae : ∀ n, (f n : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      (B n).indicator (fun _ => (1 : ℂ)) := fun n => MemLp.coeFn_toLp _
  have hf_ne : ∀ n, f n ≠ 0 := fun n h0 => by
    have hsq : ‖f n‖ ^ 2 = (volume (B n)).toReal := by
      have h := congr_arg Complex.re (L2.inner_def (f n) (f n))
      have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner (f n) (f n))
      simp only [Complex.reCLM_apply] at hcomm
      rw [inner_self_re_eq_norm_sq, ← hcomm] at h
      rw [h]
      have hae : (fun x => (inner ℂ (f n x) (f n x)).re) =ᵐ[volume.restrict Ω]
          (B n).indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [hf_ae n] with x hx
        rw [hx, inner_self_re_eq_norm_sq]
        by_cases hxB : x ∈ B n
        · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]; norm_num
        · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]; norm_num
      rw [integral_congr_ae hae, setIntegral_indicator Metric.isOpen_ball.measurableSet,
        Set.inter_eq_self_of_subset_right (hB_sub n)]
      simp [Measure.real_def]
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    have hpos : 0 < (volume (B n)).toReal :=
      ENNReal.toReal_pos (hB_pos n).ne' (hB_fin n).ne
    linarith
  have hf_orth : ∀ m n, m ≠ n → ⟪f m, f n⟫_ℂ = 0 := fun m n hmn => by
    rw [L2.inner_def]
    calc ∫ x in Ω, inner ℂ (f m x) (f n x)
        = ∫ _ in Ω, (0 : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [hf_ae m, hf_ae n] with x hm hn
          rw [hm, hn]
          have hdisj : Disjoint (B m) (B n) :=
            (lt_or_gt_of_ne hmn).elim (hB_disj m n) fun h => (hB_disj n m h).symm
          by_cases hxm : x ∈ B m
          · have hxn : x ∉ B n := Set.disjoint_left.mp hdisj hxm
            simp [B, hxm, hxn]
          · simp [B, hxm]
      _ = 0 := integral_zero _ _
  have hli : LinearIndependent ℂ f := by
    refine linearIndependent_iff'.mpr fun s g hsum i hi => ?_
    have := congr_arg (fun w => ⟪f i, w⟫_ℂ) hsum
    simp only [inner_zero_right, inner_sum, inner_smul_right] at this
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hf_orth i j hji.symm, mul_zero])
      (fun hnot => absurd hi hnot)] at this
    rcases mul_eq_zero.mp this with hg | hff
    · exact hg
    · rw [inner_self_eq_zero] at hff; exact absurd hff (hf_ne i)
  have hle : Module.finrank ℂ (L2 Ω) + 1 ≤ Module.finrank ℂ (L2 Ω) := by
    have h := LinearIndependent.fintype_card_le_finrank
      (hli.comp (fun k : Fin (Module.finrank ℂ (L2 Ω) + 1) => k.val) Fin.val_injective)
    simp at h
  omega

set_option maxHeartbeats 800000 in
/-- Existence of a Neumann eigenbasis on every nonempty bounded Lipschitz open set `Ω ⊂ ℝ^d`
for `d ≥ 1` (External Theorem `ext:neumann` via `mario-ullrich/Lean-FunctionSpaces`,
enumerated as in Lemma `lem:enumerate`). -/
theorem exists_neumannEigenbasis {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen d Ω) :
    Nonempty (NeumannEigenbasis Ω) := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => ?_⟩
    have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, by omega⟩
    simp at this
  obtain ⟨hopen, hbdd, hcharts⟩ := hL
  have hfr_comp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose e r M φ he hr hlip hconst hiff using fun p : frontier Ω => hcharts p.1 p.2
  obtain ⟨s, hs⟩ := hfr_comp.elim_finite_subcover (fun p : frontier Ω => Metric.ball p.1 (r p))
    (fun p => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  let eIdx : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  let V := EuclideanSpace ℝ (Fin d)
  let dom : Rd.BoundedLipschitzDomain V :=
    { carrier := Ω
      isOpen := hopen
      isBounded := hbdd
      N := s.card
      center := fun j => (eIdx j).1.1
      radius := fun j => r (eIdx j).1
      radius_pos := fun j => hr (eIdx j).1
      center_mem := fun j => (eIdx j).1.2
      graph := fun j =>
        { e := e (eIdx j).1
          norm_e := he (eIdx j).1
          M := (M (eIdx j).1 : ℝ)
          M_nonneg := NNReal.coe_nonneg _
          phi := φ (eIdx j).1
          lipschitz := fun x y => by
            simpa [Real.dist_eq, dist_eq_norm] using (hlip (eIdx j).1).dist_le_mul x y
          const := hconst (eIdx j).1 }
      frontier_subset := fun x hx => by
        obtain ⟨p, hp, hball⟩ := Set.mem_iUnion₂.mp (hs hx)
        refine Set.mem_iUnion.mpr ⟨eIdx.symm ⟨p, hp⟩, ?_⟩
        simpa [eIdx.apply_symm_apply] using hball
      ball_inter := fun j => by
        ext x
        simp only [Set.mem_inter_iff, Rd.LipschitzGraph.domain, Set.mem_ofPred_eq]
        exact and_congr_right fun hx => hiff (eIdx j).1 x hx }
  -- `dom.neumannCompactEmbedding.eigenpairIndex` is infinite since `L²(Ω)` is infinite-dimensional.
  have : Infinite dom.neumannCompactEmbedding.eigenpairIndex := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Fintype dom.neumannCompactEmbedding.eigenpairIndex := Fintype.ofFinite _
    let lpEquiv : lp (fun _ : dom.neumannCompactEmbedding.eigenpairIndex => ℂ) 2 ≃ₗ[ℂ]
        (dom.neumannCompactEmbedding.eigenpairIndex → ℂ) :=
      { toFun := fun x i => x i
        invFun := fun f => ⟨f, Memℓp.all f⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfd : FiniteDimensional ℂ (L2 Ω) :=
      Module.Finite.equiv (dom.neumannScheme.basis.repr.toLinearEquiv.trans lpEquiv).symm
    exact infinite_of_nonempty_open hd hopen hbdd hne hfd
  -- Enumerate the eigenvalues into a nondecreasing sequence `ℕ ≃ eigenpairIndex`.
  have hsub_fin : ∀ t : ℝ, {i : dom.neumannCompactEmbedding.eigenpairIndex |
      dom.neumannEigenvalue i < t}.Finite := by
    intro t
    have hpos : 0 < max t 0 + 1 := by positivity
    let ε := (Real.sqrt (max t 0 + 1))⁻¹
    have hε : 0 < ε := by positivity
    refine (dom.neumannCompactEmbedding.finite_setOf_le_singularValue hε).subset fun i hi => ?_
    change ε ≤ dom.neumannCompactEmbedding.singularValue i
    change dom.neumannEigenvalue i < t at hi
    have h1 : 1 + dom.neumannEigenvalue i ≤ max t 0 + 1 := by
      linarith [hi.le, le_max_left t 0]
    have hsq : (dom.neumannCompactEmbedding.singularValue i)⁻¹ ^ 2 ≤ max t 0 + 1 := by
      rwa [← dom.one_add_neumannEigenvalue i]
    have hinv_le : (dom.neumannCompactEmbedding.singularValue i)⁻¹ ≤ Real.sqrt (max t 0 + 1) := by
      have hsp := inv_nonneg.mpr (dom.neumannCompactEmbedding.singularValue_pos i).le
      exact (Real.le_sqrt hsp hpos.le).mpr hsq
    exact (inv_le_comm₀ (Real.sqrt_pos.mpr hpos)
      (dom.neumannCompactEmbedding.singularValue_pos i)).mpr hinv_le
  obtain ⟨enum, henum_mono⟩ :=
    exists_monotone_equiv_nat dom.neumannEigenvalue dom.neumannEigenvalue_nonneg hsub_fin
  -- Orthogonal change of basis between `Rd.gridBasis V` and standard basis `e_j`.
  let b := Rd.gridBasis V
  let stdE : Fin d → V := fun j => EuclideanSpace.single j 1
  let Q : Fin d → Fin (Module.finrank ℝ V) → ℝ := fun j k => inner ℝ (b k) (stdE j)
  have hQ_col : ∀ j : Fin d, ∑ k, Q j k • b k = stdE j := fun j => b.sum_repr' (stdE j)
  have hQ_row : ∀ k : Fin (Module.finrank ℝ V), ∑ j : Fin d, Q j k • stdE j = b k := fun k => by
    ext j
    have hsum : (∑ i : Fin d, Q i k • stdE i) j = ∑ i : Fin d, Q i k * (stdE i) j := by
      change (WithLp.ofLp (∑ i : Fin d, Q i k • stdE i)) j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum, Finset.sum_eq_single j]
    · simp only [stdE, Q, PiLp.single_apply, ite_true, mul_one]
      rw [real_inner_comm]
      rw [EuclideanSpace.inner_single_left]
      simp
    · intro i _ hij; simp [stdE, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  -- Helper: bridge between `Rd.HasWeakLineDeriv` (along `b_k`) and `IsWeakGradient` (along `stdE_j`).
  have htest_split : ∀ (ψ : V → ℂ), TestFunction Ω ψ →
      ∃ (φ₁ φ₂ : 𝓓(dom.toOpens, ℝ)),
        (∀ x, ψ x = (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ)) ∧
        (∀ v x, fderiv ℝ ψ x v = (fderiv ℝ φ₁ x v : ℂ) + Complex.I * (fderiv ℝ φ₂ x v : ℂ)) := by
    intro ψ hψ
    let φ₁ : 𝓓(dom.toOpens, ℝ) :=
      ⟨fun x => (ψ x).re, Complex.reCLM.contDiff.comp hψ.1,
        hψ.2.1.comp_left Complex.zero_re,
        (closure_mono fun x hx => by
          simp only [Function.mem_support, ne_eq] at hx ⊢
          intro h0; exact hx (by rw [h0]; rfl)).trans hψ.2.2⟩
    let φ₂ : 𝓓(dom.toOpens, ℝ) :=
      ⟨fun x => (ψ x).im, Complex.imCLM.contDiff.comp hψ.1,
        hψ.2.1.comp_left Complex.zero_im,
        (closure_mono fun x hx => by
          simp only [Function.mem_support, ne_eq] at hx ⊢
          intro h0; exact hx (by rw [h0]; rfl)).trans hψ.2.2⟩
    refine ⟨φ₁, φ₂, fun x => by
        change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
        rw [mul_comm Complex.I]; exact (Complex.re_add_im (ψ x)).symm, fun v x => ?_⟩
    have hd : DifferentiableAt ℝ ψ x := (hψ.1.differentiable (by simp)).differentiableAt
    have hd1 : HasFDerivAt (fun y => (ψ y).re) (Complex.reCLM.comp (fderiv ℝ ψ x)) x :=
      Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt
    have hd2 : HasFDerivAt (fun y => (ψ y).im) (Complex.imCLM.comp (fderiv ℝ ψ x)) x :=
      Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt
    change fderiv ℝ ψ x v = ((fderiv ℝ (fun y => (ψ y).re) x v : ℝ) : ℂ) +
      Complex.I * ((fderiv ℝ (fun y => (ψ y).im) x v : ℝ) : ℂ)
    rw [hd1.fderiv, hd2.fderiv, mul_comm Complex.I]
    exact (Complex.re_add_im (fderiv ℝ ψ x v)).symm
  have hcoeFn_sum : ∀ {ι : Type} (t : Finset ι) (c : ι → ℂ) (v : ι → L2 Ω),
        ((∑ i ∈ t, c i • v i : L2 Ω) : V → ℂ) =ᵐ[volume.restrict Ω]
          fun x => ∑ i ∈ t, c i * v i x := by
      intro ι t c v; classical
      induction t using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx
        simpa using hx
      | insert a u ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • v a) (∑ i ∈ u, c i • v i),
          Lp.coeFn_smul (c a) (v a), ih] with x h1 h2 h3
        change (((c a • v a + ∑ i ∈ u, c i • v i : L2 Ω) : V → ℂ) x) = _
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
        exact (Finset.sum_insert (f := fun i => c i * v i x) ha).symm
  have hcs_deriv : ∀ (φ : 𝓓(dom.toOpens, ℝ)) (w : V),
      Continuous (fun x => (fderiv ℝ (φ : V → ℝ) x w : ℂ)) ∧
      HasCompactSupport (fun x => (fderiv ℝ (φ : V → ℝ) x w : ℂ)) := fun φ w =>
    ⟨Complex.continuous_ofReal.comp ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const),
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx => by
        by_contra hnot
        have heq : (φ : V → ℝ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hf0 : fderiv ℝ (φ : V → ℝ) x = 0 :=
          (hasFDerivAt_const (0 : ℝ) x |>.congr_of_eventuallyEq heq).fderiv
        rw [Function.mem_support, hf0] at hx; exact hx rfl⟩
  have hwd_to_wg : ∀ (w : Rd.neumannSpace dom.toOpens),
      IsWeakGradient Ω (w : Rd.ValueGradientL2 dom.toOpens).fst
        (fun j => ∑ k, (Q j k : ℂ) • (w : Rd.ValueGradientL2 dom.toOpens).snd k) := by
    intro w ψ hψ j
    obtain ⟨φ₁, φ₂, hφ_eq, hφ_fd⟩ := htest_split ψ hψ
    let u : L2 Ω := (w : Rd.ValueGradientL2 dom.toOpens).fst
    let h : Fin (Module.finrank ℝ V) → L2 Ω := fun k => (w : Rd.ValueGradientL2 dom.toOpens).snd k
    have hreal : ∀ (φ : 𝓓(dom.toOpens, ℝ)),
        ∫ x in Ω, u x * (fderiv ℝ φ x (stdE j) : ℂ) =
        -∫ x in Ω, (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ) := by
      intro φ
      have hfd_eq : ∀ x, fderiv ℝ φ x (stdE j) = ∑ k, Q j k * fderiv ℝ φ x (b k) := fun x => by
        rw [← hQ_col j, map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
      have hL : ∫ x in Ω, u x * (fderiv ℝ φ x (stdE j) : ℂ) =
          ∑ k, (Q j k : ℂ) * ∫ x, (∂^{fun _ : Fin 1 => b k} φ) x • u x := by
        have hzero : ∫ x in Ω, u x * (fderiv ℝ φ x (stdE j) : ℂ) =
            ∫ x, u x * (fderiv ℝ φ x (stdE j) : ℂ) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
          have hf0 : fderiv ℝ φ x = 0 := by
            have hnot : x ∉ tsupport φ := fun ht => hx (φ.tsupport_subset ht)
            have heq : (φ : V → ℝ) =ᶠ[𝓝 x] 0 := by
              filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            exact (hasFDerivAt_const (0 : ℝ) x |>.congr_of_eventuallyEq heq).fderiv
          simp [hf0]
        rw [hzero]
        have hpt : (fun x => u x * (fderiv ℝ φ x (stdE j) : ℂ)) =
            fun x => ∑ k, (Q j k : ℂ) * ((∂^{fun _ : Fin 1 => b k} φ) x • u x) := by
          ext x
          rw [hfd_eq x, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [LineDeriv.iteratedLineDerivOp_one, Rd.lineDerivOp_testFunction_apply,
            Complex.real_smul, Complex.ofReal_mul]
          ring
        rw [hpt, integral_sum' _ _ fun k _ => ?_]
        · exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        · have hloc := (w.2 k).locallyIntegrableOn
          have hint := (∂^{fun _ : Fin 1 => b k} φ).integrable_smul hloc
          exact hint.const_mul (Q j k : ℂ)
      have hR : ∫ x in Ω, (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ) =
          ∑ k, (Q j k : ℂ) * ∫ x, φ x • h k x := by
        have hzero : ∫ x in Ω, (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ) =
            ∫ x, (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
          have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hx (φ.tsupport_subset ht)
          simp [h0]
        rw [hzero]
        have hsum_ae := hcoeFn_sum Finset.univ (fun k => (Q j k : ℂ)) h
        have hae : (fun x => (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ)) =ᵐ[volume]
            fun x => ∑ k, (Q j k : ℂ) * (φ x • h k x) := by
          have hsum_ae' : ∀ᵐ x ∂volume, x ∈ Ω →
              (∑ k, (Q j k : ℂ) • h k) x = ∑ k, (Q j k : ℂ) * h k x :=
            (ae_restrict_iff' hopen.measurableSet).mp hsum_ae
          filter_upwards [hsum_ae'] with x hx
          by_cases hxΩ : x ∈ Ω
          · rw [hx hxΩ, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by rw [Complex.real_smul]; ring
          · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hxΩ (φ.tsupport_subset ht)
            simp [h0]
        have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ V))),
            Integrable (fun x => (Q j k : ℂ) * (φ x • h k x)) volume := fun k _ =>
          (φ.integrable_smul (w.2 k).locallyIntegrableOn_deriv).const_mul (Q j k : ℂ)
        rw [integral_congr_ae hae, integral_sum' Finset.univ _ hint_k]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      rw [hL, hR, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi := (w.2 k).integral_eq φ
      simp only [pow_one, neg_one_smul, Complex.real_smul] at hi ⊢
      have hi' : ∫ x, (φ x : ℂ) * (h k : V → ℂ) x =
          -∫ x, ((∂^{fun _ : Fin 1 => (Rd.gridBasis V) k} φ) x : ℂ) * (u : V → ℂ) x := hi
      change (Q j k : ℂ) * ∫ x, ((∂^{fun _ : Fin 1 => (Rd.gridBasis V) k} φ) x : ℂ) *
          (u : V → ℂ) x =
        -((Q j k : ℂ) * ∫ x, (φ x : ℂ) * (h k : V → ℂ) x)
      rw [hi']; ring
    have hsplit_int : ∀ (f : L2 Ω) (a b : V → ℂ),
        Continuous a → HasCompactSupport a → Continuous b → HasCompactSupport b →
        ∫ x in Ω, f x * (a x + Complex.I * b x) =
          (∫ x in Ω, f x * a x) + Complex.I * ∫ x in Ω, f x * b x := by
      intro f a b ha has hb hbs
      have hIa : IntegrableOn (fun x => f x * a x) Ω volume :=
        (Lp.memLp f).integrable_mul
          ((ha.memLp_of_hasCompactSupport has (p := 2)).mono_measure Measure.restrict_le_self)
      have hIb : IntegrableOn (fun x => f x * b x) Ω volume :=
        (Lp.memLp f).integrable_mul
          ((hb.memLp_of_hasCompactSupport hbs (p := 2)).mono_measure Measure.restrict_le_self)
      have hpt : (fun x => f x * (a x + Complex.I * b x)) =
          fun x => f x * a x + Complex.I * (f x * b x) := by ext x; ring
      rw [hpt, integral_add hIa (hIb.const_mul Complex.I), integral_const_mul]
    have hd_cs : ∀ (φ : 𝓓(dom.toOpens, ℝ)),
        Continuous (fun x => (fderiv ℝ φ x (stdE j) : ℂ)) ∧
        HasCompactSupport (fun x => (fderiv ℝ φ x (stdE j) : ℂ)) := fun φ =>
      ⟨Complex.continuous_ofReal.comp ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const),
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx => by
          by_contra hnot
          have heq : (φ : V → ℝ) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          have hf0 : fderiv ℝ φ x = 0 :=
            (hasFDerivAt_const (0 : ℝ) x |>.congr_of_eventuallyEq heq).fderiv
          exact hx (by simp [hf0])⟩
    let g : L2 Ω := ∑ k, (Q j k : ℂ) • h k
    have hL_eq : (fun x => u x * fderiv ℝ ψ x (stdE j)) =
        fun x => u x * ((fderiv ℝ (φ₁ : V → ℝ) x (stdE j) : ℂ) + Complex.I * (fderiv ℝ (φ₂ : V → ℝ) x (stdE j) : ℂ)) := by
      ext x; rw [hφ_fd (stdE j) x]
    have hR_eq : (fun x => g x * ψ x) =
        fun x => g x * ((φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ)) := by
      ext x; rw [hφ_eq x]
    change ∫ x in Ω, u x * fderiv ℝ ψ x (stdE j) = -∫ x in Ω, g x * ψ x
    rw [hL_eq, hR_eq]
    have h1 := hsplit_int u (fun x => (fderiv ℝ (φ₁ : V → ℝ) x (stdE j) : ℂ))
      (fun x => (fderiv ℝ (φ₂ : V → ℝ) x (stdE j) : ℂ))
      (hd_cs φ₁).1 (hd_cs φ₁).2 (hd_cs φ₂).1 (hd_cs φ₂).2
    have h2 := hsplit_int g (fun x => (φ₁ x : ℂ)) (fun x => (φ₂ x : ℂ))
      (Complex.continuous_ofReal.comp φ₁.continuous)
      (φ₁.hasCompactSupport.comp_left Complex.ofReal_zero)
      (Complex.continuous_ofReal.comp φ₂.continuous)
      (φ₂.hasCompactSupport.comp_left Complex.ofReal_zero)
    exact h1.trans (by
      rw [hreal φ₁, hreal φ₂]
      exact (show (-(∫ x in Ω, g x * (φ₁ x : ℂ)) + Complex.I * -∫ x in Ω, g x * (φ₂ x : ℂ)) =
          -((∫ x in Ω, g x * (φ₁ x : ℂ)) + Complex.I * ∫ x in Ω, g x * (φ₂ x : ℂ)) by ring).trans
        (congr_arg Neg.neg h2.symm))
  have hwg_to_ns : ∀ (v : L2 Ω) (hv : Fin d → L2 Ω), IsWeakGradient Ω v hv →
      ∃ w : Rd.neumannSpace dom.toOpens,
        (w : Rd.ValueGradientL2 dom.toOpens).fst = v ∧
        ∀ k, (w : Rd.ValueGradientL2 dom.toOpens).snd k = ∑ j : Fin d, (Q j k : ℂ) • hv j := by
    intro v hv hvg
    let hvec : Fin (Module.finrank ℝ V) → L2 Ω := fun k => ∑ j : Fin d, (Q j k : ℂ) • hv j
    have hv_loc : LocallyIntegrableOn (v : V → ℂ) dom.toOpens volume :=
      Rd.locallyIntegrableOn_of_memLp one_le_two (Lp.memLp v)
    have hmem : WithLp.toLp 2 (v, WithLp.toLp 2 hvec) ∈ Rd.neumannSpace dom.toOpens := by
      intro k
      let gk : L2 Ω := hvec k
      have hg_loc : LocallyIntegrableOn (gk : V → ℂ) dom.toOpens volume :=
        Rd.locallyIntegrableOn_of_memLp one_le_two (Lp.memLp gk)
      refine (Rd.hasWeakLineDeriv_iff_integral hv_loc hg_loc).mpr fun φ => ?_
      simp only [pow_one, neg_one_smul]
      let φC : V → ℂ := fun x => (φ x : ℂ)
      have hφC_test : TestFunction Ω φC :=
        ⟨Complex.ofRealCLM.contDiff.comp φ.contDiff,
          φ.hasCompactSupport.comp_left Complex.ofReal_zero,
          (closure_mono fun x hx => by simpa [φC] using hx).trans φ.tsupport_subset⟩
      have hfd_φC : ∀ j x, fderiv ℝ φC x (stdE j) = (fderiv ℝ φ x (stdE j) : ℂ) := fun j x => by
        have hd : DifferentiableAt ℝ φ x := (φ.contDiff.differentiable (by simp)).differentiableAt
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
        have heq : φC = Complex.ofRealCLM ∘ (φ : V → ℝ) := rfl
        rw [heq, hcomp.fderiv]; rfl
      have hL : ∫ x, φ x • hvec k x = ∑ j : Fin d, (Q j k : ℂ) * ∫ x in Ω, hv j x * φC x := by
        have hzero : ∫ x, φ x • hvec k x = ∫ x in Ω, hvec k x * φC x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
          · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only; rw [Complex.real_smul, mul_comm]
          · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hx (φ.tsupport_subset ht)
            simp [φC, h0]
        rw [hzero]
        have hsum_ae := hcoeFn_sum Finset.univ (fun j : Fin d => (Q j k : ℂ)) hv
        have hae : (fun x => hvec k x * φC x) =ᵐ[volume.restrict Ω]
            fun x => ∑ j : Fin d, (Q j k : ℂ) * (hv j x * φC x) := by
          filter_upwards [hsum_ae] with x hx
          rw [hx, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            Integrable (fun x => (Q j k : ℂ) * (hv j x * φC x)) (volume.restrict Ω) := fun j _ =>
          ((Lp.memLp (hv j)).integrable_mul
            (((Complex.continuous_ofReal.comp φ.continuous).memLp_of_hasCompactSupport
              (φ.hasCompactSupport.comp_left Complex.ofReal_zero) (p := 2)).mono_measure
              Measure.restrict_le_self)).const_mul (Q j k : ℂ)
        rw [integral_congr_ae hae, integral_sum' Finset.univ _ hint_j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      have hR : ∫ x, (∂^{fun _ : Fin 1 => b k} φ) x • v x =
          ∑ j : Fin d, (Q j k : ℂ) * ∫ x in Ω, v x * fderiv ℝ φC x (stdE j) := by
        have hzero : ∫ x, (∂^{fun _ : Fin 1 => b k} φ) x • v x =
            ∫ x in Ω, (∂^{fun _ : Fin 1 => b k} φ) x • v x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            have h0 : (∂^{fun _ : Fin 1 => b k} φ) x = 0 := image_eq_zero_of_notMem_tsupport
              (fun ht => hx ((∂^{fun _ : Fin 1 => b k} φ).tsupport_subset ht))
            rw [h0, zero_smul]).symm
        rw [hzero]
        have hfd_bk : ∀ x, fderiv ℝ φ x (b k) = ∑ j : Fin d, Q j k * fderiv ℝ φ x (stdE j) := fun x => by
          rw [← hQ_row k, map_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        have hpt : (fun x => (∂^{fun _ : Fin 1 => b k} φ) x • v x) =
            fun x => ∑ j : Fin d, (Q j k : ℂ) * (v x * fderiv ℝ φC x (stdE j)) := by
          ext x
          rw [LineDeriv.iteratedLineDerivOp_one, Rd.lineDerivOp_testFunction_apply,
            hfd_bk x, Complex.real_smul, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hfd_φC j x, Complex.ofReal_mul]; ring
        have hint_dj : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            Integrable (fun x => (Q j k : ℂ) * (v x * fderiv ℝ φC x (stdE j))) (volume.restrict Ω) := fun j _ => by
          have ⟨hc, hcs⟩ := hcs_deriv φ (stdE j)
          have hmem_d : MemLp (fun x => fderiv ℝ φC x (stdE j)) 2 (volume.restrict Ω) :=
            ((hc.memLp_of_hasCompactSupport hcs (p := 2)).mono_measure Measure.restrict_le_self).ae_eq
              (Eventually.of_forall fun x => (hfd_φC j x).symm)
          exact ((Lp.memLp v).integrable_mul hmem_d).const_mul (Q j k : ℂ)
        rw [hpt, integral_sum' Finset.univ _ hint_dj]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      rw [hL, hR, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hvg φC hφC_test j, mul_neg, neg_neg]
    exact ⟨⟨WithLp.toLp 2 (v, WithLp.toLp 2 hvec), hmem⟩, rfl, fun _ => rfl⟩
  -- Assemble the `NeumannEigenbasis Ω`.
  let efun (j : ℕ) := dom.neumannEigenfunction (enum j)
  let grad (j : ℕ) (m : Fin d) : L2 Ω :=
    ∑ k, (Q m k : ℂ) • (efun j : Rd.ValueGradientL2 dom.toOpens).snd k
  have heig_zero : dom.neumannEigenvalue (enum 0) = 0 := by
    obtain ⟨i0, hi0⟩ := dom.exists_neumannEigenvalue_eq_zero hne
    have hle : dom.neumannEigenvalue (enum 0) ≤ dom.neumannEigenvalue i0 := by
      have h : dom.neumannEigenvalue (enum 0) ≤ dom.neumannEigenvalue (enum (enum.symm i0)) :=
        henum_mono (Nat.zero_le (enum.symm i0))
      rwa [enum.apply_symm_apply] at h
    exact le_antisymm (hle.trans_eq hi0) (dom.neumannEigenvalue_nonneg _)
  let b0 : HilbertBasis dom.neumannCompactEmbedding.eigenpairIndex ℂ (L2 Ω) := dom.neumannScheme.basis
  obtain ⟨bn, hbn_apply⟩ := reindex_hilbertBasis b0 enum
  exact ⟨{
    basis := bn
    eig := fun j => dom.neumannEigenvalue (enum j)
    eig_nonneg := fun j => dom.neumannEigenvalue_nonneg (enum j)
    eig_zero := heig_zero
    eig_mono := henum_mono
    grad := grad
    isWeakGrad := fun j => by
      have hval : bn j = (efun j : Rd.ValueGradientL2 dom.toOpens).fst := by
        rw [hbn_apply]
        exact (dom.neumannEmbedding_neumannEigenfunction (enum j)).symm
      rw [hval]
      exact hwd_to_wg (efun j)
    weak_eq := fun j v hv hvg => by
      obtain ⟨w, hw_fst, hw_snd⟩ := hwg_to_ns v hv hvg
      let svec : Fin (Module.finrank ℝ V) → L2 Ω :=
        fun k => (efun j : Rd.ValueGradientL2 dom.toOpens).snd k
      have hsum_eq : ∑ m : Fin d, ⟪grad j m, hv m⟫_ℂ =
          ∑ k, ⟪(efun j : Rd.ValueGradientL2 dom.toOpens).snd k,
            (w : Rd.ValueGradientL2 dom.toOpens).snd k⟫_ℂ := by
        calc ∑ m : Fin d, ⟪grad j m, hv m⟫_ℂ
            = ∑ m : Fin d, ⟪∑ k, (Q m k : ℂ) • svec k, hv m⟫_ℂ := rfl
          _ = ∑ m : Fin d, ∑ k, (Q m k : ℂ) * ⟪svec k, hv m⟫_ℂ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [sum_inner]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [inner_smul_left, Complex.conj_ofReal]
          _ = ∑ k, ∑ m : Fin d, (Q m k : ℂ) * ⟪svec k, hv m⟫_ℂ := Finset.sum_comm
          _ = ∑ k, ⟪svec k, ∑ m : Fin d, (Q m k : ℂ) • hv m⟫_ℂ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              symm; rw [inner_sum]
              exact Finset.sum_congr rfl fun m _ => inner_smul_right _ _ _
          _ = ∑ k, ⟪(efun j : Rd.ValueGradientL2 dom.toOpens).snd k,
                (w : Rd.ValueGradientL2 dom.toOpens).snd k⟫_ℂ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              change ⟪svec k, ∑ m : Fin d, (Q m k : ℂ) • hv m⟫_ℂ =
                ⟪svec k, (w : Rd.ValueGradientL2 dom.toOpens).snd k⟫_ℂ
              rw [hw_snd k]
      rw [hsum_eq, dom.neumannEigenfunction_weak (enum j) w, hw_fst]
      have hval : bn j = (efun j : Rd.ValueGradientL2 dom.toOpens).fst := by
        rw [hbn_apply]
        exact (dom.neumannEmbedding_neumannEigenfunction (enum j)).symm
      rw [hval]; rfl
    finite_sublevel := fun t => (hsub_fin t).preimage enum.injective.injOn
  }⟩

end NeumannHalfOrder
