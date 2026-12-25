module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import DirichletHalfOrder.Defs

/-!
# Fourier convention, smooth test density, and Hilbert–Schmidt operators

This module formalizes Section 2 of the paper (`lem:fourier`, `lem:dense`, `lem:hs`):
* `fourierBar`, `fourierBarInv`: Fourier transform scaled to the paper's convention
  `ξ ↦ ∫ e^{-i ξ·y} g(y) dy` and inverse `y ↦ (2π)^{-n} ∫ e^{i ξ·y} h(ξ) dξ`.
* `fourierBar_eq_fourierIntegral`: exact relation to Mathlib's `Real.fourierIntegral`.
* `ae_eq_zero_of_orthogonal_test`: if `h ∈ L²(O; ℝ)` is orthogonal to every `φ ∈ C_c^∞(O; ℝ)`
  on an open set `O ⊆ ℝⁿ` of finite measure, then `h = 0` (`lem:dense`).
* `testFunction_dense`: density of `C_c^∞(O; ℝ)` in `L²(O; ℝ)` (`lem:dense`).
* `hsNormSq`, `hsNormSq_op_norm_le`: Hilbert–Schmidt norm and operator norm bound (`lem:hs`).
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology FourierTransform

namespace DirichletHalfOrder

/-- Complex `L²(ℝⁿ; ℂ)` with respect to Lebesgue measure. -/
noncomputable abbrev L2C (n : ℕ) :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Complex smooth compactly supported test functions `C_c^∞(O; ℂ)`. -/
def TestFunctionC {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- Fourier transform scaled to `ξ ↦ ∫ e^{-i ξ·y} g(y) dy` on `L¹(ℝⁿ; ℂ)`. -/
noncomputable def fourierBar {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * g y

/-- Inverse Fourier transform scaled to `y ↦ (2π)^{-n} ∫ e^{i ξ·y} h(ξ) dξ` on `L¹(ℝⁿ; ℂ)`. -/
noncomputable def fourierBarInv {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℂ)
    (y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi) ^ n : ℝ)⁻¹ •
    ∫ ξ : EuclideanSpace ℝ (Fin n), Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * h ξ

/-- Relation between `fourierBar` and Mathlib's `Real.fourierIntegral`:
`fourierBar g ξ = 𝓕 g ((2π)⁻¹ • ξ)`. -/
theorem fourierBar_eq_fourierIntegral {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierBar g ξ = 𝓕 g ((2 * Real.pi)⁻¹ • ξ) := by
  unfold fourierBar
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [inner_smul_right]
  rw [real_inner_comm ξ y]
  push_cast; field_simp [hpi]

/-- Helper: `L²(O)` norm of a real function `f` equals `√(∫_O f²)`. -/
lemma norm_toLp_real_eq_sqrt {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict O)) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x in O, f x ^ 2) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x in O, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]; simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans (Real.sq_sqrt
    (integral_nonneg fun _ => sq_nonneg _)).symm)

/-- Lemma `lem:dense`: for every open set `O ⊆ ℝⁿ` of finite measure, if `h ∈ L²(O; ℝ)` is
orthogonal to every `φ ∈ C_c^∞(O; ℝ)`, then `h = 0`. -/
theorem ae_eq_zero_of_orthogonal_test {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (hO_fin : volume O < ⊤) {h : L2 O}
    (hperp : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction O φ →
      ∫ x in O, h x * φ x = 0) :
    h = 0 := by
  have hO_meas : MeasurableSet O := hO.measurableSet
  have : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hO_fin⟩
  have hh_int : IntegrableOn (h : _ → ℝ) O volume := (Lp.memLp h).integrable one_le_two
  -- First show `∫_A h = 0` for every measurable `A ⊆ O`.
  have hset_zero : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ O →
      ∫ x in A, h x = 0 := by
    intro A hA hAO
    have hA_fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono hAO) hO_fin
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    set δ : ℝ := (ε / (‖h‖ + 1)) ^ 2
    have hδ : 0 < δ := by positivity
    obtain ⟨K, hKA, hK_comp, hAK⟩ :=
      hA.exists_isCompact_sdiff_lt hA_fin.ne (ENNReal.ofReal_pos.mpr (by linarith : 0 < δ / 2)).ne'
    obtain ⟨U', hAU', hU'_open, _, hU'A⟩ :=
      hA.exists_isOpen_sdiff_lt hA_fin.ne (ENNReal.ofReal_pos.mpr (by linarith : 0 < δ / 2)).ne'
    set U : Set (EuclideanSpace ℝ (Fin n)) := U' ∩ O
    have hU_open : IsOpen U := hU'_open.inter hO
    have hAU : A ⊆ U := Set.subset_inter hAU' hAO
    have hUO : U ⊆ O := Set.inter_subset_right
    have hUK_lt : volume (U \ K) < ENNReal.ofReal δ := by
      have hsub : U \ K ⊆ (U' \ A) ∪ (A \ K) := fun x ⟨hxU, hxK⟩ =>
        (em (x ∈ A)).elim (fun hxA => Or.inr ⟨hxA, hxK⟩) (fun hxA => Or.inl ⟨hxU.1, hxA⟩)
      calc volume (U \ K)
          ≤ volume ((U' \ A) ∪ (A \ K)) := measure_mono hsub
        _ ≤ volume (U' \ A) + volume (A \ K) := measure_union_le _ _
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hU'A hAK
        _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    -- Smooth cutoff `ψ : ℝⁿ → [0, 1]` equal to `1` on `K` with `tsupport ψ ⊆ U ⊆ O`.
    have hex_cutoff : ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
        TestFunction O ψ ∧ tsupport ψ ⊆ U ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) := by
      choose r hr_pos hr_sub using fun x : K =>
        Metric.isOpen_iff.mp hU_open x.1 (hKA.trans hAU x.2)
      obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x / 2))
        (fun x => Metric.isOpen_ball)
        (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hr_pos ⟨x, hx⟩])⟩)
      let bump (x : K) : ContDiffBump (x.1 : EuclideanSpace ℝ (Fin n)) :=
        ⟨r x / 2, 3 * r x / 4, by linarith [hr_pos x], by linarith [hr_pos x]⟩
      let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => 1 - ∏ x ∈ s, (1 - bump x y)
      have htsupp : tsupport ψ ⊆ U := by
        refine (closure_minimal (fun y hy => ?_)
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
      have hcd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
        have hprod_cd : ∀ t : Finset K, ContDiff ℝ (⊤ : ℕ∞) (fun y => ∏ x ∈ t, (1 - bump x y)) := by
          intro t; classical
          induction t using Finset.induction_on with
          | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ => (1 : ℝ)))
          | insert a t ha ih =>
            have : (fun y => ∏ x ∈ insert a t, (1 - bump x y)) =
                fun y => (1 - bump a y) * ∏ x ∈ t, (1 - bump x y) := by
              ext y; exact Finset.prod_insert ha
            rw [this]; exact (contDiff_const.sub (bump a).contDiff).mul ih
        exact contDiff_const.sub (hprod_cd s)
      have hsupp : HasCompactSupport ψ := by
        refine HasCompactSupport.of_support_subset_isCompact
          (s.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (3 * r x / 4)) fun y hy => ?_
        simp only [Function.mem_support, ψ, ne_eq, sub_eq_zero] at hy
        by_contra hnot; apply hy
        refine (Finset.prod_eq_one fun x hx => ?_).symm
        have hdist : 3 * r x / 4 ≤ dist y x.1 :=
          not_lt.mp fun hlt => hnot (Set.mem_biUnion hx (Metric.mem_closedBall.mpr hlt.le))
        rw [(bump x).zero_of_le_dist hdist, sub_zero]
      refine ⟨ψ, ⟨hcd, hsupp, htsupp.trans hUO⟩, htsupp, fun y => ?_, fun y hy => ?_⟩
      · have hprod_nn : 0 ≤ ∏ x ∈ s, (1 - bump x y) :=
          Finset.prod_nonneg fun x _ => sub_nonneg.mpr (bump x).le_one
        have hprod_le : ∏ x ∈ s, (1 - bump x y) ≤ 1 := by
          have haux : ∀ t : Finset K, ∏ x ∈ t, (1 - bump x y) ≤ 1 := fun t => by
            classical
            induction t using Finset.induction_on with
            | empty => simp
            | insert a u ha ih =>
              rw [Finset.prod_insert ha]
              calc (1 - bump a y) * ∏ x ∈ u, (1 - bump x y)
                  ≤ 1 * 1 := mul_le_mul (sub_le_self 1 (bump a).nonneg) ih
                    (Finset.prod_nonneg fun x _ => sub_nonneg.mpr (bump x).le_one) zero_le_one
                _ = 1 := one_mul 1
          exact haux s
        exact ⟨sub_nonneg.mpr hprod_le, sub_le_self 1 hprod_nn⟩
      · obtain ⟨x, hxs, hball⟩ := Set.mem_iUnion₂.mp (hs hy)
        have h1 : bump x y = 1 := (bump x).one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
        have hprod0 : ∏ x' ∈ s, (1 - bump x' y) = 0 :=
          Finset.prod_eq_zero hxs (by rw [h1, sub_self])
        change 1 - ∏ x' ∈ s, (1 - bump x' y) = 1
        rw [hprod0, sub_zero]
    obtain ⟨ψ, hψ_test, hψ_tsupp, hψ_bd, hψ_one⟩ := hex_cutoff
    have hdiff : ∫ x in A, h x = ∫ x in O, h x * (A.indicator (fun _ => (1 : ℝ)) x - ψ x) := by
      have h1 : ∫ x in O, h x * A.indicator (fun _ => (1 : ℝ)) x = ∫ x in A, h x := by
        have heq : (fun x => h x * A.indicator (fun _ => (1 : ℝ)) x) = A.indicator (h : _ → ℝ) := by
          ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [heq, setIntegral_indicator hA, Set.inter_eq_self_of_subset_right hAO]
      have h2_int : IntegrableOn (fun x => h x * ψ x) O volume :=
        hh_int.mul_bdd hψ_test.1.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bd x).1]; exact (hψ_bd x).2)
      have h1_int : IntegrableOn (fun x => h x * A.indicator (fun _ => (1 : ℝ)) x) O volume := by
        have heq : (fun x => h x * A.indicator (fun _ => (1 : ℝ)) x) = A.indicator (h : _ → ℝ) := by
          ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [heq]; exact hh_int.indicator hA
      simp_rw [mul_sub]
      rw [integral_sub h1_int h2_int, h1, hperp ψ hψ_test, sub_zero]
    rw [hdiff]
    have hUK_meas : MeasurableSet (U \ K) := hU_open.measurableSet.diff hK_comp.isClosed.measurableSet
    have hpt_bd : ∀ x, |A.indicator (fun _ => (1 : ℝ)) x - ψ x| ≤
        (U \ K).indicator (fun _ => (1 : ℝ)) x := fun x => by
      by_cases hxK : x ∈ K
      · simp only [Set.indicator_of_mem (hKA hxK), hψ_one x hxK, sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
      · by_cases hxU : x ∈ U
        · simp only [Set.indicator_of_mem (Set.mem_sdiff_of_mem hxU hxK)]
          by_cases hxA : x ∈ A
          · simp only [Set.indicator_of_mem hxA, abs_of_nonneg (sub_nonneg.mpr (hψ_bd x).2)]
            linarith [(hψ_bd x).1]
          · simp only [Set.indicator_of_notMem hxA, zero_sub, abs_neg, abs_of_nonneg (hψ_bd x).1]
            exact (hψ_bd x).2
        · have hxA : x ∉ A := fun h => hxU (hAU h)
          have hxψ : ψ x = 0 := by
            by_contra hne; exact hxU (hψ_tsupp (subset_tsupport ψ (Function.mem_support.mpr hne)))
          simp [hxA, hxU, hxψ]
    have hvu : MemLp ((U \ K).indicator (fun _ => (1 : ℝ))) 2 (volume.restrict O) :=
      MemLp.indicator hUK_meas.nullMeasurableSet (memLp_const (1 : ℝ))
    have hhu : MemLp (fun x => |h x|) 2 (volume.restrict O) := (Lp.memLp h).abs
    have hnorm_u : ‖hhu.toLp (fun x => |h x|)‖ = ‖h‖ := by
      rw [norm_toLp_real_eq_sqrt hhu]
      have hsq : ‖h‖ ^ 2 = ∫ x in O, |h x| ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp [sq])
      exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg h)).mp
        ((Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).trans hsq.symm)
    have hnorm_v : ‖hvu.toLp ((U \ K).indicator (fun _ => (1 : ℝ)))‖ =
        Real.sqrt (volume (U \ K)).toReal := by
      rw [norm_toLp_real_eq_sqrt hvu]; congr 1
      have heq : (fun x => ((U \ K).indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          (U \ K).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ U \ K <;> simp [hx]
      rw [heq, setIntegral_indicator hUK_meas,
        Set.inter_eq_self_of_subset_right (Set.sdiff_subset.trans hUO)]
      simp [Measure.real_def]
    have hCS : ‖∫ x in O, h x * (A.indicator (fun _ => (1 : ℝ)) x - ψ x)‖ ≤
        ‖h‖ * Real.sqrt (volume (U \ K)).toReal := by
      have h1 : ‖∫ x in O, h x * (A.indicator (fun _ => (1 : ℝ)) x - ψ x)‖ ≤
          ∫ x in O, |h x| * (U \ K).indicator (fun _ => (1 : ℝ)) x := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((hh_int.norm.indicator hUK_meas).congr
            (Eventually.of_forall fun x => by by_cases hx : x ∈ U \ K <;> simp [hx]))
          (Eventually.of_forall fun x => by
            dsimp only; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hpt_bd x) (abs_nonneg _))
      have h2 : ∫ x in O, |h x| * (U \ K).indicator (fun _ => (1 : ℝ)) x =
          inner ℝ (hhu.toLp (fun x => |h x|)) (hvu.toLp ((U \ K).indicator (fun _ => (1 : ℝ)))) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hhu.coeFn_toLp, hvu.coeFn_toLp] with x hxu hxv
        rw [hxu, hxv]; simp [mul_comm]
      calc ‖∫ x in O, h x * (A.indicator (fun _ => (1 : ℝ)) x - ψ x)‖
          ≤ inner ℝ (hhu.toLp (fun x => |h x|)) (hvu.toLp ((U \ K).indicator (fun _ => (1 : ℝ)))) := by
            rwa [← h2]
        _ ≤ ‖hhu.toLp (fun x => |h x|)‖ * ‖hvu.toLp ((U \ K).indicator (fun _ => (1 : ℝ)))‖ :=
            real_inner_le_norm _ _
        _ = ‖h‖ * Real.sqrt (volume (U \ K)).toReal := by rw [hnorm_u, hnorm_v]
    have hsqrt_lt : Real.sqrt (volume (U \ K)).toReal < ε / (‖h‖ + 1) := by
      have hto : (volume (U \ K)).toReal < δ := by
        rw [← ENNReal.toReal_ofReal hδ.le]
        exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hUK_lt
      calc Real.sqrt (volume (U \ K)).toReal
          < Real.sqrt δ := Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hto
        _ = ε / (‖h‖ + 1) := Real.sqrt_sq (by positivity)
    calc ‖∫ x in O, h x * (A.indicator (fun _ => (1 : ℝ)) x - ψ x)‖
        ≤ ‖h‖ * Real.sqrt (volume (U \ K)).toReal := hCS
      _ ≤ (‖h‖ + 1) * (ε / (‖h‖ + 1)) :=
          mul_le_mul (by linarith) hsqrt_lt.le (Real.sqrt_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Use a measurable representative `h0` of `h` to test on `{h0 > 0}` and `{h0 < 0}`.
  let h0 := (Lp.aestronglyMeasurable h).mk h
  have hh0_ae : (h : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict O] h0 :=
    (Lp.aestronglyMeasurable h).ae_eq_mk
  have hh0_meas : Measurable h0 := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hh0_int : IntegrableOn h0 O volume := hh_int.congr hh0_ae
  have hpos_zero : ∀ (f : ℝ → ℝ), Measurable f →
      (∀ S : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet S → S ⊆ O → ∫ x in S, f (h0 x) = 0) →
      IntegrableOn (fun x => f (h0 x)) O volume →
      ∀ᵐ x ∂(volume.restrict O), f (h0 x) ≤ 0 := by
    intro f hf_meas hf_lin hf_int
    let A := O ∩ {x | 0 < f (h0 x)}
    have hA_meas : MeasurableSet A :=
      hO_meas.inter (measurableSet_lt measurable_const (hf_meas.comp hh0_meas))
    have hA_nn : 0 ≤ᵐ[volume.restrict A] fun x => f (h0 x) := by
      filter_upwards [ae_restrict_mem hA_meas] with x hx; exact hx.2.le
    have hA_ae := (integral_eq_zero_iff_of_nonneg_ae hA_nn
      (hf_int.mono_set Set.inter_subset_left)).mp (hf_lin A hA_meas Set.inter_subset_left)
    have hnull : volume A = 0 := by
      have : ∀ᵐ x ∂(volume.restrict A), False := by
        filter_upwards [hA_ae, ae_restrict_mem hA_meas] with x hx0 hxA; exact hxA.2.ne' hx0
      exact by simpa [ae_iff] using this
    rw [ae_restrict_iff' hO_meas, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    simp only [Set.mem_ofPred_eq, not_imp, not_le] at hx; exact hx
  have hS_eq : ∀ S : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet S → S ⊆ O →
      ∫ x in S, h0 x = 0 := fun S hS hSO => by
    have h1 := hset_zero S hS hSO
    have hh0_S : (h : _ → ℝ) =ᵐ[volume.restrict S] h0 := ae_restrict_of_ae_restrict_of_subset hSO hh0_ae
    rwa [setIntegral_congr_ae hS (by filter_upwards [ae_restrict_iff' hS |>.mp hh0_S] with x hx hxS; exact hx hxS)] at h1
  have hle : ∀ᵐ x ∂(volume.restrict O), h0 x ≤ 0 :=
    hpos_zero id measurable_id hS_eq hh0_int
  have hge : ∀ᵐ x ∂(volume.restrict O), -h0 x ≤ 0 :=
    hpos_zero Neg.neg measurable_neg (fun S hS hSO => by rw [integral_neg, hS_eq S hS hSO, neg_zero]) hh0_int.neg
  apply Lp.ext
  filter_upwards [hh0_ae, hle, hge, Lp.coeFn_zero ℝ 2 (volume.restrict O)] with x hx h1 h2 h0
  rw [hx, h0, Pi.zero_apply]; linarith

/-- Helper (`lem:hs`): operator norm bound from a finite Hilbert–Schmidt sum
with respect to a `HilbertBasis`. -/
theorem op_norm_sq_le_hs_sum {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (b : HilbertBasis ι ℝ H₁) (B : H₁ →L[ℝ] H₂) {C : ℝ} (_hC : 0 ≤ C)
    (hs : ∀ s : Finset ι, ∑ i ∈ s, ‖B (b i)‖ ^ 2 ≤ C) :
    ∀ x : H₁, ‖B x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  intro x
  have hsum_x : HasSum (fun i : ι => ⟪b i, x⟫_ℝ • b i) x := by
    simpa [b.repr_apply_apply] using b.hasSum_repr x
  have hsum_Bx : HasSum (fun i : ι => ⟪b i, x⟫_ℝ • B (b i)) (B x) := by
    simpa [map_smul] using B.hasSum hsum_x
  have hfin : ∀ s : Finset ι, ‖∑ i ∈ s, ⟪b i, x⟫_ℝ • B (b i)‖ ^ 2 ≤ C * ‖x‖ ^ 2 := fun s => by
    have htri : ‖∑ i ∈ s, ⟪b i, x⟫_ℝ • B (b i)‖ ≤ ∑ i ∈ s, |⟪b i, x⟫_ℝ| * ‖B (b i)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs : (∑ i ∈ s, |⟪b i, x⟫_ℝ| * ‖B (b i)‖) ^ 2 ≤
        (∑ i ∈ s, ⟪b i, x⟫_ℝ ^ 2) * (∑ i ∈ s, ‖B (b i)‖ ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |⟪b i, x⟫_ℝ|) (fun i => ‖B (b i)‖)
      simpa only [sq_abs] using h
    have hpar : ∑ i ∈ s, ⟪b i, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hp := b.hasSum_inner_mul_inner x x
      have h1 : HasSum (fun i : ι => ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
        simpa [real_inner_comm x, sq, real_inner_self_eq_norm_sq] using hp
      exact h1.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq h1.tsum_eq
    calc ‖∑ i ∈ s, ⟪b i, x⟫_ℝ • B (b i)‖ ^ 2
        ≤ (∑ i ∈ s, |⟪b i, x⟫_ℝ| * ‖B (b i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i ∈ s, ⟪b i, x⟫_ℝ ^ 2) * (∑ i ∈ s, ‖B (b i)‖ ^ 2) := hcs
      _ ≤ ‖x‖ ^ 2 * C := mul_le_mul hpar (hs s) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = C * ‖x‖ ^ 2 := mul_comm _ _
  have htend : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, ⟪b i, x⟫_ℝ • B (b i)‖ ^ 2)
      atTop (𝓝 (‖B x‖ ^ 2)) :=
    (hsum_Bx.norm).pow 2
  exact le_of_tendsto htend (Eventually.of_forall hfin)

end DirichletHalfOrder
