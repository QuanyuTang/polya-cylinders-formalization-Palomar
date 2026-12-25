module

public import Mathlib
public import FunctionSpaces.Domains.Spectral.NeumannEigenbasis
public import NeumannHalfOrder.Spectral
public import NeumannHalfOrder.Constants
public import PolyaCylinders.Defs

/-!
# Neumann eigenbasis for bounded domains with compact embedding `H¹(Ω) ↪ L²(Ω)`

Proves:
1. `h1EquivNeumannSpace`: the orthogonal change of basis between the standard basis
   `EuclideanSpace.single j 1` and `Rd.gridBasis V` induces a linear isometry equivalence
   `H1Submodule Ω ≃ₗᵢ[ℂ] Rd.neumannSpace ⟨Ω, hopen⟩` commuting with the embedding into `L²(Ω)`.
2. `isCompactOperator_h1ToL2_iff`: `IsCompactOperator (h1ToL2 n Ω) ↔ IsCompactOperator (Rd.neumannEmbedding ⟨Ω, hopen⟩)`.
3. `isBoundedDomainCompactH1_of_lipschitz`: every connected nonempty bounded Lipschitz open set
   satisfies `IsBoundedDomainCompactH1`.
4. `exists_neumannEigenbasis_of_compact_H1`: every `Ω ⊂ ℝ^n` (`n ≥ 1`) satisfying
   `IsBoundedDomainCompactH1 n Ω` admits a `NeumannHalfOrder.NeumannEigenbasis Ω`.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology LineDeriv Distributions

namespace PolyaCylinders

/-- Helper: `∑ i ∈ t, c i • v i` agrees a.e. with the pointwise sum. -/
private lemma coeFn_finset_sum_smul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} (t : Finset ι) (c : ι → ℂ) (v : ι → NeumannHalfOrder.L2 Ω) :
    ((∑ i ∈ t, c i • v i : NeumannHalfOrder.L2 Ω) : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume.restrict Ω] fun x => ∑ i ∈ t, c i * v i x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx
    simpa using hx
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • v a) (∑ i ∈ u, c i • v i),
      Lp.coeFn_smul (c a) (v a), ih] with x h1 h2 h3
    change (((c a • v a + ∑ i ∈ u, c i • v i : NeumannHalfOrder.L2 Ω) : _ → ℂ) x) = _
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    exact (Finset.sum_insert (f := fun i => c i * v i x) ha).symm

/-- Helper: finite-sum linearity of the Bochner integral. -/
private lemma integral_finset_sum_eq {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ :=
  integral_finsetSum s hf

/-- Helper: splitting a complex test function `ψ = φ₁ + i φ₂` into two real test functions. -/
private lemma testFunction_split {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (hψ : NeumannHalfOrder.TestFunction Ω ψ) :
    ∃ (φ₁ φ₂ : 𝓓(⟨Ω, hopen⟩, ℝ)),
      (∀ x, ψ x = (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ)) ∧
      (∀ v x, fderiv ℝ ψ x v = (fderiv ℝ φ₁ x v : ℂ) + Complex.I * (fderiv ℝ φ₂ x v : ℂ)) := by
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hopen⟩
  let φ₁ : 𝓓(U, ℝ) :=
    ⟨fun x => (ψ x).re, Complex.reCLM.contDiff.comp hψ.1,
      hψ.2.1.comp_left Complex.zero_re,
      (closure_mono fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro h0; exact hx (by rw [h0]; rfl)).trans hψ.2.2⟩
  let φ₂ : 𝓓(U, ℝ) :=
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

private lemma h1Submodule_inner_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (u w : H1Submodule Ω) :
    ⟪u, w⟫_ℂ = ⟪u.1.fst, w.1.fst⟫_ℂ + ∑ m : Fin n, ⟪u.1.snd m, w.1.snd m⟫_ℂ := by
  rw [Submodule.coe_inner, WithLp.prod_inner_apply, PiLp.inner_apply]; rfl

private lemma neumannSpace_inner_eq {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    (u w : Rd.neumannSpace U) :
    ⟪u, w⟫_ℂ = ⟪(u : Rd.ValueGradientL2 U).fst, (w : Rd.ValueGradientL2 U).fst⟫_ℂ +
      ∑ k, ⟪(u : Rd.ValueGradientL2 U).snd k, (w : Rd.ValueGradientL2 U).snd k⟫_ℂ :=
  Rd.inner_neumannSpace u w

set_option maxHeartbeats 800000 in
theorem exists_h1EquivNeumannSpace {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) :
    ∃ e : H1Submodule Ω ≃ₗᵢ[ℂ] Rd.neumannSpace (⟨Ω, hopen⟩ : Opens (EuclideanSpace ℝ (Fin n))),
      (∀ p, Rd.neumannEmbedding (⟨Ω, hopen⟩ : Opens (EuclideanSpace ℝ (Fin n))) (e p) = h1ToL2 n Ω p) ∧
      (∀ p q, ⟪e p, e q⟫_ℂ = ⟪p, q⟫_ℂ) := by
  let V := EuclideanSpace ℝ (Fin n)
  let U : Opens V := ⟨Ω, hopen⟩
  let b := Rd.gridBasis V
  let stdE : Fin n → V := fun j => EuclideanSpace.single j 1
  let Q : Fin n → Fin (Module.finrank ℝ V) → ℝ := fun j k => inner ℝ (b k) (stdE j)
  have hQ_col : ∀ j : Fin n, ∑ k, Q j k • b k = stdE j := fun j => b.sum_repr' (stdE j)
  have hQ_row : ∀ k : Fin (Module.finrank ℝ V), ∑ j : Fin n, Q j k • stdE j = b k := fun k => by
    ext j
    have hsum : (∑ i : Fin n, Q i k • stdE i) j = ∑ i : Fin n, Q i k * (stdE i) j := by
      change (WithLp.ofLp (∑ i : Fin n, Q i k • stdE i)) j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum, Finset.sum_eq_single j]
    · simp only [stdE, Q, PiLp.single_apply, ite_true, mul_one]
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    · intro i _ hij; simp [stdE, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hQ_orth1 : ∀ j j' : Fin n, ∑ k, Q j k * Q j' k = if j = j' then 1 else 0 := fun j j' => by
    have h : inner ℝ (stdE j) (stdE j') = ∑ k, Q j k * Q j' k := by
      conv_lhs => rw [← hQ_col j, ← hQ_col j']
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [← h, EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hjj : j = j' <;> simp [hjj]
  have hQ_orth2 : ∀ k k' : Fin (Module.finrank ℝ V),
      ∑ j : Fin n, Q j k * Q j k' = if k = k' then 1 else 0 := fun k k' => by
    have h : inner ℝ (b k) (b k') = ∑ j : Fin n, Q j k * Q j k' := by
      conv_lhs => rw [← hQ_row k, ← hQ_row k']
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · have hn1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
        simp only [stdE, real_inner_self_eq_norm_sq, hn1, one_pow]
        ring
      · intro i _ hij
        have hz : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
          rw [EuclideanSpace.inner_single_left]; simp [hij.symm]
        simp only [stdE, hz, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← h, orthonormal_iff_ite.mp b.orthonormal]
  have hcs_deriv : ∀ (φ : 𝓓(U, ℝ)) (w : V),
      Continuous (fun x => (fderiv ℝ (φ : V → ℝ) x w : ℂ)) ∧
      HasCompactSupport (fun x => (fderiv ℝ (φ : V → ℝ) x w : ℂ)) := fun φ w =>
    ⟨Complex.continuous_ofReal.comp ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const),
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx => by
        by_contra hnot
        have heq : (φ : V → ℝ) =ᶠ[nhds x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hf0 : fderiv ℝ (φ : V → ℝ) x = 0 :=
          (hasFDerivAt_const (0 : ℝ) x |>.congr_of_eventuallyEq heq).fderiv
        rw [Function.mem_support, hf0] at hx; exact hx rfl⟩
  let fwd : H1Submodule Ω → Rd.neumannSpace U := fun p =>
    ⟨WithLp.toLp 2 (p.1.fst, WithLp.toLp 2 fun k => ∑ j : Fin n, (Q j k : ℂ) • p.1.snd j), by
      intro k
      let v : NeumannHalfOrder.L2 Ω := p.1.fst
      let hv : Fin n → NeumannHalfOrder.L2 Ω := p.1.snd
      let hvec : NeumannHalfOrder.L2 Ω := ∑ j : Fin n, (Q j k : ℂ) • hv j
      have hv_loc : LocallyIntegrableOn (v : V → ℂ) U volume :=
        Rd.locallyIntegrableOn_of_memLp one_le_two (Lp.memLp v)
      have hg_loc : LocallyIntegrableOn (hvec : V → ℂ) U volume :=
        Rd.locallyIntegrableOn_of_memLp one_le_two (Lp.memLp hvec)
      refine (Rd.hasWeakLineDeriv_iff_integral hv_loc hg_loc).mpr fun φ => ?_
      simp only [pow_one, neg_one_smul]
      let φC : V → ℂ := fun x => (φ x : ℂ)
      have hφC_test : NeumannHalfOrder.TestFunction Ω φC :=
        ⟨Complex.ofRealCLM.contDiff.comp φ.contDiff,
          φ.hasCompactSupport.comp_left Complex.ofReal_zero,
          (closure_mono fun x hx => by simpa [φC] using hx).trans φ.tsupport_subset⟩
      have hfd_φC : ∀ j x, fderiv ℝ φC x (stdE j) = (fderiv ℝ φ x (stdE j) : ℂ) := fun j x => by
        have hd : DifferentiableAt ℝ φ x := (φ.contDiff.differentiable (by simp)).differentiableAt
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
        change fderiv ℝ (Complex.ofRealCLM ∘ (φ : V → ℝ)) x (stdE j) = _
        rw [hcomp.fderiv]; rfl
      have hL : ∫ x, φ x • hvec x = ∑ j : Fin n, (Q j k : ℂ) * ∫ x in Ω, hv j x * φC x := by
        have hzero : ∫ x, φ x • hvec x = ∫ x in Ω, hvec x * φC x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
          · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only; rw [Complex.real_smul, mul_comm]
          · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hx (φ.tsupport_subset ht)
            simp [φC, h0]
        rw [hzero]
        have hsum_ae := coeFn_finset_sum_smul Finset.univ (fun j : Fin n => (Q j k : ℂ)) hv
        have hae : (fun x => hvec x * φC x) =ᵐ[volume.restrict Ω]
            fun x => ∑ j : Fin n, (Q j k : ℂ) * (hv j x * φC x) := by
          filter_upwards [hsum_ae] with x hx
          rw [hx, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            Integrable (fun x => (Q j k : ℂ) * (hv j x * φC x)) (volume.restrict Ω) := fun j _ =>
          ((Lp.memLp (hv j)).integrable_mul
            (((Complex.continuous_ofReal.comp φ.continuous).memLp_of_hasCompactSupport
              (φ.hasCompactSupport.comp_left Complex.ofReal_zero) (p := 2)).mono_measure
              Measure.restrict_le_self)).const_mul (Q j k : ℂ)
        rw [integral_congr_ae hae, integral_finset_sum_eq Finset.univ _ hint_j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      have hR : ∫ x, (∂^{fun _ : Fin 1 => b k} φ) x • v x =
          ∑ j : Fin n, (Q j k : ℂ) * ∫ x in Ω, v x * fderiv ℝ φC x (stdE j) := by
        have hzero : ∫ x, (∂^{fun _ : Fin 1 => b k} φ) x • v x =
            ∫ x in Ω, (∂^{fun _ : Fin 1 => b k} φ) x • v x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            have h0 : (∂^{fun _ : Fin 1 => b k} φ) x = 0 := image_eq_zero_of_notMem_tsupport
              (fun ht => hx ((∂^{fun _ : Fin 1 => b k} φ).tsupport_subset ht))
            rw [h0, zero_smul]).symm
        rw [hzero]
        have hfd_bk : ∀ x, fderiv ℝ φ x (b k) = ∑ j : Fin n, Q j k * fderiv ℝ φ x (stdE j) := fun x => by
          rw [← hQ_row k, map_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        have hpt : (fun x => (∂^{fun _ : Fin 1 => b k} φ) x • v x) =
            fun x => ∑ j : Fin n, (Q j k : ℂ) * (v x * fderiv ℝ φC x (stdE j)) := by
          ext x
          rw [LineDeriv.iteratedLineDerivOp_one, Rd.lineDerivOp_testFunction_apply,
            hfd_bk x, Complex.real_smul, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hfd_φC j x, Complex.ofReal_mul]; ring
        have hint_dj : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            Integrable (fun x => (Q j k : ℂ) * (v x * fderiv ℝ φC x (stdE j))) (volume.restrict Ω) := fun j _ => by
          have ⟨hc, hcs⟩ := hcs_deriv φ (stdE j)
          have hmem_d : MemLp (fun x => fderiv ℝ φC x (stdE j)) 2 (volume.restrict Ω) :=
            ((hc.memLp_of_hasCompactSupport hcs (p := 2)).mono_measure Measure.restrict_le_self).ae_eq
              (Eventually.of_forall fun x => (hfd_φC j x).symm)
          exact ((Lp.memLp v).integrable_mul hmem_d).const_mul (Q j k : ℂ)
        rw [hpt, integral_finset_sum_eq Finset.univ _ hint_dj]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      rw [hL, hR, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [p.2 φC hφC_test j, mul_neg, neg_neg]⟩
  let bwd : Rd.neumannSpace U → H1Submodule Ω := fun w =>
    ⟨WithLp.toLp 2 ((w : Rd.ValueGradientL2 U).fst,
        WithLp.toLp 2 fun j => ∑ k, (Q j k : ℂ) • (w : Rd.ValueGradientL2 U).snd k), by
      intro ψ hψ j
      obtain ⟨φ₁, φ₂, hφ_eq, hφ_fd⟩ := testFunction_split hopen ψ hψ
      let u : NeumannHalfOrder.L2 Ω := (w : Rd.ValueGradientL2 U).fst
      let h : Fin (Module.finrank ℝ V) → NeumannHalfOrder.L2 Ω := fun k => (w : Rd.ValueGradientL2 U).snd k
      have hreal : ∀ (φ : 𝓓(U, ℝ)),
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
              have heq : (φ : V → ℝ) =ᶠ[nhds x] 0 := by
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
              Complex.real_smul, Complex.ofReal_mul]; ring
          rw [hpt, integral_finset_sum_eq _ _ fun k _ =>
            ((∂^{fun _ : Fin 1 => b k} φ).integrable_smul (w.2 k).locallyIntegrableOn).const_mul (Q j k : ℂ)]
          exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        have hR : ∫ x in Ω, (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ) =
            ∑ k, (Q j k : ℂ) * ∫ x, φ x • h k x := by
          have hzero : ∫ x in Ω, (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ) =
              ∫ x, (∑ k, (Q j k : ℂ) • h k) x * (φ x : ℂ) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
            have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hx (φ.tsupport_subset ht)
            simp [h0]
          rw [hzero]
          have hsum_ae := coeFn_finset_sum_smul Finset.univ (fun k => (Q j k : ℂ)) h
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
          rw [integral_congr_ae hae, integral_finset_sum_eq Finset.univ _ hint_k]
          exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        rw [hL, hR, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hi := (w.2 k).integral_eq φ
        simp only [pow_one, neg_one_smul, Complex.real_smul] at hi ⊢
        change (Q j k : ℂ) * ∫ x, ((∂^{fun _ : Fin 1 => b k} φ) x : ℂ) * (u : V → ℂ) x =
          -((Q j k : ℂ) * ∫ x, (φ x : ℂ) * (h k : V → ℂ) x)
        have hi' : ∫ x, (φ x : ℂ) * (h k : V → ℂ) x =
            -∫ x, ((∂^{fun _ : Fin 1 => b k} φ) x : ℂ) * (u : V → ℂ) x := hi
        rw [hi']; ring
      have hsplit_int : ∀ (f : NeumannHalfOrder.L2 Ω) (a b : V → ℂ),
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
      let g : NeumannHalfOrder.L2 Ω := ∑ k, (Q j k : ℂ) • h k
      change ∫ x in Ω, u x * fderiv ℝ ψ x (stdE j) = -∫ x in Ω, g x * ψ x
      have hL_eq : (fun x => u x * fderiv ℝ ψ x (stdE j)) =
          fun x => u x * ((fderiv ℝ (φ₁ : V → ℝ) x (stdE j) : ℂ) +
            Complex.I * (fderiv ℝ (φ₂ : V → ℝ) x (stdE j) : ℂ)) := by
        ext x; rw [hφ_fd (stdE j) x]
      have hR_eq : (fun x => g x * ψ x) =
          fun x => g x * ((φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ)) := by
        ext x; rw [hφ_eq x]
      rw [hL_eq, hR_eq]
      have h1 := hsplit_int u (fun x => (fderiv ℝ (φ₁ : V → ℝ) x (stdE j) : ℂ))
        (fun x => (fderiv ℝ (φ₂ : V → ℝ) x (stdE j) : ℂ))
        (hcs_deriv φ₁ (stdE j)).1 (hcs_deriv φ₁ (stdE j)).2
        (hcs_deriv φ₂ (stdE j)).1 (hcs_deriv φ₂ (stdE j)).2
      have h2 := hsplit_int g (fun x => (φ₁ x : ℂ)) (fun x => (φ₂ x : ℂ))
        (Complex.continuous_ofReal.comp φ₁.continuous)
        (φ₁.hasCompactSupport.comp_left Complex.ofReal_zero)
        (Complex.continuous_ofReal.comp φ₂.continuous)
        (φ₂.hasCompactSupport.comp_left Complex.ofReal_zero)
      rw [h1, h2, hreal φ₁, hreal φ₂]; ring⟩
  let e : H1Submodule Ω ≃ₗᵢ[ℂ] Rd.neumannSpace (⟨Ω, hopen⟩ : Opens (EuclideanSpace ℝ (Fin n))) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun p => by
        apply Subtype.ext; apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
        apply WithLp.ofLp_injective 2; ext1 j
        change ∑ k, (Q j k : ℂ) • ∑ j' : Fin n, (Q j' k : ℂ) • p.1.snd j' = p.1.snd j
        simp_rw [Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, ← Complex.ofReal_sum, hQ_orth1 j]
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [Ne.symm hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun w => by
        apply Subtype.ext; apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
        apply WithLp.ofLp_injective 2; ext1 k
        change ∑ j : Fin n, (Q j k : ℂ) • ∑ k', (Q j k' : ℂ) • (w : Rd.ValueGradientL2 U).snd k' =
          (w : Rd.ValueGradientL2 U).snd k
        simp_rw [Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, ← Complex.ofReal_sum, hQ_orth2 k]
        rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hxk; simp [Ne.symm hxk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      map_add' := fun p q => by
        apply Subtype.ext; apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
        apply WithLp.ofLp_injective 2; ext1 k
        change ∑ j : Fin n, (Q j k : ℂ) • (p.1.snd j + q.1.snd j) =
          (∑ j : Fin n, (Q j k : ℂ) • p.1.snd j) + ∑ j : Fin n, (Q j k : ℂ) • q.1.snd j
        simp_rw [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c p => by
        apply Subtype.ext; apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
        apply WithLp.ofLp_injective 2; ext1 k
        change ∑ j : Fin n, (Q j k : ℂ) • (c • p.1.snd j) =
          c • ∑ j : Fin n, (Q j k : ℂ) • p.1.snd j
        simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      norm_map' := fun p => by
        have hsq : ‖fwd p‖ ^ 2 = ‖p‖ ^ 2 := by
          change ‖(fwd p).1‖ ^ 2 = ‖p.1‖ ^ 2
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          congr 1
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          have hnorm_sum : ∑ k, ‖∑ j : Fin n, (Q j k : ℂ) • p.1.snd j‖ ^ 2 =
              ∑ j : Fin n, ‖p.1.snd j‖ ^ 2 := by
            have hc : ((∑ k, ‖∑ j : Fin n, (Q j k : ℂ) • p.1.snd j‖ ^ 2 : ℝ) : ℂ) =
                ((∑ j : Fin n, ‖p.1.snd j‖ ^ 2 : ℝ) : ℂ) := by
              have hinner : ∀ x : NeumannHalfOrder.L2 Ω, ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := fun x => by
                rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
              rw [Complex.ofReal_sum, Complex.ofReal_sum]
              simp_rw [hinner, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
                Complex.conj_ofReal]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              calc ∑ j' : Fin n, ∑ k, (Q j k : ℂ) * ((Q j' k : ℂ) * inner ℂ (p.1.snd j) (p.1.snd j'))
                  = ∑ j' : Fin n, ((∑ k, Q j k * Q j' k : ℝ) : ℂ) * inner ℂ (p.1.snd j) (p.1.snd j') := by
                    refine Finset.sum_congr rfl fun j' _ => ?_
                    rw [Complex.ofReal_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
                _ = inner ℂ (p.1.snd j) (p.1.snd j) := by
                    simp_rw [hQ_orth1 j]
                    rw [Finset.sum_eq_single j]
                    · simp
                    · intro x _ hxj; simp [Ne.symm hxj]
                    · intro hj; exact absurd (Finset.mem_univ j) hj
            exact Complex.ofReal_injective hc
          exact hnorm_sum
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  refine ⟨e, fun _ => rfl, fun p q => ?_⟩
  rw [neumannSpace_inner_eq (e p) (e q), h1Submodule_inner_eq p q]
  congr 1
  change ∑ k, ⟪∑ j : Fin n, (Q j k : ℂ) • p.1.snd j, ∑ j' : Fin n, (Q j' k : ℂ) • q.1.snd j'⟫_ℂ =
    ∑ j : Fin n, ⟪p.1.snd j, q.1.snd j⟫_ℂ
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  calc ∑ j' : Fin n, ∑ k, (Q j k : ℂ) * ((Q j' k : ℂ) * ⟪p.1.snd j, q.1.snd j'⟫_ℂ)
      = ∑ j' : Fin n, ((∑ k, Q j k * Q j' k : ℝ) : ℂ) * ⟪p.1.snd j, q.1.snd j'⟫_ℂ := by
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    _ = ⟪p.1.snd j, q.1.snd j⟫_ℂ := by
        simp_rw [hQ_orth1 j]
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [Ne.symm hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Orthogonal change of basis induces a linear isometry equivalence
`H1Submodule Ω ≃ₗᵢ[ℂ] Rd.neumannSpace ⟨Ω, hopen⟩` commuting with the `L²(Ω)` embedding. -/
noncomputable def h1EquivNeumannSpace {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) :
    H1Submodule Ω ≃ₗᵢ[ℂ] Rd.neumannSpace (⟨Ω, hopen⟩ : Opens (EuclideanSpace ℝ (Fin n))) :=
  (exists_h1EquivNeumannSpace hopen).choose

@[simp]
lemma neumannEmbedding_h1EquivNeumannSpace {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (p : H1Submodule Ω) :
    Rd.neumannEmbedding (⟨Ω, hopen⟩ : Opens (EuclideanSpace ℝ (Fin n)))
      (h1EquivNeumannSpace hopen p) = h1ToL2 n Ω p :=
  (exists_h1EquivNeumannSpace hopen).choose_spec.1 p

lemma h1Equiv_inner_map_map {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (u w : H1Submodule Ω) :
    ⟪h1EquivNeumannSpace hopen u, h1EquivNeumannSpace hopen w⟫_ℂ = ⟪u, w⟫_ℂ :=
  (exists_h1EquivNeumannSpace hopen).choose_spec.2 u w

/-- Compactness of `h1ToL2 n Ω` is equivalent to compactness of `Rd.neumannEmbedding ⟨Ω, hopen⟩`. -/
theorem isCompactOperator_h1ToL2_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) :
    IsCompactOperator (h1ToL2 n Ω) ↔
      IsCompactOperator (Rd.neumannEmbedding (⟨Ω, hopen⟩ : Opens (EuclideanSpace ℝ (Fin n)))) := by
  let e := h1EquivNeumannSpace hopen
  have hcb_symm : e.symm '' Metric.closedBall (0 : Rd.neumannSpace ⟨Ω, hopen⟩) 1 =
      Metric.closedBall (0 : H1Submodule Ω) 1 := by
    ext p; constructor
    · rintro ⟨w, hw, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hw
    · intro hp; exact ⟨e p, by simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hp, e.symm_apply_apply p⟩
  have hcb : e '' Metric.closedBall (0 : H1Submodule Ω) 1 =
      Metric.closedBall (0 : Rd.neumannSpace ⟨Ω, hopen⟩) 1 := by
    ext w; constructor
    · rintro ⟨p, hp, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hp
    · intro hw; exact ⟨e.symm w, by simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hw, e.apply_symm_apply w⟩
  have h1 := isCompactOperator_iff_isCompact_closure_image_closedBall (h1ToL2 n Ω).toLinearMap (r := 1) zero_lt_one
  have h2 := isCompactOperator_iff_isCompact_closure_image_closedBall
    (Rd.neumannEmbedding (⟨Ω, hopen⟩ : Opens (EuclideanSpace ℝ (Fin n)))).toLinearMap (r := 1) zero_lt_one
  have himg1 : (h1ToL2 n Ω).toLinearMap '' Metric.closedBall 0 1 =
      (Rd.neumannEmbedding ⟨Ω, hopen⟩).toLinearMap '' Metric.closedBall 0 1 := by
    rw [← hcb, ← Set.image_comp]
    congr 1; funext p; exact (neumannEmbedding_h1EquivNeumannSpace hopen p).symm
  exact h1.trans (by rw [himg1]; exact h2.symm)

/-- Every connected nonempty bounded Lipschitz open set satisfies `IsBoundedDomainCompactH1`. -/
theorem isBoundedDomainCompactH1_of_lipschitz {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hL : NeumannHalfOrder.IsBoundedLipschitzOpen n Ω) (hconn : IsConnected Ω) :
    IsBoundedDomainCompactH1 n Ω := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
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
  let dom : Rd.BoundedLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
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
  refine ⟨hopen, hbdd, hconn, (isCompactOperator_h1ToL2_iff hopen).mpr ?_⟩
  exact dom.isCompactOperator_neumannEmbedding

private lemma reindex_hilbertBasis' {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b0 : HilbertBasis ι ℂ H) (enum : ℕ ≃ ι) :
    ∃ bn : HilbertBasis ℕ ℂ H, ∀ n, bn n = b0 (enum n) := by
  have hbn_orth : Orthonormal ℂ (fun n : ℕ => b0 (enum n)) := by
    rw [orthonormal_iff_ite]; intro i j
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
    rw [hrange, Submodule.eq_bot_iff]; intro x hx
    have h0 : ∀ i, ⟪b0 i, x⟫_ℂ = 0 := fun i => hx (b0 i) (Submodule.subset_span ⟨i, rfl⟩)
    exact b0.repr.injective (by
      ext i; rw [b0.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, h0 i])
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hbn_orth hbn_bot, fun n => by
    simp [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

private lemma neumannSpace_inner_smul_left {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    (c : ℂ) (u w : Rd.neumannSpace U) :
    ⟪c • u, w⟫_ℂ = starRingEnd ℂ c * ⟪u, w⟫_ℂ :=
  inner_smul_left u w c

set_option maxHeartbeats 1200000 in
/-- **Existence of a Neumann eigenbasis for any bounded domain with compact embedding `H¹ ↪ L²`.** -/
theorem exists_neumannEigenbasis_of_compact_H1 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedDomainCompactH1 n Ω) :
    Nonempty (NeumannHalfOrder.NeumannEigenbasis Ω) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hopen, hbdd, hconn, hcomp⟩ := hΩ
  have hne : Ω.Nonempty := hconn.nonempty
  let V := EuclideanSpace ℝ (Fin n)
  let U : Opens V := ⟨Ω, hopen⟩
  have hcomp_ne : IsCompactOperator (Rd.neumannEmbedding U) :=
    (isCompactOperator_h1ToL2_iff hopen).mp hcomp
  let cde0 : CompactDenseEmbedding (Rd.neumannSpace U) (Lp ℂ 2 (volume.restrict (U : Set V))) :=
    { toCLM := Rd.neumannEmbedding U
      isCompact := hcomp_ne
      injective := Rd.neumannEmbedding_injective
      denseRange := Rd.denseRange_neumannEmbedding }
  refine (fun (cde : CompactDenseEmbedding (Rd.neumannSpace U) (Lp ℂ 2 (volume.restrict (U : Set V))))
      (hcde : cde.toCLM = Rd.neumannEmbedding U) => ?_) cde0 rfl
  let eig (i : cde.eigenpairIndex) : ℝ := (cde.singularValue i)⁻¹ ^ 2 - 1
  have heig_le_one : ∀ i, cde.singularValue i ≤ 1 := fun i =>
    (cde.singularValue_le_norm i).trans (hcde ▸ Rd.norm_neumannEmbedding_le)
  have heig_nn : ∀ i, 0 ≤ eig i := fun i => by
    have h1 : 1 ≤ (cde.singularValue i)⁻¹ :=
      one_le_inv_iff₀.2 ⟨cde.singularValue_pos i, heig_le_one i⟩
    have h2 : 1 ≤ (cde.singularValue i)⁻¹ ^ 2 := one_le_pow₀ h1
    dsimp [eig]; linarith
  have hone_add : ∀ i, 1 + eig i = (cde.singularValue i)⁻¹ ^ 2 := fun i => by dsimp [eig]; ring
  let efun (i : cde.eigenpairIndex) : Rd.neumannSpace U :=
    (((cde.singularValue i)⁻¹ : ℝ) : ℂ) • cde.singularBasis i
  have hemb_efun : ∀ i, Rd.neumannEmbedding U (efun i) = cde.spectralScheme.basis i := fun i => by
    have h : cde.toCLM (cde.singularBasis i) =
        (cde.singularValue i : ℂ) • cde.spectralScheme.basis i := cde.apply_singularBasis i
    rw [hcde] at h
    have hinv : (((cde.singularValue i)⁻¹ : ℝ) : ℂ) * (cde.singularValue i : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (cde.singularValue_pos i).ne', Complex.ofReal_one]
    calc Rd.neumannEmbedding U (efun i)
        = (((cde.singularValue i)⁻¹ : ℝ) : ℂ) • Rd.neumannEmbedding U (cde.singularBasis i) :=
          map_smul _ _ _
      _ = (((cde.singularValue i)⁻¹ : ℝ) : ℂ) • ((cde.singularValue i : ℂ) • cde.spectralScheme.basis i) :=
          congrArg _ h
      _ = ((((cde.singularValue i)⁻¹ : ℝ) : ℂ) * (cde.singularValue i : ℂ)) • cde.spectralScheme.basis i :=
          smul_smul _ _ _
      _ = (1 : ℂ) • cde.spectralScheme.basis i := congrArg (· • _) hinv
      _ = cde.spectralScheme.basis i := one_smul ℂ _
  have hweak_efun : ∀ i (w : Rd.neumannSpace U),
      ∑ k, ⟪(efun i : Rd.ValueGradientL2 U).snd k, (w : Rd.ValueGradientL2 U).snd k⟫_ℂ =
        (eig i : ℂ) * ⟪(efun i : Rd.ValueGradientL2 U).fst, (w : Rd.ValueGradientL2 U).fst⟫_ℂ := by
    intro i w
    let c : ℂ := ((cde.singularValue i)⁻¹ : ℝ)
    have hsm1 : ⟪efun i, w⟫_ℂ = c * ⟪cde.singularBasis i, w⟫_ℂ := by
      have h := neumannSpace_inner_smul_left c (cde.singularBasis i) w
      simpa only [efun, c, Complex.conj_ofReal] using h
    have hsm2 : ⟪Rd.neumannEmbedding U (efun i), Rd.neumannEmbedding U w⟫_ℂ =
        c * ⟪Rd.neumannEmbedding U (cde.singularBasis i), Rd.neumannEmbedding U w⟫_ℂ := by
      have hmap : Rd.neumannEmbedding U (efun i) =
          c • Rd.neumannEmbedding U (cde.singularBasis i) :=
        (Rd.neumannEmbedding U).map_smul c (cde.singularBasis i)
      refine (congrArg (fun x => ⟪x, Rd.neumannEmbedding U w⟫_ℂ) hmap).trans ?_
      have h : ⟪c • Rd.neumannEmbedding U (cde.singularBasis i), Rd.neumannEmbedding U w⟫_ℂ =
          starRingEnd ℂ c * ⟪Rd.neumannEmbedding U (cde.singularBasis i), Rd.neumannEmbedding U w⟫_ℂ :=
        inner_smul_left _ _ _
      exact h.trans (by simp [c])
    have hin : ⟪cde.singularBasis i, w⟫_ℂ =
        (((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) *
          ⟪cde.toCLM (cde.singularBasis i), cde.toCLM w⟫_ℂ :=
      cde.inner_singularBasis i w
    have hin' : ⟪cde.singularBasis i, w⟫_ℂ =
        (((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) *
          ⟪Rd.neumannEmbedding U (cde.singularBasis i), Rd.neumannEmbedding U w⟫_ℂ := by
      simpa only [hcde] using hin
    have hφ : ⟪efun i, w⟫_ℂ =
        (((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) *
          ⟪Rd.neumannEmbedding U (efun i), Rd.neumannEmbedding U w⟫_ℂ :=
      calc ⟪efun i, w⟫_ℂ
          = c * ⟪cde.singularBasis i, w⟫_ℂ := hsm1
        _ = c * ((((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) *
              ⟪Rd.neumannEmbedding U (cde.singularBasis i), Rd.neumannEmbedding U w⟫_ℂ) :=
            congrArg (c * ·) hin'
        _ = (((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) *
              (c * ⟪Rd.neumannEmbedding U (cde.singularBasis i), Rd.neumannEmbedding U w⟫_ℂ) :=
            by ring
        _ = (((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) *
              ⟪Rd.neumannEmbedding U (efun i), Rd.neumannEmbedding U w⟫_ℂ :=
            congrArg ((((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) * ·) hsm2.symm
    have hLHS : ⟪efun i, w⟫_ℂ =
        ⟪(efun i : Rd.ValueGradientL2 U).fst, (w : Rd.ValueGradientL2 U).fst⟫_ℂ +
          ∑ k, ⟪(efun i : Rd.ValueGradientL2 U).snd k, (w : Rd.ValueGradientL2 U).snd k⟫_ℂ :=
      neumannSpace_inner_eq (efun i) w
    have hφ' := hLHS.symm.trans hφ
    change _ + _ = (((cde.singularValue i)⁻¹ ^ 2 : ℝ) : ℂ) *
      ⟪(efun i : Rd.ValueGradientL2 U).fst, (w : Rd.ValueGradientL2 U).fst⟫_ℂ at hφ'
    dsimp [eig]; push_cast at hφ' ⊢; linear_combination hφ'
  -- The constant function `1` lies in `Rd.neumannSpace U` and gives eigenvalue `0`.
  have : IsFiniteMeasure (volume.restrict (U : Set V)) := ⟨by simp [U, hbdd.measure_lt_top]⟩
  let constN : Rd.neumannSpace U :=
    ⟨WithLp.toLp 2 (Lp.const 2 (volume.restrict (U : Set V)) (1 : ℂ), 0), fun i =>
      (Rd.hasWeakLineDeriv_const U (Rd.gridBasis V i) 1).congr_ae
        (Lp.coeFn_const ..).symm (Lp.coeFn_zero ..).symm⟩
  have hconst_ne : constN ≠ 0 := fun h => by
    have hμ : volume.restrict (U : Set V) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (hopen.measure_pos volume hne).ne'
    have : (ae (volume.restrict (U : Set V))).NeBot := ae_neBot.2 hμ
    have hc := Lp.coeFn_const 2 (volume.restrict (U : Set V)) (1 : ℂ)
    have h0 : Lp.const 2 (volume.restrict (U : Set V)) (1 : ℂ) = 0 := by
      have := congrArg (Rd.neumannEmbedding U) h
      rwa [map_zero] at this
    rw [h0] at hc
    obtain ⟨x, hx1, hx2⟩ :=
      (hc.and (Lp.coeFn_zero ℂ 2 (volume.restrict (U : Set V)))).exists
    exact one_ne_zero (hx1.symm.trans hx2)
  have hconst_inner : ∀ w : Rd.neumannSpace U,
      ⟪constN, w⟫_ℂ = ⟪cde.toCLM constN, cde.toCLM w⟫_ℂ := fun w => by
    have h0 : ∀ i, (constN : Rd.ValueGradientL2 U).snd i = 0 := fun _ => rfl
    have hL : ⟪constN, w⟫_ℂ =
        ⟪(constN : Rd.ValueGradientL2 U).fst, (w : Rd.ValueGradientL2 U).fst⟫_ℂ +
          ∑ k, ⟪(constN : Rd.ValueGradientL2 U).snd k, (w : Rd.ValueGradientL2 U).snd k⟫_ℂ :=
      neumannSpace_inner_eq constN w
    have h1 : ⟪constN, w⟫_ℂ =
        ⟪(constN : Rd.ValueGradientL2 U).fst, (w : Rd.ValueGradientL2 U).fst⟫_ℂ := by
      rw [hL]; simp only [h0, inner_zero_left, Finset.sum_const_zero, add_zero]
    have h2 : cde.toCLM constN = (constN : Rd.ValueGradientL2 U).fst :=
      (congrArg (fun f => f constN) hcde).trans (Rd.neumannEmbedding_apply constN)
    have h3 : cde.toCLM w = (w : Rd.ValueGradientL2 U).fst :=
      (congrArg (fun f => f w) hcde).trans (Rd.neumannEmbedding_apply w)
    exact h1.trans (by rw [h2, h3])
  obtain ⟨i0, hi0_sv⟩ := cde.exists_singularValue_eq_one hconst_ne hconst_inner
  have hi0 : eig i0 = 0 := by dsimp [eig]; rw [hi0_sv]; norm_num
  -- `cde.eigenpairIndex` is infinite since `L²(Ω)` is infinite-dimensional.
  have : Infinite cde.eigenpairIndex := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Fintype cde.eigenpairIndex := Fintype.ofFinite _
    let lpEquiv : lp (fun _ : cde.eigenpairIndex => ℂ) 2 ≃ₗ[ℂ] (cde.eigenpairIndex → ℂ) :=
      { toFun := fun x i => x i
        invFun := fun f => ⟨f, Memℓp.all f⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfd : FiniteDimensional ℂ (NeumannHalfOrder.L2 Ω) :=
      Module.Finite.equiv (cde.spectralScheme.basis.repr.toLinearEquiv.trans lpEquiv).symm
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x0 hx0
    let e0 : V := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro i _ hi
          simp only [e0, PiLp.single_apply, hi, ite_false, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    let c (m : ℕ) : V := x0 + ((r / 2) * (2 : ℝ)⁻¹ ^ m) • e0
    let ρ (m : ℕ) : ℝ := (r / 8) * (2 : ℝ)⁻¹ ^ m
    let B (m : ℕ) : Set V := Metric.ball (c m) (ρ m)
    have hρ_pos : ∀ m, 0 < ρ m := fun m => by positivity
    have hB_sub : ∀ m, B m ⊆ Ω := fun m y hy => by
      apply hball; rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have hpow : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hcn : ‖c m - x0‖ = (r / 2) * (2 : ℝ)⁻¹ ^ m := by
        simp [c, norm_smul, he0_norm, abs_of_pos hr]
      calc ‖y - x0‖ ≤ ‖y - c m‖ + ‖c m - x0‖ := norm_sub_le_norm_sub_add_norm_sub y (c m) x0
        _ < ρ m + (r / 2) * (2 : ℝ)⁻¹ ^ m := by linarith
        _ = (5 * r / 8) * (2 : ℝ)⁻¹ ^ m := by dsimp [ρ]; ring
        _ ≤ 5 * r / 8 := mul_le_of_le_one_right (by positivity) hpow
        _ < r := by linarith
    have hB_disj : ∀ m k, m < k → Disjoint (B m) (B k) := fun m k hmk => by
      rw [Set.disjoint_left]; intro y hm hk
      rw [Metric.mem_ball, dist_eq_norm] at hm hk
      have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk
      have hsub : c m - c k = ((r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ k)) • e0 := by
        simp [c, sub_smul, mul_sub]
      have hpos : 0 < (r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ k) := by
        have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (by norm_num) hmk
        nlinarith
      have hdist : ‖c m - c k‖ = (r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ k) := by
        rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
      have htri : ‖c m - c k‖ ≤ ‖c m - y‖ + ‖y - c k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (c m) y] at htri
      have hhalf : (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ m / 2 := by rw [pow_succ]; ring
      have hpm : 0 < (2 : ℝ)⁻¹ ^ m := by positivity
      have : ρ m + ρ k < (r / 2) * ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ k) := by
        dsimp [ρ]; nlinarith [hr, hpm, hpow_le, hhalf]
      linarith
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
    let f : ℕ → NeumannHalfOrder.L2 Ω := fun m =>
      ((memLp_const (μ := volume.restrict Ω) (p := 2) (1 : ℂ)).indicator
        Metric.isOpen_ball.measurableSet.nullMeasurableSet).toLp ((B m).indicator fun _ => (1 : ℂ))
    have hf_ae : ∀ m, (f m : V → ℂ) =ᵐ[volume.restrict Ω] (B m).indicator (fun _ => (1 : ℂ)) :=
      fun m => MemLp.coeFn_toLp _
    have hf_ne : ∀ m, f m ≠ 0 := fun m h0 => by
      have hsq : ‖f m‖ ^ 2 = (volume (B m)).toReal := by
        have h := congrArg Complex.re (L2.inner_def (f m) (f m))
        have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner (f m) (f m))
        simp only [Complex.reCLM_apply] at hcomm
        have hre : (inner ℂ (f m) (f m)).re = ‖f m‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hre, ← hcomm] at h; rw [h]
        have hae : (fun x => (inner ℂ (f m x) (f m x)).re) =ᵐ[volume.restrict Ω]
            (B m).indicator (fun _ => (1 : ℝ)) := by
          filter_upwards [hf_ae m] with x hx
          rw [hx]; by_cases hxB : x ∈ B m <;> simp [Set.indicator, hxB]
        rw [integral_congr_ae hae, setIntegral_indicator Metric.isOpen_ball.measurableSet,
          Set.inter_eq_self_of_subset_right (hB_sub m)]
        simp [Measure.real_def]
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      have hpos : 0 < (volume (B m)).toReal :=
        ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨c m, Metric.mem_ball_self (hρ_pos m)⟩).ne'
          Metric.isBounded_ball.measure_lt_top.ne
      linarith
    have hf_orth : ∀ m k, m ≠ k → ⟪f m, f k⟫_ℂ = 0 := fun m k hmk => by
      rw [L2.inner_def]
      calc ∫ x in Ω, inner ℂ (f m x) (f k x)
          = ∫ _ in Ω, (0 : ℂ) := by
            refine integral_congr_ae ?_
            filter_upwards [hf_ae m, hf_ae k] with x hm hk
            rw [hm, hk]
            have hdisj : Disjoint (B m) (B k) :=
              (lt_or_gt_of_ne hmk).elim (hB_disj m k) fun h => (hB_disj k m h).symm
            by_cases hxm : x ∈ B m
            · have hxk : x ∉ B k := Set.disjoint_left.mp hdisj hxm
              simp [Set.indicator, hxm, hxk]
            · simp [Set.indicator, hxm]
        _ = 0 := integral_zero _ _
    have hli : LinearIndependent ℂ f := by
      refine linearIndependent_iff'.mpr fun s g hsum i hi => ?_
      have := congrArg (fun w => ⟪f i, w⟫_ℂ) hsum
      simp only [inner_zero_right, inner_sum, inner_smul_right] at this
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [hf_orth i j hji.symm, mul_zero])
        (fun hnot => absurd hi hnot)] at this
      rcases mul_eq_zero.mp this with hg | hff
      · exact hg
      · rw [inner_self_eq_zero] at hff; exact absurd hff (hf_ne i)
    have hle : Module.finrank ℂ (NeumannHalfOrder.L2 Ω) + 1 ≤
        Module.finrank ℂ (NeumannHalfOrder.L2 Ω) := by
      have h := LinearIndependent.fintype_card_le_finrank
        (hli.comp (fun k : Fin (Module.finrank ℂ (NeumannHalfOrder.L2 Ω) + 1) => k.val)
          Fin.val_injective)
      simp at h
    omega
  have hsub_fin : ∀ t : ℝ, {i : cde.eigenpairIndex | eig i < t}.Finite := by
    intro t
    have hpos : 0 < max t 0 + 1 := by positivity
    let ε := (Real.sqrt (max t 0 + 1))⁻¹
    have hε : 0 < ε := by positivity
    refine (cde.finite_setOf_le_singularValue hε).subset fun i hi => ?_
    change ε ≤ cde.singularValue i
    have h1 : 1 + eig i ≤ max t 0 + 1 := by
      have hi' : eig i < t := hi
      linarith [hi'.le, le_max_left t 0]
    have hsq : (cde.singularValue i)⁻¹ ^ 2 ≤ max t 0 + 1 := by rwa [← hone_add i]
    have hinv_le : (cde.singularValue i)⁻¹ ≤ Real.sqrt (max t 0 + 1) :=
      (Real.le_sqrt (inv_nonneg.mpr (cde.singularValue_pos i).le) hpos.le).mpr hsq
    exact (inv_le_comm₀ (Real.sqrt_pos.mpr hpos) (cde.singularValue_pos i)).mpr hinv_le
  obtain ⟨enum, henum_mono⟩ := NeumannHalfOrder.exists_monotone_equiv_nat eig heig_nn hsub_fin
  have heig_zero : eig (enum 0) = 0 := by
    have hle : eig (enum 0) ≤ eig i0 := by
      have h : (eig ∘ enum) 0 ≤ (eig ∘ enum) (enum.symm i0) :=
        henum_mono (Nat.zero_le (enum.symm i0))
      simpa only [Function.comp_apply, enum.apply_symm_apply] using h
    exact le_antisymm (hle.trans_eq hi0) (heig_nn _)
  obtain ⟨bn, hbn_apply⟩ := reindex_hilbertBasis' cde.spectralScheme.basis enum
  let eH1 := h1EquivNeumannSpace hopen
  have hemb_eH1 : ∀ p : H1Submodule Ω, ((eH1 p : Rd.neumannSpace U) : Rd.ValueGradientL2 U).fst = p.1.fst :=
    fun p => (Rd.neumannEmbedding_apply (eH1 p)).symm.trans (neumannEmbedding_h1EquivNeumannSpace hopen p)
  exact ⟨{
    basis := bn
    eig := fun j => eig (enum j)
    eig_nonneg := fun j => heig_nn (enum j)
    eig_zero := heig_zero
    eig_mono := henum_mono
    grad := fun j => (eH1.symm (efun (enum j))).1.snd
    isWeakGrad := fun j => by
      have hval : bn j = (eH1.symm (efun (enum j))).1.fst := by
        have h1 : bn j = cde.spectralScheme.basis (enum j) := hbn_apply j
        have h2 : Rd.neumannEmbedding U (efun (enum j)) = cde.spectralScheme.basis (enum j) :=
          hemb_efun (enum j)
        have h3 : ((eH1 (eH1.symm (efun (enum j))) : Rd.neumannSpace U) : Rd.ValueGradientL2 U).fst =
            (eH1.symm (efun (enum j))).1.fst := hemb_eH1 _
        have h4 : eH1 (eH1.symm (efun (enum j))) = efun (enum j) := eH1.apply_symm_apply _
        exact h1.trans (h2.symm.trans ((Rd.neumannEmbedding_apply _).trans (by
          rw [h4] at h3; exact h3)))
      exact hval.symm ▸ (eH1.symm (efun (enum j))).2
    weak_eq := fun j v hv hvg => by
      let pv : H1Submodule Ω := ⟨WithLp.toLp 2 (v, WithLp.toLp 2 hv), hvg⟩
      let u0 : H1Submodule Ω := eH1.symm (efun (enum j))
      let w : Rd.neumannSpace U := eH1 pv
      have hsum_eq : ∑ m : Fin n, ⟪u0.1.snd m, hv m⟫_ℂ =
          ∑ k, ⟪(efun (enum j) : Rd.ValueGradientL2 U).snd k, (w : Rd.ValueGradientL2 U).snd k⟫_ℂ := by
        have hi0 : ⟪eH1 u0, eH1 pv⟫_ℂ = ⟪u0, pv⟫_ℂ := h1Equiv_inner_map_map hopen u0 pv
        have h4 : eH1 u0 = efun (enum j) := eH1.apply_symm_apply _
        have hi : ⟪efun (enum j), w⟫_ℂ = ⟪u0, pv⟫_ℂ :=
          (congrArg (fun x => ⟪x, w⟫_ℂ) h4.symm).trans hi0
        have hL : ⟪efun (enum j), w⟫_ℂ =
            ⟪(efun (enum j) : Rd.ValueGradientL2 U).fst, (w : Rd.ValueGradientL2 U).fst⟫_ℂ +
              ∑ k, ⟪(efun (enum j) : Rd.ValueGradientL2 U).snd k, (w : Rd.ValueGradientL2 U).snd k⟫_ℂ :=
          neumannSpace_inner_eq (efun (enum j)) w
        have hpr : ⟪u0, pv⟫_ℂ = ⟪u0.1.fst, v⟫_ℂ + ∑ m : Fin n, ⟪u0.1.snd m, hv m⟫_ℂ :=
          h1Submodule_inner_eq u0 pv
        have hfst : (efun (enum j) : Rd.ValueGradientL2 U).fst = u0.1.fst := by
          have h3 := hemb_eH1 u0
          rwa [h4] at h3
        have hwfst : (w : Rd.ValueGradientL2 U).fst = v := hemb_eH1 pv
        have hcomb : ⟪u0.1.fst, v⟫_ℂ +
            ∑ k, ⟪(efun (enum j) : Rd.ValueGradientL2 U).snd k, (w : Rd.ValueGradientL2 U).snd k⟫_ℂ =
            ⟪u0.1.fst, v⟫_ℂ + ∑ m : Fin n, ⟪u0.1.snd m, hv m⟫_ℂ :=
          (congrArg (· + _) (by rw [hfst, hwfst])).symm.trans (hL.symm.trans (hi.trans hpr))
        exact (add_left_cancel hcomb).symm
      have hval : bn j = (efun (enum j) : Rd.ValueGradientL2 U).fst :=
        (hbn_apply j).trans ((hemb_efun (enum j)).symm.trans (Rd.neumannEmbedding_apply _))
      exact hsum_eq.trans ((hweak_efun (enum j) w).trans (by
        congr 1; exact congrArg₂ (inner ℂ) hval.symm (hemb_eH1 pv)))
    finite_sublevel := fun t => (hsub_fin t).preimage enum.injective.injOn
  }⟩

end PolyaCylinders
