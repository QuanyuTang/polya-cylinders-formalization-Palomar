module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Spectral theorem for injective compact self-adjoint operators on real Hilbert spaces

This module proves `exists_hilbertBasis_compact_selfAdjoint`:
for any injective compact self-adjoint bounded operator `T : H →L[ℝ] H` on a real Hilbert
space `H`, there exists an orthonormal basis (`HilbertBasis`) of `H` consisting of eigenvectors
of `T` with nonzero eigenvalues. Moreover:
* if `∀ x, 0 ≤ ⟪x, T x⟫_ℝ`, every eigenvalue is strictly positive;
* for every `ε > 0`, only finitely many basis vectors have `|μ i| ≥ ε`;
* if `¬ FiniteDimensional ℝ H`, the index type is infinite.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Real BigOperators

namespace DirichletHalfOrder

/-- Any injective compact self-adjoint bounded linear operator on a real Hilbert space admits
an orthonormal basis of eigenvectors with nonzero eigenvalues. -/
theorem exists_hilbertBasis_compact_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hcomp : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    (hinj : Function.Injective T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ),
      (∀ i, μ i ≠ 0) ∧
      (∀ i, T (b i) = μ i • b i) ∧
      (∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ |μ i|}.Finite) := by
  let nz := {r : ℝ // r ≠ 0}
  let E : nz → Submodule ℝ H := fun r => Module.End.eigenspace T.toLinearMap r.1
  have hbasis_fin : ∀ r : nz, ∃ (d : ℕ) (b : OrthonormalBasis (Fin d) ℝ (E r)), True := fun r => by
    have : FiniteDimensional ℝ (E r) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hcomp r.1 r.2
    exact ⟨Module.finrank ℝ (E r), stdOrthonormalBasis ℝ (E r), trivial⟩
  choose dim bE _ using hbasis_fin
  let ι := Σ r : nz, Fin (dim r)
  let v : ι → H := fun p => ((bE p.1 p.2 : E p.1) : H)
  have hv_eig : ∀ p : ι, T (v p) = p.1.1 • v p := fun p => by
    have hmem : v p ∈ Module.End.eigenspace T.toLinearMap p.1.1 := (bE p.1 p.2).2
    exact Module.End.mem_eigenspace_iff.mp hmem
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro p q
    by_cases hr : p.1 = q.1
    · cases p with | mk r₁ i₁ =>
      cases q with | mk r₂ i₂ =>
      dsimp only at hr; subst hr
      have h := orthonormal_iff_ite.mp (bE r₁).orthonormal i₁ i₂
      change ⟪((bE r₁) i₁ : H), ((bE r₁) i₂ : H)⟫_ℝ = _
      have h' : ⟪(bE r₁) i₁, (bE r₁) i₂⟫_ℝ = if (⟨r₁, i₁⟩ : ι) = ⟨r₁, i₂⟩ then 1 else 0 := by
        convert h using 2; simp
      exact h'
    · have hne : p ≠ q := fun h => hr (congrArg Sigma.fst h)
      rw [ite_eq_right hne]
      have h1 : p.1.1 * ⟪v p, v q⟫_ℝ = ⟪T (v p), v q⟫_ℝ := by
        rw [hv_eig p, inner_smul_left, RCLike.conj_to_real]
      have h2 : q.1.1 * ⟪v p, v q⟫_ℝ = ⟪v p, T (v q)⟫_ℝ := by
        rw [hv_eig q, inner_smul_right]
      have h3 : ⟪T (v p), v q⟫_ℝ = ⟪v p, T (v q)⟫_ℝ := hsym (v p) (v q)
      have h4 : (p.1.1 - q.1.1) * ⟪v p, v q⟫_ℝ = 0 := by linarith
      have hsub_ne : p.1.1 - q.1.1 ≠ 0 := sub_ne_zero.mpr (fun heq => hr (Subtype.ext heq))
      exact (mul_eq_zero.mp h4).resolve_left hsub_ne
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    have hsup_bot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsym
    rw [eq_bot_iff]
    intro w hw
    have hw_sup : w ∈ (⨆ r : ℝ, Module.End.eigenspace T.toLinearMap r)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.iSup_induction (p := fun r => Module.End.eigenspace T.toLinearMap r)
        (motive := fun y => ⟪y, w⟫_ℝ = 0) hy ?_ ?_ ?_
      · intro r x hx
        by_cases hr : r = 0
        · subst hr
          have hx0 : T x = 0 := by simpa using Module.End.mem_eigenspace_iff.mp hx
          have : x = 0 := hinj (hx0.trans T.map_zero.symm)
          simp [this]
        · let rn : nz := ⟨r, hr⟩
          have hx_span : (⟨x, hx⟩ : E rn) =
              ∑ i : Fin (dim rn), ⟪bE rn i, (⟨x, hx⟩ : E rn)⟫_ℝ • bE rn i :=
            ((bE rn).sum_repr' ⟨x, hx⟩).symm
          have hx_eq : x = ∑ i : Fin (dim rn), ⟪bE rn i, (⟨x, hx⟩ : E rn)⟫_ℝ • v ⟨rn, i⟩ := by
            have := congrArg Subtype.val hx_span
            simpa [v] using this
          rw [hx_eq, sum_inner]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [inner_smul_left, RCLike.conj_to_real]
          have h0 : ⟪v ⟨rn, i⟩, w⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal _ _).mp hw (v ⟨rn, i⟩)
              (Submodule.subset_span ⟨⟨rn, i⟩, rfl⟩)
          rw [h0, mul_zero]
      · simp
      · intro x y hx hy; rw [inner_add_left, hx, hy, add_zero]
    rw [hsup_bot] at hw_sup
    exact hw_sup
  let b : HilbertBasis ι ℝ H := HilbertBasis.mkOfOrthogonalEqBot hv_orth hbot
  have hb_apply : ∀ p : ι, b p = v p := fun p => by
    simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot]
  refine ⟨ι, b, fun p => p.1.1, fun p => p.1.2, fun p => by rw [hb_apply]; exact hv_eig p, ?_⟩
  intro ε hε
  by_contra hinf
  have hInf : {p : ι | ε ≤ |p.1.1|}.Infinite := Set.not_finite.mp hinf
  let emb : ℕ ↪ {p : ι | ε ≤ |p.1.1|} := Set.Infinite.natEmbedding _ hInf
  let seq : ℕ → H := fun n => v (emb n).1
  have hseq_ball : ∀ n, seq n ∈ Metric.closedBall (0 : H) 1 := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hv_orth.1 (emb n).1).le
  obtain ⟨K, hK_comp, hK_nhds⟩ := hcomp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hK_nhds
  have hK_sub : ∀ n, T ((r / 2) • seq n) ∈ K := fun n =>
    hr_sub (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), hv_orth.1 (emb n).1, mul_one]; linarith)
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hK_sub
  have hdist : ∀ m n, m ≠ n → (r / 2) * (√2 * ε) ≤
      dist (T ((r / 2) • seq m)) (T ((r / 2) • seq n)) := fun m n hmn => by
    rw [map_smul, map_smul, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r / 2), ← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hne : (emb m).1 ≠ (emb n).1 := fun h => hmn (emb.injective (Subtype.ext h))
    have horth : ⟪v (emb m).1, v (emb n).1⟫_ℝ = 0 := by
      have h := orthonormal_iff_ite.mp hv_orth (emb m).1 (emb n).1
      simpa [hne] using h
    have hsq : dist (T (seq m)) (T (seq n)) ^ 2 = (emb m).1.1.1 ^ 2 + (emb n).1.1.1 ^ 2 := by
      rw [dist_eq_norm, show T (seq m) = (emb m).1.1.1 • v (emb m).1 from hv_eig _,
        show T (seq n) = (emb n).1.1.1 • v (emb n).1 from hv_eig _,
        norm_sub_sq_real, norm_smul, norm_smul, hv_orth.1, hv_orth.1,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, horth]
      ring
    have hm : ε ^ 2 ≤ (emb m).1.1.1 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hε.le (emb m).2 2
    have hn : ε ^ 2 ≤ (emb n).1.1.1 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hε.le (emb n).2 2
    have h2 : (√2 * ε) ^ 2 ≤ dist (T (seq m)) (T (seq n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq]; linarith
    nlinarith [dist_nonneg (x := T (seq m)) (y := T (seq n)), Real.sqrt_nonneg 2]
  have hcauchy : CauchySeq (fun n => T ((r / 2) • seq (φ n))) := hφ_tend.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ((r / 2) * (√2 * ε)) (by positivity)
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge := hdist (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N)).ne
  linarith

/-- If `T` is also nonnegative (`⟪x, T x⟫ ≥ 0`), all nonzero eigenvalues are strictly positive. -/
theorem eigenvalue_pos_of_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hnn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ)
    {v : H} {μ : ℝ} (hv : ‖v‖ = 1) (hμ : μ ≠ 0) (heig : T v = μ • v) :
    0 < μ := by
  have h := hnn v
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at h
  exact lt_of_le_of_ne h hμ.symm

end DirichletHalfOrder