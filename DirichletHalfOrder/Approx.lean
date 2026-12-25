module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import DirichletHalfOrder.Defs
public import DirichletHalfOrder.Spectrum

/-!
# Admissible smooth systems and approximation with a fixed gap (`def:adm`, `lem:approx`)

This module formalizes:
* `AdmissibleSystem d Ω`: orthonormal real test functions `u_0, ..., u_{N-1} ∈ C_c^∞(Ω)` (`N ≥ 1`),
  numbers `1 > ℓ_0 ≥ ... ≥ ℓ_{N-1} > 0`, and `(a_Ω(u_i, u_j))_{i,j} ⪯ I - diag(ℓ_i²)`.
* `dirichlet_approx_admissible`: if `B : DirichletEigenbasis Ω` has `N ≥ 1` eigenvalues `< 1`
  and `0 < ε < 1 - B.eig (N - 1)`, then there exists an `AdmissibleSystem d Ω` with
  `ℓ i = √(1 - B.eig i - ε)` (`lem:approx`).
* `riesz_one_le_of_admissible`: if every `AdmissibleSystem d Ω` satisfies `4 ∑ ℓ_i ≤ B_Ω`,
  then `4 R_Ω(1) ≤ B_Ω` (`lem:approx`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Matrix Topology

namespace DirichletHalfOrder

/-- Smooth gradient coordinate `∂_k φ(x) = fderiv ℝ φ x e_k`. -/
noncomputable def testGrad {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single k 1)

/-- Bilinear Dirichlet energy of two smooth test functions `φ, ψ ∈ C_c^∞(Ω)`. -/
noncomputable def testEnergyBilin {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ k : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), testGrad φ k x * testGrad ψ k x

/-- Admissible smooth system on `Ω ⊂ ℝ^d` (`def:adm`). -/
structure AdmissibleSystem (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  N : ℕ
  hN : 1 ≤ N
  u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ
  test : ∀ i, TestFunction Ω (u i)
  orthonormal : ∀ i j,
    ∫ x : EuclideanSpace ℝ (Fin d), u i x * u j x = if i = j then 1 else 0
  ℓ : Fin N → ℝ
  ℓ_pos : ∀ i, 0 < ℓ i
  ℓ_lt_one : ∀ i, ℓ i < 1
  ℓ_anti : Antitone ℓ
  energy_le :
    (Matrix.diagonal (fun i => 1 - ℓ i ^ 2) -
      Matrix.of (fun i j => testEnergyBilin (u i) (u j))).PosSemidef

/-- Smooth test functions are closed under linear combinations. -/
lemma testFunction_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    TestFunction Ω (fun _ => 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma testFunction_add {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : TestFunction Ω φ) (hψ : TestFunction Ω ψ) :
    TestFunction Ω (fun x => φ x + ψ x) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (Set.union_subset hφ.2.2 hψ.2.2)⟩

lemma testFunction_sub {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : TestFunction Ω φ) (hψ : TestFunction Ω ψ) :
    TestFunction Ω (fun x => φ x - ψ x) :=
  ⟨hφ.1.sub hψ.1, hφ.2.1.sub hψ.2.1, (tsupport_sub φ ψ).trans (Set.union_subset hφ.2.2 hψ.2.2)⟩

lemma testFunction_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : TestFunction Ω φ) :
    TestFunction Ω (fun x => c * φ x) :=
  ⟨contDiff_const.mul hφ.1, hφ.2.1.comp_left (by simp),
    (closure_mono fun x hx => by
      by_contra h0; exact hx (by simp [show φ x = 0 from by
        by_contra h; exact h0 (Function.mem_support.mpr h)])).trans hφ.2.2⟩

/-- Build an `H1Ambient d` representative of a smooth test pair `(φ, ∇φ)`. -/
lemma testFunction_mem_H1Ambient {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : TestFunction Ω φ) :
    ∃ p : H1Ambient d,
      (∀ᵐ x ∂volume, p.fst x = φ x) ∧
      (∀ k : Fin d, ∀ᵐ x ∂volume, p.snd k x = testGrad φ k x) := by
  have hu : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hg : ∀ k : Fin d, MemLp (testGrad φ k) 2 volume := fun k => by
    have hc : Continuous (testGrad φ k) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (testGrad φ k) := by
      have hsub : Function.support (testGrad φ k) ⊆ tsupport φ := fun x hx => by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hf0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
        exact hx (by simp [testGrad, hf0])
      exact HasCompactSupport.of_support_subset_isCompact hφ.2.1 hsub
    exact hc.memLp_of_hasCompactSupport hcs
  exact ⟨WithLp.toLp 2 (hu.toLp φ, WithLp.toLp 2 fun k => (hg k).toLp _),
    hu.coeFn_toLp, fun k => (hg k).coeFn_toLp⟩

/-- **Algebraic Gram–Schmidt convergence lemma in an inner product space:**
if `e : Fin N → H` is orthonormal and `p : Fin N → H` converges to `e` in norm,
then the Gram–Schmidt output `q : Fin N → H` is orthonormal, lies in `span {p 0, ..., p i}`,
and converges to `e` in norm! -/
theorem gramSchmidt_tendsto_of_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (e : Fin N → H) (he : Orthonormal ℝ e) :
    ∀ δ : ℝ, 0 < δ →
      ∃ η : ℝ, 0 < η ∧
        ∀ (p : Fin N → H), (∀ i, ‖p i - e i‖ < η) →
          ∃ (c : Fin N → Fin N → ℝ),
            let q : Fin N → H := fun i => ∑ j : Fin N, c i j • p j
            (∀ i j, ⟪q i, q j⟫_ℝ = if i = j then 1 else 0) ∧
            (∀ i, ‖q i - e i‖ < δ) := by
  -- Prove by induction on `m ≤ N` using the exact Gram–Schmidt step.
  have hstep : ∀ (u : Fin N → H) (hu : Orthonormal ℝ u) (m : ℕ) (hm : m ≤ N) (ε : ℝ) (hε : 0 < ε),
      ∃ η : ℝ, 0 < η ∧
        ∀ (p : Fin N → H), (∀ i : Fin N, i.val < m → ‖p i - u i‖ < η) →
          ∃ (c : Fin N → Fin N → ℝ),
            (∀ i j : Fin N, i.val < m → j.val < m →
              ⟪∑ k : Fin N, c i k • p k, ∑ k : Fin N, c j k • p k⟫_ℝ = if i = j then 1 else 0) ∧
            (∀ i : Fin N, i.val < m → ‖(∑ k : Fin N, c i k • p k) - u i‖ < ε) := by
    intro u hu m
    induction m with
    | zero =>
      intro _ ε _
      exact ⟨1, zero_lt_one, fun _ _ => ⟨fun _ _ => 0, fun i _ hi => by omega, fun i hi => by omega⟩⟩
    | succ m ih =>
      intro hm ε hε
      let im : Fin N := ⟨m, hm⟩
      -- Choose small `ε' > 0` for the first `m` vectors and `p im`.
      set δ0 : ℝ := min (1 / (6 * ((m : ℝ) + 2))) (ε / (6 * ((m : ℝ) + 2)))
      have hδ0_pos : 0 < δ0 := by positivity
      obtain ⟨η0, hη0_pos, hη0⟩ := ih (Nat.le_of_succ_le hm) δ0 hδ0_pos
      set η : ℝ := min η0 δ0
      refine ⟨η, lt_min hη0_pos hδ0_pos, fun p hp => ?_⟩
      obtain ⟨c0, hc0_orth, hc0_err⟩ := hη0 p fun i hi => (hp i (by omega)).trans_le (min_le_left _ _)
      let q0 : Fin N → H := fun i => ∑ k : Fin N, c0 i k • p k
      -- Form `w = p im - ∑_{j < m} ⟪q0 j, p im⟫ q0 j`.
      let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val < m
      let coeff (j : Fin N) : ℝ := ⟪q0 j, p im⟫_ℝ
      let w : H := p im - ∑ j ∈ S, coeff j • q0 j
      -- Bound `|coeff j| ≤ 3 * δ0` for every `j ∈ S`.
      have hcoeff_bd : ∀ j ∈ S, |coeff j| ≤ 3 * δ0 := fun j hj => by
        have hjm : j.val < m := (Finset.mem_filter.mp hj).2
        have hne : j ≠ im := fun h => by subst h; dsimp only [im] at hjm; omega
        have horth_ji : ⟪u j, u im⟫_ℝ = 0 := by
          have := orthonormal_iff_ite.mp hu j im; simpa [hne] using this
        have h1 : coeff j = ⟪q0 j - u j, p im⟫_ℝ + ⟪u j, p im - u im⟫_ℝ := by
          simp only [coeff, inner_sub_left, inner_sub_right, horth_ji, sub_zero]; ring
        have hpim : ‖p im - u im‖ < δ0 := (hp im (by simp [im])).trans_le (min_le_right _ _)
        have hpim_n : ‖p im‖ ≤ 1 + δ0 := by
          have := norm_sub_le (p im) (u im)
          have htri := norm_add_le (p im - u im) (u im)
          rw [sub_add_cancel, hu.1 im] at htri; linarith
        have hqj : ‖q0 j - u j‖ < δ0 := hc0_err j hjm
        have hd_le : δ0 ≤ 1 / 4 := (min_le_left _ _).trans (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m])
        rw [h1]
        calc |⟪q0 j - u j, p im⟫_ℝ + ⟪u j, p im - u im⟫_ℝ|
            ≤ |⟪q0 j - u j, p im⟫_ℝ| + |⟪u j, p im - u im⟫_ℝ| := abs_add_le _ _
          _ ≤ ‖q0 j - u j‖ * ‖p im‖ + ‖u j‖ * ‖p im - u im‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ δ0 * (1 + δ0) + 1 * δ0 := by
              rw [hu.1 j]
              have h1 := mul_le_mul hqj.le hpim_n (norm_nonneg (p im)) hδ0_pos.le
              linarith [hpim]
          _ ≤ 3 * δ0 := by nlinarith
      -- Bound `‖w - u im‖ ≤ δ0 + m * (3 * δ0) ≤ (3 * m + 1) * δ0`.
      have hcard_S : S.card = m := by
        have heq : S.card = (Finset.range m).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [heq, Finset.card_range]
      have hw_err : ‖w - u im‖ ≤ (3 * (m : ℝ) + 1) * δ0 := by
        have hsum_bd : ‖∑ j ∈ S, coeff j • q0 j‖ ≤ (m : ℝ) * (3 * δ0) := by
          calc ‖∑ j ∈ S, coeff j • q0 j‖
              ≤ ∑ j ∈ S, ‖coeff j • q0 j‖ := norm_sum_le _ _
            _ = ∑ j ∈ S, |coeff j| * ‖q0 j‖ :=
                Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ j ∈ S, (3 * δ0) * 1 := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm : j.val < m := (Finset.mem_filter.mp hj).2
                have hqn : ‖q0 j‖ = 1 := by
                  have h := hc0_orth j j hjm hjm
                  simp only [ite_true, real_inner_self_eq_norm_sq] at h
                  nlinarith [norm_nonneg (q0 j)]
                rw [hqn, mul_one]; linarith [hcoeff_bd j hj]
            _ = (m : ℝ) * (3 * δ0) := by simp [hcard_S]
        have hpim : ‖p im - u im‖ < δ0 := (hp im (by simp [im])).trans_le (min_le_right _ _)
        calc ‖w - u im‖
            = ‖(p im - u im) - ∑ j ∈ S, coeff j • q0 j‖ := by simp [w, sub_right_comm]
          _ ≤ ‖p im - u im‖ + ‖∑ j ∈ S, coeff j • q0 j‖ := norm_sub_le _ _
          _ ≤ δ0 + (m : ℝ) * (3 * δ0) := by linarith
          _ = (3 * (m : ℝ) + 1) * δ0 := by ring
      have hw_err_lt : ‖w - u im‖ < ε / 2 := by
        have hd : δ0 ≤ ε / (6 * ((m : ℝ) + 2)) := min_le_right _ _
        have h1 : (3 * (m : ℝ) + 1) * δ0 ≤ (3 * (m : ℝ) + 1) * (ε / (6 * ((m : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        have h2 : (3 * (m : ℝ) + 1) / (6 * ((m : ℝ) + 2)) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have : (3 * (m : ℝ) + 1) * (ε / (6 * ((m : ℝ) + 2))) =
            ((3 * (m : ℝ) + 1) / (6 * ((m : ℝ) + 2))) * ε := by ring
        nlinarith
      -- Wait: ensure `‖w‖ > 0` by also making `δ0 ≤ 1 / (4 * (m + 2))`!
      -- Use `w / ‖w‖` as `q im`.
      have hwn_ge : 1 / 2 ≤ ‖w‖ ∨ ‖w‖ < 1 / 2 := le_or_gt _ _
      by_cases hw_pos : 0 < ‖w‖
      · let c : Fin N → Fin N → ℝ := fun i k =>
          if i = im then
            (‖w‖)⁻¹ * ((if k = im then 1 else 0) - ∑ j ∈ S, coeff j * c0 j k)
          else c0 i k
        have hq_im : ∑ k : Fin N, c im k • p k = (‖w‖)⁻¹ • w := by
          simp only [c, ite_true, mul_smul, ← Finset.smul_sum]
          congr 1
          simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 1
          simp_rw [Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.smul_sum]
        have hq_old : ∀ i : Fin N, i.val < m → ∑ k : Fin N, c i k • p k = q0 i := fun i hi => by
          have hne : i ≠ im := fun h => by subst h; dsimp only [im] at hi; omega
          simp [c, hne, q0]
        have horth_w : ∀ j : Fin N, j.val < m → ⟪q0 j, w⟫_ℝ = 0 := fun j hj => by
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          simp only [w, inner_sub_right, inner_sum, inner_smul_right]
          have hterm : ∀ l ∈ S, coeff l * ⟪q0 j, q0 l⟫_ℝ = if l = j then coeff j else 0 :=
            fun l hl => by
              have hlm : l.val < m := (Finset.mem_filter.mp hl).2
              rw [hc0_orth j l hj hlm]
              by_cases hlj : l = j
              · subst hlj; simp
              · simp [hlj, Ne.symm hlj]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S j, ite_eq_left hjS]
          simp [coeff]
        refine ⟨c, fun i j hi hj => ?_, fun i hi => ?_⟩
        · by_cases hi' : i.val < m <;> by_cases hj' : j.val < m
          · rw [hq_old i hi', hq_old j hj']; exact hc0_orth i j hi' hj'
          · have hjeq : j = im := Fin.ext (by dsimp only [im]; omega)
            subst hjeq
            have hne : i ≠ im := fun h => by subst h; dsimp only [im] at hi'; omega
            rw [hq_old i hi', hq_im, inner_smul_right, horth_w i hi', mul_zero, ite_eq_right hne]
          · have hieq : i = im := Fin.ext (by dsimp only [im]; omega)
            subst hieq
            have hne : im ≠ j := fun h => by subst h; dsimp only [im] at hj'; omega
            rw [hq_im, hq_old j hj', inner_smul_left, real_inner_comm, horth_w j hj',
              mul_zero, ite_eq_right hne]
          · have hieq : i = im := Fin.ext (by dsimp only [im]; omega)
            have hjeq : j = im := Fin.ext (by dsimp only [im]; omega)
            subst hieq; subst hjeq
            rw [hq_im, ite_eq_left rfl, real_inner_self_eq_norm_sq, norm_smul,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne', one_pow]
        · by_cases hi' : i.val < m
          · rw [hq_old i hi']
            exact (hc0_err i hi').trans_le (by
              have hd : δ0 ≤ ε / (6 * ((m : ℝ) + 2)) := min_le_right _ _
              have : ε / (6 * ((m : ℝ) + 2)) ≤ ε :=
                div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
              linarith)
          · have hieq : i = im := Fin.ext (by dsimp only [im]; omega)
            subst hieq; rw [hq_im]
            have hdist : ‖(‖w‖)⁻¹ • w - w‖ = |1 - ‖w‖| := by
              rw [show (‖w‖)⁻¹ • w - w = ((‖w‖)⁻¹ - 1) • w by rw [sub_smul, one_smul],
                norm_smul, Real.norm_eq_abs]
              have heq : |(‖w‖)⁻¹ - 1| * ‖w‖ = |(‖w‖)⁻¹ * ‖w‖ - ‖w‖| := by
                rw [← abs_of_pos hw_pos, ← abs_mul, sub_mul, one_mul, abs_of_pos hw_pos]
              rw [heq, inv_mul_cancel₀ hw_pos.ne']
            have hnw_diff : |1 - ‖w‖| ≤ ‖w - u im‖ := by
              have h1 := abs_norm_sub_norm_le w (u im)
              rw [hu.1 im] at h1; simpa [abs_sub_comm] using h1
            calc ‖(‖w‖)⁻¹ • w - u im‖
                ≤ ‖(‖w‖)⁻¹ • w - w‖ + ‖w - u im‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = |1 - ‖w‖| + ‖w - u im‖ := by rw [hdist]
              _ ≤ 2 * ‖w - u im‖ := by linarith
              _ < 2 * (ε / 2) := by linarith
              _ = ε := by ring
      · exfalso
        have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hw_pos) (norm_nonneg w)
        have h1 : 1 ≤ ‖w - u im‖ := by
          have := norm_sub_le w (w - u im); rw [sub_sub_cancel, hu.1 im, hw0] at this; linarith
        have hd1 : δ0 ≤ 1 / (6 * ((m : ℝ) + 2)) := min_le_left _ _
        have hlt1 : ‖w - u im‖ < 1 / 2 := by
          have h1' : (3 * (m : ℝ) + 1) * δ0 ≤ (3 * (m : ℝ) + 1) * (1 / (6 * ((m : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hd1 (by positivity)
          have h2' : (3 * (m : ℝ) + 1) / (6 * ((m : ℝ) + 2)) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith [mul_one_div (3 * (m : ℝ) + 1) (6 * ((m : ℝ) + 2))]
        linarith
  intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := hstep e he N le_rfl δ hδ
  exact ⟨η, hη_pos, fun p hp => by
    obtain ⟨c, h1, h2⟩ := hη p fun i _ => hp i
    exact ⟨c, fun i j => h1 i j i.isLt j.isLt, fun i => h2 i i.isLt⟩⟩

/-- **Lemma `lem:approx`:** if `B : DirichletEigenbasis Ω` has `N ≥ 1` eigenvalues `< 1` and
`0 < ε < 1 - B.eig (N - 1)`, then there exists an `AdmissibleSystem d Ω` with
`ℓ i = √(1 - B.eig i - ε)`. -/
theorem dirichlet_approx_admissible {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (B : DirichletEigenbasis Ω)
    {N : ℕ} (hN : 1 ≤ N) (hN_lt : B.eig (N - 1) < 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 - B.eig (N - 1)) :
    ∃ (sys : AdmissibleSystem d Ω) (hsysN : sys.N = N),
      ∀ i : Fin N, sys.ℓ (hsysN ▸ i) = Real.sqrt (1 - B.eig i.val - ε) := by
  -- Define target vectors `E i ∈ H1Ambient d` corresponding to `(B.extU i, B.grad i)`.
  let E : Fin N → H1Ambient d := fun i =>
    WithLp.toLp 2 (B.extU i.val, WithLp.toLp 2 (B.grad i.val))
  let eL2 : Fin N → L2R d := fun i => B.extU i.val
  have heL2_orth : Orthonormal ℝ eL2 := by
    rw [orthonormal_iff_ite]; intro i j
    have h := inner_ext_eq hopen (B.isH10 i.val) (B.ext_eq i.val) (B.ext_eq j.val)
    have hb := orthonormal_iff_ite.mp B.basis.orthonormal i.val j.val
    rw [show ⟪eL2 i, eL2 j⟫_ℝ = ⟪B.basis i.val, B.basis j.val⟫_ℝ from h]
    simpa [Fin.ext_iff] using hb
  have hE_energy : ∀ i j : Fin N,
      ∑ k : Fin d, ⟪(E i).snd k, (E j).snd k⟫_ℝ = if i = j then B.eig i.val else 0 := by
    intro i j
    have hw := B.weak_eq i.val (B.extU j.val) (B.grad j.val) (B.isH10 j.val)
    have h := inner_ext_eq hopen (B.isH10 i.val) (B.ext_eq i.val) (B.ext_eq j.val)
    have hb := orthonormal_iff_ite.mp B.basis.orthonormal i.val j.val
    change ∑ k : Fin d, ⟪B.grad i.val k, B.grad j.val k⟫_ℝ = _
    rw [hw, h]
    have hinner : ⟪B.basis i.val, B.basis j.val⟫_ℝ = if i = j then 1 else 0 := by
      simpa [Fin.ext_iff] using hb
    rw [hinner]; split_ifs <;> simp
  -- Maximum gradient norm among `E i`.
  set M_E : ℝ := 1 + ∑ i : Fin N, ‖E i‖
  have hME_pos : 0 < M_E := by
    have : 0 ≤ ∑ i : Fin N, ‖E i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set δE : ℝ := min 1 (ε / (4 * (N : ℝ) * M_E))
  have hδE_pos : 0 < δE := by positivity
  -- Use `gramSchmidt` convergence in `L²`, plus choose `p_i` close to `E_i` in `H1Ambient d`
  -- by taking a sequence `m ↦ p_m` with `‖p_m i - E i‖ < 1 / (m + 1)`!
  have hex_seq : ∀ m : ℕ, ∃ (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → H1Ambient d),
      (∀ i, TestFunction Ω (φ i)) ∧
      (∀ i, ∀ᵐ x ∂volume, (p i).fst x = φ i x) ∧
      (∀ i k, ∀ᵐ x ∂volume, (p i).snd k x = testGrad (φ i) k x) ∧
      (∀ i, ‖p i - E i‖ < 1 / ((m : ℝ) + 1)) := fun m => by
    have hex_i : ∀ i : Fin N, ∃ (φi : EuclideanSpace ℝ (Fin d) → ℝ) (pi : H1Ambient d),
        TestFunction Ω φi ∧
        (∀ᵐ x ∂volume, pi.fst x = φi x) ∧
        (∀ k, ∀ᵐ x ∂volume, pi.snd k x = testGrad φi k x) ∧
        ‖pi - E i‖ < 1 / ((m : ℝ) + 1) := fun i => by
      have hmem := B.isH10 i.val
      obtain ⟨pi, ⟨φi, hφi, hpu, hpg⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hmem (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨φi, pi, hφi, hpu, hpg, by rw [← dist_eq_norm, dist_comm]; exact hdist⟩
    choose φ p hφ hpu hpg hdist using hex_i
    exact ⟨φ, p, hφ, hpu, hpg, hdist⟩
  choose φseq pseq hφseq hpu_seq hpg_seq hdist_seq using hex_seq
  -- Perform Gram–Schmidt directly on `pseq m` and show the output `qseq m` converges to `E` in `H1Ambient d`.
  have hgs_exists : ∃ m : ℕ, ∃ (c : Fin N → Fin N → ℝ),
      let q : Fin N → H1Ambient d := fun i => ∑ j : Fin N, c i j • pseq m j
      (∀ i j, ⟪(q i).fst, (q j).fst⟫_ℝ = if i = j then 1 else 0) ∧
      (∀ i, ‖q i - E i‖ < δE) := by
    -- Prove by induction on `k ≤ N` that the Gram–Schmidt coefficients converge to `δ_{ij}`!
    have hind : ∀ k : ℕ, k ≤ N →
        ∃ (cseq : ℕ → Fin N → Fin N → ℝ),
          ∀ (i : Fin N), i.val < k →
            (∀ᶠ m in atTop, ∀ j : Fin N, j.val < k →
              ⟪(∑ l : Fin N, cseq m i l • pseq m l).fst,
               (∑ l : Fin N, cseq m j l • pseq m l).fst⟫_ℝ = if i = j then 1 else 0) ∧
            Tendsto (fun m => ∑ l : Fin N, cseq m i l • pseq m l) atTop (𝓝 (E i)) := by
      intro k
      induction k with
      | zero =>
        intro _; exact ⟨fun _ _ _ => 0, fun i hi => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨c0, hc0⟩ := ih (Nat.le_of_succ_le hk)
        let ik : Fin N := ⟨k, hk⟩
        let q0 (m : ℕ) (i : Fin N) : H1Ambient d := ∑ l : Fin N, c0 m i l • pseq m l
        let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val < k
        let α (m : ℕ) (j : Fin N) : ℝ := ⟪(q0 m j).fst, (pseq m ik).fst⟫_ℝ
        let w (m : ℕ) : H1Ambient d := pseq m ik - ∑ j ∈ S, α m j • q0 m j
        have hp_tend : ∀ i : Fin N, Tendsto (fun m => pseq m i) atTop (𝓝 (E i)) := fun i => by
          rw [Metric.tendsto_atTop]
          intro r hr
          obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
          refine ⟨M, fun m hm => ?_⟩
          rw [dist_eq_norm]
          refine (hdist_seq m i).trans ?_
          have h1 : 1 / r < (m : ℝ) + 1 := hM.trans (by
            have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith)
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
            (by have := (div_lt_iff₀ hr).mp h1; linarith)
        have hfst_tend : ∀ {f : ℕ → H1Ambient d} {x : H1Ambient d},
            Tendsto f atTop (𝓝 x) → Tendsto (fun m => (f m).fst) atTop (𝓝 x.fst) :=
          fun hf => ((WithLp.continuous_fst 2 _ _).tendsto _).comp hf
        have hα_tend : ∀ j ∈ S, Tendsto (fun m => α m j) atTop (𝓝 0) := fun j hj => by
          have hjm : j.val < k := (Finset.mem_filter.mp hj).2
          have hne : j ≠ ik := fun h => by subst h; dsimp only [ik] at hjm; omega
          have h0 : ⟪(E j).fst, (E ik).fst⟫_ℝ = 0 := by
            have := orthonormal_iff_ite.mp heL2_orth j ik
            change ⟪eL2 j, eL2 ik⟫_ℝ = 0
            simpa [hne] using this
          rw [← h0]
          exact (hfst_tend (hc0 j hjm).2).inner (hfst_tend (hp_tend ik))
        have hw_tend : Tendsto w atTop (𝓝 (E ik)) := by
          have hsum_t : Tendsto (fun m => ∑ j ∈ S, α m j • q0 m j) atTop (𝓝 0) := by
            have h1 : Tendsto (fun m => ∑ j ∈ S, α m j • q0 m j) atTop (𝓝 (∑ j ∈ S, (0 : ℝ) • E j)) := by
              classical
              have haux : ∀ (T : Finset (Fin N)), (∀ j ∈ T, j ∈ S) →
                  Tendsto (fun m => ∑ j ∈ T, α m j • q0 m j) atTop (𝓝 (∑ j ∈ T, (0 : ℝ) • E j)) := fun T hTS => by
                induction T using Finset.induction_on with
                | empty => simp
                | @insert a t ha ih =>
                  simp_rw [Finset.sum_insert ha]
                  have haS : a ∈ S := hTS a (Finset.mem_insert_self a t)
                  exact ((hα_tend a haS).smul (hc0 a (Finset.mem_filter.mp haS).2).2).add
                    (ih fun j hj => hTS j (Finset.mem_insert_of_mem hj))
              exact haux S fun _ h => h
            simpa using h1
          simpa [w] using (hp_tend ik).sub hsum_t
        have hwn_tend : Tendsto (fun m => ‖(w m).fst‖) atTop (𝓝 1) := by
          have h1 : ‖(E ik).fst‖ = 1 := heL2_orth.1 ik
          rw [← h1]
          exact (hfst_tend hw_tend).norm
        let c (m : ℕ) (i l : Fin N) : ℝ :=
          if i = ik then
            (‖(w m).fst‖)⁻¹ * ((if l = ik then 1 else 0) - ∑ j ∈ S, α m j * c0 m j l)
          else c0 m i l
        have hq_ik : ∀ m, ∑ l : Fin N, c m ik l • pseq m l = (‖(w m).fst‖)⁻¹ • w m := fun m => by
          simp only [c, ite_true, mul_smul, ← Finset.smul_sum]
          congr 1
          simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 1; simp_rw [Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [← Finset.smul_sum]
        have hq_old : ∀ m (i : Fin N), i.val < k →
            ∑ l : Fin N, c m i l • pseq m l = q0 m i := fun m i hi => by
          have hne : i ≠ ik := fun h => by subst h; dsimp only [ik] at hi; omega
          simp [c, hne, q0]
        refine ⟨c, fun i hi => ?_⟩
        constructor
        · -- Eventually orthonormal on `< k + 1`.
          have hev_pos : ∀ᶠ m in atTop, 0 < ‖(w m).fst‖ :=
            hwn_tend.eventually (Ioi_mem_nhds zero_lt_one)
          have hev_old : ∀ᶠ m in atTop, ∀ j₁ j₂ : Fin N, j₁.val < k → j₂.val < k →
              ⟪(q0 m j₁).fst, (q0 m j₂).fst⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
            rw [eventually_all]; intro j₁
            rw [eventually_all]; intro j₂
            by_cases h1 : j₁.val < k <;> by_cases h2 : j₂.val < k
            · filter_upwards [(hc0 j₁ h1).1] with m hm _ _; exact hm j₂ h2
            · exact Eventually.of_forall fun _ _ h => absurd h h2
            · exact Eventually.of_forall fun _ h _ => absurd h h1
            · exact Eventually.of_forall fun _ h _ => absurd h h1
          filter_upwards [hev_pos, hev_old] with m hm_pos hm_old j hj
          have horth_w : ∀ l : Fin N, l.val < k → ⟪(q0 m l).fst, (w m).fst⟫_ℝ = 0 := fun l hl => by
            have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
            have hwf : (w m).fst = (pseq m ik).fst - ∑ r ∈ S, α m r • (q0 m r).fst := by
              have hsub : (w m).fst = (pseq m ik).fst - (∑ r ∈ S, α m r • q0 m r).fst := rfl
              rw [hsub]; congr 1
              change ((LinearMap.fst ℝ (L2R d) _).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)
                (∑ r ∈ S, α m r • q0 m r) = _
              rw [map_sum]; rfl
            rw [hwf, inner_sub_right, inner_sum]
            have hterm : ∀ r ∈ S, ⟪(q0 m l).fst, α m r • (q0 m r).fst⟫_ℝ =
                if r = l then α m l else 0 := fun r hr => by
              rw [inner_smul_right]
              have hrm : r.val < k := (Finset.mem_filter.mp hr).2
              rw [hm_old l r hl hrm]
              by_cases hrl : r = l
              · subst hrl; simp
              · simp [hrl, Ne.symm hrl]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S l, ite_eq_left hlS]
            simp [α]
          by_cases hi' : i.val < k <;> by_cases hj' : j.val < k
          · rw [hq_old m i hi', hq_old m j hj']; exact hm_old i j hi' hj'
          · have hjeq : j = ik := Fin.ext (by dsimp only [ik]; omega)
            subst hjeq
            have hne : i ≠ ik := fun h => by subst h; dsimp only [ik] at hi'; omega
            rw [hq_old m i hi', hq_ik m, show ((‖(w m).fst‖)⁻¹ • w m).fst = (‖(w m).fst‖)⁻¹ • (w m).fst from rfl,
              inner_smul_right, horth_w i hi', mul_zero, ite_eq_right hne]
          · have hieq : i = ik := Fin.ext (by dsimp only [ik]; omega)
            subst hieq
            have hne : ik ≠ j := fun h => by subst h; dsimp only [ik] at hj'; omega
            rw [hq_ik m, hq_old m j hj',
              show ((‖(w m).fst‖)⁻¹ • w m).fst = (‖(w m).fst‖)⁻¹ • (w m).fst from rfl,
              inner_smul_left, real_inner_comm, horth_w j hj', mul_zero, ite_eq_right hne]
          · have hieq : i = ik := Fin.ext (by dsimp only [ik]; omega)
            have hjeq : j = ik := Fin.ext (by dsimp only [ik]; omega)
            subst hieq; subst hjeq
            rw [hq_ik m, ite_eq_left rfl,
              show ((‖(w m).fst‖)⁻¹ • w m).fst = (‖(w m).fst‖)⁻¹ • (w m).fst from rfl,
              real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hm_pos), inv_mul_cancel₀ hm_pos.ne', one_pow]
        · -- Convergence to `E i`.
          by_cases hi' : i.val < k
          · exact (hc0 i hi').2.congr fun m => (hq_old m i hi').symm
          · have hieq : i = ik := Fin.ext (by dsimp only [ik]; omega)
            subst hieq
            have hinv : Tendsto (fun m => (‖(w m).fst‖)⁻¹) atTop (𝓝 1) := by
              simpa using hwn_tend.inv₀ one_ne_zero
            exact (by simpa using hinv.smul hw_tend : Tendsto (fun m => (‖(w m).fst‖)⁻¹ • w m) atTop (𝓝 (E ik))).congr
              fun m => (hq_ik m).symm
    obtain ⟨cseq, hc⟩ := hind N le_rfl
    have hev_orth : ∀ᶠ m in atTop, ∀ i j : Fin N,
        ⟪(∑ l : Fin N, cseq m i l • pseq m l).fst,
         (∑ l : Fin N, cseq m j l • pseq m l).fst⟫_ℝ = if i = j then 1 else 0 := by
      rw [eventually_all]; intro i
      filter_upwards [(hc i i.isLt).1] with m hm j; exact hm j j.isLt
    have hev_err : ∀ᶠ m in atTop, ∀ i : Fin N,
        ‖(∑ l : Fin N, cseq m i l • pseq m l) - E i‖ < δE := by
      rw [eventually_all]; intro i
      have ht := (hc i i.isLt).2
      have hd : Tendsto (fun m => ‖(∑ l : Fin N, cseq m i l • pseq m l) - E i‖) atTop (𝓝 0) := by
        simpa [sub_self] using (ht.sub (tendsto_const_nhds (x := E i))).norm
      exact hd.eventually (Iio_mem_nhds hδE_pos)
    obtain ⟨m, hm1, hm2⟩ := (hev_orth.and hev_err).exists
    exact ⟨m, cseq m, hm1, hm2⟩
  obtain ⟨m, c, horth_q, herr_q⟩ := hgs_exists
  let q : Fin N → H1Ambient d := fun i => ∑ j : Fin N, c i j • pseq m j
  let u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun i x => ∑ j : Fin N, c i j * φseq m j x
  have hu_test : ∀ i, TestFunction Ω (u i) := fun i => by
    have hsum : ∀ s : Finset (Fin N), TestFunction Ω (fun x => ∑ j ∈ s, c i j * φseq m j x) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using testFunction_zero Ω
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact testFunction_add (testFunction_smul (c i a) (hφseq m a)) ih
    exact hsum Finset.univ
  have hq_u_ae : ∀ i, ∀ᵐ x ∂volume, (q i).fst x = u i x := fun i => by
    have hsum_ae : ∀ s : Finset (Fin N), ∀ᵐ x ∂volume,
        (∑ j ∈ s, c i j • (pseq m j).fst) x = ∑ j ∈ s, c i j * φseq m j x := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c i a • (pseq m a).fst) (∑ j ∈ s, c i j • (pseq m j).fst),
          Lp.coeFn_smul (c i a) (pseq m a).fst, hpu_seq m a, ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    have heq : (q i).fst = ∑ j : Fin N, c i j • (pseq m j).fst := by
      change ((LinearMap.fst ℝ (L2R d) _).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)
        (∑ j : Fin N, c i j • pseq m j) = _
      rw [map_sum]; rfl
    rw [heq]; exact hsum_ae Finset.univ
  have hq_g_ae : ∀ i k, ∀ᵐ x ∂volume, (q i).snd k x = testGrad (u i) k x := fun i k => by
    have hsum_ae : ∀ s : Finset (Fin N), ∀ᵐ x ∂volume,
        (∑ j ∈ s, c i j • (pseq m j).snd k) x = ∑ j ∈ s, c i j * testGrad (φseq m j) k x := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c i a • (pseq m a).snd k) (∑ j ∈ s, c i j • (pseq m j).snd k),
          Lp.coeFn_smul (c i a) ((pseq m a).snd k), hpg_seq m a k, ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    have heq : (q i).snd k = ∑ j : Fin N, c i j • (pseq m j).snd k := by
      let ev : H1Ambient d →ₗ[ℝ] L2R d :=
        (PiLp.proj 2 (fun _ : Fin d => L2R d) k).toLinearMap.comp
          ((LinearMap.snd ℝ (L2R d) _).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)
      exact map_sum ev _ _
    rw [heq]
    filter_upwards [hsum_ae Finset.univ] with x hx
    rw [hx]
    unfold testGrad
    have hfd : HasFDerivAt (u i)
        (∑ j : Fin N, c i j • fderiv ℝ (φseq m j) x) x := by
      have heq_u : u i = ∑ j : Fin N, c i j • φseq m j := by
        ext y; simp [u]
      rw [heq_u]
      exact HasFDerivAt.sum fun j _ =>
        ((hφseq m j).1.differentiable (by simp) x).hasFDerivAt.const_smul (c i j)
    rw [hfd.fderiv]
    simp [sum_apply, smul_apply]
  -- Entrywise energy error bound `|testEnergyBilin (u i) (u j) - δ_{ij} B.eig i| ≤ ε / N`.
  have hE_diff : ∀ i j : Fin N,
      |testEnergyBilin (u i) (u j) - (if i = j then B.eig i.val else 0)| ≤ ε / (N : ℝ) := fun i j => by
    have hbil : testEnergyBilin (u i) (u j) = ∑ k : Fin d, ⟪(q i).snd k, (q j).snd k⟫_ℝ := by
      unfold testEnergyBilin
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hq_g_ae i k, hq_g_ae j k] with x hx1 hx2
      rw [hx1, hx2]; simp [mul_comm]
    rw [hbil, ← hE_energy i j]
    have hinner_eq : (∑ k : Fin d, ⟪(q i).snd k, (q j).snd k⟫_ℝ) -
        (∑ k : Fin d, ⟪(E i).snd k, (E j).snd k⟫_ℝ) =
        ⟪(q i).snd - (E i).snd, (q j).snd⟫_ℝ + ⟪(E i).snd, (q j).snd - (E j).snd⟫_ℝ := by
      have h1 : ∀ a b : PiLp 2 (fun _ : Fin d => L2R d), ∑ k : Fin d, ⟪a k, b k⟫_ℝ = ⟪a, b⟫_ℝ :=
        fun a b => (PiLp.inner_apply a b).symm
      rw [h1, h1, inner_sub_left, inner_sub_right]; ring
    rw [hinner_eq]
    have hsnd_le : ∀ v : H1Ambient d, ‖v.snd‖ ≤ ‖v‖ := fun v => by
      have hsq : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg v.snd, norm_nonneg v, sq_nonneg ‖v.fst‖]
    have hqi_n : ‖(q i).snd - (E i).snd‖ ≤ δE := (hsnd_le (q i - E i)).trans (herr_q i).le
    have hqj_n : ‖(q j).snd - (E j).snd‖ ≤ δE := (hsnd_le (q j - E j)).trans (herr_q j).le
    have hEj_le : ‖(E j).snd‖ ≤ M_E - 1 := by
      have h1 : ‖E j‖ ≤ ∑ l : Fin N, ‖E l‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have := hsnd_le (E j); linarith
    have hEi_le : ‖(E i).snd‖ ≤ M_E := by
      have h1 : ‖E i‖ ≤ ∑ l : Fin N, ‖E l‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have := hsnd_le (E i); linarith
    have hqj_le : ‖(q j).snd‖ ≤ M_E := by
      have h1 := norm_add_le ((q j).snd - (E j).snd) (E j).snd
      rw [sub_add_cancel] at h1
      have hδ1 : δE ≤ 1 := min_le_left _ _
      linarith
    have hδ_le : δE ≤ ε / (4 * (N : ℝ) * M_E) := min_le_right _ _
    calc |⟪(q i).snd - (E i).snd, (q j).snd⟫_ℝ + ⟪(E i).snd, (q j).snd - (E j).snd⟫_ℝ|
        ≤ |⟪(q i).snd - (E i).snd, (q j).snd⟫_ℝ| + |⟪(E i).snd, (q j).snd - (E j).snd⟫_ℝ| :=
          abs_add_le _ _
      _ ≤ ‖(q i).snd - (E i).snd‖ * ‖(q j).snd‖ + ‖(E i).snd‖ * ‖(q j).snd - (E j).snd‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ δE * M_E + M_E * δE := by nlinarith [norm_nonneg (q j).snd, norm_nonneg (E i).snd]
      _ = 2 * M_E * δE := by ring
      _ ≤ 2 * M_E * (ε / (4 * (N : ℝ) * M_E)) := mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = ε / (2 * (N : ℝ)) := by field_simp [hME_pos.ne', (show (N : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ ε / (N : ℝ) := by gcongr; linarith
  let ℓ : Fin N → ℝ := fun i => Real.sqrt (1 - B.eig i.val - ε)
  have hℓ_pos : ∀ i : Fin N, 0 < ℓ i := fun i => by
    have hle : B.eig i.val ≤ B.eig (N - 1) := B.eig_mono (by omega)
    exact Real.sqrt_pos.mpr (by linarith)
  have hℓ_lt_one : ∀ i : Fin N, ℓ i < 1 := fun i => by
    have hp := B.eig_pos i.val
    calc Real.sqrt (1 - B.eig i.val - ε) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by
            have hle : B.eig i.val ≤ B.eig (N - 1) := B.eig_mono (by omega); linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hℓ_anti : Antitone ℓ := fun i j hij =>
    Real.sqrt_le_sqrt (by linarith [B.eig_mono hij])
  have hpsd : (Matrix.diagonal (fun i => 1 - ℓ i ^ 2) -
      Matrix.of (fun i j => testEnergyBilin (u i) (u j))).PosSemidef := by
    have hsym : (Matrix.diagonal (fun i => 1 - ℓ i ^ 2) -
        Matrix.of (fun i j => testEnergyBilin (u i) (u j))).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.of_apply]
      have hcomm : testEnergyBilin (u j) (u i) = testEnergyBilin (u i) (u j) := by
        unfold testEnergyBilin; refine Finset.sum_congr rfl fun _ _ =>
          integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
      rw [hcomm]; by_cases hij : i = j <;> simp [hij, eq_comm]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v => ?_⟩
    have hsq_ℓ : ∀ i : Fin N, 1 - ℓ i ^ 2 = B.eig i.val + ε := fun i => by
      have hle : B.eig i.val ≤ B.eig (N - 1) := B.eig_mono (by omega)
      simp only [ℓ, Real.sq_sqrt (by linarith : 0 ≤ 1 - B.eig i.val - ε)]; ring
    have hquad : star v ⬝ᵥ (Matrix.diagonal (fun i => 1 - ℓ i ^ 2) -
        Matrix.of (fun i j => testEnergyBilin (u i) (u j))).mulVec v =
        ε * (∑ i : Fin N, v i ^ 2) -
          ∑ i : Fin N, ∑ j : Fin N,
            v i * v j * (testEnergyBilin (u i) (u j) - (if i = j then B.eig i.val else 0)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Finset.mul_sum]
      have hd : ∑ i : Fin N, ∑ j : Fin N, v i * ((if i = j then 1 - ℓ i ^ 2 else 0) * v j) =
          ε * (∑ i : Fin N, v i ^ 2) + ∑ i : Fin N, B.eig i.val * v i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hterm : ∑ j : Fin N, v i * ((if i = j then 1 - ℓ i ^ 2 else 0) * v j) =
            (1 - ℓ i ^ 2) * v i ^ 2 := by
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hterm, hsq_ℓ i]; ring
      have he : ∑ i : Fin N, ∑ j : Fin N,
            v i * v j * (testEnergyBilin (u i) (u j) - (if i = j then B.eig i.val else 0)) =
          (∑ i : Fin N, ∑ j : Fin N, v i * (testEnergyBilin (u i) (u j) * v j)) -
            ∑ i : Fin N, B.eig i.val * v i ^ 2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsplit : ∑ i : Fin N, ∑ j : Fin N,
            v i * (((if i = j then 1 - ℓ i ^ 2 else 0) - testEnergyBilin (u i) (u j)) * v j) =
          (∑ i : Fin N, ∑ j : Fin N, v i * ((if i = j then 1 - ℓ i ^ 2 else 0) * v j)) -
          (∑ i : Fin N, ∑ j : Fin N, v i * (testEnergyBilin (u i) (u j) * v j)) := by
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [hsplit, hd, he, Finset.mul_sum]; ring
    rw [hquad]
    have hcs : (∑ i : Fin N, |v i|) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, v i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1 : ℝ)) (fun i => |v i|)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] using h
    have herr_sum : ∑ i : Fin N, ∑ j : Fin N,
          v i * v j * (testEnergyBilin (u i) (u j) - (if i = j then B.eig i.val else 0)) ≤
        (ε / (N : ℝ)) * (∑ i : Fin N, |v i|) ^ 2 := by
      calc _ ≤ ∑ i : Fin N, ∑ j : Fin N, |v i * v j * (testEnergyBilin (u i) (u j) - (if i = j then B.eig i.val else 0))| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |v i| * |v j| * (ε / (N : ℝ)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_left (hE_diff i j) (by positivity)
        _ = (ε / (N : ℝ)) * (∑ i : Fin N, |v i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hbound : (ε / (N : ℝ)) * (∑ i : Fin N, |v i|) ^ 2 ≤ ε * ∑ i : Fin N, v i ^ 2 := by
      calc (ε / (N : ℝ)) * (∑ i : Fin N, |v i|) ^ 2
          ≤ (ε / (N : ℝ)) * ((N : ℝ) * ∑ i : Fin N, v i ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ε * ∑ i : Fin N, v i ^ 2 := by
            field_simp [(show (N : ℝ) ≠ 0 by positivity)]
    linarith
  refine ⟨{
    N := N
    hN := hN
    u := u
    test := hu_test
    orthonormal := fun i j => by
      have h := horth_q i j
      rw [L2.inner_def] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [hq_u_ae i, hq_u_ae j] with x hx1 hx2
      rw [hx1, hx2]; simp [mul_comm]
    ℓ := ℓ
    ℓ_pos := hℓ_pos
    ℓ_lt_one := hℓ_lt_one
    ℓ_anti := hℓ_anti
    energy_le := hpsd
  }, rfl, fun _ => rfl⟩

/-- Consequence of `lem:approx`: if every admissible system satisfies `4 ∑ ℓ_i ≤ B_Ω`,
then `4 R_Ω(1) ≤ ENNReal.ofReal B_Ω`. -/
theorem riesz_one_le_of_admissible {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (B : DirichletEigenbasis Ω) {BΩ : ℝ} (_hBΩ : 0 ≤ BΩ)
    (hunif : ∀ sys : AdmissibleSystem d Ω, 4 * ∑ i : Fin sys.N, sys.ℓ i ≤ BΩ) :
    ENNReal.ofReal 4 * dirichletRieszMean Ω 1 ≤ ENNReal.ofReal BΩ := by
  rw [DirichletEigenbasis.dirichletRieszMean_eq hopen B 1]
  have hfin : {j : ℕ | B.eig j < 1}.Finite :=
    (B.finite_sublevel_le 1).subset fun j (hj : B.eig j < 1) => show B.eig j ≤ 1 from hj.le
  by_cases hemp : {j : ℕ | B.eig j < 1}.Nonempty
  · set N := hfin.toFinset.card
    have hN : 1 ≤ N := Finset.card_pos.mpr (by
      obtain ⟨j, hj⟩ := hemp; exact ⟨j, hfin.mem_toFinset.mpr hj⟩)
    have hsub : ∀ j : ℕ, B.eig j < 1 ↔ j < N := fun j => by
      constructor
      · intro hj
        by_contra hge; push Not at hge
        have hinc : Finset.range (N + 1) ⊆ hfin.toFinset := fun k hk => by
          have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
          exact hfin.mem_toFinset.mpr ((B.eig_mono (hkN.trans hge)).trans_lt hj)
        have := Finset.card_le_card hinc; rw [Finset.card_range] at this; omega
      · intro hj
        by_contra hge; push Not at hge
        have hinc : hfin.toFinset ⊆ Finset.range j := fun k hk => by
          have hlt : B.eig k < 1 := hfin.mem_toFinset.mp hk
          refine Finset.mem_range.mpr ?_
          by_contra hkge; push Not at hkge; linarith [B.eig_mono hkge]
        have := Finset.card_le_card hinc; rw [Finset.card_range] at this; omega
    have hN_lt : B.eig (N - 1) < 1 := (hsub (N - 1)).mpr (by omega)
    have hsum_eq : ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (1 - B.eig j) 0)) =
        ENNReal.ofReal (∑ i : Fin N, Real.sqrt (1 - B.eig i.val)) := by
      have htsum : ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (1 - B.eig j) 0)) =
          ∑ j ∈ Finset.range N, ENNReal.ofReal (Real.sqrt (max (1 - B.eig j) 0)) :=
        tsum_eq_sum fun j hj => by
          have hge : 1 ≤ B.eig j := le_of_not_gt fun h => hj (Finset.mem_range.mpr ((hsub j).mp h))
          simp [max_eq_right (sub_nonpos.mpr hge)]
      rw [htsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [max_eq_left (sub_nonneg.mpr ((hsub i.val).mpr i.isLt).le)]
    rw [hsum_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 - B.eig (N - 1) →
        4 * ∑ i : Fin N, Real.sqrt (1 - B.eig i.val - ε) ≤ BΩ := fun ε hε1 hε2 => by
      obtain ⟨sys, hsN, hsℓ⟩ := dirichlet_approx_admissible hopen B hN hN_lt hε1 hε2
      have h := hunif sys
      have heq : ∑ i : Fin sys.N, sys.ℓ i = ∑ i : Fin N, Real.sqrt (1 - B.eig i.val - ε) := by
        calc ∑ i : Fin sys.N, sys.ℓ i
            = ∑ i : Fin sys.N, Real.sqrt (1 - B.eig i.val - ε) :=
              Finset.sum_congr rfl fun i _ => by
                have hcast : ∀ (j : Fin sys.N), sys.ℓ j = Real.sqrt (1 - B.eig j.val - ε) := by
                  intro j
                  have hval : ∀ {n m : ℕ} (h : n = m) (k : Fin m), (h ▸ k : Fin n).val = k.val := by
                    rintro _ _ rfl _; rfl
                  have hj := hsℓ ⟨j.val, by omega⟩
                  have heq_idx : (hsN ▸ (⟨j.val, by omega⟩ : Fin N) : Fin sys.N) = j :=
                    Fin.ext (hval hsN _)
                  rwa [heq_idx] at hj
                exact hcast i
          _ = ∑ k ∈ Finset.range sys.N, Real.sqrt (1 - B.eig k - ε) :=
              Fin.sum_univ_eq_sum_range (fun k => Real.sqrt (1 - B.eig k - ε)) sys.N
          _ = ∑ k ∈ Finset.range N, Real.sqrt (1 - B.eig k - ε) := by rw [hsN]
          _ = ∑ i : Fin N, Real.sqrt (1 - B.eig i.val - ε) :=
              (Fin.sum_univ_eq_sum_range (fun k => Real.sqrt (1 - B.eig k - ε)) N).symm
      linarith
    have htend : Tendsto (fun m : ℕ =>
        4 * ∑ i : Fin N, Real.sqrt (1 - B.eig i.val - (1 - B.eig (N - 1)) / ((m : ℝ) + 2)))
        atTop (𝓝 (4 * ∑ i : Fin N, Real.sqrt (1 - B.eig i.val))) := by
      refine tendsto_const_nhds.mul ?_
      have haux : ∀ s : Finset (Fin N), Tendsto (fun m : ℕ =>
          ∑ i ∈ s, Real.sqrt (1 - B.eig i.val - (1 - B.eig (N - 1)) / ((m : ℝ) + 2)))
          atTop (𝓝 (∑ i ∈ s, Real.sqrt (1 - B.eig i.val))) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          have h0 : Tendsto (fun m : ℕ => (1 - B.eig (N - 1)) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact ((by simpa using (tendsto_const_nhds.sub h0).sqrt :
            Tendsto (fun m : ℕ => Real.sqrt (1 - B.eig a.val - (1 - B.eig (N - 1)) / ((m : ℝ) + 2)))
              atTop (𝓝 (Real.sqrt (1 - B.eig a.val))))).add ih
      exact haux Finset.univ
    exact le_of_tendsto htend (Eventually.of_forall fun m =>
      hε_bound _ (by positivity [sub_pos.mpr hN_lt])
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hN_lt]))
  · have hzero : ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (1 - B.eig j) 0)) = 0 := by
      have hall : ∀ j : ℕ, ENNReal.ofReal (Real.sqrt (max (1 - B.eig j) 0)) = 0 := fun j => by
        have hge : 1 ≤ B.eig j := le_of_not_gt fun h => hemp ⟨j, h⟩
        simp [max_eq_right (sub_nonpos.mpr hge)]
      simp [hall]
    rw [hzero, mul_zero]; exact zero_le

end DirichletHalfOrder