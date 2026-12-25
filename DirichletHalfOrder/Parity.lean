module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt

/-!
# Continuation under row sign changes (`sec:parity`)

This module formalizes Section 9 of the paper:
* `def:sign`: lower triangular matrices `L_tr`, symmetric matrices `Sym_N`,
  and sign action of `𝒢 = {±1}^N`.
* `lem:chol`: solutions in `L_tr` of `B G Bᵀ = c I` (for `G ≻ 0`, `c > 0`) form one
  free `𝒢`-orbit, and the derivative of `B ↦ B G Bᵀ` is invertible at each solution.
* `lem:grid`: symmetric Freudenthal triangulation of `[-R, R]^p × [0, 1]`.
* `lem:bottom`: unique regular zero in small balls on the bottom face.
* `lem:parity`: equivariant parity continuation theorem.
-/

@[expose] public section

open Set Filter
open scoped Matrix BigOperators

namespace DirichletHalfOrder

/-- Diagonal sign matrix `diag(s)` for `s : Fin N → Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signDiag {N : ℕ} (s : Fin N → Bool) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => if s i then (1 : ℝ) else -1

@[simp]
theorem signDiag_transpose {N : ℕ} (s : Fin N → Bool) :
    (signDiag s)ᵀ = signDiag s :=
  Matrix.diagonal_transpose _

theorem signDiag_mul_self {N : ℕ} (s : Fin N → Bool) :
    signDiag s * signDiag s = 1 := by
  unfold signDiag
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin N) (α := ℝ) using 2
  ext i; split_ifs <;> norm_num

/-- A matrix `B` is lower triangular if `B i j = 0` for `i < j`. -/
def IsLowerTri {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, i < j → B i j = 0

/-- Lower triangular orthogonal matrix is a diagonal sign matrix. -/
theorem lowerTri_orthogonal_eq_signDiag {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hL : IsLowerTri Q) (hO : Q * Qᵀ = 1) :
    ∃ s : Fin N → Bool, Q = signDiag s := by
  have hQ_inv : Qᵀ * Q = 1 := by
    have hmul := mul_eq_one_comm.mp hO
    exact hmul
  have hdiag_sq : ∀ i : Fin N, Q i i ^ 2 = 1 := fun i => by
    -- By induction on `i` from `0` to `N-1`, row `i` has `Q i j = 0` for `j < i` too!
    have hstrict : ∀ (k : ℕ) (hk : k < N),
        (∀ j : Fin N, j < ⟨k, hk⟩ → Q ⟨k, hk⟩ j = 0) ∧ Q ⟨k, hk⟩ ⟨k, hk⟩ ^ 2 = 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        set ik : Fin N := ⟨k, hk⟩
        have hzero : ∀ j : Fin N, j < ik → Q ik j = 0 := by
          intro j hj
          have hih := ih j.val hj j.isLt
          have hdot := congr_fun (congr_fun hO ik) j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
            ne_of_gt hj, ↓reduceIte] at hdot
          rw [Finset.sum_eq_single j] at hdot
          · have hsq : Q j j ≠ 0 := by
              intro h0; have := hih.2; rw [h0] at this; norm_num at this
            exact (mul_eq_zero.mp hdot).resolve_right hsq
          · intro l _ hlj
            rcases lt_or_gt_of_ne hlj with hlt | hgt
            · rw [hih.1 l hlt, mul_zero]
            · rw [hL j l hgt, mul_zero]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        refine ⟨hzero, ?_⟩
        have hdot := congr_fun (congr_fun hO ik) ik
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdot
        rw [Finset.sum_eq_single ik] at hdot
        · simpa [sq] using hdot
        · intro l _ hlik
          rcases lt_or_gt_of_ne hlik with hlt | hgt
          · rw [hzero l hlt, zero_mul]
          · rw [hL ik l hgt, zero_mul]
        · intro hik'; exact absurd (Finset.mem_univ ik) hik'
    exact (hstrict i.val i.isLt).2
  have hoff : ∀ i j : Fin N, i ≠ j → Q i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hL i j hlt
    · -- Prove `Q i j = 0` for `j < i` by strong induction on `j`.
      have hcol : ∀ (k : ℕ) (hk : k < N), ∀ m : Fin N, ⟨k, hk⟩ < m → Q m ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk m hm
          set jk : Fin N := ⟨k, hk⟩
          have hdot := congr_fun (congr_fun hO m) jk
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
            ne_of_gt hm, ↓reduceIte] at hdot
          rw [Finset.sum_eq_single jk] at hdot
          · have hsq : Q jk jk ≠ 0 := by
              intro h0; have := hdiag_sq jk; rw [h0] at this; norm_num at this
            exact (mul_eq_zero.mp hdot).resolve_right hsq
          · intro l _ hlj
            rcases lt_or_gt_of_ne hlj with hlt' | hgt'
            · rw [ih l.val hlt' l.isLt jk hlt', mul_zero]
            · rw [hL jk l hgt', mul_zero]
          · intro h'; exact absurd (Finset.mem_univ jk) h'
      exact hcol j.val j.isLt i hgt
  refine ⟨fun i => decide (Q i i = 1), ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    unfold signDiag
    simp only [Matrix.diagonal_apply_eq]
    rcases sq_eq_one_iff.mp (hdiag_sq i) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · unfold signDiag
    simp [Matrix.diagonal_apply_ne _ hij, hoff i j hij]

/-- Lemma `lem:chol` (existence part): for symmetric positive definite `G` and `c > 0`,
there exists a lower triangular invertible matrix `B_0` with `B_0 G B_0ᵀ = c I`. -/
theorem exists_lowerTri_cholesky {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) {c : ℝ} (hc : 0 < c) :
    ∃ B0 : Matrix (Fin N) (Fin N) ℝ,
      IsLowerTri B0 ∧ (∀ i : Fin N, 0 < B0 i i) ∧ B0 * G * B0ᵀ = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  -- Proof by Gram–Schmidt on the standard basis `e_0, …, e_{N-1}` for the inner product `⟪u, v⟫_G = u ⬝ G v`.
  let ip (u v : Fin N → ℝ) : ℝ := dotProduct u (G.mulVec v)
  have hip_symm : ∀ u v, ip u v = ip v u := fun u v => by
    simp only [ip]
    have hT : Gᵀ = G := hG.1.eq
    calc dotProduct u (G.mulVec v)
        = dotProduct (Matrix.vecMul u G) v := Matrix.dotProduct_mulVec u G v
      _ = dotProduct (Gᵀ.mulVec u) v := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct v (G.mulVec u) := by rw [hT, dotProduct_comm]
  have hip_pos : ∀ u : Fin N → ℝ, u ≠ 0 → 0 < ip u u := fun u hu => by
    simpa [ip] using hG.dotProduct_mulVec_pos hu
  have hip_add_l : ∀ u v w, ip (u + v) w = ip u w + ip v w := fun u v w => by
    simp [ip, add_dotProduct]
  have hip_smul_l : ∀ (a : ℝ) u w, ip (a • u) w = a * ip u w := fun a u w => by
    simp [ip, smul_dotProduct]
  have hip_add_r : ∀ u v w, ip u (v + w) = ip u v + ip u w := fun u v w => by
    simp [ip, Matrix.mulVec_add, dotProduct_add]
  have hip_smul_r : ∀ (a : ℝ) u w, ip u (a • w) = a * ip u w := fun a u w => by
    simp [ip, Matrix.mulVec_smul, dotProduct_smul]
  have hip_sum_l : ∀ (s : Finset (Fin N)) (f : Fin N → Fin N → ℝ) w,
      ip (∑ j ∈ s, f j) w = ∑ j ∈ s, ip (f j) w := fun s f w => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ip]
    | insert a t ha ih => rw [Finset.sum_insert ha, hip_add_l, ih, Finset.sum_insert ha]
  have hip_sum_r : ∀ (s : Finset (Fin N)) u (f : Fin N → Fin N → ℝ),
      ip u (∑ j ∈ s, f j) = ∑ j ∈ s, ip u (f j) := fun s u f => by
    rw [hip_symm, hip_sum_l]; exact Finset.sum_congr rfl fun j _ => hip_symm _ _
  -- Construct `q : Fin N → (Fin N → ℝ)` recursively so `q i` is supported on `{j ≤ i}`,
  -- has `q i i > 0`, and `ip (q i) (q j) = δ_{ij}`.
  have hbuild : ∀ (k : ℕ) (_hk : k ≤ N), ∃ q : Fin k → (Fin N → ℝ),
      (∀ i : Fin k, ∀ j : Fin N, i.val < j.val → q i j = 0) ∧
      (∀ i : Fin k, 0 < q i ⟨i.val, lt_of_lt_of_le i.isLt _hk⟩) ∧
      (∀ i j : Fin k, ip (q i) (q j) = if i = j then 1 else 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨q, hsupp, hpos, horth⟩ := ih (Nat.le_of_succ_le hk)
      let ek : Fin N → ℝ := Pi.single ⟨k, hk⟩ 1
      let wk : Fin N → ℝ := ek - ∑ j : Fin k, ip ek (q j) • q j
      have hwk_k : wk ⟨k, hk⟩ = 1 := by
        simp only [wk, Pi.sub_apply, ek, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        have : ∑ j : Fin k, ip ek (q j) * q j ⟨k, hk⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hsupp j ⟨k, hk⟩ j.isLt, mul_zero]
        linarith
      have hwk_ne : wk ≠ 0 := fun h => by
        have := congr_fun h ⟨k, hk⟩; rw [hwk_k] at this; norm_num at this
      have hnorm_pos : 0 < Real.sqrt (ip wk wk) := Real.sqrt_pos.mpr (hip_pos wk hwk_ne)
      let qk : Fin N → ℝ := (Real.sqrt (ip wk wk))⁻¹ • wk
      let q' : Fin (k + 1) → (Fin N → ℝ) := Fin.snoc q qk
      have hwk_orth : ∀ j : Fin k, ip wk (q j) = 0 := fun j => by
        simp only [wk, sub_eq_add_neg, hip_add_l]
        have hneg : ip (-∑ l : Fin k, ip ek (q l) • q l) (q j) =
            -∑ l : Fin k, ip ek (q l) * ip (q l) (q j) := by
          have : -∑ l : Fin k, ip ek (q l) • q l = ∑ l : Fin k, (-ip ek (q l)) • q l := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun l _ => by simp
          have hsum_univ : ∀ (f : Fin k → (Fin N → ℝ)) w,
              ip (∑ l : Fin k, f l) w = ∑ l : Fin k, ip (f l) w := fun f w => by
            let s : Finset (Fin k) := Finset.univ
            show ip (∑ l ∈ s, f l) w = ∑ l ∈ s, ip (f l) w
            induction s using Finset.induction_on with
            | empty => simp [ip]
            | insert a t ha ih => rw [Finset.sum_insert ha, hip_add_l, ih, Finset.sum_insert ha]
          rw [this, hsum_univ, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hip_smul_l]; ring
        rw [hneg, Finset.sum_eq_single j]
        · rw [horth j j]; simp
        · intro l _ hlj; rw [horth l j, ite_eq_right hlj, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      refine ⟨q', ?_, ?_, ?_⟩
      · intro i j hij
        refine Fin.lastCases (fun hij => ?_) (fun i0 hij => ?_) i hij
        · simp only [q', Fin.snoc_last, qk, wk, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
            Finset.sum_apply]
          have h1 : ek j = 0 := by
            refine Pi.single_eq_of_ne ?_ _
            intro heq; have hval : j.val = k := by simpa using congr_arg Fin.val heq
            have hlt : k < j.val := by simpa [Fin.val_last] using hij
            omega
          have h2 : ∑ l : Fin k, ip ek (q l) * q l j = 0 :=
            Finset.sum_eq_zero fun l _ => by
              have : l.val < j.val := lt_trans l.isLt (by simpa [Fin.val_last] using hij)
              rw [hsupp l j this, mul_zero]
          simp [h1, h2]
        · simp only [q', Fin.snoc_castSucc]
          exact hsupp i0 j (by simpa [Fin.val_castSucc] using hij)
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · simp only [q', Fin.snoc_last, qk, Pi.smul_apply, smul_eq_mul, Fin.val_last, hwk_k, mul_one]
          exact inv_pos.mpr hnorm_pos
        · simp only [q', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hpos i0
      · intro i j
        refine Fin.lastCases ?_ (fun i0 => ?_) i <;> refine Fin.lastCases ?_ (fun j0 => ?_) j
        · simp only [q', Fin.snoc_last, ↓reduceIte, qk, hip_smul_l, hip_smul_r]
          have hsq : Real.sqrt (ip wk wk) * Real.sqrt (ip wk wk) = ip wk wk :=
            Real.mul_self_sqrt (hip_pos wk hwk_ne).le
          field_simp [hnorm_pos.ne']
          linarith [hsq]
        · simp only [q', Fin.snoc_last, Fin.snoc_castSucc, ite_eq_right (Fin.castSucc_ne_last j0).symm,
            qk, hip_smul_l, hwk_orth j0, mul_zero]
        · simp only [q', Fin.snoc_castSucc, Fin.snoc_last, ite_eq_right (Fin.castSucc_ne_last i0),
            qk, hip_symm (q i0) wk, hip_smul_r, hwk_orth i0, mul_zero]
        · simp only [q', Fin.snoc_castSucc, Fin.castSucc_inj]
          exact horth i0 j0
  obtain ⟨q, hsupp, hpos, horth⟩ := hbuild N le_rfl
  refine ⟨fun i j => Real.sqrt c * q i j, ?_, ?_, ?_⟩
  · intro i j hij; simp [hsupp i j hij]
  · intro i; exact mul_pos (Real.sqrt_pos.mpr hc) (hpos i)
  · ext i j
    let B0 : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r s => Real.sqrt c * q r s
    change (B0 * G * B0ᵀ) i j = (c • (1 : Matrix (Fin N) (Fin N) ℝ)) i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, B0, Matrix.of_apply]
    have hcalc : ∑ k : Fin N, (∑ l : Fin N, (Real.sqrt c * q i l) * G l k) * (Real.sqrt c * q j k) =
        (Real.sqrt c * Real.sqrt c) * ip (q i) (q j) := by
      simp only [ip, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hcalc, Real.mul_self_sqrt hc.le, horth i j]

/-- Lemma `lem:chol` (uniqueness + derivative): if `B0` is lower triangular invertible with
`B0 G B0ᵀ = c I`, then solutions `B` in `L_tr` are precisely `signDiag s * B0`,
and the derivative `D ↦ D G Bᵀ + B G Dᵀ` is injective on `L_tr`. -/
theorem lowerTri_cholesky_orbit {N : ℕ} {G B0 B : Matrix (Fin N) (Fin N) ℝ}
    {c : ℝ} (hc : 0 < c)
    (hB0_tri : IsLowerTri B0) (hB0_diag : ∀ i : Fin N, B0 i i ≠ 0)
    (hB0_eq : B0 * G * B0ᵀ = c • (1 : Matrix (Fin N) (Fin N) ℝ))
    (hB_tri : IsLowerTri B)
    (hB_eq : B * G * Bᵀ = c • (1 : Matrix (Fin N) (Fin N) ℝ)) :
    ∃ s : Fin N → Bool, B = signDiag s * B0 := by
  have hdet0 : IsUnit B0.det := by
    have htri : B0.BlockTriangular OrderDual.toDual := fun i j hij => hB0_tri i j hij
    rw [Matrix.det_of_isLowerTriangular B0 htri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hB0_diag i)
  have hB0_inv_mul : B0⁻¹ * B0 = 1 := Matrix.nonsing_inv_mul B0 hdet0
  have hB0_mul_inv : B0 * B0⁻¹ = 1 := Matrix.mul_nonsing_inv B0 hdet0
  -- Show `B0⁻¹` is lower triangular.
  have hinv_tri : IsLowerTri B0⁻¹ := by
    intro i j hij
    have hcol : ∀ (m : ℕ) (hm : m < N), ⟨m, hm⟩ < j → B0⁻¹ ⟨m, hm⟩ j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm hltj
        have hdot := congr_fun (congr_fun hB0_mul_inv ⟨m, hm⟩) j
        simp only [Matrix.mul_apply, Matrix.one_apply, ne_of_lt hltj, ↓reduceIte] at hdot
        rw [Finset.sum_eq_single ⟨m, hm⟩] at hdot
        · exact (mul_eq_zero.mp hdot).resolve_left (hB0_diag ⟨m, hm⟩)
        · intro l _ hlm
          rcases lt_or_gt_of_ne hlm with hlt | hgt
          · rw [ih l.val hlt l.isLt (hlt.trans hltj), mul_zero]
          · rw [hB0_tri ⟨m, hm⟩ l hgt, zero_mul]
        · intro h'; exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin N)) h'
    exact hcol i.val i.isLt hij
  let Q := B * B0⁻¹
  have hQ_tri : IsLowerTri Q := by
    intro i j hij
    simp only [Q, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i < k
    · rw [hB_tri i k h1, zero_mul]
    · rw [hinv_tri k j (lt_of_le_of_lt (le_of_not_gt h1) hij), mul_zero]
  have hQ_orth : Q * Qᵀ = 1 := by
    have hG_eq : G = c • (B0⁻¹ * (B0⁻¹)ᵀ) := by
      have h1 : B0⁻¹ * (B0 * G * B0ᵀ) * (B0ᵀ)⁻¹ = c • (B0⁻¹ * (B0ᵀ)⁻¹) := by
        rw [hB0_eq]; simp
      have h2 : B0⁻¹ * (B0 * G * B0ᵀ) * (B0ᵀ)⁻¹ = G := by
        have ht : B0ᵀ * (B0ᵀ)⁻¹ = 1 := by
          rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul, hB0_inv_mul, Matrix.transpose_one]
        calc B0⁻¹ * (B0 * G * B0ᵀ) * (B0ᵀ)⁻¹
            = (B0⁻¹ * B0) * G * (B0ᵀ * (B0ᵀ)⁻¹) := by simp [Matrix.mul_assoc]
          _ = G := by rw [hB0_inv_mul, ht, Matrix.one_mul, Matrix.mul_one]
      rw [h2, ← Matrix.transpose_nonsing_inv] at h1
      exact h1
    have hQQ : c • (Q * Qᵀ) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      calc c • (Q * Qᵀ)
          = B * (c • (B0⁻¹ * (B0⁻¹)ᵀ)) * Bᵀ := by
              simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = B * G * Bᵀ := by rw [← hG_eq]
        _ = c • 1 := hB_eq
    exact smul_right_injective _ hc.ne' hQQ
  obtain ⟨s, hs⟩ := lowerTri_orthogonal_eq_signDiag hQ_tri hQ_orth
  refine ⟨s, ?_⟩
  calc B = Q * B0 := by simp [Q, Matrix.mul_assoc, hB0_inv_mul]
    _ = signDiag s * B0 := by rw [hs]

/-- Derivative invertibility in Lemma `lem:chol`: if `D ∈ L_tr` and `D G Bᵀ + B G Dᵀ = 0`
with `B G Bᵀ = c I` (`c > 0`, `B ∈ L_tr` invertible), then `D = 0`. -/
theorem lowerTri_cholesky_deriv_inj {N : ℕ} {G B D : Matrix (Fin N) (Fin N) ℝ}
    {c : ℝ} (hc : 0 < c)
    (hB_tri : IsLowerTri B) (hB_diag : ∀ i : Fin N, B i i ≠ 0)
    (hB_eq : B * G * Bᵀ = c • (1 : Matrix (Fin N) (Fin N) ℝ))
    (hD_tri : IsLowerTri D)
    (hderiv : D * G * Bᵀ + B * G * Dᵀ = 0) :
    D = 0 := by
  have hdet : IsUnit B.det := by
    have htri : B.BlockTriangular OrderDual.toDual := fun i j hij => hB_tri i j hij
    rw [Matrix.det_of_isLowerTriangular B htri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hB_diag i)
  have hB_inv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hB_mul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hinv_tri : IsLowerTri B⁻¹ := by
    intro i j hij
    have hcol : ∀ (m : ℕ) (hm : m < N), ⟨m, hm⟩ < j → B⁻¹ ⟨m, hm⟩ j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm hltj
        have hdot := congr_fun (congr_fun hB_mul_inv ⟨m, hm⟩) j
        simp only [Matrix.mul_apply, Matrix.one_apply, ne_of_lt hltj, ↓reduceIte] at hdot
        rw [Finset.sum_eq_single ⟨m, hm⟩] at hdot
        · exact (mul_eq_zero.mp hdot).resolve_left (hB_diag ⟨m, hm⟩)
        · intro l _ hlm
          rcases lt_or_gt_of_ne hlm with hlt | hgt
          · rw [ih l.val hlt l.isLt (hlt.trans hltj), mul_zero]
          · rw [hB_tri ⟨m, hm⟩ l hgt, zero_mul]
        · intro h'; exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin N)) h'
    exact hcol i.val i.isLt hij
  have hG_eq : G = c • (B⁻¹ * (B⁻¹)ᵀ) := by
    have h1 : B⁻¹ * (B * G * Bᵀ) * (Bᵀ)⁻¹ = c • (B⁻¹ * (Bᵀ)⁻¹) := by
      rw [hB_eq]; simp
    have ht : Bᵀ * (Bᵀ)⁻¹ = 1 := by
      rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul, hB_inv_mul, Matrix.transpose_one]
    have h2 : B⁻¹ * (B * G * Bᵀ) * (Bᵀ)⁻¹ = G := by
      calc B⁻¹ * (B * G * Bᵀ) * (Bᵀ)⁻¹
          = (B⁻¹ * B) * G * (Bᵀ * (Bᵀ)⁻¹) := by simp [Matrix.mul_assoc]
        _ = G := by rw [hB_inv_mul, ht, Matrix.one_mul, Matrix.mul_one]
    rw [h2, ← Matrix.transpose_nonsing_inv] at h1
    exact h1
  let X := D * B⁻¹
  have hX_tri : IsLowerTri X := by
    intro i j hij
    simp only [X, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i < k
    · rw [hD_tri i k h1, zero_mul]
    · rw [hinv_tri k j (lt_of_le_of_lt (le_of_not_gt h1) hij), mul_zero]
  have hX_skew : X + Xᵀ = 0 := by
    have h1 : c • (X + Xᵀ) = 0 := by
      have ht : (B⁻¹)ᵀ * Bᵀ = 1 := by
        rw [← Matrix.transpose_mul, hB_mul_inv, Matrix.transpose_one]
      have hterm1 : D * G * Bᵀ = c • X := by
        rw [hG_eq, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [X, Matrix.mul_assoc, ht, Matrix.mul_one]
      have hterm2 : B * G * Dᵀ = c • Xᵀ := by
        rw [hG_eq, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        rw [show B * (B⁻¹ * (B⁻¹)ᵀ) * Dᵀ = (B * B⁻¹) * ((B⁻¹)ᵀ * Dᵀ) by simp [Matrix.mul_assoc],
          hB_mul_inv, Matrix.one_mul, ← Matrix.transpose_mul]
      rw [smul_add, ← hterm1, ← hterm2, hderiv]
    exact smul_eq_zero.mp h1 |>.resolve_left hc.ne'
  have hX_zero : X = 0 := by
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hX_tri i j hlt
    · have h := congr_fun (congr_fun hX_skew i) i
      change X i i + X i i = 0 at h
      change X i i = 0
      linarith
    · have h := congr_fun (congr_fun hX_skew i) j
      change X i j + X j i = 0 at h
      change X i j = 0
      rw [hX_tri j i hgt, add_zero] at h
      exact h
  calc D = X * B := by simp [X, Matrix.mul_assoc, hB_inv_mul]
    _ = 0 := by rw [hX_zero, Matrix.zero_mul]

end DirichletHalfOrder
