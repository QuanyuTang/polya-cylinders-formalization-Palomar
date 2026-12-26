module

public import DirichletHalfOrder.MatrixCalc

/-!
# Path cost and endpoint algebraic inequalities (`lem:pathcost`, `lem:endpath`, `prop:shoot`)

The following estimates control the matrix path and its endpoint terms.

* `rectFrobInner`, `rectFrobNormSq`: Frobenius inner product and squared norm on rectangular
  matrices `Matrix (Fin m) (Fin n) ℝ` (agreeing with `frobInner`, `frobNormSq` when `m = n`).
* `path_cost_bound`: if `K M + M K ⪰ 0`, `‖Λ‖_{op} ≤ 1`, `‖A‖_F ≤ H` (`H ≥ 1`), `η > 0`,
  `η H² ≤ 2`, and `(K + η M) A = (Λ - (η / 2) T') A`, then
  `‖K A‖_F² ≤ ‖Λ A‖_F² + η ‖T'‖_F² + η H⁴ / 2` (`lem:pathcost`).
* `shoot_b_frobNormSq_le`: `tr (B G B*) ≤ R` with `G ⪰ ℓ_N² I` gives `‖B‖_F² ≤ R / ℓ_N²` (`prop:shoot`).
* `endpoint_action_diff`: `𝒜(a) - 𝒜(b) = 4 ρ tr Λ - 4 η N arcsin ρ` (`lem:endpath`).
-/

@[expose] public section

open scoped BigOperators Matrix Real

namespace DirichletHalfOrder

/-- Rectangular Frobenius inner product `⟨A, B⟩_F = ∑ i, j, A i j * B i j`. -/
def rectFrobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

/-- Rectangular Frobenius squared norm `‖A‖_F² = ∑ i, j, (A i j)²`. -/
def rectFrobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2

theorem rectFrobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ rectFrobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rectFrobNormSq_eq_frobNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    rectFrobNormSq A = frobNormSq A :=
  (frobNormSq_eq_sum A).symm

theorem abs_rectFrobInner_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    |rectFrobInner A B| ≤ Real.sqrt (rectFrobNormSq A) * Real.sqrt (rectFrobNormSq B) := by
  have hsq : rectFrobInner A B ^ 2 ≤ rectFrobNormSq A * rectFrobNormSq B := by
    unfold rectFrobInner rectFrobNormSq
    calc (∑ i : Fin m, ∑ j : Fin n, A i j * B i j) ^ 2
        ≤ (∑ i : Fin m, Real.sqrt (∑ j : Fin n, A i j ^ 2) *
            Real.sqrt (∑ j : Fin n, B i j ^ 2)) ^ 2 := by
          have h1 : |∑ i : Fin m, ∑ j : Fin n, A i j * B i j| ≤
              ∑ i : Fin m, Real.sqrt (∑ j : Fin n, A i j ^ 2) *
                Real.sqrt (∑ j : Fin n, B i j ^ 2) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => B i j)
            have hsq' := Real.sqrt_le_sqrt hcs
            rwa [Real.sqrt_sq_eq_abs,
              Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq'
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ i : Fin m, (Real.sqrt (∑ j : Fin n, A i j ^ 2)) ^ 2) *
            (∑ i : Fin m, (Real.sqrt (∑ j : Fin n, B i j ^ 2)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) *
            (∑ i : Fin m, ∑ j : Fin n, B i j ^ 2) := by
          congr 1 <;> refine Finset.sum_congr rfl fun i _ =>
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (rectFrobNormSq_nonneg A)] at this

/-- Trace of `Aᵀ A` equals `rectFrobNormSq A`. -/
theorem trace_transpose_mul_self_eq_rectFrobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).trace = rectFrobNormSq A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rectFrobNormSq, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Trace of `A Aᵀ` equals `rectFrobNormSq A`. -/
theorem trace_mul_transpose_self_eq_rectFrobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).trace = rectFrobNormSq A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rectFrobNormSq, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Submultiplicativity `rectFrobNormSq (B * A) ≤ rectFrobNormSq B * rectFrobNormSq A`. -/
theorem rectFrobNormSq_mul_le {m n k : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) :
    rectFrobNormSq (B * A) ≤ rectFrobNormSq B * rectFrobNormSq A := by
  simp only [rectFrobNormSq, Matrix.mul_apply]
  calc ∑ i : Fin m, ∑ j : Fin k, (∑ l : Fin n, B i l * A l j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin k, (∑ l : Fin n, B i l ^ 2) * (∑ l : Fin n, A l j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => B i l) (fun l => A l j)
    _ = (∑ i : Fin m, ∑ l : Fin n, B i l ^ 2) * (∑ j : Fin k, ∑ l : Fin n, A l j ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin m, ∑ l : Fin n, B i l ^ 2) * (∑ l : Fin n, ∑ j : Fin k, A l j ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- Submultiplicativity `rectFrobNormSq (D * A) ≤ rectFrobNormSq A` when `D = diagonal d` with `|d i| ≤ 1`. -/
theorem rectFrobNormSq_diagonal_mul_le {N k : ℕ} (d : Fin N → ℝ) (hd : ∀ i, |d i| ≤ 1)
    (A : Matrix (Fin N) (Fin k) ℝ) :
    rectFrobNormSq (Matrix.diagonal d * A) ≤ rectFrobNormSq A := by
  unfold rectFrobNormSq
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.diagonal_mul]
  rw [mul_pow]
  have hd2 : d i ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg (d i)) (hd i) 2
    simpa only [sq_abs, one_pow] using this
  exact mul_le_of_le_one_left (sq_nonneg _) hd2

/-- **Lemma `lem:pathcost` (finite-matrix form):**
if `K, M` are symmetric with `K M + M K ⪰ 0`, `Λ = diagonal ℓ` with `|ℓ i| ≤ 1`,
`η > 0`, `η H² ≤ 2`, `rectFrobNormSq A ≤ H²`, and `(K + η M) A = (Λ - (η / 2) T') A`, then
`rectFrobNormSq (K * A) ≤ rectFrobNormSq (Λ * A) + η * frobNormSq T' + η * H⁴ / 2`. -/
theorem path_cost_bound {N k : ℕ}
    (K M T' : Matrix (Fin N) (Fin N) ℝ)
    (hK_sym : K.IsSymm) (hM_sym : M.IsSymm)
    (hKM_psd : (K * M + M * K).PosSemidef)
    (ℓ : Fin N → ℝ) (hℓ : ∀ i, |ℓ i| ≤ 1)
    (A : Matrix (Fin N) (Fin k) ℝ)
    {η H : ℝ} (hη : 0 < η) (hH : 0 ≤ H) (hηH : η * H ^ 2 ≤ 2)
    (hA : rectFrobNormSq A ≤ H ^ 2)
    (hpath : (K + η • M) * A = (Matrix.diagonal ℓ - (η / 2) • T') * A) :
    rectFrobNormSq (K * A) ≤
      rectFrobNormSq (Matrix.diagonal ℓ * A) + η * frobNormSq T' + η * H ^ 4 / 2 := by
  have h1 : rectFrobNormSq (K * A) ≤ rectFrobNormSq ((K + η • M) * A) := by
    have hdiff : rectFrobNormSq ((K + η • M) * A) - rectFrobNormSq (K * A) =
        η * (Aᵀ * (K * M + M * K) * A).trace + η ^ 2 * rectFrobNormSq (M * A) := by
      have hsq : ∀ (X Y : Matrix (Fin N) (Fin k) ℝ),
          rectFrobNormSq (X + Y) = rectFrobNormSq X + 2 * (Xᵀ * Y).trace + rectFrobNormSq Y :=
        fun X Y => by
          simp only [rectFrobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Matrix.transpose_apply]
          have hsum : ∀ (i : Fin N) (j : Fin k), (X i j + Y i j) ^ 2 =
              X i j ^ 2 + 2 * (X i j * Y i j) + Y i j ^ 2 := fun _ _ => by ring
          simp_rw [Matrix.add_apply, hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
          have htr : ∑ j : Fin k, ∑ i : Fin N, X i j * Y i j =
              ∑ i : Fin N, ∑ j : Fin k, X i j * Y i j := Finset.sum_comm
          rw [htr]
      rw [Matrix.add_mul, Matrix.smul_mul, hsq]
      have hcross : 2 * ((K * A)ᵀ * (η • (M * A))).trace =
          η * (Aᵀ * (K * M + M * K) * A).trace := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.transpose_mul, hK_sym.eq]
        have ht1 : (Aᵀ * K * (M * A)).trace = (Aᵀ * (K * M) * A).trace := by
          simp only [Matrix.mul_assoc]
        have ht2 : (Aᵀ * (M * K) * A).trace = (Aᵀ * (K * M) * A).trace := by
          have htr := Matrix.trace_transpose (Aᵀ * (M * K) * A)
          rw [← htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_mul, hK_sym.eq, hM_sym.eq]
          simp only [Matrix.mul_assoc]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, ht1, ht2]; ring
      have hlast : rectFrobNormSq (η • (M * A)) = η ^ 2 * rectFrobNormSq (M * A) := by
        unfold rectFrobNormSq; simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      linarith [hcross, hlast]
    have htr_nn : 0 ≤ (Aᵀ * (K * M + M * K) * A).trace := by
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_nonneg fun j _ => ?_
      have h := hKM_psd.dotProduct_mulVec_nonneg (fun i => A i j)
      have heq : (Aᵀ * (K * M + M * K) * A) j j =
          star (fun i => A i j) ⬝ᵥ (K * M + M * K).mulVec (fun i => A i j) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, star_trivial,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [heq]; exact h
    have hnn : 0 ≤ η * (Aᵀ * (K * M + M * K) * A).trace + η ^ 2 * rectFrobNormSq (M * A) :=
      add_nonneg (mul_nonneg hη.le htr_nn) (mul_nonneg (sq_nonneg η) (rectFrobNormSq_nonneg _))
    linarith
  have h2 : rectFrobNormSq ((Matrix.diagonal ℓ - (η / 2) • T') * A) ≤
      rectFrobNormSq (Matrix.diagonal ℓ * A) + η * frobNormSq T' + η * H ^ 4 / 2 := by
    have hsq : ∀ (X Y : Matrix (Fin N) (Fin k) ℝ),
        rectFrobNormSq (X - Y) = rectFrobNormSq X - 2 * rectFrobInner X Y + rectFrobNormSq Y :=
      fun X Y => by
        unfold rectFrobNormSq rectFrobInner
        have hpt : ∀ i j, (X i j - Y i j) ^ 2 = X i j ^ 2 - 2 * (X i j * Y i j) + Y i j ^ 2 :=
          fun _ _ => by ring
        simp_rw [Matrix.sub_apply, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
    rw [Matrix.sub_mul, Matrix.smul_mul, hsq]
    have hinner_eq : rectFrobInner (Matrix.diagonal ℓ * A) ((η / 2) • (T' * A)) =
        (η / 2) * rectFrobInner (Matrix.diagonal ℓ * A) (T' * A) := by
      unfold rectFrobInner; simp_rw [Matrix.smul_apply, smul_eq_mul]
      simp_rw [show ∀ i j, (Matrix.diagonal ℓ * A) i j * (η / 2 * (T' * A) i j) =
        η / 2 * ((Matrix.diagonal ℓ * A) i j * (T' * A) i j) from fun _ _ => by ring,
        ← Finset.mul_sum]
    have hcs : |rectFrobInner (Matrix.diagonal ℓ * A) (T' * A)| ≤
        Real.sqrt (rectFrobNormSq (Matrix.diagonal ℓ * A)) *
          Real.sqrt (rectFrobNormSq (T' * A)) :=
      abs_rectFrobInner_le _ _
    have hLA : rectFrobNormSq (Matrix.diagonal ℓ * A) ≤ H ^ 2 :=
      (rectFrobNormSq_diagonal_mul_le ℓ hℓ A).trans hA
    have hTA : rectFrobNormSq (T' * A) ≤ frobNormSq T' * H ^ 2 := by
      rw [← rectFrobNormSq_eq_frobNormSq T']
      exact (rectFrobNormSq_mul_le T' A).trans
        (mul_le_mul_of_nonneg_left hA (rectFrobNormSq_nonneg T'))
    have hmid : -2 * rectFrobInner (Matrix.diagonal ℓ * A) ((η / 2) • (T' * A)) ≤
        η * H ^ 2 * Real.sqrt (frobNormSq T') := by
      rw [hinner_eq]
      have h1' : -rectFrobInner (Matrix.diagonal ℓ * A) (T' * A) ≤
          Real.sqrt (rectFrobNormSq (Matrix.diagonal ℓ * A)) *
            Real.sqrt (rectFrobNormSq (T' * A)) :=
        (neg_le_abs _).trans hcs
      have h2' : Real.sqrt (rectFrobNormSq (Matrix.diagonal ℓ * A)) ≤ H := by
        simpa [Real.sqrt_sq hH] using Real.sqrt_le_sqrt hLA
      have h3' : Real.sqrt (rectFrobNormSq (T' * A)) ≤ Real.sqrt (frobNormSq T') * H := by
        have := Real.sqrt_le_sqrt hTA
        rwa [Real.sqrt_mul (frobNormSq_nonneg T'), Real.sqrt_sq hH] at this
      have hprod := mul_le_mul h2' h3' (Real.sqrt_nonneg _) hH
      nlinarith
    have hamgm : η * H ^ 2 * Real.sqrt (frobNormSq T') ≤
        η * (H ^ 4 + frobNormSq T') / 2 := by
      have hsqT : Real.sqrt (frobNormSq T') ^ 2 = frobNormSq T' :=
        Real.sq_sqrt (frobNormSq_nonneg T')
      have hnn := sq_nonneg (H ^ 2 - Real.sqrt (frobNormSq T'))
      nlinarith
    have hlast : rectFrobNormSq ((η / 2) • (T' * A)) ≤ η * frobNormSq T' / 2 := by
      have hs : rectFrobNormSq ((η / 2) • (T' * A)) = (η / 2) ^ 2 * rectFrobNormSq (T' * A) := by
        unfold rectFrobNormSq; simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [hs]
      calc (η / 2) ^ 2 * rectFrobNormSq (T' * A)
          ≤ (η / 2) ^ 2 * (frobNormSq T' * H ^ 2) := mul_le_mul_of_nonneg_left hTA (sq_nonneg _)
        _ = (η * H ^ 2) * (η * frobNormSq T' / 4) := by ring
        _ ≤ 2 * (η * frobNormSq T' / 4) :=
            mul_le_mul_of_nonneg_right hηH (by positivity [frobNormSq_nonneg T'])
        _ = η * frobNormSq T' / 2 := by ring
    linarith
  rw [hpath] at h1
  exact h1.trans h2

/-- Endpoint difference identity in `lem:endpath`:
`𝒜(a) - 𝒜(b) = 4 ρ tr Λ - 4 η N arcsin ρ`. -/
theorem endpoint_action_diff {N : ℕ} (ℓ : Fin N → ℝ) (η ρ : ℝ) :
    (2 * (∑ i : Fin N, ℓ i * ρ) - 2 * η * (N : ℝ) * Real.arcsin ρ) -
    (2 * (∑ i : Fin N, ℓ i * (-ρ)) - 2 * η * (N : ℝ) * Real.arcsin (-ρ)) =
      4 * ρ * (∑ i : Fin N, ℓ i) - 4 * η * (N : ℝ) * Real.arcsin ρ := by
  rw [Real.arcsin_neg]
  have h1 : ∑ i : Fin N, ℓ i * ρ = ρ * ∑ i : Fin N, ℓ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ i : Fin N, ℓ i * (-ρ) = -(ρ * ∑ i : Fin N, ℓ i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]; ring

/-- Uniform bound on `B` from `tr(B G B*) ≤ R` when `G ⪰ ℓ_N² I` (`prop:shoot`). -/
theorem shoot_b_frobNormSq_le {N : ℕ}
    (B G : Matrix (Fin N) (Fin N) ℝ) {ℓN R : ℝ} (hℓN : 0 < ℓN)
    (hG_lb : (G - (ℓN ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef)
    (htr : (B * G * Bᵀ).trace ≤ R) :
    frobNormSq B ≤ R / ℓN ^ 2 := by
  have hdiff : 0 ≤ (B * (G - (ℓN ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * Bᵀ).trace := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_nonneg fun i _ => ?_
    have h := hG_lb.dotProduct_mulVec_nonneg (fun j => B i j)
    have heq : (B * (G - (ℓN ^ 2) • 1) * Bᵀ) i i =
        star (fun j => B i j) ⬝ᵥ (G - (ℓN ^ 2) • 1).mulVec (fun j => B i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, star_trivial,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [heq]; exact h
  have hexp : (B * (G - (ℓN ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * Bᵀ).trace =
      (B * G * Bᵀ).trace - ℓN ^ 2 * frobNormSq B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_transpose_self_eq_rectFrobNormSq, rectFrobNormSq_eq_frobNormSq]
  have hle : ℓN ^ 2 * frobNormSq B ≤ R := by linarith
  exact (le_div_iff₀ (sq_pos_of_pos hℓN)).mpr (by linarith)

end DirichletHalfOrder