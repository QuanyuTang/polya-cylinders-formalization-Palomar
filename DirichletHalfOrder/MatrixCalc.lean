module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix calculus and parameterized Picard–Lindelöf ODEs (`lem:calc`, `lem:ode`)

This module provides reusable matrix analysis lemmas for Section 10:
* Frobenius inner product and norm on real matrices.
* Functional calculus `matFun g X` for real symmetric matrices `X`.
* `lem:calc`: Lipschitz bound `‖g(X) - g(Y)‖_F ≤ L ‖X - Y‖_F` and trace derivative
  `(d/dx) tr(g(T(x))) = tr(g'(T(x)) T'(x))`.
* `lem:ode`: global existence, uniqueness, and continuous parameter dependence for
  `T' = F(x, T, p)`, `T(a) = T_a` under uniform bounds and global Lipschitz condition in `T`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Matrix BigOperators Topology

namespace DirichletHalfOrder

/-- Frobenius inner product `⟨A, B⟩ = tr(Aᵀ B)` on real `N × N` matrices. -/
def frobInner {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Matrix.trace (Aᵀ * B)

/-- Frobenius norm squared `‖A‖_F² = ∑_{i, j} A_{ij}² = tr(Aᵀ A)`. -/
def frobNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  frobInner A A

/-- Frobenius norm `‖A‖_F = √(tr(Aᵀ A))`. -/
noncomputable def frobNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

theorem frobNormSq_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, A i j ^ 2 := by
  simp only [frobNormSq, frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

theorem frobNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

/-- Orthogonal invariance of Frobenius norm squared: if `Uᵀ U = 1`, `‖Uᵀ A‖_F² = ‖A‖_F²`. -/
theorem frobNormSq_orth_left {N : ℕ} {U A : Matrix (Fin N) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    frobNormSq (Uᵀ * A) = frobNormSq A := by
  simp only [frobNormSq, frobInner, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  rw [show Aᵀ * (U * (Uᵀ * A)) = Aᵀ * ((U * Uᵀ) * A) by simp [Matrix.mul_assoc], hU,
    Matrix.one_mul]

/-- Orthogonal invariance on the right: if `V * Vᵀ = 1`, `‖A V‖_F² = ‖A‖_F²`. -/
theorem frobNormSq_orth_right {N : ℕ} {A V : Matrix (Fin N) (Fin N) ℝ} (hV : V * Vᵀ = 1) :
    frobNormSq (A * V) = frobNormSq A := by
  simp only [frobNormSq, frobInner, Matrix.transpose_mul]
  rw [show Vᵀ * Aᵀ * (A * V) = Vᵀ * (Aᵀ * A * V) by simp [Matrix.mul_assoc],
    Matrix.trace_mul_comm, Matrix.mul_assoc (Aᵀ * A) V Vᵀ, hV, Matrix.mul_one]

/-- Functional calculus `g(X) = U diag(g(λ_i)) Uᵀ` for a real symmetric matrix `X`. -/
noncomputable def symMatFun {N : ℕ} (g : ℝ → ℝ) (X : Matrix (Fin N) (Fin N) ℝ)
    (hX : X.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal (fun i => g (hX.eigenvalues i)) *
    (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ

theorem symMatFun_isHermitian {N : ℕ} (g : ℝ → ℝ) (X : Matrix (Fin N) (Fin N) ℝ)
    (hX : X.IsHermitian) : (symMatFun g X hX).IsHermitian := by
  unfold symMatFun
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

theorem symMatFun_id {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) :
    symMatFun id X hX = X := by
  unfold symMatFun
  have h := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hstar : (star (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) =
      (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar] at h
  simpa [Function.comp_def, Matrix.mul_assoc, id_eq] using h.symm

theorem symMatFun_trace {N : ℕ} (g : ℝ → ℝ) (X : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) :
    Matrix.trace (symMatFun g X hX) = ∑ i : Fin N, g (hX.eigenvalues i) := by
  unfold symMatFun
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hU : (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *
      (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    have := (Unitary.coe_star_mul_self hX.eigenvectorUnitary)
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]

/-- First part of Lemma `lem:calc`: if `g` is `L`-Lipschitz on `I` and spectra of symmetric
`X, Y` lie in `I`, then `‖g(X) - g(Y)‖_F ≤ L ‖X - Y‖_F`. -/
theorem frobNorm_symMatFun_sub_le {N : ℕ} {g : ℝ → ℝ} {I : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ L * |x - y|)
    {X Y : Matrix (Fin N) (Fin N) ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hX_spec : ∀ i, hX.eigenvalues i ∈ I) (hY_spec : ∀ j, hY.eigenvalues j ∈ I) :
    frobNorm (symMatFun g X hX - symMatFun g Y hY) ≤ L * frobNorm (X - Y) := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let V : Matrix (Fin N) (Fin N) ℝ := (hY.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hVV : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hsq_eq : ∀ f : ℝ → ℝ,
      frobNormSq (symMatFun f X hX - symMatFun f Y hY) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((f (hX.eigenvalues i) - f (hY.eigenvalues j)) * (Uᵀ * V) i j) ^ 2 := by
    intro f
    have hrot : Uᵀ * (symMatFun f X hX - symMatFun f Y hY) * V =
        Matrix.diagonal (fun i => f (hX.eigenvalues i)) * (Uᵀ * V) -
          (Uᵀ * V) * Matrix.diagonal (fun j => f (hY.eigenvalues j)) := by
      simp only [symMatFun, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      change Uᵀ * (U * (Matrix.diagonal (fun i => f (hX.eigenvalues i)) * (Uᵀ * V))) -
          Uᵀ * (V * (Matrix.diagonal (fun j => f (hY.eigenvalues j)) * (Vᵀ * V))) = _
      rw [show Uᵀ * (U * (Matrix.diagonal (fun i => f (hX.eigenvalues i)) * (Uᵀ * V))) =
          (Uᵀ * U) * (Matrix.diagonal (fun i => f (hX.eigenvalues i)) * (Uᵀ * V)) by
            simp [Matrix.mul_assoc], hUtU, Matrix.one_mul]
      rw [show Uᵀ * (V * (Matrix.diagonal (fun j => f (hY.eigenvalues j)) * (Vᵀ * V))) =
          Uᵀ * V * Matrix.diagonal (fun j => f (hY.eigenvalues j)) * (Vᵀ * V) by
            simp [Matrix.mul_assoc], hVtV, Matrix.mul_one]
      rw [Matrix.mul_assoc Uᵀ V]
    rw [← frobNormSq_orth_left hUU, ← frobNormSq_orth_right hVV, hrot, frobNormSq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hle_sq : frobNormSq (symMatFun g X hX - symMatFun g Y hY) ≤ L ^ 2 * frobNormSq (X - Y) := by
    rw [hsq_eq g, show X - Y = symMatFun id X hX - symMatFun id Y hY by
      rw [symMatFun_id, symMatFun_id], hsq_eq id, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hbd := hg _ (hX_spec i) _ (hY_spec j)
    have hsq : (g (hX.eigenvalues i) - g (hY.eigenvalues j)) ^ 2 ≤
        L ^ 2 * (hX.eigenvalues i - hY.eigenvalues j) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      simpa [sq_abs, mul_pow] using this
    simp only [id_eq, mul_pow]
    calc (g (hX.eigenvalues i) - g (hY.eigenvalues j)) ^ 2 * (Uᵀ * V) i j ^ 2
        ≤ (L ^ 2 * (hX.eigenvalues i - hY.eigenvalues j) ^ 2) * (Uᵀ * V) i j ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = L ^ 2 * ((hX.eigenvalues i - hY.eigenvalues j) ^ 2 * (Uᵀ * V) i j ^ 2) := by ring
  unfold frobNorm
  rw [← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg L)]
  exact Real.sqrt_le_sqrt hle_sq

/-- Second part of Lemma `lem:calc`: trace remainder bound for `C²` functions `g`. -/
theorem abs_trace_symMatFun_taylor_le {N : ℕ} {g : ℝ → ℝ} {a b M : ℝ}
    (hg : ContDiff ℝ 2 g) (hM : ∀ t ∈ Set.Icc a b, |deriv (deriv g) t| ≤ M)
    {X Y : Matrix (Fin N) (Fin N) ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hX_spec : ∀ i, hX.eigenvalues i ∈ Set.Icc a b)
    (hY_spec : ∀ j, hY.eigenvalues j ∈ Set.Icc a b) :
    |Matrix.trace (symMatFun g Y hY - symMatFun g X hX -
      symMatFun (deriv g) X hX * (Y - X))| ≤ M / 2 * frobNormSq (Y - X) := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let V : Matrix (Fin N) (Fin N) ℝ := (hY.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let W : Matrix (Fin N) (Fin N) ℝ := Uᵀ * V
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hVV : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hrow_sum : ∀ i : Fin N, ∑ j : Fin N, W i j ^ 2 = 1 := fun i => by
    have h := congr_fun (congr_fun (show W * Wᵀ = 1 by
      simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [show V * (Vᵀ * U) = (V * Vᵀ) * U by simp [Matrix.mul_assoc], hVV, Matrix.one_mul, hUtU]) i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h
  have hcol_sum : ∀ j : Fin N, ∑ i : Fin N, W i j ^ 2 = 1 := fun j => by
    have h := congr_fun (congr_fun (show Wᵀ * W = 1 by
      simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [show U * (Uᵀ * V) = (U * Uᵀ) * V by simp [Matrix.mul_assoc], hUU, Matrix.one_mul, hVtV]) j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h
  -- Express trace in mixed eigenbasis.
  have htr_eq : Matrix.trace (symMatFun g Y hY - symMatFun g X hX -
      symMatFun (deriv g) X hX * (Y - X)) =
      ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 *
        (g (hY.eigenvalues j) - g (hX.eigenvalues i) -
          deriv g (hX.eigenvalues i) * (hY.eigenvalues j - hX.eigenvalues i)) := by
    have htrY : Matrix.trace (symMatFun g Y hY) =
        ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * g (hY.eigenvalues j) := by
      rw [symMatFun_trace, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hcol_sum j, one_mul]
    have htrX : Matrix.trace (symMatFun g X hX) =
        ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * g (hX.eigenvalues i) := by
      rw [symMatFun_trace]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hrow_sum i, one_mul]
    have htrD : Matrix.trace (symMatFun (deriv g) X hX * (Y - X)) =
        ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 *
          (deriv g (hX.eigenvalues i) * (hY.eigenvalues j - hX.eigenvalues i)) := by
      have h1 : Matrix.trace (symMatFun (deriv g) X hX * Y) =
          ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (deriv g (hX.eigenvalues i) * hY.eigenvalues j) := by
        conv_lhs => rw [← symMatFun_id Y hY]
        unfold symMatFun
        simp only [id_eq]
        change Matrix.trace ((U * Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * Uᵀ) *
            (V * Matrix.diagonal (fun j => hY.eigenvalues j) * Vᵀ)) = _
        have : Matrix.trace ((U * Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * Uᵀ) *
            (V * Matrix.diagonal (fun j => hY.eigenvalues j) * Vᵀ)) =
            Matrix.trace (Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * W *
              Matrix.diagonal (fun j => hY.eigenvalues j) * Wᵀ) := by
          rw [show (U * Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * Uᵀ) *
              (V * Matrix.diagonal (fun j => hY.eigenvalues j) * Vᵀ) =
              U * (Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * W *
                Matrix.diagonal (fun j => hY.eigenvalues j) * Vᵀ) by
              simp [W, Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [this]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hstep1 : ∀ k : Fin N,
            (∑ l : Fin N, Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) i l * W l k) =
            deriv g (hX.eigenvalues i) * W i k := fun k => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [Matrix.diagonal_apply_ne _ hli.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hstep1]
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro k _ hkj; simp [Matrix.diagonal_apply_ne _ hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have h2 : Matrix.trace (symMatFun (deriv g) X hX * X) =
          ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (deriv g (hX.eigenvalues i) * hX.eigenvalues i) := by
        have hmul : Matrix.trace (symMatFun (deriv g) X hX * X) =
            ∑ i : Fin N, deriv g (hX.eigenvalues i) * hX.eigenvalues i := by
          have hXeq : X = symMatFun id X hX := (symMatFun_id X hX).symm
          calc Matrix.trace (symMatFun (deriv g) X hX * X)
              = Matrix.trace (symMatFun (deriv g) X hX * symMatFun id X hX) := by rw [← hXeq]
            _ = ∑ i : Fin N, deriv g (hX.eigenvalues i) * hX.eigenvalues i := by
                unfold symMatFun
                simp only [id_eq]
                change Matrix.trace ((U * Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * Uᵀ) *
                    (U * Matrix.diagonal (fun j => hX.eigenvalues j) * Uᵀ)) = _
                rw [show (U * Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * Uᵀ) *
                    (U * Matrix.diagonal (fun j => hX.eigenvalues j) * Uᵀ) =
                    U * (Matrix.diagonal (fun i => deriv g (hX.eigenvalues i)) * (Uᵀ * U) *
                      Matrix.diagonal (fun j => hX.eigenvalues j)) * Uᵀ by simp [Matrix.mul_assoc],
                  hUtU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
                  Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        rw [hmul]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hrow_sum i, one_mul]
      rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [Matrix.trace_sub, Matrix.trace_sub, htrY, htrX, htrD]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Scalar Taylor remainder: `|g y - g x - g' x (y - x)| ≤ M/2 * (y - x)²`.
  have htaylor : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |g y - g x - deriv g x * (y - x)| ≤ M / 2 * (y - x) ^ 2 := by
    intro x hx y hy
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
    have hg'1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
    have hftc : g y - g x - deriv g x * (y - x) =
        ∫ t in x..y, (deriv g t - deriv g x) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hg1.differentiable one_ne_zero t).hasDerivAt)
        ((hg'1.continuous).intervalIntegrable x y)
      rw [intervalIntegral.integral_sub (hg'1.continuous.intervalIntegrable x y)
        intervalIntegrable_const, h1]
      simp [smul_eq_mul]; ring
    rw [hftc]
    have hlin : ∀ t ∈ Set.uIcc x y, |deriv g t - deriv g x| ≤ M * |t - x| := fun t ht => by
      have hmem : t ∈ Set.Icc a b := by
        rcases le_total x y with hxy | hyx
        · rw [Set.uIcc_of_le hxy] at ht; exact ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
        · rw [Set.uIcc_of_ge hyx] at ht; exact ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv g) (f' := deriv (deriv g)) (s := Set.Icc a b)
        (fun s _ => (hg'1.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
        (fun s hs => by simpa [Real.norm_eq_abs] using hM s hs)
        (convex_Icc a b) hx hmem
      simpa [Real.norm_eq_abs] using hmv
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
    rcases le_total x y with hxy | hyx
    · calc |∫ t in x..y, (deriv g t - deriv g x)|
          ≤ ∫ t in x..y, |deriv g t - deriv g x| := by
              have h := intervalIntegral.norm_integral_le_integral_norm
                (f := fun t => deriv g t - deriv g x) (μ := volume) hxy
              simpa [Real.norm_eq_abs] using h
        _ ≤ ∫ t in x..y, M * (t - x) := by
              refine intervalIntegral.integral_mono_on hxy
                ((hg'1.continuous.sub continuous_const).abs.intervalIntegrable x y)
                ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable x y)
                fun t ht => by
                  simpa [abs_of_nonneg (sub_nonneg.mpr ht.1)] using
                    hlin t (by rwa [Set.uIcc_of_le hxy])
        _ = M / 2 * (y - x) ^ 2 := by
              have hd : ∀ t : ℝ, HasDerivAt (fun s => M / 2 * (s - x) ^ 2) (M * (t - x)) t :=
                fun t => by
                  have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := (hasDerivAt_id t).sub_const x
                  have hsq : HasDerivAt (fun s : ℝ => (s - x) ^ 2) (2 * (t - x)) t := by
                    have h := hsub.mul hsub
                    convert h using 1
                    · ext s; simp only [Pi.mul_apply]; ring
                    · ring
                  convert hsq.const_mul (M / 2) using 1; ring
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
                ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable x y)]
              ring
    · rw [intervalIntegral.integral_symm y x, abs_neg]
      calc |∫ t in y..x, (deriv g t - deriv g x)|
          ≤ ∫ t in y..x, |deriv g t - deriv g x| := by
              have h := intervalIntegral.norm_integral_le_integral_norm
                (f := fun t => deriv g t - deriv g x) (μ := volume) hyx
              simpa [Real.norm_eq_abs] using h
        _ ≤ ∫ t in y..x, M * (x - t) := by
              refine intervalIntegral.integral_mono_on hyx
                ((hg'1.continuous.sub continuous_const).abs.intervalIntegrable y x)
                ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable y x)
                fun t ht => by
                  have h := hlin t (by rwa [Set.uIcc_of_ge hyx])
                  rwa [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at h
        _ = M / 2 * (y - x) ^ 2 := by
              have hd : ∀ t : ℝ, HasDerivAt (fun s => -M / 2 * (x - s) ^ 2) (M * (x - t)) t :=
                fun t => by
                  have hsub : HasDerivAt (fun s : ℝ => x - s) (-1) t := (hasDerivAt_id t).const_sub x
                  have hsq : HasDerivAt (fun s : ℝ => (x - s) ^ 2) (-2 * (x - t)) t := by
                    have h := hsub.mul hsub
                    convert h using 1
                    · ext s; simp only [Pi.mul_apply]; ring
                    · ring
                  convert hsq.const_mul (-M / 2) using 1; ring
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
                ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable y x)]
              ring
  -- Express `frobNormSq (Y - X)` in mixed eigenbasis.
  have hnorm_eq : frobNormSq (Y - X) =
      ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 * (hY.eigenvalues j - hX.eigenvalues i) ^ 2 := by
    have hrot : Uᵀ * (Y - X) * V =
        W * Matrix.diagonal (fun j => hY.eigenvalues j) -
          Matrix.diagonal (fun i => hX.eigenvalues i) * W := by
      conv_lhs => rw [← symMatFun_id Y hY, ← symMatFun_id X hX]
      simp only [symMatFun, id_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      change Uᵀ * (V * (Matrix.diagonal (fun j => hY.eigenvalues j) * (Vᵀ * V))) -
          Uᵀ * (U * (Matrix.diagonal (fun i => hX.eigenvalues i) * (Uᵀ * V))) = _
      rw [show Uᵀ * (V * (Matrix.diagonal (fun j => hY.eigenvalues j) * (Vᵀ * V))) =
          Uᵀ * V * Matrix.diagonal (fun j => hY.eigenvalues j) * (Vᵀ * V) by simp [Matrix.mul_assoc],
        hVtV, Matrix.mul_one]
      rw [show Uᵀ * (U * (Matrix.diagonal (fun i => hX.eigenvalues i) * (Uᵀ * V))) =
          (Uᵀ * U) * (Matrix.diagonal (fun i => hX.eigenvalues i) * (Uᵀ * V)) by simp [Matrix.mul_assoc],
        hUtU, Matrix.one_mul]
    rw [← frobNormSq_orth_left hUU, ← frobNormSq_orth_right hVV, hrot, frobNormSq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [htr_eq, hnorm_eq]
  calc |∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 *
          (g (hY.eigenvalues j) - g (hX.eigenvalues i) -
            deriv g (hX.eigenvalues i) * (hY.eigenvalues j - hX.eigenvalues i))|
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          W i j ^ 2 * |g (hY.eigenvalues j) - g (hX.eigenvalues i) -
            deriv g (hX.eigenvalues i) * (hY.eigenvalues j - hX.eigenvalues i)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N,
          W i j ^ 2 * (M / 2 * (hY.eigenvalues j - hX.eigenvalues i) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (htaylor _ (hX_spec i) _ (hY_spec j)) (sq_nonneg _)
    _ = M / 2 * ∑ i : Fin N, ∑ j : Fin N,
          W i j ^ 2 * (hY.eigenvalues j - hX.eigenvalues i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

end DirichletHalfOrder
