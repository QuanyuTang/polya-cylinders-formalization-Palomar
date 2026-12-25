module

public import Mathlib.Analysis.Matrix.Spectrum
public import DirichletHalfOrder.MatrixAux
public import DirichletHalfOrder.MatrixCalc

/-!
# Matrix inequalities for the section argument (`lem:aux`, `lem:tests`, `lem:comm`)

This module lifts the scalar eigenvalue inequalities of `MatrixAux.lean` to real symmetric
`N × N` matrices via `Matrix.IsHermitian.spectral_theorem` (`symMatFun`):
* `bStarMat`, `eStarMat`, `dStarMat`, `JStarMat`: commuting functions of a symmetric matrix
  `M ⪰ I`.
* `aux_e_sq_add_b_sq`: `e² + b_*² = I`.
* `aux_b_mul_q_sub_J`: `b_* (q - J_*) = e d_* q` where `M = 2 q`.
* `aux_one_add_J_sq_le`: `I + J_*² ⪯ ω M`.
* `aux_nine_d_sq_q_sq_le`: `9 d_*² q² ⪯ q² + q`.
* `aux_Kb_add_bK_ge`: if `M K + K M ⪰ 2 Z Zᵀ + M Z Zᵀ M` and `2 K ⪰ π Z Zᵀ`, then
  `K b_* + b_* K ⪰ (ω² / β) Z Zᵀ`.
* `trace_mul_nonneg_of_posSemidef`, `trace_mul_le_of_posSemidef`.
* `comm_coeff_bounds`: rational coefficient bounds of `lem:comm`.
-/

@[expose] public section

open scoped BigOperators Matrix Real

namespace DirichletHalfOrder

/-- `tr (X * Y) ≥ 0` for real symmetric positive semidefinite matrices `X, Y`. -/
theorem trace_mul_nonneg_of_posSemidef {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace := by
  let hH : X.IsHermitian := hX.1
  let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hspec : X = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using h
  have hcyc : (X * Y).trace = (Matrix.diagonal hH.eigenvalues * (Uᵀ * Y * U)).trace := by
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal hH.eigenvalues * Uᵀ * Y).trace
        = (U * (Matrix.diagonal hH.eigenvalues * (Uᵀ * Y))).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hH.eigenvalues * (Uᵀ * Y) * U).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal hH.eigenvalues * (Uᵀ * Y * U)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.diagonal_mul]
  have hei : 0 ≤ hH.eigenvalues i := hX.eigenvalues_nonneg i
  have hdiag : 0 ≤ (Uᵀ * Y * U) i i := by
    have h := hY.dotProduct_mulVec_nonneg (fun j => U j i)
    have heq : (Uᵀ * Y * U) i i =
        star (fun j => U j i) ⬝ᵥ Y.mulVec (fun j => U j i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, star_trivial,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rwa [heq]
  exact mul_nonneg hei hdiag

/-- Monotonicity of trace pairing against a PSD matrix: `X ⪯ Y, D ⪰ 0 ⇒ tr(XD) ≤ tr(YD)`. -/
theorem trace_mul_le_of_posSemidef {N : ℕ} {X Y D : Matrix (Fin N) (Fin N) ℝ}
    (hXY : (Y - X).PosSemidef) (hD : D.PosSemidef) :
    (X * D).trace ≤ (Y * D).trace := by
  have h := trace_mul_nonneg_of_posSemidef hXY hD
  rw [Matrix.sub_mul, Matrix.trace_sub] at h
  linarith

theorem symMatFun_isSymm {N : ℕ} (g : ℝ → ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) : (symMatFun g M hM).IsSymm := by
  unfold symMatFun Matrix.IsSymm
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

theorem symMatFun_congr {N : ℕ} {g₁ g₂ : ℝ → ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (hg : ∀ i, g₁ (hM.eigenvalues i) = g₂ (hM.eigenvalues i)) :
    symMatFun g₁ M hM = symMatFun g₂ M hM := by
  unfold symMatFun; congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [hg i]
  · simp [hij]

theorem symMatFun_smul {N : ℕ} (c : ℝ) (g : ℝ → ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    c • symMatFun g M hM = symMatFun (fun t => c * g t) M hM := by
  unfold symMatFun
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem symMatFun_mul {N : ℕ} (g₁ g₂ : ℝ → ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    symMatFun g₁ M hM * symMatFun g₂ M hM = symMatFun (fun t => g₁ t * g₂ t) M hM := by
  unfold symMatFun
  set U : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  calc U * Matrix.diagonal (fun i => g₁ (hM.eigenvalues i)) * Uᵀ *
        (U * Matrix.diagonal (fun i => g₂ (hM.eigenvalues i)) * Uᵀ)
      = U * Matrix.diagonal (fun i => g₁ (hM.eigenvalues i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => g₂ (hM.eigenvalues i)) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => g₁ (hM.eigenvalues i)) *
          Matrix.diagonal (fun i => g₂ (hM.eigenvalues i))) * Uᵀ := by
        rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => g₁ (hM.eigenvalues i) * g₂ (hM.eigenvalues i)) * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

theorem symMatFun_add {N : ℕ} (g₁ g₂ : ℝ → ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    symMatFun g₁ M hM + symMatFun g₂ M hM = symMatFun (fun t => g₁ t + g₂ t) M hM := by
  unfold symMatFun
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]

theorem symMatFun_sub {N : ℕ} (g₁ g₂ : ℝ → ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    symMatFun g₁ M hM - symMatFun g₂ M hM = symMatFun (fun t => g₁ t - g₂ t) M hM := by
  unfold symMatFun
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

theorem symMatFun_const {N : ℕ} (c : ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    symMatFun (fun _ => c) M hM = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  unfold symMatFun
  have hUUt : (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using h
  have hd : Matrix.diagonal (fun _ : Fin N => c) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUt]

theorem symMatFun_posSemidef_of_nonneg {N : ℕ} (g : ℝ → ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (hg : ∀ i, 0 ≤ g (hM.eigenvalues i)) :
    (symMatFun g M hM).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (symMatFun_isSymm g hM).eq, fun x => ?_⟩
  unfold symMatFun
  set U : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  set y : Fin N → ℝ := Uᵀ.mulVec x
  have heq : star x ⬝ᵥ (U * Matrix.diagonal (fun i => g (hM.eigenvalues i)) * Uᵀ).mulVec x =
      ∑ i : Fin N, g (hM.eigenvalues i) * y i ^ 2 := by
    have h1 : (U * Matrix.diagonal (fun i => g (hM.eigenvalues i)) * Uᵀ).mulVec x =
        U.mulVec ((Matrix.diagonal (fun i => g (hM.eigenvalues i))).mulVec y) := by
      simp only [y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [h1]
    calc star x ⬝ᵥ U.mulVec ((Matrix.diagonal (fun i => g (hM.eigenvalues i))).mulVec y)
        = (Uᵀ.mulVec x) ⬝ᵥ (Matrix.diagonal (fun i => g (hM.eigenvalues i))).mulVec y := by
            rw [star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : Fin N, g (hM.eigenvalues i) * y i ^ 2 := by
            simp only [y, dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hg i) (sq_nonneg _)

/-- Auxiliary matrices of Lemma `lem:aux` defined via spectral calculus of `M`. -/
noncomputable def bStarMat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :=
  symMatFun bStar M hM

noncomputable def eStarMat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :=
  symMatFun eStar M hM

noncomputable def dStarMat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :=
  symMatFun dStar M hM

noncomputable def JStarMat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :=
  symMatFun JStar M hM

theorem aux_e_sq_add_b_sq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, 1 ≤ hM.eigenvalues i) :
    eStarMat hM * eStarMat hM + bStarMat hM * bStarMat hM = 1 := by
  unfold eStarMat bStarMat
  rw [symMatFun_mul, symMatFun_mul, symMatFun_add]
  have heq : symMatFun (fun t => eStar t * eStar t + bStar t * bStar t) M hM =
      symMatFun (fun _ => (1 : ℝ)) M hM :=
    symMatFun_congr hM fun i => by simpa only [sq] using eStar_sq_add_bStar_sq (heig i)
  rw [heq, symMatFun_const, one_smul]

theorem aux_b_mul_q_sub_J {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, 1 ≤ hM.eigenvalues i) :
    bStarMat hM * ((1 / 2 : ℝ) • M - JStarMat hM) =
      eStarMat hM * dStarMat hM * ((1 / 2 : ℝ) • M) := by
  have hq : (1 / 2 : ℝ) • M = symMatFun (fun t => t / 2) M hM := by
    conv_lhs => rw [← symMatFun_id M hM]
    rw [symMatFun_smul]
    exact symMatFun_congr hM fun i => by simp [id]; ring
  rw [hq]
  unfold bStarMat JStarMat eStarMat dStarMat
  rw [symMatFun_sub, symMatFun_mul, symMatFun_mul, symMatFun_mul]
  exact symMatFun_congr hM fun i => bStar_mul_JStar_eq (heig i)

theorem aux_one_add_J_sq_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, 1 ≤ hM.eigenvalues i) :
    (omegaC • M - (1 + JStarMat hM * JStarMat hM)).PosSemidef := by
  have h1 : omegaC • M = symMatFun (fun t => omegaC * t) M hM := by
    conv_lhs => rw [← symMatFun_id M hM]
    exact symMatFun_smul omegaC id hM
  have h2 : (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => 1) M hM := by
    rw [symMatFun_const, one_smul]
  rw [h1, h2]; unfold JStarMat
  rw [symMatFun_mul, symMatFun_add, symMatFun_sub]
  exact symMatFun_posSemidef_of_nonneg _ hM fun i => by
    have := one_add_JStar_sq_le (heig i); nlinarith

theorem aux_nine_d_sq_q_sq_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, 1 ≤ hM.eigenvalues i) :
    let q := (1 / 2 : ℝ) • M
    (q * q + q - (9 : ℝ) • (dStarMat hM * dStarMat hM * (q * q))).PosSemidef := by
  intro q
  have hq : q = symMatFun (fun t => t / 2) M hM := by
    change (1 / 2 : ℝ) • M = _
    conv_lhs => rw [← symMatFun_id M hM]
    rw [symMatFun_smul]
    exact symMatFun_congr hM fun i => by simp [id]; ring
  rw [hq]; unfold dStarMat
  rw [symMatFun_mul, symMatFun_add, symMatFun_mul, symMatFun_mul, symMatFun_smul, symMatFun_sub]
  exact symMatFun_posSemidef_of_nonneg _ hM fun i => by
    have := dStar_sq_bound (heig i); nlinarith

/-- Matrix inequality `K b_* + b_* K ⪰ (ω² / β) Z Zᵀ` from Lemma `lem:aux`. -/
theorem aux_Kb_add_bK_ge {N k : ℕ}
    (K M : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin k) ℝ)
    (hM : M.IsHermitian) (heig : ∀ i, 1 ≤ hM.eigenvalues i)
    (hKM1 : (M * K + K * M - (2 : ℝ) • (Z * Zᵀ) - M * (Z * Zᵀ) * M).PosSemidef)
    (hKM2 : ((2 : ℝ) • K - Real.pi • (Z * Zᵀ)).PosSemidef) :
    (K * bStarMat hM + bStarMat hM * K - (omegaC ^ 2 / betaC) • (Z * Zᵀ)).PosSemidef := by
  let B := symMatFun (fun t => (DstarC + t)⁻¹) M hM
  have hB_sym : B.IsSymm := symMatFun_isSymm _ hM
  have hb_eq : bStarMat hM = (30 : ℝ) • B := by
    unfold bStarMat B
    rw [symMatFun_smul]
    exact symMatFun_congr hM fun i => by unfold bStar; ring
  have hBM_id : B * (DstarC • (1 : Matrix (Fin N) (Fin N) ℝ) + M) = 1 := by
    have h1 : DstarC • (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => DstarC) M hM :=
      (symMatFun_const DstarC hM).symm
    have h2 : M = symMatFun id M hM := (symMatFun_id M hM).symm
    have hsum : DstarC • (1 : Matrix (Fin N) (Fin N) ℝ) + M =
        symMatFun (fun t => DstarC + id t) M hM := by
      rw [← symMatFun_add (fun _ => DstarC) id hM, ← h1, ← h2]
    rw [hsum]
    change symMatFun (fun t => (DstarC + t)⁻¹) M hM * symMatFun (fun t => DstarC + id t) M hM = 1
    rw [symMatFun_mul]
    have heq : symMatFun (fun t => (DstarC + t)⁻¹ * (DstarC + id t)) M hM =
        symMatFun (fun _ => (1 : ℝ)) M hM :=
      symMatFun_congr hM fun i => inv_mul_cancel₀ (by unfold DstarC; linarith [heig i])
    rw [heq, symMatFun_const, one_smul]
  have hMB_comm : M * B = B * M := by
    have h2 : M = symMatFun id M hM := (symMatFun_id M hM).symm
    conv_lhs => rw [h2]
    conv_rhs => rw [h2]
    change symMatFun id M hM * symMatFun (fun t => (DstarC + t)⁻¹) M hM =
      symMatFun (fun t => (DstarC + t)⁻¹) M hM * symMatFun id M hM
    rw [symMatFun_mul, symMatFun_mul]
    exact symMatFun_congr hM fun i => mul_comm _ _
  have hKB_id : K * B + B * K = B * ((2 * DstarC) • K + M * K + K * M) * B := by
    have hDB : DstarC • B + B * M = 1 := by
      have := hBM_id
      rwa [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at this
    have hDB' : DstarC • B + M * B = 1 := by rwa [hMB_comm]
    calc K * B + B * K
        = 1 * K * B + B * K * 1 := by simp
      _ = (DstarC • B + B * M) * K * B + B * K * (DstarC • B + M * B) := by rw [hDB, hDB']
      _ = B * ((2 * DstarC) • K + M * K + K * M) * B := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_assoc]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  set cstar : ℝ := DstarC * Real.pi + 2
  have hcstar_pos : 0 < cstar := by unfold cstar DstarC; positivity [Real.pi_pos]
  have hcore : ((2 * DstarC) • K + M * K + K * M - (cstar • (Z * Zᵀ) + M * (Z * Zᵀ) * M)).PosSemidef := by
    have heq : (2 * DstarC) • K + M * K + K * M - (cstar • (Z * Zᵀ) + M * (Z * Zᵀ) * M) =
        DstarC • ((2 : ℝ) • K - Real.pi • (Z * Zᵀ)) +
        (M * K + K * M - (2 : ℝ) • (Z * Zᵀ) - M * (Z * Zᵀ) * M) := by
      ext i j
      simp only [cstar, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (hKM2.smul (by unfold DstarC; norm_num)).add hKM1
  have hcoeff : omegaC ^ 2 / betaC ≤ 30 / (DstarC ^ 2 / cstar + 1) := by
    have hpi_lb : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h1 : 3.1415 * DstarC + 2 < cstar := by unfold cstar DstarC; linarith
    have h2 : DstarC ^ 2 / cstar + 1 ≤ DstarC ^ 2 / (3.1415 * DstarC + 2) + 1 := by
      gcongr; unfold DstarC; norm_num
    have h3 : 30 / (DstarC ^ 2 / (3.1415 * DstarC + 2) + 1) ≤ 30 / (DstarC ^ 2 / cstar + 1) := by
      gcongr
    exact aux_coeff_gt.le.trans h3
  have hK_sym : (K * bStarMat hM + bStarMat hM * K - (omegaC ^ 2 / betaC) • (Z * Zᵀ)).IsHermitian := by
    have hKS : K.IsHermitian := by
      have := hKM2.1
      have hZ : (Real.pi • (Z * Zᵀ)).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      have h2K : ((2 : ℝ) • K).IsHermitian := by
        have := this.add hZ
        simpa [sub_add_cancel] using this
      have h : ((1 / 2 : ℝ) • ((2 : ℝ) • K)).IsHermitian :=
        h2K.smul (IsSelfAdjoint.all (1 / 2 : ℝ))
      simpa [smul_smul] using h
    have hbH : (bStarMat hM).IsHermitian := by
      have h := (symMatFun_isSymm bStar hM).eq
      change (bStarMat hM)ᴴ = bStarMat hM
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, bStarMat] using h
    have hZ : ((omegaC ^ 2 / betaC) • (Z * Zᵀ)).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hKS.eq, hbH.eq, hZ.eq, add_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hK_sym, fun v => ?_⟩
  rw [hb_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hKB_id]
  set w : Fin N → ℝ := B.mulVec v
  set u1 : Fin k → ℝ := Zᵀ.mulVec w
  set u2 : Fin k → ℝ := Zᵀ.mulVec (M.mulVec w)
  have hZv : Zᵀ.mulVec v = DstarC • u1 + u2 := by
    have hv : v = (DstarC • (1 : Matrix (Fin N) (Fin N) ℝ) + M).mulVec w := by
      simp only [w, Matrix.mulVec_mulVec]
      have : (DstarC • (1 : Matrix (Fin N) (Fin N) ℝ) + M) * B = 1 := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hMB_comm]
        rwa [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hBM_id
      rw [this, Matrix.one_mulVec]
    conv_lhs => rw [hv]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul]
  have hquad_Z : ∀ (X : Matrix (Fin N) (Fin k) ℝ) (x : Fin N → ℝ),
      star x ⬝ᵥ (X * Xᵀ).mulVec x = ∑ j : Fin k, (Xᵀ.mulVec x j) ^ 2 := fun X x => by
    have hpull : star x ⬝ᵥ (X * Xᵀ).mulVec x = (Xᵀ.mulVec x) ⬝ᵥ (Xᵀ.mulVec x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hpull]; simp only [dotProduct, sq]
  have hcs : ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2 ≤
      (DstarC ^ 2 / cstar + 1) *
        (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    calc ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2
        = ∑ j : Fin k, (DstarC * u1 j + u2 j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [hZv]; simp [Pi.add_apply, Pi.smul_apply]
      _ ≤ ∑ j : Fin k, (DstarC ^ 2 / cstar + 1) * (cstar * u1 j ^ 2 + u2 j ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hnn := sq_nonneg (DstarC * u2 j - cstar * u1 j)
            have hpos : 0 < cstar := hcstar_pos
            have hexp : (DstarC ^ 2 / cstar + 1) * (cstar * u1 j ^ 2 + u2 j ^ 2) -
                (DstarC * u1 j + u2 j) ^ 2 =
                (DstarC * u2 j - cstar * u1 j) ^ 2 / cstar := by
              field_simp [hpos.ne']; ring
            linarith [div_nonneg hnn hpos.le]
  have hcore_w : cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2 ≤
      star w ⬝ᵥ ((2 * DstarC) • K + M * K + K * M).mulVec w := by
    have h := hcore.dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec, dotProduct_sub] at h
    have hrhs : star w ⬝ᵥ (cstar • (Z * Zᵀ) + M * (Z * Zᵀ) * M).mulVec w =
        cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2 := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hquad_Z Z w]
      congr 1
      have hM_sym : Mᵀ = M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
      have hMw : star w ⬝ᵥ (M * (Z * Zᵀ) * M).mulVec w =
          star (M.mulVec w) ⬝ᵥ (Z * Zᵀ).mulVec (M.mulVec w) := by
        rw [star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym]
      rw [hMw, hquad_Z Z (M.mulVec w)]
    linarith
  have hB_pull : star v ⬝ᵥ (B * ((2 * DstarC) • K + M * K + K * M) * B).mulVec v =
      star w ⬝ᵥ ((2 * DstarC) • K + M * K + K * M).mulVec w := by
    rw [star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_sym.eq]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hB_pull, hquad_Z Z v]
  have hden_pos : 0 < DstarC ^ 2 / cstar + 1 := by positivity
  have h30 : (omegaC ^ 2 / betaC) * (DstarC ^ 2 / cstar + 1) ≤ 30 :=
    (le_div_iff₀ hden_pos).mp hcoeff
  have h1 : (omegaC ^ 2 / betaC) * ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2 ≤
      30 * (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) := by
    calc (omegaC ^ 2 / betaC) * ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2
        ≤ (omegaC ^ 2 / betaC) *
            ((DstarC ^ 2 / cstar + 1) * (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by unfold omegaC betaC; positivity)
      _ = ((omegaC ^ 2 / betaC) * (DstarC ^ 2 / cstar + 1)) *
            (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) := by ring
      _ ≤ 30 * (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) :=
          mul_le_mul_of_nonneg_right h30 (by positivity)
  linarith

/-- Numerical bounds of Lemma `lem:comm` (`α = 2 / π`, `ω = 17/16`, `κ = 873/1000`). -/
theorem comm_coeff_bounds :
    (2 / Real.pi + 1 / 2) / 9 < 1 - kappaC ∧
    omegaC / 9 + 1 / 216 < 1 - kappaC := by
  unfold omegaC kappaC
  constructor
  · have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h1 : 2 / Real.pi < 2 / 3.1415 := by gcongr
    linarith
  · norm_num

end DirichletHalfOrder