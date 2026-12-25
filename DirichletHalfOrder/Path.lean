module

public import DirichletHalfOrder.PathBase

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Matrix InnerProductSpace Topology

namespace DirichletHalfOrder

section PathComplete

private lemma truncMat_congr {N : ℕ} {ρ : ℝ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    truncMat ρ A hA = truncMat ρ B hB := by subst h; rfl

private lemma KmatG_congr {N : ℕ} {A B G : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    KmatG A hA G = KmatG B hB G := by subst h; rfl

private lemma matM_congr {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    matM A hA = matM B hB := by subst h; rfl

set_option maxHeartbeats 800000 in
/-- Existence of a shooting matrix B and untruncated matrix path Tpath on [a, b]
for any η ∈ (0, min ℓmin (1/2)). -/
private theorem path_shooting_exists {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    (sys : AdmissibleSystem (m + 1) Ω)
    (R : ℝ) (hR1 : 1 ≤ R)
    (hsupp_u : ∀ j : Fin sys.N, ∀ t y, R ≤ ‖y‖ ∨ R ≤ |t| →
      uSlice (sys.u j) t y = 0 ∧ uSliceDt (sys.u j) t y = 0)
    (hG_cont : Continuous (fun t => toFrob (gramU sys.u t)))
    (MG : ℝ) (hMG_bd : ∀ t ∈ Set.Icc (-R - 1) (R + 1), frobNorm (gramU sys.u t) ≤ MG)
    (hgram0_cont : Continuous (fun t => toFrob (Matrix.of fun i j => ∫ y, uSlice (sys.u i) t y * uSlice (sys.u j) t y)))
    (η : ℝ) (hη_pos : 0 < η)
    (hη_lt_ℓ : η < (Finset.image sys.ℓ Finset.univ).min' (Finset.image_nonempty.mpr ⟨⟨0, sys.hN⟩, Finset.mem_univ _⟩))
    (hη_lt_half : η < 1 / 2) :
    let N := sys.N
    let Λ : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal sys.ℓ
    let a : ℝ := -R - 1
    let b : ℝ := R + 1
    let ℓN : ℝ := sys.ℓ ⟨N - 1, by have := sys.hN; omega⟩
    let R_max : ℝ := (8 * Real.pi / ℓN ^ 2) * ((N : ℝ) + (b - a) * Λ.trace) + 1
    let ρ : ℝ := Real.sqrt (1 - η ^ 2)
    ∃ (B : Matrix (Fin N) (Fin N) ℝ) (Tpath : ℝ → Matrix (Fin N) (Fin N) ℝ)
      (hTpath_h : ∀ t, (Tpath t).IsHermitian),
      IsLowerTri B ∧ frobNormSq B ≤ R_max ∧
      ContinuousOn (fun t => toFrob (Tpath t)) (Set.Icc a b) ∧
      Tpath a = ρ • 1 ∧ Tpath b = (-ρ) • 1 ∧
      (∀ t : ℝ, ∀ i : Fin N, |(hTpath_h t).eigenvalues i| ≤ ρ) ∧
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun s => toFrob (Tpath s))
          (toFrob ((2 / η) • (Λ - KmatG (Tpath t) (hTpath_h t) (B * gramU sys.u t * Bᵀ) - η • matM (Tpath t) (hTpath_h t))))
          (Set.Icc a b) t) ∧
      ContinuousOn (fun t => toFrob ((2 / η) • (Λ - KmatG (Tpath t) (hTpath_h t) (B * gramU sys.u t * Bᵀ) - η • matM (Tpath t) (hTpath_h t))))
        (Set.Icc a b) := by
  intro N Λ a b ℓN R_max ρ
  have hN1 : 1 ≤ N := sys.hN
  have hΛ_sym : Λ.IsSymm := Matrix.diagonal_transpose _
  have hℓ_pos : ∀ i : Fin N, 0 < sys.ℓ i := sys.ℓ_pos
  have hℓ_le1 : ∀ i : Fin N, sys.ℓ i ≤ 1 := fun i => (sys.ℓ_lt_one i).le
  set S_ℓ : Finset ℝ := Finset.image sys.ℓ Finset.univ
  have hS_ne : S_ℓ.Nonempty := Finset.image_nonempty.mpr ⟨(⟨0, hN1⟩ : Fin sys.N), Finset.mem_univ _⟩
  set ℓmin : ℝ := S_ℓ.min' hS_ne
  have hℓmin_pos : 0 < ℓmin := by
    have hmem := Finset.min'_mem S_ℓ hS_ne
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    change 0 < S_ℓ.min' hS_ne; rw [← hi]; exact hℓ_pos i
  have hℓmin_le : ∀ i : Fin N, ℓmin ≤ sys.ℓ i := fun i =>
    Finset.min'_le S_ℓ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hℓN_pos : 0 < ℓN := hℓ_pos _
  have hℓN_le : ∀ i : Fin N, ℓN ≤ sys.ℓ i := fun i => sys.ℓ_anti (by change i.val ≤ N - 1; omega)
  have hab : a ≤ b := by linarith
  have hba_pos : 0 < b - a := by linarith
  have hMG_nn : 0 ≤ MG := (Real.sqrt_nonneg _).trans (hMG_bd a ⟨le_rfl, hab⟩)
  have hG_end : ∀ t, t = a ∨ t = b → gramU sys.u t = 0 := fun t ht => by
    have hz : ∀ j y, uSlice (sys.u j) t y = 0 := fun j y =>
      (hsupp_u j t y (Or.inr (by
        rcases ht with rfl | rfl
        · rw [abs_of_neg (by linarith : a < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < b)]; linarith))).1
    ext i j; unfold gramU gramC; simp [hz, Ahat, fourierBar]
  have hR_max_pos : 0 < R_max := by
    have : 0 ≤ Λ.trace := Finset.sum_nonneg fun i _ => by
      dsimp only [Λ, Matrix.trace, Matrix.diag]; rw [Matrix.diagonal_apply_eq]; exact (hℓ_pos i).le
    positivity [Real.pi_pos]
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith)
  have hρ_lt1 : ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hρ_sq : ρ ^ 2 = 1 - η ^ 2 := Real.sq_sqrt (by nlinarith)
  have hη_Mρ : η * (Real.sqrt (1 - ρ ^ 2))⁻¹ = 1 := by
    rw [show 1 - ρ ^ 2 = η ^ 2 by linarith, Real.sqrt_sq hη_pos.le, mul_inv_cancel₀ hη_pos.ne']
  set cap : ℝ := truncCap ρ
  have hcap_pos : 0 < cap := truncCap_pos hρ_pos
  have hcap_lt1 : cap < 1 := truncCap_lt_one hρ_lt1
  have h1c : 0 < 1 - cap ^ 2 := by nlinarith
  -- Truncated ODE vector field `odeF B t v = (2 / η) * (Λ - KmatG (truncMat ρ (symPart v)) (B * gramU u t * Bᵀ) - η * matM (truncMat ρ (symPart v)))`.
  let odeF (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (v : FrobSpace N) : FrobSpace N :=
    let S := symPart (ofFrob v)
    let hS := symPart_isHermitian (ofFrob v)
    let Th := truncMat ρ S hS
    let hTh := truncMat_isHermitian ρ S hS
    toFrob ((2 / η) • (Λ - KmatG Th hTh (B * gramU sys.u t * Bᵀ) - η • matM Th hTh))
  -- Global bound and Lipschitz constant for `odeF B` on `[a, b]`.
  set LM : ℝ := (1 - cap ^ 2) ^ (-(3 : ℝ) / 2)
  set LK1 : ℝ := (2 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2)
  set LK2 : ℝ := (8 / Real.pi) * ((N : ℝ) / (1 - cap ^ 2) ^ 2) * (Real.sqrt N / (1 - cap ^ 2))
  have hodeF_lip : ∀ B t, t ∈ Set.Icc a b → ∀ u v : FrobSpace N,
      ‖odeF B t u - odeF B t v‖ ≤ (2 / η) * (LK2 * (frobNormSq B * MG) + η * LM) * ‖u - v‖ := fun B t ht u v => by
    have hG_norm : frobNorm (B * gramU sys.u t * Bᵀ) ≤ frobNormSq B * MG := by
      have hmul : ∀ X Y : Matrix (Fin N) (Fin N) ℝ, frobNorm (X * Y) ≤ frobNorm X * frobNorm Y := fun X Y => by
        unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
        exact Real.sqrt_le_sqrt (by simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le X Y)
      have hBt : frobNorm Bᵀ = frobNorm B := by
        unfold frobNorm
        congr 1; exact (frobNormSq_eq_sum Bᵀ).trans ((Finset.sum_comm).trans (frobNormSq_eq_sum B).symm)
      calc frobNorm (B * gramU sys.u t * Bᵀ)
          ≤ frobNorm B * frobNorm (gramU sys.u t) * frobNorm Bᵀ :=
            (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (Real.sqrt_nonneg _))
        _ = frobNorm B ^ 2 * frobNorm (gramU sys.u t) := by rw [hBt]; ring
        _ = frobNormSq B * frobNorm (gramU sys.u t) := by rw [frobNorm, Real.sq_sqrt (frobNormSq_nonneg _)]
        _ ≤ frobNormSq B * MG := mul_le_mul_of_nonneg_left (hMG_bd t ht) (frobNormSq_nonneg _)
    set Su := symPart (ofFrob u); set Sv := symPart (ofFrob v)
    have hSu := symPart_isHermitian (ofFrob u); have hSv := symPart_isHermitian (ofFrob v)
    set Tu := truncMat ρ Su hSu; set Tv := truncMat ρ Sv hSv
    have hTu := truncMat_isHermitian ρ Su hSu; have hTv := truncMat_isHermitian ρ Sv hSv
    have hsub_eq : odeF B t u - odeF B t v =
        toFrob ((2 / η) • (-(KmatG Tu hTu (B * gramU sys.u t * Bᵀ) - KmatG Tv hTv (B * gramU sys.u t * Bᵀ)) -
          η • (matM Tu hTu - matM Tv hTv))) := by
      ext ⟨i, j⟩; dsimp only [odeF, toFrob, Su, Sv, Tu, Tv]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul, PiLp.sub_apply]; ring
    rw [hsub_eq, norm_toFrob]
    have hsm : ∀ (c : ℝ) (X : Matrix (Fin N) (Fin N) ℝ), frobNorm (c • X) = |c| * frobNorm X := fun c X => by
      rw [← norm_toFrob, ← norm_toFrob, show toFrob (c • X) = c • toFrob X by ext ⟨i, j⟩; simp [toFrob],
        norm_smul, Real.norm_eq_abs]
    have htri : ∀ X Y : Matrix (Fin N) (Fin N) ℝ, frobNorm (-X - Y) ≤ frobNorm X + frobNorm Y := fun X Y => by
      rw [← norm_toFrob, ← norm_toFrob, ← norm_toFrob]
      calc ‖toFrob (-X - Y)‖ = ‖-(toFrob X) + -(toFrob Y)‖ := by congr 1
        _ ≤ ‖-(toFrob X)‖ + ‖-(toFrob Y)‖ := norm_add_le _ _
        _ = ‖toFrob X‖ + ‖toFrob Y‖ := by rw [norm_neg, norm_neg]
    have hK_d := frobNorm_KmatG_sub_le hcap_pos.le hcap_lt1 Tu Tv hTu hTv
      (truncMat_spec_le hρ_pos hρ_lt1 Su hSu) (truncMat_spec_le hρ_pos hρ_lt1 Sv hSv)
      (B * gramU sys.u t * Bᵀ) (B * gramU sys.u t * Bᵀ)
    rw [sub_self, show frobNorm (0 : Matrix (Fin N) (Fin N) ℝ) = 0 by
      unfold frobNorm; rw [frobNormSq_eq_sum]; simp, mul_zero, zero_add] at hK_d
    have hT_lip : frobNorm (Tu - Tv) ≤ ‖u - v‖ :=
      (truncMat_lip hρ_pos hρ_lt1 Su Sv hSu hSv).trans (by
        rw [show Su - Sv = symPart (ofFrob u - ofFrob v) from symPart_sub _ _, norm_sub_ofFrob]
        exact frobNorm_symPart_le _)
    have hM_d : frobNorm (matM Tu hTu - matM Tv hTv) ≤ LM * ‖u - v‖ :=
      (matM_trunc_lip hρ_pos hρ_lt1 Su Sv hSu hSv).trans (mul_le_mul_of_nonneg_left (by
        rw [show Su - Sv = symPart (ofFrob u - ofFrob v) from symPart_sub _ _, norm_sub_ofFrob]
        exact frobNorm_symPart_le _) (Real.rpow_nonneg h1c.le _))
    rw [hsm, abs_of_pos (div_pos two_pos hη_pos)]
    have htri' := htri (KmatG Tu hTu (B * gramU sys.u t * Bᵀ) - KmatG Tv hTv (B * gramU sys.u t * Bᵀ))
      (η • (matM Tu hTu - matM Tv hTv))
    rw [hsm, abs_of_pos hη_pos] at htri'
    have h1 := hK_d.trans (mul_le_mul (mul_le_mul_of_nonneg_left hG_norm (by positivity)) hT_lip (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg (frobNormSq_nonneg B) hMG_nn)))
    have h2 := mul_le_mul_of_nonneg_left hM_d hη_pos.le
    calc (2 / η) * frobNorm (-(KmatG Tu hTu (B * gramU sys.u t * Bᵀ) - KmatG Tv hTv (B * gramU sys.u t * Bᵀ)) -
            η • (matM Tu hTu - matM Tv hTv))
        ≤ (2 / η) * (frobNorm (KmatG Tu hTu (B * gramU sys.u t * Bᵀ) - KmatG Tv hTv (B * gramU sys.u t * Bᵀ)) +
            η * frobNorm (matM Tu hTu - matM Tv hTv)) :=
          mul_le_mul_of_nonneg_left htri' (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_pos.le)
      _ ≤ (2 / η) * (LK2 * (frobNormSq B * MG) * ‖u - v‖ + η * (LM * ‖u - v‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_pos.le)
      _ = (2 / η) * (LK2 * (frobNormSq B * MG) + η * LM) * ‖u - v‖ := by ring
  have hodeF_bd : ∀ B t, t ∈ Set.Icc a b → ∀ v : FrobSpace N,
      ‖odeF B t v‖ ≤ (2 / η) * (frobNorm Λ + LK1 * (frobNormSq B * MG) + η * (Real.sqrt N / Real.sqrt (1 - cap ^ 2))) :=
    fun B t ht v => by
      set S := symPart (ofFrob v); have hS := symPart_isHermitian (ofFrob v)
      set Th := truncMat ρ S hS; have hTh := truncMat_isHermitian ρ S hS
      have hG_norm : frobNorm (B * gramU sys.u t * Bᵀ) ≤ frobNormSq B * MG := by
        have hmul : ∀ X Y : Matrix (Fin N) (Fin N) ℝ, frobNorm (X * Y) ≤ frobNorm X * frobNorm Y := fun X Y => by
          unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
          exact Real.sqrt_le_sqrt (by simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le X Y)
        have hBt : frobNorm Bᵀ = frobNorm B := by
          unfold frobNorm
          congr 1; exact (frobNormSq_eq_sum Bᵀ).trans ((Finset.sum_comm).trans (frobNormSq_eq_sum B).symm)
        calc frobNorm (B * gramU sys.u t * Bᵀ)
            ≤ frobNorm B * frobNorm (gramU sys.u t) * frobNorm Bᵀ :=
              (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (Real.sqrt_nonneg _))
          _ = frobNormSq B * frobNorm (gramU sys.u t) := by
              rw [hBt, mul_right_comm, ← sq, frobNorm, Real.sq_sqrt (frobNormSq_nonneg _)]
          _ ≤ frobNormSq B * MG := mul_le_mul_of_nonneg_left (hMG_bd t ht) (frobNormSq_nonneg _)
      have hK_bd := (frobNorm_KmatG_le hcap_pos.le hcap_lt1 Th hTh (truncMat_spec_le hρ_pos hρ_lt1 S hS)
        (B * gramU sys.u t * Bᵀ)).trans (mul_le_mul_of_nonneg_left hG_norm (by positivity))
      have hM_bd : frobNorm (matM Th hTh) ≤ Real.sqrt N / Real.sqrt (1 - cap ^ 2) := by
        have hsq := frobNormSq_symMatFun (fun x => (Real.sqrt (1 - x ^ 2))⁻¹) Th hTh
        have hle : frobNormSq (matM Th hTh) ≤ (N : ℝ) / (1 - cap ^ 2) := by
          change frobNormSq (symMatFun (fun x => (Real.sqrt (1 - x ^ 2))⁻¹) Th hTh) ≤ _
          rw [hsq]
          calc ∑ i : Fin N, (Real.sqrt (1 - hTh.eigenvalues i ^ 2))⁻¹ ^ 2
              ≤ ∑ _i : Fin N, (1 - cap ^ 2)⁻¹ := Finset.sum_le_sum fun i _ => by
                have hi := abs_le.mp (truncMat_spec_le hρ_pos hρ_lt1 S hS i)
                rw [inv_pow, Real.sq_sqrt (by nlinarith [hi.1, hi.2])]
                exact inv_anti₀ h1c (by nlinarith [hi.1, hi.2])
            _ = (N : ℝ) / (1 - cap ^ 2) := by simp [div_eq_mul_inv]
        have := Real.sqrt_le_sqrt hle
        rwa [Real.sqrt_div (Nat.cast_nonneg _)] at this
      have hsm : ∀ (c : ℝ) (X : Matrix (Fin N) (Fin N) ℝ), ‖toFrob (c • X)‖ = |c| * frobNorm X := fun c X => by
        rw [show toFrob (c • X) = c • toFrob X by ext ⟨i, j⟩; simp [toFrob], norm_smul, Real.norm_eq_abs, norm_toFrob]
      dsimp only [odeF]; rw [hsm, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ‖toFrob (Λ - KmatG Th hTh (B * gramU sys.u t * Bᵀ) - η • matM Th hTh)‖ ≤
          frobNorm Λ + frobNorm (KmatG Th hTh (B * gramU sys.u t * Bᵀ)) + η * frobNorm (matM Th hTh) := by
        calc ‖toFrob (Λ - KmatG Th hTh (B * gramU sys.u t * Bᵀ) - η • matM Th hTh)‖
            = ‖(toFrob Λ - toFrob (KmatG Th hTh (B * gramU sys.u t * Bᵀ))) - η • toFrob (matM Th hTh)‖ := by rfl
          _ ≤ ‖toFrob Λ - toFrob (KmatG Th hTh (B * gramU sys.u t * Bᵀ))‖ + ‖η • toFrob (matM Th hTh)‖ :=
                norm_sub_le _ _
          _ ≤ (‖toFrob Λ‖ + ‖toFrob (KmatG Th hTh (B * gramU sys.u t * Bᵀ))‖) + |η| * ‖toFrob (matM Th hTh)‖ :=
                add_le_add (norm_sub_le _ _) (by rw [norm_smul, Real.norm_eq_abs])
          _ = frobNorm Λ + frobNorm (KmatG Th hTh (B * gramU sys.u t * Bᵀ)) + η * frobNorm (matM Th hTh) := by
                rw [abs_of_pos hη_pos, norm_toFrob, norm_toFrob, norm_toFrob]
      have hM_bd' := mul_le_mul_of_nonneg_left hM_bd hη_pos.le
      rw [← norm_toFrob]
      exact h1.trans (add_le_add (add_le_add le_rfl hK_bd) hM_bd')
  have hodeF_cont : ∀ B, Continuous (odeF B).uncurry := fun B => by
    refine continuous_iff_continuousAt.mpr fun ⟨t0, v0⟩ => ?_
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    -- Continuity in `v` (Lipschitz) and `t` (via `frobNorm_KmatG_sub_le` + `hG_cont`).
    have hcont_t : ContinuousAt (fun t => odeF B t v0) t0 := by
      refine Metric.continuousAt_iff.mpr fun δ hδ => ?_
      have hcG : Continuous (fun t => toFrob (B * gramU sys.u t * Bᵀ)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp (continuous_pi fun p => by
          have heq : (fun t => (B * gramU sys.u t * Bᵀ) p.1 p.2) =
              fun t => ∑ k, (∑ l, B p.1 l * gramU sys.u t l k) * B p.2 k :=
            funext fun t => by simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [heq]
          exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ =>
            continuous_const.mul ((EuclideanSpace.proj (l, k)).continuous.comp hG_cont)).mul continuous_const)
      obtain ⟨r, hr, hrt⟩ := Metric.continuousAt_iff.mp hcG.continuousAt (δ / ((2 / η) * LK1 + 1)) (by positivity)
      refine ⟨r, hr, fun {t} ht => ?_⟩
      set S0 := symPart (ofFrob v0); have hS0 := symPart_isHermitian (ofFrob v0)
      set T0 := truncMat ρ S0 hS0; have hT0 := truncMat_isHermitian ρ S0 hS0
      have hd : dist (odeF B t v0) (odeF B t0 v0) =
          (2 / η) * frobNorm (KmatG T0 hT0 (B * gramU sys.u t * Bᵀ) - KmatG T0 hT0 (B * gramU sys.u t0 * Bᵀ)) := by
        rw [dist_eq_norm, show odeF B t v0 - odeF B t0 v0 =
          (-(2 / η)) • toFrob (KmatG T0 hT0 (B * gramU sys.u t * Bᵀ) - KmatG T0 hT0 (B * gramU sys.u t0 * Bᵀ)) by
            ext ⟨i, j⟩; simp [odeF, toFrob, S0, T0]; ring,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), norm_toFrob]
      rw [hd]
      have hK := frobNorm_KmatG_sub_le hcap_pos.le hcap_lt1 T0 T0 hT0 hT0
        (truncMat_spec_le hρ_pos hρ_lt1 S0 hS0) (truncMat_spec_le hρ_pos hρ_lt1 S0 hS0)
        (B * gramU sys.u t * Bᵀ) (B * gramU sys.u t0 * Bᵀ)
      rw [sub_self, show frobNorm (0 : Matrix (Fin N) (Fin N) ℝ) = 0 by
        unfold frobNorm; rw [frobNormSq_eq_sum]; simp, mul_zero, add_zero] at hK
      have hg := hrt ht; rw [dist_eq_norm, norm_sub_ofFrob, ofFrob_toFrob, ofFrob_toFrob] at hg
      calc (2 / η) * frobNorm (KmatG T0 hT0 (B * gramU sys.u t * Bᵀ) - KmatG T0 hT0 (B * gramU sys.u t0 * Bᵀ))
          ≤ (2 / η) * LK1 * frobNorm (B * gramU sys.u t * Bᵀ - B * gramU sys.u t0 * Bᵀ) := by
              have hmul := mul_le_mul_of_nonneg_left hK (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_pos.le)
              exact hmul.trans_eq (by ring)
        _ < ((2 / η) * LK1 + 1) * (δ / ((2 / η) * LK1 + 1)) := by
              have hnn : 0 ≤ (2 / η) * LK1 := by positivity
              have hfg : 0 ≤ frobNorm (B * gramU sys.u t * Bᵀ - B * gramU sys.u t0 * Bᵀ) := Real.sqrt_nonneg _
              nlinarith
        _ = δ := mul_div_cancel₀ δ (by positivity)
    obtain ⟨r1, hr1, hr1'⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (by linarith)
    set MG_loc : ℝ := max MG (frobNorm (gramU sys.u t0))
    have hcG_s := continuous_iff_continuousAt.mpr fun t =>
      (hG_cont.continuousAt : ContinuousAt (fun s => toFrob (gramU sys.u s)) t)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.mp hcG_s.continuousAt 1 zero_lt_one
    set L_loc : ℝ := (2 / η) * (LK2 * (frobNormSq B * (MG_loc + 1)) + η * LM)
    refine ⟨min (min r1 r2) (ε / (2 * (L_loc + 1))), by
      have hMGl : 0 ≤ MG_loc + 1 := by linarith [le_max_left MG (frobNorm (gramU sys.u t0)), hMG_nn]
      positivity [frobNormSq_nonneg B], fun {p} hp => ?_⟩
    have hpt : dist p.1 t0 < min r1 r2 := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hp) (min_le_left _ _)
    have hpv : dist p.2 v0 < ε / (2 * (L_loc + 1)) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hp) (min_le_right _ _)
    have hGp : frobNorm (gramU sys.u p.1) ≤ MG_loc + 1 := by
      have hg := hr2' (lt_of_lt_of_le hpt (min_le_right _ _))
      rw [dist_eq_norm, norm_sub_ofFrob, ofFrob_toFrob, ofFrob_toFrob] at hg
      have htri : frobNorm (gramU sys.u p.1) ≤ frobNorm (gramU sys.u t0) + frobNorm (gramU sys.u p.1 - gramU sys.u t0) := by
        have h := norm_add_le (toFrob (gramU sys.u t0)) (toFrob (gramU sys.u p.1 - gramU sys.u t0))
        rw [norm_toFrob, norm_toFrob,
          show toFrob (gramU sys.u t0) + toFrob (gramU sys.u p.1 - gramU sys.u t0) = toFrob (gramU sys.u p.1) by
            ext ⟨i, j⟩; simp [toFrob], norm_toFrob] at h
        exact h
      linarith [le_max_right MG (frobNorm (gramU sys.u t0))]
    have hlip_p : dist (odeF B p.1 p.2) (odeF B p.1 v0) ≤ L_loc * dist p.2 v0 := by
      have hmul : ∀ X Y : Matrix (Fin N) (Fin N) ℝ, frobNorm (X * Y) ≤ frobNorm X * frobNorm Y := fun X Y => by
        unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
        exact Real.sqrt_le_sqrt (by simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le X Y)
      have hBt : frobNorm Bᵀ = frobNorm B := by
        unfold frobNorm
        congr 1; exact (frobNormSq_eq_sum Bᵀ).trans ((Finset.sum_comm).trans (frobNormSq_eq_sum B).symm)
      have hGn : frobNorm (B * gramU sys.u p.1 * Bᵀ) ≤ frobNormSq B * (MG_loc + 1) := by
        calc _ ≤ frobNorm B * frobNorm (gramU sys.u p.1) * frobNorm Bᵀ :=
              (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) (Real.sqrt_nonneg _))
          _ = frobNormSq B * frobNorm (gramU sys.u p.1) := by
              rw [hBt, mul_right_comm, ← sq, frobNorm, Real.sq_sqrt (frobNormSq_nonneg _)]
          _ ≤ frobNormSq B * (MG_loc + 1) := mul_le_mul_of_nonneg_left hGp (frobNormSq_nonneg _)
      set Su := symPart (ofFrob p.2); set Sv := symPart (ofFrob v0)
      have hSu := symPart_isHermitian (ofFrob p.2); have hSv := symPart_isHermitian (ofFrob v0)
      set Tu := truncMat ρ Su hSu; set Tv := truncMat ρ Sv hSv
      have hTu := truncMat_isHermitian ρ Su hSu; have hTv := truncMat_isHermitian ρ Sv hSv
      rw [dist_eq_norm, dist_eq_norm, show odeF B p.1 p.2 - odeF B p.1 v0 =
        (2 / η) • toFrob (-(KmatG Tu hTu (B * gramU sys.u p.1 * Bᵀ) - KmatG Tv hTv (B * gramU sys.u p.1 * Bᵀ)) -
          η • (matM Tu hTu - matM Tv hTv)) by
            ext ⟨i, j⟩; dsimp only [odeF, toFrob, Su, Sv, Tu, Tv]
            simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply]; ring,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hη_pos), norm_toFrob]
      have htri : ∀ X Y : Matrix (Fin N) (Fin N) ℝ, frobNorm (-X - Y) ≤ frobNorm X + frobNorm Y := fun X Y => by
        rw [← norm_toFrob, ← norm_toFrob, ← norm_toFrob]
        calc _ = ‖-(toFrob X) + -(toFrob Y)‖ := by congr 1
          _ ≤ ‖toFrob X‖ + ‖toFrob Y‖ := (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
      have hK_d := frobNorm_KmatG_sub_le hcap_pos.le hcap_lt1 Tu Tv hTu hTv
        (truncMat_spec_le hρ_pos hρ_lt1 Su hSu) (truncMat_spec_le hρ_pos hρ_lt1 Sv hSv)
        (B * gramU sys.u p.1 * Bᵀ) (B * gramU sys.u p.1 * Bᵀ)
      rw [sub_self, show frobNorm (0 : Matrix (Fin N) (Fin N) ℝ) = 0 by
        unfold frobNorm; rw [frobNormSq_eq_sum]; simp, mul_zero, zero_add] at hK_d
      have hT_lip : frobNorm (Tu - Tv) ≤ ‖p.2 - v0‖ :=
        (truncMat_lip hρ_pos hρ_lt1 Su Sv hSu hSv).trans (by
          rw [show Su - Sv = symPart (ofFrob p.2 - ofFrob v0) from symPart_sub _ _, norm_sub_ofFrob]
          exact frobNorm_symPart_le _)
      have hM_d : frobNorm (matM Tu hTu - matM Tv hTv) ≤ LM * ‖p.2 - v0‖ :=
        (matM_trunc_lip hρ_pos hρ_lt1 Su Sv hSu hSv).trans (mul_le_mul_of_nonneg_left (by
          rw [show Su - Sv = symPart (ofFrob p.2 - ofFrob v0) from symPart_sub _ _, norm_sub_ofFrob]
          exact frobNorm_symPart_le _) (Real.rpow_nonneg h1c.le _))
      have hsm : ∀ (c : ℝ) (X : Matrix (Fin N) (Fin N) ℝ), frobNorm (c • X) = |c| * frobNorm X := fun c X => by
        rw [← norm_toFrob, ← norm_toFrob, show toFrob (c • X) = c • toFrob X by ext ⟨i, j⟩; simp [toFrob],
          norm_smul, Real.norm_eq_abs]
      have hM_d' : η * frobNorm (matM Tu hTu - matM Tv hTv) ≤ η * (LM * ‖p.2 - v0‖) :=
        mul_le_mul_of_nonneg_left hM_d hη_pos.le
      have hK_d' : frobNorm (KmatG Tu hTu (B * gramU sys.u p.1 * Bᵀ) - KmatG Tv hTv (B * gramU sys.u p.1 * Bᵀ)) ≤
          LK2 * (frobNormSq B * (MG_loc + 1)) * ‖p.2 - v0‖ :=
        hK_d.trans (mul_le_mul (mul_le_mul_of_nonneg_left hGn (by positivity)) hT_lip (Real.sqrt_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg (frobNormSq_nonneg B) (by positivity [hMG_nn]))))
      have h1 : frobNorm (-(KmatG Tu hTu (B * gramU sys.u p.1 * Bᵀ) - KmatG Tv hTv (B * gramU sys.u p.1 * Bᵀ)) -
            η • (matM Tu hTu - matM Tv hTv)) ≤
          LK2 * (frobNormSq B * (MG_loc + 1)) * ‖p.2 - v0‖ + η * (LM * ‖p.2 - v0‖) :=
        (htri _ _).trans (by rw [hsm, abs_of_pos hη_pos]; exact add_le_add hK_d' hM_d')
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_pos.le)
      dsimp only [L_loc]; linarith
    have hL_nn : 0 ≤ L_loc := by
      have hMGl : 0 ≤ MG_loc + 1 := by linarith [le_max_left MG (frobNorm (gramU sys.u t0))]
      positivity [frobNormSq_nonneg B]
    calc dist (odeF B p.1 p.2) (odeF B t0 v0)
        ≤ dist (odeF B p.1 p.2) (odeF B p.1 v0) + dist (odeF B p.1 v0) (odeF B t0 v0) := dist_triangle _ _ _
      _ < L_loc * (ε / (2 * (L_loc + 1))) + ε / 2 := add_lt_add_of_le_of_lt
          (hlip_p.trans (mul_le_mul_of_nonneg_left hpv.le hL_nn))
          (hr1' (lt_of_lt_of_le hpt (min_le_left _ _)))
      _ < ε / 2 + ε / 2 := by
          gcongr; rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      _ = ε := add_halves ε
  -- Existence & uniqueness of `T_B` on `[a, b]`!
  have hsol_ex : ∀ B : Matrix (Fin N) (Fin N) ℝ,
      ∃ u : ℝ → FrobSpace N, ContinuousOn u (Set.Icc a b) ∧ u a = toFrob (ρ • 1) ∧
        (∀ t ∈ Set.Icc a b, u t = toFrob (ρ • 1) + ∫ s in a..t, odeF B s (u s)) ∧
        (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (odeF B t (u t)) (Set.Icc a b) t) := fun B =>
    ode_exists hab (by positivity [frobNormSq_nonneg B, hMG_nn, show 0 ≤ frobNorm Λ from Real.sqrt_nonneg _])
      (by positivity [frobNormSq_nonneg B, hMG_nn]) (toFrob (ρ • 1))
      (hodeF_cont B) (hodeF_bd B) (hodeF_lip B)
  choose Tsol hT_cont hT_init hT_eq hT_deriv using hsol_ex
  have hT_sym : ∀ B, ∀ t ∈ Set.Icc a b, (ofFrob (Tsol B t)).IsSymm := fun B => by
    let u_tr (t : ℝ) : FrobSpace N := toFrob (ofFrob (Tsol B t))ᵀ
    have htr_cont : ContinuousOn u_tr (Set.Icc a b) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun ⟨i, j⟩ => (EuclideanSpace.proj (j, i)).continuous.comp_continuousOn (hT_cont B))
    have hode_tr : ∀ t v, odeF B t (toFrob (ofFrob v)ᵀ) = toFrob (ofFrob (odeF B t v))ᵀ := fun t v => by
      have hsym_p : symPart (ofFrob v)ᵀ = symPart (ofFrob v) := by
        ext i j; simp [symPart]; ring
      have hBG_s : (B * gramU sys.u t * Bᵀ).IsSymm := by
        change (B * gramU sys.u t * Bᵀ)ᵀ = B * gramU sys.u t * Bᵀ
        have hGs : (gramU sys.u t)ᵀ = gramU sys.u t := (gramC_isSymm _).eq
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGs, Matrix.mul_assoc]
      have hF_s : (ofFrob (odeF B t v)).IsSymm := by
        dsimp only [odeF]; rw [ofFrob_toFrob]
        have hK_s := KmatG_isSymm (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
          (truncMat_isHermitian _ _ _) hBG_s
        have hM_s := symMatFun_isSymm (fun x => (Real.sqrt (1 - x ^ 2))⁻¹)
          (truncMat_isHermitian ρ (symPart (ofFrob v)) (symPart_isHermitian _))
        change (matM _ _).IsSymm at hM_s
        ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        rw [hΛ_sym.apply j i, hK_s.apply j i, hM_s.apply j i]
      ext ⟨i, j⟩
      have hfeq : ofFrob (odeF B t (toFrob (ofFrob v)ᵀ)) = ofFrob (odeF B t v) := by
        dsimp only [odeF]; rw [ofFrob_toFrob, ofFrob_toFrob]
        have hK_eq : KmatG (truncMat ρ (symPart (ofFrob v)ᵀ) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) =
          KmatG (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) := by
          congr 2
        have hM_eq : matM (truncMat ρ (symPart (ofFrob v)ᵀ) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) =
          matM (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) := by
          congr 2
        rw [hK_eq, hM_eq, ofFrob_toFrob]
      change (ofFrob (odeF B t (toFrob (ofFrob v)ᵀ))) i j = (ofFrob (odeF B t v)) j i
      rw [hfeq]; exact (congrFun (congrFun hF_s.eq i) j).symm
    have htr_eq : ∀ t ∈ Set.Icc a b, u_tr t = u_tr a + ∫ s in a..t, odeF B s (u_tr s) := fun t ht => by
      let trL : FrobSpace N →L[ℝ] FrobSpace N :=
        { toFun := fun v => toFrob (ofFrob v)ᵀ
          map_add' := fun x y => by ext ⟨i, j⟩; simp [toFrob, ofFrob]
          map_smul' := fun c x => by ext ⟨i, j⟩; simp [toFrob, ofFrob]
          cont := (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp
            (continuous_pi fun ⟨i, j⟩ => (EuclideanSpace.proj (j, i)).continuous) }
      have hint_T : IntervalIntegrable (fun s => odeF B s (Tsol B s)) volume a t :=
        (((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))).mono
          (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
      have h1 := congrArg trL (hT_eq B t ht)
      rw [map_add, (trL.intervalIntegral_comp_comm hint_T).symm] at h1
      have h2 : trL (toFrob (ρ • 1)) = u_tr a := by
        rw [show u_tr a = trL (Tsol B a) from rfl, hT_init B]
      have h3 : (∫ s in a..t, trL (odeF B s (Tsol B s))) = ∫ s in a..t, odeF B s (u_tr s) :=
        intervalIntegral.integral_congr fun s _ => (hode_tr s (Tsol B s)).symm
      rw [h2, h3] at h1; exact h1
    have hT_eq' : ∀ t ∈ Set.Icc a b, Tsol B t = Tsol B a + ∫ s in a..t, odeF B s (Tsol B s) :=
      fun t ht => by rw [hT_init B]; exact hT_eq B t ht
    have hu := ode_unique hab (by positivity [frobNormSq_nonneg B, hMG_nn])
      (hodeF_lip B) htr_cont (hT_cont B) htr_eq hT_eq'
      (by simp [u_tr, hT_init B, ofFrob_toFrob])
      (fun x hx => ((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk htr_cont)).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
      (fun x hx => ((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
    intro t ht; have := congrArg ofFrob (hu t ht); simpa [u_tr, ofFrob_toFrob, Matrix.IsSymm] using this
  -- Define `F(B) = ofFrob (Tsol B b) + ρ • 1` and apply `equivariant_zero_exists`!
  let Fshoot (B : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    ofFrob (Tsol B b) + ρ • 1
  have hF_sym : ∀ B, IsLowerTri B → (Fshoot B).IsSymm := fun B _ => by
    have h1 := hT_sym B b ⟨hab, le_rfl⟩
    ext i j; simp only [Fshoot, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1.apply j i, Matrix.one_apply, Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h; simp [h, h']
  have hF_cont : ContinuousOn Fshoot {B | IsLowerTri B} := by
    letI : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℝ) := Matrix.normedAddCommGroup
    refine Metric.continuousOn_iff.mpr fun B0 _ ε hε => ?_
    set L0 : ℝ := (2 / η) * (LK2 * (frobNormSq B0 * MG) + η * LM)
    set E0 : ℝ := (b - a) * Real.exp (L0 * (b - a))
    set C0 : ℝ := (2 / η) * LK1 * MG * (2 * frobNorm B0 + 1)
    set δ : ℝ := min (1 / (N : ℝ)) (ε / ((N : ℝ) * (C0 * E0 + 1)))
    have hB0_nn : 0 ≤ frobNorm B0 := Real.sqrt_nonneg _
    have hC0_nn : 0 ≤ C0 := by positivity
    have hE0_nn : 0 ≤ E0 := by positivity
    have hL0_nn : 0 ≤ L0 := by positivity [frobNormSq_nonneg B0]
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨δ, by positivity, fun B _ hB => ?_⟩
    have hd_B : frobNorm (B - B0) < (N : ℝ) * δ := by
      have hent : ∀ i j, |B i j - B0 i j| ≤ dist B B0 := fun i j => by
        have h1 : ‖(B - B0) i‖ ≤ ‖B - B0‖ := norm_le_pi_norm (B - B0) i
        have h2 : ‖(B - B0) i j‖ ≤ ‖(B - B0) i‖ := norm_le_pi_norm ((B - B0) i) j
        simpa [dist_eq_norm, Real.norm_eq_abs] using h2.trans h1
      have hsq : frobNormSq (B - B0) ≤ ((N : ℝ) * dist B B0) ^ 2 := by
        rw [frobNormSq_eq_sum]
        calc ∑ i : Fin N, ∑ j : Fin N, (B i j - B0 i j) ^ 2
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, dist B B0 ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
          _ = ((N : ℝ) * dist B B0) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hle : frobNorm (B - B0) ≤ (N : ℝ) * dist B B0 := by
        have hnn : 0 ≤ (N : ℝ) * dist B B0 := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
        simpa [frobNorm, Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq
      exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_left hB hN_pos)
    have hG_diff : ∀ t ∈ Set.Icc a b,
        ‖odeF B0 t (Tsol B t) - odeF B t (Tsol B t)‖ ≤ C0 * frobNorm (B - B0) := fun t ht => by
      set S := symPart (ofFrob (Tsol B t)); have hS := symPart_isHermitian (ofFrob (Tsol B t))
      set Th := truncMat ρ S hS; have hTh := truncMat_isHermitian ρ S hS
      have hmul : ∀ X Y : Matrix (Fin N) (Fin N) ℝ, frobNorm (X * Y) ≤ frobNorm X * frobNorm Y := fun X Y => by
        unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
        exact Real.sqrt_le_sqrt (by simpa only [rectFrobNormSq_eq_frobNormSq] using rectFrobNormSq_mul_le X Y)
      have hBt : ∀ X : Matrix (Fin N) (Fin N) ℝ, frobNorm Xᵀ = frobNorm X := fun X => by
        unfold frobNorm; congr 1
        rw [frobNormSq_eq_sum, frobNormSq_eq_sum]
        simpa only [Matrix.transpose_apply] using Finset.sum_comm
      have hB_le : frobNorm B ≤ frobNorm B0 + 1 := by
        have htri : frobNorm B ≤ frobNorm B0 + frobNorm (B - B0) := by
          rw [← norm_toFrob, ← norm_toFrob, ← norm_toFrob]
          have := norm_add_le (toFrob B0) (toFrob (B - B0))
          have hsum : toFrob B0 + toFrob (B - B0) = toFrob B := by
            ext ⟨i, j⟩; exact add_sub_cancel (B0 i j) (B i j)
          rwa [hsum] at this
        have hd_le : (N : ℝ) * δ ≤ 1 := by
          calc (N : ℝ) * δ ≤ (N : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hN_pos.le
            _ = 1 := mul_one_div_cancel hN_pos.ne'
        linarith [hd_B]
      have hG_d : frobNorm (B0 * gramU sys.u t * B0ᵀ - B * gramU sys.u t * Bᵀ) ≤
          MG * (2 * frobNorm B0 + 1) * frobNorm (B - B0) := by
        rw [show B0 * gramU sys.u t * B0ᵀ - B * gramU sys.u t * Bᵀ =
          (B0 - B) * gramU sys.u t * B0ᵀ + B * gramU sys.u t * (B0 - B)ᵀ by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel, ← norm_toFrob]
        have htr := norm_add_le (toFrob ((B0 - B) * gramU sys.u t * B0ᵀ)) (toFrob (B * gramU sys.u t * (B0 - B)ᵀ))
        rw [norm_toFrob, norm_toFrob] at htr
        have hneg_eq : frobNorm (B0 - B) = frobNorm (B - B0) := by
          rw [← norm_toFrob, ← norm_toFrob, show toFrob (B0 - B) = -toFrob (B - B0) by ext ⟨i, j⟩; simp [toFrob], norm_neg]
        have h1 : frobNorm ((B0 - B) * gramU sys.u t * B0ᵀ) ≤ frobNorm (B - B0) * MG * frobNorm B0 := by
          calc frobNorm ((B0 - B) * gramU sys.u t * B0ᵀ)
              ≤ frobNorm ((B0 - B) * gramU sys.u t) * frobNorm B0ᵀ := hmul _ _
            _ ≤ (frobNorm (B0 - B) * frobNorm (gramU sys.u t)) * frobNorm B0 := by
                rw [hBt B0]; exact mul_le_mul_of_nonneg_right (hmul _ _) hB0_nn
            _ ≤ (frobNorm (B - B0) * MG) * frobNorm B0 := by
                rw [hneg_eq]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMG_bd t ht) (Real.sqrt_nonneg _)) hB0_nn
        have h2 : frobNorm (B * gramU sys.u t * (B0 - B)ᵀ) ≤ (frobNorm B0 + 1) * MG * frobNorm (B - B0) := by
          have : frobNorm (B0 - B)ᵀ = frobNorm (B - B0) := by rw [hBt, hneg_eq]
          rw [← this]
          exact (hmul _ _).trans (mul_le_mul_of_nonneg_right ((hmul _ _).trans
            (mul_le_mul hB_le (hMG_bd t ht) (Real.sqrt_nonneg _) (by linarith))) (Real.sqrt_nonneg _))
        have hadd_toFrob : toFrob ((B0 - B) * gramU sys.u t * B0ᵀ + B * gramU sys.u t * (B0 - B)ᵀ) =
            toFrob ((B0 - B) * gramU sys.u t * B0ᵀ) + toFrob (B * gramU sys.u t * (B0 - B)ᵀ) := rfl
        rw [hadd_toFrob]
        linarith [htr, h1, h2]
      rw [show odeF B0 t (Tsol B t) - odeF B t (Tsol B t) =
        (-(2 / η)) • toFrob (KmatG Th hTh (B0 * gramU sys.u t * B0ᵀ) - KmatG Th hTh (B * gramU sys.u t * Bᵀ)) by
          ext ⟨i, j⟩; simp [odeF, toFrob, S, Th]; ring,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), norm_toFrob]
      have hK := frobNorm_KmatG_sub_le hcap_pos.le hcap_lt1 Th Th hTh hTh
        (truncMat_spec_le hρ_pos hρ_lt1 S hS) (truncMat_spec_le hρ_pos hρ_lt1 S hS)
        (B0 * gramU sys.u t * B0ᵀ) (B * gramU sys.u t * Bᵀ)
      rw [sub_self, show frobNorm (0 : Matrix (Fin N) (Fin N) ℝ) = 0 by simp [frobNorm, frobNormSq_eq_sum],
        mul_zero, add_zero] at hK
      have hLK1_nn : 0 ≤ LK1 := by positivity
      have := mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hG_d hLK1_nn)) (by positivity : 0 ≤ 2 / η)
      dsimp only [C0]; linarith
    have hT_eq' : ∀ M, ∀ t ∈ Set.Icc a b, Tsol M t = Tsol M a + ∫ s in a..t, odeF M s (Tsol M s) :=
      fun M t ht => by rw [hT_init M]; exact hT_eq M t ht
    have hgr := ode_gronwall_diff hab hL0_nn
      (mul_nonneg hC0_nn (Real.sqrt_nonneg _))
      (hodeF_lip B0) (hT_cont B0) (hT_cont B) (hT_eq' B0) (hT_eq' B)
      (by rw [hT_init B0, hT_init B])
      (fun x hx => ((hodeF_cont B0).comp_continuousOn (continuousOn_id.prodMk (hT_cont B0))).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
      (fun x hx => ((hodeF_cont B0).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
      (fun x hx => ((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
      hG_diff b ⟨hab, le_rfl⟩
    rw [show dist (Fshoot B) (Fshoot B0) = ‖Fshoot B - Fshoot B0‖ from dist_eq_norm _ _]
    have hle_entry : ‖Fshoot B - Fshoot B0‖ ≤ frobNorm (Fshoot B - Fshoot B0) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [frobNormSq_eq_sum]
      exact (Finset.single_le_sum (fun l _ => sq_nonneg ((Fshoot B - Fshoot B0) i l)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i))
    have hF_d : frobNorm (Fshoot B - Fshoot B0) = ‖Tsol B0 b - Tsol B b‖ := by
      rw [show Fshoot B - Fshoot B0 = -(ofFrob (Tsol B0 b) - ofFrob (Tsol B b)) by
        dsimp only [Fshoot]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, ofFrob, Matrix.of_apply]; ring,
        ← norm_toFrob, show toFrob (-(ofFrob (Tsol B0 b) - ofFrob (Tsol B b))) = -(Tsol B0 b - Tsol B b) by
          ext ⟨i, j⟩; change -((Tsol B0 b).ofLp (i, j) - (Tsol B b).ofLp (i, j)) = -((Tsol B0 b).ofLp (i, j) - (Tsol B b).ofLp (i, j)); rfl,
        norm_neg]
    calc ‖Fshoot B - Fshoot B0‖ ≤ ‖Tsol B0 b - Tsol B b‖ := hle_entry.trans_eq hF_d
      _ ≤ C0 * frobNorm (B - B0) * E0 := by
          dsimp only [E0]
          calc ‖Tsol B0 b - Tsol B b‖
              ≤ C0 * frobNorm (B - B0) * (b - a) * Real.exp (2 / η * (LK2 * (frobNormSq B0 * MG) + η * LM) * (b - a)) := hgr
            _ = C0 * frobNorm (B - B0) * ((b - a) * Real.exp (L0 * (b - a))) := by dsimp only [L0]; ring
      _ ≤ C0 * ((N : ℝ) * (ε / ((N : ℝ) * (C0 * E0 + 1)))) * E0 := by
          have h1 : (N : ℝ) * δ ≤ (N : ℝ) * (ε / ((N : ℝ) * (C0 * E0 + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hN_pos.le
          have hnn : 0 ≤ C0 * E0 := mul_nonneg hC0_nn hE0_nn
          nlinarith [hd_B, h1]
      _ < ε := by
          have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
          have hnn : 0 ≤ C0 * E0 := mul_nonneg hC0_nn hE0_nn
          rw [show C0 * ((N : ℝ) * (ε / ((N : ℝ) * (C0 * E0 + 1)))) * E0 = ε * (C0 * E0 / (C0 * E0 + 1)) by
            field_simp [hN_ne, show C0 * E0 + 1 ≠ 0 by linarith]]
          exact (mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hε).trans_eq (mul_one ε)
  -- Wait: for `hF_cont`, just pick `δ := min 1 (ε / ((N : ℝ) * (C0 * E0 + 1)))` since `frobNorm M ≤ N * ‖M‖`!
  -- Now prove equivariance, row positivity, and coercivity of `Fshoot`!
  have hF_equiv : ∀ (s : Fin N → Bool) (B : Matrix (Fin N) (Fin N) ℝ), IsLowerTri B →
      Fshoot (signDiag s * B) = signDiag s * Fshoot B * signDiag s := fun s B _ => by
    let v_conj (t : ℝ) : FrobSpace N := toFrob (signDiag s * ofFrob (Tsol B t) * signDiag s)
    have hS_sq : signDiag s * signDiag s = 1 := signDiag_mul_self s
    have hS_sym : (signDiag s)ᵀ = signDiag s := (signDiag_isSymm s).eq
    have hv_cont : ContinuousOn v_conj (Set.Icc a b) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun ⟨i, j⟩ => by
          have hmat : ∀ t, (signDiag s * ofFrob (Tsol B t) * signDiag s) i j =
              boolSign (s i) * boolSign (s j) * ofFrob (Tsol B t) i j := fun t => by
            simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]; cases s i <;> cases s j <;> simp [boolSign] <;> ring
          exact (continuousOn_const.mul ((EuclideanSpace.proj (i, j)).continuous.comp_continuousOn (hT_cont B))).congr
            fun t _ => hmat t)
    have hconj_ode : ∀ t v, odeF (signDiag s * B) t (toFrob (signDiag s * ofFrob v * signDiag s)) =
        toFrob (signDiag s * ofFrob (odeF B t v) * signDiag s) := fun t v => by
      have hsym_c : symPart (signDiag s * ofFrob v * signDiag s) = signDiag s * symPart (ofFrob v) * signDiag s := by
        unfold symPart; simp only [Matrix.transpose_mul, hS_sym, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have hth_c : truncMat ρ (signDiag s * symPart (ofFrob v) * signDiag s)
          (by rw [← hsym_c]; exact symPart_isHermitian _) =
          signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s := by
        unfold truncMat
        exact symMatFun_conj_signDiag s (truncFun ρ) (symPart (ofFrob v)) (symPart_isHermitian _) (by rw [← hsym_c]; exact symPart_isHermitian _)
      have hG_c : (signDiag s * B) * gramU sys.u t * (signDiag s * B)ᵀ =
          signDiag s * (B * gramU sys.u t * Bᵀ) * signDiag s := by
        rw [Matrix.transpose_mul, hS_sym]; simp only [Matrix.mul_assoc]
      have hM_c : matM (signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s)
          (by rw [← hth_c]; exact truncMat_isHermitian _ _ _) =
          signDiag s * matM (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _)) (truncMat_isHermitian _ _ _) * signDiag s := by
        unfold matM
        exact symMatFun_conj_signDiag s (fun x => (Real.sqrt (1 - x ^ 2))⁻¹)
          (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _)) (truncMat_isHermitian _ _ _)
          (by rw [← hth_c]; exact truncMat_isHermitian _ _ _)
      have hΛ_c : signDiag s * Λ * signDiag s = Λ := by
        ext i j; simp only [Λ, signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte]; cases s i <;> simp [boolSign]
        · simp [h]
      have hK_c := KmatG_equiv s (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
        (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)
      have hmat_eq : (2 / η) • (Λ - KmatG (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) ((signDiag s * B) * gramU sys.u t * (signDiag s * B)ᵀ) -
            η • matM (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _)) =
          signDiag s * ((2 / η) • (Λ - KmatG (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) -
            η • matM (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _))) * signDiag s := by
        have hK_eq : KmatG (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) ((signDiag s * B) * gramU sys.u t * (signDiag s * B)ᵀ) =
            signDiag s * KmatG (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) * signDiag s := by
          have hth' : truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _) =
              signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s := by
            convert hth_c using 2
          trans KmatG (signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s)
              (by rw [← hth']; exact truncMat_isHermitian _ _ _)
              (signDiag s * (B * gramU sys.u t * Bᵀ) * signDiag s)
          · congr 1
          · exact hK_c
        have hM_eq : matM (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) =
            signDiag s * matM (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _) * signDiag s := by
          have hth' : truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _) =
              signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s := by
            convert hth_c using 2
          trans matM (signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s)
              (by rw [← hth']; exact truncMat_isHermitian _ _ _)
          · congr 1
          · exact hM_c
        rw [hK_eq, hM_eq]
        conv_lhs => rw [← hΛ_c]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      dsimp only [odeF]; simp only [ofFrob_toFrob]; exact congrArg toFrob hmat_eq
    have hv_eq : ∀ t ∈ Set.Icc a b, v_conj t = v_conj a + ∫ r in a..t, odeF (signDiag s * B) r (v_conj r) := fun t ht => by
      let cL : FrobSpace N →L[ℝ] FrobSpace N :=
        { toFun := fun v => toFrob (signDiag s * ofFrob v * signDiag s)
          map_add' := fun x y => by
            have hadd : ofFrob (x + y) = ofFrob x + ofFrob y := rfl
            rw [hadd, Matrix.mul_add, Matrix.add_mul]; rfl
          map_smul' := fun c x => by
            have hsm : ofFrob (c • x) = c • ofFrob x := rfl
            rw [hsm, Matrix.mul_smul, Matrix.smul_mul]; rfl
          cont := (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp (continuous_pi fun ⟨i, j⟩ => by
            have hm : ∀ v : FrobSpace N, (signDiag s * ofFrob v * signDiag s) i j =
                boolSign (s i) * boolSign (s j) * v.ofLp (i, j) := fun v => by
              simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]; dsimp only [ofFrob, Matrix.of_apply, boolSign]; ring
            exact (continuous_const.mul (EuclideanSpace.proj (i, j)).continuous).congr fun v => (hm v).symm) }
      have hint_T : IntervalIntegrable (fun r => odeF B r (Tsol B r)) volume a t :=
        (((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))).mono
          (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
      have h1 := congrArg cL (hT_eq B t ht)
      rw [map_add, (cL.intervalIntegral_comp_comm hint_T).symm] at h1
      have h2 : cL (toFrob (ρ • 1)) = v_conj a := by
        rw [show v_conj a = cL (Tsol B a) from rfl, hT_init B]
      have h3 : (∫ r in a..t, cL (odeF B r (Tsol B r))) = ∫ r in a..t, odeF (signDiag s * B) r (v_conj r) :=
        intervalIntegral.integral_congr fun r _ => (hconj_ode r (Tsol B r)).symm
      rw [h2, h3] at h1; exact h1
    have hT_eq' : ∀ M, ∀ t ∈ Set.Icc a b, Tsol M t = Tsol M a + ∫ s in a..t, odeF M s (Tsol M s) :=
      fun M t ht => by rw [hT_init M]; exact hT_eq M t ht
    have hu := ode_unique hab (by positivity [frobNormSq_nonneg (signDiag s * B), hMG_nn])
      (hodeF_lip (signDiag s * B)) (hT_cont (signDiag s * B)) hv_cont (hT_eq' (signDiag s * B)) hv_eq
      (by simp [v_conj, hT_init, ofFrob_toFrob, hS_sq])
      (fun x hx => ((hodeF_cont (signDiag s * B)).comp_continuousOn (continuousOn_id.prodMk (hT_cont (signDiag s * B)))).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
      (fun x hx => ((hodeF_cont (signDiag s * B)).comp_continuousOn (continuousOn_id.prodMk hv_cont)).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
    have hb := congrArg ofFrob (hu b ⟨hab, le_rfl⟩)
    simp only [v_conj, ofFrob_toFrob] at hb
    dsimp only [Fshoot]; rw [hb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_sq]
  have hF_row : ∀ B, IsLowerTri B → ∀ i : Fin N, (∀ j, B i j = 0) → 0 < Fshoot B i i := fun B hB i hi => by
    let s : Fin N → Bool := Function.update (fun _ => true) i false
    have hSB : signDiag s * B = B := by
      ext r c; simp only [signDiag, Matrix.diagonal_mul]
      by_cases hri : r = i
      · subst hri; simp [hi c]
      · simp [s, hri]
    have hdec : ∀ t ∈ Set.Icc a b, ∀ j : Fin N, j ≠ i → ofFrob (Tsol B t) i j = 0 ∧ ofFrob (Tsol B t) j i = 0 := by
      -- Equivariance gives `Tsol B t = signDiag s * Tsol B t * signDiag s`!
      let v_conj (t : ℝ) : FrobSpace N := toFrob (signDiag s * ofFrob (Tsol B t) * signDiag s)
      have hv_cont : ContinuousOn v_conj (Set.Icc a b) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp_continuousOn
          (continuousOn_pi.mpr fun ⟨r, c⟩ => by
            have hm : ∀ t, (signDiag s * ofFrob (Tsol B t) * signDiag s) r c =
                boolSign (s r) * boolSign (s c) * ofFrob (Tsol B t) r c := fun t => by
              simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]; dsimp only [boolSign]; ring
            exact (continuousOn_const.mul ((EuclideanSpace.proj (r, c)).continuous.comp_continuousOn (hT_cont B))).congr
              fun t _ => hm t)
      have hv_eq : ∀ t ∈ Set.Icc a b, v_conj t = v_conj a + ∫ r in a..t, odeF B r (v_conj r) := fun t ht => by
        let cL : FrobSpace N →L[ℝ] FrobSpace N :=
          { toFun := fun v => toFrob (signDiag s * ofFrob v * signDiag s)
            map_add' := fun x y => by
              have hadd : ofFrob (x + y) = ofFrob x + ofFrob y := rfl
              rw [hadd, Matrix.mul_add, Matrix.add_mul]; rfl
            map_smul' := fun c x => by
              have hsm : ofFrob (c • x) = c • ofFrob x := rfl
              rw [hsm, Matrix.mul_smul, Matrix.smul_mul]; rfl
            cont := (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp (continuous_pi fun ⟨r, c⟩ => by
              have hmv : ∀ v : FrobSpace N, (signDiag s * ofFrob v * signDiag s) r c =
                  boolSign (s r) * boolSign (s c) * v.ofLp (r, c) := fun v => by
                simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]; dsimp only [ofFrob, Matrix.of_apply]
                cases s r <;> cases s c <;> simp [boolSign] <;> ring
              exact (continuous_const.mul (EuclideanSpace.proj (r, c)).continuous).congr fun v => (hmv v).symm) }
        have h1 := congrArg cL (hT_eq B t ht)
        rw [map_add, show cL (∫ r in a..t, odeF B r (Tsol B r)) = ∫ r in a..t, cL (odeF B r (Tsol B r)) from
          (cL.intervalIntegral_comp_comm (((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))).mono
            (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2) |>.intervalIntegrable)).symm] at h1
        have hconj : ∀ r v, cL (odeF B r v) = odeF B r (cL v) := fun r v => by
          have hS_sym : (signDiag s)ᵀ = signDiag s := (signDiag_isSymm s).eq
          have hsym_c : symPart (signDiag s * ofFrob v * signDiag s) = signDiag s * symPart (ofFrob v) * signDiag s := by
            unfold symPart; simp only [Matrix.transpose_mul, hS_sym, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          have hth_c : truncMat ρ (signDiag s * symPart (ofFrob v) * signDiag s)
              (by rw [← hsym_c]; exact symPart_isHermitian _) =
              signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s := by
            unfold truncMat
            exact symMatFun_conj_signDiag s (truncFun ρ) (symPart (ofFrob v)) (symPart_isHermitian _) (by rw [← hsym_c]; exact symPart_isHermitian _)
          have hG_c : B * gramU sys.u r * Bᵀ = signDiag s * (B * gramU sys.u r * Bᵀ) * signDiag s := by
            conv_lhs => rw [← hSB]
            rw [Matrix.transpose_mul, hS_sym]
            simp only [Matrix.mul_assoc]
          have hM_c : matM (signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s)
              (by rw [← hth_c]; exact truncMat_isHermitian _ _ _) =
              signDiag s * matM (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _)) (truncMat_isHermitian _ _ _) * signDiag s := by
            unfold matM
            exact symMatFun_conj_signDiag s (fun x => (Real.sqrt (1 - x ^ 2))⁻¹)
              (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _)) (truncMat_isHermitian _ _ _)
              (by rw [← hth_c]; exact truncMat_isHermitian _ _ _)
          have hΛ_c : signDiag s * Λ * signDiag s = Λ := by
            ext r c; simp only [Λ, signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
            by_cases h : r = c
            · subst h; simp only [↓reduceIte]; cases s r <;> simp [boolSign]
            · simp [h]
          have hK_c := KmatG_equiv s (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) (B * gramU sys.u r * Bᵀ)
          have hmat_eq : signDiag s * ((2 / η) • (Λ - KmatG (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) (B * gramU sys.u r * Bᵀ) -
                η • matM (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _))) * signDiag s =
              (2 / η) • (Λ - KmatG (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) (B * gramU sys.u r * Bᵀ) -
                η • matM (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _)) := by
            have hK_eq : KmatG (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) (B * gramU sys.u r * Bᵀ) =
                signDiag s * KmatG (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
                  (truncMat_isHermitian _ _ _) (B * gramU sys.u r * Bᵀ) * signDiag s := by
              have hth' : truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _) =
                  signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s := by
                convert hth_c using 2
              trans KmatG (signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s)
                  (by rw [← hth']; exact truncMat_isHermitian _ _ _)
                  (signDiag s * (B * gramU sys.u r * Bᵀ) * signDiag s)
              · congr 1
              · exact hK_c
            have hM_eq : matM (truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) =
                signDiag s * matM (truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _))
                  (truncMat_isHermitian _ _ _) * signDiag s := by
              have hth' : truncMat ρ (symPart (signDiag s * ofFrob v * signDiag s)) (symPart_isHermitian _) =
                  signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s := by
                convert hth_c using 2
              trans matM (signDiag s * truncMat ρ (symPart (ofFrob v)) (symPart_isHermitian _) * signDiag s)
                  (by rw [← hth']; exact truncMat_isHermitian _ _ _)
              · congr 1
              · exact hM_c
            rw [hK_eq, hM_eq]
            conv_rhs => rw [← hΛ_c]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          dsimp only [cL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, odeF]
          simp only [ofFrob_toFrob]; exact congrArg toFrob hmat_eq
        have h2 : cL (toFrob (ρ • 1)) = v_conj a := by
          rw [show v_conj a = cL (Tsol B a) from rfl, hT_init B]
        have h3 : (∫ r in a..t, cL (odeF B r (Tsol B r))) = ∫ r in a..t, odeF B r (v_conj r) :=
          intervalIntegral.integral_congr fun r _ => hconj r (Tsol B r)
        rw [h2, h3] at h1; exact h1
      have hT_eq' : ∀ t ∈ Set.Icc a b, Tsol B t = Tsol B a + ∫ s in a..t, odeF B s (Tsol B s) :=
        fun t ht => by rw [hT_init B]; exact hT_eq B t ht
      have hu := ode_unique hab (by positivity [frobNormSq_nonneg B, hMG_nn])
        (hodeF_lip B) (hT_cont B) hv_cont hT_eq' hv_eq
        (by simp [v_conj, hT_init, ofFrob_toFrob, signDiag_mul_self])
        (fun x hx => ((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))).mono
          (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
        (fun x hx => ((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk hv_cont)).mono
          (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable)
      intro t ht j hji
      have he := congrArg ofFrob (hu t ht); simp only [v_conj, ofFrob_toFrob] at he
      have h1 := congrFun (congrFun he i) j
      have h2 := congrFun (congrFun he j) i
      simp [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, s, hji] at h1 h2
      exact ⟨by linarith, by linarith⟩
    -- Therefore `(Tsol B t)_{ii} > 0` for all `t ∈ [a, b]`!
    let f (t : ℝ) : ℝ := ofFrob (Tsol B t) i i
    have hf_deriv : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt f ((2 / η) * (sys.ℓ i - η * (Real.sqrt (1 - truncFun ρ (f t) ^ 2))⁻¹)) (Set.Icc a b) t := by
      intro t ht
      have h1 : HasDerivWithinAt f (ofFrob (odeF B t (Tsol B t)) i i) (Set.Icc a b) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (i, i)).hasFDerivAt.comp_hasDerivWithinAt t (hT_deriv B t ht)
      refine h1.congr_deriv ?_
      have hS_eq : symPart (ofFrob (Tsol B t)) = ofFrob (Tsol B t) := symPart_eq_self_of_isSymm (hT_sym B t ht)
      have hK_ii : KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
          (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) i i = 0 := by
        unfold KmatG; simp only [Matrix.of_apply]
        have hz : ∀ v : ℝ, (matRes v (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _) * (B * gramU sys.u t * Bᵀ) *
            matRes v (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
            (truncMat_isHermitian _ _ _)) i i = 0 := fun v => by
          have hRi : ∀ j, j ≠ i → matRes v (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _) i j = 0 := fun j hji => by
            -- `T` commutes with `signDiag s`, so `matRes` does too!
            have hS_c : signDiag s * symPart (ofFrob (Tsol B t)) * signDiag s = symPart (ofFrob (Tsol B t)) := by
              rw [hS_eq]; ext r c; simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
              by_cases h1 : r = i
              · subst r; by_cases h2 : c = i
                · subst c; simp [s, boolSign]
                · rw [(hdec t ht c h2).1]; simp
              · by_cases h2 : c = i
                · subst c; rw [(hdec t ht r h1).2]; simp
                · simp [s, h1, h2]
            have hRc : matRes v (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) =
                signDiag s * matRes v (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) * signDiag s := by
              unfold matRes truncMat
              have hSc_h : (signDiag s * symPart (ofFrob (Tsol B t)) * signDiag s).IsHermitian := by
                rw [hS_c]; exact symPart_isHermitian _
              rw [symMatFun_comp, ← symMatFun_conj_signDiag s (fun x => rScal v (truncFun ρ x))
                (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _) hSc_h]
              congr 1; exact hS_c.symm
            have h := congrFun (congrFun hRc i) j
            simp [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, s, hji, boolSign] at h; linarith
          simp only [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hri : r = i
          · subst r
            refine mul_eq_zero_of_left ?_ _
            exact Finset.sum_eq_zero fun c _ => by
              have hz : (B * gramU sys.u t * Bᵀ) c i = 0 := by simp [Matrix.mul_apply, Matrix.transpose_apply, hi]
              change matRes v _ _ i c * (B * gramU sys.u t * Bᵀ) c i = 0
              rw [hz, mul_zero]
          · refine mul_eq_zero_of_right _ ?_
            have hRj : matRes v (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) r i = 0 := by
              have hsym := (matRes_isSymm v (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _)).apply i r
              rw [hsym]; exact hRi r hri
            exact hRj
        simp [hz]
      have hM_ii : matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
          (truncMat_isHermitian _ _ _) i i = (Real.sqrt (1 - truncFun ρ (f t) ^ 2))⁻¹ := by
        unfold matM truncMat; rw [symMatFun_comp]
        -- Since row/col `i` of `S` vanishes off-diagonal, `e_i` is an eigenvector of `S` with eigenvalue `f t`!
        have hev : (symPart (ofFrob (Tsol B t))).mulVec (Pi.single i 1) = f t • Pi.single i 1 := by
          ext r; rw [hS_eq, Matrix.mulVec, dotProduct]; simp [Pi.single_apply]
          by_cases hri : r = i
          · subst hri; simp [f]
          · simp [hri, (hdec t ht r hri).2]
        have hpoly := symMatFun_apply_eigenvector (fun x => (Real.sqrt (1 - truncFun ρ x ^ 2))⁻¹)
          (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _) (Pi.single i 1) (f t) hev
        have := congrFun hpoly i; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
      dsimp only [odeF]; rw [ofFrob_toFrob]; simp [Λ, hK_ii, hM_ii]
    -- Suppose for contradiction `f b ≤ 0`; let `t* = inf {t ∈ [a, b] | f t ≤ 0}`: `f t* = 0`, `f' t* > 0`, contradiction!
    have hfb_pos : 0 < f b := by
      by_contra hle; push Not at hle
      have hfa_pos : 0 < f a := by
        change 0 < ofFrob (Tsol B a) i i; rw [hT_init B, ofFrob_toFrob]; simpa using hρ_pos
      have hf_cont : ContinuousOn f (Set.Icc a b) :=
        (EuclideanSpace.proj (i, i)).continuous.comp_continuousOn (hT_cont B)
      set Z : Set ℝ := {t ∈ Set.Icc a b | f t ≤ 0}
      have hZ_ne : Z.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hle⟩
      have hZ_bdd : BddBelow Z := ⟨a, fun _ ht => ht.1.1⟩
      set ts : ℝ := sInf Z
      have hZ_cl : IsClosed Z := hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hts_mem : ts ∈ Z := hZ_cl.csInf_mem hZ_ne hZ_bdd
      have hts_gt_a : a < ts := lt_of_le_of_ne hts_mem.1.1 fun heq => by rw [← heq] at hts_mem; linarith [hts_mem.2]
      have hfts_eq : f ts = 0 := by
        refine le_antisymm hts_mem.2 ?_
        by_contra hlt; push Not at hlt
        obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hf_cont ts hts_mem.1) (-f ts) (by linarith)
        set t' : ℝ := max a (ts - δ / 2)
        have ht'_lt : t' < ts := max_lt hts_gt_a (by linarith)
        have ht'_mem : t' ∈ Set.Icc a b := ⟨le_max_left _ _, ht'_lt.le.trans hts_mem.1.2⟩
        have hdist : dist t' ts < δ := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right a (ts - δ / 2)]
        have := hδ' ht'_mem hdist; rw [Real.dist_eq] at this
        have hft'_neg : f t' ≤ 0 := by linarith [(abs_lt.mp this).2]
        linarith [csInf_le hZ_bdd ⟨ht'_mem, hft'_neg⟩]
      have hd_pos : 0 < (2 / η) * (sys.ℓ i - η * (Real.sqrt (1 - truncFun ρ (f ts) ^ 2))⁻¹) := by
        rw [hfts_eq, truncFun_eq_id hρ_pos.le hρ_lt1 (by simp [hρ_pos.le])]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, inv_one, mul_one]
        exact mul_pos (by positivity) (by linarith [hℓmin_le i, hη_lt_ℓ])
      have hd := hf_deriv ts hts_mem.1
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hev := (hd.eventually (Ioi_mem_nhds hd_pos))
      have hne_nhds : (𝓝[<] ts).NeBot := nhdsWithin_Iio_neBot (le_refl ts)
      have hsub : 𝓝[<] ts ≤ 𝓝[Set.Icc a b \ {ts}] ts :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsLT hts_gt_a] with s hs
          exact ⟨⟨hs.1.le, hs.2.le.trans hts_mem.1.2⟩, hs.2.ne⟩))
      obtain ⟨s, hs_pos, hs_lt⟩ := ((hev.filter_mono hsub).and (Ioo_mem_nhdsLT hts_gt_a)).exists
      have hft_neg : f s < 0 := by
        have hsl : 0 < (f s - f ts) / (s - ts) := by simpa [slope_def_field] using hs_pos
        rw [hfts_eq, sub_zero] at hsl
        have hneg : s - ts < 0 := sub_neg.mpr hs_lt.2
        have hm := mul_lt_mul_of_neg_right hsl hneg
        rw [zero_mul, div_mul_cancel₀ _ hneg.ne] at hm
        exact hm
      linarith [csInf_le hZ_bdd ⟨⟨hs_lt.1.le, hs_lt.2.le.trans hts_mem.1.2⟩, hft_neg.le⟩]
    dsimp only [Fshoot]
    change 0 < f b + (ρ • (1 : Matrix (Fin N) (Fin N) ℝ)) i i
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; linarith
  have hF_coerc_R : ∀ B, IsLowerTri B → R_max ≤ frobNormSq B → (Fshoot B).trace < 0 := fun B hB hBR => by
    have htr_deriv : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun s => (ofFrob (Tsol B s)).trace) ((ofFrob (odeF B t (Tsol B t))).trace) (Set.Icc a b) t :=
      fun t ht => by
        have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun (i : Fin N) _ =>
          (EuclideanSpace.proj (𝕜 := ℝ) (i, i)).hasFDerivAt.comp_hasDerivWithinAt t (hT_deriv B t ht)
        exact (hsum.congr (fun s _ => by simp [Matrix.trace, Matrix.diag, ofFrob])
          (by simp [Matrix.trace, Matrix.diag, ofFrob])).congr_deriv
          (by simp [Matrix.trace, Matrix.diag, ofFrob])
    have htr_int : IntervalIntegrable (fun t => (ofFrob (odeF B t (Tsol B t))).trace) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]; unfold Matrix.trace Matrix.diag
      exact continuousOn_finsetSum _ fun i _ => (EuclideanSpace.proj (i, i)).continuous.comp_continuousOn
        ((hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (by unfold Matrix.trace Matrix.diag; exact continuousOn_finsetSum _ fun i _ => (EuclideanSpace.proj (i, i)).continuous.comp_continuousOn (hT_cont B))
      (fun t ht => (htr_deriv t ⟨ht.1.le, ht.2.le⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs; exact ⟨ht.1.le.trans hs.1.le, hs.2.le⟩)) htr_int
    have hF_tr : (η / 2) * (Fshoot B).trace = η * ρ * N +
        ∫ t in a..b, (Λ.trace - (KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
          (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)).trace -
          η * (matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
          (truncMat_isHermitian _ _ _)).trace) := by
      have h1 : (Fshoot B).trace = (ofFrob (Tsol B b)).trace + ρ * N := by
        dsimp only [Fshoot]; rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
      have h2 : (ofFrob (Tsol B a)).trace = ρ * N := by
        rw [hT_init B, ofFrob_toFrob, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
      have h3 : (η / 2) * ∫ t in a..b, (ofFrob (odeF B t (Tsol B t))).trace =
          ∫ t in a..b, (Λ.trace -
            (KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)).trace -
            η * (matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _)).trace) := by
        rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [odeF]; rw [ofFrob_toFrob, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_smul, smul_eq_mul]; field_simp [hη_pos.ne']
      rw [h1, ← h3, hftc, h2]; ring
    have hM_nn : ∀ t, 0 ≤ (matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
        (truncMat_isHermitian _ _ _)).trace := fun t => by
      have hpsd : (matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
          (truncMat_isHermitian _ _ _)).PosSemidef := by
        unfold matM; exact symMatFun_posSemidef_of_nonneg _ _ fun i => inv_nonneg.mpr (Real.sqrt_nonneg _)
      exact hpsd.trace_nonneg
    have hK_lb : ∀ t, (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace ≤
        8 * Real.pi * (KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
          (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)).trace := fun t => by
      have hspec := fun i => lt_of_le_of_lt (truncMat_spec_le hρ_pos hρ_lt1 (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _) i) hcap_lt1
      have hA_i : ∀ i, Integrable (fun y => ∑ j, B i j * uSlice (sys.u j) t y) volume := fun i =>
        integrable_finsetSum _ fun j _ => (uSlice_integrable_and_memLp (sys.test j) t).1.const_mul _
      have hG := gramC_linear_comb sys.u (fun j s => (uSlice_integrable_and_memLp (sys.test j) s).1) B t
      have h := trace_Kmat_ge (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
        (truncMat_isHermitian _ _ _) hspec (fun i y => ∑ j, B i j * uSlice (sys.u j) t y) hA_i
      rw [← hG]; simpa [Kmat, KmatG] using h
    have hC2_cont : Continuous (fun t => (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace) := by
      have hc_A : ∀ i, Continuous (fun t => ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
          cSqWt ξ * ‖Ahat (fun y => ∑ j, B i j * uSlice (sys.u j) t y) ξ‖ ^ 2) := fun i => by
        have hc_prod : ∀ k, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => uSlice (sys.u k) p.1 p.2) := fun k =>
          (sys.test k).1.continuous.comp (continuous_euclSnoc_prod m)
        have hA_c : ∀ t, Ahat (fun y => ∑ j, B i j * uSlice (sys.u j) t y) =
            fun ξ => ∑ j, (B i j : ℂ) * Ahat (uSlice (sys.u j) t) ξ := fun t => funext fun ξ => by
          unfold Ahat fourierBar
          have hfn : (fun y : EuclideanSpace ℝ (Fin m) =>
              Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((∑ j, B i j * uSlice (sys.u j) t y : ℝ) : ℂ)) =
              fun y => ∑ j, (B i j : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (uSlice (sys.u j) t y : ℂ)) :=
            funext fun y => by push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hfn, integral_finsetSum (f := fun j y =>
            (B i j : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (uSlice (sys.u j) t y : ℂ))) _ fun j _ =>
            ((Complex.ofRealCLM.integrable_comp (uSlice_integrable_and_memLp (sys.test j) t).1).norm.mono'
              ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
                (Complex.ofRealCLM.integrable_comp (uSlice_integrable_and_memLp (sys.test j) t).1).aestronglyMeasurable)
              (Eventually.of_forall fun y => by
                change ‖Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (uSlice (sys.u j) t y : ℂ)‖ ≤ _
                rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl)).const_mul _]
          exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
        refine continuous_iff_continuousAt.mpr fun t0 => ?_
        have hbd : ∀ k : Fin N, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (t0 - 1) (t0 + 1), ∀ ξ, ‖Ahat (uSlice (sys.u k) t) ξ‖ ≤ M := fun k => by
          obtain ⟨p0, _, hp0⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_isMaxOn
            ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), by simp [show 0 ≤ R by linarith]⟩ (hc_prod k).norm.continuousOn
          let Mk0 : ℝ := ‖uSlice (sys.u k) p0.1 p0.2‖
          have hp0' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
              ‖uSlice (sys.u k) p.1 p.2‖ ≤ Mk0 := isMaxOn_iff.mp hp0
          refine ⟨Mk0 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).toReal,
            mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, fun t ht ξ =>
              (Ahat_norm_le (uSlice_integrable_and_memLp (sys.test k) t).1 ξ).trans ?_⟩
          rw [show (∫ y, ‖uSlice (sys.u k) t y‖) = ∫ y in Metric.closedBall 0 R, ‖uSlice (sys.u k) t y‖ by
            rw [← integral_indicator measurableSet_closedBall]; refine integral_congr_ae (Eventually.of_forall fun y => by
              by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
              · simp [Set.indicator_of_mem hy]
              · rw [Set.indicator_of_notMem hy]
                rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
                dsimp only; rw [(hsupp_u k t y (Or.inl hy.le)).1, norm_zero])]
          calc _ ≤ ∫ _y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R, Mk0 :=
                setIntegral_mono_on (uSlice_integrable_and_memLp (sys.test k) t).1.norm.integrableOn
                  (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R))
                  measurableSet_closedBall fun y hy => hp0' (t, y) ⟨ht, hy⟩
            _ = _ := by simp [Measure.real_def, mul_comm]
        choose Mk hMk hbk using hbd
        set Mtot : ℝ := ∑ j : Fin N, |B i j| * Mk j
        refine continuousAt_of_dominated (μ := volume.restrict (Metric.ball 0 1)) (bound := fun _ => Mtot ^ 2)
          (Eventually.of_forall fun t => (cSqWt_continuous.mul ((Ahat_continuous (integrable_finsetSum _ fun j _ =>
            (uSlice_integrable_and_memLp (sys.test j) t).1.const_mul _)).norm.pow 2)).aestronglyMeasurable)
          (by
            filter_upwards [Ioo_mem_nhds (by linarith : t0 - 1 < t0) (by linarith : t0 < t0 + 1)] with t ht
            exact Eventually.of_forall fun ξ => by
              rw [Real.norm_of_nonneg (mul_nonneg (cSqWt_nonneg _) (sq_nonneg _)), hA_c t]
              have hle : ‖∑ j, (B i j : ℂ) * Ahat (uSlice (sys.u j) t) ξ‖ ≤ Mtot :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left (hbk j t ⟨ht.1.le, ht.2.le⟩ ξ) (abs_nonneg _))
              exact (mul_le_of_le_one_left (sq_nonneg _) (by rw [← cWt_sq]; exact pow_le_one₀ (cWt_nonneg _) (cWt_le_one _))).trans
                (pow_le_pow_left₀ (norm_nonneg _) hle 2))
          (integrableOn_const (hs := measure_ball_lt_top.ne) (C := Mtot ^ 2) (hC := eNorm_ne_top))
          (Eventually.of_forall fun ξ => by
            simp_rw [hA_c]
            exact (cSqWt_continuous.continuousAt.comp continuousAt_const).mul
              (((continuous_finsetSum _ fun j _ => continuous_const.mul
                (continuous_iff_continuousAt.mpr fun t => (Ahat_uSlice_hasDerivAt (sys.test j) ξ t).continuousAt)).norm.pow 2).continuousAt))
      have heq : (fun t => (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace) =
          fun t => ((2 * Real.pi) ^ m)⁻¹ * ∑ i : Fin N, ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
            cSqWt ξ * ‖Ahat (fun y => ∑ j, B i j * uSlice (sys.u j) t y) ξ‖ ^ 2 := funext fun t => by
        unfold Matrix.trace Matrix.diag gramC2; simp only [Matrix.of_apply, ← Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]; refine integral_congr_ae (Eventually.of_forall fun ξ => by
          dsimp only
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          by_cases hξ : ξ ∈ Metric.ball 0 1
          · simp [Set.indicator_of_mem hξ]
          · simp [Set.indicator_of_notMem hξ, show cSqWt ξ = 0 by rw [← cWt_sq, cWt_eq_zero_of_one_le (by simpa [Metric.mem_ball] using hξ)]; ring])
      rw [heq]; exact continuous_const.mul (continuous_finsetSum _ fun i _ => hc_A i)
    -- Lower bound `∫_a^b tr(gramC2 A_t) dt ≥ ℓN² * frobNormSq B` via `trial_triangularity_le` + `slice_normAS_sub_normAC_eq`!
    have hC2_lb : ℓN ^ 2 * frobNormSq B ≤
        ∫ t in a..b, (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace := by
      have htri := trial_triangularity_le sys B hB
      have hFub_grad : ∀ (i : Fin N) (k : Fin (m + 1)),
          ∫ t in a..b, ∫ y : EuclideanSpace ℝ (Fin m), (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 =
          ∑ j : Fin N, ∑ l : Fin N, B i j * B i l * ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            testGrad (sys.u j) k x * testGrad (sys.u l) k x := fun i k => by
        have hfull_t : ∫ t in a..b, ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 =
            ∫ t : ℝ, ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 := by
          rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioc a b
            · simp [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h0 : ∀ j y, testGrad (sys.u j) k (euclSnocEquiv m (y, t)) = 0 := fun j y => by
                have hgt : R < |t| := by
                  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
                  rcases ht with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                have hev : sys.u j =ᶠ[𝓝 (euclSnocEquiv m (y, t))] 0 := by
                  have ho : IsOpen {x : EuclideanSpace ℝ (Fin (m + 1)) | R < |x (Fin.last m)|} :=
                    isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj (Fin.last m)).continuous)
                  filter_upwards [ho.mem_nhds (by simpa [euclSnocEquiv_apply, Fin.snoc_last] using hgt)] with x hx
                  have := (hsupp_u j (x (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => x r.castSucc) (Or.inr hx.le)).1
                  have hxeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)) = x := by
                    ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                      (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                  simpa [uSlice, hxeq] using this
                simp [testGrad, ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv]
              simp [h0])
        have hprod_g : Integrable (fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
            (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m p)) ^ 2) (volume.prod volume) := by
          change Integrable ((fun x => (∑ j, B i j * testGrad (sys.u j) k x) ^ 2) ∘ euclSnocEquiv m) (volume.prod volume)
          refine ((euclSnocEquiv_measurePreserving m).integrable_comp_emb
            (euclSnocEquiv m).measurableEmbedding).mpr ?_
          exact ((continuous_finsetSum _ fun j _ => continuous_const.mul
            (((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const)).pow 2).integrable_of_hasCompactSupport
            (by
              have hcs_g : HasCompactSupport (fun x => ∑ j, B i j * testGrad (sys.u j) k x) :=
                HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt 2 * R)) fun x hx => by
                  by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn; apply hx
                  refine Finset.sum_eq_zero fun j _ => ?_
                  suffices htz : testGrad (sys.u j) k x = 0 by rw [htz, mul_zero]
                  have hgt : R < ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ∨ R < |x (Fin.last m)| := by
                    have hsq : ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ^ 2 + x (Fin.last m) ^ 2 = ‖x‖ ^ 2 := by
                      rw [← euclSnocEquiv_norm_sq (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)), show euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)) = x by
                        ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                          (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l]
                    have hgt2 : 2 * R ^ 2 < ‖x‖ ^ 2 := by
                      have := pow_lt_pow_left₀ hn (by positivity) two_ne_zero
                      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
                    by_contra hnot; push Not at hnot
                    nlinarith [sq_abs (x (Fin.last m)), abs_nonneg (x (Fin.last m)), norm_nonneg (WithLp.toLp 2 fun r : Fin m => x r.castSucc)]
                  have hev : sys.u j =ᶠ[𝓝 x] 0 := by
                    have ho : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) |
                        R < ‖WithLp.toLp 2 (fun r : Fin m => z r.castSucc)‖ ∨ R < |z (Fin.last m)|} :=
                      (isOpen_lt continuous_const (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
                        (continuous_pi fun r => (EuclideanSpace.proj r.castSucc).continuous)))).union
                        (isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj (Fin.last m)).continuous))
                    filter_upwards [ho.mem_nhds hgt] with z hz
                    have := (hsupp_u j (z (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => z r.castSucc) (hz.imp le_of_lt le_of_lt)).1
                    have hzeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => z r.castSucc, z (Fin.last m)) = z := by
                      ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                        (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                    simpa [uSlice, hzeq] using this
                  simp [testGrad, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv]
              convert HasCompactSupport.comp_left hcs_g (g := fun r : ℝ => r ^ 2) (by norm_num) using 1
              rfl)
        rw [hfull_t]
        change ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 = _
        rw [← MeasureTheory.integral_prod_symm (fun p : EuclideanSpace ℝ (Fin m) × ℝ => (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m p)) ^ 2) hprod_g]
        have hmp := euclSnocEquiv_measurePreserving m
        rw [hmp.integral_comp (euclSnocEquiv m).measurableEmbedding
            (fun x => (∑ j, B i j * testGrad (sys.u j) k x) ^ 2),
          show (fun x => (∑ j, B i j * testGrad (sys.u j) k x) ^ 2) =
            fun x => ∑ j, ∑ l, B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x) by
              ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        have hi_tg : ∀ j, Integrable (fun x => testGrad (sys.u j) k x ^ 2) volume := fun j =>
          ((((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
            (by
              have hcs_tg : HasCompactSupport (fun x => testGrad (sys.u j) k x) :=
                HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt 2 * R)) fun x hx => by
                  by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
                  apply hx
                  have hgt : R < ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ∨ R < |x (Fin.last m)| := by
                    have hsq : ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ^ 2 + x (Fin.last m) ^ 2 = ‖x‖ ^ 2 := by
                      rw [← euclSnocEquiv_norm_sq (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)), show euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)) = x by
                        ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                          (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l]
                    have hgt2 : 2 * R ^ 2 < ‖x‖ ^ 2 := by
                      have := pow_lt_pow_left₀ hn (by positivity) two_ne_zero
                      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
                    by_contra hnot; push Not at hnot
                    nlinarith [sq_abs (x (Fin.last m)), abs_nonneg (x (Fin.last m)), norm_nonneg (WithLp.toLp 2 fun r : Fin m => x r.castSucc)]
                  have hev : sys.u j =ᶠ[𝓝 x] 0 := by
                    have ho : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) |
                        R < ‖WithLp.toLp 2 (fun r : Fin m => z r.castSucc)‖ ∨ R < |z (Fin.last m)|} :=
                      (isOpen_lt continuous_const (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
                        (continuous_pi fun r => (EuclideanSpace.proj r.castSucc).continuous)))).union
                        (isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj (Fin.last m)).continuous))
                    filter_upwards [ho.mem_nhds hgt] with z hz
                    have := (hsupp_u j (z (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => z r.castSucc) (hz.imp le_of_lt le_of_lt)).1
                    have hzeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => z r.castSucc, z (Fin.last m)) = z := by
                      ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                        (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                    simpa [uSlice, hzeq] using this
                  simp [testGrad, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv]
              convert HasCompactSupport.comp_left hcs_tg (g := fun r : ℝ => r ^ 2) (by norm_num) using 1
              rfl)
        have hi_pair : ∀ j l, Integrable (fun x => B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x)) volume := fun j l =>
          (((hi_tg j).add (hi_tg l)).mono'
            (((((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const).mul
              (((sys.test l).1.continuous_fderiv (by simp)).clm_apply continuous_const))).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              dsimp only [Pi.mul_apply, Pi.add_apply]
              rw [Real.norm_eq_abs, abs_mul]
              have hab_le : |testGrad (sys.u j) k x| * |testGrad (sys.u l) k x| ≤
                  testGrad (sys.u j) k x ^ 2 + testGrad (sys.u l) k x ^ 2 := by
                have hsq1 : |testGrad (sys.u j) k x| ^ 2 = testGrad (sys.u j) k x ^ 2 := sq_abs _
                have hsq2 : |testGrad (sys.u l) k x| ^ 2 = testGrad (sys.u l) k x ^ 2 := sq_abs _
                nlinarith [sq_nonneg (|testGrad (sys.u j) k x| - |testGrad (sys.u l) k x|), sq_nonneg (testGrad (sys.u j) k x), sq_nonneg (testGrad (sys.u l) k x)]
              exact hab_le)).const_mul _
        rw [integral_finsetSum (f := fun j x => ∑ l, B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x)) _ fun j _ => integrable_finsetSum _ fun l _ => hi_pair j l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum (f := fun l x => B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x)) _ fun l _ => hi_pair j l]
        exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      have hFub_u : ∀ i : Fin N,
          ∫ t in a..b, ∫ y : EuclideanSpace ℝ (Fin m), (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 =
          ∑ j : Fin N, B i j ^ 2 := fun i => by
        have hfull_t : ∫ t in a..b, ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 =
            ∫ t : ℝ, ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 := by
          rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioc a b
            · simp [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h0 : ∀ j y, uSlice (sys.u j) t y = 0 := fun j y =>
                (hsupp_u j t y (Or.inr (by
                  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
                  rcases ht with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith))).1
              simp [h0])
        have hprod_u : Integrable (fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
            (∑ j, B i j * sys.u j (euclSnocEquiv m p)) ^ 2) (volume.prod volume) := by
          change Integrable ((fun x => (∑ j, B i j * sys.u j x) ^ 2) ∘ euclSnocEquiv m) (volume.prod volume)
          refine ((euclSnocEquiv_measurePreserving m).integrable_comp_emb
            (euclSnocEquiv m).measurableEmbedding).mpr ?_
          have hcs_u : HasCompactSupport (fun x => ∑ j, B i j * sys.u j x) := by
            have : ∀ s : Finset (Fin N), HasCompactSupport (fun x => ∑ j ∈ s, B i j * sys.u j x) := fun s => by
              classical induction s using Finset.induction_on with
              | empty => simp [HasCompactSupport]
              | @insert b r hb ih =>
                rw [show (fun x => ∑ j ∈ insert b r, B i j * sys.u j x) =
                  fun x => B i b * sys.u b x + ∑ j ∈ r, B i j * sys.u j x from funext fun _ => Finset.sum_insert hb]
                exact (sys.test b).2.1.mul_left.add ih
            exact this Finset.univ
          have hcs_sq : HasCompactSupport (fun x => (∑ j, B i j * sys.u j x) ^ 2) := by
            convert HasCompactSupport.comp_left hcs_u (g := fun r : ℝ => r ^ 2) (by norm_num) using 1
            rfl
          exact ((continuous_finsetSum _ fun j _ => continuous_const.mul (sys.test j).1.continuous).pow 2).integrable_of_hasCompactSupport hcs_sq
        rw [hfull_t]
        change ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), (∑ j, B i j * sys.u j (euclSnocEquiv m (y, t))) ^ 2 = _
        rw [← MeasureTheory.integral_prod_symm (fun p : EuclideanSpace ℝ (Fin m) × ℝ => (∑ j, B i j * sys.u j (euclSnocEquiv m p)) ^ 2) hprod_u]
        rw [(euclSnocEquiv_measurePreserving m).integral_comp (euclSnocEquiv m).measurableEmbedding
            (fun x => (∑ j, B i j * sys.u j x) ^ 2),
          show (fun x => (∑ j, B i j * sys.u j x) ^ 2) = fun x => ∑ j, ∑ l, B i j * B i l * (sys.u j x * sys.u l x) by
            ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        have hi_u : ∀ j l, Integrable (fun x => B i j * B i l * (sys.u j x * sys.u l x)) volume := fun j l =>
          (((sys.test j).1.continuous.mul (sys.test l).1.continuous).integrable_of_hasCompactSupport
            ((sys.test j).2.1.mul_right)).const_mul _
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi_u j l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun l _ => hi_u j l]
        have : ∑ l : Fin N, ∫ x, B i j * B i l * (sys.u j x * sys.u l x) =
            ∑ l : Fin N, if j = l then B i j ^ 2 else 0 := Finset.sum_congr rfl fun l _ => by
          rw [integral_const_mul, sys.orthonormal j l]; by_cases h : j = l <;> simp [h, sq]
        rw [this, Finset.sum_ite_eq]; simp
      have hℓ_lb : ℓN ^ 2 * frobNormSq B ≤ ∑ i : Fin N, sys.ℓ i ^ 2 * ∑ j : Fin N, B i j ^ 2 := by
        rw [frobNormSq_eq_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓN_pos.le (hℓN_le i) 2)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsum_le : ∑ i : Fin N, (sys.ℓ i ^ 2 * ∑ j, B i j ^ 2) -
          ∫ t in a..b, (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace ≤ 0 := by
        have hpt : ∀ t ∈ Set.Icc a b,
            (∑ i : Fin N, sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
            (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace ≤
            ∑ i : Fin N, (((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
              sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
              ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) := fun t _ => by
          have hns := slice_normAS_sub_normAC_eq sys.test B t
          have hAS_nn : 0 ≤ normAS2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y) :=
            mul_nonneg (by positivity [Real.pi_pos]) (Finset.sum_nonneg fun _ _ =>
              integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have hdt_nn : 0 ≤ ∑ i : Fin N, ∫ y, (∑ j, B i j * uSliceDt (sys.u j) t y) ^ 2 :=
            Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
          have hrw : ∑ i : Fin N, ((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
              (sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
              (∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2)) =
              normAS2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y) -
              (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace +
              (∑ i : Fin N, ∫ y, (∑ j, B i j * uSliceDt (sys.u j) t y) ^ 2) +
              ∑ i : Fin N, sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 := by
            rw [show (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace =
                normAC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y) from rfl]
            simp_rw [Fin.sum_univ_castSucc]; dsimp only [uSliceDt] at hdt_nn ⊢
            have hns' := hns; dsimp only at hns'
            rw [hns']
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
          linarith [hAS_nn, hdt_nn, hrw]
        have hcont_l : Continuous (fun t => (∑ i : Fin N, sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
            (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace) :=
          (continuous_finsetSum _ fun i _ => continuous_const.mul (by
            have : ∀ t, ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 =
                ∑ j, ∑ l, B i j * B i l * ∫ y, uSlice (sys.u j) t y * uSlice (sys.u l) t y := fun t => by
              have hfn : (fun y : EuclideanSpace ℝ (Fin m) => (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) =
                fun y => ∑ j, ∑ l, B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y) :=
                funext fun y => by rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [hfn, integral_finsetSum (f := fun j y => ∑ l, B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y)) _ fun j _ =>
                  integrable_finsetSum _ fun l _ =>
                    ((uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_mul
                      (uSlice_integrable_and_memLp (sys.test l) t).2.1).const_mul _]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [integral_finsetSum (f := fun l y => B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y)) _ fun l _ =>
                ((uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_mul
                  (uSlice_integrable_and_memLp (sys.test l) t).2.1).const_mul _]
              exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
            simp_rw [this]
            exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
              continuous_const.mul ((EuclideanSpace.proj (j, l)).continuous.comp hgram0_cont))).sub hC2_cont
        have hcont_g : ∀ i k, Continuous (fun t => ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) := fun i k => by
          have hc_p : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (p.2, p.1))) ^ 2) :=
            (continuous_finsetSum _ fun j _ => continuous_const.mul
              ((((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
                (continuous_euclSnoc_prod m))).pow 2
          refine continuous_iff_continuousAt.mpr fun t0 => ?_
          obtain ⟨p0, _, hp0⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_isMaxOn
            ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), by simp [show 0 ≤ R by linarith]⟩ hc_p.norm.continuousOn
          let Mp : ℝ := ‖(∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (p0.2, p0.1))) ^ 2‖
          have hp0' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
              ‖(∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (p.2, p.1))) ^ 2‖ ≤ Mp := isMaxOn_iff.mp hp0
          refine continuousAt_of_dominated
            (bound := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R).indicator fun _ => Mp)
            (Eventually.of_forall fun t => (hc_p.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (by
              filter_upwards [Ioo_mem_nhds (by linarith : t0 - 1 < t0) (by linarith : t0 < t0 + 1)] with t ht
              exact Eventually.of_forall fun y => by
                by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
                · rw [Set.indicator_of_mem hy]; exact hp0' (t, y) ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
                · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
                  rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)]
                  have h0 : ∀ j, testGrad (sys.u j) k (euclSnocEquiv m (y, t)) = 0 := fun j => by
                    have hgt : R < ‖WithLp.toLp 2 (fun r : Fin m => y r)‖ := by simpa using hy
                    have hev : sys.u j =ᶠ[𝓝 (euclSnocEquiv m (y, t))] 0 := by
                      have ho : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) |
                          R < ‖WithLp.toLp 2 (fun r : Fin m => z r.castSucc)‖} :=
                        isOpen_lt continuous_const (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
                          (continuous_pi fun r => (EuclideanSpace.proj r.castSucc).continuous)))
                      filter_upwards [ho.mem_nhds (by simpa [euclSnocEquiv_apply, Fin.snoc_castSucc] using hgt)] with z hz
                      have := (hsupp_u j (z (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => z r.castSucc) (Or.inl hz.le)).1
                      have hzeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => z r.castSucc, z (Fin.last m)) = z := by
                        ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                          (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                      simpa [uSlice, hzeq] using this
                    simp [testGrad, ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv]
                  simp [h0])
            ((integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := eNorm_ne_top)).integrable_indicator measurableSet_closedBall)
            (Eventually.of_forall fun y => (hc_p.comp (continuous_id.prodMk continuous_const)).continuousAt)
        have hcont_u : ∀ i, Continuous (fun t => ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) := fun i => by
          have : ∀ t, ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 =
              ∑ j, ∑ l, B i j * B i l * ∫ y, uSlice (sys.u j) t y * uSlice (sys.u l) t y := fun t => by
            rw [show (fun y => (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) =
              fun y => ∑ j, ∑ l, B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y) by
                ext y; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
              integral_finsetSum (f := fun j y => ∑ l, B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y)) _ fun j _ =>
                integrable_finsetSum _ fun l _ =>
                  ((uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_mul
                    (uSlice_integrable_and_memLp (sys.test l) t).2.1).const_mul _]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [integral_finsetSum (f := fun l y => B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y)) _ fun l _ =>
              ((uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_mul
                (uSlice_integrable_and_memLp (sys.test l) t).2.1).const_mul _]
            exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
          simp_rw [this]
          exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
            continuous_const.mul ((EuclideanSpace.proj (j, l)).continuous.comp hgram0_cont)
        have hcont_r : Continuous (fun t => ∑ i : Fin N, (((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
            sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
            ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2)) :=
          continuous_finsetSum _ fun i _ => ((continuous_finsetSum _ fun k _ => hcont_g i k).add
            (continuous_const.mul (hcont_u i))).sub (hcont_u i)
        have hm := intervalIntegral.integral_mono_on (μ := volume) hab (hcont_l.intervalIntegrable a b) (hcont_r.intervalIntegrable a b) hpt
        have hl_eq : ∫ t in a..b, ((∑ i : Fin N, sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
            (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace) =
            ∑ i : Fin N, (sys.ℓ i ^ 2 * ∑ j, B i j ^ 2) -
            ∫ t in a..b, (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace := by
          have hsi : IntervalIntegrable (fun t => ∑ i : Fin N, sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) volume a b :=
            (continuous_finsetSum _ fun i _ => continuous_const.mul (hcont_u i)).intervalIntegrable a b
          have hci : IntervalIntegrable (fun t => (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace) volume a b :=
            hC2_cont.intervalIntegrable a b
          have hsub := intervalIntegral.integral_sub hsi hci
          have hsum := intervalIntegral.integral_finsetSum (s := Finset.univ) (μ := volume)
            (f := fun i t => sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2)
            (fun i _ => (continuous_const.mul (hcont_u i)).intervalIntegrable a b)
          rw [hsub, hsum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul, hFub_u i]
        have hr_eq : ∫ t in a..b, ∑ i : Fin N, (((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
            sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
            ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) =
            ∑ i : Fin N, ((∑ j, ∑ l, B i j * B i l * testEnergyBilin (sys.u j) (sys.u l)) +
              sys.ℓ i ^ 2 * (∑ j, B i j ^ 2) - ∑ j, B i j ^ 2) := by
          have hsum_i := intervalIntegral.integral_finsetSum (s := Finset.univ) (μ := volume)
            (f := fun i t => ((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
              sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) -
              ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2)
            (fun i _ => (((continuous_finsetSum _ fun k _ => hcont_g i k).add
              (continuous_const.mul (hcont_u i))).sub (hcont_u i)).intervalIntegrable a b)
          rw [hsum_i]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hgi : IntervalIntegrable (fun t => ∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) volume a b :=
            (continuous_finsetSum _ fun k _ => hcont_g i k).intervalIntegrable a b
          have hui : IntervalIntegrable (fun t => ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) volume a b :=
            (hcont_u i).intervalIntegrable a b
          have h1 := intervalIntegral.integral_sub (hgi.add (hui.const_mul (sys.ℓ i ^ 2))) hui
          have h2 := intervalIntegral.integral_add hgi (hui.const_mul (sys.ℓ i ^ 2))
          have h3 := intervalIntegral.integral_finsetSum (s := Finset.univ) (μ := volume)
            (f := fun k t => ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2)
            (fun k _ => (hcont_g i k).intervalIntegrable a b)
          have h4 : ∫ t in a..b, sys.ℓ i ^ 2 * ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 =
              sys.ℓ i ^ 2 * ∫ t in a..b, ∫ y, (∑ j, B i j * uSlice (sys.u j) t y) ^ 2 :=
            intervalIntegral.integral_const_mul _ _
          rw [h1, h2, h3, h4, hFub_u i]
          simp_rw [hFub_grad i]; congr 2; unfold testEnergyBilin; simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
        linarith [hm, hl_eq, hr_eq, htri]
      linarith
    have hupper : (η / 2) * (Fshoot B).trace ≤ η * ρ * N + (b - a) * Λ.trace - (1 / (8 * Real.pi)) * (ℓN ^ 2 * frobNormSq B) := by
      have h1 : ∫ t in a..b, (Λ.trace - (KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)).trace -
              η * (matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _)).trace) ≤
          (b - a) * Λ.trace - (1 / (8 * Real.pi)) * ∫ t in a..b, (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace := by
        have hstep : ∀ t ∈ Set.Icc a b,
            Λ.trace - (KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)).trace -
              η * (matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _)).trace ≤
            Λ.trace - (1 / (8 * Real.pi)) * (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace := fun t _ => by
          have hk := hK_lb t
          have hm := mul_nonneg hη_pos.le (hM_nn t)
          have hdiv : (gramC2 fun i y => ∑ j, B i j * uSlice (sys.u j) t y).trace / (8 * Real.pi) ≤
              (KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
                (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)).trace :=
            (div_le_iff₀ (by positivity [Real.pi_pos] : 0 < 8 * Real.pi)).mpr (by linarith [hk])
          have hmul : (1 / (8 * Real.pi)) * (gramC2 fun i y => ∑ j, B i j * uSlice (sys.u j) t y).trace =
              (gramC2 fun i y => ∑ j, B i j * uSlice (sys.u j) t y).trace / (8 * Real.pi) := by ring
          linarith [hdiv, hmul, hm]
        have hi_l : IntervalIntegrable (fun t => Λ.trace - (KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)).trace -
              η * (matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
              (truncMat_isHermitian _ _ _)).trace) volume a b := by
          have h := htr_int.const_mul (η / 2)
          exact h.congr fun t _ => by
            dsimp only [odeF]; rw [ofFrob_toFrob, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_sub,
              Matrix.trace_smul, smul_eq_mul]; field_simp [hη_pos.ne']
        have hi_r : IntervalIntegrable (fun t => Λ.trace - (1 / (8 * Real.pi)) *
            (gramC2 (fun i y => ∑ j, B i j * uSlice (sys.u j) t y)).trace) volume a b :=
          intervalIntegrable_const.sub ((hC2_cont.intervalIntegrable a b).const_mul _)
        calc _ ≤ ∫ t in a..b, (Λ.trace - (1 / (8 * Real.pi)) * (gramC2 _).trace) :=
              intervalIntegral.integral_mono_on hab hi_l hi_r hstep
          _ = _ := by rw [intervalIntegral.integral_sub intervalIntegrable_const ((hC2_cont.intervalIntegrable a b).const_mul _),
                intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      linarith [hF_tr, h1, mul_le_mul_of_nonneg_left hC2_lb (by positivity [Real.pi_pos] : 0 ≤ 1 / (8 * Real.pi))]
    have hlt0 : η * ρ * N + (b - a) * Λ.trace - (1 / (8 * Real.pi)) * (ℓN ^ 2 * frobNormSq B) < 0 := by
      have h1 : η * ρ * (N : ℝ) ≤ (N : ℝ) := by
        have hηρ : η * ρ ≤ 1 := by nlinarith [hη_pos, hη_lt_half, hρ_pos, hρ_lt1]
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      have h2 : (8 * Real.pi / ℓN ^ 2) * ((N : ℝ) + (b - a) * Λ.trace) < frobNormSq B := by dsimp [R_max] at hBR; linarith
      have h3 : (N : ℝ) + (b - a) * Λ.trace < (ℓN ^ 2 / (8 * Real.pi)) * frobNormSq B := by
        calc _ = (ℓN ^ 2 / (8 * Real.pi)) * ((8 * Real.pi / ℓN ^ 2) * ((N : ℝ) + (b - a) * Λ.trace)) := by
              field_simp [hℓN_pos.ne', Real.pi_pos.ne']
          _ < _ := mul_lt_mul_of_pos_left h2 (by positivity [Real.pi_pos])
      rw [show (1 / (8 * Real.pi)) * (ℓN ^ 2 * frobNormSq B) = (ℓN ^ 2 / (8 * Real.pi)) * frobNormSq B by ring]
      linarith
    have : (η / 2) * (Fshoot B).trace < 0 := lt_of_le_of_lt hupper hlt0
    exact (mul_neg_iff.mp this).resolve_right (fun h => by linarith [h.1]) |>.2
  have hBR_of_zero : ∀ B, IsLowerTri B → Fshoot B = 0 → frobNormSq B ≤ R_max := fun B hB h0 => by
    by_contra hgt; push Not at hgt
    have := hF_coerc_R B hB hgt.le
    rw [h0, Matrix.trace_zero] at this; linarith
  -- Obtain a zero `B` with `Fshoot B = 0` and uniform bound `frobNormSq B ≤ R_max`!
  obtain ⟨B, hB, hF0⟩ := equivariant_zero_exists hN1 Fshoot hF_cont hF_sym hF_equiv hF_row
    ⟨R_max, hR_max_pos, hF_coerc_R⟩
  have hBR : frobNormSq B ≤ R_max := hBR_of_zero B hB hF0
  -- Apply `upper_barrier_le_rho` & `lower_barrier_ge_neg_rho` so `truncMat ρ (T t) = T t` on `[a, b]`!
  let Tpath (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    if ht : t ∈ Set.Icc a b then ofFrob (Tsol B t) else 0
  have hTpath_h : ∀ t, (Tpath t).IsHermitian := fun t => by
    dsimp only [Tpath]; split_ifs with ht
    · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (hT_sym B t ht).eq
    · exact Matrix.isHermitian_zero
  let Kpath (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    KmatG (truncMat ρ (Tpath t) (hTpath_h t)) (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ)
  have hKpath_psd : ∀ t ∈ Set.Icc a b, (Kpath t).PosSemidef := fun t _ => by
    have hspec_t : ∀ i, |(truncMat_isHermitian ρ (Tpath t) (hTpath_h t)).eigenvalues i| ≤ cap :=
      truncMat_spec_le hρ_pos hρ_lt1 _ _
    have hG_psd : (B * gramU sys.u t * Bᵀ).PosSemidef := by
      have hGs : (gramU sys.u t)ᵀ = gramU sys.u t := (gramC_isSymm _).eq
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
        change (B * gramU sys.u t * Bᵀ)ᵀ = B * gramU sys.u t * Bᵀ
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGs, Matrix.mul_assoc], fun v => ?_⟩
      have hG := gramC_posSemidef (fun j => uSlice (sys.u j) t) fun j => (uSlice_integrable_and_memLp (sys.test j) t).1
      have h := hG.dotProduct_mulVec_nonneg (Bᵀ.mulVec v)
      have hG_eq : gramC (fun j => uSlice (sys.u j) t) = gramU sys.u t := rfl
      rw [hG_eq] at h
      simpa [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] using h
    exact KmatG_posSemidef _ _ (fun i => lt_of_le_of_lt (hspec_t i) hcap_lt1) hG_psd
  have hTpath_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun s => toFrob (Tpath s))
        (toFrob ((2 / η) • (Λ - Kpath t - η • matM (truncMat ρ (Tpath t) (hTpath_h t)) (truncMat_isHermitian _ _ _))))
        (Set.Icc a b) t := fun t ht => by
    have hcongr : ∀ s ∈ Set.Icc a b, toFrob (Tpath s) = Tsol B s := fun s hs => by
      dsimp only [Tpath]; rw [dif_pos hs, toFrob_ofFrob]
    have hd := (hT_deriv B t ht).congr hcongr (hcongr t ht)
    refine hd.congr_deriv ?_
    have hEq : symPart (ofFrob (Tsol B t)) = Tpath t := by
      simp only [Tpath, dite_eq_left ht]; exact symPart_eq_self_of_isSymm (hT_sym B t ht)
    have htr : truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _) =
        truncMat ρ (Tpath t) (hTpath_h t) :=
      truncMat_congr _ _ hEq
    have hK := KmatG_congr (G := B * gramU sys.u t * Bᵀ)
      (truncMat_isHermitian ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
      (truncMat_isHermitian ρ (Tpath t) (hTpath_h t)) htr
    have hM := matM_congr
      (truncMat_isHermitian ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
      (truncMat_isHermitian ρ (Tpath t) (hTpath_h t)) htr
    change toFrob ((2 / η) • (Λ - KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
        (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) -
      η • matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
        (truncMat_isHermitian _ _ _))) = _
    rw [hK, hM]
  have hTpath_a : Tpath a = ρ • 1 := by simp [Tpath, hab, hT_init B, ofFrob_toFrob]
  have hTpath_b : Tpath b = (-ρ) • 1 := by
    have hmem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have hb_eq : Tpath b = ofFrob (Tsol B b) := by dsimp only [Tpath]; rw [dite_eq_left hmem]
    rw [hb_eq]
    have : ofFrob (Tsol B b) + ρ • 1 = 0 := hF0
    ext i j; have h := congrFun (congrFun this i) j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linarith
  have hTpath_spec : ∀ t : ℝ, ∀ i : Fin N, |(hTpath_h t).eigenvalues i| ≤ ρ := fun t i => by
    by_cases ht : t ∈ Set.Icc a b
    · exact abs_le.mpr
        ⟨lower_barrier_ge_neg_rho hab hη_pos hρ_pos hρ_lt1 (by linarith [hρ_sq]) hℓ_le1 hTpath_h hKpath_psd hTpath_deriv hTpath_b t ht i,
         upper_barrier_le_rho hab hη_pos hρ_pos hρ_lt1 (by linarith [hρ_sq]) hℓ_le1 hTpath_h hKpath_psd hTpath_deriv hTpath_a t ht i⟩
    · have h0 : Tpath t = 0 := by dsimp only [Tpath]; rw [dite_eq_right ht]
      have hev : (hTpath_h t).eigenvalues i = 0 := by
        have h1 := (hTpath_h t).mulVec_eigenvectorBasis i
        have h2 : (Tpath t).mulVec ((hTpath_h t).eigenvectorBasis i) = 0 :=
          (congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M.mulVec _) h0).trans (Matrix.zero_mulVec _)
        have h3 : (hTpath_h t).eigenvalues i • ((hTpath_h t).eigenvectorBasis i).ofLp = 0 :=
          h1.symm.trans h2
        have hne : ((hTpath_h t).eigenvectorBasis i).ofLp ≠ 0 := by
          intro hz
          have hnorm := (hTpath_h t).eigenvectorBasis.orthonormal.1 i
          have hz' : (hTpath_h t).eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 hz
          rw [hz', norm_zero] at hnorm; norm_num at hnorm
        exact (smul_eq_zero.mp h3).resolve_right hne
      rw [hev, abs_zero]; exact hρ_pos.le
  have hTpath_trunc : ∀ t ∈ Set.Icc a b, truncMat ρ (Tpath t) (hTpath_h t) = Tpath t :=
    fun t _ => truncMat_eq_self hρ_pos hρ_lt1 (Tpath t) (hTpath_h t) (hTpath_spec t)
  refine ⟨B, Tpath, hTpath_h, hB, hBR,
    (hT_cont B).congr (fun s hs => by dsimp only [Tpath]; rw [dif_pos hs, toFrob_ofFrob]),
    hTpath_a, hTpath_b, hTpath_spec, ?_, ?_⟩
  · intro t ht
    refine (hTpath_deriv t ht).congr_deriv ?_
    have htr := hTpath_trunc t ht
    have hK := KmatG_congr (G := B * gramU sys.u t * Bᵀ) (truncMat_isHermitian ρ (Tpath t) (hTpath_h t)) (hTpath_h t) htr
    have hM := matM_congr (truncMat_isHermitian ρ (Tpath t) (hTpath_h t)) (hTpath_h t) htr
    change toFrob ((2 / η) • (Λ - KmatG (truncMat ρ (Tpath t) (hTpath_h t)) (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) -
      η • matM (truncMat ρ (Tpath t) (hTpath_h t)) (truncMat_isHermitian _ _ _))) = _
    rw [hK, hM]
  · have hc := (hodeF_cont B).comp_continuousOn (continuousOn_id.prodMk (hT_cont B))
    refine hc.congr fun t ht => ?_
    have hEq : symPart (ofFrob (Tsol B t)) = Tpath t := by
      simp only [Tpath, dite_eq_left ht]; exact symPart_eq_self_of_isSymm (hT_sym B t ht)
    have htr : truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _) = Tpath t :=
      (truncMat_congr _ _ hEq).trans (hTpath_trunc t ht)
    have hK := KmatG_congr (G := B * gramU sys.u t * Bᵀ)
      (truncMat_isHermitian ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _)) (hTpath_h t) htr
    have hM := matM_congr
      (truncMat_isHermitian ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _)) (hTpath_h t) htr
    change _ = toFrob ((2 / η) • (Λ - KmatG (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
        (truncMat_isHermitian _ _ _) (B * gramU sys.u t * Bᵀ) -
      η • matM (truncMat ρ (symPart (ofFrob (Tsol B t))) (symPart_isHermitian _))
        (truncMat_isHermitian _ _ _)))
    rw [hK, hM]

set_option maxHeartbeats 1200000 in
/-- Main path integral bound (`sec:path`):
for `m ≥ 1`, open `Ω ⊆ ℝ^{m+1}` of finite measure, and any `AdmissibleSystem (m + 1) Ω`,
`4 * ∑ i, sys.ℓ i ≤ 4 * (rieszConstant (m + 1) * |Ω| - ((2π)^m)⁻¹ * (gammaC / 4) * ∫ sectionRem)`. -/
theorem path_riesz_bound {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    (sys : AdmissibleSystem (m + 1) Ω) :
    4 * (∑ i : Fin sys.N, sys.ℓ i) ≤
      4 * (rieszConstant (m + 1) * (volume Ω).toReal -
        ((2 * Real.pi) ^ m)⁻¹ * (gammaC / 4) * ∫ t : ℝ, sectionRem m (sectionSlice Ω t)) := by
  by_cases hN0 : sys.N = 0
  · have hrem := sectionRem_le_riesz hm hopen.measurableSet hfin
    have : ∑ i : Fin sys.N, sys.ℓ i = 0 := by simp [hN0]
    rw [this, mul_zero]; linarith
  have hN1 : 1 ≤ sys.N := sys.hN
  set N : ℕ := sys.N
  set Λ : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal sys.ℓ
  have hΛ_sym : Λ.IsSymm := Matrix.diagonal_transpose _
  have hℓ_pos : ∀ i : Fin N, 0 < sys.ℓ i := sys.ℓ_pos
  have hℓ_le1 : ∀ i : Fin N, sys.ℓ i ≤ 1 := fun i => (sys.ℓ_lt_one i).le
  set S_ℓ : Finset ℝ := Finset.univ.image sys.ℓ
  have hS_ne : S_ℓ.Nonempty := Finset.image_nonempty.mpr ⟨(⟨0, hN1⟩ : Fin sys.N), Finset.mem_univ _⟩
  set ℓmin : ℝ := S_ℓ.min' hS_ne
  have hℓmin_pos : 0 < ℓmin := by
    have hmem := Finset.min'_mem S_ℓ hS_ne
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    change 0 < S_ℓ.min' hS_ne
    rw [← hi]; exact hℓ_pos i
  have hℓmin_le : ∀ i : Fin N, ℓmin ≤ sys.ℓ i := fun i =>
    Finset.min'_le S_ℓ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  set ℓN : ℝ := sys.ℓ ⟨N - 1, by omega⟩
  have hℓN_pos : 0 < ℓN := hℓ_pos _
  have hℓN_le : ∀ i : Fin N, ℓN ≤ sys.ℓ i := fun i => sys.ℓ_anti (by change i.val ≤ N - 1; omega)
  -- Common compact support interval `[a, b]` containing all `u_j`.
  have hsupp_ex : ∃ R : ℝ, 1 ≤ R ∧ ∀ j : Fin N, ∀ t y, R ≤ ‖y‖ ∨ R ≤ |t| →
      uSlice (sys.u j) t y = 0 ∧ uSliceDt (sys.u j) t y = 0 := by
    choose Rj hRj1 h0j h0dj _ using fun j => uSlice_continuous_and_compact (sys.test j)
    refine ⟨max 1 (Finset.univ.sup' ⟨⟨0, hN1⟩, Finset.mem_univ _⟩ Rj), le_max_left _ _, fun j t y h => ?_⟩
    have hle : Rj j ≤ max 1 (Finset.univ.sup' ⟨⟨0, hN1⟩, Finset.mem_univ _⟩ Rj) :=
      (Finset.le_sup' Rj (Finset.mem_univ j)).trans (le_max_right _ _)
    exact ⟨h0j j t y (h.imp (fun hy => hle.trans hy) (fun ht => hle.trans ht)),
      h0dj j t y (h.imp (fun hy => hle.trans hy) (fun ht => hle.trans ht))⟩
  obtain ⟨R, hR1, hsupp_u⟩ := hsupp_ex
  set a : ℝ := -R - 1
  set b : ℝ := R + 1
  have hab : a ≤ b := by linarith
  have hba_pos : 0 < b - a := by linarith
  have hG_end : ∀ t, t = a ∨ t = b → gramU sys.u t = 0 := fun t ht => by
    have hz : ∀ j y, uSlice (sys.u j) t y = 0 := fun j y =>
      (hsupp_u j t y (Or.inr (by
        rcases ht with rfl | rfl
        · rw [abs_of_neg (by linarith : a < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < b)]; linarith))).1
    ext i j; unfold gramU gramC; simp [hz, Ahat, fourierBar]
  have hG_cont : Continuous (fun t => toFrob (gramU sys.u t)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp (continuous_pi fun ⟨i, j⟩ =>
      continuous_iff_continuousAt.mpr fun t => (gramU_hasDerivAt sys.test t i j).continuousAt)
  obtain ⟨tG0, _, htG0⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn ⟨a, le_rfl, hab⟩ hG_cont.norm.continuousOn
  set MG : ℝ := frobNorm (gramU sys.u tG0)
  have hMG_bd : ∀ t ∈ Set.Icc a b, frobNorm (gramU sys.u t) ≤ MG := fun t ht => by
    simpa [norm_toFrob] using htG0 ht
  -- Uniform bound `R_max` on `frobNormSq B` across all `η ∈ (0, min (ℓmin / 2) 1)`.
  set R_max : ℝ := (8 * Real.pi / ℓN ^ 2) * ((N : ℝ) + (b - a) * Λ.trace) + 1
  have hR_max_pos : 0 < R_max := by
    have : 0 ≤ Λ.trace := Finset.sum_nonneg fun i _ => by
      dsimp only [Λ, Matrix.trace, Matrix.diag]; rw [Matrix.diagonal_apply_eq]; exact (hℓ_pos i).le
    positivity [Real.pi_pos]
  -- Bound on `H(t) := max 1 (gram0 A_t).trace` for `frobNormSq B ≤ R_max`.
  have hgram0_cont : Continuous (fun t => toFrob (Matrix.of fun i j => ∫ y, uSlice (sys.u i) t y * uSlice (sys.u j) t y)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp (continuous_pi fun ⟨i, j⟩ => ?_)
    have hc_prod : ∀ k, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => uSlice (sys.u k) p.1 p.2) := fun k =>
      (sys.test k).1.continuous.comp (continuous_euclSnoc_prod m)
    refine continuous_iff_continuousAt.mpr fun t => ?_
    set Kt : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Set.Icc (t - 1) (t + 1) ×ˢ Metric.closedBall 0 R
    have hKt : IsCompact Kt := (isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_closedBall 0 R)
    obtain ⟨p0, _, hp0⟩ := hKt.exists_isMaxOn
      ⟨(t, (0 : EuclideanSpace ℝ (Fin m))), by simp [Kt, show 0 ≤ R by linarith]⟩
      ((hc_prod i).mul (hc_prod j)).norm.continuousOn
    let M0 : ℝ := ‖uSlice (sys.u i) p0.1 p0.2 * uSlice (sys.u j) p0.1 p0.2‖
    have hp0' : ∀ p ∈ Kt, ‖uSlice (sys.u i) p.1 p.2 * uSlice (sys.u j) p.1 p.2‖ ≤ M0 := isMaxOn_iff.mp hp0
    have hKR : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) := measurableSet_closedBall
    refine continuousAt_of_dominated
      (bound := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R).indicator fun _ => M0)
      (Eventually.of_forall fun s => (((hc_prod i).comp (continuous_const.prodMk continuous_id)).mul
        ((hc_prod j).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
        have hst : s ∈ Set.Icc (t - 1) (t + 1) := ⟨hs.1.le, hs.2.le⟩
        exact Eventually.of_forall fun y => by
          by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
          · rw [Set.indicator_of_mem hy]; exact hp0' (s, y) ⟨hst, hy⟩
          · rw [Set.indicator_of_notMem hy]
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
            rw [(hsupp_u i s y (Or.inl hy.le)).1, zero_mul, norm_zero])
      ((continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).integrable_indicator hKR)
      (Eventually.of_forall fun y => (((hc_prod i).comp (continuous_id.prodMk continuous_const)).mul
        ((hc_prod j).comp (continuous_id.prodMk continuous_const))).continuousAt)
  -- Uniform upper bound on `(gram0_u t).trace` for `t ∈ [a, b]` from `hgram0_cont`.
  obtain ⟨tg0, _, htg0⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn ⟨a, le_rfl, hab⟩
    (continuous_finsetSum (Finset.univ : Finset (Fin N)) fun j _ =>
      (EuclideanSpace.proj (j, j)).continuous.comp hgram0_cont).norm.continuousOn
  set M_g0 : ℝ := max 1 (∑ j : Fin N, ∫ y, uSlice (sys.u j) tg0 y ^ 2)
  set H_glob : ℝ := max 1 (Real.sqrt (R_max * M_g0))
  have hH_glob_pos : 0 < H_glob := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- For any `η ∈ (0, min (ℓmin / 2) (min (1 / 2) (2 / H_glob ^ 2)))`, shoot, bound `ℬ(a) - ℬ(b)`, and take `η ↓ 0`!
  set η0 : ℝ := min (ℓmin / 2) (min (1 / 2) (2 / H_glob ^ 2))
  have hη0_pos : 0 < η0 := by positivity
  suffices hη_bound : ∀ η : ℝ, 0 < η → η < η0 →
      4 * Real.sqrt (1 - η ^ 2) * (∑ i : Fin N, sys.ℓ i) - 4 * η * (N : ℝ) * Real.arcsin (Real.sqrt (1 - η ^ 2)) ≤
      4 * (rieszConstant (m + 1) * (volume Ω).toReal -
        ((2 * Real.pi) ^ m)⁻¹ * (gammaC / 4) * ∫ t : ℝ, sectionRem m (sectionSlice Ω t)) +
      η * (b - a) * (1 / 2) * H_glob ^ 4 by
    have ht_l : Tendsto (fun n : ℕ => 4 * Real.sqrt (1 - (η0 / (n + 2 : ℝ)) ^ 2) * (∑ i : Fin N, sys.ℓ i) -
        4 * (η0 / (n + 2 : ℝ)) * (N : ℝ) * Real.arcsin (Real.sqrt (1 - (η0 / (n + 2 : ℝ)) ^ 2)))
        atTop (𝓝 (4 * (∑ i : Fin N, sys.ℓ i))) := by
      have h0 : Tendsto (fun n : ℕ => η0 / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hr : Tendsto (fun n : ℕ => Real.sqrt (1 - (η0 / (n + 2 : ℝ)) ^ 2)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (h0.pow 2)).sqrt
      have ha := (Real.continuous_arcsin.tendsto 1).comp hr
      simpa using ((hr.const_mul 4).mul_const _).sub (((h0.const_mul 4).mul_const _).mul ha)
    have ht_r : Tendsto (fun n : ℕ =>
        4 * (rieszConstant (m + 1) * (volume Ω).toReal -
          ((2 * Real.pi) ^ m)⁻¹ * (gammaC / 4) * ∫ t : ℝ, sectionRem m (sectionSlice Ω t)) +
        (η0 / (n + 2 : ℝ)) * (b - a) * (1 / 2) * H_glob ^ 4)
        atTop (𝓝 (4 * (rieszConstant (m + 1) * (volume Ω).toReal -
          ((2 * Real.pi) ^ m)⁻¹ * (gammaC / 4) * ∫ t : ℝ, sectionRem m (sectionSlice Ω t)))) := by
      have h0 : Tendsto (fun n : ℕ => η0 / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (((h0.mul_const _).mul_const _).mul_const _)
    exact le_of_tendsto_of_tendsto ht_l ht_r (Eventually.of_forall fun n =>
      hη_bound (η0 / (n + 2 : ℝ)) (by positivity) (div_lt_self hη0_pos (by exact_mod_cast (by omega : 1 < n + 2))))
  intro η hη_pos hη_lt
  have hη_lt_ℓ : η < ℓmin := lt_of_lt_of_le hη_lt ((min_le_left _ _).trans (by linarith))
  have hη_lt_half : η < 1 / 2 := lt_of_lt_of_le hη_lt ((min_le_right _ _).trans (min_le_left _ _))
  set ρ : ℝ := Real.sqrt (1 - η ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith)
  have hρ_lt1 : ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hρ_sq : ρ ^ 2 = 1 - η ^ 2 := Real.sq_sqrt (by nlinarith)
  have hη_Mρ : η * (Real.sqrt (1 - ρ ^ 2))⁻¹ = 1 := by
    rw [show 1 - ρ ^ 2 = η ^ 2 by linarith, Real.sqrt_sq hη_pos.le, mul_inv_cancel₀ hη_pos.ne']
  obtain ⟨B, Tpath, hTpath_h, hB, hBR, hTpath_cont, hTpath_a, hTpath_b, hTpath_spec, hTpath_deriv, hTp'path_cont⟩ :=
    path_shooting_exists hm hopen hfin sys R hR1 hsupp_u hG_cont MG hMG_bd hgram0_cont η hη_pos hη_lt_ℓ hη_lt_half
  let Kpath (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    KmatG (Tpath t) (hTpath_h t) (B * gramU sys.u t * Bᵀ)
  let Tp'path (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    (2 / η) • (Λ - Kpath t - η • matM (Tpath t) (hTpath_h t))
  let Gpath (t : ℝ) : Matrix (Fin N) (Fin N) ℝ := B * gramU sys.u t * Bᵀ
  let Gpath' (t : ℝ) : Matrix (Fin N) (Fin N) ℝ := B * gramU' sys.u t * Bᵀ
  let Bfn (t : ℝ) : ℝ :=
    2 * (Λ * Tpath t).trace - (matF (Tpath t) (hTpath_h t) * Gpath t).trace -
      2 * η * (symMatFun (arcsinExt ρ) (Tpath t) (hTpath_h t)).trace
  let Bfn' (t : ℝ) : ℝ :=
    η * frobNormSq (Tp'path t) - (matF (Tpath t) (hTpath_h t) * Gpath' t).trace
  have hB_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Bfn (Bfn' t) (Set.Icc a b) t := fun t ht => by
    set Tp' : Matrix (Fin N) (Fin N) ℝ := Tp'path t
    have hTp_eq : Tp' = (2 / η) • (Λ - Kpath t - η • matM (Tpath t) (hTpath_h t)) := rfl
    have hTd : HasDerivWithinAt (fun s => toFrob (Tpath s)) (toFrob Tp') (Set.Icc a b) t :=
      hTpath_deriv t ht
    have hGd : HasDerivWithinAt (fun s => toFrob (Gpath s)) (toFrob (Gpath' t)) (Set.Icc a b) t := by
      have hcoord : ∀ p : Fin N × Fin N, HasDerivAt (fun s => Gpath s p.1 p.2) (Gpath' t p.1 p.2) t := fun ⟨i, j⟩ => by
        have hsum : HasDerivAt (fun s => ∑ k, (∑ l, B i l * gramU sys.u s l k) * B j k)
            (∑ k, (∑ l, B i l * gramU' sys.u t l k) * B j k) t :=
          HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun l _ =>
            (gramU_hasDerivAt sys.test t l k).const_mul (B i l)).mul_const (B j k)
        exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => by
          dsimp only [Gpath]; simp only [Matrix.mul_apply, Matrix.transpose_apply])
          |>.congr_deriv (by dsimp only [Gpath']; simp only [Matrix.mul_apply, Matrix.transpose_apply])
      exact ((WithLp.linearEquiv 2 ℝ (Fin N × Fin N → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mpr hcoord)).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun s => 2 * (Λ * Tpath s).trace) (2 * (Λ * Tp').trace) (Set.Icc a b) t := by
      have hsum : HasDerivWithinAt (fun s => ∑ i, ∑ j, Λ i j * Tpath s j i)
          (∑ i, ∑ j, Λ i j * Tp' j i) (Set.Icc a b) t :=
        HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
          ((EuclideanSpace.proj (𝕜 := ℝ) (j, i)).hasFDerivAt.comp_hasDerivWithinAt t hTd).const_mul _
      exact (hsum.congr (fun s _ => rfl) rfl).const_mul 2
    have h2 : HasDerivWithinAt (fun s => (matF (Tpath s) (hTpath_h s) * Gpath s).trace)
        (2 * (Kpath t * Tp').trace + (matF (Tpath t) (hTpath_h t) * Gpath' t).trace) (Set.Icc a b) t := by
      have := hasDerivWithinAt_trace_matF_gramC hTpath_h hρ_pos.le hρ_lt1 hTpath_spec hTd hGd
      have hK_eq : (Matrix.of fun i j => (∫ v in Set.Ioo (-1 : ℝ) 1,
          (matRes v (Tpath t) (hTpath_h t) * Gpath t * matRes v (Tpath t) (hTpath_h t)) i j) / Real.pi) = Kpath t := by
        rfl
      rwa [hK_eq] at this
    have h3 : HasDerivWithinAt (fun s => 2 * η * (symMatFun (arcsinExt ρ) (Tpath s) (hTpath_h s)).trace)
        (2 * η * (matM (Tpath t) (hTpath_h t) * Tp').trace) (Set.Icc a b) t := by
      have := (hasDerivWithinAt_trace_symMatFun (Real.rpow_nonneg (by nlinarith) _)
        (arcsinExt_hasDerivAt hρ_pos hρ_lt1) (arcsinExtDeriv_lip hρ_pos hρ_lt1) hTpath_h hTd).const_mul (2 * η)
      have hM_eq : symMatFun (arcsinExtDeriv ρ) (Tpath t) (hTpath_h t) = matM (Tpath t) (hTpath_h t) :=
        symMatFun_congr (hTpath_h t) fun i => arcsinExtDeriv_eq (hTpath_spec t i)
      rwa [hM_eq] at this
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hsq : 2 * ((Λ - Kpath t - η • matM (Tpath t) (hTpath_h t)) * Tp').trace = η * frobNormSq Tp' := by
      have hdiff : Λ - Kpath t - η • matM (Tpath t) (hTpath_h t) = (η / 2) • Tp' := by
        rw [hTp_eq, smul_smul]; have : (η / 2) * (2 / η) = 1 := by field_simp [hη_pos.ne']
        rw [this, one_smul]
      rw [hdiff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        show (Tp' * Tp').trace = frobNormSq Tp' by
          have hs : Tp'ᵀ = Tp' := by
            rw [hTp_eq, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_sub,
              Matrix.transpose_smul, hΛ_sym.eq, (KmatG_isSymm _ _ (by
                change (B * gramU sys.u t * Bᵀ)ᵀ = B * gramU sys.u t * Bᵀ
                have hgu_s : (gramU sys.u t)ᵀ = gramU sys.u t := by
                  unfold gramU; exact (gramC_isSymm _).eq
                rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                  hgu_s, Matrix.mul_assoc])).eq,
              show (matM (Tpath t) (hTpath_h t))ᵀ = matM (Tpath t) (hTpath_h t) from
                (symMatFun_isSymm _ (hTpath_h t)).eq]
          rw [← rectFrobNormSq_eq_frobNormSq, ← trace_mul_transpose_self_eq_rectFrobNormSq, hs]]
      ring
    have hexp : 2 * ((Λ - Kpath t - η • matM (Tpath t) (hTpath_h t)) * Tp').trace =
        2 * (Λ * Tp').trace - 2 * (Kpath t * Tp').trace - 2 * η * (matM (Tpath t) (hTpath_h t) * Tp').trace := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    dsimp only [Bfn', Tp'] at hsq hexp ⊢; linarith [hsq, hexp]
  have hB_end : Bfn a - Bfn b = 4 * ρ * (∑ i : Fin N, sys.ℓ i) - 4 * η * (N : ℝ) * Real.arcsin ρ := by
    have htr_arc : ∀ c : ℝ, |c| ≤ ρ →
        (symMatFun (arcsinExt ρ) (c • (1 : Matrix (Fin N) (Fin N) ℝ))
          (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial])).trace =
        (N : ℝ) * Real.arcsin c := fun c hc => by
      have hc_eq : c • (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => c) 1 Matrix.isHermitian_one := by
        rw [symMatFun_const]
      have h1 : symMatFun (arcsinExt ρ) (c • (1 : Matrix (Fin N) (Fin N) ℝ))
          (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]) =
          symMatFun (arcsinExt ρ) (symMatFun (fun _ => c) 1 Matrix.isHermitian_one)
            (symMatFun_isHermitian _ _ Matrix.isHermitian_one) := by
        congr 1
      rw [h1, symMatFun_comp,
        show (fun x : ℝ => arcsinExt ρ ((fun _ : ℝ => c) x)) = fun _ => Real.arcsin c from
          funext fun _ => arcsinExt_eq_arcsin hρ_pos hρ_lt1 hc,
        symMatFun_const, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]; ring
    have hGa : Gpath a = 0 := by dsimp [Gpath]; rw [hG_end a (Or.inl rfl)]; simp
    have hGb : Gpath b = 0 := by dsimp [Gpath]; rw [hG_end b (Or.inr rfl)]; simp
    have hba := endpoint_action_diff sys.ℓ η ρ
    have hBa : Bfn a = 2 * (∑ i, sys.ℓ i * ρ) - 2 * η * (N : ℝ) * Real.arcsin ρ := by
      dsimp only [Bfn]; rw [hGa, Matrix.mul_zero, Matrix.trace_zero, sub_zero]
      have h1 : (Λ * Tpath a).trace = ∑ i, sys.ℓ i * ρ := by
        rw [hTpath_a]; simp [Λ, Matrix.trace, Matrix.diag, Matrix.mul_smul]; rfl
      rw [h1]
      have h2 := htr_arc ρ (by rw [abs_of_pos hρ_pos])
      have h3 : (symMatFun (arcsinExt ρ) (Tpath a) (hTpath_h a)).trace =
          (symMatFun (arcsinExt ρ) (ρ • (1 : Matrix (Fin N) (Fin N) ℝ))
            (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial])).trace := by
        congr 2
      rw [h3, h2]; ring
    have hBb : Bfn b = 2 * (∑ i, sys.ℓ i * (-ρ)) - 2 * η * (N : ℝ) * Real.arcsin (-ρ) := by
      dsimp only [Bfn]; rw [hGb, Matrix.mul_zero, Matrix.trace_zero, sub_zero]
      have h1 : (Λ * Tpath b).trace = ∑ i, sys.ℓ i * (-ρ) := by
        rw [hTpath_b]; simp [Λ, Matrix.trace, Matrix.diag, Matrix.mul_smul]; rfl
      rw [h1]
      have h2 := htr_arc (-ρ) (by rw [abs_neg, abs_of_pos hρ_pos])
      have h3 : (symMatFun (arcsinExt ρ) (Tpath b) (hTpath_h b)).trace =
          (symMatFun (arcsinExt ρ) ((-ρ) • (1 : Matrix (Fin N) (Fin N) ℝ))
            (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial])).trace := by
        congr 2
      rw [h3, h2]; ring
    linarith
  -- Apply `section_ineq`, `path_cost_bound`, `normPC2_eq_four_riesz`, and `trial_triangularity_le` on `[a, b]`!
  let A_t (t : ℝ) (i : Fin N) (y : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ j, B i j * uSlice (sys.u j) t y
  let A'_t (t : ℝ) (i : Fin N) (y : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ j, B i j * uSliceDt (sys.u j) t y
  have hfin_ae : ∀ᵐ t : ℝ ∂volume, volume (sectionSlice Ω t) < ⊤ :=
    ae_lt_top (measurable_volume_sectionSlice hopen.measurableSet)
      (by rw [← volume_eq_lintegral_sectionSlice hopen.measurableSet]; exact hfin.ne)
  have hBfn'_cont : ContinuousOn (fun t => -Bfn' t) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun t => -η * frobNormSq (Tp'path t)) (Set.Icc a b) :=
      continuousOn_const.mul ((hTp'path_cont.norm.pow 2).congr fun t _ => by
        dsimp only [Pi.pow_apply]; rw [norm_toFrob]; simp [frobNorm, Real.sq_sqrt (frobNormSq_nonneg _)]; rfl)
    have hG'_cont : Continuous (fun t => toFrob (Gpath' t)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℝ)).comp (continuous_pi fun ⟨i, j⟩ => ?_)
      have hgu'_c : ∀ r l, Continuous (fun t => gramU' sys.u t r l) := fun r l => by
        have hc_u : ∀ k, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => uSlice (sys.u k) p.1 p.2) := fun k =>
          (sys.test k).1.continuous.comp (continuous_euclSnoc_prod m)
        have hc_d : ∀ k, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => uSliceDt (sys.u k) p.1 p.2) := fun k =>
          (((sys.test k).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_euclSnoc_prod m)
        have hc_cFun : ∀ k, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => cFun (uSlice (sys.u k) p.1) p.2) := fun k => by
          refine continuous_iff_continuousAt.mpr fun ⟨t0, y0⟩ => ?_
          obtain ⟨p0, _, hp0⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_isMaxOn
            ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), by simp [show 0 ≤ R by linarith]⟩ (hc_u k).norm.continuousOn
          let Mk0 : ℝ := ‖uSlice (sys.u k) p0.1 p0.2‖
          have hp0' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R, ‖uSlice (sys.u k) p.1 p.2‖ ≤ Mk0 := isMaxOn_iff.mp hp0
          let Mk : ℝ := Mk0 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).toReal
          have hbd : ∀ t ∈ Set.Icc (t0 - 1) (t0 + 1), ∀ ξ, ‖Ahat (uSlice (sys.u k) t) ξ‖ ≤ Mk := fun t ht ξ =>
            (Ahat_norm_le (uSlice_integrable_and_memLp (sys.test k) t).1 ξ).trans (by
              rw [show (∫ y, ‖uSlice (sys.u k) t y‖) = ∫ y in Metric.closedBall 0 R, ‖uSlice (sys.u k) t y‖ by
                rw [← integral_indicator measurableSet_closedBall]; refine integral_congr_ae (Eventually.of_forall fun y => by
                  by_cases hy : y ∈ Metric.closedBall 0 R
                  · simp [Set.indicator_of_mem hy]
                  · have hy' : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
                    simp [Set.indicator_of_notMem hy, (hsupp_u k t y (Or.inl hy'.le)).1])]
              calc _ ≤ ∫ _y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R, Mk0 :=
                    setIntegral_mono_on (uSlice_integrable_and_memLp (sys.test k) t).1.norm.integrableOn
                      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R))
                      measurableSet_closedBall fun y hy => hp0' (t, y) ⟨ht, hy⟩
                _ = _ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm])
          have hcont_int : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
              ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
                Complex.exp (Complex.I * (inner ℝ ξ p.2 : ℂ)) * ((cWt ξ : ℂ) * Ahat (uSlice (sys.u k) p.1) ξ)) (t0, y0) := by
            refine continuousAt_of_dominated (μ := volume.restrict (Metric.ball 0 1)) (bound := fun _ => Mk)
              (Eventually.of_forall fun p =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
                  ((Complex.continuous_ofReal.comp cWt_continuous).mul (Ahat_continuous (uSlice_integrable_and_memLp (sys.test k) p.1).1))).aestronglyMeasurable)
              (by
                have hnb : (Set.Ioo (t0 - 1) (t0 + 1) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) ∈ nhds (t0, y0) :=
                  prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) Filter.univ_mem
                filter_upwards [hnb] with p hp
                exact Eventually.of_forall fun ξ => by
                  rw [norm_mul, show Complex.I * (inner ℝ ξ p.2 : ℂ) = -Complex.I * ((-inner ℝ ξ p.2 : ℝ) : ℂ) by push_cast; ring,
                    norm_exp_neg_I_mul, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _)]
                  exact (mul_le_of_le_one_left (norm_nonneg _) (cWt_le_one _)).trans (hbd p.1 ⟨hp.1.1.le, hp.1.2.le⟩ ξ))
              (integrableOn_const (hs := measure_ball_lt_top.ne) (C := Mk) (hC := eNorm_ne_top))
              (Eventually.of_forall fun ξ =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.inner continuous_snd)))).mul
                  (continuous_const.mul ((continuous_iff_continuousAt.mpr fun t => (Ahat_uSlice_hasDerivAt (sys.test k) ξ t).continuousAt).comp continuous_fst))).continuousAt)
          have heq_c : (fun p : ℝ × EuclideanSpace ℝ (Fin m) => cFun (uSlice (sys.u k) p.1) p.2) =
              fun p => (((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
                Complex.exp (Complex.I * (inner ℝ ξ p.2 : ℂ)) * ((cWt ξ : ℂ) * Ahat (uSlice (sys.u k) p.1) ξ)).re := funext fun p => by
            unfold cFun; congr 2; rw [← integral_indicator Metric.isOpen_ball.measurableSet]
            exact integral_congr_ae (Eventually.of_forall fun ξ => by
              by_cases hξ : ξ ∈ Metric.ball 0 1
              · simp [Set.indicator_of_mem hξ]
              · simp [Set.indicator_of_notMem hξ, cWt_eq_zero_of_one_le (by simpa [Metric.mem_ball] using hξ)])
          rw [heq_c]
          exact Complex.continuous_re.continuousAt.comp ((continuousAt_const.mul hcont_int))
        refine continuous_iff_continuousAt.mpr fun t0 => ?_
        have hc_int : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
            uSliceDt (sys.u r) p.1 p.2 * cFun (uSlice (sys.u l) p.1) p.2 +
            uSliceDt (sys.u l) p.1 p.2 * cFun (uSlice (sys.u r) p.1) p.2) :=
          ((hc_d r).mul (hc_cFun l)).add ((hc_d l).mul (hc_cFun r))
        obtain ⟨p0, _, hp0⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_isMaxOn
          ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), by simp [show 0 ≤ R by linarith]⟩ hc_int.norm.continuousOn
        let Mc : ℝ := ‖uSliceDt (sys.u r) p0.1 p0.2 * cFun (uSlice (sys.u l) p0.1) p0.2 +
          uSliceDt (sys.u l) p0.1 p0.2 * cFun (uSlice (sys.u r) p0.1) p0.2‖
        have hp0' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
            ‖uSliceDt (sys.u r) p.1 p.2 * cFun (uSlice (sys.u l) p.1) p.2 +
              uSliceDt (sys.u l) p.1 p.2 * cFun (uSlice (sys.u r) p.1) p.2‖ ≤ Mc := isMaxOn_iff.mp hp0
        refine continuousAt_of_dominated
          (bound := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R).indicator fun _ => Mc)
          (Eventually.of_forall fun t => (hc_int.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (by
            filter_upwards [Ioo_mem_nhds (by linarith : t0 - 1 < t0) (by linarith : t0 < t0 + 1)] with t ht
            exact Eventually.of_forall fun y => by
              by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
              · rw [Set.indicator_of_mem hy]; exact hp0' (t, y) ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
              · have hy' : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
                rw [Set.indicator_of_notMem hy,
                  (hsupp_u r t y (Or.inl hy'.le)).2, (hsupp_u l t y (Or.inl hy'.le)).2]; simp)
          ((integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := eNorm_ne_top)).integrable_indicator measurableSet_closedBall)
          (Eventually.of_forall fun y => (hc_int.comp (continuous_id.prodMk continuous_const)).continuousAt)
      have heq_G' : (fun t => Gpath' t i j) = fun t => ∑ r, ∑ l, B i r * gramU' sys.u t r l * B j l :=
        funext fun t => by
          dsimp only [Gpath']; simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
      change Continuous (fun t => Gpath' t i j)
      rw [heq_G']
      exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun l _ =>
        ((continuous_const.mul (hgu'_c r l)).mul continuous_const)
    have hF_cont_p : ContinuousOn (fun t => toFrob (matF (Tpath t) (hTpath_h t))) (Set.Icc a b) := by
      refine Metric.continuousOn_iff.mpr fun t0 ht0 ε hε => ?_
      have hLf : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ,
          |fScal x - fScal y| ≤ (4 / (1 - ρ ^ 2) ^ 2) * |x - y| := fun x hx y hy => by
        unfold fScal; rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
        have hdiff_i : (∫ s in Set.Ioo (-1 : ℝ) 1, hScal s x) - (∫ s in Set.Ioo (-1 : ℝ) 1, hScal s y) =
            ∫ s in Set.Ioo (-1 : ℝ) 1, (hScal s x - hScal s y) :=
          (integral_sub (hScal_integrableOn (lt_of_le_of_lt (abs_le.mpr hx) hρ_lt1))
            (hScal_integrableOn (lt_of_le_of_lt (abs_le.mpr hy) hρ_lt1))).symm
        rw [hdiff_i]
        have hbd_s : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, |hScal s x - hScal s y| ≤ (4 / (1 - ρ ^ 2) ^ 2) * |x - y| := fun s hs => by
          have hs' := Set.Ioo_subset_Icc_self hs
          have h1x : 1 - ρ ^ 2 ≤ 1 - 2 * s * x + s ^ 2 := by
            have hsq_x : x ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
            have hd := denom_ge_one_sub_sq (s := s) (lt_of_le_of_lt (abs_le.mpr hx) hρ_lt1)
            linarith
          have h1y : 1 - ρ ^ 2 ≤ 1 - 2 * s * y + s ^ 2 := by
            have hsq_y : y ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) 2
            have hd := denom_ge_one_sub_sq (s := s) (lt_of_le_of_lt (abs_le.mpr hy) hρ_lt1)
            linarith
          have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_sq, hη_pos]
          have heq : hScal s x - hScal s y = 2 * (x - y) / ((1 - 2 * s * x + s ^ 2) * (1 - 2 * s * y + s ^ 2)) := by
            unfold hScal rScal
            have hdx : 1 - 2 * s * x + s ^ 2 ≠ 0 := (lt_of_lt_of_le h1ρ h1x).ne'
            have hdy : 1 - 2 * s * y + s ^ 2 ≠ 0 := (lt_of_lt_of_le h1ρ h1y).ne'
            rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_sub_div _ _ hdx hdy]
            congr 1 <;> ring
          rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by nlinarith [hρ_sq] : 0 < (1 - 2 * s * x + s ^ 2) * (1 - 2 * s * y + s ^ 2))]
          rw [div_le_iff₀ (by nlinarith [hρ_sq] : 0 < (1 - 2 * s * x + s ^ 2) * (1 - 2 * s * y + s ^ 2))]
          have hden : (1 - ρ ^ 2) ^ 2 ≤ (1 - 2 * s * x + s ^ 2) * (1 - 2 * s * y + s ^ 2) := by
            nlinarith [hρ_sq]
          have hcancel : (4 / (1 - ρ ^ 2) ^ 2) * |x - y| * (1 - ρ ^ 2) ^ 2 = 4 * |x - y| := by
            have hne : (1 - ρ ^ 2) ^ 2 ≠ 0 := by nlinarith [hρ_sq]
            field_simp [hne]
          calc 2 * |x - y| ≤ 4 * |x - y| := by linarith [abs_nonneg (x - y)]
            _ = (4 / (1 - ρ ^ 2) ^ 2) * |x - y| * (1 - ρ ^ 2) ^ 2 := hcancel.symm
            _ ≤ (4 / (1 - ρ ^ 2) ^ 2) * |x - y| * ((1 - 2 * s * x + s ^ 2) * (1 - 2 * s * y + s ^ 2)) :=
              mul_le_mul_of_nonneg_left hden (by positivity)
        have hi := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
          (f := fun s => hScal s x - hScal s y) (C := (4 / (1 - ρ ^ 2) ^ 2) * |x - y|)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by rw [Real.norm_eq_abs]; exact hbd_s s hs)
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)] at hi
        norm_num at hi
        have hC_nn : 0 ≤ (4 / (1 - ρ ^ 2) ^ 2) * |x - y| := by positivity
        exact (div_le_iff₀ Real.pi_pos).mpr (by linarith [hi, mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]) hC_nn])
      set Lf : ℝ := 4 / (1 - ρ ^ 2) ^ 2
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hTpath_cont t0 ht0) (ε / (Lf + 1)) (by positivity)
      refine ⟨δ, hδ, fun t ht htd => ?_⟩
      have hTd : frobNorm (Tpath t - Tpath t0) < ε / (Lf + 1) := by
        simpa [dist_eq_norm, norm_sub_ofFrob, ofFrob_toFrob] using hδ' ht htd
      rw [dist_eq_norm, norm_sub_ofFrob, ofFrob_toFrob, ofFrob_toFrob]
      have hfl := frobNorm_symMatFun_sub_le (I := Set.Icc (-ρ) ρ) (L := Lf) (by positivity) hLf
        (hTpath_h t) (hTpath_h t0) (fun i => abs_le.mp (hTpath_spec t i)) (fun i => abs_le.mp (hTpath_spec t0 i))
      calc frobNorm (matF (Tpath t) (hTpath_h t) - matF (Tpath t0) (hTpath_h t0))
          ≤ Lf * frobNorm (Tpath t - Tpath t0) := hfl
        _ ≤ Lf * (ε / (Lf + 1)) := mul_le_mul_of_nonneg_left hTd.le (by positivity)
        _ < (Lf + 1) * (ε / (Lf + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have h2 : ContinuousOn (fun t => (matF (Tpath t) (hTpath_h t) * Gpath' t).trace) (Set.Icc a b) := by
      unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((EuclideanSpace.proj (i, j)).continuous.comp_continuousOn hF_cont_p).mul
          ((EuclideanSpace.proj (j, i)).continuous.comp hG'_cont).continuousOn
    exact (h1.add h2).congr fun t _ => by dsimp only [Bfn', Pi.add_apply]; ring
  have hB_end_int : Bfn a - Bfn b = ∫ t in a..b, (-Bfn' t) := by
    have hB_cont : ContinuousOn Bfn (Set.Icc a b) := fun t ht => (hB_deriv t ht).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hB_cont
      (fun t ht => (hB_deriv t ⟨ht.1.le, ht.2.le⟩).mono_of_mem_nhdsWithin (by filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs; exact ⟨ht.1.le.trans hs.1.le, hs.2.le⟩))
      (((hBfn'_cont.intervalIntegrable_of_Icc hab).neg).congr fun t _ => by simp)
    rw [intervalIntegral.integral_neg]; linarith [hftc]
  -- Close by integrating the pointwise `section_ineq` + `path_cost_bound` bound over `Set.Icc a b` (using `hfin_ae`)!
  rw [← hB_end, hB_end_int]
  have hpt_ae : ∀ᵐ t : ℝ ∂volume.restrict (Set.Icc a b),
      -Bfn' t ≤
      4 * rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal -
      ((2 * Real.pi) ^ m)⁻¹ * gammaC * sectionRem m (sectionSlice Ω t) +
      (normAS2 (A_t t) - normAC2 (A_t t) + ∑ i, ((∫ y, A'_t t i y ^ 2) + sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2)) +
      η * (1 / 2) * H_glob ^ 4 := by
    filter_upwards [ae_restrict_of_ae hfin_ae, ae_restrict_mem measurableSet_Icc] with t hD_fin ht
    have hA_int : ∀ i, Integrable (A_t t i) volume := fun i =>
      integrable_finsetSum _ fun j _ => (uSlice_integrable_and_memLp (sys.test j) t).1.const_mul _
    have hA_L2 : ∀ i, MemLp (A_t t i) 2 volume := fun i => by
      have : ∀ s : Finset (Fin N), MemLp (fun y => ∑ j ∈ s, B i j * uSlice (sys.u j) t y) 2 volume := fun s => by
        classical induction s using Finset.induction_on with
        | empty => simp
        | @insert x r hx ih =>
          exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun j => B i j * uSlice (sys.u j) t y) hx).symm)
            (((uSlice_integrable_and_memLp (sys.test x) t).2.1.const_mul _).add ih)
      exact this Finset.univ
    have hA_supp : ∀ i y, y ∉ sectionSlice Ω t → A_t t i y = 0 := fun i y hy =>
      Finset.sum_eq_zero fun j _ => by
        have : uSlice (sys.u j) t y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (by
            have hsub : euclSnocEquiv m (y, t) ∈ tsupport (sys.u j) :=
              tsupport_comp_subset_preimage (sys.u j) (continuous_euclSnoc_slice m t) hm
            exact (sys.test j).2.2 hsub)
        rw [this, mul_zero]
    have hA_S : ∀ i, MemLp (fun ξ => (sWt ξ : ℂ) * Ahat (A_t t i) ξ) 2 volume := fun i => by
      have hcd_A : ContDiff ℝ 1 (A_t t i) :=
        ContDiff.sum fun j _ => contDiff_const.mul (((sys.test j).1.of_le (by norm_cast)).comp
          (contDiff_euclSnoc_slice m t))
      have hcs_A : HasCompactSupport (A_t t i) := by
        have : ∀ s : Finset (Fin N), HasCompactSupport (fun y => ∑ j ∈ s, B i j * uSlice (sys.u j) t y) := fun s => by
          classical induction s using Finset.induction_on with
          | empty => simp [HasCompactSupport]
          | @insert x r hx ih =>
            have hcs_x : HasCompactSupport (uSlice (sys.u x) t) :=
              HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy => by
                by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
                exact hy (hsupp_u x t y (Or.inl hn.le)).1
            rw [show (fun y => ∑ j ∈ insert x r, B i j * uSlice (sys.u j) t y) =
              fun y => B i x * uSlice (sys.u x) t y + ∑ j ∈ r, B i j * uSlice (sys.u j) t y from funext fun y => Finset.sum_insert hx]
            exact (hcs_x.mul_left).add ih
        exact this Finset.univ
      have hsq_int : Integrable (fun ξ => sWt ξ ^ 2 * ‖Ahat (A_t t i) ξ‖ ^ 2) volume := by
        have hi_d : ∀ c : Fin m, Integrable (fun ξ => ξ c ^ 2 * ‖Ahat (A_t t i) ξ‖ ^ 2) volume := fun c => by
          have hdg_c : Continuous (fun y => fderiv ℝ (A_t t i) y (EuclideanSpace.single c 1)) :=
            (hcd_A.continuous_fderiv (by simp)).clm_apply continuous_const
          have hdg_cs : HasCompactSupport (fun y => fderiv ℝ (A_t t i) y (EuclideanSpace.single c 1)) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy => by
              by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
              have hnt : y ∉ tsupport (A_t t i) := fun hm => by
                have hgt : R < ‖y‖ := by linarith
                have hev : A_t t i =ᶠ[𝓝 y] 0 := by
                  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
                  exact Finset.sum_eq_zero fun j _ => by rw [(hsupp_u j t z (Or.inl hz.le)).1, mul_zero]
                exact absurd (show y ∈ tsupport (A_t t i) from hm) (by
                  rw [notMem_tsupport_iff_eventuallyEq]; exact hev)
              have hev : A_t t i =ᶠ[𝓝 y] 0 := by
                filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnt] with z hz
                exact image_eq_zero_of_notMem_tsupport hz
              exact hy (by simp [((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv])
          exact (Ahat_memLp (hdg_c.integrable_of_hasCompactSupport hdg_cs) (hdg_c.memLp_of_hasCompactSupport hdg_cs)).norm.integrable_sq.congr
            (Eventually.of_forall fun ξ => by
              dsimp only
              rw [fourierBar_partial_eq (A_t t i) c hcd_A hcs_A ξ, norm_mul, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs])
        refine ((integrable_finsetSum _ fun c _ => hi_d c).add (Ahat_memLp (hA_int i) (hA_L2 i)).norm.integrable_sq).mono'
          (((Real.continuous_sqrt.comp ((continuous_norm.pow 2 |>.sub continuous_const).max continuous_const)).pow 2).mul
            ((Ahat_continuous (hA_int i)).norm.pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
              show ∑ c : Fin m, ξ c ^ 2 * ‖Ahat (A_t t i) ξ‖ ^ 2 = ‖ξ‖ ^ 2 * ‖Ahat (A_t t i) ξ‖ ^ 2 by
                rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]]
            have : sWt ξ ^ 2 ≤ ‖ξ‖ ^ 2 + 1 := by unfold sWt; rw [Real.sq_sqrt (le_max_right _ _)]; exact max_le (by linarith) (by positivity)
            nlinarith [sq_nonneg ‖Ahat (A_t t i) ξ‖])
      exact (memLp_two_iff_integrable_sq_norm
        ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          ((continuous_norm.pow 2 |>.sub continuous_const).max continuous_const))).mul
          (Ahat_continuous (hA_int i))).aestronglyMeasurable).mpr
        (hsq_int.congr (Eventually.of_forall fun ξ => by
          dsimp only [Pi.mul_apply, Function.comp_def]; symm
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]; rfl))
    have hsec := section_ineq hm (sectionSlice Ω t) (measurableSet_sectionSlice hopen.measurableSet t)
      hD_fin (Tpath t) (hTpath_h t) (fun i => lt_of_le_of_lt (hTpath_spec t i) hρ_lt1) (A_t t) hA_int hA_L2 hA_S hA_supp
    have hpc : normPC2 m (sectionSlice Ω t) = 4 * rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal :=
      normPC2_eq_four_riesz m (sectionSlice Ω t)
    -- `path_cost_bound` with `S_t := symMatFun Real.sqrt (gram0 (A_t t)) _`!
    have hG0_sym : (gram0 (A_t t)).IsHermitian := by
      ext i j; simp [gram0, Matrix.conjTranspose_eq_transpose_of_trivial, mul_comm]
    have hG0_psd : (gram0 (A_t t)).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hG0_sym, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, star_trivial, gram0, Matrix.of_apply]
      have : ∑ i, v i * ∑ j, (∫ y, A_t t i y * A_t t j y) * v j = ∫ y, (∑ i, v i * A_t t i y) ^ 2 := by
        rw [show (fun y => (∑ i, v i * A_t t i y) ^ 2) = fun y => ∑ i, ∑ j, v i * v j * (A_t t i y * A_t t j y) by
          ext y; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
          integral_finsetSum (f := fun i y => ∑ j, v i * v j * (A_t t i y * A_t t j y)) _ fun i _ =>
            integrable_finsetSum _ fun j _ => ((hA_L2 i).integrable_mul (hA_L2 j)).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum (f := fun j y => v i * v j * (A_t t i y * A_t t j y)) _ fun j _ =>
          ((hA_L2 i).integrable_mul (hA_L2 j)).const_mul _, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
      rw [this]; exact integral_nonneg fun _ => sq_nonneg _
    set S_t := symMatFun Real.sqrt (gram0 (A_t t)) hG0_sym
    have hS_sq : S_t * S_t = gram0 (A_t t) := by
      dsimp only [S_t]; rw [symMatFun_mul]
      exact (symMatFun_congr hG0_sym fun i => Real.mul_self_sqrt (hG0_psd.eigenvalues_nonneg i)).trans (symMatFun_id _ hG0_sym)
    have hS_sym : S_tᵀ = S_t := (symMatFun_isSymm _ hG0_sym).eq
    have hKA_eq : rectFrobNormSq (Kpath t * S_t) = normKA2 (Tpath t) (hTpath_h t) (A_t t) := by
      rw [← trace_mul_transpose_self_eq_rectFrobNormSq, Matrix.transpose_mul, hS_sym,
        show Kpath t * S_t * (S_t * (Kpath t)ᵀ) = Kpath t * (S_t * S_t) * (Kpath t)ᵀ by simp only [Matrix.mul_assoc],
        hS_sq]
      have hKs : (Kpath t)ᵀ = Kpath t := (KmatG_isSymm _ _ (by
        change (B * gramU sys.u t * Bᵀ)ᵀ = B * gramU sys.u t * Bᵀ
        have hgu_s : (gramU sys.u t)ᵀ = gramU sys.u t := by
          unfold gramU; exact (gramC_isSymm _).eq
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hgu_s, Matrix.mul_assoc])).eq
      have hG_eq : Kpath t = Kmat (Tpath t) (hTpath_h t) (A_t t) := by
        dsimp only [Kpath, KmatG, Kmat, A_t]
        rw [gramC_linear_comb sys.u (fun j s => (uSlice_integrable_and_memLp (sys.test j) s).1) B t]
      rw [hKs, hG_eq]; rfl
    have hLA_eq : rectFrobNormSq (Λ * S_t) = ∑ i, sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2 := by
      rw [← trace_mul_transpose_self_eq_rectFrobNormSq, Matrix.transpose_mul, hS_sym,
        show Λ * S_t * (S_t * Λᵀ) = Λ * gram0 (A_t t) * Λ by rw [← hS_sq, hΛ_sym.eq]; simp only [Matrix.mul_assoc]]
      unfold Matrix.trace Matrix.diag Λ gram0
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, sq]; ring
    have hKM_psd : (Kpath t * matM (Tpath t) (hTpath_h t) + matM (Tpath t) (hTpath_h t) * Kpath t).PosSemidef := by
      have hM_eq := matM_isHermitian (Tpath t) (hTpath_h t)
      have hKM1 := mat_anti_KM1 (Tpath t) (hTpath_h t) (fun i => lt_of_le_of_lt (hTpath_spec t i) hρ_lt1) (A_t t) hA_int
      have hQ2_psd : (matQ (Tpath t) (hTpath_h t) * gramC (A_t t) * matQ (Tpath t) (hTpath_h t)).PosSemidef := by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
          have hQs : (matQ (Tpath t) (hTpath_h t))ᵀ = matQ (Tpath t) (hTpath_h t) := by unfold matQ; rw [Matrix.transpose_smul]; exact congrArg _ (symMatFun_isSymm _ _).eq
          change (matQ (Tpath t) (hTpath_h t) * gramC (A_t t) * matQ (Tpath t) (hTpath_h t))ᴴ = _
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul, hQs, (gramC_isSymm _).eq, Matrix.mul_assoc], fun v => ?_⟩
        have hQs : (matQ (Tpath t) (hTpath_h t))ᵀ = matQ (Tpath t) (hTpath_h t) := by unfold matQ; rw [Matrix.transpose_smul]; exact congrArg _ (symMatFun_isSymm _ _).eq
        have h := (gramC_posSemidef (A_t t) hA_int).dotProduct_mulVec_nonneg ((matQ (Tpath t) (hTpath_h t)).mulVec v)
        simpa [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQs] using h
      have hMQ2M_psd : (matM (Tpath t) (hTpath_h t) * (matQ (Tpath t) (hTpath_h t) * gramC (A_t t) * matQ (Tpath t) (hTpath_h t)) * matM (Tpath t) (hTpath_h t)).PosSemidef := by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
          have hMs : (matM (Tpath t) (hTpath_h t))ᵀ = matM (Tpath t) (hTpath_h t) := (symMatFun_isSymm _ _).eq
          change (matM (Tpath t) (hTpath_h t) * _ * matM (Tpath t) (hTpath_h t))ᴴ = _
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul, hMs,
            show (matQ (Tpath t) (hTpath_h t) * gramC (A_t t) * matQ (Tpath t) (hTpath_h t))ᵀ = _ from by
              simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ2_psd.1.eq]
          simp only [Matrix.mul_assoc], fun v => ?_⟩
        have hMs : (matM (Tpath t) (hTpath_h t))ᵀ = matM (Tpath t) (hTpath_h t) := (symMatFun_isSymm _ _).eq
        have h := hQ2_psd.dotProduct_mulVec_nonneg ((matM (Tpath t) (hTpath_h t)).mulVec v)
        simpa [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs] using h
      have hG_eq : Kpath t = Kmat (Tpath t) (hTpath_h t) (A_t t) := by
        dsimp only [Kpath, KmatG, Kmat, A_t]
        rw [gramC_linear_comb sys.u (fun j s => (uSlice_integrable_and_memLp (sys.test j) s).1) B t]
      rw [hG_eq]
      have hsum := hKM1.add ((hQ2_psd.smul (by norm_num : (0 : ℝ) ≤ 2)).add hMQ2M_psd)
      convert hsum using 1; abel
    have htr_cs : (matF (Tpath t) (hTpath_h t) * Gpath' t).trace ≤
        (∑ i, ∫ y, A'_t t i y ^ 2) + normfACP2 (Tpath t) (hTpath_h t) (A_t t) (sectionSlice Ω t) := by
      have hrew : (matF (Tpath t) (hTpath_h t) * Gpath' t).trace =
          2 * ∑ i, ∫ y in sectionSlice Ω t, A'_t t i y * ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y := by
        have hfs : (matF (Tpath t) (hTpath_h t))ᵀ = matF (Tpath t) (hTpath_h t) := (symMatFun_isSymm _ _).eq
        have hlin : ∀ i j, Gpath' t i j = ∫ y, (A'_t t i y * cFun (A_t t j) y + A'_t t j y * cFun (A_t t i) y) := fun i j => by
          dsimp only [Gpath', gramU', A'_t, A_t]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
          have hc_lin : ∀ k y, cFun (fun z => ∑ l, B k l * uSlice (sys.u l) t z) y = ∑ l, B k l * cFun (uSlice (sys.u l) t) y := fun k y => by
            unfold cFun
            have hAh : ∀ ξ, Ahat (fun z => ∑ l, B k l * uSlice (sys.u l) t z) ξ = ∑ l, (B k l : ℂ) * Ahat (uSlice (sys.u l) t) ξ := fun ξ => by
              unfold Ahat fourierBar
              rw [show (fun z => Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * ((∑ l, B k l * uSlice (sys.u l) t z : ℝ) : ℂ)) =
                fun z => ∑ l, (B k l : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * (uSlice (sys.u l) t z : ℂ)) by
                  ext z; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
                integral_finsetSum (f := fun l z => (B k l : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ z : ℂ)) * (uSlice (sys.u l) t z : ℂ))) _ fun l _ => ((Complex.ofRealCLM.integrable_comp (uSlice_integrable_and_memLp (sys.test l) t).1).norm.mono'
                  ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
                    (Complex.ofRealCLM.integrable_comp (uSlice_integrable_and_memLp (sys.test l) t).1).aestronglyMeasurable)
                  (Eventually.of_forall fun z => by dsimp only [Pi.mul_apply, Function.comp_def]; rw [norm_mul, norm_exp_neg_I_mul, one_mul])).const_mul _]
              exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
            simp_rw [hAh, Finset.mul_sum]
            rw [integral_finsetSum (f := fun l ξ => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * ((B k l : ℂ) * Ahat (uSlice (sys.u l) t) ξ))) _ fun l _ => ((cWt_continuous.mul (Ahat_continuous (uSlice_integrable_and_memLp (sys.test l) t).1).norm).integrable_of_hasCompactSupport
              cWt_hasCompactSupport.mul_right |>.const_mul |B k l|).mono'
              ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
                ((Complex.continuous_ofReal.comp cWt_continuous).mul (continuous_const.mul (Ahat_continuous (uSlice_integrable_and_memLp (sys.test l) t).1)))).aestronglyMeasurable
              (Eventually.of_forall fun ξ => by
                rw [norm_mul, show Complex.I * (inner ℝ ξ y : ℂ) = -Complex.I * ((-inner ℝ ξ y : ℝ) : ℂ) by push_cast; ring,
                  norm_exp_neg_I_mul, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _),
                  norm_mul, Complex.norm_real, Real.norm_eq_abs]; dsimp only [Pi.mul_apply]; exact le_of_eq (by ring)),
              Finset.mul_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [show (fun ξ => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * ((B k l : ℂ) * Ahat (uSlice (sys.u l) t) ξ))) =
              fun ξ => (B k l : ℂ) * (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (uSlice (sys.u l) t) ξ)) by ext ξ; ring,
              integral_const_mul, mul_left_comm, Complex.re_ofReal_mul]
          simp_rw [hc_lin]
          have hi : ∀ r l, Integrable (fun y => uSliceDt (sys.u r) t y * cFun (uSlice (sys.u l) t) y) volume := fun r l =>
            (uSlice_integrable_and_memLp (sys.test r) t).2.2.2.integrable_mul
              (cFun_memLp_two_and_plancherel (uSlice_integrable_and_memLp (sys.test l) t).1).1
          rw [show (fun y => (∑ r, B i r * uSliceDt (sys.u r) t y) * ∑ l, B j l * cFun (uSlice (sys.u l) t) y +
              (∑ l, B j l * uSliceDt (sys.u l) t y) * ∑ r, B i r * cFun (uSlice (sys.u r) t) y) =
            fun y => ∑ r, ∑ l, B i r * B j l * (uSliceDt (sys.u r) t y * cFun (uSlice (sys.u l) t) y +
              uSliceDt (sys.u l) t y * cFun (uSlice (sys.u r) t) y) by
              ext y; simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm (f := fun l r => B j l * uSliceDt (sys.u l) t y * (B i r * cFun (uSlice (sys.u r) t) y)),
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun l _ => by ring,
            integral_finsetSum (f := fun r y => ∑ l, B i r * B j l * (uSliceDt (sys.u r) t y * cFun (uSlice (sys.u l) t) y + uSliceDt (sys.u l) t y * cFun (uSlice (sys.u r) t) y)) _ fun r _ =>
              integrable_finsetSum _ fun l _ => ((hi r l).add (hi l r)).const_mul _]
          rw [show (∑ r, ∫ y, ∑ l, B i r * B j l * (uSliceDt (sys.u r) t y * cFun (uSlice (sys.u l) t) y + uSliceDt (sys.u l) t y * cFun (uSlice (sys.u r) t) y)) =
            ∑ r, ∑ l, B i r * B j l * ∫ y, (uSliceDt (sys.u r) t y * cFun (uSlice (sys.u l) t) y + uSliceDt (sys.u l) t y * cFun (uSlice (sys.u r) t) y) from
              Finset.sum_congr rfl fun r _ => by
                rw [integral_finsetSum (f := fun l y => B i r * B j l * (uSliceDt (sys.u r) t y * cFun (uSlice (sys.u l) t) y + uSliceDt (sys.u l) t y * cFun (uSlice (sys.u r) t) y)) _ fun l _ => ((hi r l).add (hi l r)).const_mul _]
                exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
        have hsupp_dt : ∀ i y, y ∉ sectionSlice Ω t → A'_t t i y = 0 := fun i y hy =>
          Finset.sum_eq_zero fun j _ => by
            have hev : sys.u j =ᶠ[𝓝 (euclSnocEquiv m (y, t))] 0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds (fun hm => hy ((sys.test j).2.2 hm))] with x hx
              exact image_eq_zero_of_notMem_tsupport hx
            simp [uSliceDt, testGrad, ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv]
        have hi_dt : ∀ i j, Integrable (fun y => A'_t t i y * cFun (A_t t j) y) volume := fun i j => by
          have h1 : MemLp (A'_t t i) 2 volume := by
            have : ∀ s : Finset (Fin N), MemLp (fun y => ∑ r ∈ s, B i r * uSliceDt (sys.u r) t y) 2 volume := fun s => by
              classical induction s using Finset.induction_on with
              | empty => simp
              | @insert x r hx ih =>
                exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun r => B i r * uSliceDt (sys.u r) t y) hx).symm)
                  (((uSlice_integrable_and_memLp (sys.test x) t).2.2.2.const_mul _).add ih)
            exact this Finset.univ
          exact h1.integrable_mul (cFun_memLp_two_and_plancherel (hA_int j)).1
        unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply, hlin]
        simp_rw [show ∀ i j, ∫ y, (A'_t t i y * cFun (A_t t j) y + A'_t t j y * cFun (A_t t i) y) =
          (∫ y, A'_t t i y * cFun (A_t t j) y) + ∫ y, A'_t t j y * cFun (A_t t i) y from fun i j => integral_add (hi_dt i j) (hi_dt j i),
          mul_add, Finset.sum_add_distrib]
        have hFsym_t : (matF (Tpath t) (hTpath_h t)).IsSymm := symMatFun_isSymm _ (hTpath_h t)
        rw [show ∑ i, ∑ j, matF (Tpath t) (hTpath_h t) i j * ∫ y, A'_t t j y * cFun (A_t t i) y =
          ∑ i, ∑ j, matF (Tpath t) (hTpath_h t) i j * ∫ y, A'_t t i y * cFun (A_t t j) y by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hFsym_t.apply j i]]
        rw [← two_mul]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hdom : ∫ y in sectionSlice Ω t, A'_t t i y * ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y =
            ∫ y, A'_t t i y * ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y := by
          rw [← integral_indicator (measurableSet_sectionSlice hopen.measurableSet t)]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            by_cases hy : y ∈ sectionSlice Ω t <;> simp [Set.indicator, hy, hsupp_dt i y])
        rw [hdom, show (fun y => A'_t t i y * ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y) =
          fun y => ∑ j, matF (Tpath t) (hTpath_h t) i j * (A'_t t i y * cFun (A_t t j) y) by
            ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
          integral_finsetSum (f := fun j y => matF (Tpath t) (hTpath_h t) i j * (A'_t t i y * cFun (A_t t j) y)) _ fun j _ => (hi_dt i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
      rw [hrew]; unfold normfACP2
      have hterm : ∀ i, 2 * ∫ y in sectionSlice Ω t, A'_t t i y * ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y ≤
          (∫ y, A'_t t i y ^ 2) + ∫ y in sectionSlice Ω t, (∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y) ^ 2 := fun i => by
        have h1 : MemLp (A'_t t i) 2 (volume.restrict (sectionSlice Ω t)) := by
          have : ∀ s : Finset (Fin N), MemLp (fun y => ∑ r ∈ s, B i r * uSliceDt (sys.u r) t y) 2 (volume.restrict (sectionSlice Ω t)) := fun s => by
            classical induction s using Finset.induction_on with
            | empty => simp
            | @insert x r hx ih =>
              exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun r => B i r * uSliceDt (sys.u r) t y) hx).symm)
                ((((uSlice_integrable_and_memLp (sys.test x) t).2.2.2.mono_measure Measure.restrict_le_self).const_mul _).add ih)
          exact this Finset.univ
        have h2 : MemLp (fun y => ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y) 2 (volume.restrict (sectionSlice Ω t)) := by
          have : ∀ s : Finset (Fin N), MemLp (fun y => ∑ j ∈ s, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y) 2 (volume.restrict (sectionSlice Ω t)) := fun s => by
            classical induction s using Finset.induction_on with
            | empty => simp
            | @insert x r hx ih =>
              exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun j => matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y) hx).symm)
                ((((cFun_memLp_two_and_plancherel (hA_int x)).1.mono_measure Measure.restrict_le_self).const_mul _).add ih)
          exact this Finset.univ
        have hcs : 2 * ∫ y in sectionSlice Ω t, A'_t t i y * ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y ≤
            (∫ y in sectionSlice Ω t, A'_t t i y ^ 2) +
            ∫ y in sectionSlice Ω t, (∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y) ^ 2 := by
          rw [← integral_const_mul, ← integral_add h1.integrable_sq h2.integrable_sq]
          exact integral_mono ((h1.integrable_mul h2).const_mul _) (h1.integrable_sq.add h2.integrable_sq) fun y => by
            nlinarith [sq_nonneg (A'_t t i y - ∑ j, matF (Tpath t) (hTpath_h t) i j * cFun (A_t t j) y)]
        have hA'_all : ∫ y in sectionSlice Ω t, A'_t t i y ^ 2 ≤ ∫ y, A'_t t i y ^ 2 :=
          setIntegral_le_integral (by
            have h1' : MemLp (A'_t t i) 2 volume := by
              have : ∀ s : Finset (Fin N), MemLp (fun y => ∑ r ∈ s, B i r * uSliceDt (sys.u r) t y) 2 volume := fun s => by
                classical induction s using Finset.induction_on with
                | empty => simp
                | @insert x r hx ih =>
                  exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun r => B i r * uSliceDt (sys.u r) t y) hx).symm)
                    (((uSlice_integrable_and_memLp (sys.test x) t).2.2.2.const_mul _).add ih)
              exact this Finset.univ
            exact h1'.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _)
        linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [← Finset.mul_sum] at hsum; rw [Finset.sum_add_distrib] at hsum; linarith
    -- Bound `rectFrobNormSq S_t = (gram0 (A_t t)).trace ≤ R_max * M_g0 ≤ H_glob ^ 2`.
    have hH_le : rectFrobNormSq S_t ≤ H_glob ^ 2 := by
      have h1 : rectFrobNormSq S_t = (gram0 (A_t t)).trace := by
        rw [← trace_mul_transpose_self_eq_rectFrobNormSq, hS_sym, hS_sq]
      rw [h1]
      have hG0_tr : (gram0 (A_t t)).trace ≤ frobNormSq B * ∑ j : Fin N, ∫ y, uSlice (sys.u j) t y ^ 2 := by
        unfold Matrix.trace Matrix.diag gram0; simp only [Matrix.of_apply, frobNormSq_eq_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs_y : ∀ y, (A_t t i y) ^ 2 ≤ (∑ j, B i j ^ 2) * (∑ j, uSlice (sys.u j) t y ^ 2) := fun y =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) (fun j => uSlice (sys.u j) t y)
        calc ∫ y, A_t t i y * A_t t i y
            = ∫ y, A_t t i y ^ 2 := by simp_rw [sq]
          _ ≤ ∫ y, (∑ j, B i j ^ 2) * (∑ j, uSlice (sys.u j) t y ^ 2) :=
              integral_mono (hA_L2 i).integrable_sq
                ((integrable_finsetSum _ fun j _ => (uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_sq).const_mul _) hcs_y
          _ = (∑ j, B i j ^ 2) * (∑ j, ∫ y, uSlice (sys.u j) t y ^ 2) := by
              rw [integral_const_mul, integral_finsetSum _ fun j _ => (uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_sq]
      have ht_le : ∑ j : Fin N, ∫ y, uSlice (sys.u j) t y ^ 2 ≤ M_g0 := by
        have hmax := htg0 ht
        have hnn : 0 ≤ ∑ j : Fin N, ∫ y, uSlice (sys.u j) t y ^ 2 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
        have hnn0 : 0 ≤ ∑ j : Fin N, ∫ y, uSlice (sys.u j) tg0 y ^ 2 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
        have hle : ∑ j : Fin N, ∫ y, uSlice (sys.u j) t y ^ 2 ≤ ∑ j : Fin N, ∫ y, uSlice (sys.u j) tg0 y ^ 2 := by
          have h1 : |∑ j : Fin N, ∫ y, uSlice (sys.u j) t y ^ 2| ≤ |∑ j : Fin N, ∫ y, uSlice (sys.u j) tg0 y ^ 2| := by
            simpa [Real.norm_eq_abs, sq, ofFrob, toFrob] using hmax
          rwa [abs_of_nonneg hnn, abs_of_nonneg hnn0] at h1
        exact hle.trans (le_max_right _ _)
      have hprod : (gram0 (A_t t)).trace ≤ R_max * M_g0 :=
        hG0_tr.trans (mul_le_mul hBR ht_le (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hR_max_pos.le)
      calc (gram0 (A_t t)).trace ≤ R_max * M_g0 := hprod
        _ = Real.sqrt (R_max * M_g0) ^ 2 := (Real.sq_sqrt (by positivity [hR_max_pos, show 0 ≤ M_g0 by dsimp [M_g0]; positivity])).symm
        _ ≤ H_glob ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hηH : η * H_glob ^ 2 ≤ 2 := by
      have hle : η ≤ 2 / H_glob ^ 2 := hη_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (le_div_iff₀ (sq_pos_of_pos hH_glob_pos)).mp hle
    have hcost := path_cost_bound (Kpath t) (matM (Tpath t) (hTpath_h t)) (Tp'path t)
      (KmatG_isSymm _ _ (by
        change (B * gramU sys.u t * Bᵀ)ᵀ = B * gramU sys.u t * Bᵀ
        have hgu_s : (gramU sys.u t)ᵀ = gramU sys.u t := by
          unfold gramU; exact (gramC_isSymm _).eq
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hgu_s, Matrix.mul_assoc]))
      (symMatFun_isSymm _ _) hKM_psd sys.ℓ (fun i => by rw [abs_of_pos (hℓ_pos i)]; exact hℓ_le1 i) S_t hη_pos
      hH_glob_pos.le hηH hH_le (by
        have hdiff : Kpath t + η • matM (Tpath t) (hTpath_h t) = Λ - (η / 2) • Tp'path t := by
          dsimp only [Tp'path]; rw [smul_smul]
          have : (η / 2) * (2 / η) = 1 := by field_simp [hη_pos.ne']
          rw [this, one_smul]; abel
        rw [hdiff])
    rw [hKA_eq, hLA_eq] at hcost
    dsimp only [Bfn']
    rw [Finset.sum_add_distrib]
    linarith [hsec, hpc, hcost, htr_cs]
  have hint_l : Integrable (fun t => -Bfn' t) (volume.restrict (Set.Icc a b)) := hBfn'_cont.integrableOn_Icc
  have ⟨hvol_int, hvol_eq⟩ := integrable_volume_sectionSlice_toReal hopen.measurableSet hfin
  have hrem_int := sectionRem_slice_integrable hm hopen.measurableSet hfin
  have hcont_g0 : ∀ i k, Continuous (fun t => ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) := fun i k => by
    have hc_p : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (p.2, p.1))) ^ 2) :=
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        ((((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
          (continuous_euclSnoc_prod m))).pow 2
    refine continuous_iff_continuousAt.mpr fun t0 => ?_
    obtain ⟨p0, _, hp0⟩ := ((isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)).exists_isMaxOn
      ⟨(t0, (0 : EuclideanSpace ℝ (Fin m))), by simp [show 0 ≤ R by linarith]⟩ hc_p.norm.continuousOn
    let Mp : ℝ := ‖(∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (p0.2, p0.1))) ^ 2‖
    have hp0' : ∀ p ∈ Set.Icc (t0 - 1) (t0 + 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
        ‖(∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (p.2, p.1))) ^ 2‖ ≤ Mp := isMaxOn_iff.mp hp0
    exact continuousAt_of_dominated
      (bound := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R).indicator fun _ => Mp)
      (Eventually.of_forall fun t => (hc_p.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhds (by linarith : t0 - 1 < t0) (by linarith : t0 < t0 + 1)] with t ht
        exact Eventually.of_forall fun y => by
          by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
          · rw [Set.indicator_of_mem hy]; exact hp0' (t, y) ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
          · have hy' : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
            rw [Set.indicator_of_notMem hy]
            have h0 : ∀ j, testGrad (sys.u j) k (euclSnocEquiv m (y, t)) = 0 := fun j => by
              have hev : sys.u j =ᶠ[𝓝 (euclSnocEquiv m (y, t))] 0 := by
                have ho : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) |
                    R < ‖WithLp.toLp 2 (fun r : Fin m => z r.castSucc)‖} :=
                  isOpen_lt continuous_const (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
                    (continuous_pi fun r => (EuclideanSpace.proj r.castSucc).continuous)))
                filter_upwards [ho.mem_nhds (by simpa [euclSnocEquiv_apply, Fin.snoc_castSucc] using hy')] with z hz
                have := (hsupp_u j (z (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => z r.castSucc) (Or.inl hz.le)).1
                have hzeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => z r.castSucc, z (Fin.last m)) = z := by
                  ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                    (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                simpa [uSlice, hzeq] using this
              simp [testGrad, ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv]
            simp [h0])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := eNorm_ne_top)).integrable_indicator measurableSet_closedBall)
      (Eventually.of_forall fun y => (hc_p.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hcont_u0 : ∀ i, Continuous (fun t => ∫ y, A_t t i y ^ 2) := fun i => by
    have : ∀ t, ∫ y, A_t t i y ^ 2 = ∑ j, ∑ l, B i j * B i l * ∫ y, uSlice (sys.u j) t y * uSlice (sys.u l) t y := fun t => by
      dsimp only [A_t]
      rw [show (fun y => (∑ j, B i j * uSlice (sys.u j) t y) ^ 2) =
        fun y => ∑ j, ∑ l, B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y) by
          ext y; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        integral_finsetSum (f := fun j y => ∑ l, B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y)) _ fun j _ =>
          integrable_finsetSum _ fun l _ =>
            ((uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_mul
              (uSlice_integrable_and_memLp (sys.test l) t).2.1).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum (f := fun l y => B i j * B i l * (uSlice (sys.u j) t y * uSlice (sys.u l) t y)) _ fun l _ =>
        ((uSlice_integrable_and_memLp (sys.test j) t).2.1.integrable_mul
          (uSlice_integrable_and_memLp (sys.test l) t).2.1).const_mul _]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    simp_rw [this]
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
      continuous_const.mul ((EuclideanSpace.proj (j, l)).continuous.comp hgram0_cont)
  have hrew_tr : ∀ t, normAS2 (A_t t) - normAC2 (A_t t) + ∑ i, ((∫ y, A'_t t i y ^ 2) + sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2) =
      ∑ i, (((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
        sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2) - ∫ y, A_t t i y ^ 2) := fun t => by
    have h1 := slice_normAS_sub_normAC_eq sys.test B t
    dsimp only [A'_t, A_t]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]; dsimp only [uSliceDt]; ring
  have htr_term_int : ∫ t in Set.Icc a b,
      (normAS2 (A_t t) - normAC2 (A_t t) + ∑ i, ((∫ y, A'_t t i y ^ 2) + sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2)) ≤ 0 := by
    have htri := trial_triangularity_le sys B hB
    simp_rw [hrew_tr]; rw [← setIntegral_congr_set Ioc_ae_eq_Icc]
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_finsetSum (f := fun i t =>
      ((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
        sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2) - ∫ y, A_t t i y ^ 2)]
    · have hFub_g : ∀ i (k : Fin (m + 1)),
          ∫ t in a..b, ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 =
          ∑ j, ∑ l, B i j * B i l * ∫ x, testGrad (sys.u j) k x * testGrad (sys.u l) k x := fun i k => by
        have hfull_t : ∫ t in a..b, ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 =
            ∫ t : ℝ, ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 := by
          rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioc a b
            · simp [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h0 : ∀ j y, testGrad (sys.u j) k (euclSnocEquiv m (y, t)) = 0 := fun j y => by
                have hgt : R < |t| := by
                  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
                  rcases ht with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                have hev : sys.u j =ᶠ[𝓝 (euclSnocEquiv m (y, t))] 0 := by
                  have ho : IsOpen {x : EuclideanSpace ℝ (Fin (m + 1)) | R < |x (Fin.last m)|} :=
                    isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj (Fin.last m)).continuous)
                  filter_upwards [ho.mem_nhds (by simpa [euclSnocEquiv_apply, Fin.snoc_last] using hgt)] with x hx
                  have := (hsupp_u j (x (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => x r.castSucc) (Or.inr hx.le)).1
                  have hxeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)) = x := by
                    ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                      (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                  simpa [uSlice, hxeq] using this
                simp [testGrad, ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv]
              simp [h0])
        have hprod_g : Integrable (fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
            (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m p)) ^ 2) (volume.prod volume) := by
          change Integrable ((fun x => (∑ j, B i j * testGrad (sys.u j) k x) ^ 2) ∘ euclSnocEquiv m) (volume.prod volume)
          refine ((euclSnocEquiv_measurePreserving m).integrable_comp_emb
            (euclSnocEquiv m).measurableEmbedding).mpr ?_
          have hcs_g : HasCompactSupport (fun x => ∑ j, B i j * testGrad (sys.u j) k x) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt 2 * R)) fun x hx => by
              by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn; apply hx
              refine Finset.sum_eq_zero fun j _ => ?_
              suffices htz : testGrad (sys.u j) k x = 0 by rw [htz, mul_zero]
              have hgt : R < ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ∨ R < |x (Fin.last m)| := by
                have hsq : ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ^ 2 + x (Fin.last m) ^ 2 = ‖x‖ ^ 2 := by
                  rw [← euclSnocEquiv_norm_sq (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)), show euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)) = x by
                    ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                      (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l]
                have hgt2 : 2 * R ^ 2 < ‖x‖ ^ 2 := by
                  have := pow_lt_pow_left₀ hn (by positivity) two_ne_zero
                  rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
                by_contra hnot; push Not at hnot
                nlinarith [sq_abs (x (Fin.last m)), abs_nonneg (x (Fin.last m)), norm_nonneg (WithLp.toLp 2 fun r : Fin m => x r.castSucc)]
              have hev : sys.u j =ᶠ[𝓝 x] 0 := by
                have ho : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) |
                    R < ‖WithLp.toLp 2 (fun r : Fin m => z r.castSucc)‖ ∨ R < |z (Fin.last m)|} :=
                  (isOpen_lt continuous_const (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
                    (continuous_pi fun r => (EuclideanSpace.proj r.castSucc).continuous)))).union
                    (isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj (Fin.last m)).continuous))
                filter_upwards [ho.mem_nhds hgt] with z hz
                have := (hsupp_u j (z (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => z r.castSucc) (hz.imp le_of_lt le_of_lt)).1
                have hzeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => z r.castSucc, z (Fin.last m)) = z := by
                  ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                    (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                simpa [uSlice, hzeq] using this
              simp [testGrad, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv]
          have hcs_sq : HasCompactSupport (fun x => (∑ j, B i j * testGrad (sys.u j) k x) ^ 2) := by
            convert HasCompactSupport.comp_left hcs_g (g := fun r : ℝ => r ^ 2) (by norm_num) using 1; rfl
          exact ((continuous_finsetSum _ fun j _ => continuous_const.mul
            (((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const)).pow 2).integrable_of_hasCompactSupport hcs_sq
        rw [hfull_t]
        change ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2 = _
        rw [← MeasureTheory.integral_prod_symm (fun p : EuclideanSpace ℝ (Fin m) × ℝ => (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m p)) ^ 2) hprod_g,
          (euclSnocEquiv_measurePreserving m).integral_comp (euclSnocEquiv m).measurableEmbedding
            (fun x => (∑ j, B i j * testGrad (sys.u j) k x) ^ 2),
          show (fun x => (∑ j, B i j * testGrad (sys.u j) k x) ^ 2) =
            fun x => ∑ j, ∑ l, B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x) by
              ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        have hi_tg : ∀ j, Integrable (fun x => testGrad (sys.u j) k x ^ 2) volume := fun j =>
          ((((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
            (by
              have hcs_tg : HasCompactSupport (fun x => testGrad (sys.u j) k x) :=
                HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt 2 * R)) fun x hx => by
                  by_contra hn; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
                  apply hx
                  have hgt : R < ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ∨ R < |x (Fin.last m)| := by
                    have hsq : ‖WithLp.toLp 2 (fun r : Fin m => x r.castSucc)‖ ^ 2 + x (Fin.last m) ^ 2 = ‖x‖ ^ 2 := by
                      rw [← euclSnocEquiv_norm_sq (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)), show euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => x r.castSucc, x (Fin.last m)) = x by
                        ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                          (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l]
                    have hgt2 : 2 * R ^ 2 < ‖x‖ ^ 2 := by
                      have := pow_lt_pow_left₀ hn (by positivity) two_ne_zero
                      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
                    by_contra hnot; push Not at hnot
                    nlinarith [sq_abs (x (Fin.last m)), abs_nonneg (x (Fin.last m)), norm_nonneg (WithLp.toLp 2 fun r : Fin m => x r.castSucc)]
                  have hev : sys.u j =ᶠ[𝓝 x] 0 := by
                    have ho : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) |
                        R < ‖WithLp.toLp 2 (fun r : Fin m => z r.castSucc)‖ ∨ R < |z (Fin.last m)|} :=
                      (isOpen_lt continuous_const (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
                        (continuous_pi fun r => (EuclideanSpace.proj r.castSucc).continuous)))).union
                        (isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj (Fin.last m)).continuous))
                    filter_upwards [ho.mem_nhds hgt] with z hz
                    have := (hsupp_u j (z (Fin.last m)) (WithLp.toLp 2 fun r : Fin m => z r.castSucc) (hz.imp le_of_lt le_of_lt)).1
                    have hzeq : euclSnocEquiv m (WithLp.toLp 2 fun r : Fin m => z r.castSucc, z (Fin.last m)) = z := by
                      ext l; refine Fin.lastCases (by simp [euclSnocEquiv_apply, Fin.snoc_last])
                        (fun r => by simp [euclSnocEquiv_apply, Fin.snoc_castSucc]) l
                    simpa [uSlice, hzeq] using this
                  simp [testGrad, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv]
              convert HasCompactSupport.comp_left hcs_tg (g := fun r : ℝ => r ^ 2) (by norm_num) using 1
              rfl)
        have hi_pair : ∀ j l, Integrable (fun x => B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x)) volume := fun j l =>
          (((hi_tg j).add (hi_tg l)).mono'
            (((((sys.test j).1.continuous_fderiv (by simp)).clm_apply continuous_const).mul
              (((sys.test l).1.continuous_fderiv (by simp)).clm_apply continuous_const))).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              dsimp only [Pi.mul_apply, Pi.add_apply]
              rw [Real.norm_eq_abs, abs_mul]
              have hab_le : |testGrad (sys.u j) k x| * |testGrad (sys.u l) k x| ≤
                  testGrad (sys.u j) k x ^ 2 + testGrad (sys.u l) k x ^ 2 := by
                have hsq1 : |testGrad (sys.u j) k x| ^ 2 = testGrad (sys.u j) k x ^ 2 := sq_abs _
                have hsq2 : |testGrad (sys.u l) k x| ^ 2 = testGrad (sys.u l) k x ^ 2 := sq_abs _
                nlinarith [sq_nonneg (|testGrad (sys.u j) k x| - |testGrad (sys.u l) k x|), sq_nonneg (testGrad (sys.u j) k x), sq_nonneg (testGrad (sys.u l) k x)]
              exact hab_le)).const_mul _
        rw [integral_finsetSum (f := fun j x => ∑ l, B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x)) _ fun j _ => integrable_finsetSum _ fun l _ => hi_pair j l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum (f := fun l x => B i j * B i l * (testGrad (sys.u j) k x * testGrad (sys.u l) k x)) _ fun l _ => hi_pair j l]
        exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      have hFub_u : ∀ i, ∫ t in a..b, ∫ y, A_t t i y ^ 2 = ∑ j, B i j ^ 2 := fun i => by
        have hfull_t : ∫ t in a..b, ∫ y, A_t t i y ^ 2 = ∫ t : ℝ, ∫ y, A_t t i y ^ 2 := by
          rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioc a b
            · simp [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h0 : ∀ j y, uSlice (sys.u j) t y = 0 := fun j y =>
                (hsupp_u j t y (Or.inr (by
                  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
                  rcases ht with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith))).1
              simp [A_t, h0])
        have hprod_u : Integrable (fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
            (∑ j, B i j * sys.u j (euclSnocEquiv m p)) ^ 2) (volume.prod volume) := by
          change Integrable ((fun x => (∑ j, B i j * sys.u j x) ^ 2) ∘ euclSnocEquiv m) (volume.prod volume)
          refine ((euclSnocEquiv_measurePreserving m).integrable_comp_emb
            (euclSnocEquiv m).measurableEmbedding).mpr ?_
          have hcs_u : HasCompactSupport (fun x => ∑ j, B i j * sys.u j x) := by
            have : ∀ s : Finset (Fin N), HasCompactSupport (fun x => ∑ j ∈ s, B i j * sys.u j x) := fun s => by
              classical induction s using Finset.induction_on with
              | empty => simp [HasCompactSupport]
              | @insert b r hb ih =>
                rw [show (fun x => ∑ j ∈ insert b r, B i j * sys.u j x) =
                  fun x => B i b * sys.u b x + ∑ j ∈ r, B i j * sys.u j x from funext fun _ => Finset.sum_insert hb]
                exact (sys.test b).2.1.mul_left.add ih
            exact this Finset.univ
          have hcs_sq : HasCompactSupport (fun x => (∑ j, B i j * sys.u j x) ^ 2) := by
            convert HasCompactSupport.comp_left hcs_u (g := fun r : ℝ => r ^ 2) (by norm_num) using 1
            rfl
          exact ((continuous_finsetSum _ fun j _ => continuous_const.mul (sys.test j).1.continuous).pow 2).integrable_of_hasCompactSupport hcs_sq
        rw [hfull_t]
        change ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), (∑ j, B i j * sys.u j (euclSnocEquiv m (y, t))) ^ 2 = _
        rw [← MeasureTheory.integral_prod_symm (fun p : EuclideanSpace ℝ (Fin m) × ℝ => (∑ j, B i j * sys.u j (euclSnocEquiv m p)) ^ 2) hprod_u,
          (euclSnocEquiv_measurePreserving m).integral_comp (euclSnocEquiv m).measurableEmbedding
            (fun x => (∑ j, B i j * sys.u j x) ^ 2),
          show (fun x => (∑ j, B i j * sys.u j x) ^ 2) = fun x => ∑ j, ∑ l, B i j * B i l * (sys.u j x * sys.u l x) by
            ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        have hi_u : ∀ j l, Integrable (fun x => B i j * B i l * (sys.u j x * sys.u l x)) volume := fun j l =>
          (((sys.test j).1.continuous.mul (sys.test l).1.continuous).integrable_of_hasCompactSupport
            ((sys.test j).2.1.mul_right)).const_mul _
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi_u j l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun l _ => hi_u j l]
        have : ∑ l : Fin N, ∫ x, B i j * B i l * (sys.u j x * sys.u l x) =
            ∑ l : Fin N, if j = l then B i j ^ 2 else 0 := Finset.sum_congr rfl fun l _ => by
          rw [integral_const_mul, sys.orthonormal j l]; by_cases h : j = l <;> simp [h, sq]
        rw [this, Finset.sum_ite_eq]; simp
      calc ∑ i, ∫ t in a..b, (((∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) +
              sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2) - ∫ y, A_t t i y ^ 2)
          = ∑ i, ((∑ j, ∑ l, B i j * B i l * testEnergyBilin (sys.u j) (sys.u l)) +
              sys.ℓ i ^ 2 * (∑ j, B i j ^ 2) - ∑ j, B i j ^ 2) := Finset.sum_congr rfl fun i _ => by
              have hgi : IntervalIntegrable (fun t => ∑ k : Fin (m + 1), ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2) volume a b :=
                (continuous_finsetSum _ fun k _ => hcont_g0 i k).intervalIntegrable a b
              have hui : IntervalIntegrable (fun t => ∫ y, A_t t i y ^ 2) volume a b :=
                (hcont_u0 i).intervalIntegrable a b
              have h1 := intervalIntegral.integral_sub (hgi.add (hui.const_mul (sys.ℓ i ^ 2))) hui
              have h2 := intervalIntegral.integral_add hgi (hui.const_mul (sys.ℓ i ^ 2))
              have h3 := intervalIntegral.integral_finsetSum (s := Finset.univ) (μ := volume)
                (f := fun k t => ∫ y, (∑ j, B i j * testGrad (sys.u j) k (euclSnocEquiv m (y, t))) ^ 2)
                (fun k _ => (hcont_g0 i k).intervalIntegrable a b)
              have h4 : ∫ t in a..b, sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2 = sys.ℓ i ^ 2 * ∫ t in a..b, ∫ y, A_t t i y ^ 2 :=
                intervalIntegral.integral_const_mul _ _
              rw [h1, h2, h3, h4, hFub_u i]
              simp_rw [hFub_g i]; congr 2; unfold testEnergyBilin; simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
        _ ≤ 0 := htri
    · intro i _
      exact (((continuous_finsetSum _ fun k _ => hcont_g0 i k).add (continuous_const.mul (hcont_u0 i))).sub (hcont_u0 i)).intervalIntegrable a b
  have htr_int_Icc : IntegrableOn (fun t =>
      normAS2 (A_t t) - normAC2 (A_t t) + ∑ i, ((∫ y, A'_t t i y ^ 2) + sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2)) (Set.Icc a b) volume := by
    simp_rw [hrew_tr]
    exact (continuous_finsetSum _ fun i _ =>
      ((continuous_finsetSum _ fun k _ => hcont_g0 i k).add
        (continuous_const.mul (hcont_u0 i))).sub (hcont_u0 i)).integrableOn_Icc
  have hint_r : Integrable (fun t =>
      4 * rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal -
      ((2 * Real.pi) ^ m)⁻¹ * gammaC * sectionRem m (sectionSlice Ω t) +
      (normAS2 (A_t t) - normAC2 (A_t t) + ∑ i, ((∫ y, A'_t t i y ^ 2) + sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2)) +
      η * (1 / 2) * H_glob ^ 4) (volume.restrict (Set.Icc a b)) :=
    (((hvol_int.const_mul _).sub (hrem_int.const_mul _)).integrableOn.add htr_int_Icc).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (hC := eNorm_ne_top))
  have hint_le := integral_mono_ae hint_l hint_r hpt_ae
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hrhs_exp : ∫ t in Set.Icc a b,
      (4 * rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal -
        ((2 * Real.pi) ^ m)⁻¹ * gammaC * sectionRem m (sectionSlice Ω t) +
        (normAS2 (A_t t) - normAC2 (A_t t) + ∑ i, ((∫ y, A'_t t i y ^ 2) + sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2)) +
        η * (1 / 2) * H_glob ^ 4) =
      4 * rieszConstant (m + 1) * (∫ t in Set.Icc a b, (volume (sectionSlice Ω t)).toReal) -
      ((2 * Real.pi) ^ m)⁻¹ * gammaC * (∫ t in Set.Icc a b, sectionRem m (sectionSlice Ω t)) +
      (∫ t in Set.Icc a b, (normAS2 (A_t t) - normAC2 (A_t t) + ∑ i, ((∫ y, A'_t t i y ^ 2) + sys.ℓ i ^ 2 * ∫ y, A_t t i y ^ 2))) +
      η * (b - a) * (1 / 2) * H_glob ^ 4 := by
    have h1 := integral_add (μ := volume.restrict (Set.Icc a b))
      (((hvol_int.const_mul (4 * rieszConstant (m + 1))).sub
        (hrem_int.const_mul (((2 * Real.pi) ^ m)⁻¹ * gammaC))).integrableOn.add htr_int_Icc)
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := η * (1 / 2) * H_glob ^ 4) (hC := eNorm_ne_top))
    have h2 := integral_add (μ := volume.restrict (Set.Icc a b))
      ((hvol_int.const_mul (4 * rieszConstant (m + 1))).sub
        (hrem_int.const_mul (((2 * Real.pi) ^ m)⁻¹ * gammaC))).integrableOn htr_int_Icc
    have h3 := integral_sub (μ := volume.restrict (Set.Icc a b))
      (hvol_int.const_mul (4 * rieszConstant (m + 1))).integrableOn
      (hrem_int.const_mul (((2 * Real.pi) ^ m)⁻¹ * gammaC)).integrableOn
    have h4 : ∫ t in Set.Icc a b, 4 * rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal =
        4 * rieszConstant (m + 1) * ∫ t in Set.Icc a b, (volume (sectionSlice Ω t)).toReal :=
      integral_const_mul _ _
    have h5 : ∫ t in Set.Icc a b, ((2 * Real.pi) ^ m)⁻¹ * gammaC * sectionRem m (sectionSlice Ω t) =
        ((2 * Real.pi) ^ m)⁻¹ * gammaC * ∫ t in Set.Icc a b, sectionRem m (sectionSlice Ω t) :=
      integral_const_mul _ _
    have h6 : ∫ _t in Set.Icc a b, (η * (1 / 2) * H_glob ^ 4) = η * (b - a) * (1 / 2) * H_glob ^ 4 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; ring
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    rw [h1, h2, h3, h4, h5, h6]
  have hvol_le : ∫ t in Set.Icc a b, (volume (sectionSlice Ω t)).toReal ≤ (volume Ω).toReal := by
    rw [← hvol_eq]
    exact setIntegral_le_integral hvol_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  -- For `t ∉ [a, b]`, `4 * rieszConstant (m+1) * |D_t| - c_m * gammaC * sectionRem D_t ≥ 0` by `sectionRem_le_normPC2`!
  have hcomp_nn : 0 ≤ ∫ t in (Set.Icc a b)ᶜ,
      (4 * rieszConstant (m + 1) * (volume (sectionSlice Ω t)).toReal -
        ((2 * Real.pi) ^ m)⁻¹ * gammaC * sectionRem m (sectionSlice Ω t)) := by
    refine setIntegral_nonneg_ae measurableSet_Icc.compl ?_
    filter_upwards [hfin_ae] with t hfin_t _
    have := sectionRem_le_normPC2 hm (measurableSet_sectionSlice hopen.measurableSet t) hfin_t
    rw [normPC2_eq_four_riesz] at this; linarith
  have hcomb_all :
      4 * rieszConstant (m + 1) * (∫ t in Set.Icc a b, (volume (sectionSlice Ω t)).toReal) -
      ((2 * Real.pi) ^ m)⁻¹ * gammaC * (∫ t in Set.Icc a b, sectionRem m (sectionSlice Ω t)) ≤
      4 * rieszConstant (m + 1) * (volume Ω).toReal -
      ((2 * Real.pi) ^ m)⁻¹ * gammaC * (∫ t : ℝ, sectionRem m (sectionSlice Ω t)) := by
    have hadd := integral_add_compl (s := Set.Icc a b) measurableSet_Icc ((hvol_int.const_mul (4 * rieszConstant (m + 1))).sub
      (hrem_int.const_mul (((2 * Real.pi) ^ m)⁻¹ * gammaC)))
    have hsub_icc := integral_sub (μ := volume.restrict (Set.Icc a b))
      (hvol_int.const_mul (4 * rieszConstant (m + 1))).integrableOn
      (hrem_int.const_mul (((2 * Real.pi) ^ m)⁻¹ * gammaC)).integrableOn
    have hsub_all := integral_sub (μ := volume)
      (hvol_int.const_mul (4 * rieszConstant (m + 1)))
      (hrem_int.const_mul (((2 * Real.pi) ^ m)⁻¹ * gammaC))
    dsimp only [Pi.sub_apply] at hadd hsub_icc hsub_all
    rw [hsub_all, hsub_icc, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hvol_eq] at hadd
    linarith
  linarith [hint_le, hrhs_exp, htr_term_int, hcomb_all]

end PathComplete

end DirichletHalfOrder
