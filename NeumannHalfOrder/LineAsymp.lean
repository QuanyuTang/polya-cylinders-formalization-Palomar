module

public import Mathlib
public import NeumannHalfOrder.LinePotential
public import NeumannHalfOrder.LineODE

/-!
# Right scattering coefficients, Volterra identity, and large-`k` asymptotics

The following estimates on the scattering coefficients enter `LineTrace.lean`.

* `rightCoeffA`, `rightCoeffB`: unique matrices with
  `solM P k x = e^{-ikx} A(k) + e^{ikx} B(k)` for `x ≥ P.a` (`k ≠ 0`),
  where `rightCoeffKA` and `rightCoeffKB` extend `k A(k)` and `k B(k)` across zero.
* `solM0_eq_volterra`: `m_0(x, k) = e^{ikx} solM P k x` satisfies equation `eq:volterra`.
* `rightCoeffA_eq`: `A(k) = I_m - (2ik)^{-1} ∫_{-a}^a U(y) m_0(y, k) dy` (equation `eq:coefficient`).
* `det_rightCoeffA_asymptotic`: `det A(k) = 1 - I(U)/(2ik) + O(|k|^{-2})` uniformly for `Im k ≥ 0`
  as `|k| → ∞` (equation `eq:det`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Matrix BigOperators Complex Topology

namespace NeumannHalfOrder

variable {m : ℕ} (P : MatrixPotential m)

/-- Right scattering coefficient `A(k) = ½ e^{ika} (M_-(a, k) - M_-'(a, k) / (ik))`
(Lemma `lem:right`). -/
noncomputable def rightCoeffA (k : ℂ) : Mat m :=
  ((2 : ℂ)⁻¹ * Complex.exp (Complex.I * k * P.a)) •
    (solM P k P.a - (Complex.I * k)⁻¹ • solM' P k P.a)

/-- Right scattering coefficient `B(k) = ½ e^{-ika} (M_-(a, k) + M_-'(a, k) / (ik))`
(Lemma `lem:right`). -/
noncomputable def rightCoeffB (k : ℂ) : Mat m :=
  ((2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * k * P.a))) •
    (solM P k P.a + (Complex.I * k)⁻¹ • solM' P k P.a)

/-- The entire product `k A(k) = ½ e^{ika} (k M_-(a, k) + i M_-'(a, k))`. -/
noncomputable def rightCoeffKA (k : ℂ) : Mat m :=
  ((2 : ℂ)⁻¹ * Complex.exp (Complex.I * k * P.a)) •
    (k • solM P k P.a + Complex.I • solM' P k P.a)

/-- The entire product `k B(k) = ½ e^{-ika} (k M_-(a, k) - i M_-'(a, k))`. -/
noncomputable def rightCoeffKB (k : ℂ) : Mat m :=
  ((2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * k * P.a))) •
    (k • solM P k P.a - Complex.I • solM' P k P.a)

lemma rightCoeffKA_eq_smul {k : ℂ} (hk : k ≠ 0) :
    rightCoeffKA P k = k • rightCoeffA P k := by
  ext r c
  simp only [rightCoeffKA, rightCoeffA, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul]
  have hik : k * (Complex.I * k)⁻¹ = -Complex.I := by
    field_simp [hk, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  calc (2 : ℂ)⁻¹ * Complex.exp (Complex.I * k * P.a) * (k * solM P k P.a r c + Complex.I * solM' P k P.a r c)
      = k * ((2 : ℂ)⁻¹ * Complex.exp (Complex.I * k * P.a) *
          (solM P k P.a r c - (Complex.I * k)⁻¹ * solM' P k P.a r c)) := by
        field_simp [hk, Complex.I_ne_zero]
        linear_combination solM' P k P.a r c * Complex.I_mul_I

lemma rightCoeffKB_eq_smul {k : ℂ} (hk : k ≠ 0) :
    rightCoeffKB P k = k • rightCoeffB P k := by
  ext r c
  simp only [rightCoeffKB, rightCoeffB, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul]
  calc (2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * k * P.a)) * (k * solM P k P.a r c - Complex.I * solM' P k P.a r c)
      = k * ((2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * k * P.a)) *
          (solM P k P.a r c + (Complex.I * k)⁻¹ * solM' P k P.a r c)) := by
        field_simp [hk, Complex.I_ne_zero]
        linear_combination -solM' P k P.a r c * Complex.I_mul_I

theorem differentiable_rightCoeffKA (r c : Fin m) :
    Differentiable ℂ (fun k : ℂ => rightCoeffKA P k r c) := by
  have h1 : Differentiable ℂ (fun k : ℂ => (2 : ℂ)⁻¹ * Complex.exp (Complex.I * k * P.a)) :=
    (Complex.differentiable_exp.comp ((differentiable_id.const_mul Complex.I).mul_const _)).const_mul _
  have h2 : Differentiable ℂ (fun k : ℂ => k * solM P k P.a r c + Complex.I * solM' P k P.a r c) :=
    (differentiable_id.mul (differentiable_solM P P.a r c)).add
      ((differentiable_solM' P P.a r c).const_mul Complex.I)
  exact h1.mul h2

theorem differentiable_rightCoeffKB (r c : Fin m) :
    Differentiable ℂ (fun k : ℂ => rightCoeffKB P k r c) := by
  have h1 : Differentiable ℂ (fun k : ℂ => (2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * k * P.a))) :=
    (Complex.differentiable_exp.comp ((differentiable_id.const_mul Complex.I).mul_const _).neg).const_mul _
  have h2 : Differentiable ℂ (fun k : ℂ => k * solM P k P.a r c - Complex.I * solM' P k P.a r c) :=
    (differentiable_id.mul (differentiable_solM P P.a r c)).sub
      ((differentiable_solM' P P.a r c).const_mul Complex.I)
  exact h1.mul h2

/-- Matching value and derivative at `x = a` shows that for `k ≠ 0` and `x ≥ P.a`,
`solM P k x = e^{-ikx} A(k) + e^{ikx} B(k)` and
`solM' P k x = -ik e^{-ikx} A(k) + ik e^{ikx} B(k)` (Lemma `lem:right`). -/
theorem solM_eq_right {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : P.a ≤ x) :
    solM P k x = Complex.exp (-(Complex.I * k * x)) • rightCoeffA P k +
                 Complex.exp (Complex.I * k * x) • rightCoeffB P k ∧
    solM' P k x = (-(Complex.I * k) * Complex.exp (-(Complex.I * k * x))) • rightCoeffA P k +
                  ((Complex.I * k) * Complex.exp (Complex.I * k * x)) • rightCoeffB P k := by
  have hik : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
  let A := rightCoeffA P k
  let B := rightCoeffB P k
  let R : ℝ → Mat m := fun t =>
    Complex.exp (-(Complex.I * k * t)) • A + Complex.exp (Complex.I * k * t) • B
  let R' : ℝ → Mat m := fun t =>
    (-(Complex.I * k) * Complex.exp (-(Complex.I * k * t))) • A +
    ((Complex.I * k) * Complex.exp (Complex.I * k * t)) • B
  have hRa : R P.a = solM P k P.a := by
    ext i j
    simp only [R, A, B, rightCoeffA, rightCoeffB, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
    have he1 : Complex.exp (-(Complex.I * k * P.a)) * Complex.exp (Complex.I * k * P.a) = 1 := by
      rw [← Complex.exp_add]; simp
    have he2 : Complex.exp (Complex.I * k * P.a) * Complex.exp (-(Complex.I * k * P.a)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (2 : ℂ)⁻¹ * (solM P k P.a i j - (Complex.I * k)⁻¹ * solM' P k P.a i j) * he1 +
      (2 : ℂ)⁻¹ * (solM P k P.a i j + (Complex.I * k)⁻¹ * solM' P k P.a i j) * he2
  have hR'a : R' P.a = solM' P k P.a := by
    ext i j
    simp only [R', A, B, rightCoeffA, rightCoeffB, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
    have he1 : Complex.exp (-(Complex.I * k * P.a)) * Complex.exp (Complex.I * k * P.a) = 1 := by
      rw [← Complex.exp_add]; simp
    have he2 : Complex.exp (Complex.I * k * P.a) * Complex.exp (-(Complex.I * k * P.a)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h1 : -(Complex.I * k) * Complex.exp (-(Complex.I * k * P.a)) *
        ((2 : ℂ)⁻¹ * Complex.exp (Complex.I * k * P.a)) = -(Complex.I * k) / 2 := by
      linear_combination -(Complex.I * k) * (2 : ℂ)⁻¹ * he1
    have h2 : (Complex.I * k) * Complex.exp (Complex.I * k * P.a) *
        ((2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * k * P.a))) = (Complex.I * k) / 2 := by
      linear_combination (Complex.I * k) * (2 : ℂ)⁻¹ * he2
    rw [← mul_assoc, h1, ← mul_assoc, h2]
    field_simp [hik]; ring
  have hexp_d : ∀ (c : ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
    intro c t
    have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hlin
    simpa [Function.comp_def, mul_comm] using h
  have hR_deriv : ∀ t i j, HasDerivAt (fun s => R s i j) (R' t i j) t := fun t i j => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * k * (s : ℂ))) * A i j)
        (-(Complex.I * k) * Complex.exp (-(Complex.I * k * (t : ℂ))) * A i j) t := by
      simpa [neg_mul] using (hexp_d (-(Complex.I * k)) t).mul_const (A i j)
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * k * (s : ℂ)) * B i j)
        ((Complex.I * k) * Complex.exp (Complex.I * k * (t : ℂ)) * B i j) t :=
      (hexp_d (Complex.I * k) t).mul_const (B i j)
    exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      |>.congr_deriv (by simp [R'])
  have hR'_deriv : ∀ t i j, HasDerivAt (fun s => R' s i j) (-(k ^ 2) * R t i j) t := fun t i j => by
    have h1 : HasDerivAt (fun s : ℝ => -(Complex.I * k) * Complex.exp (-(Complex.I * k * (s : ℂ))) * A i j)
        (-(Complex.I * k) * (-(Complex.I * k) * Complex.exp (-(Complex.I * k * (t : ℂ)))) * A i j) t := by
      simpa [neg_mul] using ((hexp_d (-(Complex.I * k)) t).const_mul (-(Complex.I * k))).mul_const (A i j)
    have h2 : HasDerivAt (fun s : ℝ => (Complex.I * k) * Complex.exp (Complex.I * k * (s : ℂ)) * B i j)
        ((Complex.I * k) * ((Complex.I * k) * Complex.exp (Complex.I * k * (t : ℂ))) * B i j) t :=
      ((hexp_d (Complex.I * k) t).const_mul (Complex.I * k)).mul_const (B i j)
    refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    change -(Complex.I * k) * (-(Complex.I * k) * Complex.exp (-(Complex.I * k * (t : ℂ)))) * A i j +
      (Complex.I * k) * ((Complex.I * k) * Complex.exp (Complex.I * k * (t : ℂ))) * B i j =
      -(k ^ 2) * (Complex.exp (-(Complex.I * k * (t : ℂ))) * A i j +
        Complex.exp (Complex.I * k * (t : ℂ)) * B i j)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (k ^ 2 * Complex.exp (-(Complex.I * k * (t : ℂ))) * A i j +
      k ^ 2 * Complex.exp (Complex.I * k * (t : ℂ)) * B i j) * hI2
  -- Define `Z(t) = solM(t) - R(t)` and check it satisfies the free ODE `Z'' + k² Z = 0` on `[P.a, ∞)`.
  have hsol := isIntegralMatSol_solM P k
  have hZ_sol : ∀ t z, P.a ≤ t → P.a ≤ z → ∀ i j,
      (solM' P k t - R' t) i j - (solM' P k z - R' z) i j =
        ∫ s in z..t, -(k ^ 2) * (solM P k s - R s) i j := by
    intro t z ht hz i j
    have h1 := hsol.integral_eq t z i j
    have hU_zero : ∀ᵐ s ∂volume, s ∈ Set.uIoc z t → P.U s = 0 := by
      have hnull : volume ({P.a} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs hmem
      have hs' : s ≠ P.a := hs
      have hge : P.a ≤ s := (le_min hz ht).trans (Set.uIoc_subset_uIcc hmem).1
      have hgt : P.a < s := lt_of_le_of_ne hge (Ne.symm hs')
      exact P.support s (by rw [abs_of_pos (lt_trans P.a_pos hgt)]; exact hgt)
    have h1' : solM' P k t i j - solM' P k z i j = ∫ s in z..t, -(k ^ 2) * solM P k s i j := by
      rw [h1]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hU_zero] with s hs hmem
      rw [hs hmem, zero_sub, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul]; simp
    have h2' : R' t i j - R' z i j = ∫ s in z..t, -(k ^ 2) * R s i j :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hR'_deriv s i j)
        ((continuous_const.mul (((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).mul continuous_const).add
          ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const))).intervalIntegrable z t)).symm
    have hi1 : IntervalIntegrable (fun s => -(k ^ 2) * solM P k s i j) volume z t :=
      (continuous_const.mul ((continuous_solM P i j).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable z t
    have hi2 : IntervalIntegrable (fun s => -(k ^ 2) * R s i j) volume z t :=
      (continuous_const.mul (((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).mul continuous_const).add
        ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const))).intervalIntegrable z t
    simp only [Matrix.sub_apply]
    have hsub : (solM' P k t i j - R' t i j) - (solM' P k z i j - R' z i j) =
        (solM' P k t i j - solM' P k z i j) - (R' t i j - R' z i j) := by ring
    rw [hsub, h1', h2', ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ => by ring
  -- Uniqueness on `[P.a, x]` via the same factorial bound as `IsIntegralMatSol.eq_zero_of_init_zero`.
  let Z : ℝ → Mat m := fun t => solM P k t - R t
  let Z' : ℝ → Mat m := fun t => solM' P k t - R' t
  have hZ_cont : ∀ i j, Continuous (fun t => Z t i j) := fun i j =>
    ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const)).sub
      (((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul continuous_const).add
       ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const))
  have hZ'_cont : ∀ i j, Continuous (fun t => Z' t i j) := fun i j =>
    (hsol.cont_deriv i j).sub
      (((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg))).mul continuous_const).add
       ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const))
  let g : ℝ → ℝ := fun t => max (maxEntryNorm (Z t)) (maxEntryNorm (Z' t))
  have hcont_sup : ∀ (F : ℝ → Mat m), (∀ i j, Continuous fun t => F t i j) →
      Continuous (fun t => maxEntryNorm (F t)) := fun F hF => by
    unfold maxEntryNorm; split_ifs with hne
    · exact Continuous.finset_sup'_apply hne fun ij _ => (hF ij.1 ij.2).norm
    · exact continuous_const
  have hg_cont : Continuous g := (hcont_sup Z hZ_cont).max (hcont_sup Z' hZ'_cont)
  obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := P.a) (b := x)).exists_isMaxOn
    ⟨P.a, le_rfl, hx⟩ hg_cont.continuousOn
  set S := g t0
  have hS_nn : 0 ≤ S :=
    ((maxEntryNorm_nonneg (Z P.a)).trans (le_max_left _ _)).trans (ht0 ⟨le_rfl, hx⟩)
  set C := max 1 (‖k‖ ^ 2)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hiter : ∀ j : ℕ, ∀ t ∈ Set.Icc P.a x, g t ≤ S * (C * |t - P.a|) ^ j / (j.factorial : ℝ) := by
    intro j; induction j with
    | zero => intro t ht; simpa using ht0 ht
    | succ j ih =>
      intro t ht
      have hsub : ∀ s ∈ Set.uIcc P.a t, s ∈ Set.Icc P.a x := fun s hs =>
        Set.uIcc_subset_Icc ⟨le_rfl, hx⟩ ht hs
      have h1 : ∀ i c, ‖Z t i c‖ ≤ S * (C * |t - P.a|) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        intro i c
        have hftc : Z t i c = ∫ s in P.a..t, Z' s i c := by
          have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => (hsol.deriv_eq s i c).sub (hR_deriv s i c))
            ((hZ'_cont i c).intervalIntegrable P.a t)).symm
          simpa [Z, Z', hRa] using h
        rw [hftc]
        exact (norm_intervalIntegral_le_abs_sub_pow (z := P.a) (x := t) (j := j)
          (C := S * C ^ (j + 1)) (by positivity) ((hZ'_cont i c).intervalIntegrable P.a t)
          fun s hs => by
            have := (norm_entry_le_maxEntryNorm (Z' s) i c).trans
              ((le_max_right _ _).trans (ih s (hsub s hs)))
            calc ‖Z' s i c‖ ≤ S * (C * |s - P.a|) ^ j / (j.factorial : ℝ) := this
              _ = S * C ^ j * |s - P.a| ^ j / (j.factorial : ℝ) := by rw [mul_pow]; ring
              _ ≤ S * C ^ (j + 1) * |s - P.a| ^ j / (j.factorial : ℝ) := by
                  have : C ^ j ≤ C ^ (j + 1) := pow_le_pow_right₀ hC1 (Nat.le_succ _)
                  gcongr).trans_eq (by rw [mul_pow]; ring)
      have h2 : ∀ i c, ‖Z' t i c‖ ≤ S * (C * |t - P.a|) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        intro i c
        have hftc : Z' t i c = ∫ s in P.a..t, -(k ^ 2) * Z s i c := by
          have h := hZ_sol t P.a ht.1 le_rfl i c
          simpa [Z, Z', hR'a] using h
        rw [hftc]
        exact (norm_intervalIntegral_le_abs_sub_pow (z := P.a) (x := t) (j := j)
          (C := S * C ^ (j + 1)) (by positivity)
          ((continuous_const.mul (hZ_cont i c)).intervalIntegrable P.a t)
          fun s hs => by
            have := (norm_entry_le_maxEntryNorm (Z s) i c).trans
              ((le_max_left _ _).trans (ih s (hsub s hs)))
            change ‖-(k ^ 2) * Z s i c‖ ≤ _
            rw [norm_mul, norm_neg, norm_pow]
            calc ‖k‖ ^ 2 * ‖Z s i c‖
                ≤ C * (S * (C * |s - P.a|) ^ j / (j.factorial : ℝ)) :=
                  mul_le_mul (le_max_right _ _) this (norm_nonneg _) (by positivity)
              _ = S * C ^ (j + 1) * |s - P.a| ^ j / (j.factorial : ℝ) := by
                  rw [mul_pow, pow_succ]; ring).trans_eq (by rw [mul_pow]; ring)
      exact max_le ((maxEntryNorm_le_iff _ (by positivity)).mpr h1)
        ((maxEntryNorm_le_iff _ (by positivity)).mpr h2)
  have htend : Tendsto (fun j : ℕ => S * (C * |x - P.a|) ^ j / (j.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (C * |x - P.a|)).tendsto_atTop_zero.const_mul S
  have hgx0 : g x = 0 := le_antisymm
    (ge_of_tendsto' htend fun j => hiter j x ⟨hx, le_rfl⟩)
    ((maxEntryNorm_nonneg (Z x)).trans (le_max_left _ _))
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · ext i j; exact norm_eq_zero.mp (le_antisymm
      ((norm_entry_le_maxEntryNorm (Z x) i j).trans ((le_max_left _ _).trans hgx0.le)) (norm_nonneg _))
  · ext i j; exact norm_eq_zero.mp (le_antisymm
      ((norm_entry_le_maxEntryNorm (Z' x) i j).trans ((le_max_right _ _).trans hgx0.le)) (norm_nonneg _))

/-- The shifted solution `m_0(x, k) = e^{ikx} M_-(x, k)` (Lemma `lem:volterra`). -/
noncomputable def solM0 (k : ℂ) (x : ℝ) : Mat m :=
  Complex.exp (Complex.I * k * x) • solM P k x

/-- Derivative of `m_0`: `m_0'(x, k) = e^{ikx} (M_-'(x, k) + ik M_-(x, k))`. -/
noncomputable def solM0' (k : ℂ) (x : ℝ) : Mat m :=
  Complex.exp (Complex.I * k * x) • (solM' P k x + (Complex.I * k) • solM P k x)

theorem hasDerivAt_solM0 (k : ℂ) (x : ℝ) (r c : Fin m) :
    HasDerivAt (fun t => solM0 P k t r c) (solM0' P k x r c) x := by
  have hlin : HasDerivAt (fun s : ℝ => Complex.I * k * (s : ℂ)) (Complex.I * k) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * k)
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * k * (s : ℂ)))
      (Complex.I * k * Complex.exp (Complex.I * k * (x : ℂ))) x := by
    have h := (Complex.hasDerivAt_exp (Complex.I * k * (x : ℂ))).comp x hlin
    simpa [Function.comp_def, mul_comm] using h
  have hm := (isIntegralMatSol_solM P k).deriv_eq x r c
  exact ((hexp.mul hm).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [solM0])).congr_deriv
    (by simp [solM0']; ring)

/-- First-order integral equation for `m_0'`:
`m_0'(x, k) = ∫_{-a}^x e^{2ik(x-y)} U(y) m_0(y, k) dy`. -/
theorem solM0'_eq_integral (k : ℂ) (x : ℝ) (r c : Fin m) :
    solM0' P k x r c =
      ∫ y in (-P.a)..x, Complex.exp (2 * Complex.I * k * (x - y)) * (P.U y * solM0 P k y) r c := by
  have hsol := isIntegralMatSol_solM P k
  let g : ℝ → ℂ := fun y => Complex.exp (-(Complex.I * k * y)) *
    (solM' P k y r c + Complex.I * k * solM P k y r c)
  -- `g(x) - g(-a) = ∫_{-a}^x e^{-2iky} (U(y) m_0(y, k))_{rc} dy` via integration by parts!
  have hcontM : ∀ i j, Continuous (fun y => solM P k y i j) := fun i j =>
    (continuous_solM P i j).comp (continuous_id.prodMk continuous_const)
  have hcontM' : ∀ i j, Continuous (fun y => solM' P k y i j) := fun i j =>
    (continuous_solM' P i j).comp (continuous_id.prodMk continuous_const)
  have hexp_d : ∀ (α : ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ))) (α * Complex.exp (α * (t : ℂ))) t := fun α t => by
    have hlin : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
    have h := (Complex.hasDerivAt_exp (α * (t : ℂ))).comp t hlin
    simpa [Function.comp_def, mul_comm] using h
  have hii_sum : ∀ (a b : ℝ) {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ s, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
    intro a b ι s f hf; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hprim_f : ∀ y : ℝ, Complex.exp (-(Complex.I * k * (y : ℂ))) =
      Complex.exp (-(Complex.I * k * ((-P.a : ℝ) : ℂ))) +
        ∫ t in (-P.a)..y, -(Complex.I * k) * Complex.exp (-(Complex.I * k * (t : ℂ))) := fun y => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Complex.exp (-(Complex.I * k * (s : ℂ))))
      (f' := fun t : ℝ => -(Complex.I * k) * Complex.exp (-(Complex.I * k * (t : ℂ))))
      (fun t _ => by
        have h := hexp_d (-(Complex.I * k)) t
        have heq1 : (fun s : ℝ => Complex.exp (-(Complex.I * k) * (s : ℂ))) =
            fun s : ℝ => Complex.exp (-(Complex.I * k * (s : ℂ))) := by ext s; congr 1; ring
        have heq2 : -(Complex.I * k) * Complex.exp (-(Complex.I * k) * (t : ℂ)) =
            -(Complex.I * k) * Complex.exp (-(Complex.I * k * (t : ℂ))) := by congr 2; ring
        rwa [heq1, heq2] at h)
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg))).intervalIntegrable (-P.a) y)
    linear_combination -hftc
  have hprim_g : ∀ y : ℝ, solM' P k y r c + Complex.I * k * solM P k y r c =
      (solM' P k (-P.a) r c + Complex.I * k * solM P k (-P.a) r c) +
        ∫ t in (-P.a)..y, (((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) r c +
          Complex.I * k * solM' P k t r c) := fun y => by
    have h1 := hsol.integral_eq y (-P.a) r c
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hsol.deriv_eq t r c).const_mul (Complex.I * k))
      ((continuous_const.mul (hcontM' r c)).intervalIntegrable (-P.a) y)
    have hi1 : IntervalIntegrable (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) r c) volume (-P.a) y := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact hii_sum (-P.a) y Finset.univ
        (fun s t => (P.U t r s - k ^ 2 * (1 : Mat m) r s) * solM P k t s c) fun s _ =>
        (((P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
          (hcontM s c).continuousOn).congr fun _ _ => mul_comm _ _
    have hi2 : IntervalIntegrable (fun t => Complex.I * k * solM' P k t r c) volume (-P.a) y :=
      (continuous_const.mul (hcontM' r c)).intervalIntegrable (-P.a) y
    have hcomb := intervalIntegral.integral_add hi1 hi2
    rw [hcomb, ← h1, h2]; ring
  have hIBP := scalar_intervalIntegral_mul_eq_sub (a := -P.a) (b := x)
    (u := fun t => -(Complex.I * k) * Complex.exp (-(Complex.I * k * (t : ℂ))))
    (v := fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) r c + Complex.I * k * solM' P k t r c)
    (U := fun t => Complex.exp (-(Complex.I * k * (t : ℂ))))
    (V := fun t => solM' P k t r c + Complex.I * k * solM P k t r c)
    ((continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).neg))).intervalIntegrable (-P.a) x)
    (by
      have hi1 : IntervalIntegrable (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) r c) volume (-P.a) x := by
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact hii_sum (-P.a) x Finset.univ
          (fun s t => (P.U t r s - k ^ 2 * (1 : Mat m) r s) * solM P k t s c) fun s _ =>
          (((P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
            (hcontM s c).continuousOn).congr fun _ _ => mul_comm _ _
      exact hi1.add ((continuous_const.mul (hcontM' r c)).intervalIntegrable (-P.a) x))
    (fun y _ => hprim_f y) (fun y _ => hprim_g y)
  have hleft_zero : solM' P k (-P.a) r c + Complex.I * k * solM P k (-P.a) r c = 0 := by
    have h := solM_eq_left P k (le_rfl : -P.a ≤ -P.a)
    simp [h.1, h.2]; ring
  have hsimp : (∫ t in (-P.a)..x,
      -(Complex.I * k) * Complex.exp (-(Complex.I * k * t)) *
        (solM' P k t r c + Complex.I * k * solM P k t r c) +
      Complex.exp (-(Complex.I * k * t)) *
        (((P.U t - k ^ 2 • (1 : Mat m)) * solM P k t) r c + Complex.I * k * solM' P k t r c)) =
      ∫ t in (-P.a)..x, Complex.exp (-(Complex.I * k * t)) * (P.U t * solM P k t) r c := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -Complex.exp (-(Complex.I * k * t)) * k ^ 2 * solM P k t r c * hI2
  rw [hsimp, hleft_zero, mul_zero, sub_zero] at hIBP
  have hmul := congr_arg (fun z => Complex.exp (2 * Complex.I * k * x) * z) hIBP
  have hlhs : Complex.exp (2 * Complex.I * k * x) * g x = solM0' P k x r c := by
    simp only [g, solM0', Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  rw [← hlhs, hmul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [solM0, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have hexp : Complex.exp (2 * Complex.I * k * x) * Complex.exp (-(Complex.I * k * y)) =
      Complex.exp (2 * Complex.I * k * (x - y)) * Complex.exp (Complex.I * k * y) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (P.U y * solM P k y) r c * hexp

/-- Equation `eq:coefficient` (Lemma `lem:volterra`): for `k ≠ 0`,
`A(k) = I_m - (2ik)^{-1} ∫_{-a}^a U(y) m_0(y, k) dy`. -/
theorem rightCoeffA_eq {k : ℂ} (hk : k ≠ 0) :
    rightCoeffA P k = (1 : Mat m) - (2 * Complex.I * k)⁻¹ •
      Matrix.of (fun r c => ∫ y in (-P.a)..P.a, (P.U y * solM0 P k y) r c) := by
  have hik : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
  have h2ik : 2 * Complex.I * k ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hk
  have hrel : solM0 P k P.a - (2 * Complex.I * k)⁻¹ • solM0' P k P.a = rightCoeffA P k := by
    have hR := solM_eq_right P hk (le_rfl : P.a ≤ P.a)
    ext r c
    simp only [solM0, solM0', hR.1, hR.2, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]
    have he1 : Complex.exp (Complex.I * k * P.a) * Complex.exp (-(Complex.I * k * P.a)) = 1 := by
      rw [← Complex.exp_add]; simp
    field_simp [h2ik]
    trans 2 * (Complex.exp (Complex.I * k * P.a) * Complex.exp (-(Complex.I * k * P.a))) *
      rightCoeffA P k r c
    · ring
    · rw [he1]; ring
  have hvol_m0 : ∀ r c, solM0 P k P.a r c - (1 : Mat m) r c =
      (2 * Complex.I * k)⁻¹ * (solM0' P k P.a r c -
        ∫ y in (-P.a)..P.a, (P.U y * solM0 P k y) r c) := by
    intro r c
    have hcont_m0 : ∀ i j, Continuous (fun y => solM0 P k y i j) := fun i j =>
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const))
    have hcont_m0' : Continuous (fun y => solM0' P k y r c) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (((continuous_solM' P r c).comp (continuous_id.prodMk continuous_const)).add
         (continuous_const.mul ((continuous_solM P r c).comp (continuous_id.prodMk continuous_const))))
    have hftc : solM0 P k P.a r c - (1 : Mat m) r c = ∫ t in (-P.a)..P.a, solM0' P k t r c := by
      have hleft : solM0 P k (-P.a) = 1 := by
        ext i j; simp only [solM0, (solM_eq_left P k le_rfl).1, Matrix.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [← hleft]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_solM0 P k t r c) (hcont_m0'.intervalIntegrable (-P.a) P.a)).symm
    -- Use `m_0'(t) = ∫_{-a}^t e^{2ik(t-y)} (U m_0)(y) dy` and Fubini!
    have hle : -P.a ≤ P.a := by linarith [P.a_pos]
    let h : ℝ → ℂ := fun y => (P.U y * solM0 P k y) r c
    have hh_int : IntegrableOn h (Set.Ioc (-P.a) P.a) volume := by
      have hint : IntervalIntegrable h volume (-P.a) P.a := by
        simp only [h, Matrix.mul_apply]
        exact (IntervalIntegrable.sum Finset.univ fun s _ =>
          ((P.entry_integrable r s).intervalIntegrable.continuousOn_mul
            (hcont_m0 s c).continuousOn).congr fun _ _ => mul_comm _ _).congr fun _ _ => by simp
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint
    have hinner : ∀ t : ℝ, ∫ y in (-P.a)..t, Complex.exp (2 * Complex.I * k * (t - y)) * h y =
        solM0' P k t r c := fun t => (solM0'_eq_integral P k t r c).symm
    have hfubini : ∫ t in (-P.a)..P.a, solM0' P k t r c =
        ∫ y in (-P.a)..P.a,
          (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (P.a - y)) - 1) * h y := by
      simp_rw [← hinner]
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      have hrewrite : ∀ t ∈ Set.Ioc (-P.a) P.a,
          ∫ y in (-P.a)..t, Complex.exp (2 * Complex.I * k * (t - y)) * h y =
            ∫ y in Set.Ioc (-P.a) P.a,
              if y < t then Complex.exp (2 * Complex.I * k * (t - y)) * h y else 0 := by
        intro t ht
        rw [intervalIntegral.integral_of_le ht.1.le]
        have hsub : ∫ y in Set.Ioc (-P.a) P.a,
              (if y < t then Complex.exp (2 * Complex.I * k * (t - y)) * h y else 0) =
            ∫ y in Set.Ioc (-P.a) P.a, (Set.Ioo (-P.a) t).indicator
              (fun y => Complex.exp (2 * Complex.I * k * (t - y)) * h y) y :=
          setIntegral_congr_fun measurableSet_Ioc fun y hy => by
            by_cases hyt : y < t
            · simp [hyt, Set.mem_Ioo, hy.1]
            · simp [hyt, Set.mem_Ioo]
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
          ← Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right ht.2)),
          ← setIntegral_indicator measurableSet_Ioo, ← hsub]
      rw [setIntegral_congr_fun measurableSet_Ioc hrewrite]
      let K : ℝ × ℝ → ℂ := fun p =>
        if p.2 < p.1 then Complex.exp (2 * Complex.I * k * (p.1 - p.2)) * h p.2 else 0
      have hK_int : Integrable K ((volume.restrict (Set.Ioc (-P.a) P.a)).prod
          (volume.restrict (Set.Ioc (-P.a) P.a))) := by
        have hmeas : AEStronglyMeasurable K ((volume.restrict (Set.Ioc (-P.a) P.a)).prod
            (volume.restrict (Set.Ioc (-P.a) P.a))) := by
          refine AEStronglyMeasurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
          exact ((Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).sub
              (Complex.continuous_ofReal.comp continuous_snd)))).aestronglyMeasurable).mul
            (hh_int.aestronglyMeasurable.comp_snd)
        let C_bd : ℝ := Real.exp (2 * ‖k‖ * (2 * P.a))
        have hdom : Integrable (fun p : ℝ × ℝ => C_bd * ‖h p.2‖)
            ((volume.restrict (Set.Ioc (-P.a) P.a)).prod (volume.restrict (Set.Ioc (-P.a) P.a))) := by
          have h1 : Integrable (fun _ : ℝ => C_bd) (volume.restrict (Set.Ioc (-P.a) P.a)) :=
            integrableOn_const (by simp)
          exact h1.mul_prod hh_int.norm
        refine hdom.mono' hmeas ?_
        have hmem_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-P.a) P.a)).prod
            (volume.restrict (Set.Ioc (-P.a) P.a))), p.1 ∈ Set.Ioc (-P.a) P.a ∧ p.2 ∈ Set.Ioc (-P.a) P.a := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        filter_upwards [hmem_prod] with ⟨t, y⟩ ⟨ht, hy⟩
        dsimp only [K]; split_ifs with hyt
        · rw [norm_mul, Complex.norm_exp]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have hre : (2 * Complex.I * k * ((t : ℂ) - y)).re ≤ ‖2 * Complex.I * k * ((t : ℂ) - y)‖ :=
            Complex.re_le_norm _
          refine hre.trans ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            show ((t : ℂ) - y) = ((t - y : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyt.le)]
          have hdiff : t - y ≤ 2 * P.a := by linarith [ht.2, hy.1]
          nlinarith [norm_nonneg k]
        · simp; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      rw [MeasureTheory.integral_integral_swap hK_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      have hswap : ∫ t in Set.Ioc (-P.a) P.a, K (t, y) =
          (∫ t in y..P.a, Complex.exp (2 * Complex.I * k * (t - y))) * h y := by
        rw [intervalIntegral.integral_of_le hy.2, ← integral_mul_const]
        have heq : ∫ t in Set.Ioc (-P.a) P.a, K (t, y) =
            ∫ t in Set.Ioc y P.a, Complex.exp (2 * Complex.I * k * (t - y)) * h y := by
          have hsub : ∫ t in Set.Ioc (-P.a) P.a, K (t, y) =
              ∫ t in Set.Ioc (-P.a) P.a, (Set.Ioc y P.a).indicator
                (fun t => Complex.exp (2 * Complex.I * k * (t - y)) * h y) t :=
            setIntegral_congr_fun measurableSet_Ioc fun t ht => by
              by_cases hyt : y < t
              · simp [K, hyt, Set.mem_Ioc, ht.2]
              · simp [K, hyt, Set.mem_Ioc]
          rw [hsub, setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left hy.1.le)]
        exact heq
      rw [hswap]
      have hderiv : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => (2 * Complex.I * k)⁻¹ * Complex.exp (2 * Complex.I * k * (s - y)))
            (Complex.exp (2 * Complex.I * k * (t - y))) t := fun t => by
        have hlin : HasDerivAt (fun s : ℝ => 2 * Complex.I * k * ((s : ℂ) - y)) (2 * Complex.I * k) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (y : ℂ)).const_mul (2 * Complex.I * k)
        have hexp : HasDerivAt (fun s : ℝ => Complex.exp (2 * Complex.I * k * ((s : ℂ) - y)))
            (2 * Complex.I * k * Complex.exp (2 * Complex.I * k * ((t : ℂ) - y))) t := by
          have h := (Complex.hasDerivAt_exp (2 * Complex.I * k * ((t : ℂ) - y))).comp t hlin
          simpa [Function.comp_def, mul_comm] using h
        have hmul := hexp.const_mul (2 * Complex.I * k)⁻¹
        convert hmul using 1; field_simp [h2ik]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.sub continuous_const))).intervalIntegrable y P.a)]
      simp only [sub_self, mul_zero, Complex.exp_zero]; ring
    rw [hftc, hfubini]
    have hsplit : (∫ y in (-P.a)..P.a,
        (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (P.a - y)) - 1) * h y) =
        (2 * Complex.I * k)⁻¹ * ((∫ y in (-P.a)..P.a, Complex.exp (2 * Complex.I * k * (P.a - y)) * h y) -
          ∫ y in (-P.a)..P.a, h y) := by
      have hi_h : IntervalIntegrable h volume (-P.a) P.a :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hh_int
      have hi_e : IntervalIntegrable (fun y => Complex.exp (2 * Complex.I * k * (P.a - y)) * h y)
          volume (-P.a) P.a :=
        hi_h.continuousOn_mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))).continuousOn
      rw [← intervalIntegral.integral_sub hi_e hi_h, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    exact hsplit.trans (by dsimp only [h]; rw [← solM0'_eq_integral P k P.a r c])
  ext r c
  rw [← hrel, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, smul_eq_mul]
  linear_combination hvol_m0 r c

/-- Equation `eq:volterra` (Lemma `lem:volterra`): for `k ≠ 0` and `x ∈ [-a, a]`,
`m_0(x, k) = I_m + ∫_{-a}^x (2ik)^{-1} (e^{2ik(x-y)} - 1) U(y) m_0(y, k) dy`. -/
theorem solM0_eq_volterra {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : -P.a ≤ x) (r c : Fin m) :
    solM0 P k x r c = (1 : Mat m) r c +
      ∫ y in (-P.a)..x,
        (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (x - y)) - 1) *
          (P.U y * solM0 P k y) r c := by
  have hik : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
  have h2ik : 2 * Complex.I * k ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hk
  have hcont_m0 : ∀ i j, Continuous (fun y => solM0 P k y i j) := fun i j =>
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const))
  have hcont_m0' : Continuous (fun y => solM0' P k y r c) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (((continuous_solM' P r c).comp (continuous_id.prodMk continuous_const)).add
       (continuous_const.mul ((continuous_solM P r c).comp (continuous_id.prodMk continuous_const))))
  have hftc : solM0 P k x r c - (1 : Mat m) r c = ∫ t in (-P.a)..x, solM0' P k t r c := by
    have hleft : solM0 P k (-P.a) = 1 := by
      ext i j; simp only [solM0, (solM_eq_left P k le_rfl).1, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [← hleft]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_solM0 P k t r c) (hcont_m0'.intervalIntegrable (-P.a) x)).symm
  let h : ℝ → ℂ := fun y => (P.U y * solM0 P k y) r c
  have hh_int : IntegrableOn h (Set.Ioc (-P.a) x) volume := by
    have hsum_i : ∀ s : Finset (Fin m),
        IntervalIntegrable (fun y => ∑ j ∈ s, P.U y r j * solM0 P k y j c) volume (-P.a) x := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((P.entry_integrable r a).intervalIntegrable.continuousOn_mul
          (hcont_m0 a c).continuousOn).congr fun _ _ => mul_comm _ _).add ih
    have hint : IntervalIntegrable h volume (-P.a) x := by
      simpa [h, Matrix.mul_apply] using hsum_i Finset.univ
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hint
  have hswap_eq : ∫ t in (-P.a)..x, solM0' P k t r c =
      ∫ y in (-P.a)..x,
        (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (x - y)) - 1) * h y := by
    simp_rw [solM0'_eq_integral P k _ r c]
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    have hrewrite : ∀ t ∈ Set.Ioc (-P.a) x,
        ∫ y in (-P.a)..t, Complex.exp (2 * Complex.I * k * (t - y)) * h y =
          ∫ y in Set.Ioc (-P.a) x,
            if y < t then Complex.exp (2 * Complex.I * k * (t - y)) * h y else 0 := by
      intro t ht
      rw [intervalIntegral.integral_of_le ht.1.le]
      have hsub : ∫ y in Set.Ioc (-P.a) x,
            (if y < t then Complex.exp (2 * Complex.I * k * (t - y)) * h y else 0) =
          ∫ y in Set.Ioc (-P.a) x, (Set.Ioo (-P.a) t).indicator
            (fun y => Complex.exp (2 * Complex.I * k * (t - y)) * h y) y :=
        setIntegral_congr_fun measurableSet_Ioc fun y hy => by
          by_cases hyt : y < t
          · simp [hyt, Set.mem_Ioo, hy.1]
          · simp [hyt, Set.mem_Ioo]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        ← Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right ht.2)),
        ← setIntegral_indicator measurableSet_Ioo, ← hsub]
    rw [setIntegral_congr_fun measurableSet_Ioc hrewrite]
    let K : ℝ × ℝ → ℂ := fun p =>
      if p.2 < p.1 then Complex.exp (2 * Complex.I * k * (p.1 - p.2)) * h p.2 else 0
    have hK_int : Integrable K ((volume.restrict (Set.Ioc (-P.a) x)).prod
        (volume.restrict (Set.Ioc (-P.a) x))) := by
      have hmeas : AEStronglyMeasurable K ((volume.restrict (Set.Ioc (-P.a) x)).prod
          (volume.restrict (Set.Ioc (-P.a) x))) :=
        AEStronglyMeasurable.indicator
          (((Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).sub
              (Complex.continuous_ofReal.comp continuous_snd)))).aestronglyMeasurable).mul
            hh_int.aestronglyMeasurable.comp_snd)
          (measurableSet_lt (measurable_snd : Measurable fun p : ℝ × ℝ => p.2) measurable_fst)
      let C_bd : ℝ := Real.exp (2 * ‖k‖ * (x + P.a))
      have hdom : Integrable (fun p : ℝ × ℝ => C_bd * ‖h p.2‖)
          ((volume.restrict (Set.Ioc (-P.a) x)).prod (volume.restrict (Set.Ioc (-P.a) x))) :=
        (integrableOn_const (by simp)).mul_prod hh_int.norm
      refine hdom.mono' hmeas ?_
      have hmem_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-P.a) x)).prod
          (volume.restrict (Set.Ioc (-P.a) x))), p.1 ∈ Set.Ioc (-P.a) x ∧ p.2 ∈ Set.Ioc (-P.a) x := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hmem_prod] with ⟨t, y⟩ ⟨ht, hy⟩
      dsimp only [K]; split_ifs with hyt
      · rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          show ((t : ℂ) - y) = ((t - y : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyt.le)]
        have hdiff : t - y ≤ x + P.a := by linarith [ht.2, hy.1]
        nlinarith [norm_nonneg k]
      · simp; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    rw [MeasureTheory.integral_integral_swap hK_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hswap : ∫ t in Set.Ioc (-P.a) x, K (t, y) =
        (∫ t in y..x, Complex.exp (2 * Complex.I * k * (t - y))) * h y := by
      rw [intervalIntegral.integral_of_le hy.2, ← integral_mul_const]
      have hsub : ∫ t in Set.Ioc (-P.a) x, K (t, y) =
          ∫ t in Set.Ioc (-P.a) x, (Set.Ioc y x).indicator
            (fun t => Complex.exp (2 * Complex.I * k * (t - y)) * h y) t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        by_cases hyt : y < t
        · simp [K, hyt, Set.mem_Ioc, ht.2]
        · simp [K, hyt, Set.mem_Ioc]
      rw [hsub, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left hy.1.le)]
    rw [hswap]
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => (2 * Complex.I * k)⁻¹ * Complex.exp (2 * Complex.I * k * (s - y)))
          (Complex.exp (2 * Complex.I * k * (t - y))) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => 2 * Complex.I * k * ((s : ℂ) - y)) (2 * Complex.I * k) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (y : ℂ)).const_mul (2 * Complex.I * k)
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (2 * Complex.I * k * ((s : ℂ) - y)))
          (2 * Complex.I * k * Complex.exp (2 * Complex.I * k * ((t : ℂ) - y))) t := by
        have h := (Complex.hasDerivAt_exp (2 * Complex.I * k * ((t : ℂ) - y))).comp t hlin
        simpa [Function.comp_def, mul_comm] using h
      have hmul := hexp.const_mul (2 * Complex.I * k)⁻¹
      convert hmul using 1; field_simp [h2ik]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.sub continuous_const))).intervalIntegrable y x)]
    simp only [sub_self, mul_zero, Complex.exp_zero]; ring
  linear_combination hftc + hswap_eq

/-- Uniform bound on `m_0(x, k)` and `m_0(x, k) - I_m` in the closed upper half-plane `Im k ≥ 0`
for `|k| ≥ 1` (Lemma `lem:large`). -/
theorem solM0_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℂ), 0 ≤ k.im → 1 ≤ ‖k‖ → ∀ x ∈ Set.Icc (-P.a) P.a,
      maxEntryNorm (solM0 P k x - 1) ≤ C / ‖k‖ := by
  have hkernel_bd : ∀ (k : ℂ), 0 ≤ k.im → k ≠ 0 → ∀ (s : ℝ), 0 ≤ s →
      ‖(2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * s) - 1)‖ ≤ ‖k‖⁻¹ := by
    intro k him hk s hs
    have hre : (2 * Complex.I * k * s).re ≤ 0 := by
      have : (2 * Complex.I * k * s).re = -2 * k.im * s := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [this]; nlinarith
    have hexp_le : ‖Complex.exp (2 * Complex.I * k * s)‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre
    have hsub : ‖Complex.exp (2 * Complex.I * k * s) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [norm_one (α := ℂ)])
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    calc (2 * ‖k‖)⁻¹ * ‖Complex.exp (2 * Complex.I * k * s) - 1‖
        ≤ (2 * ‖k‖)⁻¹ * 2 := by gcongr
      _ = ‖k‖⁻¹ := by field_simp [norm_ne_zero_iff.mpr hk]
  set K0 : ℝ := (m : ℝ) * P.M
  have hK0_nn : 0 ≤ K0 := by positivity [P.M_pos]
  -- Grönwall bound: `maxEntryNorm (m_0(x, k)) ≤ exp(K0 * (x + a) / ‖k‖) ≤ exp(2 a K0)`.
  have hm0_bd : ∀ (k : ℂ), 0 ≤ k.im → 1 ≤ ‖k‖ → ∀ x ∈ Set.Icc (-P.a) P.a,
      maxEntryNorm (solM0 P k x) ≤ Real.exp (2 * P.a * K0) := by
    intro k him hk1 x hx
    have hk : k ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hcont : ∀ i j, Continuous (fun t => solM0 P k t i j) := fun i j =>
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const))
    let g : ℝ → ℝ := fun t => maxEntryNorm (solM0 P k t)
    have hg_cont : Continuous g := by
      unfold g maxEntryNorm; split_ifs with hne
      · exact Continuous.finset_sup'_apply hne fun ij _ => (hcont ij.1 ij.2).norm
      · exact continuous_const
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := -P.a) (b := P.a)).exists_isMaxOn
      ⟨-P.a, le_rfl, by linarith [P.a_pos]⟩ hg_cont.continuousOn
    set S := g t0
    have hvol : ∀ t ∈ Set.Icc (-P.a) P.a, g t ≤ 1 + (K0 / ‖k‖) * ∫ y in (-P.a)..t, g y := by
      intro t ht
      rw [show g t = maxEntryNorm (solM0 P k t) from rfl,
        maxEntryNorm_le_iff _ (by
          have : 0 ≤ ∫ y in (-P.a)..t, g y :=
            intervalIntegral.integral_nonneg ht.1 fun y _ => maxEntryNorm_nonneg _
          positivity)]
      intro r c
      rw [solM0_eq_volterra P hk ht.1 r c]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [Matrix.one_apply]; split_ifs <;> simp
      · have hint : IntervalIntegrable
            (fun y => (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (t - y)) - 1) *
              (P.U y * solM0 P k y) r c) volume (-P.a) t := by
          have h1 : IntervalIntegrable (fun y => (P.U y * solM0 P k y) r c) volume (-P.a) t := by
            simp only [Matrix.mul_apply]
            exact (IntervalIntegrable.sum Finset.univ fun s _ =>
              ((P.entry_integrable r s).intervalIntegrable.continuousOn_mul
                (hcont s c).continuousOn).congr fun _ _ => mul_comm _ _).congr fun _ _ => by simp
          have hcont_ker : Continuous (fun y : ℝ =>
              (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * ((t : ℂ) - (y : ℂ))) - 1)) :=
            continuous_const.mul ((Complex.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))).sub
              continuous_const)
          exact h1.continuousOn_mul hcont_ker.continuousOn
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        have hdom : IntervalIntegrable (fun y => (K0 / ‖k‖) * g y) volume (-P.a) t :=
          (continuous_const.mul hg_cont).intervalIntegrable (-P.a) t
        refine (intervalIntegral.integral_mono_on ht.1 hint.norm hdom fun y hy => ?_).trans_eq
          (intervalIntegral.integral_const_mul _ _)
        rw [norm_mul]
        have hk_b : ‖(2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * ((t : ℂ) - (y : ℂ))) - 1)‖ ≤ ‖k‖⁻¹ := by
          simpa [Complex.ofReal_sub] using hkernel_bd k him hk (t - y) (sub_nonneg.mpr hy.2)
        have hprod : ‖(P.U y * solM0 P k y) r c‖ ≤ K0 * g y := by
          refine (norm_entry_le_maxEntryNorm _ r c).trans ((maxEntryNorm_mul_le _ _).trans ?_)
          have hU : maxEntryNorm (P.U y) ≤ P.M :=
            (maxEntryNorm_le_iff _ P.M_pos.le).mpr fun i j => P.entry_norm_le y i j
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg m)) (maxEntryNorm_nonneg _)
        calc ‖(2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (t - y)) - 1)‖ *
              ‖(P.U y * solM0 P k y) r c‖
            ≤ ‖k‖⁻¹ * (K0 * g y) := mul_le_mul hk_b hprod (norm_nonneg _) (by positivity)
          _ = (K0 / ‖k‖) * g y := by ring
    -- Iterate the Volterra inequality to get `g t ≤ ∑_{j=0}^{N-1} (K0 (t+a)/‖k‖)^j / j! + S (K0 (t+a)/‖k‖)^N / N!`.
    set α := K0 / ‖k‖
    have hα_nn : 0 ≤ α := by positivity
    have hiter : ∀ N : ℕ, ∀ t ∈ Set.Icc (-P.a) P.a,
        g t ≤ (∑ j ∈ Finset.range N, (α * (t + P.a)) ^ j / (j.factorial : ℝ)) +
          S * (α * (t + P.a)) ^ N / (N.factorial : ℝ) := by
      intro N; induction N with
      | zero => intro t ht; simpa using ht0 ht
      | succ N ih =>
        intro t ht
        refine (hvol t ht).trans ?_
        have hcont_sum : Continuous (fun y : ℝ =>
            ∑ j ∈ Finset.range N, (α * (y + P.a)) ^ j / (j.factorial : ℝ)) := by
          classical
          induction (Finset.range N) using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a r ha ih_s =>
            simp_rw [Finset.sum_insert ha]
            exact (((continuous_const.mul (continuous_id.add continuous_const)).pow a).div_const _).add ih_s
        have hmono : ∫ y in (-P.a)..t, g y ≤
            ∫ y in (-P.a)..t,
              ((∑ j ∈ Finset.range N, (α * (y + P.a)) ^ j / (j.factorial : ℝ)) +
                S * (α * (y + P.a)) ^ N / (N.factorial : ℝ)) :=
          intervalIntegral.integral_mono_on ht.1
            (hg_cont.intervalIntegrable (-P.a) t)
            ((hcont_sum.add
              ((continuous_const.mul ((continuous_const.mul (continuous_id.add continuous_const)).pow N)).div_const _)).intervalIntegrable (-P.a) t)
            fun y hy => ih y ⟨hy.1, hy.2.trans ht.2⟩
        have hint_pow : ∀ j : ℕ,
            α * ∫ y in (-P.a)..t, (α * (y + P.a)) ^ j / (j.factorial : ℝ) =
              (α * (t + P.a)) ^ (j + 1) / ((j + 1).factorial : ℝ) := fun j => by
          rw [intervalIntegral.integral_div,
            show (fun y : ℝ => (α * (y + P.a)) ^ j) = fun y => α ^ j * (y + P.a) ^ j by
              ext y; rw [mul_pow],
            intervalIntegral.integral_const_mul]
          have hI : ∫ y in (-P.a)..t, (y + P.a) ^ j = (t + P.a) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
            have := abs_intervalIntegral_abs_sub_pow (-P.a) t j
            have hcongr : ∫ y in (-P.a)..t, |y - (-P.a)| ^ j = ∫ y in (-P.a)..t, (y + P.a) ^ j :=
              intervalIntegral.integral_congr fun y hy => by
                rw [Set.uIcc_of_le ht.1] at hy
                rw [sub_neg_eq_add, abs_of_nonneg (by linarith [hy.1])]
            rw [hcongr] at this
            have hnn : 0 ≤ ∫ y in (-P.a)..t, (y + P.a) ^ j :=
              intervalIntegral.integral_nonneg ht.1 fun y hy => pow_nonneg (by linarith [hy.1]) j
            rw [abs_of_nonneg hnn, sub_neg_eq_add, abs_of_nonneg (by linarith [ht.1])] at this
            exact this
          rw [hI, Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
          field_simp; ring
        have hsum_range_int : ∀ s : Finset ℕ,
            ∫ y in (-P.a)..t, ∑ j ∈ s, (α * (y + P.a)) ^ j / (j.factorial : ℝ) =
              ∑ j ∈ s, ∫ y in (-P.a)..t, (α * (y + P.a)) ^ j / (j.factorial : ℝ) := by
          have hcont_fin : ∀ r : Finset ℕ,
              Continuous (fun y : ℝ => ∑ j ∈ r, (α * (y + P.a)) ^ j / (j.factorial : ℝ)) := fun r => by
            classical
            induction r using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert b u hb ih_u =>
              simp_rw [Finset.sum_insert hb]
              exact (((continuous_const.mul (continuous_id.add continuous_const)).pow b).div_const _).add ih_u
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a r ha ih_r =>
            simp_rw [Finset.sum_insert ha]
            have hi1 : IntervalIntegrable (fun y : ℝ => (α * (y + P.a)) ^ a / (a.factorial : ℝ)) volume (-P.a) t :=
              (((continuous_const.mul (continuous_id.add continuous_const)).pow a).div_const _).intervalIntegrable _ _
            have hi2 : IntervalIntegrable (fun y : ℝ => ∑ j ∈ r, (α * (y + P.a)) ^ j / (j.factorial : ℝ)) volume (-P.a) t :=
              (hcont_fin r).intervalIntegrable _ _
            rw [intervalIntegral.integral_add hi1 hi2, ih_r]
        have hsum_int : α * ∫ y in (-P.a)..t,
            ((∑ j ∈ Finset.range N, (α * (y + P.a)) ^ j / (j.factorial : ℝ)) +
              S * (α * (y + P.a)) ^ N / (N.factorial : ℝ)) =
            (∑ j ∈ Finset.range N, (α * (t + P.a)) ^ (j + 1) / ((j + 1).factorial : ℝ)) +
              S * (α * (t + P.a)) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          have hi_s : IntervalIntegrable
              (fun y : ℝ => ∑ j ∈ Finset.range N, (α * (y + P.a)) ^ j / (j.factorial : ℝ)) volume (-P.a) t :=
            hcont_sum.intervalIntegrable _ _
          have hi_t : IntervalIntegrable
              (fun y : ℝ => S * (α * (y + P.a)) ^ N / (N.factorial : ℝ)) volume (-P.a) t :=
            ((continuous_const.mul ((continuous_const.mul (continuous_id.add continuous_const)).pow N)).div_const _).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi_s hi_t, hsum_range_int (Finset.range N),
            mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun j _ => hint_pow j
          · rw [show (fun y : ℝ => S * (α * (y + P.a)) ^ N / (N.factorial : ℝ)) =
                fun y => S * ((α * (y + P.a)) ^ N / (N.factorial : ℝ)) by ext y; ring,
              intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm α S, mul_assoc,
              hint_pow N]; ring
        have hle_rhs : 1 + α * ∫ y in (-P.a)..t, g y ≤
            1 + ((∑ j ∈ Finset.range N, (α * (t + P.a)) ^ (j + 1) / ((j + 1).factorial : ℝ)) +
              S * (α * (t + P.a)) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
          rw [← hsum_int]; linarith [mul_le_mul_of_nonneg_left hmono hα_nn]
        refine hle_rhs.trans_eq ?_
        rw [Finset.sum_range_succ']; simp; ring
    have hlim : Tendsto (fun N : ℕ =>
        (∑ j ∈ Finset.range N, (α * (x + P.a)) ^ j / (j.factorial : ℝ)) +
          S * (α * (x + P.a)) ^ N / (N.factorial : ℝ))
        atTop (𝓝 (Real.exp (α * (x + P.a)) + 0)) := by
      refine Tendsto.add ?_ ?_
      · simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
          (Real.summable_pow_div_factorial (α * (x + P.a))).hasSum.tendsto_sum_nat
      · simpa [mul_div_assoc] using
          (Real.summable_pow_div_factorial (α * (x + P.a))).tendsto_atTop_zero.const_mul S
    have hle := ge_of_tendsto' hlim fun N => hiter N x hx
    rw [add_zero] at hle
    refine hle.trans (Real.exp_le_exp.mpr ?_)
    have hα_le : α ≤ K0 := div_le_self hK0_nn hk1
    have hxa : x + P.a ≤ 2 * P.a := by linarith [hx.2]
    nlinarith [hx.1]
  refine ⟨2 * P.a * K0 * Real.exp (2 * P.a * K0), by have := P.a_pos; positivity, fun k him hk1 x hx => ?_⟩
  have hk : k ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [maxEntryNorm_le_iff _ (by have := P.a_pos; positivity)]
  intro r c
  have hsub : (solM0 P k x - 1) r c =
      ∫ y in (-P.a)..x, (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (x - y)) - 1) *
        (P.U y * solM0 P k y) r c := by
    rw [Matrix.sub_apply, solM0_eq_volterra P hk hx.1 r c]; ring
  rw [hsub]
  have hcont : ∀ i j, Continuous (fun y => solM0 P k y i j) := fun i j =>
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const))
  have hint : IntervalIntegrable
      (fun y => (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (x - y)) - 1) *
        (P.U y * solM0 P k y) r c) volume (-P.a) x := by
    have h1 : IntervalIntegrable (fun y => (P.U y * solM0 P k y) r c) volume (-P.a) x := by
      simp only [Matrix.mul_apply]
      exact (IntervalIntegrable.sum Finset.univ fun s _ =>
        ((P.entry_integrable r s).intervalIntegrable.continuousOn_mul
          (hcont s c).continuousOn).congr fun _ _ => mul_comm _ _).congr fun _ _ => by simp
    have hcont_ker : Continuous (fun y : ℝ =>
        (2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * ((x : ℂ) - (y : ℂ))) - 1)) :=
      continuous_const.mul ((Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))).sub
        continuous_const)
    exact h1.continuousOn_mul hcont_ker.continuousOn
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
  calc ∫ y in (-P.a)..x,
        ‖(2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (x - y)) - 1) *
          (P.U y * solM0 P k y) r c‖
      ≤ ∫ _y in (-P.a)..x, (K0 * Real.exp (2 * P.a * K0) / ‖k‖) := by
        refine intervalIntegral.integral_mono_on hx.1 hint.norm intervalIntegrable_const fun y hy => ?_
        rw [norm_mul]
        have hk_b : ‖(2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * ((x : ℂ) - (y : ℂ))) - 1)‖ ≤ ‖k‖⁻¹ := by
          simpa [Complex.ofReal_sub] using hkernel_bd k him hk (x - y) (sub_nonneg.mpr hy.2)
        have hU : maxEntryNorm (P.U y) ≤ P.M :=
          (maxEntryNorm_le_iff _ P.M_pos.le).mpr fun i j => P.entry_norm_le y i j
        have hm := hm0_bd k him hk1 y ⟨hy.1, hy.2.trans hx.2⟩
        have hprod : ‖(P.U y * solM0 P k y) r c‖ ≤ K0 * Real.exp (2 * P.a * K0) :=
          (norm_entry_le_maxEntryNorm _ r c).trans ((maxEntryNorm_mul_le _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg m)) hm
              (maxEntryNorm_nonneg _) hK0_nn))
        calc ‖(2 * Complex.I * k)⁻¹ * (Complex.exp (2 * Complex.I * k * (x - y)) - 1)‖ *
              ‖(P.U y * solM0 P k y) r c‖
            ≤ ‖k‖⁻¹ * (K0 * Real.exp (2 * P.a * K0)) :=
              mul_le_mul hk_b hprod (norm_nonneg _) (by positivity)
          _ = K0 * Real.exp (2 * P.a * K0) / ‖k‖ := by ring
    _ = (x + P.a) * (K0 * Real.exp (2 * P.a * K0) / ‖k‖) := by
        simp [intervalIntegral.integral_const, sub_neg_eq_add]; ring
    _ ≤ (2 * P.a) * (K0 * Real.exp (2 * P.a * K0) / ‖k‖) := by
        gcongr; linarith [hx.2]
    _ = 2 * P.a * K0 * Real.exp (2 * P.a * K0) / ‖k‖ := by ring

/-- Equation `eq:det` (Lemma `lem:large`): uniformly for `Im k ≥ 0` and `|k| ≥ 1`,
`det A(k) = 1 - I(U) / (2ik) + O(|k|^{-2})`. -/
theorem det_rightCoeffA_asymptotic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℂ), 0 ≤ k.im → 1 ≤ ‖k‖ →
      ‖(rightCoeffA P k).det - (1 - P.traceIntegral / (2 * Complex.I * k))‖ ≤
        C / ‖k‖ ^ 2 := by
  obtain ⟨C0, hC0_nn, hC0⟩ := solM0_upper_bound P
  set K0 : ℝ := (m : ℝ) * P.M
  set C1 : ℝ := (m : ℝ) * P.M * C0 * P.a + (m : ℝ) * P.M * P.a
  -- First, bound `A(k) - (1 - (2ik)^{-1} ∫_{-a}^a U(y) dy)` by `O(|k|^{-2})`.
  have hA_err : ∀ (k : ℂ), 0 ≤ k.im → 1 ≤ ‖k‖ →
      maxEntryNorm (rightCoeffA P k -
        ((1 : Mat m) - (2 * Complex.I * k)⁻¹ •
          Matrix.of (fun r c => ∫ y in (-P.a)..P.a, P.U y r c))) ≤
        (P.a * K0 * C0) / ‖k‖ ^ 2 := by
    intro k him hk1
    have hk : k ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hle : -P.a ≤ P.a := by linarith [P.a_pos]
    rw [maxEntryNorm_le_iff _ (by positivity [P.a_pos, P.M_pos])]
    intro r c
    rw [rightCoeffA_eq P hk]
    have hdiff : ((1 : Mat m) - (2 * Complex.I * k)⁻¹ •
          Matrix.of (fun r c => ∫ y in (-P.a)..P.a, (P.U y * solM0 P k y) r c) -
        ((1 : Mat m) - (2 * Complex.I * k)⁻¹ •
          Matrix.of (fun r c => ∫ y in (-P.a)..P.a, P.U y r c))) r c =
        -(2 * Complex.I * k)⁻¹ *
          ∫ y in (-P.a)..P.a, (P.U y * (solM0 P k y - 1)) r c := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hcont : ∀ i j, Continuous (fun y => solM0 P k y i j) := fun i j =>
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const))
      have hi1 : IntervalIntegrable (fun y => (P.U y * solM0 P k y) r c) volume (-P.a) P.a := by
        simp only [Matrix.mul_apply]
        exact (IntervalIntegrable.sum Finset.univ fun s _ =>
          ((P.entry_integrable r s).intervalIntegrable.continuousOn_mul
            (hcont s c).continuousOn).congr fun _ _ => mul_comm _ _).congr fun _ _ => by simp
      have hi2 : IntervalIntegrable (fun y => P.U y r c) volume (-P.a) P.a :=
        (P.entry_integrable r c).intervalIntegrable
      have hsub_i : (fun y => (P.U y * (solM0 P k y - 1)) r c) =
          fun y => (P.U y * solM0 P k y) r c - P.U y r c := by
        ext y; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
      rw [hsub_i, intervalIntegral.integral_sub hi1 hi2]; ring
    rw [hdiff, norm_mul, norm_neg, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
    have hint_bd : ‖∫ y in (-P.a)..P.a, (P.U y * (solM0 P k y - 1)) r c‖ ≤
        2 * P.a * K0 * (C0 / ‖k‖) := by
      have hcont : ∀ i j, Continuous (fun y => solM0 P k y i j) := fun i j =>
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          ((continuous_solM P i j).comp (continuous_id.prodMk continuous_const))
      have hi : IntervalIntegrable (fun y => (P.U y * (solM0 P k y - 1)) r c) volume (-P.a) P.a := by
        have hsum_i : ∀ s : Finset (Fin m),
            IntervalIntegrable (fun y => ∑ j ∈ s, P.U y r j * (solM0 P k y j c - (1 : Mat m) j c)) volume (-P.a) P.a := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (((P.entry_integrable r a).intervalIntegrable.continuousOn_mul
              ((hcont a c).sub continuous_const).continuousOn).congr fun _ _ => mul_comm _ _).add ih
        simpa [Matrix.mul_apply, Matrix.sub_apply] using hsum_i Finset.univ
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      calc ∫ y in (-P.a)..P.a, ‖(P.U y * (solM0 P k y - 1)) r c‖
          ≤ ∫ _y in (-P.a)..P.a, K0 * (C0 / ‖k‖) := by
            refine intervalIntegral.integral_mono_on hle hi.norm intervalIntegrable_const fun y hy => ?_
            have hU : maxEntryNorm (P.U y) ≤ P.M :=
              (maxEntryNorm_le_iff _ P.M_pos.le).mpr fun i j => P.entry_norm_le y i j
            have hdm := hC0 k him hk1 y ⟨hy.1, hy.2⟩
            exact (norm_entry_le_maxEntryNorm _ r c).trans ((maxEntryNorm_mul_le _ _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg m)) hdm
                (maxEntryNorm_nonneg _) (by positivity [P.M_pos])))
        _ = 2 * P.a * K0 * (C0 / ‖k‖) := by
            simp [intervalIntegral.integral_const, sub_neg_eq_add]; ring
    calc (2 * ‖k‖)⁻¹ * ‖∫ y in (-P.a)..P.a, (P.U y * (solM0 P k y - 1)) r c‖
        ≤ (2 * ‖k‖)⁻¹ * (2 * P.a * K0 * (C0 / ‖k‖)) := by gcongr
      _ = P.a * K0 * C0 / ‖k‖ ^ 2 := by field_simp [show ‖k‖ ≠ 0 by linarith]
  -- Expand `det(I_m + H)` using Leibniz formula `Matrix.det_apply`.
  set B : ℝ := P.a * P.M + P.a * K0 * C0
  have hB_nn : 0 ≤ B := by positivity [P.a_pos, P.M_pos]
  -- Bound `‖det(1 + H) - (1 + trace H)‖ ≤ (m! + 2^m) * (B + 1)^m / ‖k‖²` for `maxEntryNorm H ≤ B / ‖k‖`, `‖k‖ ≥ 1`.
  have hdet_exp : ∀ (H : Mat m) (t : ℝ), 1 ≤ t → maxEntryNorm H ≤ B / t →
      ‖(1 + H).det - (1 + Matrix.trace H)‖ ≤
        ((m.factorial : ℝ) + (2 : ℝ) ^ m) * (B + 1) ^ m / t ^ 2 := by
    intro H t ht hH
    have ht_pos : 0 < t := by linarith
    have hH_le : ∀ r c, ‖H r c‖ ≤ B / t := fun r c => (norm_entry_le_maxEntryNorm H r c).trans hH
    have h1H_le : ∀ r c, ‖(1 + H) r c‖ ≤ B + 1 := fun r c => by
      simp only [Matrix.add_apply, Matrix.one_apply]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(if r = c then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      have h2 : ‖H r c‖ ≤ B := (hH_le r c).trans (div_le_self hB_nn ht)
      linarith
    rw [Matrix.det_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
    have hperm_bd : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
        ‖Equiv.Perm.sign σ • ∏ i : Fin m, (1 + H) (σ i) i‖ ≤ (B + 1) ^ m / t ^ 2 := by
      intro σ hσ
      have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have ⟨i₁, hi₁⟩ : ∃ i₁ : Fin m, σ i₁ ≠ i₁ := by
        by_contra hall; push Not at hall; exact hne (Equiv.ext fun i => hall i)
      have ⟨i₂, hi₂_ne, hi₂⟩ : ∃ i₂ : Fin m, i₂ ≠ i₁ ∧ σ i₂ ≠ i₂ := by
        refine ⟨σ i₁, hi₁, fun h => hi₁ (σ.injective h)⟩
      have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin m, (1 + H) (σ i) i‖ =
          ‖∏ i : Fin m, (1 + H) (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hsign, norm_prod]
      have hprod_le : ∏ i : Fin m, ‖(1 + H) (σ i) i‖ ≤
          ‖H (σ i₁) i₁‖ * ‖H (σ i₂) i₂‖ * (B + 1) ^ (m - 2) := by
        have hmem1 : i₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₁
        have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi₂_ne, Finset.mem_univ i₂⟩
        rw [← Finset.mul_prod_erase Finset.univ _ hmem1,
          ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hmem2]
        have h1 : ‖(1 + H) (σ i₁) i₁‖ = ‖H (σ i₁) i₁‖ := by simp [Matrix.add_apply, hi₁]
        have h2 : ‖(1 + H) (σ i₂) i₂‖ = ‖H (σ i₂) i₂‖ := by simp [Matrix.add_apply, hi₂]
        rw [h1, h2, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcard : ((Finset.univ.erase i₁).erase i₂).card = m - 2 := by
          rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, Finset.card_fin]
          omega
        calc ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ‖(1 + H) (σ i) i‖
            ≤ ∏ _i ∈ (Finset.univ.erase i₁).erase i₂, (B + 1) := by
              have haux : ∀ s : Finset (Fin m), ∏ i ∈ s, ‖(1 + H) (σ i) i‖ ≤ ∏ _i ∈ s, (B + 1) := by
                intro s; classical
                induction s using Finset.induction_on with
                | empty => simp
                | insert a u ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul (h1H_le (σ a) a) ih
                    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
              exact haux _
          _ = (B + 1) ^ (m - 2) := by rw [Finset.prod_const, hcard]
      refine hprod_le.trans ?_
      have hsq : ‖H (σ i₁) i₁‖ * ‖H (σ i₂) i₂‖ ≤ B ^ 2 / t ^ 2 := by
        calc ‖H (σ i₁) i₁‖ * ‖H (σ i₂) i₂‖
            ≤ (B / t) * (B / t) := mul_le_mul (hH_le _ _) (hH_le _ _) (norm_nonneg _) (by positivity)
          _ = B ^ 2 / t ^ 2 := by ring
      have hcard_ge : 2 ≤ m := by
        have hne12 : i₁ ≠ i₂ := hi₂_ne.symm
        have := Finset.card_le_univ ({i₁, i₂} : Finset (Fin m))
        rw [Finset.card_pair hne12, Fintype.card_fin] at this
        exact this
      calc ‖H (σ i₁) i₁‖ * ‖H (σ i₂) i₂‖ * (B + 1) ^ (m - 2)
          ≤ (B ^ 2 / t ^ 2) * (B + 1) ^ (m - 2) := by gcongr
        _ ≤ ((B + 1) ^ 2 / t ^ 2) * (B + 1) ^ (m - 2) := by gcongr; linarith
        _ = (B + 1) ^ m / t ^ 2 := by
            rw [div_mul_eq_mul_div, ← pow_add, Nat.add_sub_cancel' hcard_ge]
    -- Bound the diagonal product `∏_i (1 + H_ii) - (1 + ∑_i H_ii)`.
    have hdiag_bd : ∀ s : Finset (Fin m),
        ‖(∏ i ∈ s, (1 + H i i)) - (1 + ∑ i ∈ s, H i i)‖ ≤
          ((2 : ℝ) ^ s.card) * (B + 1) ^ s.card / t ^ 2 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp; positivity
      | insert a r ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have halg : (1 + H a a) * (∏ i ∈ r, (1 + H i i)) - (1 + (H a a + ∑ i ∈ r, H i i)) =
            (1 + H a a) * ((∏ i ∈ r, (1 + H i i)) - (1 + ∑ i ∈ r, H i i)) +
              H a a * (∑ i ∈ r, H i i) := by ring
        rw [halg]
        have hsum_bd : ‖∑ i ∈ r, H i i‖ ≤ (r.card : ℝ) * (B / t) := by
          calc ‖∑ i ∈ r, H i i‖
              ≤ ∑ i ∈ r, ‖H i i‖ := norm_sum_le _ _
            _ ≤ ∑ _i ∈ r, B / t := Finset.sum_le_sum fun i _ => hH_le i i
            _ = (r.card : ℝ) * (B / t) := by simp
        have hterm1 : ‖(1 + H a a) * ((∏ i ∈ r, (1 + H i i)) - (1 + ∑ i ∈ r, H i i))‖ ≤
            (2 : ℝ) ^ r.card * (B + 1) ^ (r.card + 1) / t ^ 2 := by
          rw [norm_mul]
          calc ‖1 + H a a‖ * ‖(∏ i ∈ r, (1 + H i i)) - (1 + ∑ i ∈ r, H i i)‖
              ≤ (B + 1) * ((2 : ℝ) ^ r.card * (B + 1) ^ r.card / t ^ 2) :=
                mul_le_mul (by simpa [Matrix.add_apply] using h1H_le a a) ih
                  (norm_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ r.card * (B + 1) ^ (r.card + 1) / t ^ 2 := by rw [pow_succ]; ring
        have hterm2 : ‖H a a * ∑ i ∈ r, H i i‖ ≤
            (2 : ℝ) ^ r.card * (B + 1) ^ (r.card + 1) / t ^ 2 := by
          by_cases h0 : r.card = 0
          · have hr_empty : r = ∅ := Finset.card_eq_zero.mp h0
            simp [hr_empty]; positivity
          · rw [norm_mul]
            have hr_le : (r.card : ℝ) ≤ (2 : ℝ) ^ r.card := by
              have := Nat.lt_two_pow_self (n := r.card)
              exact_mod_cast this.le
            have h2_le : 2 ≤ r.card + 1 := by omega
            have hB_pow : B ^ 2 ≤ (B + 1) ^ (r.card + 1) :=
              (by gcongr; linarith : B ^ 2 ≤ (B + 1) ^ 2).trans
                (pow_le_pow_right₀ (by linarith) h2_le)
            calc ‖H a a‖ * ‖∑ i ∈ r, H i i‖
                ≤ (B / t) * ((r.card : ℝ) * (B / t)) :=
                  mul_le_mul (hH_le a a) hsum_bd (norm_nonneg _) (by positivity)
              _ = (r.card : ℝ) * B ^ 2 / t ^ 2 := by ring
              _ ≤ (2 : ℝ) ^ r.card * (B + 1) ^ (r.card + 1) / t ^ 2 := by gcongr
        calc ‖(1 + H a a) * ((∏ i ∈ r, (1 + H i i)) - (1 + ∑ i ∈ r, H i i)) +
              H a a * ∑ i ∈ r, H i i‖
            ≤ (2 : ℝ) ^ r.card * (B + 1) ^ (r.card + 1) / t ^ 2 +
              (2 : ℝ) ^ r.card * (B + 1) ^ (r.card + 1) / t ^ 2 :=
              (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
          _ = (2 : ℝ) ^ (r.card + 1) * (B + 1) ^ (r.card + 1) / t ^ 2 := by rw [pow_succ]; ring
    have hdiag := hdiag_bd Finset.univ
    rw [Finset.card_fin] at hdiag
    have h1_term : Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) •
        ∏ i : Fin m, (1 + H) ((1 : Equiv.Perm (Fin m)) i) i = ∏ i : Fin m, (1 + H i i) := by
      simp [Matrix.add_apply, Matrix.one_apply]
    rw [h1_term]
    have hrew : (∏ i : Fin m, (1 + H i i)) +
        (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          Equiv.Perm.sign σ • ∏ i : Fin m, (1 + H) (σ i) i) - (1 + Matrix.trace H) =
        ((∏ i : Fin m, (1 + H i i)) - (1 + ∑ i : Fin m, H i i)) +
        (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          Equiv.Perm.sign σ • ∏ i : Fin m, (1 + H) (σ i) i) := by
      simp [Matrix.trace, Matrix.diag]; ring
    rw [hrew]
    have hoff : ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          Equiv.Perm.sign σ • ∏ i : Fin m, (1 + H) (σ i) i‖ ≤
        (m.factorial : ℝ) * (B + 1) ^ m / t ^ 2 := by
      calc ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
            Equiv.Perm.sign σ • ∏ i : Fin m, (1 + H) (σ i) i‖
          ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
              ‖Equiv.Perm.sign σ • ∏ i : Fin m, (1 + H) (σ i) i‖ := norm_sum_le _ _
        _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)), (B + 1) ^ m / t ^ 2 :=
            Finset.sum_le_sum hperm_bd
        _ ≤ (m.factorial : ℝ) * ((B + 1) ^ m / t ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (Finset.univ.erase (1 : Equiv.Perm (Fin m))).card ≤ Fintype.card (Equiv.Perm (Fin m)) :=
              Finset.card_le_univ _
            rw [Fintype.card_perm, Fintype.card_fin] at this
            exact_mod_cast this
        _ = (m.factorial : ℝ) * (B + 1) ^ m / t ^ 2 := by ring
    exact (norm_add_le _ _).trans ((add_le_add hdiag hoff).trans_eq (by ring))
  -- Combine `hdet_exp` with `hA_err` and the trace identity `tr(∫ U) = I(U)`.
  refine ⟨((m.factorial : ℝ) + (2 : ℝ) ^ m) * (B + 1) ^ m + (m : ℝ) * (P.a * K0 * C0),
    by positivity [P.a_pos, P.M_pos], fun k him hk1 => ?_⟩
  have hk : k ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hle : -P.a ≤ P.a := by linarith [P.a_pos]
  let H : Mat m := rightCoeffA P k - 1
  let H0 : Mat m := -(2 * Complex.I * k)⁻¹ • Matrix.of (fun r c => ∫ y in (-P.a)..P.a, P.U y r c)
  have hH_bd : maxEntryNorm H ≤ B / ‖k‖ := by
    have herr := hA_err k him hk1
    have hH0_bd : maxEntryNorm H0 ≤ P.a * P.M / ‖k‖ := by
      rw [maxEntryNorm_le_iff _ (by positivity [P.a_pos, P.M_pos])]
      intro r c
      simp only [H0, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        norm_mul, norm_neg, norm_inv, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hI_bd : ‖∫ y in (-P.a)..P.a, P.U y r c‖ ≤ 2 * P.a * P.M := by
        refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        calc ∫ y in (-P.a)..P.a, ‖P.U y r c‖
            ≤ ∫ _y in (-P.a)..P.a, P.M :=
              intervalIntegral.integral_mono_on hle (P.entry_integrable r c).intervalIntegrable.norm
                intervalIntegrable_const fun y _ => P.entry_norm_le y r c
          _ = 2 * P.a * P.M := by
              simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]; ring
      calc (2 * ‖k‖)⁻¹ * ‖∫ y in (-P.a)..P.a, P.U y r c‖
          ≤ (2 * ‖k‖)⁻¹ * (2 * P.a * P.M) := by gcongr
        _ = P.a * P.M / ‖k‖ := by field_simp [show ‖k‖ ≠ 0 by linarith]
    rw [maxEntryNorm_le_iff _ (by positivity)]
    intro r c
    have hsplit : H r c = (H - H0) r c + H0 r c := by simp [Matrix.sub_apply]
    have hHH0 : H - H0 = rightCoeffA P k -
        ((1 : Mat m) - (2 * Complex.I * k)⁻¹ • Matrix.of (fun r c => ∫ y in (-P.a)..P.a, P.U y r c)) := by
      ext i j; simp [H, H0, Matrix.sub_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hK0_nn : 0 ≤ P.a * K0 * C0 := by have := P.a_pos; have := P.M_pos; positivity
    refine (norm_add_le _ _).trans ?_
    calc ‖(H - H0) r c‖ + ‖H0 r c‖
        ≤ P.a * K0 * C0 / ‖k‖ ^ 2 + P.a * P.M / ‖k‖ :=
          add_le_add (by rw [hHH0]; exact (norm_entry_le_maxEntryNorm _ r c).trans herr)
            ((norm_entry_le_maxEntryNorm _ r c).trans hH0_bd)
      _ ≤ P.a * K0 * C0 / ‖k‖ + P.a * P.M / ‖k‖ := by
          gcongr
          nlinarith [hk1]
      _ = B / ‖k‖ := by dsimp [B]; ring
  have htr_H0 : Matrix.trace H0 = -(P.traceIntegral / (2 * Complex.I * k)) := by
    have htr_int : P.traceIntegral = ∑ i : Fin m, ∫ y in (-P.a)..P.a, P.U y i i := by
      unfold MatrixPotential.traceIntegral
      have hsupp : ∫ y : ℝ, Matrix.trace (P.U y) = ∫ y in (-P.a)..P.a, Matrix.trace (P.U y) := by
        rw [intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy
        have hgt : P.a < |y| := by
          by_contra hle'; push Not at hle'
          exact hy (abs_le.mp hle')
        simp [P.support y hgt]
      rw [hsupp]
      simp only [Matrix.trace, Matrix.diag]
      have hsum_tr : ∀ s : Finset (Fin m),
          ∫ y in (-P.a)..P.a, ∑ i ∈ s, P.U y i i = ∑ i ∈ s, ∫ y in (-P.a)..P.a, P.U y i i := by
        have hi_tr : ∀ s : Finset (Fin m), IntervalIntegrable (fun y => ∑ i ∈ s, P.U y i i) volume (-P.a) P.a := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert b u hb ih_u =>
            simp_rw [Finset.sum_insert hb]
            exact (P.entry_integrable b b).intervalIntegrable.add ih_u
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a r ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add (P.entry_integrable a a).intervalIntegrable (hi_tr r), ih]
      exact hsum_tr Finset.univ
    simp only [H0, Matrix.trace, Matrix.diag, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, ← htr_int]
    ring
  have htr_diff : ‖Matrix.trace H - Matrix.trace H0‖ ≤ (m : ℝ) * (P.a * K0 * C0) / ‖k‖ ^ 2 := by
    have hHH0 : H - H0 = rightCoeffA P k -
        ((1 : Mat m) - (2 * Complex.I * k)⁻¹ • Matrix.of (fun r c => ∫ y in (-P.a)..P.a, P.U y r c)) := by
      ext i j; simp [H, H0, Matrix.sub_apply, smul_eq_mul]; ring
    have hsub_tr : Matrix.trace H - Matrix.trace H0 = Matrix.trace (H - H0) := by
      simp [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib]
    rw [hsub_tr, hHH0]
    simp only [Matrix.trace, Matrix.diag]
    calc ‖∑ i : Fin m, (rightCoeffA P k -
          ((1 : Mat m) - (2 * Complex.I * k)⁻¹ •
            Matrix.of (fun r c => ∫ y in (-P.a)..P.a, P.U y r c))) i i‖
        ≤ ∑ i : Fin m, ‖(rightCoeffA P k -
          ((1 : Mat m) - (2 * Complex.I * k)⁻¹ •
            Matrix.of (fun r c => ∫ y in (-P.a)..P.a, P.U y r c))) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, P.a * K0 * C0 / ‖k‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => (norm_entry_le_maxEntryNorm _ i i).trans (hA_err k him hk1)
      _ = (m : ℝ) * (P.a * K0 * C0) / ‖k‖ ^ 2 := by simp; ring
  have hA_eq : rightCoeffA P k = 1 + H := by simp [H]
  rw [hA_eq]
  have hsplit : (1 + H).det - (1 - P.traceIntegral / (2 * Complex.I * k)) =
      ((1 + H).det - (1 + Matrix.trace H)) + (Matrix.trace H - Matrix.trace H0) := by
    rw [htr_H0]; ring
  rw [hsplit]
  have h1 := hdet_exp H ‖k‖ hk1 hH_bd
  refine (norm_add_le _ _).trans ?_
  calc ‖(1 + H).det - (1 + Matrix.trace H)‖ + ‖Matrix.trace H - Matrix.trace H0‖
      ≤ ((m.factorial : ℝ) + (2 : ℝ) ^ m) * (B + 1) ^ m / ‖k‖ ^ 2 +
          (m : ℝ) * (P.a * K0 * C0) / ‖k‖ ^ 2 := add_le_add h1 htr_diff
    _ = (((m.factorial : ℝ) + (2 : ℝ) ^ m) * (B + 1) ^ m + (m : ℝ) * (P.a * K0 * C0)) / ‖k‖ ^ 2 := by ring

end NeumannHalfOrder
