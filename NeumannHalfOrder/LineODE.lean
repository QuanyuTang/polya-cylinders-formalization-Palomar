module

public import Mathlib
public import NeumannHalfOrder.LinePotential

/-!
# Normalized integral solution of `-u'' + U u = k² u` (Lemma `lem:ode`)

This module formalizes Definition `def:integral` and Lemma `lem:ode` using the direct
pair Picard iteration `(A_j, B_j)` on `Mat m × Mat m`:
* `A_0(x, k) = I_m`, `B_0(x, k) = -i k I_m`,
* `A_{j+1}(x, k) = ∫_{-a}^x B_j(t, k) dt`,
* `B_{j+1}(x, k) = ∫_{-a}^x (U(t) - k² I_m) A_j(t, k) dt`.

Then `M_-(x, k) = e^{i k a} ∑_j A_j(x, k)` and `M_-'(x, k) = e^{i k a} ∑_j B_j(x, k)` give
the unique integral matrix solution equal to `e^{-ikx} I_m` for `x ≤ -a`, jointly continuous
in `(x, k)` and entire in `k` for each fixed `x`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Matrix BigOperators Complex Topology

namespace NeumannHalfOrder

variable {m : ℕ} (P : MatrixPotential m)

/-- A `C¹` matrix solution of the integral equation `-u'' + U u = k² u` (Definition `def:integral`). -/
structure IsIntegralMatSol (k : ℂ) (M M' : ℝ → Mat m) : Prop where
  deriv_eq : ∀ x i j, HasDerivAt (fun t => M t i j) (M' x i j) x
  cont_deriv : ∀ i j, Continuous (fun t => M' t i j)
  integral_eq : ∀ x z i j,
    M' x i j - M' z i j = ∫ t in z..x, ((P.U t - k ^ 2 • (1 : Mat m)) * M t) i j

/-- A `C¹` vector solution of the integral equation `-u'' + U u = k² u` (Definition `def:integral`). -/
structure IsIntegralVecSol (k : ℂ) (u u' : ℝ → Vec m) : Prop where
  deriv_eq : ∀ x, HasDerivAt u (u' x) x
  cont_deriv : Continuous u'
  integral_eq : ∀ x z i,
    u' x i - u' z i = ∫ t in z..x, (Matrix.toEuclideanLin (P.U t - k ^ 2 • (1 : Mat m)) (u t)) i

/-- `ℒ_κ`: vector solutions at `k = iκ` that lie in `L²(ℝ; ℂ^m)` (Definition `def:integral`). -/
def inBoundSpace (κ : ℝ) (u : ℝ → Vec m) : Prop :=
  ∃ u', IsIntegralVecSol P (Complex.I * (κ : ℂ)) u u' ∧ MemLp u 2 volume

/-- Entrywise sup norm on complex `m × m` matrices. -/
noncomputable def maxEntryNorm (A : Mat m) : ℝ :=
  if h : (Finset.univ : Finset (Fin m × Fin m)).Nonempty then
    (Finset.univ : Finset (Fin m × Fin m)).sup' h (fun ij => ‖A ij.1 ij.2‖)
  else 0

lemma norm_entry_le_maxEntryNorm (A : Mat m) (i j : Fin m) :
    ‖A i j‖ ≤ maxEntryNorm A := by
  unfold maxEntryNorm
  have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun ij : Fin m × Fin m => ‖A ij.1 ij.2‖) (Finset.mem_univ (i, j))

lemma maxEntryNorm_nonneg (A : Mat m) : 0 ≤ maxEntryNorm A := by
  unfold maxEntryNorm
  split_ifs with h
  · rcases h with ⟨⟨i, j⟩, hij⟩
    exact (norm_nonneg (A i j)).trans
      (Finset.le_sup' (fun ij : Fin m × Fin m => ‖A ij.1 ij.2‖) hij)
  · rfl

lemma maxEntryNorm_le_iff (A : Mat m) {C : ℝ} (hC : 0 ≤ C) :
    maxEntryNorm A ≤ C ↔ ∀ i j, ‖A i j‖ ≤ C := by
  unfold maxEntryNorm
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun H i j => H (i, j) (Finset.mem_univ _), fun H ⟨i, j⟩ _ => H i j⟩
  · exact ⟨fun _ i j => absurd ⟨(i, j), Finset.mem_univ _⟩ h, fun _ => hC⟩

lemma maxEntryNorm_mul_le (A B : Mat m) :
    maxEntryNorm (A * B) ≤ (m : ℝ) * maxEntryNorm A * maxEntryNorm B := by
  have hC : 0 ≤ (m : ℝ) * maxEntryNorm A * maxEntryNorm B :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (maxEntryNorm_nonneg A)) (maxEntryNorm_nonneg B)
  rw [maxEntryNorm_le_iff _ hC]
  intro i j
  rw [Matrix.mul_apply]
  calc ‖∑ k : Fin m, A i k * B k j‖
      ≤ ∑ k : Fin m, ‖A i k‖ * ‖B k j‖ := by
        simpa [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin m)) (fun k => A i k * B k j)
    _ ≤ ∑ _k : Fin m, maxEntryNorm A * maxEntryNorm B :=
        Finset.sum_le_sum fun k _ => mul_le_mul (norm_entry_le_maxEntryNorm A i k)
          (norm_entry_le_maxEntryNorm B k j) (norm_nonneg _) (maxEntryNorm_nonneg A)
    _ = (m : ℝ) * maxEntryNorm A * maxEntryNorm B := by simp [mul_assoc]

lemma maxEntryNorm_pot_le {k : ℂ} {R : ℝ} (hR : ‖k‖ ≤ R) (x : ℝ) :
    maxEntryNorm (P.U x - k ^ 2 • (1 : Mat m)) ≤ P.M + R ^ 2 := by
  rw [maxEntryNorm_le_iff _ (by positivity [P.M_pos])]
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h1 : ‖P.U x i j‖ ≤ P.M := P.entry_norm_le x i j
  have h2 : ‖k ^ 2 * (if i = j then (1 : ℂ) else 0)‖ ≤ R ^ 2 := by
    split_ifs
    · rw [mul_one, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg k) hR 2
    · simp; positivity
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Helper: `|∫_z^x |t - z|^j dt| = |x - z|^{j+1} / (j + 1)` for all `x, z ∈ ℝ` and `j ∈ ℕ`. -/
lemma abs_intervalIntegral_abs_sub_pow (z x : ℝ) (j : ℕ) :
    |∫ t in z..x, |t - z| ^ j| = |x - z| ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
  have hpos_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases hzx : z ≤ x
  · have hcongr : ∫ t in z..x, |t - z| ^ j = ∫ t in z..x, (t - z) ^ j :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hzx] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hd : ∀ t : ℝ, HasDerivAt (fun s => (s - z) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        ((t - z) ^ j) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s - z) 1 t := (hasDerivAt_id t).sub_const z
      have hp : HasDerivAt (fun s : ℝ => (s - z) ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * (t - z) ^ j * 1) t :=
        hlin.pow (j + 1)
      have hdiv := hp.div_const ((j + 1 : ℕ) : ℝ)
      convert hdiv using 1; field_simp [hpos_ne]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((continuous_id.sub continuous_const).pow j).intervalIntegrable z x)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero j), zero_div, sub_zero]
    rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hzx) _) (by positivity)),
      abs_of_nonneg (sub_nonneg.mpr hzx)]
  · have hxz : x ≤ z := le_of_not_ge hzx
    have hcongr : ∫ t in z..x, |t - z| ^ j = -∫ t in x..z, (z - t) ^ j := by
      rw [intervalIntegral.integral_symm x z]; congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hxz] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    have hd : ∀ t : ℝ, HasDerivAt (fun s => -(z - s) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        ((z - t) ^ j) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => z - s) (-1) t := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id t).neg.const_add z)
      have hp : HasDerivAt (fun s : ℝ => -(z - s) ^ (j + 1))
          (-(((j + 1 : ℕ) : ℝ) * (z - t) ^ j * (-1))) t := (hlin.pow (j + 1)).neg
      have hdiv := hp.div_const ((j + 1 : ℕ) : ℝ)
      convert hdiv using 1; field_simp [hpos_ne]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((continuous_const.sub continuous_id).pow j).intervalIntegrable x z)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero j), neg_zero, zero_div, zero_sub, neg_neg]
    rw [abs_div, abs_neg, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hxz) _),
      abs_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)),
      abs_of_nonpos (sub_nonpos.mpr hxz), neg_sub]

/-- Helper: norm bound on an interval integral from a pointwise bound on `uIcc z x`. -/
lemma norm_intervalIntegral_le_abs_sub_pow {f : ℝ → ℂ} {z x C : ℝ} {j : ℕ}
    (hC : 0 ≤ C) (hf : IntervalIntegrable f volume z x)
    (hbd : ∀ t ∈ Set.uIcc z x, ‖f t‖ ≤ C * |t - z| ^ j / (j.factorial : ℝ)) :
    ‖∫ t in z..x, f t‖ ≤ C * |x - z| ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hrhs_int : IntervalIntegrable (fun t => C * |t - z| ^ j / (j.factorial : ℝ)) volume z x :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).abs.pow j)).div_const _).intervalIntegrable z x
  have hstep : ‖∫ t in z..x, f t‖ ≤ |∫ t in z..x, C * |t - z| ^ j / (j.factorial : ℝ)| := by
    by_cases hzx : z ≤ x
    · calc ‖∫ t in z..x, f t‖
          ≤ ∫ t in z..x, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hzx
        _ ≤ ∫ t in z..x, C * |t - z| ^ j / (j.factorial : ℝ) :=
            intervalIntegral.integral_mono_on hzx hf.norm hrhs_int fun t ht =>
              hbd t (by rwa [Set.uIcc_of_le hzx])
        _ ≤ |∫ t in z..x, C * |t - z| ^ j / (j.factorial : ℝ)| := le_abs_self _
    · have hxz : x ≤ z := le_of_not_ge hzx
      rw [intervalIntegral.integral_symm x z, norm_neg,
        intervalIntegral.integral_symm x z, abs_neg]
      calc ‖∫ t in x..z, f t‖
          ≤ ∫ t in x..z, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hxz
        _ ≤ ∫ t in x..z, C * |t - z| ^ j / (j.factorial : ℝ) :=
            intervalIntegral.integral_mono_on hxz hf.symm.norm hrhs_int.symm fun t ht =>
              hbd t (by rwa [Set.uIcc_of_ge hxz])
        _ ≤ |∫ t in x..z, C * |t - z| ^ j / (j.factorial : ℝ)| := le_abs_self _
  refine hstep.trans_eq ?_
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    abs_div, abs_mul, abs_of_nonneg hC,
    abs_intervalIntegral_abs_sub_pow z x j,
    show |(j.factorial : ℝ)| = (j.factorial : ℝ) from abs_of_pos (Nat.cast_pos.mpr j.factorial_pos),
    hfac]
  ring

/-- Pair Picard iteration `(A_j, B_j)` centered at `-P.a` (Lemma `lem:ode`). -/
noncomputable def picardPair (k : ℂ) : ℕ → ℝ → Mat m × Mat m
  | 0, _ => (1, -(Complex.I * k) • (1 : Mat m))
  | j + 1, x =>
    (Matrix.of fun r c => ∫ t in (-P.a)..x, (picardPair k j t).2 r c,
     Matrix.of fun r c => ∫ t in (-P.a)..x, ((P.U t - k ^ 2 • (1 : Mat m)) * (picardPair k j t).1) r c)

/-- Uniform constant `C_R = max 1 (max R (m * (M + R²)))` for `‖k‖ ≤ R`. -/
noncomputable def picardConst (R : ℝ) : ℝ :=
  max 1 (max R ((m : ℝ) * (P.M + R ^ 2)))

lemma picardConst_ge_one (R : ℝ) : 1 ≤ picardConst P R := le_max_left _ _
lemma picardConst_ge_R (R : ℝ) : R ≤ picardConst P R := (le_max_left _ _).trans (le_max_right _ _)
lemma picardConst_ge_pot (R : ℝ) : (m : ℝ) * (P.M + R ^ 2) ≤ picardConst P R :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Helper: entrywise integrability of `picardPair` (proved jointly with continuity in `x`). -/
lemma continuous_picardPair (k : ℂ) (j : ℕ) :
    (∀ r c, Continuous (fun x => (picardPair P k j x).1 r c)) ∧
    (∀ r c, Continuous (fun x => (picardPair P k j x).2 r c)) := by
  induction j with
  | zero =>
    exact ⟨fun _ _ => continuous_const, fun _ _ => continuous_const⟩
  | succ j ih =>
    constructor
    · intro r c
      have hprim : Continuous (fun x => ∫ t in (-P.a)..x, (picardPair P k j t).2 r c) :=
        intervalIntegral.continuous_primitive (fun a b => (ih.2 r c).intervalIntegrable a b) (-P.a)
      simpa [picardPair] using hprim
    · intro r c
      have hint_all : ∀ a b : ℝ,
          IntervalIntegrable (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * (picardPair P k j t).1) r c) volume a b := by
        intro a b
        simp only [Matrix.mul_apply]
        have hterm : ∀ s : Fin m, IntervalIntegrable
            (fun t => (P.U t r s - k ^ 2 * (1 : Mat m) r s) * (picardPair P k j t).1 s c) volume a b := by
          intro s
          have h1 : IntervalIntegrable (fun t => P.U t r s - k ^ 2 * (1 : Mat m) r s) volume a b :=
            (P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const
          exact (h1.continuousOn_mul (ih.1 s c).continuousOn).congr fun t _ => mul_comm _ _
        exact (IntervalIntegrable.sum Finset.univ fun s _ => hterm s).congr fun t _ => by simp
      have hprim := intervalIntegral.continuous_primitive hint_all (-P.a)
      simpa [picardPair] using hprim

/-- Uniform bound on Picard iterates (Lemma `lem:ode`):
`maxEntryNorm A_j(x, k), maxEntryNorm B_j(x, k) ≤ C_R^{j+1} |x + a|^j / j!`. -/
lemma picardPair_bound {k : ℂ} {R : ℝ} (hR : ‖k‖ ≤ R) (j : ℕ) (x : ℝ) :
    maxEntryNorm (picardPair P k j x).1 ≤
        (picardConst P R) ^ (j + 1) * |x + P.a| ^ j / (j.factorial : ℝ) ∧
    maxEntryNorm (picardPair P k j x).2 ≤
        (picardConst P R) ^ (j + 1) * |x + P.a| ^ j / (j.factorial : ℝ) := by
  set C := picardConst P R
  have hC1 : 1 ≤ C := picardConst_ge_one P R
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  induction j generalizing x with
  | zero =>
    simp only [picardPair, zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    constructor
    · rw [maxEntryNorm_le_iff _ hC0]; intro r c
      simp only [Matrix.one_apply]; split_ifs
      · simpa using hC1
      · simpa using hC0
    · rw [maxEntryNorm_le_iff _ hC0]; intro r c
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · rw [mul_one, norm_neg, norm_mul, Complex.norm_I, one_mul]
        exact hR.trans (picardConst_ge_R P R)
      · simpa using hC0
  | succ j ih =>
    have hcont := continuous_picardPair P k j
    have hrhs_nn : 0 ≤ C ^ (j + 2) * |x + P.a| ^ (j + 1) / ((j + 1).factorial : ℝ) := by positivity
    constructor
    · rw [maxEntryNorm_le_iff _ hrhs_nn]; intro r c
      have h := norm_intervalIntegral_le_abs_sub_pow (z := -P.a) (x := x) (j := j)
        (C := C ^ (j + 2)) (by positivity)
        ((hcont.2 r c).intervalIntegrable (-P.a) x)
        (fun t _ => by
          have h1 := (norm_entry_le_maxEntryNorm (picardPair P k j t).2 r c).trans (ih t).2
          have h2 : C ^ (j + 1) * |t + P.a| ^ j / (j.factorial : ℝ) ≤
              C ^ (j + 2) * |t + P.a| ^ j / (j.factorial : ℝ) := by
            have : C ^ (j + 1) ≤ C ^ (j + 2) := pow_le_pow_right₀ hC1 (Nat.le_succ _)
            gcongr
          simpa [sub_neg_eq_add] using h1.trans h2)
      simpa [picardPair, sub_neg_eq_add] using h
    · rw [maxEntryNorm_le_iff _ hrhs_nn]; intro r c
      have hint : IntervalIntegrable
          (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * (picardPair P k j t).1) r c) volume (-P.a) x := by
        simp only [Matrix.mul_apply]
        have hterm : ∀ s : Fin m, IntervalIntegrable
            (fun t => (P.U t r s - k ^ 2 * (1 : Mat m) r s) * (picardPair P k j t).1 s c) volume (-P.a) x := fun s =>
          (((P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
            (hcont.1 s c).continuousOn).congr fun t _ => mul_comm _ _
        exact (IntervalIntegrable.sum Finset.univ fun s _ => hterm s).congr fun _ _ => by simp
      have h := norm_intervalIntegral_le_abs_sub_pow (z := -P.a) (x := x) (j := j)
        (C := C ^ (j + 2)) (by positivity) hint
        (fun t _ => by
          have hmul := (norm_entry_le_maxEntryNorm _ r c).trans
            (maxEntryNorm_mul_le (P.U t - k ^ 2 • (1 : Mat m)) (picardPair P k j t).1)
          have hpot := maxEntryNorm_pot_le P hR t
          have hA := (ih t).1
          calc ‖((P.U t - k ^ 2 • (1 : Mat m)) * (picardPair P k j t).1) r c‖
              ≤ (m : ℝ) * (P.M + R ^ 2) * (C ^ (j + 1) * |t + P.a| ^ j / (j.factorial : ℝ)) :=
                hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpot (Nat.cast_nonneg m))
                  hA (maxEntryNorm_nonneg _) (by positivity [P.M_pos]))
            _ ≤ C * (C ^ (j + 1) * |t + P.a| ^ j / (j.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right (picardConst_ge_pot P R) (by positivity)
            _ = C ^ (j + 2) * |t - (-P.a)| ^ j / (j.factorial : ℝ) := by
                rw [sub_neg_eq_add]; ring)
      simpa [picardPair, sub_neg_eq_add] using h

/-- Uniqueness for the homogeneous integral equation (Lemma `lem:ode`). -/
theorem IsIntegralMatSol.eq_zero_of_init_zero {k : ℂ} {M M' : ℝ → Mat m}
    (h : IsIntegralMatSol P k M M') {z : ℝ} (hMz : M z = 0) (hM'z : M' z = 0) :
    ∀ x, M x = 0 ∧ M' x = 0 := by
  intro x
  set lo := min z x
  set hi := max z x
  have hM_cont : ∀ i j, Continuous (fun t => M t i j) := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (h.deriv_eq t i j).continuousAt
  set g : ℝ → ℝ := fun t => max (maxEntryNorm (M t)) (maxEntryNorm (M' t))
  have hcont_sup : ∀ (F : ℝ → Mat m), (∀ i j, Continuous fun t => F t i j) →
      Continuous (fun t => maxEntryNorm (F t)) := fun F hF => by
    unfold maxEntryNorm; split_ifs with hne
    · exact Continuous.finset_sup'_apply hne fun ij _ => (hF ij.1 ij.2).norm
    · exact continuous_const
  have hg_cont : Continuous g :=
    (hcont_sup M hM_cont).max (hcont_sup M' h.cont_deriv)
  obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_isMaxOn
    ⟨z, min_le_left z x, le_max_left z x⟩ hg_cont.continuousOn
  set S : ℝ := g t0
  have hS_nn : 0 ≤ S :=
    ((maxEntryNorm_nonneg (M z)).trans (le_max_left _ _)).trans (ht0 ⟨min_le_left _ _, le_max_left _ _⟩)
  set C : ℝ := max 1 ((m : ℝ) * (P.M + ‖k‖ ^ 2))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hiter : ∀ j : ℕ, ∀ t ∈ Set.Icc lo hi, g t ≤ S * (C * |t - z|) ^ j / (j.factorial : ℝ) := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht0 ht
    | succ j ih =>
      intro t ht
      have hsub : ∀ s ∈ Set.uIcc z t, s ∈ Set.Icc lo hi := fun s hs =>
        Set.uIcc_subset_Icc ⟨min_le_left z x, le_max_left z x⟩ ht hs
      have hM_bd : ∀ i c, ‖M t i c‖ ≤ S * (C * |t - z|) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        intro i c
        have hftc : M t i c = ∫ s in z..t, M' s i c := by
          simpa [hMz] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => h.deriv_eq s i c) ((h.cont_deriv i c).intervalIntegrable z t)).symm
        rw [hftc]
        have h := norm_intervalIntegral_le_abs_sub_pow (z := z) (x := t) (j := j)
          (C := S * C ^ (j + 1)) (by positivity) ((h.cont_deriv i c).intervalIntegrable z t)
          (fun s hs => by
            have h1 := (norm_entry_le_maxEntryNorm (M' s) i c).trans
              ((le_max_right _ _).trans (ih s (hsub s hs)))
            calc ‖M' s i c‖
                ≤ S * (C * |s - z|) ^ j / (j.factorial : ℝ) := h1
              _ = S * C ^ j * |s - z| ^ j / (j.factorial : ℝ) := by rw [mul_pow]; ring
              _ ≤ S * C ^ (j + 1) * |s - z| ^ j / (j.factorial : ℝ) := by
                  have : C ^ j ≤ C ^ (j + 1) := pow_le_pow_right₀ hC1 (Nat.le_succ _)
                  gcongr)
        refine h.trans_eq ?_; rw [mul_pow]; ring
      have hM'_bd : ∀ i c, ‖M' t i c‖ ≤ S * (C * |t - z|) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        intro i c
        have heq := h.integral_eq t z i c
        simp only [hM'z, Matrix.zero_apply, sub_zero] at heq
        rw [heq]
        have hint : IntervalIntegrable
            (fun s => ((P.U s - k ^ 2 • (1 : Mat m)) * M s) i c) volume z t := by
          simp only [Matrix.mul_apply]
          have hterm : ∀ q : Fin m, IntervalIntegrable
              (fun s => (P.U s i q - k ^ 2 * (1 : Mat m) i q) * M s q c) volume z t := fun q =>
            (((P.entry_integrable i q).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
              (hM_cont q c).continuousOn).congr fun s _ => mul_comm _ _
          exact (IntervalIntegrable.sum Finset.univ fun q _ => hterm q).congr fun _ _ => by simp
        have h := norm_intervalIntegral_le_abs_sub_pow (z := z) (x := t) (j := j)
          (C := S * C ^ (j + 1)) (by positivity) hint
          (fun s hs => by
            have hmul := (norm_entry_le_maxEntryNorm _ i c).trans
              (maxEntryNorm_mul_le (P.U s - k ^ 2 • (1 : Mat m)) (M s))
            have hpot := maxEntryNorm_pot_le P (k := k) (R := ‖k‖) le_rfl s
            have hMs := (le_max_left _ _).trans (ih s (hsub s hs))
            exact hmul.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hpot (Nat.cast_nonneg m))
              hMs (maxEntryNorm_nonneg _) (by positivity [P.M_pos])).trans
              ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq
                (by rw [mul_pow]; ring))))
        refine h.trans_eq ?_; rw [mul_pow]; ring
      exact max_le ((maxEntryNorm_le_iff _ (by positivity)).mpr hM_bd)
        ((maxEntryNorm_le_iff _ (by positivity)).mpr hM'_bd)
  have htend : Tendsto (fun j : ℕ => S * (C * |x - z|) ^ j / (j.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (C * |x - z|)).tendsto_atTop_zero.const_mul S
  have hgx0 : g x ≤ 0 := ge_of_tendsto' htend fun j => hiter j x ⟨min_le_right _ _, le_max_right _ _⟩
  have hgx_eq : g x = 0 := le_antisymm hgx0 ((maxEntryNorm_nonneg (M x)).trans (le_max_left _ _))
  exact ⟨by ext i j; exact norm_eq_zero.mp (le_antisymm
      ((norm_entry_le_maxEntryNorm (M x) i j).trans ((le_max_left _ _).trans hgx_eq.le)) (norm_nonneg _)),
    by ext i j; exact norm_eq_zero.mp (le_antisymm
      ((norm_entry_le_maxEntryNorm (M' x) i j).trans ((le_max_right _ _).trans hgx_eq.le)) (norm_nonneg _))⟩

/-! ### Polynomial structure in `k` and convergence of the Picard series -/

private lemma continuous_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum' {ι α : Type*} (l : Filter α) (s : Finset ι)
    (f : ι → α → ℂ) (g : ι → ℂ) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum' {ι : Type*} (a b : ℝ) (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    have h := (hf c (Finset.mem_insert_self c t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hc] using h

private lemma intervalIntegral_sum' {ι : Type*} (a b : ℝ) (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    have h1 := hf c (Finset.mem_insert_self c t)
    have h2 := intervalIntegrable_sum' a b t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hc]
    rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- A function `(x, k) ↦ f x k` is a polynomial in `k` with continuous `x`-coefficients. -/
private def IsContPoly (f : ℝ → ℂ → ℂ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℝ → ℂ),
    (∀ p, Continuous (c p)) ∧ ∀ x k, f x k = ∑ p ∈ Finset.range N, c p x * k ^ p

private lemma isContPoly_const (a : ℂ) : IsContPoly (fun _ _ => a) :=
  ⟨1, fun _ _ => a, fun _ => continuous_const, fun _ _ => by simp⟩

private lemma isContPoly_linear (a : ℂ) : IsContPoly (fun _ k => a * k) :=
  ⟨2, fun p _ => if p = 1 then a else 0, fun _ => continuous_const, fun _ _ => by
    simp⟩

private lemma isContPoly_add {f g : ℝ → ℂ → ℂ} (hf : IsContPoly f) (hg : IsContPoly g) :
    IsContPoly (fun x k => f x k + g x k) := by
  obtain ⟨N₁, c₁, hc₁, h₁⟩ := hf
  obtain ⟨N₂, c₂, hc₂, h₂⟩ := hg
  let N := max N₁ N₂
  let d₁ (p : ℕ) (x : ℝ) : ℂ := if p < N₁ then c₁ p x else 0
  let d₂ (p : ℕ) (x : ℝ) : ℂ := if p < N₂ then c₂ p x else 0
  refine ⟨N, fun p x => d₁ p x + d₂ p x, fun p => ?_, fun x k => ?_⟩
  · have h1 : Continuous (d₁ p) := by by_cases h : p < N₁ <;> simp [d₁, h, hc₁ p, continuous_const]
    have h2 : Continuous (d₂ p) := by by_cases h : p < N₂ <;> simp [d₂, h, hc₂ p, continuous_const]
    exact h1.add h2
  · have hs₁ : ∑ p ∈ Finset.range N, d₁ p x * k ^ p = ∑ p ∈ Finset.range N₁, c₁ p x * k ^ p := by
      have hsub : Finset.range N₁ ⊆ Finset.range N := Finset.range_mono (le_max_left _ _)
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun p hp => by simp [d₁, Finset.mem_range.mp hp]
      · intro p _ hp; simp [d₁, Finset.mem_range.not.mp hp]
    have hs₂ : ∑ p ∈ Finset.range N, d₂ p x * k ^ p = ∑ p ∈ Finset.range N₂, c₂ p x * k ^ p := by
      have hsub : Finset.range N₂ ⊆ Finset.range N := Finset.range_mono (le_max_right _ _)
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun p hp => by simp [d₂, Finset.mem_range.mp hp]
      · intro p _ hp; simp [d₂, Finset.mem_range.not.mp hp]
    dsimp only
    rw [h₁ x k, h₂ x k, ← hs₁, ← hs₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring

private lemma isContPoly_neg {f : ℝ → ℂ → ℂ} (hf : IsContPoly f) :
    IsContPoly (fun x k => -f x k) := by
  obtain ⟨N, c, hc, h⟩ := hf
  exact ⟨N, fun p x => -c p x, fun p => (hc p).neg, fun x k => by
    dsimp only; rw [h x k, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩

private lemma isContPoly_mul_k_sq {f : ℝ → ℂ → ℂ} (hf : IsContPoly f) :
    IsContPoly (fun x k => k ^ 2 * f x k) := by
  obtain ⟨N, c, hc, h⟩ := hf
  refine ⟨N + 2, fun p x => if 2 ≤ p then c (p - 2) x else 0, fun p => ?_, fun x k => ?_⟩
  · by_cases hp : 2 ≤ p <;> simp [hp, hc (p - 2), continuous_const]
  · dsimp only; rw [h x k, Finset.mul_sum]
    have hsplit : ∑ p ∈ Finset.range (N + 2), (if 2 ≤ p then c (p - 2) x else 0) * k ^ p =
        ∑ q ∈ Finset.range N, c q x * k ^ (q + 2) := by
      rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
      have h0 : ∑ p ∈ Finset.range 2, (if 2 ≤ p then c (p - 2) x else 0) * k ^ p = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [show ¬ 2 ≤ p by have := Finset.mem_range.mp hp; omega]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun q _ => by simp [add_comm 2 q]
    rw [hsplit]
    exact Finset.sum_congr rfl fun q _ => by rw [pow_add]; ring

private lemma isContPoly_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ → ℂ}
    (hf : ∀ i ∈ s, IsContPoly (f i)) :
    IsContPoly (fun x k => ∑ i ∈ s, f i x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isContPoly_const 0
  | insert a t ha ih =>
    have h := isContPoly_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h

private lemma isContPoly_intervalIntegral_mul {g : ℝ → ℂ}
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) (z : ℝ)
    {f : ℝ → ℂ → ℂ} (hf : IsContPoly f) :
    IsContPoly (fun x k => ∫ t in z..x, g t * f t k) := by
  obtain ⟨N, c, hc, h⟩ := hf
  have hint_p : ∀ p a b, IntervalIntegrable (fun t => g t * c p t) volume a b := fun p a b =>
    (hg a b).continuousOn_mul (hc p).continuousOn |>.congr fun t _ => mul_comm _ _
  refine ⟨N, fun p x => ∫ t in z..x, g t * c p t,
    fun p => intervalIntegral.continuous_primitive (hint_p p) z,
    fun x k => ?_⟩
  dsimp only
  have heq : (fun t => g t * f t k) = fun t => ∑ p ∈ Finset.range N, (g t * c p t) * k ^ p := by
    ext t; rw [h t k, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [heq, intervalIntegral_sum' z x _ _ fun p _ => (hint_p p z x).mul_const (k ^ p)]
  exact Finset.sum_congr rfl fun p _ => intervalIntegral.integral_mul_const _ _

private lemma isContPoly_continuous_prod {f : ℝ → ℂ → ℂ} (hf : IsContPoly f) :
    Continuous (fun p : ℝ × ℂ => f p.1 p.2) := by
  obtain ⟨N, c, hc, h⟩ := hf
  have heq : (fun p : ℝ × ℂ => f p.1 p.2) = fun p => ∑ q ∈ Finset.range N, c q p.1 * p.2 ^ q := by
    ext ⟨x, k⟩; exact h x k
  rw [heq]
  exact continuous_sum' _ _ fun q _ => ((hc q).comp continuous_fst).mul (continuous_snd.pow q)

private lemma isContPoly_differentiable_k {f : ℝ → ℂ → ℂ} (hf : IsContPoly f) (x : ℝ) :
    Differentiable ℂ (f x) := by
  obtain ⟨N, c, _, h⟩ := hf
  have heq : f x = fun k => ∑ q ∈ Finset.range N, c q x * k ^ q := funext (h x)
  rw [heq]
  exact Differentiable.fun_sum fun q _ => (differentiable_pow q).const_mul (c q x)

private lemma isContPoly_picardPair (j : ℕ) :
    (∀ r c, IsContPoly (fun x k => (picardPair P k j x).1 r c)) ∧
    (∀ r c, IsContPoly (fun x k => (picardPair P k j x).2 r c)) := by
  induction j with
  | zero =>
    constructor
    · intro r c
      simp only [picardPair, Matrix.one_apply]
      exact isContPoly_const _
    · intro r c
      simp only [picardPair, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simpa using isContPoly_linear (-Complex.I)
      · simpa using isContPoly_const 0
  | succ j ih =>
    constructor
    · intro r c
      have h := isContPoly_intervalIntegral_mul (g := fun _ => (1 : ℂ))
        (fun _ _ => intervalIntegrable_const) (-P.a) (ih.2 r c)
      simpa [picardPair] using h
    · intro r c
      have hterm : ∀ s : Fin m, IsContPoly
          (fun t k => (P.U t r s - k ^ 2 * (1 : Mat m) r s) * (picardPair P k j t).1 s c) →
          True := fun _ _ => trivial
      have hsum : IsContPoly (fun x k =>
          ∑ s : Fin m, ∫ t in (-P.a)..x,
            (P.U t r s - k ^ 2 * (1 : Mat m) r s) * (picardPair P k j t).1 s c) := by
        refine isContPoly_sum Finset.univ fun s _ => ?_
        have h1 := isContPoly_intervalIntegral_mul (g := fun t => P.U t r s)
          (fun _ _ => (P.entry_integrable r s).intervalIntegrable) (-P.a) (ih.1 s c)
        have h2 := isContPoly_intervalIntegral_mul (g := fun _ => (1 : Mat m) r s)
          (fun _ _ => intervalIntegrable_const) (-P.a) (isContPoly_mul_k_sq (ih.1 s c))
        have hcomb := isContPoly_add h1 (isContPoly_neg h2)
        have heq : (fun x k =>
            (∫ t in (-P.a)..x, P.U t r s * (picardPair P k j t).1 s c) +
            -(∫ t in (-P.a)..x, (1 : Mat m) r s * (k ^ 2 * (picardPair P k j t).1 s c))) =
            fun x k => ∫ t in (-P.a)..x,
              (P.U t r s - k ^ 2 * (1 : Mat m) r s) * (picardPair P k j t).1 s c := by
          ext x k
          have hi1 : IntervalIntegrable (fun t => P.U t r s * (picardPair P k j t).1 s c) volume (-P.a) x :=
            ((P.entry_integrable r s).intervalIntegrable.continuousOn_mul
              ((continuous_picardPair P k j).1 s c).continuousOn).congr fun _ _ => mul_comm _ _
          have hi2 : IntervalIntegrable (fun t => (1 : Mat m) r s * (k ^ 2 * (picardPair P k j t).1 s c)) volume (-P.a) x :=
            (continuous_const.mul (continuous_const.mul ((continuous_picardPair P k j).1 s c))).intervalIntegrable _ _
          rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub hi1 hi2]
          exact intervalIntegral.integral_congr fun t _ => by ring
        rwa [heq] at hcomb
      have heq : (fun x k => (picardPair P k (j + 1) x).2 r c) = fun x k =>
          ∑ s : Fin m, ∫ t in (-P.a)..x,
            (P.U t r s - k ^ 2 * (1 : Mat m) r s) * (picardPair P k j t).1 s c := by
        ext x k
        simp only [picardPair, Matrix.of_apply, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        exact intervalIntegral_sum' (-P.a) x _ _ fun s _ =>
          ((((P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
            ((continuous_picardPair P k j).1 s c).continuousOn).congr fun _ _ => mul_comm _ _)
      rwa [heq]

/-- The unnormalized Picard sum `∑_j A_j(x, k)` and `∑_j B_j(x, k)`. -/
noncomputable def solSumA (k : ℂ) (x : ℝ) : Mat m :=
  Matrix.of fun r c => ∑' j : ℕ, (picardPair P k j x).1 r c

noncomputable def solSumB (k : ℂ) (x : ℝ) : Mat m :=
  Matrix.of fun r c => ∑' j : ℕ, (picardPair P k j x).2 r c

/-- The normalized left solution `M_-(x, k) = e^{i k a} ∑_j A_j(x, k)` (Lemma `lem:ode`). -/
noncomputable def solM (k : ℂ) (x : ℝ) : Mat m :=
  Complex.exp (Complex.I * k * P.a) • solSumA P k x

/-- The derivative `M_-'(x, k) = e^{i k a} ∑_j B_j(x, k)` (Lemma `lem:ode`). -/
noncomputable def solM' (k : ℂ) (x : ℝ) : Mat m :=
  Complex.exp (Complex.I * k * P.a) • solSumB P k x

lemma summable_picardPair_bound (R L : ℝ) :
    Summable (fun j : ℕ => (picardConst P R) ^ (j + 1) * L ^ j / (j.factorial : ℝ)) := by
  have h := (Real.summable_pow_div_factorial (picardConst P R * L)).mul_left (picardConst P R)
  refine h.congr fun j => ?_
  rw [mul_pow]; ring

lemma tendstoUniformlyOn_picardPair_A (R L : ℝ) (_hL : 0 ≤ L) (r c : Fin m) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℂ) => ∑ j ∈ Finset.range N, (picardPair P p.2 j p.1).1 r c)
      (fun p : ℝ × ℂ => solSumA P p.2 p.1 r c)
      atTop
      (Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R) := by
  have hbound : ∀ (j : ℕ) (p : ℝ × ℂ),
      p ∈ Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R →
      ‖(picardPair P p.2 j p.1).1 r c‖ ≤
        (picardConst P R) ^ (j + 1) * L ^ j / (j.factorial : ℝ) := by
    intro j ⟨x, k⟩ ⟨hx, hk⟩
    have hR : ‖k‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
    have hxL : |x + P.a| ≤ L := by
      simpa [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add] using hx
    refine (norm_entry_le_maxEntryNorm _ r c).trans ((picardPair_bound P hR j x).1.trans ?_)
    have hC0 : 0 ≤ picardConst P R := zero_le_one.trans (picardConst_ge_one P R)
    gcongr
  have hsum := summable_picardPair_bound P R L
  exact (tendstoUniformlyOn_tsum_nat hsum hbound).congr_right fun p _ => rfl

lemma tendstoUniformlyOn_picardPair_B (R L : ℝ) (_hL : 0 ≤ L) (r c : Fin m) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℂ) => ∑ j ∈ Finset.range N, (picardPair P p.2 j p.1).2 r c)
      (fun p : ℝ × ℂ => solSumB P p.2 p.1 r c)
      atTop
      (Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R) := by
  have hbound : ∀ (j : ℕ) (p : ℝ × ℂ),
      p ∈ Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R →
      ‖(picardPair P p.2 j p.1).2 r c‖ ≤
        (picardConst P R) ^ (j + 1) * L ^ j / (j.factorial : ℝ) := by
    intro j ⟨x, k⟩ ⟨hx, hk⟩
    have hR : ‖k‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
    have hxL : |x + P.a| ≤ L := by
      simpa [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add] using hx
    refine (norm_entry_le_maxEntryNorm _ r c).trans ((picardPair_bound P hR j x).2.trans ?_)
    have hC0 : 0 ≤ picardConst P R := zero_le_one.trans (picardConst_ge_one P R)
    gcongr
  have hsum := summable_picardPair_bound P R L
  exact (tendstoUniformlyOn_tsum_nat hsum hbound).congr_right fun p _ => rfl

/-- Joint continuity of `solM` and `solM'` in `(x, k)` (Lemma `lem:ode`). -/
theorem continuous_solM (r c : Fin m) :
    Continuous (fun p : ℝ × ℂ => solM P p.2 p.1 r c) := by
  have hA : Continuous (fun p : ℝ × ℂ => solSumA P p.2 p.1 r c) := by
    refine continuous_iff_continuousAt.mpr fun ⟨x0, k0⟩ => ?_
    set L := |x0 + P.a| + 1
    set R := ‖k0‖ + 1
    have hU := tendstoUniformlyOn_picardPair_A P R L (by positivity) r c
    have hcontN : ∀ N : ℕ, ContinuousOn
        (fun p : ℝ × ℂ => ∑ j ∈ Finset.range N, (picardPair P p.2 j p.1).1 r c)
        (Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R) := fun N =>
      (continuous_sum' _ _ fun j _ =>
        isContPoly_continuous_prod ((isContPoly_picardPair P j).1 r c)).continuousOn
    have hcont := hU.continuousOn (Frequently.of_forall hcontN)
    have hnhds : Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R ∈ 𝓝 (x0, k0) :=
      prod_mem_nhds
        (Metric.closedBall_mem_nhds_of_mem (by
          rw [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add]; linarith))
        (Metric.closedBall_mem_nhds_of_mem (by
          rw [Metric.mem_ball, dist_zero_right]; linarith))
    exact hcont.continuousAt hnhds
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul continuous_snd).mul continuous_const)).mul hA

theorem continuous_solM' (r c : Fin m) :
    Continuous (fun p : ℝ × ℂ => solM' P p.2 p.1 r c) := by
  have hB : Continuous (fun p : ℝ × ℂ => solSumB P p.2 p.1 r c) := by
    refine continuous_iff_continuousAt.mpr fun ⟨x0, k0⟩ => ?_
    set L := |x0 + P.a| + 1
    set R := ‖k0‖ + 1
    have hU := tendstoUniformlyOn_picardPair_B P R L (by positivity) r c
    have hcontN : ∀ N : ℕ, ContinuousOn
        (fun p : ℝ × ℂ => ∑ j ∈ Finset.range N, (picardPair P p.2 j p.1).2 r c)
        (Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R) := fun N =>
      (continuous_sum' _ _ fun j _ =>
        isContPoly_continuous_prod ((isContPoly_picardPair P j).2 r c)).continuousOn
    have hcont := hU.continuousOn (Frequently.of_forall hcontN)
    have hnhds : Metric.closedBall (-P.a) L ×ˢ Metric.closedBall (0 : ℂ) R ∈ 𝓝 (x0, k0) :=
      prod_mem_nhds
        (Metric.closedBall_mem_nhds_of_mem (by
          rw [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add]; linarith))
        (Metric.closedBall_mem_nhds_of_mem (by
          rw [Metric.mem_ball, dist_zero_right]; linarith))
    exact hcont.continuousAt hnhds
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul continuous_snd).mul continuous_const)).mul hB

/-- Entirety of `k ↦ solM k x r c` and `k ↦ solM' k x r c` for each fixed `x` (Lemma `lem:ode`). -/
theorem differentiable_solM (x : ℝ) (r c : Fin m) :
    Differentiable ℂ (fun k : ℂ => solM P k x r c) := by
  have hA : Differentiable ℂ (fun k : ℂ => solSumA P k x r c) := by
    intro k0
    set R := ‖k0‖ + 1
    set L := |x + P.a|
    have hU : TendstoUniformlyOn
        (fun N (k : ℂ) => ∑ j ∈ Finset.range N, (picardPair P k j x).1 r c)
        (fun k : ℂ => solSumA P k x r c)
        atTop (Metric.ball (0 : ℂ) R) := by
      have hUprod := tendstoUniformlyOn_picardPair_A P R L (abs_nonneg _) r c
      rw [Metric.tendstoUniformlyOn_iff] at hUprod ⊢
      intro ε hε
      filter_upwards [hUprod ε hε] with N hN k hk
      exact hN (x, k) ⟨by simp [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add, L],
        Metric.ball_subset_closedBall hk⟩
    have hdiffN : ∀ N : ℕ, DifferentiableOn ℂ
        (fun k : ℂ => ∑ j ∈ Finset.range N, (picardPair P k j x).1 r c)
        (Metric.ball (0 : ℂ) R) := fun N =>
      (Differentiable.fun_sum fun j _ =>
        isContPoly_differentiable_k ((isContPoly_picardPair P j).1 r c) x).differentiableOn
    exact (hU.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hdiffN)
      Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  have hexp : Differentiable ℂ (fun k : ℂ => Complex.exp (Complex.I * k * P.a)) :=
    Complex.differentiable_exp.comp (((differentiable_id.const_mul Complex.I).mul_const (P.a : ℂ)))
  exact hexp.mul hA

theorem differentiable_solM' (x : ℝ) (r c : Fin m) :
    Differentiable ℂ (fun k : ℂ => solM' P k x r c) := by
  have hB : Differentiable ℂ (fun k : ℂ => solSumB P k x r c) := by
    intro k0
    set R := ‖k0‖ + 1
    set L := |x + P.a|
    have hU : TendstoUniformlyOn
        (fun N (k : ℂ) => ∑ j ∈ Finset.range N, (picardPair P k j x).2 r c)
        (fun k : ℂ => solSumB P k x r c)
        atTop (Metric.ball (0 : ℂ) R) := by
      have hUprod := tendstoUniformlyOn_picardPair_B P R L (abs_nonneg _) r c
      rw [Metric.tendstoUniformlyOn_iff] at hUprod ⊢
      intro ε hε
      filter_upwards [hUprod ε hε] with N hN k hk
      exact hN (x, k) ⟨by simp [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add, L],
        Metric.ball_subset_closedBall hk⟩
    have hdiffN : ∀ N : ℕ, DifferentiableOn ℂ
        (fun k : ℂ => ∑ j ∈ Finset.range N, (picardPair P k j x).2 r c)
        (Metric.ball (0 : ℂ) R) := fun N =>
      (Differentiable.fun_sum fun j _ =>
        isContPoly_differentiable_k ((isContPoly_picardPair P j).2 r c) x).differentiableOn
    exact (hU.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hdiffN)
      Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  have hexp : Differentiable ℂ (fun k : ℂ => Complex.exp (Complex.I * k * P.a)) :=
    Complex.differentiable_exp.comp (((differentiable_id.const_mul Complex.I).mul_const (P.a : ℂ)))
  exact hexp.mul hB

/-- `solM` and `solM'` solve the integral equation `-u'' + U u = k² u` (Lemma `lem:ode`). -/
theorem isIntegralMatSol_solM (k : ℂ) :
    IsIntegralMatSol P k (solM P k) (solM' P k) := by
  have hcontA : ∀ r c, Continuous (fun x => solSumA P k x r c) := fun r c => by
    have h := (continuous_solM P r c).comp (continuous_id.prodMk (continuous_const (y := k)))
    have h2 : Continuous (fun x => Complex.exp (-(Complex.I * k * P.a)) * solM P k x r c) :=
      continuous_const.mul h
    refine h2.congr fun x => ?_
    simp only [solM, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  have hcontB : ∀ r c, Continuous (fun x => solSumB P k x r c) := fun r c => by
    have h := (continuous_solM' P r c).comp (continuous_id.prodMk (continuous_const (y := k)))
    have h2 : Continuous (fun x => Complex.exp (-(Complex.I * k * P.a)) * solM' P k x r c) :=
      continuous_const.mul h
    refine h2.congr fun x => ?_
    simp only [solM', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  have hA_int_eq : ∀ x r c, solSumA P k x r c - (1 : Mat m) r c =
      ∫ t in (-P.a)..x, solSumB P k t r c := by
    intro x r c
    set L := |x + P.a|
    have hU := tendstoUniformlyOn_picardPair_B P ‖k‖ L (abs_nonneg _) r c
    have hlim_int : Tendsto
        (fun N => ∫ t in (-P.a)..x, ∑ j ∈ Finset.range N, (picardPair P k j t).2 r c)
        atTop (𝓝 (∫ t in (-P.a)..x, solSumB P k t r c)) := by
      have hdom_const : ∀ t ∈ Set.uIoc (-P.a) x, ∀ N : ℕ,
          ‖∑ j ∈ Finset.range N, (picardPair P k j t).2 r c‖ ≤
            ∑' j : ℕ, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ) := fun t ht N => by
        have htL : |t + P.a| ≤ L := by
          rw [Set.uIoc_eq_union] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_pos (by linarith)]; exact (by linarith : t + P.a ≤ x + P.a).trans (le_abs_self _)
          · rw [abs_of_nonpos (by linarith)]; exact (by linarith : -(t + P.a) ≤ -(x + P.a)).trans (neg_le_abs _)
        calc ‖∑ j ∈ Finset.range N, (picardPair P k j t).2 r c‖
            ≤ ∑ j ∈ Finset.range N, ‖(picardPair P k j t).2 r c‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range N, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ) :=
              Finset.sum_le_sum fun j _ =>
                (norm_entry_le_maxEntryNorm _ r c).trans ((picardPair_bound P le_rfl j t).2.trans (by
                  have hC0 : 0 ≤ picardConst P ‖k‖ := zero_le_one.trans (picardConst_ge_one P ‖k‖)
                  gcongr))
          _ ≤ ∑' j : ℕ, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ) :=
              (summable_picardPair_bound P ‖k‖ L).sum_le_tsum _ fun _ _ => by
                have hC0 : 0 ≤ picardConst P ‖k‖ := zero_le_one.trans (picardConst_ge_one P ‖k‖)
                positivity
      have hpw : ∀ t : ℝ, Tendsto (fun N => ∑ j ∈ Finset.range N, (picardPair P k j t).2 r c)
          atTop (𝓝 (solSumB P k t r c)) := fun t =>
        ((summable_picardPair_bound P ‖k‖ |t + P.a|).of_norm_bounded fun j =>
          (norm_entry_le_maxEntryNorm _ r c).trans (picardPair_bound P le_rfl j t).2).hasSum.tendsto_sum_nat
      by_cases hle : -P.a ≤ x
      · simp_rw [intervalIntegral.integral_of_le hle]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ => ∑' j : ℕ, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ))
          (fun N => (continuous_sum' _ _ fun j _ => (continuous_picardPair P k j).2 r c).aestronglyMeasurable)
          (integrableOn_const (by simp))
          (fun N => by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hdom_const t (by rwa [Set.uIoc_of_le hle]) N)
          (Eventually.of_forall hpw)
      · have hge : x ≤ -P.a := le_of_not_ge hle
        simp_rw [intervalIntegral.integral_symm x (-P.a), intervalIntegral.integral_of_le hge]
        refine Tendsto.neg (MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ => ∑' j : ℕ, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ))
          (fun N => (continuous_sum' _ _ fun j _ => (continuous_picardPair P k j).2 r c).aestronglyMeasurable)
          (integrableOn_const (by simp))
          (fun N => by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hdom_const t (by rwa [Set.uIoc_of_ge hge]) N)
          (Eventually.of_forall hpw))
    have hshift : ∀ N, ∫ t in (-P.a)..x, ∑ j ∈ Finset.range N, (picardPair P k j t).2 r c =
        (∑ j ∈ Finset.range (N + 1), (picardPair P k j x).1 r c) - (1 : Mat m) r c := by
      intro N
      rw [intervalIntegral_sum' (-P.a) x _ _ fun j _ => ((continuous_picardPair P k j).2 r c).intervalIntegrable _ _,
        Finset.sum_range_succ']
      simp [picardPair]
    have hlim_lhs : Tendsto
        (fun N => (∑ j ∈ Finset.range (N + 1), (picardPair P k j x).1 r c) - (1 : Mat m) r c)
        atTop (𝓝 (solSumA P k x r c - (1 : Mat m) r c)) := by
      have hs : Summable (fun j : ℕ => (picardPair P k j x).1 r c) :=
        (summable_picardPair_bound P ‖k‖ |x + P.a|).of_norm_bounded fun j =>
          (norm_entry_le_maxEntryNorm _ r c).trans (picardPair_bound P le_rfl j x).1
      exact (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _
    simp_rw [hshift] at hlim_int
    exact tendsto_nhds_unique hlim_lhs hlim_int
  have hB_int_eq : ∀ x r c, solSumB P k x r c - (-(Complex.I * k) • (1 : Mat m)) r c =
      ∫ t in (-P.a)..x, ((P.U t - k ^ 2 • (1 : Mat m)) * solSumA P k t) r c := by
    intro x r c
    set L := |x + P.a|
    have hsum_U : ∀ s : Fin m, IntervalIntegrable (fun t => P.U t r s - k ^ 2 * (1 : Mat m) r s) volume (-P.a) x :=
      fun s => (P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const
    have hlim_int : Tendsto
        (fun N => ∫ t in (-P.a)..x,
          ((P.U t - k ^ 2 • (1 : Mat m)) *
            Matrix.of fun r' c' => ∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c') r c)
        atTop
        (𝓝 (∫ t in (-P.a)..x, ((P.U t - k ^ 2 • (1 : Mat m)) * solSumA P k t) r c)) := by
      let Bconst := (m : ℝ) * (P.M + ‖k‖ ^ 2) *
        ∑' j : ℕ, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ)
      have hmeasN : ∀ N, AEStronglyMeasurable (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) *
          Matrix.of fun r' c' => ∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c') r c) volume := fun N => by
        simp only [Matrix.mul_apply, Matrix.of_apply]
        exact aestronglyMeasurable_sum' Finset.univ _ fun s _ =>
          ((P.measurable r s).sub aestronglyMeasurable_const).mul
            (continuous_sum' _ _ fun j _ => (continuous_picardPair P k j).1 s c).aestronglyMeasurable
      have hbdN : ∀ t ∈ Set.uIoc (-P.a) x, ∀ N, ‖((P.U t - k ^ 2 • (1 : Mat m)) *
          Matrix.of fun r' c' => ∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c') r c‖ ≤ Bconst := fun t ht N => by
        have htL : |t + P.a| ≤ L := by
          rw [Set.uIoc_eq_union] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_pos (by linarith)]; exact (by linarith : t + P.a ≤ x + P.a).trans (le_abs_self _)
          · rw [abs_of_nonpos (by linarith)]; exact (by linarith : -(t + P.a) ≤ -(x + P.a)).trans (neg_le_abs _)
        have hsum_bd : maxEntryNorm (Matrix.of fun r' c' => ∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c') ≤
            ∑' j : ℕ, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ) := by
          have hC0 : 0 ≤ picardConst P ‖k‖ := zero_le_one.trans (picardConst_ge_one P ‖k‖)
          rw [maxEntryNorm_le_iff _ (tsum_nonneg fun _ => by positivity)]
          intro r' c'
          calc ‖∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c'‖
              ≤ ∑ j ∈ Finset.range N, ‖(picardPair P k j t).1 r' c'‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range N, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ) :=
                Finset.sum_le_sum fun j _ =>
                  (norm_entry_le_maxEntryNorm _ r' c').trans ((picardPair_bound P le_rfl j t).1.trans (by gcongr))
            _ ≤ ∑' j : ℕ, (picardConst P ‖k‖) ^ (j + 1) * L ^ j / (j.factorial : ℝ) :=
                (summable_picardPair_bound P ‖k‖ L).sum_le_tsum _ fun _ _ => by positivity
        refine (norm_entry_le_maxEntryNorm _ r c).trans ((maxEntryNorm_mul_le _ _).trans ?_)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (maxEntryNorm_pot_le P le_rfl t) (Nat.cast_nonneg m))
          hsum_bd (maxEntryNorm_nonneg _) (by positivity [P.M_pos])
      have hpw : ∀ t : ℝ, Tendsto (fun N => ((P.U t - k ^ 2 • (1 : Mat m)) *
          Matrix.of fun r' c' => ∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c') r c)
          atTop (𝓝 (((P.U t - k ^ 2 • (1 : Mat m)) * solSumA P k t) r c)) := fun t => by
        simp only [Matrix.mul_apply, Matrix.of_apply]
        exact tendsto_sum' atTop Finset.univ _ _ fun s _ => Tendsto.const_mul _ <|
          ((summable_picardPair_bound P ‖k‖ |t + P.a|).of_norm_bounded fun j =>
            (norm_entry_le_maxEntryNorm _ s c).trans (picardPair_bound P le_rfl j t).1).hasSum.tendsto_sum_nat
      by_cases hle : -P.a ≤ x
      · simp_rw [intervalIntegral.integral_of_le hle]
        exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => Bconst)
          (fun N => (hmeasN N).restrict) (integrableOn_const (by simp))
          (fun N => by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hbdN t (by rwa [Set.uIoc_of_le hle]) N)
          (Eventually.of_forall hpw)
      · have hge : x ≤ -P.a := le_of_not_ge hle
        simp_rw [intervalIntegral.integral_symm x (-P.a), intervalIntegral.integral_of_le hge]
        exact Tendsto.neg (MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => Bconst)
          (fun N => (hmeasN N).restrict) (integrableOn_const (by simp))
          (fun N => by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hbdN t (by rwa [Set.uIoc_of_ge hge]) N)
          (Eventually.of_forall hpw))
    have hshift : ∀ N, ∫ t in (-P.a)..x,
        ((P.U t - k ^ 2 • (1 : Mat m)) *
          Matrix.of fun r' c' => ∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c') r c =
        (∑ j ∈ Finset.range (N + 1), (picardPair P k j x).2 r c) -
          (-(Complex.I * k) • (1 : Mat m)) r c := by
      intro N
      have heq : (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) *
            Matrix.of fun r' c' => ∑ j ∈ Finset.range N, (picardPair P k j t).1 r' c') r c) =
          fun t => ∑ j ∈ Finset.range N, ((P.U t - k ^ 2 • (1 : Mat m)) * (picardPair P k j t).1) r c := by
        ext t; simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]; exact Finset.sum_comm
      rw [heq, intervalIntegral_sum' (-P.a) x _ _ fun j _ => by
        simp only [Matrix.mul_apply]
        exact intervalIntegrable_sum' (-P.a) x Finset.univ _ fun s _ =>
          ((hsum_U s).continuousOn_mul ((continuous_picardPair P k j).1 s c).continuousOn).congr
            fun _ _ => mul_comm _ _,
        Finset.sum_range_succ']
      simp [picardPair]
    have hlim_lhs : Tendsto
        (fun N => (∑ j ∈ Finset.range (N + 1), (picardPair P k j x).2 r c) -
          (-(Complex.I * k) • (1 : Mat m)) r c)
        atTop (𝓝 (solSumB P k x r c - (-(Complex.I * k) • (1 : Mat m)) r c)) := by
      have hs : Summable (fun j : ℕ => (picardPair P k j x).2 r c) :=
        (summable_picardPair_bound P ‖k‖ |x + P.a|).of_norm_bounded fun j =>
          (norm_entry_le_maxEntryNorm _ r c).trans (picardPair_bound P le_rfl j x).2
      exact (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _
    simp_rw [hshift] at hlim_int
    exact tendsto_nhds_unique hlim_lhs hlim_int
  refine ⟨?_, ?_, ?_⟩
  · intro x r c
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hcontB r c).intervalIntegrable (-P.a) x)
      ((hcontB r c).stronglyMeasurableAtFilter _ _)
      (hcontB r c).continuousAt
    have hA_eq : (fun t => solSumA P k t r c) =
        fun t => (1 : Mat m) r c + ∫ s in (-P.a)..t, solSumB P k s r c := by
      ext t; linear_combination hA_int_eq t r c
    have hdA : HasDerivAt (fun t => solSumA P k t r c) (solSumB P k x r c) x := by
      rw [hA_eq]; simpa using hd.const_add ((1 : Mat m) r c)
    simpa [solM, solM'] using hdA.const_mul (Complex.exp (Complex.I * k * P.a))
  · intro r c
    exact (continuous_solM' P r c).comp (continuous_id.prodMk continuous_const)
  · intro x z r c
    have hsplit : ∀ y, solSumB P k y r c = (-(Complex.I * k) • (1 : Mat m)) r c +
        ∫ t in (-P.a)..y, ((P.U t - k ^ 2 • (1 : Mat m)) * solSumA P k t) r c := fun y => by
      linear_combination hB_int_eq y r c
    have hint_all : ∀ a b : ℝ,
        IntervalIntegrable (fun t => ((P.U t - k ^ 2 • (1 : Mat m)) * solSumA P k t) r c) volume a b := by
      intro a b
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact intervalIntegrable_sum' a b Finset.univ _ fun s _ =>
        (((P.entry_integrable r s).intervalIntegrable.sub intervalIntegrable_const).continuousOn_mul
          (hcontA s c).continuousOn).congr fun _ _ => mul_comm _ _
    have hBsub : solSumB P k x r c - solSumB P k z r c =
        ∫ t in z..x, ((P.U t - k ^ 2 • (1 : Mat m)) * solSumA P k t) r c := by
      rw [hsplit x, hsplit z, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hint_all (-P.a) z) (hint_all z x)]
      ring
    simp only [solM, solM', Matrix.smul_apply, smul_eq_mul, ← mul_sub, hBsub,
      Matrix.mul_smul, ← intervalIntegral.integral_const_mul]

/-- Left normalization: `solM k x = e^{-ikx} I_m` and `solM' k x = -ik e^{-ikx} I_m`
for `x ≤ -P.a` (Lemma `lem:ode`). -/
theorem solM_eq_left (k : ℂ) {x : ℝ} (hx : x ≤ -P.a) :
    solM P k x = Complex.exp (-(Complex.I * k * x)) • (1 : Mat m) ∧
    solM' P k x = (-(Complex.I * k) * Complex.exp (-(Complex.I * k * x))) • (1 : Mat m) := by
  let F : ℝ → Mat m := fun t => Complex.exp (-(Complex.I * k * t)) • (1 : Mat m)
  let F' : ℝ → Mat m := fun t => (-(Complex.I * k) * Complex.exp (-(Complex.I * k * t))) • (1 : Mat m)
  have hF_deriv : ∀ t r c, HasDerivAt (fun s => F s r c) (F' t r c) t := fun t r c => by
    have hlin : HasDerivAt (fun s : ℝ => -(Complex.I * k) * (s : ℂ)) (-(Complex.I * k)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(Complex.I * k))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * k) * (s : ℂ)))
        (-(Complex.I * k) * Complex.exp (-(Complex.I * k) * (t : ℂ))) t := by
      have h := (Complex.hasDerivAt_exp (-(Complex.I * k) * (t : ℂ))).comp t hlin
      simpa [Function.comp_def, mul_comm] using h
    simpa [F, F', neg_mul] using hexp.mul_const ((1 : Mat m) r c)
  have hF_cont : ∀ r c, Continuous (fun t => F' t r c) := fun r c =>
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).neg))).mul continuous_const
  -- Apply the same Volterra uniqueness directly on `(-∞, -P.a]` where `U = 0`.
  let P0 : MatrixPotential m :=
    { U := fun _ => 0
      measurable := fun _ _ => aestronglyMeasurable_const
      hermitian := fun _ => by simp
      a := P.a
      a_pos := P.a_pos
      support := fun _ _ => rfl
      M := 1
      M_pos := one_pos
      bound := fun _ => by simp [matOpNorm] }
  have hzero_left : ∀ t < -P.a, P.U t = 0 := fun t ht =>
    P.support t (by rw [abs_of_neg (lt_of_lt_of_le ht (by linarith [P.a_pos]))]; linarith)
  have hU_zero_ae : ∀ (a b : ℝ), a ≤ -P.a → b ≤ -P.a →
      ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → P.U t = 0 := fun a b ha hb => by
    have hne_ae : ∀ᵐ t ∂volume, t ≠ -P.a := by
      rw [ae_iff]; simp
    filter_upwards [hne_ae] with t ht hmem
    have hle : t ≤ -P.a := (Set.uIoc_subset_uIcc hmem).2.trans (max_le ha hb)
    exact hzero_left t (lt_of_le_of_ne hle ht)
  have hpicard_eq : ∀ j (t : ℝ), t ≤ -P.a → picardPair P k j t = picardPair P0 k j t := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro t ht
      refine Prod.ext ?_ ?_
      · ext r c; simp only [picardPair, Matrix.of_apply]
        exact intervalIntegral.integral_congr fun s hs => by
          have hs_le : s ≤ -P.a := (Set.uIcc_of_ge ht ▸ hs).2
          rw [ih s hs_le]
      · ext r c; simp only [picardPair, Matrix.of_apply]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hU_zero_ae (-P.a) t le_rfl ht] with s hs hmem
        have hs_le : s ≤ -P.a := (Set.uIcc_of_ge ht ▸ Set.uIoc_subset_uIcc hmem).2
        rw [ih s hs_le, hs hmem]
  have hM_eq_M0 : solM P k x = solM P0 k x ∧ solM' P k x = solM' P0 k x := by
    constructor
    · ext r c; simp only [solM, solSumA, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      congr 1; exact tsum_congr fun j => by rw [hpicard_eq j x hx]
    · ext r c; simp only [solM', solSumB, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      congr 1; exact tsum_congr fun j => by rw [hpicard_eq j x hx]
  have hF_sol : IsIntegralMatSol P0 k F F' := by
    refine ⟨hF_deriv, hF_cont, fun y z r c => ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => by
        have hlin : HasDerivAt (fun s : ℝ => -(Complex.I * k) * (s : ℂ)) (-(Complex.I * k)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(Complex.I * k))
        have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * k) * (s : ℂ)))
            (-(Complex.I * k) * Complex.exp (-(Complex.I * k) * (t : ℂ))) t := by
          have h := (Complex.hasDerivAt_exp (-(Complex.I * k) * (t : ℂ))).comp t hlin
          simpa [Function.comp_def, mul_comm] using h
        have h2 := (hexp.const_mul (-(Complex.I * k))).mul_const ((1 : Mat m) r c)
        have heq_f : (fun y : ℝ => -(Complex.I * k) * Complex.exp (-(Complex.I * k) * (y : ℂ)) * (1 : Mat m) r c) =
            fun s => F' s r c := by ext s; simp [F', neg_mul]
        have heq_d : -(Complex.I * k) * (-(Complex.I * k) * Complex.exp (-(Complex.I * k) * (t : ℂ))) * (1 : Mat m) r c =
            -(k ^ 2) * Complex.exp (-(Complex.I * k * (t : ℂ))) * (1 : Mat m) r c := by
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          have hneg : -(Complex.I * k) * (t : ℂ) = -(Complex.I * k * (t : ℂ)) := by ring
          rw [hneg]
          linear_combination (k ^ 2 * Complex.exp (-(Complex.I * k * (t : ℂ))) * (1 : Mat m) r c) * hI
        rwa [heq_f, heq_d] at h2)
      (((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg))).mul continuous_const).intervalIntegrable z y)
    refine hftc.symm.trans (intervalIntegral.integral_congr fun t _ => ?_)
    simp only [P0, zero_sub, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, F]
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro s _ hsr; simp [Matrix.one_apply_ne hsr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hdiff_sol : IsIntegralMatSol P0 k (fun t => solM P0 k t - F t) (fun t => solM' P0 k t - F' t) := by
    have h0 := isIntegralMatSol_solM P0 k
    refine ⟨fun t r c => (h0.deriv_eq t r c).sub (hF_deriv t r c),
      fun r c => (h0.cont_deriv r c).sub (hF_cont r c), fun y z r c => ?_⟩
    have h1 := h0.integral_eq y z r c
    have h2 := hF_sol.integral_eq y z r c
    have hi1 : IntervalIntegrable (fun t => ((P0.U t - k ^ 2 • (1 : Mat m)) * solM P0 k t) r c) volume z y := by
      simp only [Matrix.mul_apply, P0, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      exact intervalIntegrable_sum' z y Finset.univ _ fun s _ =>
        (continuous_const.mul ((continuous_solM P0 s c).comp (continuous_id.prodMk continuous_const))).intervalIntegrable z y
    have hi2 : IntervalIntegrable (fun t => ((P0.U t - k ^ 2 • (1 : Mat m)) * F t) r c) volume z y := by
      simp only [Matrix.mul_apply, P0, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      exact intervalIntegrable_sum' z y Finset.univ _ fun s _ =>
        (continuous_const.mul ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).mul continuous_const)).intervalIntegrable z y
    have heq : (fun t => ((P0.U t - k ^ 2 • (1 : Mat m)) * (solM P0 k t - F t)) r c) =
        fun t => ((P0.U t - k ^ 2 • (1 : Mat m)) * solM P0 k t) r c -
          ((P0.U t - k ^ 2 • (1 : Mat m)) * F t) r c := by
      ext t; rw [Matrix.mul_sub, Matrix.sub_apply]
    rw [heq, intervalIntegral.integral_sub hi1 hi2, ← h1, ← h2]
    simp only [Matrix.sub_apply]; ring
  have hinit0 : solM P0 k (-P.a) = F (-P.a) ∧ solM' P0 k (-P.a) = F' (-P.a) := by
    have hA0 : solSumA P0 k (-P.a) = 1 := by
      ext r c; simp only [solSumA, Matrix.of_apply]
      rw [tsum_eq_single 0 fun j hj => by cases j; exact absurd rfl hj; simp [picardPair, P0]]
      simp [picardPair]
    have hB0 : solSumB P0 k (-P.a) = -(Complex.I * k) • (1 : Mat m) := by
      ext r c; simp only [solSumB, Matrix.of_apply]
      rw [tsum_eq_single 0 fun j hj => by cases j; exact absurd rfl hj; simp [picardPair, P0]]
      simp [picardPair]
    exact ⟨by simp [solM, hA0, F, P0], by simp [solM', hB0, F', P0, smul_smul, mul_comm]⟩
  have h0eq := hdiff_sol.eq_zero_of_init_zero P0 (z := -P.a)
    (sub_eq_zero.mpr hinit0.1) (sub_eq_zero.mpr hinit0.2) x
  rw [hM_eq_M0.1, hM_eq_M0.2]
  exact ⟨sub_eq_zero.mp h0eq.1, sub_eq_zero.mp h0eq.2⟩

end NeumannHalfOrder
