module

public import Mathlib
public import NeumannHalfOrder.Defs
public import DirichletHalfOrder.Product

/-!
# Bounded Lipschitz property for open cubes `(0, s)^n`

Proves `openCube_isBoundedLipschitzOpen`: for every `n ≥ 1` and `s > 0`, the open cube
`Q_s = (0, s)^n ⊂ ℝ^n` satisfies `NeumannHalfOrder.IsBoundedLipschitzOpen n (openCube n s)`.

At a boundary point `p ∈ ∂Q_s`, the active coordinates form the nonempty set
`I = {i | p_i = 0 ∨ p_i = s}`. Set `radFun i = s/2` for `i ∈ I` and
`radFun i = min(p_i, s - p_i)` otherwise. The chart radius is `r = min_i radFun i > 0`.
Inside the open ball `B(p, r)`, every inactive coordinate stays in `(0, s)` and each
active coordinate stays clear of the opposite face. Only the faces through `p` remain
to be checked.

For `i ∈ I`, set `σ_i = 1` if `p_i = 0` and `σ_i = -1` if `p_i = s`. With the inward
unit vector `e = (√|I|)⁻¹ ∑_{i ∈ I} σ_i e_i`, the remaining conditions
`σ_i (x_i - p_i) > 0` are equivalent to `φ(x) < ⟪x, e⟫`, where
`φ(x) = max_{i ∈ I} (⟪x, e⟫ - √|I| σ_i (x_i - p_i))`.
This function is Lipschitz and invariant under translation along `e`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Real BigOperators

namespace PolyaCylinders

/-- Every open cube `(0, s)^n` (`n ≥ 1`, `s > 0`) is a bounded Lipschitz open set. -/
theorem openCube_isBoundedLipschitzOpen (n : ℕ) (_hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    NeumannHalfOrder.IsBoundedLipschitzOpen n (DirichletHalfOrder.openCube n s) := by
  set Q := DirichletHalfOrder.openCube n s
  have hopen : IsOpen Q := DirichletHalfOrder.openCube_isOpen n s
  have hbdd : Bornology.IsBounded Q := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (n : ℝ) * s, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * s) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin n, s ^ 2 := Finset.sum_le_sum fun i _ => by
            have hi := hx i
            rw [Real.norm_eq_abs, abs_of_pos hi.1]
            exact pow_le_pow_left₀ hi.1.le hi.2.le 2
        _ = (n : ℝ) * s ^ 2 := by simp
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine ⟨hopen, hbdd, fun p hp => ?_⟩
  have hcl_sub : closure Q ⊆ {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 s} := by
    refine closure_minimal (fun x hx i => Set.Ioo_subset_Icc_self (hx i)) ?_
    have : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 s} =
        ⋂ i : Fin n, (EuclideanSpace.proj i) ⁻¹' Set.Icc 0 s := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hp_Icc : ∀ i : Fin n, p i ∈ Set.Icc 0 s := hcl_sub hp.1
  have hp_not_Q : p ∉ Q := fun h => hp.2 (hopen.interior_eq.symm ▸ h)
  let I : Finset (Fin n) := Finset.univ.filter (fun i => p i = 0 ∨ p i = s)
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hp_not_Q
    intro i
    have hnot : i ∉ I := by simp [hemp]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    exact ⟨lt_of_le_of_ne (hp_Icc i).1 (Ne.symm hnot.1), lt_of_le_of_ne (hp_Icc i).2 hnot.2⟩
  let σ : Fin n → ℝ := fun i => if p i = 0 then 1 else -1
  have hσ_sq : ∀ i, σ i ^ 2 = 1 := fun i => by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : ∀ i, |σ i| = 1 := fun i => by dsimp [σ]; split_ifs <;> norm_num
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  set c : ℝ := Real.sqrt (I.card : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hI_pos
  let e : EuclideanSpace ℝ (Fin n) := c⁻¹ • ∑ i ∈ I, σ i • EuclideanSpace.single i 1
  have he_apply : ∀ j : Fin n, e j = if j ∈ I then c⁻¹ * σ j else 0 := fun j => by
    change (WithLp.ofLp (c⁻¹ • ∑ i ∈ I, σ i • EuclideanSpace.single i (1 : ℝ))) j = _
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j ∈ I
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hnot; exact absurd hj hnot
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro b hb; have hjb : j ≠ b := fun h => hj (h ▸ hb); simp [hjb]
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin n, ‖e j‖ ^ 2 = if j ∈ I then (I.card : ℝ)⁻¹ else 0 := fun j => by
        rw [he_apply j, Real.norm_eq_abs]
        split_ifs with hj
        · rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos), hσ_abs j, mul_one, inv_pow,
            Real.sq_sqrt hI_pos.le]
        · simp
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
      exact mul_inv_cancel₀ hI_pos.ne'
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hinner_e : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ x e = c⁻¹ * ∑ i ∈ I, σ i * x i := fun x => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change ∑ i : Fin n, e i * x i = _
    simp_rw [he_apply, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => inner ℝ x e - c * σ i * (x i - p i)
  have hg_const : ∀ i ∈ I, ∀ x (t : ℝ), g i (x + t • e) = g i x := fun i hi x t => by
    dsimp only [g]
    have h1 : inner ℝ (x + t • e) e = inner ℝ x e + t := by
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm]; simp
    have h2 : (x + t • e) i = x i + t * (c⁻¹ * σ i) := by
      change x i + t * e i = _; rw [he_apply i, ite_eq_left hi]
    rw [h1, h2]
    have h3 : c * σ i * (t * (c⁻¹ * σ i)) = t := by
      calc c * σ i * (t * (c⁻¹ * σ i))
          = (c * c⁻¹) * (σ i ^ 2) * t := by ring
        _ = 1 * 1 * t := by rw [mul_inv_cancel₀ hc_pos.ne', hσ_sq i]
        _ = t := by ring
    linarith
  have hg_lip : ∀ i : Fin n, LipschitzWith ⟨1 + c, by positivity⟩ (g i) := fun i => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hdiff : g i x - g i y = inner ℝ (x - y) e - c * σ i * (x - y) i := by
      dsimp only [g]; rw [inner_sub_left]; change _ = _ - c * σ i * (x i - y i); ring
    rw [hdiff]
    calc |inner ℝ (x - y) e - c * σ i * (x - y) i|
        ≤ |inner ℝ (x - y) e| + |c * σ i * (x - y) i| := abs_sub _ _
      _ ≤ ‖x - y‖ * ‖e‖ + c * |σ i| * |(x - y) i| := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · rw [abs_mul, abs_mul, abs_of_pos hc_pos]
      _ ≤ ‖x - y‖ * 1 + c * 1 * ‖x - y‖ := by
          rw [he_norm, hσ_abs i]
          gcongr
          exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i)
      _ = (1 + c) * ‖x - y‖ := by ring
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => I.sup' hI_ne (fun i => g i x)
  let radFun : Fin n → ℝ := fun i =>
    if i ∈ I then s / 2 else min (p i) (s - p i)
  have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let r : ℝ := Finset.univ.inf' hn_ne radFun
  have hr_pos : 0 < r := by
    rw [Finset.lt_inf'_iff]
    intro i _
    dsimp only [radFun]
    split_ifs with hi
    · linarith
    · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      exact lt_min (lt_of_le_of_ne (hp_Icc i).1 (Ne.symm hi.1))
        (sub_pos.mpr (lt_of_le_of_ne (hp_Icc i).2 hi.2))
  have hr_le : ∀ i : Fin n, r ≤ radFun i := fun i =>
    Finset.inf'_le radFun (Finset.mem_univ i)
  refine ⟨e, r, ⟨1 + c, by positivity⟩, φ, he_norm, hr_pos, ?_, ?_, ?_⟩
  · -- Lipschitz property of finite sup'
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, abs_le]
    have hsup_le : ∀ u v : EuclideanSpace ℝ (Fin n),
        φ u - φ v ≤ (1 + c) * dist u v := fun u v => by
      refine sub_le_iff_le_add.mpr (Finset.sup'_le hI_ne _ fun i hi => ?_)
      have hli := (hg_lip i).dist_le_mul u v
      rw [Real.dist_eq] at hli
      change |g i u - g i v| ≤ (1 + c) * dist u v at hli
      have hgv : g i v ≤ φ v := Finset.le_sup' (fun j => g j v) hi
      linarith [(abs_le.mp hli).2]
    have h1 := hsup_le x y
    have h2 := hsup_le y x
    rw [dist_comm] at h2
    change -((1 + c) * dist x y) ≤ φ x - φ y ∧ φ x - φ y ≤ (1 + c) * dist x y
    exact ⟨by linarith, h1⟩
  · -- Invariance along `e`
    intro x t; dsimp only [φ]
    exact Finset.sup'_congr hI_ne rfl fun i hi => hg_const i hi x t
  · -- Local epigraph characterization on `B(p, r)`
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord_close : ∀ i : Fin n, |x i - p i| < radFun i := fun i => by
      have := PiLp.norm_apply_le (x - p) i
      rw [Real.norm_eq_abs] at this
      exact (this.trans_lt hx).trans_le (hr_le i)
    have hφ_iff : φ x < inner ℝ x e ↔ ∀ i ∈ I, 0 < σ i * (x i - p i) := by
      dsimp only [φ]
      rw [Finset.sup'_lt_iff]
      refine forall₂_congr fun i _ => ?_
      dsimp only [g]
      constructor
      · intro h; nlinarith [hc_pos]
      · intro h; nlinarith [hc_pos]
    rw [hφ_iff]
    constructor
    · intro hxQ i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with h0 | hs'
      · simp [σ, h0, (hxQ i).1]
      · simp [σ, hs', hs.ne']; linarith [(hxQ i).2]
    · intro hall i
      by_cases hi : i ∈ I
      · have hpos := hall i hi
        have hc := abs_lt.mp (by simpa [radFun, hi] using hcoord_close i)
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with h0 | hs'
        · simp [σ, h0] at hpos; exact ⟨hpos, by linarith⟩
        · simp [σ, hs', hs.ne'] at hpos; exact ⟨by linarith, by linarith⟩
      · have hc : |x i - p i| < min (p i) (s - p i) := by simpa [radFun, hi] using hcoord_close i
        have ⟨hl, hr⟩ := abs_lt.mp hc
        exact ⟨by linarith [min_le_left (p i) (s - p i)],
          by linarith [min_le_right (p i) (s - p i)]⟩

end PolyaCylinders
