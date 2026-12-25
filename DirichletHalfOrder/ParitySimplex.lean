module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import DirichletHalfOrder.ParityCont

/-!
# Linear algebra of zero-containing simplices and facets (`lem:parity`, `lem:bottom`)

This module proves the exact combinatorial/linear-algebraic core of `lem:parity`:
* `no_zero_on_small_face`: if every `p`-element subset of `{g 0, ..., g (p+1)}` in `ℝ^p`
  has nonzero determinant, then no convex combination supported on `≤ p` vertices equals `0`.
* `unique_zero_on_facet`: if in addition every `(p+1)`-element subset is affinely independent,
  any zero on a `p`-facet is unique and has all barycentric coordinates strictly positive.
* `simplex_exact_two_zero_facets`: if a `(p+1)`-simplex satisfies both genericity conditions
  and contains a zero, then **exact two** of its `p+2` facets contain a zero (and every such
  facet contains a unique, strictly interior zero).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DirichletHalfOrder

/-- **No zero on a face of dimension `< p`:**
if a `p`-element subfamily `g ∘ e` has invertible matrix (`det ≠ 0`), then no nonnegative
combination `∑ λ_i g(e i) = 0` with `∑ λ_i = 1` exists. -/
theorem no_zero_on_p_vertices {p : ℕ} (v : Fin p → Fin p → ℝ)
    (hdet : (Matrix.of (fun i j => v j i)).det ≠ 0)
    (lam : Fin p → ℝ) (hsum : ∑ i : Fin p, lam i = 1) :
    ∑ i : Fin p, lam i • v i ≠ 0 := by
  intro h0
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of (fun i j => v j i)
  have hmul : M.mulVec lam = 0 := by
    ext i
    have hi := congrFun h0 i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simpa [mul_comm] using hi
  have hlam0 : lam = 0 := by
    have hinv := congrArg (M⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  rw [hlam0] at hsum
  simp at hsum

/-- A family of `p + 1` vectors `w : Fin (p + 1) → Fin p → ℝ` is affinely independent
iff the `p × p` matrix with columns `w (i.succ) - w 0` has nonzero determinant. -/
def FacetAffineIndep {p : ℕ} (w : Fin (p + 1) → Fin p → ℝ) : Prop :=
  (Matrix.of (fun i j : Fin p => w j.succ i - w 0 i)).det ≠ 0

/-- **Unique zero on a `p`-facet:**
if `w : Fin (p + 1) → Fin p → ℝ` is affinely independent, then there is a UNIQUE
affine combination `lam : Fin (p + 1) → ℝ` with `∑ lam = 1` and `∑ lam i • w i = 0`. -/
theorem unique_affine_zero_on_facet {p : ℕ} (w : Fin (p + 1) → Fin p → ℝ)
    (haff : FacetAffineIndep w) :
    ∃! lam : Fin (p + 1) → ℝ, (∑ i, lam i = 1) ∧ (∑ i, lam i • w i = 0) := by
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of (fun i j => w j.succ i - w 0 i)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr haff
  let μ : Fin p → ℝ := M⁻¹.mulVec (-w 0)
  have hMμ : M.mulVec μ = -w 0 := by
    simp only [μ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  let lam : Fin (p + 1) → ℝ := Fin.cons (1 - ∑ j : Fin p, μ j) μ
  have hsum : ∑ i, lam i = 1 := by
    simp [lam, Fin.sum_univ_succ]
  have hzero : ∑ i, lam i • w i = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ, lam, Fin.cons_zero, Fin.cons_succ]
    have hi := congrFun hMμ i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.neg_apply] at hi
    have heq : (1 - ∑ j : Fin p, μ j) * w 0 i + ∑ j : Fin p, μ j * w j.succ i =
        w 0 i + ∑ j : Fin p, μ j * (w j.succ i - w 0 i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [heq]
    have hhi : ∑ j : Fin p, μ j * (w j.succ i - w 0 i) = -w 0 i := by
      simpa [mul_comm] using hi
    linarith
  refine ⟨lam, ⟨hsum, hzero⟩, fun lam' ⟨hsum', hzero'⟩ => ?_⟩
  let μ' : Fin p → ℝ := fun j => lam' j.succ
  have hlam'0 : lam' 0 = 1 - ∑ j : Fin p, μ' j := by
    have := hsum'; rw [Fin.sum_univ_succ] at this; linarith
  have hMμ' : M.mulVec μ' = -w 0 := by
    ext i
    have hi := congrFun hzero' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ] at hi
    rw [hlam'0] at hi
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.neg_apply]
    have heq : (1 - ∑ j : Fin p, μ' j) * w 0 i + ∑ j : Fin p, μ' j * w j.succ i =
        w 0 i + ∑ j : Fin p, (w j.succ i - w 0 i) * μ' j := by
      have hs : ∑ j : Fin p, (w j.succ i - w 0 i) * μ' j =
          (∑ j : Fin p, μ' j * w j.succ i) - (∑ j : Fin p, μ' j) * w 0 i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hs]; ring
    linarith
  have hμ_eq : μ' = μ := by
    have h := congrArg (M⁻¹.mulVec) hMμ'
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] at h
    exact h
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [lam, Fin.cons_zero, hlam'0, hμ_eq]
  · intro j; simp only [lam, Fin.cons_succ]
    change lam' j.succ = μ j; exact congrFun hμ_eq j

/-- **Genericity condition on a `(p+1)`-simplex:**
every `p`-vertex face is linearly independent and every `(p+1)`-vertex facet is affinely
independent. -/
structure GenericSimplexValues {p : ℕ} (g : Fin (p + 2) → Fin p → ℝ) : Prop where
  face_indep : ∀ (e : Fin p ↪ Fin (p + 2)),
    (Matrix.of (fun i j : Fin p => g (e j) i)).det ≠ 0
  facet_aff : ∀ (k : Fin (p + 2)),
    FacetAffineIndep (fun i : Fin (p + 1) => g (k.succAbove i))

/-- Any nonnegative zero on a generic simplex's facet `k` has strictly positive barycentric
coordinates on all vertices of that facet. -/
theorem GenericSimplexValues.facet_zero_strict_pos {p : ℕ} {g : Fin (p + 2) → Fin p → ℝ}
    (hg : GenericSimplexValues g) {k : Fin (p + 2)} {lam : Fin (p + 2) → ℝ}
    (hnn : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) (hzero : ∑ i, lam i • g i = 0)
    (hk : lam k = 0) {j : Fin (p + 2)} (hjk : j ≠ k) :
    0 < lam j := by
  by_contra hle; push Not at hle
  have hj0 : lam j = 0 := le_antisymm hle (hnn j)
  -- Drop both `k` and `j`, leaving `p` vertices summing to `1` with zero combination.
  obtain ⟨j0, hj0_eq⟩ := Fin.exists_succAbove_eq hjk
  let e : Fin p ↪ Fin (p + 2) := (j0.succAboveEmb).trans k.succAboveEmb
  let lam_red : Fin p → ℝ := fun i => lam (e i)
  have hsum_k : ∑ i : Fin (p + 1), lam (k.succAbove i) = 1 := by
    rw [← hsum, Fin.sum_univ_succAbove _ k, hk, zero_add]
  have hsum_red : ∑ i : Fin p, lam_red i = 1 := by
    simp only [lam_red, e, Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
    rw [← hsum_k, Fin.sum_univ_succAbove _ j0, hj0_eq, hj0, zero_add]
  have hzero_k : ∑ i : Fin (p + 1), lam (k.succAbove i) • g (k.succAbove i) = 0 := by
    rw [← hzero, Fin.sum_univ_succAbove _ k, hk, zero_smul, zero_add]
  have hzero_red : ∑ i : Fin p, lam_red i • g (e i) = 0 := by
    simp only [lam_red, e, Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
    rw [← hzero_k, Fin.sum_univ_succAbove _ j0, hj0_eq, hj0, zero_smul, zero_add]
  exact no_zero_on_p_vertices (fun i => g (e i)) (hg.face_indep e) lam_red hsum_red hzero_red

/-- **Core parity lemma on a single `(p+1)`-simplex:**
if `g : Fin (p + 2) → Fin p → ℝ` satisfies `GenericSimplexValues g` and has a zero in the
closed simplex (`∃ lam ≥ 0, ∑ lam = 1 ∧ ∑ lam i • g i = 0`), then **EXACTLY TWO** facets
`k : Fin (p + 2)` contain a zero! -/
theorem GenericSimplexValues.exact_two_zero_facets {p : ℕ} {g : Fin (p + 2) → Fin p → ℝ}
    (hg : GenericSimplexValues g)
    (hex : ∃ lam : Fin (p + 2) → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (∑ i, lam i • g i = 0)) :
    ∃ k₁ k₂ : Fin (p + 2), k₁ ≠ k₂ ∧
      ∀ k : Fin (p + 2),
        (∃ lam : Fin (p + 2) → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
          (∑ i, lam i • g i = 0) ∧ lam k = 0) ↔ (k = k₁ ∨ k = k₂) := by
  obtain ⟨a, ha_nn, ha_sum, ha_zero⟩ := hex
  -- Construct a nonzero kernel vector `d : Fin (p + 2) → ℝ` with `∑ d = 0` and `∑ d i • g i = 0`.
  obtain ⟨μ, ⟨hμ_sum, hμ_zero⟩, _⟩ :=
    unique_affine_zero_on_facet (fun i : Fin (p + 1) => g ((0 : Fin (p + 2)).succAbove i))
      (hg.facet_aff 0)
  let b : Fin (p + 2) → ℝ := Fin.cons 0 μ
  have hb_sum : ∑ i, b i = 1 := by simp [b, Fin.sum_univ_succ, hμ_sum]
  have hb_zero : ∑ i, b i • g i = 0 := by
    rw [Fin.sum_univ_succ]; simp only [b, Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ]
    simpa [Fin.succAbove_zero] using hμ_zero
  -- Check if there exists a zero on facet `0`; either way pick a nonzero kernel direction `d`.
  have hex_d : ∃ d : Fin (p + 2) → ℝ, d ≠ 0 ∧ (∑ i, d i = 0) ∧ (∑ i, d i • g i = 0) := by
    -- Solve `∑_{j=0}^{p-1} ν_j (g(j+2) - g(1)) = -(g(0) - g(1))` using `facet_aff 0`.
    let w : Fin (p + 1) → Fin p → ℝ := fun i => g ((0 : Fin (p + 2)).succAbove i)
    let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of (fun i j => w j.succ i - w 0 i)
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hg.facet_aff 0)
    let ν : Fin p → ℝ := M⁻¹.mulVec (w 0 - g 0)
    have hMν : M.mulVec ν = w 0 - g 0 := by
      simp only [ν, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    let d : Fin (p + 2) → ℝ := Fin.cons 1 (Fin.cons (-1 - ∑ j : Fin p, ν j) ν)
    refine ⟨d, fun h => by have := congrFun h 0; simp [d] at this, ?_, ?_⟩
    · simp [d, Fin.sum_univ_succ]
    · ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_succ, d, Fin.cons_zero, Fin.cons_succ]
      have hi := congrFun hMν i
      simp only [M, w, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply,
        Fin.succAbove_zero, Fin.succ_zero_eq_one] at hi
      have hsum_eq : ∑ j : Fin p, ν j * (g j.succ.succ i - g 1 i) = g 1 i - g 0 i := by
        simpa [mul_comm] using hi
      rw [Fin.succ_zero_eq_one]
      have hexp : 1 * g 0 i + ((-1 - ∑ j : Fin p, ν j) * g 1 i + ∑ j : Fin p, ν j * g j.succ.succ i) =
          g 0 i - g 1 i + ∑ j : Fin p, ν j * (g j.succ.succ i - g 1 i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      rw [hexp, hsum_eq]; ring
  obtain ⟨d, hd_ne, hd_sum, hd_zero⟩ := hex_d
  -- The kernel is 1-dimensional: any `e` with `∑ e = 0, ∑ e i • g i = 0` is a scalar multiple of `d`.
  have hker_1d : ∀ e : Fin (p + 2) → ℝ, (∑ i, e i = 0) → (∑ i, e i • g i = 0) →
      ∃ t : ℝ, e = t • d := by
    intro e he_sum he_zero
    by_cases hd0 : d 0 = 0
    · -- If `d 0 = 0`, `d` is supported on facet 0, contradicting `facet_aff 0`!
      exfalso
      let d' : Fin (p + 1) → ℝ := fun j => d j.succ
      have hd'_sum : ∑ j, d' j = 0 := by
        have := hd_sum; rw [Fin.sum_univ_succ, hd0, zero_add] at this; exact this
      have hd'_zero : ∑ j, d' j • g j.succ = 0 := by
        have := hd_zero; rw [Fin.sum_univ_succ, hd0, zero_smul, zero_add] at this; exact this
      obtain ⟨_, _, huniq⟩ :=
        unique_affine_zero_on_facet (fun i : Fin (p + 1) => g ((0 : Fin (p + 2)).succAbove i))
          (hg.facet_aff 0)
      have heq := huniq (fun j => μ j + d' j)
        ⟨by rw [Finset.sum_add_distrib, hμ_sum, hd'_sum, add_zero],
         by simp_rw [add_smul, Finset.sum_add_distrib]
            have h1 : ∑ j : Fin (p + 1), μ j • g ((0 : Fin (p + 2)).succAbove j) = 0 := hμ_zero
            have h2 : ∑ j : Fin (p + 1), d' j • g ((0 : Fin (p + 2)).succAbove j) = 0 := by
              simpa [Fin.succAbove_zero] using hd'_zero
            rw [h1, h2, add_zero]⟩
      have hμ_eq := huniq μ ⟨hμ_sum, hμ_zero⟩
      have hd'0 : d' = 0 := by
        ext j; have := congrFun (heq.trans hμ_eq.symm) j
        change d' j = 0; linarith
      apply hd_ne; ext k
      refine Fin.cases hd0 (fun j => congrFun hd'0 j) k
    · refine ⟨e 0 / d 0, ?_⟩
      let r : Fin (p + 2) → ℝ := e - (e 0 / d 0) • d
      have hr0 : r 0 = 0 := by simp [r, div_mul_cancel₀ _ hd0]
      have hr_sum : ∑ i, r i = 0 := by
        simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, he_sum, hd_sum, mul_zero, sub_zero]
      have hr_zero : ∑ i, r i • g i = 0 := by
        simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
          Finset.sum_sub_distrib, ← Finset.smul_sum, he_zero, hd_zero, smul_zero, sub_zero]
      have hr_eq : r = 0 := by
        let r' : Fin (p + 1) → ℝ := fun j => r j.succ
        have hr'_sum : ∑ j, r' j = 0 := by
          have := hr_sum; rw [Fin.sum_univ_succ, hr0, zero_add] at this; exact this
        have hr'_zero : ∑ j, r' j • g j.succ = 0 := by
          have := hr_zero; rw [Fin.sum_univ_succ, hr0, zero_smul, zero_add] at this; exact this
        obtain ⟨_, _, huniq⟩ :=
          unique_affine_zero_on_facet (fun i : Fin (p + 1) => g ((0 : Fin (p + 2)).succAbove i))
            (hg.facet_aff 0)
        have h1 := huniq (fun j => μ j + r' j)
          ⟨by rw [Finset.sum_add_distrib, hμ_sum, hr'_sum, add_zero],
           by simp_rw [add_smul, Finset.sum_add_distrib]
              have ha1 : ∑ j : Fin (p + 1), μ j • g ((0 : Fin (p + 2)).succAbove j) = 0 := hμ_zero
              have ha2 : ∑ j : Fin (p + 1), r' j • g ((0 : Fin (p + 2)).succAbove j) = 0 := by
                simpa [Fin.succAbove_zero] using hr'_zero
              rw [ha1, ha2, add_zero]⟩
        have h2 := huniq μ ⟨hμ_sum, hμ_zero⟩
        ext k; refine Fin.cases hr0 (fun j => ?_) k
        have := congrFun (h1.trans h2.symm) j; change r j.succ = 0; linarith
      ext k; have := congrFun hr_eq k; simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at this ⊢; linarith
  -- Since `∑ d = 0` and `d ≠ 0`, `d` has both a positive and a negative entry.
  have hpos_ex : (Finset.univ.filter fun i : Fin (p + 2) => 0 < d i).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i, d i ≤ 0 := fun i => by
      by_contra hlt; push Not at hlt
      have : i ∈ Finset.univ.filter (fun j => 0 < d j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
    have hneg_zero : ∀ i, d i = 0 := fun i =>
      le_antisymm (hall i) (by
        by_contra hlt; push Not at hlt
        have := Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ _, hlt⟩
        simp [hd_sum] at this)
    exact hd_ne (funext hneg_zero)
  have hneg_ex : (Finset.univ.filter fun i : Fin (p + 2) => d i < 0).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i, 0 ≤ d i := fun i => by
      by_contra hlt; push Not at hlt
      have : i ∈ Finset.univ.filter (fun j => d j < 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
    have hpos_zero : ∀ i, d i = 0 := fun i =>
      le_antisymm (by
        by_contra hlt; push Not at hlt
        have := Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ _, hlt⟩
        simp [hd_sum] at this) (hall i)
    exact hd_ne (funext hpos_zero)
  let Spos := Finset.univ.filter fun i : Fin (p + 2) => 0 < d i
  let Sneg := Finset.univ.filter fun i : Fin (p + 2) => d i < 0
  -- Choose `k₁ ∈ Spos` maximizing `-a i / d i` (i.e. `t_min`), and `k₂ ∈ Sneg` minimizing `-a i / d i` (i.e. `t_max`).
  obtain ⟨k₁, hk₁_mem, hk₁_max⟩ := Spos.exists_max_image (fun i => -a i / d i) hpos_ex
  obtain ⟨k₂, hk₂_mem, hk₂_min⟩ := Sneg.exists_min_image (fun i => -a i / d i) hneg_ex
  have hk₁_pos : 0 < d k₁ := (Finset.mem_filter.mp hk₁_mem).2
  have hk₂_neg : d k₂ < 0 := (Finset.mem_filter.mp hk₂_mem).2
  have hk_ne : k₁ ≠ k₂ := fun h => by subst h; linarith
  set t1 : ℝ := -a k₁ / d k₁
  set t2 : ℝ := -a k₂ / d k₂
  have ht1_le0 : t1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha_nn k₁)) hk₁_pos.le
  have ht2_ge0 : 0 ≤ t2 := div_nonneg_of_nonpos (neg_nonpos.mpr (ha_nn k₂)) hk₂_neg.le
  -- Helper: any `a + t • d` is a valid affine zero, and nonnegative iff `t1 ≤ t ≤ t2`.
  have hline_nn : ∀ t : ℝ, (∀ i, 0 ≤ a i + t * d i) ↔ t1 ≤ t ∧ t ≤ t2 := fun t => by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := h k₁; exact (div_le_iff₀ hk₁_pos).mpr (by linarith)
      · have := h k₂; exact (le_div_iff_of_neg hk₂_neg).mpr (by linarith)
    · rintro ⟨ht1, ht2⟩ i
      by_cases hp : 0 < d i
      · have hi : -a i / d i ≤ t1 := hk₁_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        have := (div_le_iff₀ hp).mp (hi.trans ht1); linarith
      · by_cases hn : d i < 0
        · have hi : t2 ≤ -a i / d i := hk₂_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          have := (le_div_iff_of_neg hn).mp (ht2.trans hi); linarith
        · have : d i = 0 := by linarith
          rw [this, mul_zero, add_zero]; exact ha_nn i
  have hline_valid : ∀ t : ℝ, (∑ i, (a + t • d) i = 1) ∧ (∑ i, (a + t • d) i • g i = 0) := fun t => by
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ha_sum, hd_sum, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, ha_zero, hd_zero, smul_zero, add_zero]
  refine ⟨k₁, k₂, hk_ne, fun k => ?_⟩
  constructor
  · rintro ⟨lam, hlam_nn, hlam_sum, hlam_zero, hlam_k⟩
    obtain ⟨t, ht_eq⟩ := hker_1d (lam - a)
      (by simp [Pi.sub_apply, Finset.sum_sub_distrib, hlam_sum, ha_sum])
      (by simp [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hlam_zero, ha_zero])
    have hlam_eq : lam = a + t • d := by
      ext i; have := congrFun ht_eq i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at this ⊢; linarith
    have ht_bds : t1 ≤ t ∧ t ≤ t2 := (hline_nn t).mp fun i => by
      have := hlam_nn i; rw [hlam_eq] at this; exact this
    have hk_eq0 : a k + t * d k = 0 := by
      have := congrFun hlam_eq k; simp only [hlam_k, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    have hdt_ne : d k ≠ 0 := by
      intro hd0; rw [hd0, mul_zero, add_zero] at hk_eq0
      -- Then `a k = 0`, so `a` is already on facet `k` AND `lam` is on facet `k`, giving `a = lam`
      -- and hence `t * d = 0`, so `t = 0`... wait: if `d k = 0`, then `t1 < 0 < t2` gives a zero
      -- on facet `k` for ALL `t ∈ [t1, t2]`, contradicting uniqueness on facet `k`!
      have h1 := hline_valid t1
      have h2 := hline_valid t2
      have h1_nn : ∀ i, 0 ≤ (a + t1 • d) i := (hline_nn t1).mpr ⟨le_rfl, ht1_le0.trans ht2_ge0⟩
      have h2_nn : ∀ i, 0 ≤ (a + t2 • d) i := (hline_nn t2).mpr ⟨ht1_le0.trans ht2_ge0, le_rfl⟩
      have h1_k : (a + t1 • d) k = 0 := by simp [hd0, hk_eq0]
      have h2_k : (a + t2 • d) k = 0 := by simp [hd0, hk_eq0]
      obtain ⟨_, _, huniq⟩ :=
        unique_affine_zero_on_facet (fun i : Fin (p + 1) => g (k.succAbove i)) (hg.facet_aff k)
      have he1 := huniq (fun i => (a + t1 • d) (k.succAbove i))
        ⟨by rw [← h1.1, Fin.sum_univ_succAbove _ k, h1_k, zero_add],
         by rw [← h1.2, Fin.sum_univ_succAbove _ k, h1_k, zero_smul, zero_add]⟩
      have he2 := huniq (fun i => (a + t2 • d) (k.succAbove i))
        ⟨by rw [← h2.1, Fin.sum_univ_succAbove _ k, h2_k, zero_add],
         by rw [← h2.2, Fin.sum_univ_succAbove _ k, h2_k, zero_smul, zero_add]⟩
      have h12 : a + t1 • d = a + t2 • d := by
        ext i; by_cases hik : i = k
        · subst hik; rw [h1_k, h2_k]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          exact congrFun (he1.trans he2.symm) j
      have ht12 : t1 = t2 := by
        have := congrFun h12 k₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        nlinarith [hk₁_pos]
      -- If `t1 = t2 = 0`, then `a k₁ = 0` AND `a k = 0` (`k ≠ k₁`), violating `facet_zero_strict_pos`!
      have ht1_0 : t1 = 0 := by linarith
      have hak1 : a k₁ = 0 := by
        have : -a k₁ / d k₁ = 0 := ht1_0
        have := (div_eq_zero_iff.mp this).resolve_right hk₁_pos.ne'
        linarith
      have hk1_ne_k : k₁ ≠ k := fun h => by subst h; linarith
      have := hg.facet_zero_strict_pos ha_nn ha_sum ha_zero hk_eq0 hk1_ne_k
      linarith
    rcases lt_or_gt_of_ne hdt_ne with hdn | hdp
    · right
      have ht_eq2 : t = t2 := by
        have h1 : t = -a k / d k := eq_div_of_mul_eq hdn.ne (by linarith)
        have h2 : t2 ≤ -a k / d k := hk₂_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdn⟩)
        linarith [ht_bds.2]
      by_contra hk_ne2
      have hlam_k2 : lam k₂ = 0 := by
        rw [hlam_eq, ht_eq2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t2]
        rw [div_mul_cancel₀ _ hk₂_neg.ne]; ring
      have := hg.facet_zero_strict_pos hlam_nn hlam_sum hlam_zero hlam_k (Ne.symm hk_ne2)
      linarith
    · left
      have ht_eq1 : t = t1 := by
        have h1 : t = -a k / d k := eq_div_of_mul_eq hdp.ne' (by linarith)
        have h2 : -a k / d k ≤ t1 := hk₁_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdp⟩)
        linarith [ht_bds.1]
      by_contra hk_ne1
      have hlam_k1 : lam k₁ = 0 := by
        rw [hlam_eq, ht_eq1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t1]
        rw [div_mul_cancel₀ _ hk₁_pos.ne']; ring
      have := hg.facet_zero_strict_pos hlam_nn hlam_sum hlam_zero hlam_k (Ne.symm hk_ne1)
      linarith
  · rintro (rfl | rfl)
    · refine ⟨a + t1 • d, (hline_nn t1).mpr ⟨le_rfl, ht1_le0.trans ht2_ge0⟩,
        (hline_valid t1).1, (hline_valid t1).2, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t1]
      rw [div_mul_cancel₀ _ hk₁_pos.ne']; ring
    · refine ⟨a + t2 • d, (hline_nn t2).mpr ⟨ht1_le0.trans ht2_ge0, le_rfl⟩,
        (hline_valid t2).1, (hline_valid t2).2, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t2]
      rw [div_mul_cancel₀ _ hk₂_neg.ne]; ring

end DirichletHalfOrder