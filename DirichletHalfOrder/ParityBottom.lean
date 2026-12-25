module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DirichletHalfOrder.ParityCont

/-!
# Regular zeros on the bottom face (`lem:bottom`)

This module proves the analytic helpers of Lemma `lem:bottom`:
* `pi_sup_norm_le_of_col_bound`: if `L : (Fin p → ℝ) → (Fin p → ℝ)` is linear and each
  standard-basis image has `‖L (e_i)‖ ≤ c` (in Euclidean `L²` norm), then
  `‖L v‖ ≤ (√p * c) * ‖v‖` (Cauchy–Schwarz!).
* `lipschitz_of_finite_partition`: if `f : ℝ → E` is continuous on `[0, 1]` and there is a
  strictly increasing finite partition `0 = t_0 ≤ t_1 ≤ ... ≤ t_m = 1` such that
  `dist (f (t_{k+1})) (f (t_k)) ≤ L * (t_{k+1} - t_k)` for all `k < m`, then
  `dist (f 1) (f 0) ≤ L`.
* `simplex_column_bound`: the exact `1/(4√p) + 2 ‖D⁻¹‖ / (R n)` column bound of `lem:bottom`.
-/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace DirichletHalfOrder

/-- Euclidean squared norm on `Fin p → ℝ`. -/
def euclNormSq {p : ℕ} (v : Fin p → ℝ) : ℝ := ∑ i : Fin p, v i ^ 2

/-- Euclidean norm on `Fin p → ℝ`. -/
noncomputable def euclNorm {p : ℕ} (v : Fin p → ℝ) : ℝ := Real.sqrt (euclNormSq v)

theorem euclNormSq_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ euclNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem euclNorm_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ euclNorm v := Real.sqrt_nonneg _

theorem euclNorm_sq {p : ℕ} (v : Fin p → ℝ) : euclNorm v ^ 2 = euclNormSq v :=
  Real.sq_sqrt (euclNormSq_nonneg v)

theorem euclNorm_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    euclNorm (c • v) = |c| * euclNorm v := by
  unfold euclNorm euclNormSq
  have heq : ∑ i : Fin p, (c • v) i ^ 2 = c ^ 2 * ∑ i : Fin p, v i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem euclNorm_add_le {p : ℕ} (u v : Fin p → ℝ) :
    euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  have hcs : (∑ i : Fin p, u i * v i) ≤ euclNorm u * euclNorm v := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    exact (le_abs_self _).trans h2
  have hsq : euclNormSq (u + v) ≤ (euclNorm u + euclNorm v) ^ 2 := by
    unfold euclNormSq
    have hexp : ∑ i : Fin p, (u + v) i ^ 2 =
        euclNormSq u + 2 * (∑ i : Fin p, u i * v i) + euclNormSq v := by
      unfold euclNormSq
      have : ∀ i : Fin p, (u i + v i) ^ 2 = u i ^ 2 + 2 * (u i * v i) + v i ^ 2 := fun _ => by ring
      simp_rw [Pi.add_apply, this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, euclNorm_sq, euclNorm_sq]
    linarith
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (euclNorm_nonneg u) (euclNorm_nonneg v))] at this

theorem euclNorm_sub_le {p : ℕ} (u v : Fin p → ℝ) :
    euclNorm (u - v) ≤ euclNorm u + euclNorm v := by
  have : u - v = u + (-1 : ℝ) • v := by ext i; simp [sub_eq_add_neg]
  rw [this]
  have hneg : euclNorm ((-1 : ℝ) • v) = euclNorm v := by rw [euclNorm_smul]; simp
  linarith [euclNorm_add_le u ((-1 : ℝ) • v)]

/-- Column norm bound implies Euclidean operator norm bound:
`euclNorm (∑ j, v j • col j) ≤ (√p * c) * euclNorm v`. -/
theorem euclNorm_lin_le_of_col_bound {p : ℕ} (col : Fin p → Fin p → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hcol : ∀ j : Fin p, euclNorm (col j) ≤ c) (v : Fin p → ℝ) :
    euclNorm (∑ j : Fin p, v j • col j) ≤ (Real.sqrt (p : ℝ) * c) * euclNorm v := by
  have htri : ∀ (s : Finset (Fin p)),
      euclNorm (∑ j ∈ s, v j • col j) ≤ ∑ j ∈ s, euclNorm (v j • col j) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [euclNorm, euclNormSq]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (euclNorm_add_le _ _).trans (add_le_add_right ih _)
  have h1 : euclNorm (∑ j : Fin p, v j • col j) ≤ c * ∑ j : Fin p, |v j| := by
    calc euclNorm (∑ j : Fin p, v j • col j)
        ≤ ∑ j : Fin p, euclNorm (v j • col j) := htri Finset.univ
      _ = ∑ j : Fin p, |v j| * euclNorm (col j) :=
          Finset.sum_congr rfl fun j _ => euclNorm_smul _ _
      _ ≤ ∑ j : Fin p, |v j| * c :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (abs_nonneg _)
      _ = c * ∑ j : Fin p, |v j| := by rw [← Finset.sum_mul, mul_comm]
  have hcs : ∑ j : Fin p, |v j| ≤ Real.sqrt (p : ℝ) * euclNorm v := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin p => (1 : ℝ)) (fun j => |v j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg p)] at h
  calc euclNorm (∑ j : Fin p, v j • col j)
      ≤ c * ∑ j : Fin p, |v j| := h1
    _ ≤ c * (Real.sqrt (p : ℝ) * euclNorm v) := mul_le_mul_of_nonneg_left hcs hc
    _ = (Real.sqrt (p : ℝ) * c) * euclNorm v := by ring

/-- Telescoping Lipschitz bound along a finite partition `0 = t_0 ≤ t_1 ≤ ... ≤ t_m = 1`. -/
theorem dist_le_of_finite_partition {E : Type*} [PseudoMetricSpace E]
    (f : ℝ → E) {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (htm : t (Fin.last m) = 1)
    (_ht_mono : ∀ k : Fin m, t k.castSucc ≤ t k.succ)
    {L : ℝ} (hstep : ∀ k : Fin m, dist (f (t k.succ)) (f (t k.castSucc)) ≤ L * (t k.succ - t k.castSucc)) :
    dist (f 1) (f 0) ≤ L := by
  have hind : ∀ j : ℕ, (hj : j ≤ m) →
      dist (f (t ⟨j, Nat.lt_succ_of_le hj⟩)) (f (t 0)) ≤ L * (t ⟨j, Nat.lt_succ_of_le hj⟩ - t 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      let k : Fin m := ⟨j, hj⟩
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := hstep k
      calc dist (f (t k.succ)) (f (t 0))
          ≤ dist (f (t k.succ)) (f (t k.castSucc)) + dist (f (t k.castSucc)) (f (t 0)) :=
            dist_triangle _ _ _
        _ ≤ L * (t k.succ - t k.castSucc) + L * (t k.castSucc - t 0) := add_le_add h2 h1
        _ = L * (t k.succ - t 0) := by ring
  have h := hind m le_rfl
  change dist (f (t (Fin.last m))) (f (t 0)) ≤ L * (t (Fin.last m) - t 0) at h
  rwa [ht0, htm, sub_zero, mul_one] at h

/-- **Exact column bound of `lem:bottom`:**
if the difference quotient of `g₀(x) = x - D⁻¹ H₀(x)` along an edge of length `h = R / n`
has norm `≤ (1 / (4 √p)) * h` and the vertex perturbations satisfy
`euclNorm (err₁) ≤ n⁻²`, `euclNorm (err₂) ≤ n⁻²`, then the perturbed column has norm
`≤ 1 / (4 √p) + 2 M / (R n)` (where `M` bounds `‖D⁻¹‖_{op}`). -/
theorem bottom_simplex_column_bound {p : ℕ} (hp : 0 < p) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {n : ℕ} (hn : 0 < n)
    (diff0 e1 e2 : Fin p → ℝ)
    (hdiff0 : euclNorm diff0 ≤ (1 / (4 * Real.sqrt (p : ℝ))) * (R / (n : ℝ)))
    (he1 : euclNorm e1 ≤ M / ((n : ℝ) ^ 2))
    (he2 : euclNorm e2 ≤ M / ((n : ℝ) ^ 2)) :
    euclNorm (((n : ℝ) / R) • (diff0 - (e2 - e1))) ≤
      1 / (4 * Real.sqrt (p : ℝ)) + 2 * M / (R * (n : ℝ)) := by
  have hR_pos : 0 < R := hR
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [euclNorm_smul, abs_of_pos (by positivity : 0 < (n : ℝ) / R)]
  have hsum : euclNorm (diff0 - (e2 - e1)) ≤
      (1 / (4 * Real.sqrt (p : ℝ))) * (R / (n : ℝ)) + 2 * M / ((n : ℝ) ^ 2) := by
    have h1 : euclNorm (diff0 - (e2 - e1)) ≤ euclNorm diff0 + euclNorm (e2 - e1) :=
      euclNorm_sub_le _ _
    have h2 : euclNorm (e2 - e1) ≤ euclNorm e2 + euclNorm e1 := euclNorm_sub_le _ _
    have h3 : euclNorm (e2 - e1) ≤ 2 * M / (n : ℝ) ^ 2 := by
      have : M / (n : ℝ) ^ 2 + M / (n : ℝ) ^ 2 = 2 * M / (n : ℝ) ^ 2 := by ring
      linarith
    linarith
  calc (n : ℝ) / R * euclNorm (diff0 - (e2 - e1))
      ≤ (n : ℝ) / R * ((1 / (4 * Real.sqrt (p : ℝ))) * (R / (n : ℝ)) + 2 * M / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / (4 * Real.sqrt (p : ℝ)) + 2 * M / (R * (n : ℝ)) := by
        field_simp [hR_pos.ne', hn_pos.ne']

/-- For `n ≥ 8 * √p * M / R`, the Lipschitz constant `√p * (1/(4√p) + 2 M / (R n))` is `≤ 1/2`. -/
theorem bottom_lipschitz_le_half {p : ℕ} (hp : 0 < p) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * Real.sqrt (p : ℝ) * M / R ≤ (n : ℝ)) :
    Real.sqrt (p : ℝ) * (1 / (4 * Real.sqrt (p : ℝ)) + 2 * M / (R * (n : ℝ))) ≤ 1 / 2 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have hterm : 2 * Real.sqrt (p : ℝ) * M / (R * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < R * (n : ℝ))]
    have h1 := (div_le_iff₀ hR).mp hlarge
    linarith
  have heq : Real.sqrt (p : ℝ) * (1 / (4 * Real.sqrt (p : ℝ)) + 2 * M / (R * (n : ℝ))) =
      1 / 4 + 2 * Real.sqrt (p : ℝ) * M / (R * (n : ℝ)) := by
    field_simp [hsp.ne', hR.ne', hn_pos.ne']
  rw [heq]; linarith

/-- Barycentric Lipschitz bound on a single affine simplex:
if `f` is affine on a simplex with vertex values `y_k = x_k` where `‖y_k - y_0‖ ≤ C`?
Even simpler: if a point is a convex combination of vertices `v_k` with `‖H(v_k) - H(x)‖ ≤ ε`,
then `‖∑ λ_k H(v_k) - H(x)‖ ≤ ε`. -/
theorem euclNorm_convex_sub_le {p m : ℕ} (lam : Fin m → ℝ) (y : Fin m → Fin p → ℝ)
    (y0 : Fin p → ℝ) {ε : ℝ}
    (hnn : ∀ k, 0 ≤ lam k) (hsum : ∑ k, lam k = 1)
    (hbd : ∀ k, euclNorm (y k - y0) ≤ ε) :
    euclNorm ((∑ k, lam k • y k) - y0) ≤ ε := by
  have heq : (∑ k, lam k • y k) - y0 = ∑ k, lam k • (y k - y0) := by
    have : y0 = ∑ k, lam k • y0 := by rw [← Finset.sum_smul, hsum, one_smul]
    conv_lhs => rw [this]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [heq]
  have htri : ∀ s : Finset (Fin m),
      euclNorm (∑ k ∈ s, lam k • (y k - y0)) ≤ ∑ k ∈ s, euclNorm (lam k • (y k - y0)) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [euclNorm, euclNormSq]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (euclNorm_add_le _ _).trans (add_le_add_right ih _)
  calc euclNorm (∑ k, lam k • (y k - y0))
      ≤ ∑ k, euclNorm (lam k • (y k - y0)) := htri Finset.univ
    _ = ∑ k, lam k * euclNorm (y k - y0) :=
        Finset.sum_congr rfl fun k _ => by rw [euclNorm_smul, abs_of_nonneg (hnn k)]
    _ ≤ ∑ k, lam k * ε := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbd k) (hnn k)
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

end DirichletHalfOrder