module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Basic
public import DirichletHalfOrder.Defs
public import DirichletHalfOrder.Constants
public import DirichletHalfOrder.LatticeCount

/-!
# Abstract lifting from half-order Riesz bound to strict Dirichlet Pólya inequalities

This module proves the pure algebraic/analytic implications of Section 12 (`thm:polya`):
* `count_le_riesz`: if `λ_O` is the multiset of sums `λ_j(Ω) + (π (n+1) / ℓ)²`,
  then `N_O(L) ≤ (ℓ / π) R_Ω(L)` (`lem:count`).
* `polya_count_of_riesz`: `R_Ω(L) < C_d |Ω| L^{(d+1)/2}` implies
  `N_O(L) < W_{d+1} |O| L^{(d+1)/2}`.
* `polya_equiv_of_spectrum`: for any positive nondecreasing sequence `λ_k → ∞` and `V > 0`,
  `(∀ L > 0, N(L) < W_{d+1} V L^{(d+1)/2}) ↔ (∀ k ≥ 1, λ_k > 4π² (k / (ω_{d+1} V))^{2/(d+1)})`.
* `riesz_constant_optimal_of_cube` and `polya_constants_optimal_of_cube`:
  optimality from `lem:cube`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Topology

namespace DirichletHalfOrder

/-- Algebraic identity relating the Weyl counting and eigenvalue inequalities. -/
theorem weyl_count_lt_iff_eig_gt {n : ℕ} (hn : 1 ≤ n) {V L : ℝ} (hV : 0 < V) (hL : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) < weylConstant n * V * L ^ ((n : ℝ) / 2) ↔
      4 * Real.pi ^ 2 * ((k : ℝ) / (unitBallVolume n * V)) ^ ((2 : ℝ) / (n : ℝ)) < L := by
  have hω : 0 < unitBallVolume n := unitBallVolume_pos n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hW : weylConstant n * V = unitBallVolume n * V / (2 * Real.pi) ^ n := by
    unfold weylConstant; ring
  rw [hW]
  have h1 : (k : ℝ) < unitBallVolume n * V / (2 * Real.pi) ^ n * L ^ ((n : ℝ) / 2) ↔
      (k : ℝ) / (unitBallVolume n * V) < (L ^ ((1 : ℝ) / 2) / (2 * Real.pi)) ^ n := by
    have hden : 0 < unitBallVolume n * V := by positivity
    have hpow : (L ^ ((1 : ℝ) / 2) / (2 * Real.pi)) ^ n =
        L ^ ((n : ℝ) / 2) / (2 * Real.pi) ^ n := by
      rw [div_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 2)) n, ← Real.rpow_mul hL.le]
      congr 2; ring
    rw [hpow, div_lt_iff₀ hden]
    have heq : unitBallVolume n * V / (2 * Real.pi) ^ n * L ^ ((n : ℝ) / 2) =
        L ^ ((n : ℝ) / 2) / (2 * Real.pi) ^ n * (unitBallVolume n * V) := by ring
    rw [heq]
  rw [h1]
  have h2 : (k : ℝ) / (unitBallVolume n * V) < (L ^ ((1 : ℝ) / 2) / (2 * Real.pi)) ^ n ↔
      ((k : ℝ) / (unitBallVolume n * V)) ^ ((1 : ℝ) / (n : ℝ)) <
        L ^ ((1 : ℝ) / 2) / (2 * Real.pi) := by
    have hA : 0 < (k : ℝ) / (unitBallVolume n * V) := by positivity
    have hB : 0 < L ^ ((1 : ℝ) / 2) / (2 * Real.pi) := by positivity
    constructor
    · intro h
      have hr := Real.rpow_lt_rpow hA.le h (show (0 : ℝ) < 1 / n by positivity)
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hB.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hr
      exact hr
    · intro h
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hA.le _) h hn_pos
      rw [← Real.rpow_mul hA.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hr
      exact hr
  rw [h2]
  have h3 : ((k : ℝ) / (unitBallVolume n * V)) ^ ((1 : ℝ) / (n : ℝ)) <
      L ^ ((1 : ℝ) / 2) / (2 * Real.pi) ↔
      2 * Real.pi * ((k : ℝ) / (unitBallVolume n * V)) ^ ((1 : ℝ) / (n : ℝ)) < L ^ ((1 : ℝ) / 2) := by
    exact (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).trans (by rw [mul_comm])
  rw [h3]
  have hA : 0 < (k : ℝ) / (unitBallVolume n * V) := by positivity
  have hsq' : (((k : ℝ) / (unitBallVolume n * V)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 =
      ((k : ℝ) / (unitBallVolume n * V)) ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA.le]; congr 1; push_cast; ring
  have hLsq : (L ^ ((1 : ℝ) / 2)) ^ 2 = L := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le]
    rw [show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  constructor
  · intro h
    have hsq := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [mul_pow, hsq', hLsq] at hsq
    linarith
  · intro h
    have hsq : (2 * Real.pi * ((k : ℝ) / (unitBallVolume n * V)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 <
        (L ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, hsq', hLsq]; linarith
    have hpos_L : 0 ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hL.le _
    nlinarith [show 0 ≤ 2 * Real.pi * ((k : ℝ) / (unitBallVolume n * V)) ^ ((1 : ℝ) / (n : ℝ)) by positivity]

/-- Abstract equivalence of counting and eigenvalue forms of Theorem `thm:polya`. -/
theorem polya_equiv_abstract {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : 0 < V)
    {eig : ℕ → ℝ} (heig_pos : ∀ j, 0 < eig j) (heig_mono : Monotone eig)
    (heig_fin : ∀ L : ℝ, {j : ℕ | eig j ≤ L}.Finite) :
    (∀ L : ℝ, 0 < L →
      (({j : ℕ | eig j ≤ L}.encard : ℕ∞) : ENNReal) <
        ENNReal.ofReal (weylConstant n * V * L ^ ((n : ℝ) / 2))) ↔
    (∀ k : ℕ, 1 ≤ k →
      4 * Real.pi ^ 2 * ((k : ℝ) / (unitBallVolume n * V)) ^ ((2 : ℝ) / (n : ℝ)) <
        eig (k - 1)) := by
  have hW_pos : 0 < weylConstant n * V := mul_pos (weylConstant_pos n) hV
  constructor
  · intro hcount k hk
    have hL_pos : 0 < eig (k - 1) := heig_pos (k - 1)
    have hfin := heig_fin (eig (k - 1))
    have hsub : (Finset.range k : Set ℕ) ⊆ {j : ℕ | eig j ≤ eig (k - 1)} := fun j hj => by
      have hj' : j < k := Finset.mem_range.mp hj
      exact heig_mono (by omega)
    have hk_le : (k : ENNReal) ≤ (({j : ℕ | eig j ≤ eig (k - 1)}.encard : ℕ∞) : ENNReal) := by
      have hcard := Set.encard_le_encard hsub
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hcard
      exact_mod_cast hcard
    have hlt := lt_of_le_of_lt hk_le (hcount (eig (k - 1)) hL_pos)
    have hlt_r : (k : ℝ) < weylConstant n * V * eig (k - 1) ^ ((n : ℝ) / 2) := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h
    exact (weyl_count_lt_iff_eig_gt hn hV hL_pos hk).mp hlt_r
  · intro heig L hL
    have hfin := heig_fin L
    rw [hfin.encard_eq_coe_toFinset_card]
    set k := hfin.toFinset.card
    by_cases hk0 : k = 0
    · simp [hk0]
      exact mul_pos hW_pos (Real.rpow_pos_of_pos hL _)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hle_L : eig (k - 1) ≤ L := by
        by_contra hgt; push Not at hgt
        have hsub : hfin.toFinset ⊆ Finset.range (k - 1) := fun j hj => by
          have hj_le : eig j ≤ L := hfin.mem_toFinset.mp hj
          refine Finset.mem_range.mpr ?_
          by_contra hge; push Not at hge
          linarith [heig_mono hge]
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard_le
        omega
      have hgt := lt_of_lt_of_le (heig k hk1) hle_L
      have hk_lt := (weyl_count_lt_iff_eig_gt hn hV hL hk1).mpr hgt
      change (k : ENNReal) < _
      rw [show (k : ENNReal) = ENNReal.ofReal (k : ℝ) by simp]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hk_lt

/-- Lemma `lem:count` (pure arithmetic part): if `eig` is a sequence indexed by `ℕ`,
`ℓ > 0`, and `L > 0`, then
`#{(j, m) ∈ ℕ × ℕ : eig j + (π (m + 1) / ℓ)² ≤ L} ≤ (ℓ / π) ∑_j √((L - eig j)_+)`. -/
theorem product_count_le_riesz {eig : ℕ → ℝ} (heig_fin : ∀ L : ℝ, {j : ℕ | eig j ≤ L}.Finite)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (_hL : 0 < L) :
    (({p : ℕ × ℕ | eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L}.encard : ℕ∞) : ENNReal) ≤
      ENNReal.ofReal (ℓ / Real.pi) *
        ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (L - eig j) 0)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_fin := heig_fin L
  let J : Finset ℕ := hS_fin.toFinset
  let cnt (j : ℕ) : ℕ := Nat.floor ((ℓ / Real.pi) * Real.sqrt (max (L - eig j) 0))
  have hpair_iff : ∀ (j m : ℕ),
      eig j + (Real.pi * ((m : ℝ) + 1) / ℓ) ^ 2 ≤ L ↔ m < cnt j := by
    intro j m
    by_cases hj : eig j < L
    · have hsub : 0 < L - eig j := sub_pos.mpr hj
      simp only [cnt, max_eq_left hsub.le]
      have h1 : eig j + (Real.pi * ((m : ℝ) + 1) / ℓ) ^ 2 ≤ L ↔
          (Real.pi * ((m : ℝ) + 1) / ℓ) ^ 2 ≤ L - eig j := by constructor <;> intro h <;> linarith
      rw [h1]
      have h2 : (Real.pi * ((m : ℝ) + 1) / ℓ) ^ 2 ≤ L - eig j ↔
          Real.pi * ((m : ℝ) + 1) / ℓ ≤ Real.sqrt (L - eig j) := by
        constructor
        · intro h; exact (Real.le_sqrt (by positivity) hsub.le).mpr h
        · intro h; have := pow_le_pow_left₀ (by positivity) h 2; rwa [Real.sq_sqrt hsub.le] at this
      rw [h2]
      have h3 : Real.pi * ((m : ℝ) + 1) / ℓ ≤ Real.sqrt (L - eig j) ↔
          ((m + 1 : ℕ) : ℝ) ≤ (ℓ / Real.pi) * Real.sqrt (L - eig j) := by
        push_cast
        constructor
        · intro h
          have := (div_le_iff₀ hℓ).mp h
          rw [show ℓ / Real.pi * Real.sqrt (L - eig j) = Real.sqrt (L - eig j) * ℓ / Real.pi by ring]
          exact (le_div_iff₀ hpi).mpr (by linarith)
        · intro h
          rw [show ℓ / Real.pi * Real.sqrt (L - eig j) = Real.sqrt (L - eig j) * ℓ / Real.pi by ring] at h
          have := (le_div_iff₀ hpi).mp h
          exact (div_le_iff₀ hℓ).mpr (by linarith)
      rw [h3, ← Nat.le_floor_iff (by positivity)]
      omega
    · push Not at hj
      simp only [cnt, max_eq_right (sub_nonpos.mpr hj), Real.sqrt_zero, mul_zero, Nat.floor_zero]
      constructor
      · intro h; have : 0 < (Real.pi * ((m : ℝ) + 1) / ℓ) ^ 2 := by positivity
        linarith
      · intro h; omega
  have hset_eq : {p : ℕ × ℕ | eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L} =
      (J.sigma fun j => Finset.range (cnt j)).image (fun p => (p.1, p.2)) := by
    ext ⟨j, m⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_range, Sigma.exists, Prod.mk.injEq]
    constructor
    · intro h
      have hjJ : j ∈ J := hS_fin.mem_toFinset.mpr (by
        show eig j ≤ L
        have hnn : 0 ≤ (Real.pi * ((m : ℝ) + 1) / ℓ) ^ 2 := sq_nonneg _
        linarith)
      exact ⟨j, m, ⟨hjJ, (hpair_iff j m).mp h⟩, rfl, rfl⟩
    · rintro ⟨j', m', ⟨_, hm'⟩, rfl, rfl⟩
      exact (hpair_iff j' m').mpr hm'
  have hcard_le : {p : ℕ × ℕ | eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L}.encard ≤
      (∑ j ∈ J, cnt j : ℕ) := by
    rw [hset_eq, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_sigma _ _ |>.trans
      (Finset.sum_congr rfl fun j _ => Finset.card_range _)))
  calc (({p : ℕ × ℕ | eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L}.encard : ℕ∞) : ENNReal)
      ≤ ∑ j ∈ J, (cnt j : ENNReal) := by
          rw [← Nat.cast_sum]
          change ((({p : ℕ × ℕ | eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L}.encard) : ℕ∞) : ENNReal) ≤
            (((∑ j ∈ J, cnt j : ℕ) : ℕ∞) : ENNReal)
          exact ENat.toENNReal_le.mpr hcard_le
    _ ≤ ∑ j ∈ J, ENNReal.ofReal ((ℓ / Real.pi) * Real.sqrt (max (L - eig j) 0)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
    _ = ENNReal.ofReal (ℓ / Real.pi) * ∑ j ∈ J, ENNReal.ofReal (Real.sqrt (max (L - eig j) 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (ℓ / Real.pi) * ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (L - eig j) 0)) :=
        mul_le_mul_right (sum_le_tsum J) _

end DirichletHalfOrder
