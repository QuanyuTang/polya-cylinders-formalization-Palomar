module

public import Mathlib
public import DirichletHalfOrder.Main
public import DirichletHalfOrder.ProductCubes
public import NeumannHalfOrder.Constants
public import NeumannHalfOrder.DimensionOne
public import NeumannHalfOrder.Slice
public import NeumannHalfOrder.Cylinder
public import PolyaCylinders.Defs
public import PolyaCylinders.CoordSwap
public import PolyaCylinders.OpenCubeLip
public import PolyaCylinders.NeumannCompactH1

/-!
# Main theorems for Pólya's conjecture on products `(0, a) × Ω`

Proves all six theorems stated in `Challenge.lean`:
1. `PolyaCylinders.theorem_cylinder` (Theorem `cylinder`)
2. `PolyaCylinders.theorem_half` (Theorem `half`)
3. `PolyaCylinders.strict_polya_cylinder_dirichlet`
4. `PolyaCylinders.strict_dirichlet_half_order_riesz`
5. `PolyaCylinders.strict_dirichlet_half_order_riesz_optimal`
6. `PolyaCylinders.strict_neumann_half_order_riesz_optimal`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Topology

namespace PolyaCylinders

/-- Compatibility of the sharp half-order Riesz constant between `DirichletHalfOrder`
and `NeumannHalfOrder`: `rieszConstant n = semiclassicalConstant (1 / 2) n`. -/
lemma rieszConstant_eq_semiclassicalConstant_half (n : ℕ) :
    DirichletHalfOrder.rieszConstant n = NeumannHalfOrder.semiclassicalConstant (1 / 2) n := by
  have h1 := NeumannHalfOrder.semiclassicalConstant_half n
  have h2 := NeumannHalfOrder.semiclassicalConstant_zero (n + 1)
  rw [h1, h2]
  rfl

/-- Compatibility of `unitBallVolume` between `DirichletHalfOrder` and `NeumannHalfOrder`. -/
lemma unitBallVolume_eq (s : ℕ) :
    DirichletHalfOrder.unitBallVolume s = NeumannHalfOrder.unitBallVolume s := rfl

/-- Bounded connected open sets in `ℝ¹` are single bounded open intervals `(a, b)`. -/
lemma connected_open_bounded_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconn : IsConnected Ω) :
    ∃ (k : ℕ) (a b : Fin k → ℝ), 0 < k ∧ (∀ i, a i < b i) ∧
      Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      Ω = ⋃ i : Fin k, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (a i) (b i)} := by
  let S : Set ℝ := (fun x : EuclideanSpace ℝ (Fin 1) => x 0) '' Ω
  have hS_ne : S.Nonempty := hconn.nonempty.image _
  have hS_conn : IsConnected S := hconn.image _ (EuclideanSpace.proj 0).continuous.continuousOn
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hbdd.subset_ball 0
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hx
    exact (PiLp.norm_apply_le x 0).trans hnorm.le
  have hS_open : IsOpen S := by
    let e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph
    have heq : S = e ⁻¹' Ω := by
      ext t; constructor
      · rintro ⟨x, hx, rfl⟩
        have : e (x 0) = x := by ext i; fin_cases i; simp [e]
        rwa [Set.mem_preimage, this]
      · intro ht; exact ⟨e t, ht, by simp [e]⟩
    rw [heq]; exact hopen.preimage e.continuous
  have hS_bb : BddBelow S := hS_bdd.bddBelow
  have hS_ba : BddAbove S := hS_bdd.bddAbove
  set a : ℝ := sInf S
  set b : ℝ := sSup S
  have hS_eq : S = Set.Ioo a b := by
    ext t; constructor
    · intro ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open t ht
      have h1 : t - ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring,
          abs_neg, abs_of_pos (half_pos hε)]; linarith)
      have h2 : t + ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring,
          abs_of_pos (half_pos hε)]; linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hS_bb h1) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hS_ba h2)⟩
    · intro ⟨ht1, ht2⟩
      obtain ⟨u, hu, hut⟩ := (csInf_lt_iff hS_bb hS_ne).mp ht1
      obtain ⟨v, hv, htv⟩ := (lt_csSup_iff hS_ba hS_ne).mp ht2
      exact (IsPreconnected.ordConnected hS_conn.isPreconnected).out hu hv ⟨hut.le, htv.le⟩
  have hab : a < b := by
    obtain ⟨t, ht⟩ := hS_ne
    rw [hS_eq] at ht
    exact lt_trans ht.1 ht.2
  refine ⟨1, fun _ => a, fun _ => b, zero_lt_one, fun _ => hab,
    fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_const]
  constructor
  · intro hx; exact hS_eq ▸ ⟨x, hx, rfl⟩
  · intro hx
    rw [← hS_eq] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have : x = y := by ext i; fin_cases i; exact hxy.symm
    rwa [this]

/-- Strict Neumann half-order Riesz bound for any bounded domain with compact `H¹ ↪ L²`. -/
theorem strict_neumann_half_order_riesz_compact_H1 (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedDomainCompactH1 n Ω)
    (lam : ℝ) (hlam : 0 < lam) :
    ENNReal.ofReal (NeumannHalfOrder.semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
      lam ^ (((n : ℝ) + 1) / 2)) <
      NeumannHalfOrder.neumannRieszMean Ω lam := by
  by_cases hn1 : n = 1
  · subst hn1
    simpa using NeumannHalfOrder.half_order_dim_one_of_components
      (connected_open_bounded_dim_one hΩ.1 hΩ.2.1 hΩ.2.2.1) hlam
  · exact NeumannHalfOrder.half_order_dim_ge_two_of_open_bdd (by omega)
      hΩ.2.2.1.nonempty hΩ.1 hΩ.2.1 hlam

/-- **Dirichlet part of Theorem `half` under the weaker hypothesis.** -/
theorem strict_dirichlet_half_order_riesz (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    (lam : ℝ) (hlam : 0 < lam) :
    DirichletHalfOrder.dirichletRieszMean Ω lam <
      ENNReal.ofReal (NeumannHalfOrder.semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
        lam ^ (((n : ℝ) + 1) / 2)) := by
  rw [← rieszConstant_eq_semiclassicalConstant_half n]
  exact DirichletHalfOrder.strict_dirichlet_half_order_riesz n hn Ω hne hopen hfin lam hlam

/-- **Theorem `half` (strict two-sided half-order Riesz inequality).** -/
theorem theorem_half (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedDomainCompactH1 n Ω)
    (lam : ℝ) (hlam : 0 < lam) :
    DirichletHalfOrder.dirichletRieszMean Ω lam <
      ENNReal.ofReal (NeumannHalfOrder.semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
        lam ^ (((n : ℝ) + 1) / 2)) ∧
    ENNReal.ofReal (NeumannHalfOrder.semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
      lam ^ (((n : ℝ) + 1) / 2)) <
      NeumannHalfOrder.neumannRieszMean Ω lam :=
  ⟨strict_dirichlet_half_order_riesz n hn Ω hΩ.2.2.1.nonempty hΩ.1 hΩ.2.1.measure_lt_top lam hlam,
   strict_neumann_half_order_riesz_compact_H1 n hn Ω hΩ lam hlam⟩

/-- **Dirichlet part of Theorem `cylinder` under the weaker hypothesis.** -/
theorem strict_polya_cylinder_dirichlet (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    ENNReal.ofReal (4 * Real.pi ^ 2 *
      ((k : ℝ) / (NeumannHalfOrder.unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
        ((2 : ℝ) / ((n : ℝ) + 1))) <
      DirichletHalfOrder.dirichletEigenvalue (leftCylinder n a Ω) k := by
  rw [dirichletEigenvalue_leftCylinder_eq]
  have h := DirichletHalfOrder.strict_dirichlet_polya_cylinder_eigenvalue n hn Ω hne hopen hfin 0 a ha k hk
  have hvol : (volume (DirichletHalfOrder.cylinderWithBase n Ω 0 a)).toReal = a * (volume Ω).toReal := by
    rw [← volume_leftCylinder, volume_leftCylinder_neumann, NeumannHalfOrder.volume_cylinder Ω ha]
  rw [hvol, unitBallVolume_eq] at h
  simpa [mul_assoc] using h

/-- **Theorem `cylinder` (strict Pólya inequalities for products `(0, a) × Ω`).** -/
theorem theorem_cylinder (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedDomainCompactH1 n Ω)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    NeumannHalfOrder.neumannEigenvalue (leftCylinder n a Ω) k <
      ENNReal.ofReal (4 * Real.pi ^ 2 *
        ((k : ℝ) / (NeumannHalfOrder.unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
          ((2 : ℝ) / ((n : ℝ) + 1))) ∧
    ENNReal.ofReal (4 * Real.pi ^ 2 *
      ((k : ℝ) / (NeumannHalfOrder.unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
        ((2 : ℝ) / ((n : ℝ) + 1))) <
      DirichletHalfOrder.dirichletEigenvalue (leftCylinder n a Ω) k := by
  refine ⟨?_, strict_polya_cylinder_dirichlet n hn Ω hΩ.2.2.1.nonempty hΩ.1 hΩ.2.1.measure_lt_top a ha k hk⟩
  rw [neumannEigenvalue_leftCylinder_eq]
  set D := NeumannHalfOrder.cylinder n Ω a
  have hΩ_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hΩ.1.measure_pos volume hΩ.2.2.1.nonempty).ne' hΩ.2.1.measure_lt_top.ne
  have hD_vol : (volume D).toReal = a * (volume Ω).toReal := NeumannHalfOrder.volume_cylinder Ω ha
  have hω_pos : 0 < NeumannHalfOrder.unitBallVolume (n + 1) := NeumannHalfOrder.unitBallVolume_pos (n + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set Lk : ℝ := 4 * Real.pi ^ 2 *
    ((k : ℝ) / (NeumannHalfOrder.unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
      ((2 : ℝ) / ((n : ℝ) + 1))
  have hLk_pos : 0 < Lk := by positivity [Real.pi_pos]
  obtain ⟨B⟩ := exists_neumannEigenbasis_of_compact_H1 hn hΩ
  obtain ⟨⟨_, NB, _⟩, hcount_ge⟩ :=
    NeumannHalfOrder.cylinder_count_ge_riesz_of_eigenbasis hn hΩ.1 hΩ.2.1 B ha hLk_pos
  have h1 := strict_neumann_half_order_riesz_compact_H1 n hn Ω hΩ Lk hLk_pos
  have hident : NeumannHalfOrder.semiclassicalConstant 0 (n + 1) * (volume D).toReal *
      Lk ^ (((n : ℝ) + 1) / 2) = (k : ℝ) := by
    rw [NeumannHalfOrder.semiclassicalConstant_zero, hD_vol]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hpow : Lk ^ (((n : ℝ) + 1) / 2) =
        (2 * Real.pi) ^ (n + 1) *
          ((k : ℝ) / (NeumannHalfOrder.unitBallVolume (n + 1) * a * (volume Ω).toReal)) := by
      dsimp [Lk]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      · rw [show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
          ← Real.rpow_mul (by positivity)]
        have : (2 : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      · rw [← Real.rpow_mul (by positivity)]
        have : (2 : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / 2) = 1 := by field_simp [hn1]
        rw [this, Real.rpow_one]
    rw [hpow]
    have hpi_ne : (2 * Real.pi) ^ (n + 1) ≠ 0 := by positivity
    field_simp [hpi_ne, hω_pos.ne', ha.ne', hΩ_pos.ne']
  have hcnt : (k : ENNReal) < (NeumannHalfOrder.neumannCount D (ENNReal.ofReal Lk) : ENNReal) := by
    have hpos : 0 < a / Real.pi := by positivity
    calc (k : ENNReal)
        = ENNReal.ofReal (k : ℝ) := by simp
      _ = ENNReal.ofReal (NeumannHalfOrder.semiclassicalConstant 0 (n + 1) * (volume D).toReal *
            Lk ^ (((n : ℝ) + 1) / 2)) := by rw [hident]
      _ = ENNReal.ofReal (a / Real.pi) *
            ENNReal.ofReal (NeumannHalfOrder.semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
              Lk ^ (((n : ℝ) + 1) / 2)) := by
          rw [← ENNReal.ofReal_mul hpos.le, NeumannHalfOrder.semiclassicalConstant_half, hD_vol]
          congr 1; field_simp [Real.pi_pos.ne']
      _ < ENNReal.ofReal (a / Real.pi) * NeumannHalfOrder.neumannRieszMean Ω Lk :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top h1
      _ ≤ (NeumannHalfOrder.neumannCount D (ENNReal.ofReal Lk) : ENNReal) := hcount_ge
  have hcnt_enat : (k : ℕ∞) < NeumannHalfOrder.neumannCount D (ENNReal.ofReal Lk) := by
    exact_mod_cast hcnt
  have hmono : Monotone (NeumannHalfOrder.neumannEigenvalue D) := fun i j hij => by
    rw [NB.neumannEigenvalue_eq i, NB.neumannEigenvalue_eq j]
    exact ENNReal.ofReal_le_ofReal (NB.eig_mono hij)
  by_contra hge; push Not at hge
  have hsub : {j : ℕ | NeumannHalfOrder.neumannEigenvalue D j < ENNReal.ofReal Lk} ⊆
      (Finset.range k : Set ℕ) := by
    intro j hj; simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hkj; push Not at hkj
    exact not_lt_of_ge (hge.trans (hmono hkj)) hj
  have hle : NeumannHalfOrder.neumannCount D (ENNReal.ofReal Lk) ≤ (k : ℕ∞) := by
    calc NeumannHalfOrder.neumannCount D (ENNReal.ofReal Lk)
        ≤ ((Finset.range k : Set ℕ)).encard := Set.encard_le_encard hsub
      _ = (k : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact not_lt_of_ge hle hcnt_enat

/-- **Optimality of `L_{1/2, n}` for the Dirichlet half-order Riesz bound.** -/
theorem strict_dirichlet_half_order_riesz_optimal (n : ℕ) (hn : 1 ≤ n)
    (C : ℝ) (hC : C < NeumannHalfOrder.semiclassicalConstant (1 / 2) n) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (_ : Ω.Nonempty) (_ : IsOpen Ω) (_ : volume Ω < ⊤)
      (lam : ℝ) (_ : 0 < lam),
      ENNReal.ofReal (C * (volume Ω).toReal * lam ^ (((n : ℝ) + 1) / 2)) <
        DirichletHalfOrder.dirichletRieszMean Ω lam := by
  rw [← rieszConstant_eq_semiclassicalConstant_half n] at hC
  exact DirichletHalfOrder.strict_dirichlet_half_order_riesz_optimal n hn C hC

/-- The cubes used for sharpness satisfy the common hypotheses of both inequalities. -/
theorem openCube_isBoundedDomainCompactH1 (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    IsBoundedDomainCompactH1 n (DirichletHalfOrder.openCube n s) := by
  apply isBoundedDomainCompactH1_of_lipschitz hn (openCube_isBoundedLipschitzOpen n hn hs)
  refine ⟨DirichletHalfOrder.openCube_nonempty n hs, Convex.isPreconnected ?_⟩
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  change 0 < a * x i + b * y i ∧ a * x i + b * y i < s
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; simpa using hyi
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact ⟨by nlinarith [hxi.1, hyi.1], by nlinarith [hxi.2, hyi.2]⟩

open DirichletHalfOrder in
/-- Dirichlet sharpness already holds on the bounded connected domains with compact
`H¹ ↪ L²` in the two-sided theorem. The witness is an open cube at energy one. -/
theorem strict_dirichlet_half_order_riesz_optimal_compact_H1 (n : ℕ) (hn : 1 ≤ n)
    (C : ℝ) (hC : C < NeumannHalfOrder.semiclassicalConstant (1 / 2) n) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (_ : IsBoundedDomainCompactH1 n Ω)
      (lam : ℝ) (_ : 0 < lam),
      ENNReal.ofReal (C * (volume Ω).toReal * lam ^ (((n : ℝ) + 1) / 2)) <
        dirichletRieszMean Ω lam := by
  rw [← rieszConstant_eq_semiclassicalConstant_half n] at hC
  obtain ⟨s, hs, h⟩ := riesz_optimal_cube_witness n C hC
    (fun s hs => dirichletCount_openCube_eq (n + 1) (by omega) hs)
    (fun s hs => by
      rw [openCube_succ_eq_cylinder n s]
      exact dirichletCount_cylinder_le_riesz hn (openCube_nonempty n hs)
        (openCube_isOpen n s) (openCube_volume_lt_top n hs.le) hs zero_lt_one)
  refine ⟨openCube n s, openCube_isBoundedDomainCompactH1 n hn hs, 1, zero_lt_one, ?_⟩
  rwa [Real.one_rpow, mul_one]

/-- Explicit Neumann eigenbasis on the open cube `(0, s)^n` with eigenvalues
`∑ i, cosEig s (f i)`. -/
private theorem openCube_exists_neumannEigenbasis : ∀ (n : ℕ) (_hn : 1 ≤ n) {s : ℝ} (_hs : 0 < s),
    ∃ (e : ℕ ≃ (Fin n → ℕ)) (B : NeumannHalfOrder.NeumannEigenbasis (DirichletHalfOrder.openCube n s)),
      ∀ k : ℕ, B.eig k = ∑ i : Fin n, NeumannHalfOrder.cosEig s (e k i)
  | 0, hn, _, _ => absurd hn (by norm_num)
  | 1, _, s, hs => by
    obtain ⟨e0, NB, hNB⟩ := NeumannHalfOrder.interval_exists_neumannEigenbasis (a := 0) (b := s) hs
    have hO_eq : DirichletHalfOrder.openCube 1 s =
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 s} := by
      ext x; simp only [DirichletHalfOrder.openCube, Set.mem_ofPred_eq]
      exact ⟨fun h => h 0, fun h i => by fin_cases i; exact h⟩
    let e : ℕ ≃ (Fin 1 → ℕ) := e0.trans
      { toFun := fun r _ => r
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by fin_cases i; rfl }
    let B : NeumannHalfOrder.NeumannEigenbasis (DirichletHalfOrder.openCube 1 s) := hO_eq.symm ▸ NB
    refine ⟨e, B, fun k => ?_⟩
    have hBeig : B.eig k = NB.eig k := by
      have hcast : ∀ {S T : Set (EuclideanSpace ℝ (Fin 1))} (h : S = T)
          (Q : NeumannHalfOrder.NeumannEigenbasis S), (h ▸ Q).eig k = Q.eig k := by rintro _ _ rfl _; rfl
      exact hcast hO_eq.symm NB
    rw [hBeig, hNB k]; simp [e, sub_zero]
  | n + 2, _, s, hs => by
    obtain ⟨e1, B1, hB1⟩ := openCube_exists_neumannEigenbasis (n + 1) (by omega) hs
    have hopen1 : IsOpen (DirichletHalfOrder.openCube (n + 1) s) :=
      DirichletHalfOrder.openCube_isOpen (n + 1) s
    have hbdd1 : Bornology.IsBounded (DirichletHalfOrder.openCube (n + 1) s) :=
      (openCube_isBoundedLipschitzOpen (n + 1) (by omega) hs).2.1
    obtain ⟨⟨e2, P, hP⟩, _⟩ :=
      NeumannHalfOrder.cylinder_count_ge_riesz_of_eigenbasis (by omega : 1 ≤ n + 1)
        hopen1 hbdd1 B1 hs zero_lt_one
    have hO_eq : DirichletHalfOrder.openCube (n + 2) s =
        NeumannHalfOrder.cylinder (n + 1) (DirichletHalfOrder.openCube (n + 1) s) s := by
      ext x; simp only [DirichletHalfOrder.openCube, NeumannHalfOrder.cylinder, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last (n + 1))⟩,
        fun ⟨h1, h2⟩ => Fin.lastCases h2 h1⟩
    let equivFin : (Fin (n + 1) → ℕ) × ℕ ≃ (Fin (n + 2) → ℕ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (fun i => f i.castSucc, f (Fin.last (n + 1)))
        left_inv := fun ⟨f, m⟩ => by ext i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
        right_inv := fun f => by ext i; exact Fin.lastCases (by simp) (by intro j; simp) i }
    let e : ℕ ≃ (Fin (n + 2) → ℕ) :=
      (e2.trans (Equiv.prodCongr e1 (Equiv.refl ℕ))).trans equivFin
    let B : NeumannHalfOrder.NeumannEigenbasis (DirichletHalfOrder.openCube (n + 2) s) :=
      hO_eq.symm ▸ P
    refine ⟨e, B, fun k => ?_⟩
    have hBeig : B.eig k = P.eig k := by
      have hcast : ∀ {S T : Set (EuclideanSpace ℝ (Fin (n + 2)))} (h : S = T)
          (Q : NeumannHalfOrder.NeumannEigenbasis S), (h ▸ Q).eig k = Q.eig k := by rintro _ _ rfl _; rfl
      exact hcast hO_eq.symm P
    rw [hBeig, hP k, hB1 (e2 k).1]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [e, equivFin, Fin.snoc_castSucc]
    · simp [e, equivFin, Fin.snoc_last]

/-- **Optimality of `L_{1/2, n}` for the Neumann half-order Riesz bound.** -/
theorem strict_neumann_half_order_riesz_optimal (n : ℕ) (hn : 1 ≤ n)
    (C : ℝ) (hC : NeumannHalfOrder.semiclassicalConstant (1 / 2) n < C) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (_ : IsBoundedDomainCompactH1 n Ω)
      (lam : ℝ) (_ : 0 < lam),
      NeumannHalfOrder.neumannRieszMean Ω lam <
        ENNReal.ofReal (C * (volume Ω).toReal * lam ^ (((n : ℝ) + 1) / 2)) := by
  have hL_pos : 0 < NeumannHalfOrder.semiclassicalConstant (1 / 2) n :=
    NeumannHalfOrder.semiclassicalConstant_pos (by norm_num) n
  have hlim : Tendsto (fun s : ℝ =>
      NeumannHalfOrder.semiclassicalConstant (1 / 2) n *
        (1 + 2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) / s) ^ (n + 1))
      atTop (𝓝 (NeumannHalfOrder.semiclassicalConstant (1 / 2) n)) := by
    have h0 : Tendsto (fun s : ℝ => 2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow (n + 1)).const_mul
      (NeumannHalfOrder.semiclassicalConstant (1 / 2) n)
  obtain ⟨s, hs_pos, hs_lt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (Iio_mem_nhds hC))).exists
  let Q := DirichletHalfOrder.openCube n s
  have hQ_lip : NeumannHalfOrder.IsBoundedLipschitzOpen n Q :=
    openCube_isBoundedLipschitzOpen n hn hs_pos
  refine ⟨Q, openCube_isBoundedDomainCompactH1 n hn hs_pos, 1, zero_lt_one, ?_⟩
  rw [Real.one_rpow, mul_one,
    DirichletHalfOrder.openCube_volume n hs_pos.le,
    ENNReal.toReal_ofReal (pow_nonneg hs_pos.le n)]
  obtain ⟨eQ, BQ, _⟩ := openCube_exists_neumannEigenbasis n hn hs_pos
  obtain ⟨⟨eC, BC, hBC⟩, hcnt_ge⟩ :=
    NeumannHalfOrder.cylinder_count_ge_riesz_of_eigenbasis hn hQ_lip.1 hQ_lip.2.1 BQ hs_pos zero_lt_one
  -- Also obtain the explicit eigenvalues on `Q_{n+1} = openCube (n + 1) s`.
  obtain ⟨eCube, BCube, hBCube⟩ := openCube_exists_neumannEigenbasis (n + 1) (by omega) hs_pos
  have hO_eq : DirichletHalfOrder.openCube (n + 1) s = NeumannHalfOrder.cylinder n Q s := by
    ext x; simp only [DirichletHalfOrder.openCube, NeumannHalfOrder.cylinder, Q, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last n)⟩,
      fun ⟨h1, h2⟩ => Fin.lastCases h2 h1⟩
  have hcnt_eq : NeumannHalfOrder.neumannCount (NeumannHalfOrder.cylinder n Q s) (ENNReal.ofReal 1) =
      {f : Fin (n + 1) → ℕ | ∑ i : Fin (n + 1), NeumannHalfOrder.cosEig s (f i) < 1}.encard := by
    rw [← hO_eq]
    unfold NeumannHalfOrder.neumannCount
    have hset : {j : ℕ | NeumannHalfOrder.neumannEigenvalue (DirichletHalfOrder.openCube (n + 1) s) j <
          ENNReal.ofReal 1} =
        eCube ⁻¹' {f : Fin (n + 1) → ℕ | ∑ i : Fin (n + 1), NeumannHalfOrder.cosEig s (f i) < 1} := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_preimage, BCube.neumannEigenvalue_eq j, hBCube j]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one
    rw [hset]
    have hinj := eCube.injective.encard_image
      (eCube ⁻¹' {f : Fin (n + 1) → ℕ | ∑ i : Fin (n + 1), NeumannHalfOrder.cosEig s (f i) < 1})
    rw [Set.image_preimage_eq _ eCube.surjective] at hinj
    exact hinj.symm
  -- Embed `{∑ (f i)² < (s / π)²}` into `posLatticeBall (n + 1) (s / π + √(n + 1))`.
  set R : ℝ := s / Real.pi + Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hR_gt : Real.sqrt ((n + 1 : ℕ) : ℝ) < R := by
    dsimp [R]; linarith [show 0 < s / Real.pi by positivity [Real.pi_pos]]
  have hsub : {f : Fin (n + 1) → ℕ | ∑ i : Fin (n + 1), NeumannHalfOrder.cosEig s (f i) < 1} ⊆
      DirichletHalfOrder.posLatticeBall (n + 1) R := fun f hf => by
    unfold DirichletHalfOrder.posLatticeBall; simp only [Set.mem_ofPred_eq]
    have hsum_f : ∑ i : Fin (n + 1), (f i : ℝ) ^ 2 < (s / Real.pi) ^ 2 := by
      have h1 : ∑ i : Fin (n + 1), (Real.pi * (f i : ℝ) / s) ^ 2 < 1 := hf
      have hpos : 0 < (s / Real.pi) ^ 2 := by positivity [Real.pi_pos]
      have hrew : ∑ i : Fin (n + 1), (Real.pi * (f i : ℝ) / s) ^ 2 =
          (∑ i : Fin (n + 1), (f i : ℝ) ^ 2) / (s / Real.pi) ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hs_pos.ne', Real.pi_pos.ne']
      rw [hrew, div_lt_one hpos] at h1; exact h1
    let v1 : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun i => (f i : ℝ))
    let v2 : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hv1 : ‖v1‖ ≤ s / Real.pi := by
      have : ‖v1‖ ^ 2 ≤ (s / Real.pi) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [v1, Real.norm_eq_abs] using hsum_f.le
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).mp this
    have hv2 : ‖v2‖ = Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      have hsq : ‖v2‖ ^ 2 = ((n + 1 : ℕ) : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v2]
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hsq, Real.sq_sqrt (Nat.cast_nonneg _)])
    have htri : ‖v1 + v2‖ ≤ R := (norm_add_le v1 v2).trans (by rw [hv2]; dsimp [R]; linarith)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [v1, v2, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (f _ : ℝ) + 1)] using hsq
  have hfin_R := DirichletHalfOrder.posLatticeBall_finite (n + 1) (by positivity [Real.pi_pos] : 0 ≤ R)
  have hcard_le : (NeumannHalfOrder.neumannCount (NeumannHalfOrder.cylinder n Q s) (ENNReal.ofReal 1) : ENNReal) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1) * NeumannHalfOrder.unitBallVolume (n + 1) *
        (R + Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) := by
    rw [hcnt_eq]
    calc ({f : Fin (n + 1) → ℕ | ∑ i : Fin (n + 1), NeumannHalfOrder.cosEig s (f i) < 1}.encard : ENNReal)
        ≤ ((DirichletHalfOrder.posLatticeBall (n + 1) R).encard : ENNReal) := by
          exact_mod_cast Set.encard_le_encard hsub
      _ = ENNReal.ofReal ((DirichletHalfOrder.posLatticeBall (n + 1) R).ncard : ℝ) := by
          rw [hfin_R.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin_R]; simp
      _ ≤ _ := (ENNReal.ofReal_le_ofReal (DirichletHalfOrder.posLatticeBall_card_bounds (n + 1) hR_gt).2).trans
            (ENNReal.ofReal_le_ofReal (by
              have hvol : DirichletHalfOrder.unitBallVolume (n + 1) = NeumannHalfOrder.unitBallVolume (n + 1) := rfl
              have hvn : 0 ≤ NeumannHalfOrder.unitBallVolume (n + 1) := ENNReal.toReal_nonneg
              rw [hvol]
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hR_gt, Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)])
                (by linarith [Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)]) _) (by positivity)))
  have hmul_lt : ENNReal.ofReal (s / Real.pi) * NeumannHalfOrder.neumannRieszMean Q 1 <
      ENNReal.ofReal (s / Real.pi) * ENNReal.ofReal (C * s ^ n) := by
    refine lt_of_le_of_lt (hcnt_ge.trans hcard_le) ?_
    rw [← ENNReal.ofReal_mul (by positivity [Real.pi_pos] : 0 ≤ s / Real.pi)]
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (div_pos hs_pos Real.pi_pos)
      (mul_pos (lt_trans hL_pos hC) (pow_pos hs_pos n)))).mpr ?_
    have hconst : (2 : ℝ)⁻¹ ^ (n + 1) * NeumannHalfOrder.unitBallVolume (n + 1) *
        (R + Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ (n + 1) =
        (s / Real.pi) * (NeumannHalfOrder.semiclassicalConstant (1 / 2) n *
          (1 + 2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) / s) ^ (n + 1) * s ^ n) := by
      rw [NeumannHalfOrder.semiclassicalConstant_half, NeumannHalfOrder.semiclassicalConstant_zero]
      have hR_eq : R + Real.sqrt ((n + 1 : ℕ) : ℝ) =
          (s / Real.pi) * (1 + 2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) / s) := by
        dsimp [R]; field_simp [hs_pos.ne', Real.pi_pos.ne']; ring
      rw [hR_eq, mul_pow, show (s / Real.pi) ^ (n + 1) = (s / Real.pi) * (s ^ n / Real.pi ^ n) by
        rw [div_pow, pow_succ, pow_succ]; ring,
        show (2 * Real.pi) ^ (n + 1) = 2 ^ (n + 1) * (Real.pi * Real.pi ^ n) by
          rw [mul_pow, pow_succ]; ring]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h2_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp [hpi_ne, h2_ne]
      rw [mul_right_comm, ← mul_pow]; norm_num
    rw [hconst]
    have hfac_pos : 0 < (s / Real.pi) * s ^ n := by positivity [Real.pi_pos]
    nlinarith [hs_lt, hfac_pos]
  exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
    ENNReal.ofReal_ne_top).mp hmul_lt

end PolyaCylinders
