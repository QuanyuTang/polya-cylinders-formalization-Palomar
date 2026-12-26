module

public import PolyaCylinders.Main

/-!
# Real-valued Pólya and half-order Riesz inequalities

The min–max definitions and Riesz sums take values in `ℝ≥0∞`. In each of the two
strict inequalities, the left endpoint is finite by comparison with the middle
term. We prove finiteness of the right endpoint from the relevant eigenbasis
before passing to `ℝ`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Real BigOperators

namespace PolyaCylinders

/-- Only the finitely many Neumann eigenvalues below `lam` contribute to the sum. -/
theorem neumannRieszMean_lt_top {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedDomainCompactH1 n Ω) (lam : ℝ) :
    NeumannHalfOrder.neumannRieszMean Ω lam < ⊤ := by
  obtain ⟨B⟩ := exists_neumannEigenbasis_of_compact_H1 hn hΩ
  have hf := B.finite_sublevel lam
  unfold NeumannHalfOrder.neumannRieszMean
  rw [tsum_eq_sum (s := hf.toFinset)]
  · refine ENNReal.sum_lt_top.mpr fun j _ => ?_
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt tsub_le_self ENNReal.ofReal_lt_top).ne
  · intro j hj
    have hge : lam ≤ B.eig j := le_of_not_gt fun h => hj (hf.mem_toFinset.mpr h)
    rw [B.neumannEigenvalue_eq j, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hge),
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Every positive-index Dirichlet eigenvalue of a finite-measure cylinder is finite. -/
theorem dirichletEigenvalue_leftCylinder_lt_top {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    DirichletHalfOrder.dirichletEigenvalue (leftCylinder n a Ω) k < ⊤ := by
  obtain ⟨B⟩ := DirichletHalfOrder.exists_dirichletEigenbasis hn hne hopen hfin
  obtain ⟨_, P, _⟩ := DirichletHalfOrder.product_dirichletEigenbasis hopen hfin B 0 a ha
  have heig := P.dirichletEigenvalue_eq
    (DirichletHalfOrder.isOpen_cylinderWithBase hopen 0 a) (k - 1)
  rw [Nat.sub_add_cancel hk] at heig
  rw [dirichletEigenvalue_leftCylinder_eq, heig]
  exact ENNReal.ofReal_lt_top

private theorem real_between {x y : ℝ≥0∞} {c : ℝ}
    (h : x < ENNReal.ofReal c ∧ ENNReal.ofReal c < y) (hy : y < ⊤) :
    x.toReal < c ∧ c < y.toReal := by
  have hc : 0 < c := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h.1)
  simpa only [ENNReal.toReal_ofReal hc.le] using
    And.intro (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h.1)
      (ENNReal.toReal_strict_mono hy.ne h.2)

/-- The strict Pólya inequalities on `(0, a) × Ω`, with both eigenvalues in `ℝ`. -/
theorem theorem_cylinder_real (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedDomainCompactH1 n Ω)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    (NeumannHalfOrder.neumannEigenvalue (leftCylinder n a Ω) k).toReal <
      4 * Real.pi ^ 2 *
        ((k : ℝ) / (NeumannHalfOrder.unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
          ((2 : ℝ) / ((n : ℝ) + 1)) ∧
    4 * Real.pi ^ 2 *
      ((k : ℝ) / (NeumannHalfOrder.unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
        ((2 : ℝ) / ((n : ℝ) + 1)) <
      (DirichletHalfOrder.dirichletEigenvalue (leftCylinder n a Ω) k).toReal :=
  real_between (theorem_cylinder n hn Ω hΩ a ha k hk)
    (dirichletEigenvalue_leftCylinder_lt_top hn hΩ.2.2.1.nonempty hΩ.1
      hΩ.2.1.measure_lt_top ha hk)

/-- The strict half-order inequalities with both Riesz means in `ℝ`. -/
theorem theorem_half_real (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedDomainCompactH1 n Ω)
    (lam : ℝ) (hlam : 0 < lam) :
    (DirichletHalfOrder.dirichletRieszMean Ω lam).toReal <
      NeumannHalfOrder.semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
        lam ^ (((n : ℝ) + 1) / 2) ∧
    NeumannHalfOrder.semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
      lam ^ (((n : ℝ) + 1) / 2) <
      (NeumannHalfOrder.neumannRieszMean Ω lam).toReal :=
  real_between (theorem_half n hn Ω hΩ lam hlam) (neumannRieszMean_lt_top hn hΩ lam)

end PolyaCylinders
