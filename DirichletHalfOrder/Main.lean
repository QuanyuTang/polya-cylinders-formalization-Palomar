module

public import DirichletHalfOrder.Finish
public import DirichletHalfOrder.ProductCubes

/-!
# Palomar Main Entry Point: Re-exporting All 7 Theorems

Exports the exact 7 theorems of `Challenge.lean` (in namespace `DirichletHalfOrder`, matching
`Solution.lean`'s exact type checks via `rfl`):
1. `strict_dirichlet_half_order_riesz`
2. `strict_dirichlet_half_order_riesz_optimal`
3. `strict_dirichlet_polya_cylinder_count`
4. `strict_dirichlet_polya_cylinder_eigenvalue`
5. `strict_dirichlet_polya_equiv`
6. `strict_dirichlet_polya_count_optimal`
7. `strict_dirichlet_polya_eigenvalue_optimal`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real BigOperators

namespace DirichletHalfOrder

/-- **Half-order Dirichlet Riesz inequality (`thm:riesz`).** -/
theorem strict_dirichlet_half_order_riesz (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) (L : ℝ) (hL : 0 < L) :
    dirichletRieszMean Ω L <
      ENNReal.ofReal (rieszConstant d * (volume Ω).toReal * L ^ (((d : ℝ) + 1) / 2)) :=
  strict_dirichlet_half_order_riesz_main d hd Ω hne hopen hfin L hL

/-- **Strict Dirichlet Pólya inequality on cylinders, counting form (`thm:polya`).** -/
theorem strict_dirichlet_polya_cylinder_count (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) (a ℓ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) (hL : 0 < L) :
    (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) <
      ENNReal.ofReal (weylConstant (d + 1) * (volume (cylinderWithBase d Ω a ℓ)).toReal *
        L ^ (((d : ℝ) + 1) / 2)) :=
  polya_count_lt_of_riesz hopen.measurableSet hfin hℓ hL
    (dirichletCount_cylinder_le_riesz hd hne hopen hfin hℓ hL)
    (strict_dirichlet_half_order_riesz d hd Ω hne hopen hfin L hL)

/-- **Equivalence of counting and eigenvalue forms (`thm:polya`).** -/
theorem strict_dirichlet_polya_equiv (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) (a ℓ : ℝ) (hℓ : 0 < ℓ) :
    (∀ L : ℝ, 0 < L →
      (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) <
        ENNReal.ofReal (weylConstant (d + 1) * (volume (cylinderWithBase d Ω a ℓ)).toReal *
          L ^ (((d : ℝ) + 1) / 2))) ↔
    (∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal (4 * Real.pi ^ 2 *
        ((k : ℝ) / (unitBallVolume (d + 1) * (volume (cylinderWithBase d Ω a ℓ)).toReal)) ^
          ((2 : ℝ) / ((d : ℝ) + 1))) <
        dirichletEigenvalue (cylinderWithBase d Ω a ℓ) k) :=
  dirichlet_polya_equiv_of_open hd hne hopen hfin a ℓ hℓ

/-- **Strict Dirichlet Pólya inequality on cylinders, eigenvalue form (`thm:polya`).** -/
theorem strict_dirichlet_polya_cylinder_eigenvalue (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) (a ℓ : ℝ) (hℓ : 0 < ℓ) (k : ℕ) (hk : 1 ≤ k) :
    ENNReal.ofReal (4 * Real.pi ^ 2 *
      ((k : ℝ) / (unitBallVolume (d + 1) * (volume (cylinderWithBase d Ω a ℓ)).toReal)) ^
        ((2 : ℝ) / ((d : ℝ) + 1))) <
      dirichletEigenvalue (cylinderWithBase d Ω a ℓ) k :=
  (strict_dirichlet_polya_equiv d hd Ω hne hopen hfin a ℓ hℓ).mp
    (fun L hL => strict_dirichlet_polya_cylinder_count d hd Ω hne hopen hfin a ℓ hℓ L hL) k hk

end DirichletHalfOrder
