module

public import Mathlib

/-!
# Definitions for the strict Neumann half-order Riesz bound and cylinder Pólya inequalities

This module contains the Mathlib-only definitions shared by the proof development and the
Palomar Challenge/Solution interface:

* `IsBoundedLipschitzOpen`: bounded open sets in `ℝ^d` that are locally, near every boundary
  point, the strict epigraph of a Lipschitz function in orthonormal affine coordinates
  (connectedness is not required).
* `L2`, `TestFunction`, `IsWeakGradient`, `H1`, `neumannEnergy`, `rayleigh`,
  `neumannEigenvalue`, `neumannCount`, `neumannRieszMean`: the weak Sobolev space `H¹(Ω)`,
  Courant–Fischer Neumann eigenvalues `0 = μ₀(Ω) ≤ μ₁(Ω) ≤ ⋯`, counting function `N_Ω(E)`,
  and half-order Riesz mean `R_Ω(L) = ∑_{j ∈ ℕ} (L - μ_j(Ω))_+^{1/2}`.
* `unitBallVolume`, `semiclassicalConstant`, `cylinder`: `ω_s`, `L^{cl}_{γ,s}`, and
  `D = Ω × (0, ℓ) ⊂ ℝ^{d+1}`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real

namespace NeumannHalfOrder

/-- A bounded Lipschitz open set `Ω ⊂ ℝ^d`: a bounded open set such that near every boundary
point `p ∈ ∂Ω`, there exist a unit vector `e ∈ ℝ^d`, a radius `r > 0`, a Lipschitz constant
`M ≥ 0`, and an `M`-Lipschitz function `φ : ℝ^d → ℝ` constant along `e`, such that inside the
open ball `B(p, r)`, a point `x` belongs to `Ω` if and only if `φ(x) < ⟪x, e⟫`.

For `d ≥ 1`, extending `e` to an orthonormal basis of `ℝ^d` shows this is equivalent to being
locally the strict epigraph of a Lipschitz function in orthonormal affine coordinates.
Connectedness is not required. -/
def IsBoundedLipschitzOpen (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
  ∀ p ∈ frontier Ω,
    ∃ (e : EuclideanSpace ℝ (Fin d)) (r : ℝ) (M : ℝ≥0) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ‖e‖ = 1 ∧ 0 < r ∧ LipschitzWith M φ ∧
      (∀ x (t : ℝ), φ (x + t • e) = φ x) ∧
      ∀ x ∈ Metric.ball p r, (x ∈ Ω ↔ φ x < inner ℝ x e)

/-- The complex Hilbert space `L²(Ω; ℂ)` with respect to `d`-dimensional Lebesgue measure
restricted to `Ω`. -/
noncomputable abbrev L2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  Lp ℂ 2 (volume.restrict Ω)

/-- Smooth compactly supported complex test functions `ψ ∈ C_c^∞(Ω; ℂ)`. -/
def TestFunction {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

/-- `g = (D_1 u, ..., D_d u) ∈ L²(Ω; ℂ)^d` is a weak gradient of `u ∈ L²(Ω; ℂ)`: for every
test function `ψ ∈ C_c^∞(Ω; ℂ)` and each coordinate direction `i`,
`∫_Ω u ∂_i ψ = - ∫_Ω (D_i u) ψ`. -/
def IsWeakGradient {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : L2 Ω) (g : Fin d → L2 Ω) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin d) → ℂ, TestFunction Ω ψ → ∀ i : Fin d,
    ∫ x in Ω, u x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      - ∫ x in Ω, g i x * ψ x

/-- The Sobolev space `H¹(Ω; ℂ)` of functions in `L²(Ω; ℂ)` admitting a weak gradient in
`L²(Ω; ℂ)^d`. -/
def H1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (L2 Ω) :=
  {u | ∃ g, IsWeakGradient Ω u g}

/-- The Neumann quadratic form `ℰ_Ω[u] = ∑_{i=1}^d ‖D_i u‖²_{L²(Ω)}` for `u ∈ H¹(Ω)`,
taking value `⊤` when `u ∉ H¹(Ω)`. -/
noncomputable def neumannEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : L2 Ω) : ENNReal :=
  ⨅ (g : Fin d → L2 Ω) (_ : IsWeakGradient Ω u g), ∑ i : Fin d, (‖g i‖₊ : ENNReal) ^ 2

/-- The Rayleigh quotient `ℰ_Ω[u] / ‖u‖²_{L²(Ω)}`. -/
noncomputable def rayleigh {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : L2 Ω) : ENNReal :=
  neumannEnergy Ω u / (‖u‖₊ : ENNReal) ^ 2

/-- The `j`-th Neumann eigenvalue `μ_j(Ω)` (`j = 0, 1, 2, …`, repeated with multiplicity),
defined by the Courant–Fischer min–max formula
`μ_j(Ω) = inf_{W ⊆ L²(Ω), dim W = j + 1} sup_{0 ≠ u ∈ W} ℰ_Ω[u] / ‖u‖²`. -/
noncomputable def neumannEigenvalue {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (j : ℕ) : ENNReal :=
  ⨅ (W : Submodule ℂ (L2 Ω)) (_ : Module.finrank ℂ W = j + 1),
    ⨆ (u : L2 Ω) (_ : u ∈ W) (_ : u ≠ 0), rayleigh Ω u

/-- The strict Neumann eigenvalue counting function `N_Ω(E) = #{j ∈ ℕ : μ_j(Ω) < E}`. -/
noncomputable def neumannCount {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (E : ENNReal) : ℕ∞ :=
  {j : ℕ | neumannEigenvalue Ω j < E}.encard

/-- The half-order Neumann Riesz mean `R_Ω(L) = ∑_{j ∈ ℕ} (L - μ_j(Ω))_+^{1/2}`. -/
noncomputable def neumannRieszMean {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℝ) : ENNReal :=
  ∑' j : ℕ, (ENNReal.ofReal L - neumannEigenvalue Ω j) ^ ((1 : ℝ) / 2)

/-- The volume `ω_s = |{x ∈ ℝ^s : |x| < 1}|` of the open unit ball in `ℝ^s`. -/
noncomputable def unitBallVolume (s : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1)).toReal

/-- The semiclassical Lieb–Thirring constant
`L^{cl}_{γ,s} = Γ(1 + γ) / ((4π)^{s/2} Γ(1 + γ + s/2))`. -/
noncomputable def semiclassicalConstant (γ : ℝ) (s : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((s : ℝ) / 2) * Real.Gamma (1 + γ + (s : ℝ) / 2))

/-- The open cylinder `D = Ω × (0, ℓ) ⊂ ℝ^{d+1}` over `Ω ⊂ ℝ^d` of height `ℓ`. -/
def cylinder (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (ℓ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | WithLp.toLp 2 (fun i : Fin d => x i.castSucc) ∈ Ω ∧ x (Fin.last d) ∈ Set.Ioo 0 ℓ}

end NeumannHalfOrder
