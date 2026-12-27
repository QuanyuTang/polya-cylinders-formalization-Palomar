module

public import Mathlib

/-!
# Core definitions for the Dirichlet half-order Riesz bound and Pólya inequalities

The Dirichlet counting function here includes equality at the threshold. It corresponds
to the auxiliary count in the manuscript's proof of Corollary 1.2.

* `L2R n`, `L2 O`: real `L²(ℝⁿ)` and `L²(O)`.
* `TestFunction O u`: `u ∈ C_c^∞(O; ℝ)`.
* `IsH10Pair O u g`: `(u, g)` lies in the closure of `{(φ, ∇φ) : φ ∈ C_c^∞(O; ℝ)}`
  in `L²(ℝⁿ) × L²(ℝⁿ; ℝⁿ)`.
* `dirichletEnergy O u`: `∫_O |∇u|²` (as an `ENNReal`, taking value `⊤` if `u ∉ H¹₀(O)`).
* `rayleigh O u`: `dirichletEnergy O u / ‖u‖₂²`.
* `dirichletEigenvalue O k`: `k`-th Dirichlet eigenvalue `λ_k(O)` (1-indexed for `k ≥ 1`)
  by Courant–Fischer min–max.
* `dirichletCount O L`: `N_O(L) = #{j ≥ 1 : λ_j(O) ≤ L}`.
* `dirichletRieszMean O L`: `R_O(L) = ∑_{j ≥ 1} √((L - λ_j(O))_+)`.
* `unitBallVolume n`: `ω_n = |B_1^n|`.
* `weylConstant n`: `W_n = ω_n / (2π)^n`.
* `rieszConstant d`: `C_d = π W_{d+1}`.
* `cylinderWithBase d Ω a ℓ`: `Ω × (a, a + ℓ) ⊂ ℝ^{d+1}`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real BigOperators

namespace DirichletHalfOrder

/-- Real Hilbert space `L²(ℝⁿ; ℝ)` with respect to Lebesgue measure. -/
noncomputable abbrev L2R (n : ℕ) :=
  Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Real Hilbert space `L²(O; ℝ)` with respect to Lebesgue measure restricted to `O`. -/
noncomputable abbrev L2 {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) :=
  Lp ℝ 2 (volume.restrict O)

/-- Smooth compactly supported real test functions `φ ∈ C_c^∞(O; ℝ)`. -/
def TestFunction {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- The ambient Hilbert space `L²(ℝⁿ) ⊕ L²(ℝⁿ; ℝⁿ)` for `H¹₀(O)`. -/
noncomputable abbrev H1Ambient (n : ℕ) :=
  WithLp 2 (L2R n × PiLp 2 (fun _ : Fin n => L2R n))

/-- `(u, g) ∈ L²(ℝⁿ) × L²(ℝⁿ)^n` lies in `H¹₀(O)`, defined as the closure of the pairs
`(φ, ∇φ)` for `φ ∈ C_c^∞(O; ℝ)` in `L²(ℝⁿ) ⊕ L²(ℝⁿ; ℝⁿ)`. -/
def IsH10Pair {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2R n) (g : Fin n → L2R n) : Prop :=
  WithLp.toLp 2 (u, WithLp.toLp 2 g) ∈ closure
    {p : H1Ambient n | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction O φ ∧
      (∀ᵐ x ∂volume, p.fst x = φ x) ∧
      (∀ i : Fin n, ∀ᵐ x ∂volume, p.snd i x = fderiv ℝ φ x (EuclideanSpace.single i 1))}

/-- The Dirichlet quadratic form `a_O(u, u) = ∫_O |∇u|²` for `u ∈ H¹₀(O)`,
taking value `⊤` when `u ∉ H¹₀(O)`. -/
noncomputable def dirichletEnergy {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2 O) : ENNReal :=
  ⨅ (p : L2R n × (Fin n → L2R n))
    (_ : IsH10Pair O p.1 p.2)
    (_ : ∀ᵐ x ∂(volume.restrict O), p.1 x = u x),
    ∑ i : Fin n, (‖p.2 i‖₊ : ENNReal) ^ 2

/-- The Rayleigh quotient `a_O(u, u) / ‖u‖²_{L²(O)}`. -/
noncomputable def rayleigh {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2 O) : ENNReal :=
  dirichletEnergy O u / (‖u‖₊ : ENNReal) ^ 2

/-- The `k`-th Dirichlet eigenvalue `λ_k(O)` (1-indexed for `k ≥ 1`, repeated with multiplicity),
defined by the Courant–Fischer min–max formula
`λ_k(O) = inf_{W ⊆ L²(O), dim W = k} sup_{0 ≠ u ∈ W} a_O(u, u) / ‖u‖²`. -/
noncomputable def dirichletEigenvalue {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) : ENNReal :=
  ⨅ (W : Submodule ℝ (L2 O)) (_ : Module.finrank ℝ W = k),
    ⨆ (u : L2 O) (_ : u ∈ W) (_ : u ≠ 0), rayleigh O u

/-- The Dirichlet eigenvalue counting function `N_O(L) = #{j ≥ 1 : λ_j(O) ≤ L}`. -/
noncomputable def dirichletCount {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (L : ℝ) : ℕ∞ :=
  {j : ℕ | dirichletEigenvalue O (j + 1) ≤ ENNReal.ofReal L}.encard

/-- The half-order Dirichlet Riesz mean `R_O(L) = ∑_{j ≥ 1} √((L - λ_j(O))_+)`. -/
noncomputable def dirichletRieszMean {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (L : ℝ) : ENNReal :=
  ∑' j : ℕ, (ENNReal.ofReal L - dirichletEigenvalue O (j + 1)) ^ ((1 : ℝ) / 2)

/-- The volume `ω_n = |B_1^n|` of the open Euclidean unit ball in `ℝⁿ`. -/
noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The Weyl constant `W_n = ω_n / (2π)^n`. -/
noncomputable def weylConstant (n : ℕ) : ℝ :=
  unitBallVolume n / (2 * Real.pi) ^ n

/-- The sharp half-order Riesz constant `C_d = π W_{d+1}`. -/
noncomputable def rieszConstant (d : ℕ) : ℝ :=
  Real.pi * weylConstant (d + 1)

/-- The open cylinder `O = Ω × (a, a + ℓ) ⊂ ℝ^{d+1}` over `Ω ⊂ ℝ^d`. -/
def cylinderWithBase (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (a ℓ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | WithLp.toLp 2 (fun i : Fin d => x i.castSucc) ∈ Ω ∧ x (Fin.last d) ∈ Set.Ioo a (a + ℓ)}

end DirichletHalfOrder
