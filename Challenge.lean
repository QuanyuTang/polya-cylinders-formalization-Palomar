module

public import Mathlib

/-!
# Palomar Challenge: Pólya's conjecture for products of an interval and a Euclidean domain

This file is the standalone statement of record for Palomar verification. It imports only
Mathlib, defines the required notions in the namespace `PalomarPolyaCylinders`, and states
the main theorems (`cylinder` and `half`):

1. `PalomarPolyaCylinders.theorem_cylinder` (Theorem `cylinder`):
   for every `n ≥ 1`, every bounded domain (open, bounded, connected) `Ω ⊂ ℝ^n` such that the
   embedding `H¹(Ω) ↪ L²(Ω)` is compact, every `a > 0`, and every integer `k ≥ 1`,
   with `Ω_a = (0, a) × Ω ⊂ ℝ^{n+1}`,
   `λ_k(Ω_a) > 4π² (k / (ω_{n+1} a |Ω|))^{2/(n+1)} > μ_k(Ω_a)`.
2. `PalomarPolyaCylinders.theorem_half` (Theorem `half`):
   under the same hypotheses, for every `λ > 0`,
   `R^D_Ω(λ) < L_{1/2, n} |Ω| λ^{(n+1)/2} < R^N_Ω(λ)`.
3. `PalomarPolyaCylinders.strict_polya_cylinder_dirichlet`:
   the Dirichlet inequality in Theorem `cylinder` holds for any nonempty open `Ω ⊂ ℝ^n` of
   finite measure.
4. `PalomarPolyaCylinders.strict_dirichlet_half_order_riesz`:
   the Dirichlet inequality in Theorem `half` holds for any nonempty open `Ω ⊂ ℝ^n` of
   finite measure.
5. `PalomarPolyaCylinders.strict_dirichlet_half_order_riesz_optimal`:
   optimality of `L_{1/2, n}` for the Dirichlet half-order Riesz inequality.
6. `PalomarPolyaCylinders.strict_neumann_half_order_riesz_optimal`:
   optimality of `L_{1/2, n}` for the Neumann half-order Riesz inequality.

The `sorry` proofs here are the deliberate placeholders required by the Palomar
Challenge/Solution format; all theorems are proved without `sorry` or custom axioms in
`Solution.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real BigOperators

namespace PalomarPolyaCylinders

/-! ### Common geometry and constants -/

/-- The volume `ω_s = |{x ∈ ℝ^s : |x| < 1}|` of the open unit ball in `ℝ^s`. -/
noncomputable def unitBallVolume (s : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1)).toReal

/-- The semiclassical Lieb–Thirring constant
`L^{cl}_{γ, s} = Γ(1 + γ) / ((4π)^{s/2} Γ(1 + γ + s/2))`. -/
noncomputable def semiclassicalConstant (γ : ℝ) (s : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((s : ℝ) / 2) * Real.Gamma (1 + γ + (s : ℝ) / 2))

/-- The product cylinder `Ω_a = (0, a) × Ω ⊂ ℝ^{n+1}`. -/
def leftCylinder (n : ℕ) (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x 0 ∈ Set.Ioo 0 a ∧ WithLp.toLp 2 (fun i : Fin n => x i.succ) ∈ Ω}

/-! ### Dirichlet Laplacian (real `L²`, `H¹₀`, 1-indexed eigenvalues `λ_k`, `k ≥ 1`) -/

/-- Real Hilbert space `L²(ℝⁿ; ℝ)` with respect to Lebesgue measure. -/
noncomputable abbrev L2R (n : ℕ) :=
  Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Real Hilbert space `L²(O; ℝ)` with respect to Lebesgue measure restricted to `O`. -/
noncomputable abbrev L2Real {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) :=
  Lp ℝ 2 (volume.restrict O)

/-- Smooth compactly supported real test functions `φ ∈ C_c^∞(O; ℝ)`. -/
def TestFunctionReal {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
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
    {p : H1Ambient n | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunctionReal O φ ∧
      (∀ᵐ x ∂volume, p.fst x = φ x) ∧
      (∀ i : Fin n, ∀ᵐ x ∂volume, p.snd i x = fderiv ℝ φ x (EuclideanSpace.single i 1))}

/-- The Dirichlet quadratic form `a_O(u, u) = ∫_O |∇u|²` for `u ∈ H¹₀(O)`,
taking value `⊤` when `u ∉ H¹₀(O)`. -/
noncomputable def dirichletEnergy {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2Real O) : ENNReal :=
  ⨅ (p : L2R n × (Fin n → L2R n))
    (_ : IsH10Pair O p.1 p.2)
    (_ : ∀ᵐ x ∂(volume.restrict O), p.1 x = u x),
    ∑ i : Fin n, (‖p.2 i‖₊ : ENNReal) ^ 2

/-- The Dirichlet Rayleigh quotient `a_O(u, u) / ‖u‖²_{L²(O)}`. -/
noncomputable def dirichletRayleigh {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2Real O) : ENNReal :=
  dirichletEnergy O u / (‖u‖₊ : ENNReal) ^ 2

/-- The `k`-th Dirichlet eigenvalue `λ_k(O)` (1-indexed for `k ≥ 1`, repeated with multiplicity),
defined by the Courant–Fischer min–max formula
`λ_k(O) = inf_{W ⊆ L²(O), dim W = k} sup_{0 ≠ u ∈ W} a_O(u, u) / ‖u‖²`. -/
noncomputable def dirichletEigenvalue {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) : ENNReal :=
  ⨅ (W : Submodule ℝ (L2Real O)) (_ : Module.finrank ℝ W = k),
    ⨆ (u : L2Real O) (_ : u ∈ W) (_ : u ≠ 0), dirichletRayleigh O u

/-- The half-order Dirichlet Riesz mean `R^D_Ω(λ) = ∑_{j ≥ 1} (λ - λ_j(Ω))_+^{1/2}`. -/
noncomputable def dirichletRieszMean {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) : ENNReal :=
  ∑' j : ℕ, (ENNReal.ofReal lam - dirichletEigenvalue Ω (j + 1)) ^ ((1 : ℝ) / 2)

/-! ### Neumann Laplacian (complex `L²`, `H¹`, 0-indexed eigenvalues `μ_k`, `k ≥ 0`) -/

/-- The complex Hilbert space `L²(Ω; ℂ)` with respect to `n`-dimensional Lebesgue measure
restricted to `Ω`. -/
noncomputable abbrev L2 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  Lp ℂ 2 (volume.restrict Ω)

/-- Smooth compactly supported complex test functions `ψ ∈ C_c^∞(Ω; ℂ)`. -/
def TestFunction {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

/-- `g = (D_1 u, ..., D_n u) ∈ L²(Ω; ℂ)^n` is a weak gradient of `u ∈ L²(Ω; ℂ)`. -/
def IsWeakGradient {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2 Ω) (g : Fin n → L2 Ω) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin n) → ℂ, TestFunction Ω ψ → ∀ i : Fin n,
    ∫ x in Ω, u x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      - ∫ x in Ω, g i x * ψ x

/-- The ambient Hilbert space `L²(Ω; ℂ) ⊕ L²(Ω; ℂ)^n` for `H¹(Ω; ℂ)`. -/
noncomputable abbrev H1AmbientC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  WithLp 2 (L2 Ω × PiLp 2 (fun _ : Fin n => L2 Ω))

/-- The Sobolev space `H¹(Ω; ℂ)` as a linear subspace of `L²(Ω; ℂ) ⊕ L²(Ω; ℂ)^n`. -/
noncomputable def H1Submodule {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℂ (H1AmbientC Ω) where
  carrier := {p | IsWeakGradient Ω p.fst p.snd}
  zero_mem' := fun ψ _ i => by
    have h0 : ∀ᵐ x ∂(volume.restrict Ω), (0 : L2 Ω) x = 0 := Lp.coeFn_zero ℂ 2 _
    have h1 : ∫ x in Ω, (0 : L2 Ω) x * fderiv ℝ ψ x (EuclideanSpace.single i 1) = 0 :=
      (integral_congr_ae (h0.mono fun _ hx => by
        change ((0 : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℂ) _ * _ = 0
        rw [hx, zero_mul])).trans (integral_zero _ _)
    have h2 : ∫ x in Ω, (0 : L2 Ω) x * ψ x = 0 :=
      (integral_congr_ae (h0.mono fun _ hx => by
        change ((0 : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℂ) _ * _ = 0
        rw [hx, zero_mul])).trans (integral_zero _ _)
    change ∫ x in Ω, (0 : L2 Ω) x * _ = - ∫ x in Ω, (0 : L2 Ω) x * _
    rw [h1, h2, neg_zero]
  add_mem' := fun {p q} hp hq ψ hψ i => by
    have hmeas_d : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) 2
        (volume.restrict Ω) :=
      (((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun x hx => by
          by_contra hnot
          have heq : ψ =ᶠ[nhds x] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (by simp [(hasFDerivAt_const (0 : ℂ) x |>.congr_of_eventuallyEq heq).fderiv]))
        (p := 2)).mono_measure Measure.restrict_le_self
    have hmeas_ψ : MemLp ψ 2 (volume.restrict Ω) :=
      (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1 (p := 2)).mono_measure
        Measure.restrict_le_self
    have hadd_u : ((p + q).fst : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume.restrict Ω]
        fun x => p.fst x + q.fst x := Lp.coeFn_add p.fst q.fst
    have hadd_g : ((p + q).snd i : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume.restrict Ω]
        fun x => p.snd i x + q.snd i x := Lp.coeFn_add (p.snd i) (q.snd i)
    have hIA_p := (Lp.memLp (p.snd i)).integrable_mul hmeas_ψ
    have hIA_q := (Lp.memLp (q.snd i)).integrable_mul hmeas_ψ
    calc ∫ x in Ω, (p + q).fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1)
        = ∫ x in Ω, (p.fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
            q.fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
          integral_congr_ae (hadd_u.mono fun _ hx => by dsimp only at hx ⊢; rw [hx, add_mul])
      _ = (∫ x in Ω, p.fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) +
          (∫ x in Ω, q.fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
          integral_add ((Lp.memLp p.fst).integrable_mul hmeas_d)
            ((Lp.memLp q.fst).integrable_mul hmeas_d)
      _ = (- ∫ x in Ω, p.snd i x * ψ x) + (- ∫ x in Ω, q.snd i x * ψ x) := by
          rw [hp ψ hψ i, hq ψ hψ i]
      _ = - ∫ x in Ω, (p.snd i x * ψ x + q.snd i x * ψ x) := by
          rw [← neg_add]; exact congr_arg Neg.neg (integral_add hIA_p hIA_q).symm
      _ = - ∫ x in Ω, (p + q).snd i x * ψ x :=
          congr_arg Neg.neg (integral_congr_ae (hadd_g.mono fun _ hx => by dsimp only at hx ⊢; rw [hx, add_mul])).symm
  smul_mem' := fun c {p} hp ψ hψ i => by
    have hsm_u : ((c • p).fst : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume.restrict Ω]
        fun x => c * p.fst x := Lp.coeFn_smul c p.fst
    have hsm_g : ((c • p).snd i : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume.restrict Ω]
        fun x => c * p.snd i x := Lp.coeFn_smul c (p.snd i)
    calc ∫ x in Ω, (c • p).fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1)
        = ∫ x in Ω, c * (p.fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
          integral_congr_ae (hsm_u.mono fun _ hx => by dsimp only at hx ⊢; rw [hx, mul_assoc])
      _ = c * ∫ x in Ω, p.fst x * fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
          integral_const_mul _ _
      _ = - (c * ∫ x in Ω, p.snd i x * ψ x) := by rw [hp ψ hψ i]; ring
      _ = - ∫ x in Ω, c * (p.snd i x * ψ x) := congr_arg Neg.neg (integral_const_mul _ _).symm
      _ = - ∫ x in Ω, (c • p).snd i x * ψ x :=
          congr_arg Neg.neg (integral_congr_ae (hsm_g.mono fun _ hx => by dsimp only at hx ⊢; rw [hx, mul_assoc])).symm

/-- The canonical embedding `H¹(Ω; ℂ) → L²(Ω; ℂ)`, `(u, g) ↦ u`. -/
noncomputable def h1ToL2 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    H1Submodule Ω →L[ℂ] L2 Ω :=
  ((WithLp.linearEquiv 2 ℂ (L2 Ω × PiLp 2 (fun _ : Fin n => L2 Ω))).toLinearMap |>
    fun e => (LinearMap.fst ℂ (L2 Ω) _).comp e).comp (H1Submodule Ω).subtype |>.mkContinuous 1
    fun p => by
      have hsq : ‖p.1.fst‖ ^ 2 ≤ ‖p.1‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      simpa [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A bounded domain `Ω ⊂ ℝ^n` such that the embedding `H¹(Ω) ↪ L²(Ω)` is compact:
open, bounded, connected, and `h1ToL2 n Ω` is a compact operator. -/
def IsBoundedDomainCompactH1 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ IsCompactOperator (h1ToL2 n Ω)

/-- The Neumann quadratic form `ℰ_Ω[u] = ∑_{i=1}^n ‖D_i u‖²_{L²(Ω)}` for `u ∈ H¹(Ω)`,
taking value `⊤` when `u ∉ H¹(Ω)`. -/
noncomputable def neumannEnergy {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2 Ω) : ENNReal :=
  ⨅ (g : Fin n → L2 Ω) (_ : IsWeakGradient Ω u g), ∑ i : Fin n, (‖g i‖₊ : ENNReal) ^ 2

/-- The Neumann Rayleigh quotient `ℰ_Ω[u] / ‖u‖²_{L²(Ω)}`. -/
noncomputable def neumannRayleigh {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : L2 Ω) : ENNReal :=
  neumannEnergy Ω u / (‖u‖₊ : ENNReal) ^ 2

/-- The `j`-th Neumann eigenvalue `μ_j(Ω)` (`j = 0, 1, 2, …`, repeated with multiplicity),
defined by the Courant–Fischer min–max formula. -/
noncomputable def neumannEigenvalue {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (j : ℕ) : ENNReal :=
  ⨅ (W : Submodule ℂ (L2 Ω)) (_ : Module.finrank ℂ W = j + 1),
    ⨆ (u : L2 Ω) (_ : u ∈ W) (_ : u ≠ 0), neumannRayleigh Ω u

/-- The half-order Neumann Riesz mean `R^N_Ω(λ) = ∑_{j ∈ ℕ} (λ - μ_j(Ω))_+^{1/2}`. -/
noncomputable def neumannRieszMean {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) : ENNReal :=
  ∑' j : ℕ, (ENNReal.ofReal lam - neumannEigenvalue Ω j) ^ ((1 : ℝ) / 2)

/-! ### Main theorems (`thm:cylinder` and `thm:half`) -/

/-- **Theorem `cylinder` (strict Pólya inequalities for products `(0, a) × Ω`).**
For every `n ≥ 1`, every bounded domain `Ω ⊂ ℝ^n` with compact embedding `H¹(Ω) ↪ L²(Ω)`,
every `a > 0`, and every integer `k ≥ 1`, with `Ω_a = (0, a) × Ω`:
`μ_k(Ω_a) < 4π² (k / (ω_{n+1} a |Ω|))^{2/(n+1)} < λ_k(Ω_a)`. -/
theorem theorem_cylinder (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedDomainCompactH1 n Ω)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue (leftCylinder n a Ω) k <
      ENNReal.ofReal (4 * Real.pi ^ 2 *
        ((k : ℝ) / (unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
          ((2 : ℝ) / ((n : ℝ) + 1))) ∧
    ENNReal.ofReal (4 * Real.pi ^ 2 *
      ((k : ℝ) / (unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
        ((2 : ℝ) / ((n : ℝ) + 1))) <
      dirichletEigenvalue (leftCylinder n a Ω) k := by
  sorry

/-- **Theorem `half` (strict two-sided half-order Riesz inequality).**
For every `n ≥ 1`, every bounded domain `Ω ⊂ ℝ^n` with compact embedding `H¹(Ω) ↪ L²(Ω)`,
and every `λ > 0`:
`R^D_Ω(λ) < L_{1/2, n} |Ω| λ^{(n+1)/2} < R^N_Ω(λ)`. -/
theorem theorem_half (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedDomainCompactH1 n Ω)
    (lam : ℝ) (hlam : 0 < lam) :
    dirichletRieszMean Ω lam <
      ENNReal.ofReal (semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
        lam ^ (((n : ℝ) + 1) / 2)) ∧
    ENNReal.ofReal (semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
      lam ^ (((n : ℝ) + 1) / 2)) <
      neumannRieszMean Ω lam := by
  sorry

/-- **Dirichlet part of Theorem `cylinder` under the weaker hypothesis.**
Holds for every nonempty open set `Ω ⊂ ℝ^n` of finite measure. -/
theorem strict_polya_cylinder_dirichlet (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    ENNReal.ofReal (4 * Real.pi ^ 2 *
      ((k : ℝ) / (unitBallVolume (n + 1) * a * (volume Ω).toReal)) ^
        ((2 : ℝ) / ((n : ℝ) + 1))) <
      dirichletEigenvalue (leftCylinder n a Ω) k := by
  sorry

/-- **Dirichlet part of Theorem `half` under the weaker hypothesis.**
Holds for every nonempty open set `Ω ⊂ ℝ^n` of finite measure. -/
theorem strict_dirichlet_half_order_riesz (n : ℕ) (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤)
    (lam : ℝ) (hlam : 0 < lam) :
    dirichletRieszMean Ω lam <
      ENNReal.ofReal (semiclassicalConstant (1 / 2) n * (volume Ω).toReal *
        lam ^ (((n : ℝ) + 1) / 2)) := by
  sorry

/-- **Optimality of `L_{1/2, n}` for the Dirichlet half-order Riesz bound.** -/
theorem strict_dirichlet_half_order_riesz_optimal (n : ℕ) (hn : 1 ≤ n)
    (C : ℝ) (hC : C < semiclassicalConstant (1 / 2) n) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (_ : Ω.Nonempty) (_ : IsOpen Ω) (_ : volume Ω < ⊤)
      (lam : ℝ) (_ : 0 < lam),
      ENNReal.ofReal (C * (volume Ω).toReal * lam ^ (((n : ℝ) + 1) / 2)) <
        dirichletRieszMean Ω lam := by
  sorry

/-- **Optimality of `L_{1/2, n}` for the Neumann half-order Riesz bound.** -/
theorem strict_neumann_half_order_riesz_optimal (n : ℕ) (hn : 1 ≤ n)
    (C : ℝ) (hC : semiclassicalConstant (1 / 2) n < C) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (_ : IsBoundedDomainCompactH1 n Ω)
      (lam : ℝ) (_ : 0 < lam),
      neumannRieszMean Ω lam <
        ENNReal.ofReal (C * (volume Ω).toReal * lam ^ (((n : ℝ) + 1) / 2)) := by
  sorry

end PalomarPolyaCylinders
