module

public import Mathlib
public import DirichletHalfOrder.Defs
public import NeumannHalfOrder.Defs

/-!
# Definitions for the combined Pólya-for-cylinders formalization

Adds the standalone `leftCylinder` (`Ω_a = (0, a) × Ω`), `H1AmbientC`, `H1Submodule`, `h1ToL2`,
and `IsBoundedDomainCompactH1` definitions matching `Challenge.lean` verbatim, while reusing the
existing Dirichlet and Neumann definitions from `DirichletHalfOrder` and `NeumannHalfOrder`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real BigOperators

namespace PolyaCylinders

/-- The product cylinder `Ω_a = (0, a) × Ω ⊂ ℝ^{n+1}`. -/
def leftCylinder (n : ℕ) (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x 0 ∈ Set.Ioo 0 a ∧ WithLp.toLp 2 (fun i : Fin n => x i.succ) ∈ Ω}

/-- The ambient Hilbert space `L²(Ω; ℂ) ⊕ L²(Ω; ℂ)^n` for `H¹(Ω; ℂ)`. -/
noncomputable abbrev H1AmbientC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  WithLp 2 (NeumannHalfOrder.L2 Ω × PiLp 2 (fun _ : Fin n => NeumannHalfOrder.L2 Ω))

/-- The Sobolev space `H¹(Ω; ℂ)` as a linear subspace of `L²(Ω; ℂ) ⊕ L²(Ω; ℂ)^n`. -/
noncomputable def H1Submodule {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℂ (H1AmbientC Ω) where
  carrier := {p | NeumannHalfOrder.IsWeakGradient Ω p.fst p.snd}
  zero_mem' := fun ψ _ i => by
    have h0 : ∀ᵐ x ∂(volume.restrict Ω), (0 : NeumannHalfOrder.L2 Ω) x = 0 := Lp.coeFn_zero ℂ 2 _
    have h1 : ∫ x in Ω, (0 : NeumannHalfOrder.L2 Ω) x * fderiv ℝ ψ x (EuclideanSpace.single i 1) = 0 :=
      (integral_congr_ae (h0.mono fun _ hx => by
        change ((0 : NeumannHalfOrder.L2 Ω) : EuclideanSpace ℝ (Fin n) → ℂ) _ * _ = 0
        rw [hx, zero_mul])).trans (integral_zero _ _)
    have h2 : ∫ x in Ω, (0 : NeumannHalfOrder.L2 Ω) x * ψ x = 0 :=
      (integral_congr_ae (h0.mono fun _ hx => by
        change ((0 : NeumannHalfOrder.L2 Ω) : EuclideanSpace ℝ (Fin n) → ℂ) _ * _ = 0
        rw [hx, zero_mul])).trans (integral_zero _ _)
    change ∫ x in Ω, (0 : NeumannHalfOrder.L2 Ω) x * _ = - ∫ x in Ω, (0 : NeumannHalfOrder.L2 Ω) x * _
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
    H1Submodule Ω →L[ℂ] NeumannHalfOrder.L2 Ω :=
  ((WithLp.linearEquiv 2 ℂ (NeumannHalfOrder.L2 Ω × PiLp 2 (fun _ : Fin n => NeumannHalfOrder.L2 Ω))).toLinearMap |>
    fun e => (LinearMap.fst ℂ (NeumannHalfOrder.L2 Ω) _).comp e).comp (H1Submodule Ω).subtype |>.mkContinuous 1
    fun p => by
      have hsq : ‖p.1.fst‖ ^ 2 ≤ ‖p.1‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      simpa [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A bounded domain `Ω ⊂ ℝ^n` such that the embedding `H¹(Ω) ↪ L²(Ω)` is compact:
open, bounded, connected, and `h1ToL2 n Ω` is a compact operator. -/
def IsBoundedDomainCompactH1 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ IsCompactOperator (h1ToL2 n Ω)

end PolyaCylinders
