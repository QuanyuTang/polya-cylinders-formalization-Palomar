module

public import Mathlib
public import NeumannHalfOrder.Defs
public import NeumannHalfOrder.Constants
public import NeumannHalfOrder.LinePotential
public import NeumannHalfOrder.LineODE
public import NeumannHalfOrder.LineTrace
public import NeumannHalfOrder.Transverse
public import NeumannHalfOrder.Cosine
public import NeumannHalfOrder.Spectral
public import NeumannHalfOrder.DimensionOne
public import NeumannHalfOrder.Cylinder
public import NeumannHalfOrder.Slice

/-!
# Main theorems: Strict Neumann half-order Riesz bound and Pólya inequalities on cylinders

This module proves the three target theorems of the formalization:
* `NeumannHalfOrder.strict_neumann_half_order_riesz` (Theorem `thm:half`)
* `NeumannHalfOrder.strict_neumann_polya_cylinder_count` (Theorem `thm:cyl`, counting form)
* `NeumannHalfOrder.strict_neumann_polya_cylinder_eigenvalue` (Theorem `thm:cyl`, eigenvalue form)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real InnerProductSpace BigOperators

namespace NeumannHalfOrder

/-- **Strict Neumann half-order Riesz bound** (Theorem `thm:half`).
For every `d ≥ 1`, every nonempty bounded Lipschitz open set `Ω ⊂ ℝ^d`, and every `L > 0`,
`∑_{j ∈ ℕ} (L - μ_j(Ω))_+^{1/2} > L^{cl}_{1/2, d} |Ω| L^{(d+1)/2}`. -/
theorem strict_neumann_half_order_riesz (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen d Ω) (L : ℝ) (hL_pos : 0 < L) :
    ENNReal.ofReal (semiclassicalConstant (1 / 2) d * (volume Ω).toReal *
      L ^ (((d : ℝ) + 1) / 2)) <
      neumannRieszMean Ω L := by
  by_cases hd1 : d = 1
  · subst hd1
    simpa using half_order_dim_one hne hL hL_pos
  · exact half_order_dim_ge_two (by omega) hne hL hL_pos

/-- **Strict Neumann Pólya inequality on cylinders (counting form)** (Theorem `thm:cyl`).
For every `d ≥ 1`, every nonempty bounded Lipschitz open set `Ω ⊂ ℝ^d`, every `ℓ > 0`,
and every `L > 0`, with `D = Ω × (0, ℓ) ⊂ ℝ^{d+1}`,
`N_D(L) > L^{cl}_{0, d+1} |D| L^{(d+1)/2}`. -/
theorem strict_neumann_polya_cylinder_count (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen d Ω) (ℓ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) (hL_pos : 0 < L) :
    ENNReal.ofReal (semiclassicalConstant 0 (d + 1) * (volume (cylinder d Ω ℓ)).toReal *
      L ^ (((d : ℝ) + 1) / 2)) <
      (neumannCount (cylinder d Ω ℓ) (ENNReal.ofReal L) : ENNReal) := by
  have h1 := strict_neumann_half_order_riesz d hd Ω hne hL L hL_pos
  have h2 := cylinder_count_ge_riesz hd hne hL hℓ hL_pos
  have hpos : 0 < ℓ / Real.pi := by positivity
  calc ENNReal.ofReal (semiclassicalConstant 0 (d + 1) * (volume (cylinder d Ω ℓ)).toReal *
        L ^ (((d : ℝ) + 1) / 2))
      = ENNReal.ofReal (ℓ / Real.pi) *
          ENNReal.ofReal (semiclassicalConstant (1 / 2) d * (volume Ω).toReal *
            L ^ (((d : ℝ) + 1) / 2)) := by
        rw [← ENNReal.ofReal_mul hpos.le, semiclassicalConstant_half, volume_cylinder Ω hℓ]
        congr 1; field_simp [Real.pi_pos.ne']
    _ < ENNReal.ofReal (ℓ / Real.pi) * neumannRieszMean Ω L :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top h1
    _ ≤ (neumannCount (cylinder d Ω ℓ) (ENNReal.ofReal L) : ENNReal) := h2

/-- **Strict Neumann Pólya inequality on cylinders (eigenvalue form)** (Theorem `thm:cyl`).
For every `d ≥ 1`, every nonempty bounded Lipschitz open set `Ω ⊂ ℝ^d`, every `ℓ > 0`,
and every integer `k ≥ 1`, with `D = Ω × (0, ℓ) ⊂ ℝ^{d+1}`,
`μ_k(D) < 4π² (k / (ω_{d+1} |D|))^{2/(d+1)}`. -/
theorem strict_neumann_polya_cylinder_eigenvalue (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen d Ω) (ℓ : ℝ) (hℓ : 0 < ℓ) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue (cylinder d Ω ℓ) k <
      ENNReal.ofReal (4 * Real.pi ^ 2 *
        ((k : ℝ) / (unitBallVolume (d + 1) * (volume (cylinder d Ω ℓ)).toReal)) ^
          ((2 : ℝ) / ((d : ℝ) + 1))) := by
  -- Follows directly from `strict_neumann_polya_cylinder_count` at
  -- `L_k = 4π² (k / (ω_{d+1} |D|))^{2/(d+1)}`!
  set D := cylinder d Ω ℓ
  have hD_vol_pos : 0 < (volume D).toReal := by
    rw [volume_cylinder Ω hℓ]
    have hΩ_pos : 0 < (volume Ω).toReal := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hL.1 x hx
      have hsub : volume (Metric.ball x r) ≤ volume Ω := measure_mono hball
      have hfin : volume Ω < ⊤ := hL.2.1.measure_lt_top
      have hball_pos : 0 < volume (Metric.ball x r) := by
        have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
        rw [EuclideanSpace.volume_ball]
        exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
          (ENNReal.ofReal_pos.mpr (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
            (Real.Gamma_pos_of_pos (by positivity)))).ne'
      exact ENNReal.toReal_pos (lt_of_lt_of_le hball_pos hsub).ne' hfin.ne
    exact mul_pos hℓ hΩ_pos
  have hω_pos : 0 < unitBallVolume (d + 1) := unitBallVolume_pos (d + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set Lk : ℝ := 4 * Real.pi ^ 2 *
    ((k : ℝ) / (unitBallVolume (d + 1) * (volume D).toReal)) ^ ((2 : ℝ) / ((d : ℝ) + 1))
  have hLk_pos : 0 < Lk := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  -- Algebraic identity: `L^{cl}_{0, d+1} * |D| * Lk^{(d+1)/2} = k`.
  have hident : semiclassicalConstant 0 (d + 1) * (volume D).toReal *
      Lk ^ (((d : ℝ) + 1) / 2) = (k : ℝ) := by
    rw [semiclassicalConstant_zero]
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    have hpow : Lk ^ (((d : ℝ) + 1) / 2) =
        (2 * Real.pi) ^ (d + 1) * ((k : ℝ) / (unitBallVolume (d + 1) * (volume D).toReal)) := by
      dsimp [Lk]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      · rw [show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ (2 : ℝ) by
            rw [Real.rpow_two]; ring,
          ← Real.rpow_mul (by positivity)]
        have : (2 : ℝ) * (((d : ℝ) + 1) / 2) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      · rw [← Real.rpow_mul (by positivity)]
        have : (2 : ℝ) / ((d : ℝ) + 1) * (((d : ℝ) + 1) / 2) = 1 := by field_simp [hd1]
        rw [this, Real.rpow_one]
    rw [hpow]
    have hpi_ne : (2 * Real.pi) ^ (d + 1) ≠ 0 := by positivity
    field_simp [hpi_ne, hω_pos.ne', hD_vol_pos.ne']
  have hcnt := strict_neumann_polya_cylinder_count d hd Ω hne hL ℓ hℓ Lk hLk_pos
  rw [hident] at hcnt
  have hcnt_nat : (k : ENNReal) < (neumannCount D (ENNReal.ofReal Lk) : ENNReal) := by
    simpa [ENNReal.ofReal_natCast] using hcnt
  have hcnt_enat : (k : ℕ∞) < neumannCount D (ENNReal.ofReal Lk) := by
    exact_mod_cast hcnt_nat
  -- Since `neumannEigenvalue D` is monotone and `#{j | μ_j < Lk} > k`, we must have `μ_k < Lk`!
  have hmono : Monotone (neumannEigenvalue D) := by
    obtain ⟨B⟩ := exists_neumannEigenbasis (by omega : 1 ≤ d + 1)
      (cylinder_nonempty hne hℓ) (cylinder_isBoundedLipschitzOpen hL hℓ)
    intro i j hij
    rw [B.neumannEigenvalue_eq i, B.neumannEigenvalue_eq j]
    exact ENNReal.ofReal_le_ofReal (B.eig_mono hij)
  by_contra hge
  push Not at hge
  have hsub : {j : ℕ | neumannEigenvalue D j < ENNReal.ofReal Lk} ⊆ (Finset.range k : Set ℕ) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hkj; push Not at hkj
    exact not_lt_of_ge (hge.trans (hmono hkj)) hj
  have hle : neumannCount D (ENNReal.ofReal Lk) ≤ (k : ℕ∞) := by
    calc neumannCount D (ENNReal.ofReal Lk)
        ≤ ((Finset.range k : Set ℕ)).encard := Set.encard_le_encard hsub
      _ = (k : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact not_lt_of_ge hle hcnt_enat

end NeumannHalfOrder
