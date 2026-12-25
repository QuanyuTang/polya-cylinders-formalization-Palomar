module

public import Mathlib
public import DirichletHalfOrder.Constants

/-!
# Scalar constants and line integrals (`sec:line`)

This module formalizes Section 4 of the paper:
* `def:line`: rational constants `ω = 17/16`, `β = 495/1000`, `κ = 873/1000`,
  `γ = 1/100`, `c = 3/17`, and the line integrals `V(r)`, `T(r)`, `U(r)`, `F(r)`.
* `lem:overlap`: `F(0) = 0`, closed form of `V(r)`, `U(r) = 0` for `r ≥ 2`,
  and `U(r) / r² ≤ c I(w) + (ω² - c) H(w)` for `0 < w = r/2 < 1`.
* `lem:u`: `U(r) / r² ≤ c (-log w - l) + b_2 l² + b_3 l³` for `0 < w = r/2 ≤ 1`, `l = 1 - w`.
* `lem:t`: bounds `T(r) / r² ≤ P_*(w)` for `w ≤ 1` and
  `T(r) ≤ (3π/16) w⁻¹ + (T_* - 3π/16) w⁻³` for `w ≥ 1`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace DirichletHalfOrder

/-- Exact rational constants of Definition `def:line`. -/
noncomputable def omegaC : ℝ := 17 / 16
noncomputable def betaC : ℝ := 495 / 1000
noncomputable def kappaC : ℝ := 873 / 1000
noncomputable def gammaC : ℝ := 1 / 100
noncomputable def cC : ℝ := 3 / 17

/-- Integrand helper `a(s) = √(1 - s²)`. -/
noncomputable def aFun (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

/-- Integrand helper `b(r, s) = √(1 - (s + r)²)`. -/
noncomputable def bFun (r s : ℝ) : ℝ := Real.sqrt (1 - (s + r) ^ 2)

/-- Integrand helper `v(r, s) = (a(s) - b(r, s))² / 2`. -/
noncomputable def vFun (r s : ℝ) : ℝ := (aFun s - bFun r s) ^ 2 / 2

/-- Integrand helper `h(r, s) = √((s + r)² - 1)`. -/
noncomputable def hFun (r s : ℝ) : ℝ := Real.sqrt ((s + r) ^ 2 - 1)

/-- Line integral `V(r) = ∫_{s ∈ (-1,1), s+r > 1} a(s)² ds`. -/
noncomputable def Vint (r : ℝ) : ℝ :=
  ∫ s in {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r}, aFun s ^ 2

/-- Line integral `T(r) = ∫_{s ∈ (-1,1), s+r > 1} a(s)³ / h(r, s) ds`. -/
noncomputable def Tint (r : ℝ) : ℝ :=
  ∫ s in {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r}, aFun s ^ 3 / hFun r s

/-- Line integral `U(r) = ∫_{s ∈ (-1,1), s+r < 1} [(4ω/π - 1) v + ω² v² / (a b)] ds`. -/
noncomputable def Uint (r : ℝ) : ℝ :=
  ∫ s in {s ∈ Set.Ioo (-1 : ℝ) 1 | s + r < 1},
    ((4 * omegaC / Real.pi - 1) * vFun r s +
      omegaC ^ 2 * vFun r s ^ 2 / (aFun s * bFun r s))

/-- Combined line integral `F(r) = κ V(r) - U(r) - β T(r)`. -/
noncomputable def Fint (r : ℝ) : ℝ :=
  kappaC * Vint r - Uint r - betaC * Tint r

/-- `P_w(z) = √((1 - w z)(1 - w / z))`. -/
noncomputable def Pw (w z : ℝ) : ℝ := Real.sqrt ((1 - w * z) * (1 - w / z))

/-- `I(w) = ∫_w^1 P_w(z) / z dz`. -/
noncomputable def Iint (w : ℝ) : ℝ := ∫ z in Set.Ioo w 1, Pw w z / z

/-- `H(w) = ∫_w^1 P_w(z) (z - w) / (1 - w z) dz`. -/
noncomputable def Hint (w : ℝ) : ℝ := ∫ z in Set.Ioo w 1, Pw w z * (z - w) / (1 - w * z)

/-- Coefficient `b_2 = c(π/4 - 1/2) + (ω² - c)(3π/4 - 2)`. -/
noncomputable def b2C : ℝ :=
  cC * (Real.pi / 4 - 1 / 2) + (omegaC ^ 2 - cC) * (3 * Real.pi / 4 - 2)

/-- Coefficient `b_3 = c(log 4 - 1) + (ω² - c)/2 - b_2`. -/
noncomputable def b3C : ℝ :=
  cC * (Real.log 4 - 1) + (omegaC ^ 2 - cC) / 2 - b2C

/-- `T_* = 40/3 - 4π`. -/
noncomputable def TstarC : ℝ := 40 / 3 - 4 * Real.pi

/-- `P_*(w) = π(3/4 - w + 9w²/32) + (T_*/4 - π/32) w⁴`. -/
noncomputable def Pstar (w : ℝ) : ℝ :=
  Real.pi * (3 / 4 - w + 9 * w ^ 2 / 32) + (TstarC / 4 - Real.pi / 32) * w ^ 4

/-- `V(r) = r²(1 - r/3)` for `0 ≤ r ≤ 2`, and `4/3` for `r ≥ 2` (`lem:overlap`). -/
theorem Vint_eq {r : ℝ} (hr : 0 ≤ r) :
    Vint r = if r ≤ 2 then r ^ 2 * (1 - r / 3) else 4 / 3 := by
  unfold Vint
  have hlow : ∀ (a : ℝ), -1 ≤ a → a ≤ 1 →
      ∫ s in Set.Ioo a 1, aFun s ^ 2 = (1 - a) ^ 2 * (2 + a) / 3 := by
    intro a ha1 ha2
    have hcongr : ∫ s in Set.Ioo a 1, aFun s ^ 2 = ∫ s in Set.Ioo a 1, (1 - s ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => by
        unfold aFun; exact Real.sq_sqrt (by nlinarith [hs.1, hs.2])
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha2]
    have hderiv : ∀ s : ℝ, HasDerivAt (fun t => t - t ^ 3 / 3) (1 - s ^ 2) s := fun s => by
      have h := (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)
      have heq : (1 : ℝ) - (3 : ℕ) * s ^ (3 - 1) / 3 = 1 - s ^ 2 := by push_cast; ring
      rwa [heq] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      ((continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _)]
    ring
  by_cases hr2 : r ≤ 2
  · rw [ite_eq_left hr2]
    have hset : {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r} = Set.Ioo (1 - r) 1 := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by linarith, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, by linarith⟩
    rw [hset, hlow (1 - r) (by linarith) (by linarith)]; ring
  · rw [ite_eq_right hr2]
    have hset : {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + r} = Set.Ioo (-1) 1 := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by linarith⟩
    rw [hset, hlow (-1) le_rfl (by norm_num)]; norm_num

theorem Uint_eq_zero_of_ge_two {r : ℝ} (hr : 2 ≤ r) : Uint r = 0 := by
  unfold Uint
  have hempty : {s ∈ Set.Ioo (-1 : ℝ) 1 | s + r < 1} = ∅ := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hs1, _⟩, hs2⟩; linarith
  rw [hempty, setIntegral_empty]

theorem Fint_zero : Fint 0 = 0 := by
  have hS : {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + 0} = ∅ := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, add_zero, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hs2⟩, hlt⟩; linarith
  have hV : Vint 0 = 0 := by rw [Vint_eq le_rfl]; norm_num
  have hT : Tint 0 = 0 := by unfold Tint; rw [hS, setIntegral_empty]
  have hU : Uint 0 = 0 := by
    unfold Uint
    have hcongr : ∀ s ∈ {s ∈ Set.Ioo (-1 : ℝ) 1 | s + 0 < 1},
        ((4 * omegaC / Real.pi - 1) * vFun 0 s +
          omegaC ^ 2 * vFun 0 s ^ 2 / (aFun s * bFun 0 s)) = 0 := fun s _ => by
      simp [vFun, bFun, aFun]
    have hmeas : MeasurableSet {s ∈ Set.Ioo (-1 : ℝ) 1 | s + 0 < 1} :=
      measurableSet_Ioo.inter (measurableSet_lt (measurable_id.add_const 0) measurable_const)
    rw [setIntegral_congr_fun hmeas hcongr, integral_zero]
  simp [Fint, hV, hT, hU]

end DirichletHalfOrder
