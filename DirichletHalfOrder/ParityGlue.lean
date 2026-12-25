module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DirichletHalfOrder.ParityCont
public import DirichletHalfOrder.ParitySimplex
public import DirichletHalfOrder.ParityBottom

/-!
# Degree mod 2 continuation on `[0, 1]^{p+1}` (`lem:parity`)

This module glues together `ParityCont`, `ParitySimplex`, and `ParityBottom` to prove
the unconditional, sorry-free PL parity-continuation theorem `degree_mod2_continuation`:

For any `p ≥ 1`, continuous map `F : [0, 1]^{p+1} → ℝ^p` with:
* no zeros on the side walls `∃ i < p, x_i ∈ {0, 1}`,
* an interior zero `x₀ ∈ (0, 1)^p` on the bottom face `x_p = 0`,
* a `1/4`-Lipschitz deviation `x ↦ x - D⁻¹ F(x, 0)` from an invertible linear map `D`,

there exists `x ∈ [0, 1]^p` with `F(x, 1) = 0`.
-/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace DirichletHalfOrder

/-! ### Part 1: Positive Freudenthal triangulation of `[0, n]^{p+1}` -/

/-- A top-dimensional `(p+1)`-simplex in the Freudenthal triangulation of `[0, n]^{p+1}`. -/
structure PosSimplex (p n : ℕ) where
  cube : Fin (p + 1) → Fin n
  perm : Equiv.Perm (Fin (p + 1))
  deriving DecidableEq

instance (p n : ℕ) : Fintype (PosSimplex p n) :=
  Fintype.ofEquiv ((Fin (p + 1) → Fin n) × Equiv.Perm (Fin (p + 1)))
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun s => (s.cube, s.perm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The `k`-th vertex (`0 ≤ k ≤ p + 1`) of a positive Freudenthal simplex in `{0, ..., n}^{p+1}`. -/
def posVert {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) : Fin (p + 1) → Fin (n + 1) :=
  fun i => ⟨(s.cube i).val + if (s.perm.symm i).val < k.val then 1 else 0, by
    have := (s.cube i).isLt; split_ifs <;> omega⟩

/-- Cyclic shift on `Fin (m + 1)`: `posRotFin 0 = last`, `posRotFin (r + 1) = r`. -/
def posRotFin {m : ℕ} : Equiv.Perm (Fin (m + 1)) where
  toFun r := if h : r.val = 0 then Fin.last m else ⟨r.val - 1, by omega⟩
  invFun r := if h : r.val = m then 0 else ⟨r.val + 1, by omega⟩
  left_inv r := by
    apply Fin.ext; dsimp only
    by_cases h0 : r.val = 0
    · simp [h0, Fin.last]
    · simp [h0, show r.val - 1 ≠ m by omega]; omega
  right_inv r := by
    apply Fin.ext; dsimp only
    by_cases hm : r.val = m
    · simp [hm, Fin.last]
    · simp [hm]

lemma posRotFin_zero {m : ℕ} : posRotFin (0 : Fin (m + 1)) = Fin.last m := by
  apply Fin.ext; simp [posRotFin]

lemma posRotFin_pos {m : ℕ} (r : Fin (m + 1)) (hr : 0 < r.val) :
    posRotFin r = ⟨r.val - 1, by omega⟩ := by
  apply Fin.ext; simp [posRotFin, show r ≠ 0 from fun h => by subst h; simp at hr]

lemma posRotFin_symm_last {m : ℕ} : posRotFin.symm (Fin.last m) = 0 := by
  apply Fin.ext; simp [posRotFin, Fin.last]

lemma posRotFin_symm_lt {m : ℕ} (r : Fin (m + 1)) (hr : r.val < m) :
    posRotFin.symm r = ⟨r.val + 1, by omega⟩ := by
  apply Fin.ext; simp [posRotFin, show r.val ≠ m by omega]

/-- A facet `(s, k)` lies on the outer boundary of `[0, n]^{p+1}`.
Note: omitting vertex `0` forces `x_{π 0} = c_{π 0} + 1`, so `k = 0` is on the UPPER face `x_{π 0} = n`;
omitting vertex `p + 1` forces `x_{π p} = c_{π p}`, so `k = p + 1` is on the LOWER face `x_{π p} = 0`. -/
def IsPosBdry {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) : Prop :=
  (k.val = 0 ∧ (s.cube (s.perm 0)).val + 1 = n) ∨
  (k.val = p + 1 ∧ (s.cube (s.perm (Fin.last p))).val = 0)

instance {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) : Decidable (IsPosBdry s k) := by
  unfold IsPosBdry; infer_instance

/-- Unordered vertex set of facet `(s, k)`. -/
def posFacetSet {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) :
    Set (Fin (p + 1) → Fin (n + 1)) :=
  Set.range fun j : Fin (p + 1) => posVert s (k.succAbove j)

/-- Explicit interior facet-pairing involution on `PosSimplex p n × Fin (p + 2)`. -/
def posPair {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) :
    PosSimplex p n × Fin (p + 2) :=
  if hmid : 0 < k.val ∧ k.val < p + 1 then
    let j0 : Fin (p + 1) := ⟨k.val - 1, by omega⟩
    let j1 : Fin (p + 1) := ⟨k.val, by omega⟩
    (⟨s.cube, (Equiv.swap j0 j1).trans s.perm⟩, k)
  else if hk0 : k.val = 0 then
    let i0 := s.perm 0
    if hlt : (s.cube i0).val + 1 < n then
      (⟨Function.update s.cube i0 ⟨(s.cube i0).val + 1, hlt⟩, posRotFin.symm.trans s.perm⟩,
        Fin.last (p + 1))
    else (s, k)
  else
    let ip := s.perm (Fin.last p)
    if hpos : 0 < (s.cube ip).val then
      (⟨Function.update s.cube ip ⟨(s.cube ip).val - 1, by omega⟩, posRotFin.trans s.perm⟩, 0)
    else (s, k)

theorem posPair_ne {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) (hint : ¬IsPosBdry s k) :
    posPair s k ≠ (s, k) := by
  unfold posPair
  by_cases hmid : 0 < k.val ∧ k.val < p + 1
  · rw [dite_eq_left hmid]; intro heq
    have hperm := congrArg (fun x => x.1.perm) heq
    have h1 := congrArg (fun π : Equiv.Perm (Fin (p + 1)) => π ⟨k.val - 1, by omega⟩) hperm
    simp only [Equiv.trans_apply, Equiv.swap_apply_left] at h1
    have h2 := congrArg Fin.val (s.perm.injective h1); dsimp only at h2; omega
  · rw [dite_eq_right hmid]
    by_cases hk0 : k.val = 0
    · rw [dite_eq_left hk0]
      have hlt : (s.cube (s.perm 0)).val + 1 < n := by
        by_contra h; have := (s.cube (s.perm 0)).isLt
        exact hint (Or.inl ⟨hk0, by omega⟩)
      rw [dite_eq_left hlt]; intro heq
      have := congrArg (fun x => x.2.val) heq; simp [Fin.last] at this; omega
    · rw [dite_eq_right hk0]
      have hkl : k.val = p + 1 := by omega
      have hpos : 0 < (s.cube (s.perm (Fin.last p))).val := by
        by_contra h; exact hint (Or.inr ⟨hkl, by omega⟩)
      rw [dite_eq_left hpos]; intro heq
      have := congrArg (fun x => x.2.val) heq; simp at this; omega

theorem posPair_not_bdry {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) (hint : ¬IsPosBdry s k) :
    ¬IsPosBdry (posPair s k).1 (posPair s k).2 := by
  unfold posPair
  by_cases hmid : 0 < k.val ∧ k.val < p + 1
  · rw [dite_eq_left hmid]
    rintro (⟨h0, _⟩ | ⟨h1, _⟩)
    · dsimp only at h0; omega
    · dsimp only at h1; omega
  · rw [dite_eq_right hmid]
    by_cases hk0 : k.val = 0
    · rw [dite_eq_left hk0]
      have hlt : (s.cube (s.perm 0)).val + 1 < n := by
        by_contra h; have := (s.cube (s.perm 0)).isLt
        exact hint (Or.inl ⟨hk0, by omega⟩)
      rw [dite_eq_left hlt]
      rintro (⟨h0, _⟩ | ⟨_, hbot⟩)
      · simp [Fin.last] at h0
      · change (Function.update s.cube (s.perm 0) _ ((posRotFin.symm.trans s.perm) (Fin.last p))).val = 0 at hbot
        rw [Equiv.trans_apply, posRotFin_symm_last, Function.update_self] at hbot
        dsimp only at hbot; omega
    · rw [dite_eq_right hk0]
      have hkl : k.val = p + 1 := by omega
      have hpos : 0 < (s.cube (s.perm (Fin.last p))).val := by
        by_contra h; exact hint (Or.inr ⟨hkl, by omega⟩)
      rw [dite_eq_left hpos]
      rintro (⟨_, htop⟩ | ⟨h1, _⟩)
      · change (Function.update s.cube (s.perm (Fin.last p)) _ ((posRotFin.trans s.perm) 0)).val + 1 = n at htop
        rw [Equiv.trans_apply, posRotFin_zero, Function.update_self] at htop
        dsimp only at htop; have := (s.cube (s.perm (Fin.last p))).isLt; omega
      · simp at h1

theorem posPair_invol {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) (hint : ¬IsPosBdry s k) :
    posPair (posPair s k).1 (posPair s k).2 = (s, k) := by
  unfold posPair
  by_cases hmid : 0 < k.val ∧ k.val < p + 1
  · rw [dite_eq_left hmid]; dsimp only; rw [dite_eq_left hmid]
    refine Prod.ext ?_ rfl
    cases s with | mk c π =>
    dsimp only; refine congrArg (PosSimplex.mk c) ?_
    apply Equiv.ext; intro r; simp [Equiv.trans_apply]
  · rw [dite_eq_right hmid]
    by_cases hk0 : k.val = 0
    · rw [dite_eq_left hk0]
      have hlt : (s.cube (s.perm 0)).val + 1 < n := by
        by_contra h; have := (s.cube (s.perm 0)).isLt
        exact hint (Or.inl ⟨hk0, by omega⟩)
      rw [dite_eq_left hlt]; dsimp only
      have hnm : ¬(0 < (Fin.last (p + 1)).val ∧ (Fin.last (p + 1)).val < p + 1) := by simp [Fin.last]
      have hn0 : ¬((Fin.last (p + 1)).val = 0) := by simp [Fin.last]
      rw [dite_eq_right hnm, dite_eq_right hn0]
      have hr : (posRotFin.symm.trans s.perm) (Fin.last p) = s.perm 0 := by
        rw [Equiv.trans_apply, posRotFin_symm_last]
      have hpos' : 0 < (Function.update s.cube (s.perm 0) ⟨(s.cube (s.perm 0)).val + 1, hlt⟩
          ((posRotFin.symm.trans s.perm) (Fin.last p))).val := by
        rw [hr, Function.update_self]; dsimp only; omega
      rw [dite_eq_left hpos']
      refine Prod.ext ?_ (Fin.ext (by simp [hk0]))
      cases s with | mk c π =>
      refine congrArg₂ PosSimplex.mk ?_ (by apply Equiv.ext; intro r; simp [Equiv.trans_apply])
      funext j
      by_cases hj : j = π 0
      · subst hj; apply Fin.ext
        have hu1 : ∀ (f : Fin (p + 1) → Fin n) (a b : Fin (p + 1)) (h : a = b) (v : Fin n),
            Function.update f a v b = v := fun f a b h v => by subst h; simp
        simp only [hu1 _ _ _ hr]
        change (Function.update c (π 0) ⟨(c (π 0)).val + 1, hlt⟩ ((posRotFin.symm.trans π) (Fin.last p))).val - 1 = (c (π 0)).val
        rw [hr, Function.update_self]; dsimp only; omega
      · change (Function.update
          (Function.update c (π 0) ⟨(c (π 0)).val + 1, hlt⟩)
          ((posRotFin.symm.trans π) (Fin.last p))
          ⟨_, _⟩ j) = c j
        rw [Function.update_of_ne (show j ≠ (posRotFin.symm.trans π) (Fin.last p) by
            rw [show (posRotFin.symm.trans π) (Fin.last p) = π 0 from hr]; exact hj),
          Function.update_of_ne hj]
    · rw [dite_eq_right hk0]
      have hkl : k.val = p + 1 := by omega
      have hpos : 0 < (s.cube (s.perm (Fin.last p))).val := by
        by_contra h; exact hint (Or.inr ⟨hkl, by omega⟩)
      rw [dite_eq_left hpos]; dsimp only
      have hnm : ¬(0 < (0 : Fin (p + 2)).val ∧ (0 : Fin (p + 2)).val < p + 1) := by simp
      have h0 : (0 : Fin (p + 2)).val = 0 := rfl
      rw [dite_eq_right hnm, dite_eq_left h0]
      have hr : (posRotFin.trans s.perm) 0 = s.perm (Fin.last p) := by
        rw [Equiv.trans_apply, posRotFin_zero]
      have hlt' : (Function.update s.cube (s.perm (Fin.last p))
          ⟨(s.cube (s.perm (Fin.last p))).val - 1, by omega⟩ ((posRotFin.trans s.perm) 0)).val + 1 < n := by
        rw [hr, Function.update_self]; dsimp only; have := (s.cube (s.perm (Fin.last p))).isLt; omega
      rw [dite_eq_left hlt']
      refine Prod.ext ?_ (Fin.ext (by simp [Fin.last, hkl]))
      cases s with | mk c π =>
      refine congrArg₂ PosSimplex.mk ?_ (by apply Equiv.ext; intro r; simp [Equiv.trans_apply])
      funext j
      by_cases hj : j = π (Fin.last p)
      · subst hj; apply Fin.ext
        have hu1 : ∀ (f : Fin (p + 1) → Fin n) (a b : Fin (p + 1)) (h : a = b) (v : Fin n),
            Function.update f a v b = v := fun f a b h v => by subst h; simp
        simp only [hu1 _ _ _ hr]
        change (Function.update c (π (Fin.last p)) ⟨(c (π (Fin.last p))).val - 1, _⟩ ((posRotFin.trans π) 0)).val + 1 = (c (π (Fin.last p))).val
        rw [hr, Function.update_self]; dsimp only
        have hpos' : 0 < (c (π (Fin.last p))).val := hpos
        omega
      · change (Function.update
          (Function.update c (π (Fin.last p)) ⟨(c (π (Fin.last p))).val - 1, _⟩)
          ((posRotFin.trans π) 0)
          ⟨_, _⟩ j) = c j
        rw [Function.update_of_ne (show j ≠ (posRotFin.trans π) 0 by
            rw [show (posRotFin.trans π) 0 = π (Fin.last p) from hr]; exact hj),
          Function.update_of_ne hj]

theorem posPair_facetSet {p n : ℕ} (s : PosSimplex p n) (k : Fin (p + 2)) (hint : ¬IsPosBdry s k) :
    posFacetSet (posPair s k).1 (posPair s k).2 = posFacetSet s k := by
  unfold posPair
  by_cases hmid : 0 < k.val ∧ k.val < p + 1
  · rw [dite_eq_left hmid]; dsimp only
    let j0 : Fin (p + 1) := ⟨k.val - 1, by omega⟩
    let j1 : Fin (p + 1) := ⟨k.val, by omega⟩
    have hv : ∀ j : Fin (p + 1),
        posVert ⟨s.cube, (Equiv.swap j0 j1).trans s.perm⟩ (k.succAbove j) =
        posVert s (k.succAbove j) := fun j => by
      funext i; apply Fin.ext; unfold posVert; dsimp only
      have hsymm : ((Equiv.swap j0 j1).trans s.perm).symm i = Equiv.swap j0 j1 (s.perm.symm i) := by
        simp [Equiv.trans_apply]
      have hkne : (k.succAbove j).val ≠ k.val := fun h => k.succAbove_ne j (Fin.ext h)
      have hiff : (Equiv.swap j0 j1 (s.perm.symm i)).val < (k.succAbove j).val ↔
          (s.perm.symm i).val < (k.succAbove j).val := by
        by_cases h1 : s.perm.symm i = j0
        · rw [h1, Equiv.swap_apply_left]; dsimp only [j0, j1]; omega
        · by_cases h2 : s.perm.symm i = j1
          · rw [h2, Equiv.swap_apply_right]; dsimp only [j0, j1]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsymm]
      simp only [hiff]
    ext v; simp only [posFacetSet, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, (hv j).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, hv j⟩
  · rw [dite_eq_right hmid]
    by_cases hk0 : k.val = 0
    · rw [dite_eq_left hk0]; dsimp only
      have hlt : (s.cube (s.perm 0)).val + 1 < n := by
        by_contra h; have := (s.cube (s.perm 0)).isLt
        exact hint (Or.inl ⟨hk0, by omega⟩)
      rw [dite_eq_left hlt]; dsimp only
      have hv : ∀ j : Fin (p + 1),
          posVert ⟨Function.update s.cube (s.perm 0) ⟨(s.cube (s.perm 0)).val + 1, hlt⟩,
              posRotFin.symm.trans s.perm⟩ ((Fin.last (p + 1)).succAbove j) =
          posVert s (k.succAbove j) := fun j => by
        funext i; apply Fin.ext; unfold posVert; dsimp only
        have hs_val : ((Fin.last (p + 1)).succAbove j).val = j.val := by simp [Fin.succAbove_last]
        have hk_val : (k.succAbove j).val = j.val + 1 := by
          have : k = 0 := Fin.ext hk0; subst this; simp
        have hsymm : (posRotFin.symm.trans s.perm).symm i = posRotFin (s.perm.symm i) := by
          simp
        rw [hsymm, hs_val, hk_val]
        by_cases hi : i = s.perm 0
        · subst hi; rw [s.perm.symm_apply_apply 0, posRotFin_zero, Function.update_self]
          dsimp only; simp [show ¬(p < j.val) by omega]
        · have hne0 : 0 < (s.perm.symm i).val := by
            by_contra h0; push Not at h0
            have hs0 : s.perm.symm i = 0 := Fin.ext (Nat.le_zero.mp h0)
            exact hi (by rw [← s.perm.apply_symm_apply i, hs0])
          rw [posRotFin_pos _ hne0, Function.update_of_ne hi]; dsimp only
          have hiff : (s.perm.symm i).val - 1 < j.val ↔ (s.perm.symm i).val < j.val + 1 := by omega
          simp only [hiff]
      ext v; simp only [posFacetSet, Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, by simpa using (hv j).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, by simpa using hv j⟩
    · rw [dite_eq_right hk0]
      have hkl : k.val = p + 1 := by omega
      have hpos : 0 < (s.cube (s.perm (Fin.last p))).val := by
        by_contra h; exact hint (Or.inr ⟨hkl, by omega⟩)
      rw [dite_eq_left hpos]; dsimp only
      have hv : ∀ j : Fin (p + 1),
          posVert ⟨Function.update s.cube (s.perm (Fin.last p))
              ⟨(s.cube (s.perm (Fin.last p))).val - 1, by omega⟩,
              posRotFin.trans s.perm⟩ ((0 : Fin (p + 2)).succAbove j) =
          posVert s (k.succAbove j) := fun j => by
        funext i; apply Fin.ext; unfold posVert; dsimp only
        have h0_val : ((0 : Fin (p + 2)).succAbove j).val = j.val + 1 := by simp
        have hk_val : (k.succAbove j).val = j.val := by
          have : k = Fin.last (p + 1) := Fin.ext hkl; subst this; simp [Fin.succAbove_last]
        have hsymm : (posRotFin.trans s.perm).symm i = posRotFin.symm (s.perm.symm i) := by
          simp
        rw [hsymm, h0_val, hk_val]
        by_cases hi : i = s.perm (Fin.last p)
        · subst hi; rw [s.perm.symm_apply_apply _, posRotFin_symm_last, Function.update_self]
          dsimp only; simp [show ¬(p < j.val) by omega]; omega
        · have hnep : (s.perm.symm i).val < p := by
            by_contra hge; push Not at hge
            have hlast : s.perm.symm i = Fin.last p := Fin.ext (by simp [Fin.last]; omega)
            exact hi (by rw [← s.perm.apply_symm_apply i, hlast])
          rw [posRotFin_symm_lt _ hnep, Function.update_of_ne hi]; dsimp only
          have hiff : (s.perm.symm i).val + 1 < j.val + 1 ↔ (s.perm.symm i).val < j.val := by omega
          simp only [hiff]
      ext v; simp only [posFacetSet, Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, by simpa using (hv j).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, by simpa using hv j⟩

/-! ### Part 2: Finite fixed-point-free involution parity -/

lemma even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α) (τ : α → α)
    (hmaps : ∀ a ∈ S, τ a ∈ S)
    (hinv : ∀ a ∈ S, τ (τ a) = a)
    (hne : ∀ a ∈ S, τ a ≠ a) :
    Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hemp : S = ∅
    · subst hemp; simp at hcard; subst hcard; exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hτa : τ a ∈ S := hmaps a ha
      have hneq : τ a ≠ a := hne a ha
      let S' := (S.erase a).erase (τ a)
      have hcard' : S'.card + 2 = S.card := by
        have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        have h2 : τ a ∈ S.erase a := Finset.mem_erase.mpr ⟨hneq, hτa⟩
        have h3 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h2
        omega
      have hmaps' : ∀ b ∈ S', τ b ∈ S' := fun b hb => by
        have hb1 : b ≠ τ a := (Finset.mem_erase.mp hb).1
        have hb2 : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have hbS : b ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmaps b hbS⟩⟩
        · intro heq; exact hb2 (by rw [← hinv b hbS, heq, hinv a ha])
        · intro heq; exact hb1 (by rw [← hinv b hbS, heq])
      have hev := ih S'.card (by omega) S' hmaps'
        (fun b hb => hinv b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2)
        (fun b hb => hne b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2) rfl
      rw [← hcard, ← hcard']
      exact hev.add ⟨1, rfl⟩

/-! ### Part 3: Genericity of vertex values via `exists_ne_zero_of_isRealPoly` -/

private lemma exists_poly_prod_ne_zero {K : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → (Fin K → ℝ) → ℝ)
    (hfp : ∀ i ∈ s, IsRealPoly (f i)) (hfnz : ∀ i ∈ s, ∃ y, f i y ≠ 0) :
    ∃ y, (∏ i ∈ s, f i y) ≠ 0 := by
  have hcont_poly : ∀ (g : (Fin K → ℝ) → ℝ), IsRealPoly g → Continuous g := fun g hg => by
    induction hg with
    | const c => exact continuous_const
    | coord r => exact continuous_apply r
    | add _ _ ih1 ih2 => exact ih1.add ih2
    | mul _ _ ih1 ih2 => exact ih1.mul ih2
    | neg _ ih => exact ih.neg
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨y1, hy1⟩ := ih (fun j hj => hfp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfnz j (Finset.mem_insert_of_mem hj))
    have hopen : IsOpen {y : Fin K → ℝ | (∏ j ∈ t, f j y) ≠ 0} :=
      isOpen_ne_fun (hcont_poly _ (isRealPoly_prod _ fun j hj => hfp j (Finset.mem_insert_of_mem hj))) continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen y1 hy1
    obtain ⟨y2, hy2_box, hy2_ne⟩ := exists_ne_zero_of_isRealPoly (hfp i (Finset.mem_insert_self i t))
      (hfnz i (Finset.mem_insert_self i t)) (fun r => y1 r - δ / 2) (fun r => y1 r + δ / 2) (fun _ => by linarith)
    have hy2_ball : y2 ∈ Metric.ball y1 δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]; intro r
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hy2_box r).1], by linarith [(hy2_box r).2]⟩
    refine ⟨y2, ?_⟩
    rw [Finset.prod_insert hi]; exact mul_ne_zero hy2_ne (hδ hy2_ball)

/-- Every vertex assignment `g₀` on a finite vertex set `V` can be perturbed by `< ε`
at every coordinate to make all `p`-subsets have nonzero determinant and all `(p+1)`-subsets
affinely independent (`FacetAffineIndep`)! -/
theorem exists_generic_labeling {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (g0 : V → Fin p → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → Fin p → ℝ,
      (∀ v j, |g v j - g0 v j| < ε) ∧
      (∀ (w : Fin p → V), Function.Injective w →
        (Matrix.of (fun i j : Fin p => g (w j) i)).det ≠ 0) ∧
      (∀ (w : Fin (p + 1) → V), Function.Injective w →
        FacetAffineIndep (fun i => g (w i))) := by
  classical
  let K := Fintype.card (V × Fin p)
  let e : V × Fin p ≃ Fin K := Fintype.equivFin (V × Fin p)
  let polyP (w : Fin p → V) (y : Fin K → ℝ) : ℝ :=
    (Matrix.of (fun i j : Fin p => y (e (w j, i)))).det
  let polyA (w : Fin (p + 1) → V) (y : Fin K → ℝ) : ℝ :=
    (Matrix.of (fun i j : Fin p => y (e (w j.succ, i)) - y (e (w 0, i)))).det
  have hP_poly : ∀ w : Fin p → V, IsRealPoly (polyP w) := fun w =>
    isRealPoly_det fun i j => IsRealPoly.coord (e (w j, i))
  have hA_poly : ∀ w : Fin (p + 1) → V, IsRealPoly (polyA w) := fun w =>
    isRealPoly_det fun i j => isRealPoly_sub (IsRealPoly.coord (e (w j.succ, i))) (IsRealPoly.coord (e (w 0, i)))
  have hP_nz : ∀ w : Fin p → V, Function.Injective w → ∃ y, polyP w y ≠ 0 := fun w hw => by
    let y : Fin K → ℝ := fun r =>
      if ∃ j : Fin p, e (w j, j) = r then 1 else 0
    refine ⟨y, ?_⟩
    have hmat : Matrix.of (fun i j : Fin p => y (e (w j, i))) = 1 := by
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply, y]
      by_cases hij : i = j
      · subst hij; simp
      · have hno : ¬(∃ j' : Fin p, e (w j', j') = e (w j, i)) := by
          rintro ⟨j', h⟩
          have hp := e.injective h
          exact hij ((Prod.mk.inj hp).2.symm.trans (hw (Prod.mk.inj hp).1))
        rw [ite_eq_right hno, ite_eq_right hij]
    change (Matrix.of (fun i j : Fin p => y (e (w j, i)))).det ≠ 0
    rw [hmat, Matrix.det_one]; exact one_ne_zero
  have hA_nz : ∀ w : Fin (p + 1) → V, Function.Injective w → ∃ y, polyA w y ≠ 0 := fun w hw => by
    let y : Fin K → ℝ := fun r =>
      if ∃ j : Fin p, e (w j.succ, j) = r then 1 else 0
    refine ⟨y, ?_⟩
    have hmat : Matrix.of (fun i j : Fin p => y (e (w j.succ, i)) - y (e (w 0, i))) = 1 := by
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply, y]
      have h0 : ¬(∃ j' : Fin p, e (w j'.succ, j') = e (w 0, i)) := by
        rintro ⟨j', h⟩; exact Fin.succ_ne_zero j' (hw (Prod.mk.inj (e.injective h)).1)
      rw [ite_eq_right h0, sub_zero]
      by_cases hij : i = j
      · subst hij; simp
      · have hno : ¬(∃ j' : Fin p, e (w j'.succ, j') = e (w j.succ, i)) := by
          rintro ⟨j', h⟩
          have hp := e.injective h
          exact hij ((Prod.mk.inj hp).2.symm.trans (Fin.succ_inj.mp (hw (Prod.mk.inj hp).1)))
        rw [ite_eq_right hno, ite_eq_right hij]
    change (Matrix.of (fun i j : Fin p => y (e (w j.succ, i)) - y (e (w 0, i)))).det ≠ 0
    rw [hmat, Matrix.det_one]; exact one_ne_zero
  have hcont_poly : ∀ (f : (Fin K → ℝ) → ℝ), IsRealPoly f → Continuous f := fun f hf => by
    induction hf with
    | const c => exact continuous_const
    | coord r => exact continuous_apply r
    | add _ _ ih1 ih2 => exact ih1.add ih2
    | mul _ _ ih1 ih2 => exact ih1.mul ih2
    | neg _ ih => exact ih.neg
  let SP : Finset (Fin p → V) := Finset.univ.filter fun w => Function.Injective w
  let SA : Finset (Fin (p + 1) → V) := Finset.univ.filter fun w => Function.Injective w
  let bigPoly (y : Fin K → ℝ) : ℝ := (∏ w ∈ SP, polyP w y) * (∏ w ∈ SA, polyA w y)
  have hbig_poly : IsRealPoly bigPoly :=
    (isRealPoly_prod _ fun w _ => hP_poly w).mul (isRealPoly_prod _ fun w _ => hA_poly w)
  have hbig_nz : ∃ y, bigPoly y ≠ 0 := by
    obtain ⟨y1, hy1⟩ := exists_poly_prod_ne_zero SP polyP (fun w _ => hP_poly w)
      (fun w hw => hP_nz w (Finset.mem_filter.mp hw).2)
    obtain ⟨y2, hy2⟩ := exists_poly_prod_ne_zero SA polyA (fun w _ => hA_poly w)
      (fun w hw => hA_nz w (Finset.mem_filter.mp hw).2)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (hcont_poly _ (isRealPoly_prod _ fun w _ => hP_poly w)) continuous_const) y1 hy1
    obtain ⟨y3, hy3_box, hy3_ne⟩ := exists_ne_zero_of_isRealPoly (isRealPoly_prod _ fun w _ => hA_poly w) ⟨y2, hy2⟩
      (fun r => y1 r - δ / 2) (fun r => y1 r + δ / 2) (fun _ => by linarith)
    have hy3_ball : y3 ∈ Metric.ball y1 δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]; intro r
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hy3_box r).1], by linarith [(hy3_box r).2]⟩
    exact ⟨y3, mul_ne_zero (hδ hy3_ball) hy3_ne⟩
  obtain ⟨y, hy_mem, hy_ne⟩ := exists_ne_zero_of_isRealPoly hbig_poly hbig_nz
    (fun r => g0 (e.symm r).1 (e.symm r).2 - ε)
    (fun r => g0 (e.symm r).1 (e.symm r).2 + ε)
    (fun _ => by linarith)
  let g : V → Fin p → ℝ := fun v j => y (e (v, j))
  refine ⟨g, fun v j => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have hm := hy_mem (e (v, j)); simp only [Equiv.symm_apply_apply] at hm
    exact abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · exact fun h0 => (mul_ne_zero_iff.mp hy_ne).1
      (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) h0)
  · exact fun h0 => (mul_ne_zero_iff.mp hy_ne).2
      (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) h0)

/-! ### Part 3b: Positive-orthant layer-cake PL interpolant on `[0, 1]^p` -/

/-- Lower bracket `lowPos u m = min 1 (max 0 (u - (m - 1)))` (`1` when `m = 0`). -/
def lowPos (u : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1 else max 0 (min 1 (u - ((m : ℝ) - 1)))

/-- Upper bracket `highPos u m = max 0 (min 1 (u - m))`. -/
def highPos (u : ℝ) (m : ℕ) : ℝ :=
  max 0 (min 1 (u - (m : ℝ)))

lemma lowPos_mem_Icc (u : ℝ) (m : ℕ) : 0 ≤ lowPos u m ∧ lowPos u m ≤ 1 := by
  unfold lowPos; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma highPos_mem_Icc (u : ℝ) (m : ℕ) : 0 ≤ highPos u m ∧ highPos u m ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma lowPos_cube {c : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    lowPos ((c : ℝ) + t) m = if m ≤ c then 1 else if m = c + 1 then t else 0 := by
  unfold lowPos
  by_cases h0 : m = 0
  · subst h0; simp
  · rw [ite_eq_right h0]
    by_cases hle : m ≤ c
    · rw [ite_eq_left hle]
      have h1 : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
      have hge1 : (1 : ℝ) ≤ (c : ℝ) + t - ((m : ℝ) - 1) := by linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · rw [ite_eq_right hle]
      by_cases heq : m = c + 1
      · subst heq; rw [ite_eq_left rfl]; push_cast
        have : (c : ℝ) + t - ((c : ℝ) + 1 - 1) = t := by ring
        rw [this, min_eq_right ht1, max_eq_right ht0]
      · rw [ite_eq_right heq]
        have h2 : (c : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : c + 2 ≤ m)
        exact max_eq_left (min_le_of_right_le (by linarith))

lemma highPos_cube {c : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    highPos ((c : ℝ) + t) m = if m < c then 1 else if m = c then t else 0 := by
  unfold highPos
  by_cases hlt : m < c
  · rw [ite_eq_left hlt]
    have h1 : (m : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hlt
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ (c : ℝ) + t - (m : ℝ)), max_eq_right zero_le_one]
  · rw [ite_eq_right hlt]
    by_cases heq : m = c
    · rw [ite_eq_left heq, heq]
      rw [show (c : ℝ) + t - (c : ℝ) = t by ring, min_eq_right ht1, max_eq_right ht0]
    · rw [ite_eq_right heq]
      have h2 : (c : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ m)
      exact max_eq_left (min_le_of_right_le (by linarith))

/-- Layer-cake barycentric weight on `[0, n]^p`. -/
def wtBot {p n : ℕ} (hp : 0 < p) (u : Fin p → ℝ) (v : Fin p → Fin (n + 1)) : ℝ :=
  let hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  max 0 ((Finset.univ.inf' hne fun i => lowPos (u i) (v i).val) -
         (Finset.univ.sup' hne fun i => highPos (u i) (v i).val))

lemma wtBot_nonneg {p n : ℕ} (hp : 0 < p) (u : Fin p → ℝ) (v : Fin p → Fin (n + 1)) :
    0 ≤ wtBot hp u v := le_max_left _ _

/-- On a cube `[c, c + 1]^p` sorted by `π` (`t (π 0) ≥ ... ≥ t (π (p-1))`), `wtBot` gives the
exact barycentric weight `t_{π(k-1)} - t_{π(k)}` for the `p + 1` simplex vertices. -/
lemma wtBot_simplex_vert {p n : ℕ} (hp : 0 < p) (c : Fin p → Fin n) (t : Fin p → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (π : Equiv.Perm (Fin p)) (hsort : ∀ i j : Fin p, i ≤ j → t (π j) ≤ t (π i))
    (k : Fin (p + 1)) :
    let v : Fin p → Fin (n + 1) :=
      fun i => ⟨(c i).val + if (π.symm i).val < k.val then 1 else 0, by
        have := (c i).isLt; split_ifs <;> omega⟩
    wtBot hp (fun i => (c i).val + t i) v =
      (if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
      (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩)) := by
  intro v
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hlo_i : ∀ i : Fin p, lowPos ((c i).val + t i) (v i).val =
      if (π.symm i).val < k.val then t i else 1 := fun i => by
    rw [lowPos_cube (ht0 i) (ht1 i)]
    by_cases hlt : (π.symm i).val < k.val
    · simp [v, hlt]
    · simp [v, hlt]
  have hhi_i : ∀ i : Fin p, highPos ((c i).val + t i) (v i).val =
      if (π.symm i).val < k.val then 0 else t i := fun i => by
    rw [highPos_cube (ht0 i) (ht1 i)]
    by_cases hlt : (π.symm i).val < k.val
    · simp [v, hlt]
    · simp [v, hlt]
  have hlo_eq : (Finset.univ.inf' hne fun i => lowPos ((c i).val + t i) (v i).val) =
      if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩) := by
    simp_rw [hlo_i]
    split_ifs with h0
    · apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, hp⟩)).trans_eq (by simp [h0])
      · exact Finset.le_inf' _ _ fun i _ => by simp [h0]
    · apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ (π ⟨k.val - 1, by omega⟩))).trans_eq
          (by simp [show k.val - 1 < k.val by omega])
      · refine Finset.le_inf' _ _ fun i _ => ?_
        split_ifs with hlt
        · have hle : (⟨(π.symm i).val, (π.symm i).isLt⟩ : Fin p) ≤ ⟨k.val - 1, by omega⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          have h := hsort _ _ hle
          have hpi : π ⟨(π.symm i).val, (π.symm i).isLt⟩ = i := by simp
          rwa [hpi] at h
        · exact ht1 (π ⟨k.val - 1, by omega⟩)
  have hhi_eq : (Finset.univ.sup' hne fun i => highPos ((c i).val + t i) (v i).val) =
      if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩) := by
    simp_rw [hhi_i]
    split_ifs with h1
    · apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ => by simp [show (π.symm i).val < k.val by omega]
      · exact (Finset.le_sup' _ (Finset.mem_univ ⟨0, hp⟩)).trans_eq'
          (by simp [show (π.symm ⟨0, hp⟩).val < k.val by omega])
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        split_ifs with hlt
        · exact ht0 (π ⟨k.val, by omega⟩)
        · have hle : (⟨k.val, by omega⟩ : Fin p) ≤ ⟨(π.symm i).val, (π.symm i).isLt⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          have h := hsort _ _ hle
          have hpi : π ⟨(π.symm i).val, (π.symm i).isLt⟩ = i := by simp
          rwa [hpi] at h
      · exact (Finset.le_sup' (fun i => if (π.symm i).val < k.val then 0 else t i)
          (Finset.mem_univ (π ⟨k.val, by omega⟩))).trans_eq' (by simp)
  have hnn : 0 ≤ (if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
      (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩)) := by
    split_ifs with h0 h1
    · norm_num
    · linarith [ht1 (π ⟨k.val, by omega⟩)]
    · linarith [ht0 (π ⟨k.val - 1, by omega⟩)]
    · have := hsort ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      linarith
  change max 0 ((Finset.univ.inf' hne fun i => lowPos ((c i).val + t i) (v i).val) -
    (Finset.univ.sup' hne fun i => highPos ((c i).val + t i) (v i).val)) = _
  rw [hlo_eq, hhi_eq, max_eq_right hnn]

lemma wtBot_eq_zero_of_not_vert {p n : ℕ} (hp : 0 < p) (c : Fin p → Fin n) (t : Fin p → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (π : Equiv.Perm (Fin p)) (hsort : ∀ i j : Fin p, i ≤ j → t (π j) ≤ t (π i))
    (v : Fin p → Fin (n + 1))
    (hnot : ∀ k : Fin (p + 1), (fun i => (v i).val) ≠
      fun i => (c i).val + if (π.symm i).val < k.val then 1 else 0) :
    wtBot hp (fun i => (c i).val + t i) v = 0 := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  unfold wtBot; refine max_eq_left ?_
  by_cases hbox : ∀ i : Fin p, (v i).val = (c i).val ∨ (v i).val = (c i).val + 1
  · by_cases hup : ∀ i j : Fin p, (v i).val = (c i).val + 1 → (v j).val = (c j).val →
        t i ≤ t j → False
    · exfalso
      let S : Finset (Fin p) := Finset.univ.filter fun i => (v i).val = (c i).val + 1
      let k : Fin (p + 1) := ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
      refine hnot k (funext fun i => ?_)
      have hcard_iff : ∀ j : Fin p, (π.symm j).val < S.card ↔ j ∈ S := fun j => by
        have hcnt : (Finset.univ.filter fun r : Fin p => (π.symm r).val < (π.symm j).val).card =
            (π.symm j).val := by
          have heq := Finset.card_bij (s := Finset.univ.filter fun r : Fin p => (π.symm r).val < (π.symm j).val)
            (t := Finset.range (π.symm j).val)
            (fun r _ => (π.symm r).val)
            (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
            (fun _ _ _ _ h => π.symm.injective (Fin.ext h))
            (fun m hm => ⟨π ⟨m, lt_trans (Finset.mem_range.mp hm) (π.symm j).isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hm]⟩, by simp⟩)
          rw [heq, Finset.card_range]
        constructor
        · intro hlt; by_contra hnS
          have hsub : S ⊆ Finset.univ.filter fun r => (π.symm r).val < (π.symm j).val := by
            intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge; push Not at hge
            have := hsort (π.symm j) (π.symm r) (Fin.mk_le_mk.mpr hge)
            simp only [Equiv.apply_symm_apply] at this
            exact hup r j (Finset.mem_filter.mp hr).2 ((hbox j).resolve_right (by simpa [S] using hnS)) this
          have := Finset.card_le_card hsub; omega
        · intro hjS; by_contra hge; push Not at hge
          have hsub : (Finset.univ.filter fun r : Fin p => (π.symm r).val < (π.symm j).val) ⊆ S := by
            intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hvr
            have := hsort (π.symm r) (π.symm j) (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hr).2.le)
            simp only [Equiv.apply_symm_apply] at this
            exact hup j r (Finset.mem_filter.mp hjS).2 ((hbox r).resolve_right hvr) this
          have hnm : j ∉ Finset.univ.filter fun r : Fin p => (π.symm r).val < (π.symm j).val := by simp
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnm (h ▸ hjS)⟩)
          omega
      by_cases hiS : i ∈ S
      · rw [ite_eq_left (by simpa [k] using (hcard_iff i).mpr hiS)]
        exact (Finset.mem_filter.mp hiS).2
      · rw [ite_eq_right (show ¬((π.symm i).val < k.val) from fun h => hiS ((hcard_iff i).mp h)), add_zero]
        exact (hbox i).resolve_right (by simpa [S] using hiS)
    · push Not at hup
      obtain ⟨i, j, hvi, hvj, hle⟩ := hup
      have hlo : (Finset.univ.inf' hne fun r => lowPos ((c r).val + t r) (v r).val) ≤ t i := by
        refine (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq ?_
        rw [lowPos_cube (ht0 i) (ht1 i), hvi]; simp
      have hhi : t j ≤ (Finset.univ.sup' hne fun r => highPos ((c r).val + t r) (v r).val) := by
        refine (Finset.le_sup' (fun r => highPos ((c r).val + t r) (v r).val) (Finset.mem_univ j)).trans_eq' ?_
        rw [highPos_cube (ht0 j) (ht1 j), hvj]; simp
      linarith
  · push Not at hbox
    obtain ⟨i, hne0, hne1⟩ := hbox
    have hlo1 : (Finset.univ.inf' hne fun r => lowPos ((c r).val + t r) (v r).val) ≤ 1 :=
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (lowPos_mem_Icc _ _).2
    have hhi0 : 0 ≤ (Finset.univ.sup' hne fun r => highPos ((c r).val + t r) (v r).val) :=
      (highPos_mem_Icc _ _).1.trans (Finset.le_sup' (fun r => highPos ((c r).val + t r) (v r).val) (Finset.mem_univ i))
    by_cases hlt : (v i).val < (c i).val
    · have hhi : (Finset.univ.sup' hne fun r => highPos ((c r).val + t r) (v r).val) ≥ 1 := by
        refine (Finset.le_sup' (fun r => highPos ((c r).val + t r) (v r).val) (Finset.mem_univ i)).trans_eq' ?_
        rw [highPos_cube (ht0 i) (ht1 i), ite_eq_left hlt]
      linarith
    · have hgt : (c i).val + 1 < (v i).val := by omega
      have hlo : (Finset.univ.inf' hne fun r => lowPos ((c r).val + t r) (v r).val) ≤ 0 := by
        refine (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq ?_
        rw [lowPos_cube (ht0 i) (ht1 i), ite_eq_right (by omega), ite_eq_right (by omega)]
      linarith

/-- Given any `t : Fin p → ℝ`, there exists a permutation `π` sorting `t` in descending order. -/
lemma exists_perm_antitone {p : ℕ} (t : Fin p → ℝ) :
    ∃ π : Equiv.Perm (Fin p), ∀ i j : Fin p, i ≤ j → t (π j) ≤ t (π i) := by
  let π := Tuple.sort fun i : Fin p => OrderDual.toDual (t i)
  refine ⟨π, fun i j hij => ?_⟩
  exact Tuple.monotone_sort (fun r : Fin p => OrderDual.toDual (t r)) hij

/-- On any bottom simplex `(c, π)` with `t ∈ [0, 1]^p` sorted by `π`,
the PL interpolant equals the exact barycentric sum of the `p + 1` simplex vertex values. -/
lemma plBot_eq_bary {p n : ℕ} (hp : 0 < p) (gb : (Fin p → Fin (n + 1)) → Fin p → ℝ)
    (c : Fin p → Fin n) (t : Fin p → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (π : Equiv.Perm (Fin p)) (hsort : ∀ i j : Fin p, i ≤ j → t (π j) ≤ t (π i)) :
    let vtx (k : Fin (p + 1)) : Fin p → Fin (n + 1) :=
      fun i => ⟨(c i).val + if (π.symm i).val < k.val then 1 else 0, by
        have := (c i).isLt; split_ifs <;> omega⟩
    let lam (k : Fin (p + 1)) : ℝ :=
      (if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
      (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩))
    (∑ v : Fin p → Fin (n + 1), wtBot hp (fun i => (c i).val + t i) v • gb v) =
      ∑ k : Fin (p + 1), lam k • gb (vtx k) := by
  intro vtx lam
  have hinj : Function.Injective vtx := fun k1 k2 heq => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · have hi := congrArg Fin.val (congrFun heq (π ⟨k1.val, by omega⟩))
      simp only [vtx, Equiv.symm_apply_apply, show k1.val < k2.val from h, ite_true,
        lt_irrefl, ite_false] at hi; omega
    · have hi := congrArg Fin.val (congrFun heq (π ⟨k2.val, by omega⟩))
      simp only [vtx, Equiv.symm_apply_apply, show k2.val < k1.val from h, ite_true,
        lt_irrefl, ite_false] at hi; omega
  let SV : Finset (Fin p → Fin (n + 1)) := Finset.univ.image vtx
  rw [← Finset.sum_subset (Finset.subset_univ SV)]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wtBot_simplex_vert hp c t ht0 ht1 π hsort k]
  · intro v _ hv
    have hnot : ∀ k : Fin (p + 1), (fun i => (v i).val) ≠
        fun i => (c i).val + if (π.symm i).val < k.val then 1 else 0 := fun k heq =>
      hv (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, funext fun i => Fin.ext (congrFun heq i).symm⟩)
    rw [wtBot_eq_zero_of_not_vert hp c t ht0 ht1 π hsort v hnot, zero_smul]

/-- Telescoping sum `∑ k, lam k = 1` for bottom simplex barycentric coordinates. -/
lemma lam_sum_eq_one {p : ℕ} (t : Fin p → ℝ) (π : Equiv.Perm (Fin p)) :
    (∑ k : Fin (p + 1),
      ((if h0 : k.val = 0 then (1 : ℝ) else t (π ⟨k.val - 1, by omega⟩)) -
       (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩)))) = 1 := by
  let a (m : ℕ) : ℝ := if h0 : m = 0 then 1 else if hm : m ≤ p then t (π ⟨m - 1, by omega⟩) else 0
  have heq : ∀ k : Fin (p + 1),
      ((if h0 : k.val = 0 then (1 : ℝ) else t (π ⟨k.val - 1, by omega⟩)) -
       (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩))) = a k.val - a (k.val + 1) := fun k => by
    unfold a; congr 1
    · by_cases h0 : k.val = 0
      · simp [h0]
      · simp [h0, show k.val ≤ p by omega]
    · by_cases h1 : k.val = p
      · simp [h1]
      · simp [h1, show k.val + 1 ≤ p by omega]
  simp_rw [heq]
  rw [Fin.sum_univ_eq_sum_range (fun m => a m - a (m + 1))]
  have htel : ∀ m : ℕ, ∑ i ∈ Finset.range m, (a i - a (i + 1)) = a 0 - a m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel (p + 1)]
  simp [a]

/-- Exact affine interpolation of the coordinate map: `∑ k, lam k • vtx k = c + t`. -/
lemma lam_bary_coord {p n : ℕ} (c : Fin p → Fin n) (t : Fin p → ℝ) (π : Equiv.Perm (Fin p))
    (i : Fin p) :
    (∑ k : Fin (p + 1),
      ((if h0 : k.val = 0 then (1 : ℝ) else t (π ⟨k.val - 1, by omega⟩)) -
       (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩))) *
      ((c i).val + if (π.symm i).val < k.val then 1 else 0)) = (c i).val + t i := by
  have hsum1 := lam_sum_eq_one t π
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  congr 1
  let r := (π.symm i).val
  have hr : r < p := (π.symm i).isLt
  let a (m : ℕ) : ℝ := if h0 : m = 0 then 1 else if hm : m ≤ p then t (π ⟨m - 1, by omega⟩) else 0
  have heq : ∀ k : Fin (p + 1),
      ((if h0 : k.val = 0 then (1 : ℝ) else t (π ⟨k.val - 1, by omega⟩)) -
       (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩))) *
      (if r < k.val then (1 : ℝ) else 0) =
      if r + 1 ≤ k.val then a k.val - a (k.val + 1) else 0 := fun k => by
    by_cases hlt : r < k.val
    · rw [ite_eq_left hlt, mul_one, ite_eq_left (by omega : r + 1 ≤ k.val)]
      unfold a; congr 1
      · by_cases h0 : k.val = 0
        · omega
        · simp [h0, show k.val ≤ p by omega]
      · by_cases h1 : k.val = p
        · simp [h1]
        · simp [h1, show k.val + 1 ≤ p by omega]
    · rw [ite_eq_right hlt, mul_zero, ite_eq_right (by omega : ¬(r + 1 ≤ k.val))]
  have hsum_eq : ∑ k : Fin (p + 1),
      ((if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
        if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩)) *
        (if (π.symm i).val < k.val then 1 else 0) =
      ∑ m ∈ Finset.range (p + 1), if r + 1 ≤ m then a m - a (m + 1) else 0 := by
    rw [Finset.sum_congr rfl fun k _ => heq k,
      Fin.sum_univ_eq_sum_range (fun m => if r + 1 ≤ m then a m - a (m + 1) else 0) (p + 1)]
  rw [hsum_eq]
  have htel : ∀ m : ℕ, r + 1 ≤ m →
      ∑ j ∈ Finset.range m, (if r + 1 ≤ j then a j - a (j + 1) else 0) = a (r + 1) - a m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases h : r + 1 ≤ m
      · rw [ih h, ite_eq_left h]; ring
      · have heq' : m = r := by omega
        subst heq'
        have h0 : ∑ j ∈ Finset.range r, (if r + 1 ≤ j then a j - a (j + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj; omega)
        rw [h0, ite_eq_right h]; simp
  rw [htel (p + 1) (by omega)]
  have ha1 : a (r + 1) = t i := by
    unfold a; simp [show r + 1 ≠ 0 by omega, show r + 1 ≤ p by omega, r]
  have ha2 : a (p + 1) = 0 := by unfold a; simp
  rw [ha1, ha2, sub_zero]

/-! ### Part 4: Main parity-continuation theorem (`lem:parity`) -/

/-- Check whether facet `(s, k)` contains a zero of the affine interpolant of `g`. -/
def facetHasZero {p n : ℕ} (g : (Fin (p + 1) → Fin (n + 1)) → Fin p → ℝ)
    (s : PosSimplex p n) (k : Fin (p + 2)) : Prop :=
  ∃ lam : Fin (p + 1) → ℝ, (∀ j, 0 < lam j) ∧ (∑ j, lam j = 1) ∧
    (∑ j, lam j • g (posVert s (k.succAbove j))) = 0

set_option maxHeartbeats 800000 in
/-- **Degree mod 2 continuation theorem on `[0, 1]^{p+1}` (`lem:parity`):**
if `F : [0, 1]^{p+1} → ℝ^p` is continuous, has no zeros on the side walls `x_i ∈ {0, 1}` (`i < p`),
and on the bottom face `x_p = 0` is a `1/4`-Lipschitz perturbation of an invertible linear map
around an interior zero `x₀ ∈ (0, 1)^p`, then `F` has a zero on the top face `x_p = 1`. -/
theorem degree_mod2_continuation {p : ℕ} (hp : 0 < p)
    (F : (Fin (p + 1) → ℝ) → (Fin p → ℝ))
    (hF_cont : ContinuousOn F (Set.univ.pi fun _ : Fin (p + 1) => Set.Icc (0 : ℝ) 1))
    (hside : ∀ x ∈ (Set.univ.pi fun _ : Fin (p + 1) => Set.Icc (0 : ℝ) 1),
      (∃ i : Fin (p + 1), i.val < p ∧ (x i = 0 ∨ x i = 1)) → F x ≠ 0)
    (x0 : Fin p → ℝ) (hx0 : ∀ i, 0 < x0 i ∧ x0 i < 1)
    (D : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ))
    (hbot_lip : ∀ x y : Fin p → ℝ, (∀ i, x i ∈ Set.Icc 0 1) → (∀ i, y i ∈ Set.Icc 0 1) →
      euclNorm ((x - D.symm (F (Fin.snoc x 0))) - (y - D.symm (F (Fin.snoc y 0)))) ≤
        (1 / (4 * Real.sqrt (p : ℝ))) * euclNorm (x - y))
    (hbot_zero : F (Fin.snoc x0 0) = 0) :
    ∃ x : Fin p → ℝ, (∀ i, x i ∈ Set.Icc 0 1) ∧ F (Fin.snoc x 1) = 0 := by
  classical
  by_contra hno_top; push Not at hno_top
  let box : Set (Fin (p + 1) → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  let sideTop : Set (Fin (p + 1) → ℝ) :=
    {x ∈ box | (∃ i : Fin (p + 1), i.val < p ∧ (x i = 0 ∨ x i = 1)) ∨ x (Fin.last p) = 1}
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hst_closed : IsClosed sideTop := by
    have h1 : IsClosed {x : Fin (p + 1) → ℝ | ∃ i : Fin (p + 1), i.val < p ∧ (x i = 0 ∨ x i = 1)} := by
      have : {x : Fin (p + 1) → ℝ | ∃ i : Fin (p + 1), i.val < p ∧ (x i = 0 ∨ x i = 1)} =
          ⋃ i : Fin (p + 1), ⋃ (_ : i.val < p), ({x | x i = 0} ∪ {x | x i = 1}) := by
        ext x; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        (isClosed_eq (continuous_apply i) continuous_const).union
          (isClosed_eq (continuous_apply i) continuous_const)
    have h2 : IsClosed {x : Fin (p + 1) → ℝ | x (Fin.last p) = 1} :=
      isClosed_eq (continuous_apply (Fin.last p)) continuous_const
    exact hbox_comp.isClosed.inter (h1.union h2)
  have hst_comp : IsCompact sideTop := hbox_comp.of_isClosed_subset hst_closed (fun _ h => h.1)
  have hst_ne : sideTop.Nonempty := by
    refine ⟨Fin.snoc x0 1, ?_, Or.inr (by simp [Fin.snoc_last])⟩
    intro i; refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simpa [Fin.snoc_castSucc] using ⟨(hx0 j).1.le, (hx0 j).2.le⟩
  have hst_nz : ∀ x ∈ sideTop, 0 < euclNorm (F x) := fun x ⟨hx_box, hst⟩ => by
    have hne : F x ≠ 0 := by
      rcases hst with hs | ht
      · exact hside x hx_box hs
      · have heq : x = Fin.snoc (Fin.init x) 1 := by
          rw [← ht]; exact (Fin.snoc_init_self x).symm
        rw [heq]; exact hno_top (Fin.init x) fun i => hx_box i.castSucc (Set.mem_univ _)
    by_contra hle; push Not at hle
    have h0 : euclNormSq (F x) = 0 := by
      have := euclNorm_sq (F x); nlinarith [euclNorm_nonneg (F x), euclNormSq_nonneg (F x)]
    exact hne (funext fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (F x j))).mp h0 i (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp this)
  have hnorm_cont : ContinuousOn (fun x => euclNorm (F x)) sideTop := by
    have hsum_cont : ∀ s : Finset (Fin p), ContinuousOn (fun x => ∑ i ∈ s, (F x i) ^ 2) sideTop :=
      fun s => by
        induction s using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((continuous_apply a).comp_continuousOn (hF_cont.mono fun _ (h : _ ∈ sideTop) => h.1)).pow 2).add ih
    exact Real.continuous_sqrt.comp_continuousOn (hsum_cont Finset.univ)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := hst_comp.exists_isMinOn hst_ne hnorm_cont
  set η : ℝ := euclNorm (F xmin)
  have hη_pos : 0 < η := hst_nz xmin hxmin_mem
  have hη_bd : ∀ x ∈ sideTop, η ≤ euclNorm (F x) := fun x hx => hxmin hx
  -- Uniform continuity of `F` on `box`.
  have hF_unif : ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ box, ∀ y ∈ box, (∀ i, |x i - y i| ≤ δ) → euclNorm (F x - F y) ≤ r := fun r hr => by
    have huc := hbox_comp.uniformContinuousOn_of_continuous hF_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (r / (Real.sqrt (p : ℝ) + 1)) (by positivity)
    refine ⟨δ / 2, by linarith, fun x hx y hy hxy => ?_⟩
    have hd : dist x y < δ := by
      rw [dist_pi_lt_iff hδ_pos]; intro i
      rw [Real.dist_eq]; linarith [hxy i]
    have hf := hδ x hx y hy hd
    have hcoord : ∀ j : Fin p, |F x j - F y j| ≤ r / (Real.sqrt (p : ℝ) + 1) := fun j => by
      have := (dist_pi_lt_iff (by positivity : 0 < r / (Real.sqrt (p : ℝ) + 1))).mp hf j
      simpa [Real.dist_eq] using this.le
    have hsq : euclNormSq (F x - F y) ≤ (p : ℝ) * (r / (Real.sqrt (p : ℝ) + 1)) ^ 2 := by
      unfold euclNormSq
      calc ∑ j : Fin p, (F x j - F y j) ^ 2
          ≤ ∑ _j : Fin p, (r / (Real.sqrt (p : ℝ) + 1)) ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
        _ = (p : ℝ) * (r / (Real.sqrt (p : ℝ) + 1)) ^ 2 := by simp
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq (by positivity)] at hrt
    refine hrt.trans ?_
    have hle1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (p : ℝ) + 1 := by linarith
    calc Real.sqrt (p : ℝ) * (r / (Real.sqrt (p : ℝ) + 1))
        ≤ (Real.sqrt (p : ℝ) + 1) * (r / (Real.sqrt (p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = r := by field_simp [(by positivity : Real.sqrt (p : ℝ) + 1 ≠ 0)]
  -- Operator norm bound `M ≥ 1` for `D.symm`.
  have hDsymm_bd : ∃ M : ℝ, 1 ≤ M ∧ ∀ v : Fin p → ℝ, euclNorm (D.symm v) ≤ M * euclNorm v := by
    let col : Fin p → Fin p → ℝ := fun j => D.symm (Pi.single j 1)
    let M : ℝ := 1 + Real.sqrt (p : ℝ) * (1 + ∑ j : Fin p, euclNorm (col j))
    refine ⟨M, by
      have : 0 ≤ Real.sqrt (p : ℝ) * (1 + ∑ j : Fin p, euclNorm (col j)) :=
        mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
      linarith, fun v => ?_⟩
    have hv_eq : D.symm v = ∑ j : Fin p, v j • col j := by
      have : v = ∑ j : Fin p, v j • Pi.single j (1 : ℝ) := by
        funext i; simp [Pi.single_apply]
      conv_lhs => rw [this]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => map_smul D.symm (v j) _
    rw [hv_eq]
    have htri : ∀ s : Finset (Fin p), euclNorm (∑ j ∈ s, v j • col j) ≤
        ∑ j ∈ s, euclNorm (v j • col j) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [euclNorm, euclNormSq]
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (euclNorm_add_le _ _).trans (add_le_add_right ih _)
    have hsum_le : ∑ j : Fin p, euclNorm (v j • col j) ≤
        (∑ j : Fin p, euclNorm (col j)) * euclNorm v := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [euclNorm_smul]
      have hvj : |v j| ≤ euclNorm v := by
        have hsq : v j ^ 2 ≤ euclNormSq v :=
          Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs] at this
      nlinarith [euclNorm_nonneg (col j)]
    refine (htri Finset.univ).trans (hsum_le.trans ?_)
    have h1 : ∑ j : Fin p, euclNorm (col j) ≤ M := by
      have hsp : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt this
      have hsnn : 0 ≤ ∑ j : Fin p, euclNorm (col j) := Finset.sum_nonneg fun _ _ => euclNorm_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (euclNorm_nonneg v)
  obtain ⟨M, hM_ge, hM_bd⟩ := hDsymm_bd
  -- Also operator norm bound `K ≥ 1` for `D`.
  have hD_bd : ∃ K : ℝ, 1 ≤ K ∧ ∀ v : Fin p → ℝ, euclNorm (D v) ≤ K * euclNorm v := by
    let col : Fin p → Fin p → ℝ := fun j => D (Pi.single j 1)
    let K : ℝ := 1 + ∑ j : Fin p, euclNorm (col j)
    refine ⟨K, by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => euclNorm_nonneg (col j)],
      fun v => ?_⟩
    have hv_eq : D v = ∑ j : Fin p, v j • col j := by
      have : v = ∑ j : Fin p, v j • Pi.single j (1 : ℝ) := by
        funext i; simp [Pi.single_apply]
      conv_lhs => rw [this]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => map_smul D (v j) _
    rw [hv_eq]
    have htri : ∀ s : Finset (Fin p), euclNorm (∑ j ∈ s, v j • col j) ≤
        ∑ j ∈ s, euclNorm (v j • col j) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [euclNorm, euclNormSq]
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (euclNorm_add_le _ _).trans (add_le_add_right ih _)
    calc euclNorm (∑ j : Fin p, v j • col j)
        ≤ ∑ j : Fin p, |v j| * euclNorm (col j) := (htri Finset.univ).trans_eq
          (Finset.sum_congr rfl fun j _ => euclNorm_smul _ _)
      _ ≤ ∑ j : Fin p, euclNorm v * euclNorm (col j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by
            have hsq : v j ^ 2 ≤ euclNormSq v :=
              Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
            have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs] at this) (euclNorm_nonneg _)
      _ = (∑ j : Fin p, euclNorm (col j)) * euclNorm v := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ K * euclNorm v := mul_le_mul_of_nonneg_right (by linarith) (euclNorm_nonneg v)
  obtain ⟨K, hK_ge, hK_bd⟩ := hD_bd
  -- Choose grid size `n` large enough that:
  -- 1. mesh `1/n ≤ δ_η` (so `‖F(y) - F(x)‖ ≤ η/4` on every simplex),
  -- 2. `n ≥ 16 * √p * M`,
  -- 3. `x0` is at distance `> 2/n` from the boundary of `[0, 1]^p`.
  obtain ⟨δη, hδη_pos, hδη⟩ := hF_unif (η / 4) (by linarith)
  set margin : ℝ := (Finset.univ : Finset (Fin p)).inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    fun i => min (x0 i) (1 - x0 i)
  have hmargin_pos : 0 < margin := by
    refine (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (hx0 i).1 (sub_pos.mpr (hx0 i).2)
  set n : ℕ := max 2 (Nat.ceil (max (1 / δη)
    (max (16 * Real.sqrt (p : ℝ) * M)
         (max (4 / margin) (16 * M * (K * Real.sqrt (p : ℝ) + 1) / margin)))))
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := by positivity
  have hmesh_le : (1 : ℝ) / (n : ℝ) ≤ δη := by
    have h1 : 1 / δη ≤ (n : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _ |>.trans (by exact_mod_cast le_max_right 2 _))
    exact (div_le_iff₀ hn_real_pos).mpr (by have := (div_le_iff₀ hδη_pos).mp h1; linarith)
  have hn_big : 16 * Real.sqrt (p : ℝ) * M ≤ (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _))
  have hmargin_gt : 4 / (n : ℝ) ≤ margin := by
    have h1 : 4 / margin ≤ (n : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _))
    exact (div_le_iff₀ hn_real_pos).mpr (by have := (div_le_iff₀ hmargin_pos).mp h1; linarith)
  have hbot_small : M * (2 * K * Real.sqrt (p : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) ≤ margin / 4 := by
    have h1 : 8 * M * (2 * K * Real.sqrt (p : ℝ) + 1) / margin ≤ (n : ℝ) := by
      have hle : 8 * M * (2 * K * Real.sqrt (p : ℝ) + 1) / margin ≤
          2 * (8 * M * (K * Real.sqrt (p : ℝ) + 1) / margin) := by
        rw [show 2 * (8 * M * (K * Real.sqrt (p : ℝ) + 1) / margin) =
          8 * M * (2 * K * Real.sqrt (p : ℝ) + 2) / margin by ring]
        exact div_le_div_of_nonneg_right (by nlinarith [hM_ge, hK_ge, Real.sqrt_nonneg (p : ℝ)]) hmargin_pos.le
      have h3 : (16 * M * (K * Real.sqrt (p : ℝ) + 1) / margin) ≤ (n : ℝ) :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _))
      have hcmp : 8 * M * (2 * K * Real.sqrt (p : ℝ) + 1) / margin ≤
          16 * M * (K * Real.sqrt (p : ℝ) + 1) / margin := by
        refine div_le_div_of_nonneg_right ?_ hmargin_pos.le
        nlinarith [hM_ge, hK_ge, Real.sqrt_nonneg (p : ℝ)]
      exact hcmp.trans h3
    have h2 : 8 * M * (2 * K * Real.sqrt (p : ℝ) + 1) ≤ (n : ℝ) * margin :=
      (div_le_iff₀ hmargin_pos).mp h1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hinv2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      refine div_le_div_of_nonneg_left zero_le_one hn_real_pos (by nlinarith)
    calc M * (2 * K * Real.sqrt (p : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2)
        ≤ M * (2 * K * Real.sqrt (p : ℝ) / (n : ℝ) + 1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = M * (2 * K * Real.sqrt (p : ℝ) + 1) / (n : ℝ) := by ring
      _ ≤ margin / 4 := by
          rw [div_le_div_iff₀ hn_real_pos (by norm_num : (0 : ℝ) < 4)]
          nlinarith
  -- Vertex coordinate map and unperturbed vertex values `g0`.
  let toPt (v : Fin (p + 1) → Fin (n + 1)) : Fin (p + 1) → ℝ := fun i => (v i).val / (n : ℝ)
  have htoPt_mem : ∀ v, toPt v ∈ box := fun v i _ => by
    have hv := (v i).isLt
    exact ⟨by positivity, (div_le_one hn_real_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ hv)⟩
  let g0 : (Fin (p + 1) → Fin (n + 1)) → Fin p → ℝ := fun v => F (toPt v)
  -- Perturbation size `ε` small enough for both sides/top (`η/4`) and bottom contraction (`1 / (n²)`).
  set ε : ℝ := min (η / (4 * (Real.sqrt (p : ℝ) + 1))) (1 / ((n : ℝ) ^ 2 * (Real.sqrt (p : ℝ) + 1)))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨g, hg_close, hg_lin, hg_aff⟩ := exists_generic_labeling g0 hε_pos
  have hg_err : ∀ v, euclNorm (g v - g0 v) ≤ min (η / 4) (1 / (n : ℝ) ^ 2) := fun v => by
    have hsq : euclNormSq (g v - g0 v) ≤ (p : ℝ) * ε ^ 2 := by
      unfold euclNormSq
      calc ∑ j : Fin p, (g v j - g0 v j) ^ 2
          ≤ ∑ _j : Fin p, ε ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_close v j).le 2
        _ = (p : ℝ) * ε ^ 2 := by simp
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq hε_pos.le] at hrt
    refine hrt.trans (le_min ?_ ?_)
    · have h1 : ε ≤ η / (4 * (Real.sqrt (p : ℝ) + 1)) := min_le_left _ _
      calc Real.sqrt (p : ℝ) * ε
          ≤ (Real.sqrt (p : ℝ) + 1) * (η / (4 * (Real.sqrt (p : ℝ) + 1))) :=
            mul_le_mul (by linarith) h1 hε_pos.le (by positivity)
        _ = η / 4 := by field_simp [(by positivity : Real.sqrt (p : ℝ) + 1 ≠ 0)]
    · have h1 : ε ≤ 1 / ((n : ℝ) ^ 2 * (Real.sqrt (p : ℝ) + 1)) := min_le_right _ _
      calc Real.sqrt (p : ℝ) * ε
          ≤ (Real.sqrt (p : ℝ) + 1) * (1 / ((n : ℝ) ^ 2 * (Real.sqrt (p : ℝ) + 1))) :=
            mul_le_mul (by linarith) h1 hε_pos.le (by positivity)
        _ = 1 / (n : ℝ) ^ 2 := by field_simp [(by positivity : Real.sqrt (p : ℝ) + 1 ≠ 0)]
  -- Helper: injectivity of `posVert s`.
  have hposVert_inj : ∀ s : PosSimplex p n, Function.Injective (posVert s) := fun s k1 k2 heq => by
    by_contra hne
    have hlt : k1.val < k2.val ∨ k2.val < k1.val := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h <;> [exact Or.inl h; exact Or.inr h]
    rcases hlt with h | h
    · have hk1_lt : k1.val < p + 1 := lt_of_lt_of_le h (Nat.le_of_lt_succ k2.isLt)
      let i := s.perm ⟨k1.val, hk1_lt⟩
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp only [posVert] at hi
      rw [Equiv.symm_apply_apply] at hi
      have h1 : (k1.val : ℕ) < k1.val ↔ False := ⟨lt_irrefl _, False.elim⟩
      simp only [lt_irrefl, ite_false, h, ite_true] at hi; omega
    · have hk2_lt : k2.val < p + 1 := lt_of_lt_of_le h (Nat.le_of_lt_succ k1.isLt)
      let i := s.perm ⟨k2.val, hk2_lt⟩
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp only [posVert] at hi
      rw [Equiv.symm_apply_apply] at hi
      simp only [lt_irrefl, ite_false, h, ite_true] at hi; omega
  -- `posVert s` is injective on `Fin (p + 2)`.
  have hposVert_inj : ∀ s : PosSimplex p n, Function.Injective (posVert s) := fun s k1 k2 heq => by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have hk1_lt : k1.val < p + 1 := lt_of_lt_of_le h (Nat.le_of_lt_succ k2.isLt)
      let i := s.perm ⟨k1.val, hk1_lt⟩
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp only [posVert] at hi
      rw [Equiv.symm_apply_apply] at hi
      simp only [lt_irrefl, ite_false, h, ite_true] at hi; omega
    · have hk2_lt : k2.val < p + 1 := lt_of_lt_of_le h (Nat.le_of_lt_succ k1.isLt)
      let i := s.perm ⟨k2.val, hk2_lt⟩
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp only [posVert] at hi
      rw [Equiv.symm_apply_apply] at hi
      simp only [lt_irrefl, ite_false, h, ite_true] at hi; omega
  -- Every simplex `s` has `GenericSimplexValues (fun k => g (posVert s k))`.
  have hgen : ∀ s : PosSimplex p n, GenericSimplexValues (fun k => g (posVert s k)) := fun s =>
    { face_indep := fun e => hg_lin (posVert s ∘ e) ((hposVert_inj s).comp e.injective)
      facet_aff := fun k =>
        hg_aff (posVert s ∘ k.succAbove) ((hposVert_inj s).comp k.succAbove_right_injective) }
  -- 1. Every side or top facet has NO zero.
  have hno_side_top : ∀ (s : PosSimplex p n) (k : Fin (p + 2)),
      IsPosBdry s k → ¬(k.val = p + 1 ∧ s.perm (Fin.last p) = Fin.last p) → ¬facetHasZero g s k := by
    intro s k hbdry hnbot ⟨lam, hlam_pos, hlam_sum, hzero⟩
    have hmem_st : toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)) ∈ sideTop := by
      refine ⟨htoPt_mem _, ?_⟩
      rcases hbdry with ⟨hk0, h0⟩ | ⟨hkl, h1⟩
      · have hsucc_pos : 0 < (k.succAbove ⟨0, Nat.zero_lt_succ p⟩).val := by
          have : k = 0 := Fin.ext hk0; subst this; simp
        have hval1 : toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)) (s.perm 0) = 1 := by
          simp only [toPt, posVert, Equiv.symm_apply_apply, Fin.val_zero, hsucc_pos, ite_true, h0]
          exact div_self hn_real_pos.ne'
        by_cases hp0 : (s.perm 0).val < p
        · exact Or.inl ⟨s.perm 0, hp0, Or.inr hval1⟩
        · have hlast : s.perm 0 = Fin.last p := Fin.ext (by simp [Fin.last]; omega)
          exact Or.inr (hlast ▸ hval1)
      · have hsucc_lt : (k.succAbove ⟨0, Nat.zero_lt_succ p⟩).val < p + 1 := by
          have : k = Fin.last (p + 1) := Fin.ext hkl; subst this; simp [Fin.succAbove_last]
        have hval0 : toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)) (s.perm (Fin.last p)) = 0 := by
          have hnp : ¬(p < (k.succAbove ⟨0, Nat.zero_lt_succ p⟩).val) := by
            have : k = Fin.last (p + 1) := Fin.ext hkl; subst this
            change ¬(p < ((Fin.last (p + 1)).succAbove ⟨0, Nat.zero_lt_succ p⟩).val)
            rw [Fin.succAbove_last]; exact Nat.not_lt_zero p
          simp only [toPt, posVert, Equiv.symm_apply_apply, Fin.val_last, hnp, ite_false, add_zero, h1]
          simp
        left
        have hlt_p : (s.perm (Fin.last p)).val < p := by
          have hne : s.perm (Fin.last p) ≠ Fin.last p := fun h => hnbot ⟨hkl, h⟩
          have hlt := (s.perm (Fin.last p)).isLt
          have hv : (s.perm (Fin.last p)).val ≠ p := fun h => hne (Fin.ext h)
          omega
        exact ⟨s.perm (Fin.last p), hlt_p, Or.inl hval0⟩
    have hbd_v : ∀ j : Fin (p + 1),
        euclNorm (g (posVert s (k.succAbove j)) - F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)))) ≤ η / 2 := fun j => by
      have h1 := (hg_err (posVert s (k.succAbove j))).trans (min_le_left _ _)
      have h2 : euclNorm (g0 (posVert s (k.succAbove j)) - F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)))) ≤ η / 4 := by
        refine hδη _ (htoPt_mem _) _ (htoPt_mem _) fun i => ?_
        simp only [toPt, posVert, ← sub_div, abs_div, abs_of_pos hn_real_pos]
        refine (div_le_div_of_nonneg_right ?_ hn_real_pos.le).trans hmesh_le
        have hstep : |((s.cube i).val + if (s.perm.symm i).val < (k.succAbove j).val then (1 : ℝ) else 0) -
            ((s.cube i).val + if (s.perm.symm i).val < (k.succAbove ⟨0, Nat.zero_lt_succ p⟩).val then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        convert hstep using 2 <;> push_cast <;> ring
      have htri := euclNorm_sub_le (g (posVert s (k.succAbove j)) - g0 (posVert s (k.succAbove j)))
        (F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩))) - g0 (posVert s (k.succAbove j)))
      have heq_sub : g (posVert s (k.succAbove j)) - g0 (posVert s (k.succAbove j)) -
          (F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩))) - g0 (posVert s (k.succAbove j))) =
          g (posVert s (k.succAbove j)) - F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩))) := by
        funext r; simp only [Pi.sub_apply]; ring
      have hneg_sub : euclNorm (F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩))) - g0 (posVert s (k.succAbove j))) =
          euclNorm (g0 (posVert s (k.succAbove j)) - F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)))) := by
        rw [show F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩))) - g0 (posVert s (k.succAbove j)) =
          (-1 : ℝ) • (g0 (posVert s (k.succAbove j)) - F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)))) by
            funext r; simp, euclNorm_smul]; norm_num
      rw [heq_sub, hneg_sub] at htri; linarith [h1, h2, htri]
    have hconv := euclNorm_convex_sub_le lam (fun j => g (posVert s (k.succAbove j)))
      (F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩))))
      (fun j => (hlam_pos j).le) hlam_sum hbd_v
    rw [hzero] at hconv
    have hneg : euclNorm (0 - F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)))) =
        euclNorm (F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)))) := by
      rw [zero_sub, show -(F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩)))) =
        (-1 : ℝ) • F (toPt (posVert s (k.succAbove ⟨0, Nat.zero_lt_succ p⟩))) by simp,
        euclNorm_smul]; norm_num
    rw [hneg] at hconv
    linarith [hη_bd _ hmem_st]
  -- 2. Parity double-counting gives `Even (card of boundary zero facets)`.
  let S : Finset (PosSimplex p n) := Finset.univ.filter fun s =>
    ∃ k : Fin (p + 2), facetHasZero g s k
  let allF : Finset (PosSimplex p n × Fin (p + 2)) :=
    Finset.univ.filter fun q => q.1 ∈ S ∧ facetHasZero g q.1 q.2
  have hL : allF.card = 2 * S.card := by
    have h1 : allF.card = ∑ s ∈ S, (Finset.univ.filter fun k : Fin (p + 2) => facetHasZero g s k).card := by
      rw [show allF = S.biUnion fun s => (Finset.univ.filter fun k => facetHasZero g s k).map
        ⟨fun k => (s, k), fun _ _ h => (Prod.mk.inj h).2⟩ by
        ext ⟨s, k⟩; simp only [allF, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hs, hk⟩; exact ⟨s, hs, k, hk, rfl⟩
        · rintro ⟨_, hs, _, hk, heq⟩; cases heq; exact ⟨hs, hk⟩]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ => Finset.card_map _
      · intro s1 _ s2 _ hne
        simp only [Finset.disjoint_left, Finset.mem_map, Function.Embedding.coeFn_mk]
        rintro _ ⟨k1, _, rfl⟩ ⟨k2, _, h⟩; exact hne (Prod.mk.inj h).1.symm
    rw [h1]
    have h2 : ∀ s ∈ S, (Finset.univ.filter fun k : Fin (p + 2) => facetHasZero g s k).card = 2 := by
      intro s hs
      obtain ⟨k0, ⟨lam0, hlp0, hls0, hlz0⟩⟩ := (Finset.mem_filter.mp hs).2
      have hlam_s : ∃ lam : Fin (p + 2) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
          ∑ i, lam i • g (posVert s i) = 0 := by
        refine ⟨k0.insertNth 0 lam0, ?_, ?_, ?_⟩
        · intro i
          by_cases hik : i = k0
          · subst hik; simp
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            simp [(hlp0 j).le]
        · rw [Fin.sum_univ_succAbove _ k0]; simp [hls0]
        · rw [Fin.sum_univ_succAbove _ k0]; simp [hlz0]
      obtain ⟨k1, k2, hne, hiff⟩ := (hgen s).exact_two_zero_facets hlam_s
      have heq : (Finset.univ.filter fun k : Fin (p + 2) => facetHasZero g s k) = {k1, k2} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rw [← hiff k]
        constructor
        · rintro ⟨lam, hlp, hls, hlz⟩
          refine ⟨k.insertNth 0 lam, ?_, ?_, ?_, by simp⟩
          · intro i; by_cases hik : i = k
            · subst hik; simp
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [(hlp j).le]
          · rw [Fin.sum_univ_succAbove _ k]; simp [hls]
          · rw [Fin.sum_univ_succAbove _ k]; simp [hlz]
        · rintro ⟨lam, hnn, hls, hlz, hk0'⟩
          refine ⟨fun j => lam (k.succAbove j),
            fun j => (hgen s).facet_zero_strict_pos hnn hls hlz hk0' (k.succAbove_ne j), ?_, ?_⟩
          · have h := Fin.sum_univ_succAbove lam k; rw [hk0', zero_add] at h; exact h.symm.trans hls
          · have h := Fin.sum_univ_succAbove (fun i => lam i • g (posVert s i)) k
            rw [hk0', zero_smul, zero_add] at h; exact h.symm.trans hlz
      rw [heq, Finset.card_pair hne]
    rw [Finset.sum_congr rfl h2]; simp [mul_comm]
  let bdryF := allF.filter fun q => IsPosBdry q.1 q.2
  let intF := allF.filter fun q => ¬IsPosBdry q.1 q.2
  have hsplit : allF.card = bdryF.card + intF.card :=
    (Finset.card_filter_add_card_filter_not (s := allF) fun q => IsPosBdry q.1 q.2).symm
  have hint_even : Even intF.card := by
    refine even_card_of_involution intF (fun q => posPair q.1 q.2) ?_ ?_ ?_
    · intro ⟨s, k⟩ hq
      have hmem_all := (Finset.mem_filter.mp hq).1
      have hnb := (Finset.mem_filter.mp hq).2
      have hhz : facetHasZero g s k := (Finset.mem_filter.mp hmem_all).2.2
      have hhz' : facetHasZero g (posPair s k).1 (posPair s k).2 := by
        have hset := posPair_facetSet s k hnb
        obtain ⟨lam, hlp, hls, hlz⟩ := hhz
        have hbij : ∀ j : Fin (p + 1), ∃ j' : Fin (p + 1),
            posVert (posPair s k).1 ((posPair s k).2.succAbove j') = posVert s (k.succAbove j) := fun j => by
          have : posVert s (k.succAbove j) ∈ posFacetSet (posPair s k).1 (posPair s k).2 := by
            rw [hset]; exact ⟨j, rfl⟩
          exact this
        choose σ hσ using hbij
        have hσ_inj : Function.Injective σ := fun j1 j2 h =>
          k.succAbove_right_injective (hposVert_inj s ((hσ j1).symm.trans (h ▸ hσ j2)))
        let eσ : Equiv.Perm (Fin (p + 1)) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
        refine ⟨fun j' => lam (eσ.symm j'), fun j' => hlp _, ?_, ?_⟩
        · exact (Equiv.sum_comp eσ.symm lam).trans hls
        · rw [← Equiv.sum_comp eσ]
          simpa [eσ, hσ] using hlz
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (posPair s k).2, hhz'⟩, hhz'⟩,
        posPair_not_bdry s k hnb⟩
    · intro ⟨s, k⟩ hq; exact posPair_invol s k (Finset.mem_filter.mp hq).2
    · intro ⟨s, k⟩ hq; exact posPair_ne s k (Finset.mem_filter.mp hq).2
  have hbdry_even : Even bdryF.card := by
    obtain ⟨m, hm⟩ := hint_even
    refine ⟨S.card - m, ?_⟩
    have : bdryF.card + 2 * m = 2 * S.card := by omega
    omega
  -- 3. `bdryF.card = 1` (unique zero on the bottom face)!
  let gb : (Fin p → Fin (n + 1)) → Fin p → ℝ := fun v => g (Fin.snoc v ⟨0, Nat.zero_lt_succ n⟩)
  let gBot (x : Fin p → ℝ) : Fin p → ℝ :=
    ∑ v : Fin p → Fin (n + 1), wtBot hp (fun i => (n : ℝ) * x i) v • gb v
  let Tbot (x : Fin p → ℝ) : Fin p → ℝ := x - D.symm (gBot x)
  -- Helper: given a bottom simplex `(c, π)`, lift to `s : PosSimplex p n` with facet `k = Fin.last (p + 1)`.
  let liftBot (c : Fin p → Fin n) (π : Equiv.Perm (Fin p)) : PosSimplex p n :=
    { cube := Fin.snoc c ⟨0, hn_pos⟩
      perm :=
        { toFun := fun i => Fin.lastCases (Fin.last p) (fun j => (π j).castSucc) i
          invFun := fun i => Fin.lastCases (Fin.last p) (fun j => (π.symm j).castSucc) i
          left_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp
          right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp } }
  have hlift_bdry : ∀ c π, IsPosBdry (liftBot c π) (Fin.last (p + 1)) := fun c π =>
    Or.inr ⟨by simp [Fin.last], by simp [liftBot]⟩
  have hlift_vert : ∀ c π (j : Fin (p + 1)),
      posVert (liftBot c π) ((Fin.last (p + 1)).succAbove j) =
      Fin.snoc (fun i : Fin p => ⟨(c i).val + if (π.symm i).val < j.val then 1 else 0, by
        have := (c i).isLt; split_ifs <;> omega⟩) ⟨0, Nat.zero_lt_succ n⟩ := fun c π j => by
    funext i; apply Fin.ext
    refine Fin.lastCases ?_ ?_ i
    · have hj_lt : j.val < p + 1 := j.isLt
      simp [posVert, liftBot, Fin.succAbove_last, Fin.snoc_last,
        show ¬(p < j.val) by omega]
    · intro l
      simp only [posVert, liftBot, Fin.succAbove_last, Fin.snoc_castSucc, Fin.val_castSucc]
      have hsymm : (liftBot c π).perm.symm l.castSucc = (π.symm l).castSucc := by
        have h : (liftBot c π).perm (π.symm l).castSucc = l.castSucc := by
          simp [liftBot, Fin.snoc_castSucc]
        exact (liftBot c π).perm.symm_apply_eq.mpr h.symm
      rw [hsymm]; simp [liftBot]
  -- Every bottom simplex `(c, π)` satisfies the `1/2`-Lipschitz bound for `Tbot`!
  have hTbot_lip_simplex : ∀ (c : Fin p → Fin n) (π : Equiv.Perm (Fin p))
      (x y : Fin p → ℝ),
      (∀ i, (c i).val ≤ (n : ℝ) * x i ∧ (n : ℝ) * x i ≤ (c i).val + 1) →
      (∀ i, (c i).val ≤ (n : ℝ) * y i ∧ (n : ℝ) * y i ≤ (c i).val + 1) →
      (∀ i j : Fin p, i ≤ j → (n : ℝ) * x (π j) - (c (π j)).val ≤ (n : ℝ) * x (π i) - (c (π i)).val) →
      (∀ i j : Fin p, i ≤ j → (n : ℝ) * y (π j) - (c (π j)).val ≤ (n : ℝ) * y (π i) - (c (π i)).val) →
      euclNorm (Tbot x - Tbot y) ≤ (1 / 2 : ℝ) * euclNorm (x - y) := by
    intro c π x y hcx hcy hox hoy
    let tx (i : Fin p) : ℝ := (n : ℝ) * x i - (c i).val
    let ty (i : Fin p) : ℝ := (n : ℝ) * y i - (c i).val
    have hx_eq : (fun i => (n : ℝ) * x i) = fun i => (c i).val + tx i := by funext i; simp [tx]
    have hy_eq : (fun i => (n : ℝ) * y i) = fun i => (c i).val + ty i := by funext i; simp [ty]
    let vtx (k : Fin (p + 1)) : Fin p → Fin (n + 1) :=
      fun i => ⟨(c i).val + if (π.symm i).val < k.val then 1 else 0, by
        have := (c i).isLt; split_ifs <;> omega⟩
    let lam (t : Fin p → ℝ) (k : Fin (p + 1)) : ℝ :=
      (if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
      (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩))
    have hgx := plBot_eq_bary hp gb c tx (fun i => by linarith [(hcx i).1]) (fun i => by linarith [(hcx i).2]) π hox
    have hgy := plBot_eq_bary hp gb c ty (fun i => by linarith [(hcy i).1]) (fun i => by linarith [(hcy i).2]) π hoy
    have hdx : (∑ k : Fin (p + 1), (lam tx k - lam ty k) •
        (fun i => (vtx k i).val / (n : ℝ) - D.symm (gb (vtx k)) i)) = Tbot x - Tbot y := by
      have hT_eq : ∀ (z : Fin p → ℝ) (tz : Fin p → ℝ),
          (∀ i, z i = ((c i).val + tz i) / (n : ℝ)) →
          (gBot z = ∑ k : Fin (p + 1), lam tz k • gb (vtx k)) →
          Tbot z = ∑ k : Fin (p + 1), lam tz k •
            (fun i => (vtx k i).val / (n : ℝ) - D.symm (gb (vtx k)) i) := fun z tz hz hgz => by
        funext i; simp only [Tbot, Pi.sub_apply, hgz, map_sum, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, smul_sub, Finset.sum_sub_distrib]
        have hcoord : ∑ k : Fin (p + 1), lam tz k * ((vtx k i).val / (n : ℝ)) = z i := by
          simp_rw [← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul]
          have := lam_bary_coord c tz π i
          have hcast : ∀ k : Fin (p + 1), ((vtx k i).val : ℝ) =
              (c i).val + if (π.symm i).val < k.val then 1 else 0 := fun k => by
            simp only [vtx]; split_ifs <;> push_cast <;> ring
          simp_rw [hcast]; rw [this, hz, div_eq_mul_inv]
        have hmap : ∑ k : Fin (p + 1), (D.symm (lam tz k • gb (vtx k))) i =
            ∑ k : Fin (p + 1), lam tz k * D.symm (gb (vtx k)) i := by
          refine Finset.sum_congr rfl fun k _ => by simp [map_smul]
        rw [hmap, ← hcoord, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hx' := hT_eq x tx (fun i => by simp [tx]; field_simp [hn_real_pos.ne']) (by
        unfold gBot; rw [hx_eq]; exact hgx)
      have hy' := hT_eq y ty (fun i => by simp [ty]; field_simp [hn_real_pos.ne']) (by
        unfold gBot; rw [hy_eq]; exact hgy)
      rw [hx', hy', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by funext i; simp [sub_mul]
    -- Rewrite the sum in terms of the `p` edge columns `j : Fin p`.
    let w (j : Fin p) : Fin p → ℝ :=
      fun i => ((vtx j.succ i).val / (n : ℝ) - D.symm (gb (vtx j.succ)) i) -
               ((vtx j.castSucc i).val / (n : ℝ) - D.symm (gb (vtx j.castSucc)) i)
    let col (j : Fin p) : Fin p → ℝ := (n : ℝ) • w j
    have hsum_col : Tbot x - Tbot y = ∑ j : Fin p, (x (π j) - y (π j)) • col j := by
      rw [← hdx]
      let f (k : Fin (p + 1)) : Fin p → ℝ :=
        fun i => (vtx k i).val / (n : ℝ) - D.symm (gb (vtx k)) i
      let b (m : ℕ) : ℝ :=
        if h0 : m = 0 then 0 else if hm : m ≤ p then tx (π ⟨m - 1, by omega⟩) - ty (π ⟨m - 1, by omega⟩) else 0
      have hlam_diff : ∀ k : Fin (p + 1), lam tx k - lam ty k = b k.val - b (k.val + 1) := fun k => by
        unfold lam b
        by_cases h0 : k.val = 0 <;> by_cases h1 : k.val = p
        · omega
        · have hle : 1 ≤ p := by omega
          simp [h0, hle]; rw [dif_neg (by omega), dif_neg (by omega)]
        · have h0p : ¬(p = 0) := by omega
          simp [h1, h0p]
        · have hle : k.val ≤ p := Nat.le_of_lt_succ k.isLt
          have hle1 : k.val + 1 ≤ p := by omega
          simp [h0, h1, hle, hle1]; ring
      funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hlam_diff, col, w]
      -- Summation by parts on `∑_{k=0}^p (b_k - b_{k+1}) f_k = ∑_{j=0}^{p-1} b_{j+1} (f_{j+1} - f_j)`.
      have hsbp : ∀ (m : ℕ) (hm : m ≤ p),
          ∑ k ∈ Finset.range (m + 1), (b k - b (k + 1)) * f (⟨min k p, Nat.lt_succ_of_le (min_le_right _ _)⟩) i =
          (∑ j ∈ Finset.range m, b (j + 1) *
            (f ⟨min (j + 1) p, Nat.lt_succ_of_le (min_le_right _ _)⟩ i -
             f ⟨min j p, Nat.lt_succ_of_le (min_le_right _ _)⟩ i)) -
            b (m + 1) * f ⟨min m p, Nat.lt_succ_of_le (min_le_right _ _)⟩ i := fun m hm => by
        induction m with
        | zero =>
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
            Finset.sum_empty, zero_sub]
          have hb0 : b 0 = 0 := by unfold b; simp
          rw [hb0, zero_sub, neg_mul]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ]; ring
      have hLHS_eq : ∑ k : Fin (p + 1), (b k.val - b (k.val + 1)) * f k i =
          ∑ k ∈ Finset.range (p + 1), (b k - b (k + 1)) *
            f ⟨min k p, Nat.lt_succ_of_le (min_le_right _ _)⟩ i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (⟨min k.val p, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (p + 1)) = k :=
          Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ k.isLt))
        rw [hk]
      change ∑ k : Fin (p + 1), (b k.val - b (k.val + 1)) * f k i = _
      rw [hLHS_eq]
      have h := hsbp p le_rfl
      have hbp1 : b (p + 1) = 0 := by unfold b; simp
      rw [hbp1, zero_mul, sub_zero] at h
      have hRHS_eq : ∑ j : Fin p,
          (x (π j) - y (π j)) * ((n : ℝ) * (f j.succ i - f j.castSucc i)) =
          ∑ j ∈ Finset.range p,
            (x (π ⟨min j (p - 1), by omega⟩) - y (π ⟨min j (p - 1), by omega⟩)) *
              ((n : ℝ) * (f ⟨min (j + 1) p, Nat.lt_succ_of_le (min_le_right _ _)⟩ i -
                f ⟨min j p, Nat.lt_succ_of_le (min_le_right _ _)⟩ i)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (⟨min j.val (p - 1), lt_of_le_of_lt (min_le_left _ _) j.isLt⟩ : Fin p) = j :=
          Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt))
        have h2 : (⟨min (j.val + 1) p, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (p + 1)) = j.succ :=
          Fin.ext (by simp [Fin.val_succ])
        have h3 : (⟨min j.val p, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (p + 1)) = j.castSucc :=
          Fin.ext (by simp [Fin.val_castSucc])
        rw [h1, h2, h3]
      rw [hRHS_eq]
      refine h.trans (Finset.sum_congr rfl fun j hj => ?_)
      have hjp : j < p := Finset.mem_range.mp hj
      have hbj : b (j + 1) = (n : ℝ) * (x (π ⟨min j (p - 1), by omega⟩) - y (π ⟨min j (p - 1), by omega⟩)) := by
        unfold b; simp [show j + 1 ≤ p by omega, show min j (p - 1) = j by omega, tx, ty]; ring
      rw [hbj]; ring
    -- Bound every column `euclNorm (col j) ≤ 1 / (4 √p) + 2 M / n`.
    have hcol_bd : ∀ j : Fin p,
        euclNorm (col j) ≤ 1 / (4 * Real.sqrt (p : ℝ)) + 2 * M / (n : ℝ) := fun j => by
      let x1 : Fin p → ℝ := fun i => (vtx j.castSucc i).val / (n : ℝ)
      let x2 : Fin p → ℝ := fun i => (vtx j.succ i).val / (n : ℝ)
      have hx1_mem : ∀ i, x1 i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        have := (vtx j.castSucc i).isLt
        exact ⟨by positivity, (div_le_one hn_real_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ this)⟩
      have hx2_mem : ∀ i, x2 i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        have := (vtx j.succ i).isLt
        exact ⟨by positivity, (div_le_one hn_real_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ this)⟩
      have hdiff_x : euclNorm (x2 - x1) = 1 / (n : ℝ) := by
        have hsq : euclNormSq (x2 - x1) = (1 / (n : ℝ)) ^ 2 := by
          unfold euclNormSq
          rw [Finset.sum_eq_single (π j)]
          · simp only [x2, x1, vtx, Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc]
            simp [show j.val < j.val + 1 by omega]; ring
          · intro i _ hi
            have hne : (π.symm i).val ≠ j.val := fun h =>
              hi (by simpa using congrArg π (Fin.ext h))
            have hiff : (π.symm i).val < j.val + 1 ↔ (π.symm i).val < j.val := by omega
            simp only [Pi.sub_apply, x2, x1, vtx, Fin.val_succ, Fin.val_castSucc, hiff, sub_self,
              zero_pow two_ne_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        unfold euclNorm; rw [hsq, Real.sqrt_sq (by positivity)]
      have hdiff0 : euclNorm ((x2 - D.symm (F (Fin.snoc x2 0))) - (x1 - D.symm (F (Fin.snoc x1 0)))) ≤
          (1 / (4 * Real.sqrt (p : ℝ))) * (1 / (n : ℝ)) := by
        have h1 := hbot_lip x2 x1 hx2_mem hx1_mem
        rwa [hdiff_x] at h1
      have he1 : euclNorm (D.symm (gb (vtx j.castSucc) - g0 (Fin.snoc (vtx j.castSucc) ⟨0, Nat.zero_lt_succ n⟩))) ≤
          M / (n : ℝ) ^ 2 := by
        refine (hM_bd _).trans ?_
        have h := (hg_err (Fin.snoc (vtx j.castSucc) ⟨0, Nat.zero_lt_succ n⟩)).trans (min_le_right _ _)
        calc M * euclNorm _ ≤ M * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h (by linarith)
          _ = M / (n : ℝ) ^ 2 := by ring
      have he2 : euclNorm (D.symm (gb (vtx j.succ) - g0 (Fin.snoc (vtx j.succ) ⟨0, Nat.zero_lt_succ n⟩))) ≤
          M / (n : ℝ) ^ 2 := by
        refine (hM_bd _).trans ?_
        have h := (hg_err (Fin.snoc (vtx j.succ) ⟨0, Nat.zero_lt_succ n⟩)).trans (min_le_right _ _)
        calc M * euclNorm _ ≤ M * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h (by linarith)
          _ = M / (n : ℝ) ^ 2 := by ring
      have hcol_eq : col j = (n : ℝ) •
          (((x2 - D.symm (F (Fin.snoc x2 0))) - (x1 - D.symm (F (Fin.snoc x1 0)))) -
           (D.symm (gb (vtx j.succ) - g0 (Fin.snoc (vtx j.succ) ⟨0, Nat.zero_lt_succ n⟩)) -
            D.symm (gb (vtx j.castSucc) - g0 (Fin.snoc (vtx j.castSucc) ⟨0, Nat.zero_lt_succ n⟩)))) := by
        funext i
        have hpt1 : toPt (Fin.snoc (vtx j.castSucc) ⟨0, Nat.zero_lt_succ n⟩) = Fin.snoc x1 0 := by
          funext r; refine Fin.lastCases ?_ ?_ r <;> simp [toPt, x1]
        have hpt2 : toPt (Fin.snoc (vtx j.succ) ⟨0, Nat.zero_lt_succ n⟩) = Fin.snoc x2 0 := by
          funext r; refine Fin.lastCases ?_ ?_ r <;> simp [toPt, x2]
        simp only [col, w, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, map_sub, gb, g0, hpt1, hpt2]
        ring
      rw [hcol_eq]
      have hb := bottom_simplex_column_bound hp zero_lt_one (by linarith : 0 ≤ M) hn_pos _ _ _
        (by simpa using hdiff0) he1 he2
      simpa using hb
    -- Combine via `euclNorm_lin_le_of_col_bound` and `bottom_lipschitz_le_half`!
    rw [hsum_col]
    have hlin := euclNorm_lin_le_of_col_bound col
      (by positivity : 0 ≤ 1 / (4 * Real.sqrt (p : ℝ)) + 2 * M / (n : ℝ))
      hcol_bd (fun j => x (π j) - y (π j))
    have hperm_norm : euclNorm (fun j => x (π j) - y (π j)) = euclNorm (x - y) := by
      unfold euclNorm euclNormSq
      congr 1; exact Equiv.sum_comp π (fun i => (x i - y i) ^ 2)
    rw [hperm_norm] at hlin
    have hhalf := bottom_lipschitz_le_half hp zero_lt_one (by linarith : 0 ≤ M) hn_pos
      (by simp only [div_one]; linarith)
    calc euclNorm (∑ j : Fin p, (x (π j) - y (π j)) • col j)
        ≤ Real.sqrt (p : ℝ) * (1 / (4 * Real.sqrt (p : ℝ)) + 2 * M / (n : ℝ)) * euclNorm (x - y) := hlin
      _ ≤ (1 / 2) * euclNorm (x - y) :=
          mul_le_mul_of_nonneg_right (by simpa using hhalf) (euclNorm_nonneg _)
  -- Global `1/2`-Lipschitz bound on `[0, 1]^p` via finite segment partition.
  have hTbot_lip : ∀ x y : Fin p → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      euclNorm (Tbot x - Tbot y) ≤ (1 / 2 : ℝ) * euclNorm (x - y) := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy; simp [euclNorm, euclNormSq]
    have hL_pos : 0 < euclNorm (y - x) := by
      by_contra hle; push Not at hle
      have h0 : euclNormSq (y - x) = 0 := by
        have := euclNorm_sq (y - x); nlinarith [euclNorm_nonneg (y - x), euclNormSq_nonneg (y - x)]
      exact hxy (funext fun i => (sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j - x j))).mp h0 i
          (Finset.mem_univ _)))).symm)
    let γ (s : ℝ) : Fin p → ℝ := fun i => x i + s * (y i - x i)
    -- Finite set of breakpoint parameters `s ∈ [0, 1]`.
    let B1 : Finset ℝ :=
      (Finset.univ : Finset (Fin p × Fin (n + 1))).image fun q =>
        ((q.2.val : ℝ) / (n : ℝ) - x q.1) / (y q.1 - x q.1)
    let B2 : Finset ℝ :=
      ((Finset.univ : Finset (Fin p × Fin p)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).image fun q =>
        ((q.2 : ℝ) / (n : ℝ) - (x q.1.1 - x q.1.2)) / ((y q.1.1 - x q.1.1) - (y q.1.2 - x q.1.2))
    let B : Finset ℝ := ({0, 1} ∪ B1 ∪ B2).filter fun s => 0 ≤ s ∧ s ≤ 1
    have h0B : (0 : ℝ) ∈ B := Finset.mem_filter.mpr ⟨by simp, le_rfl, zero_le_one⟩
    have h1B : (1 : ℝ) ∈ B := Finset.mem_filter.mpr ⟨by simp, zero_le_one, le_rfl⟩
    let sorted : List ℝ := B.sort (· ≤ ·)
    have hlen : 2 ≤ sorted.length := by
      have hcard : 2 ≤ B.card := by
        have hsub : ({0, 1} : Finset ℝ) ⊆ B := fun s hs => by
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact h0B
          · rw [Finset.mem_singleton.mp hs]; exact h1B
        have := Finset.card_le_card hsub; rwa [Finset.card_pair zero_ne_one] at this
      simpa [sorted] using hcard
    let m : ℕ := sorted.length - 1
    have hm_succ : m + 1 = sorted.length := Nat.sub_add_cancel (by linarith)
    have hm_pos : 0 < m := by omega
    let t : Fin (m + 1) → ℝ := fun k => sorted.get ⟨k.val, hm_succ ▸ k.isLt⟩
    have ht_sorted : ∀ k : Fin m, t k.castSucc ≤ t k.succ := fun k => by
      have hp' := B.pairwise_sort (· ≤ ·)
      exact List.pairwise_iff_get.mp hp'
        ⟨k.val, hm_succ ▸ k.castSucc.isLt⟩ ⟨k.val + 1, hm_succ ▸ k.succ.isLt⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val))
    have ht_mem : ∀ k : Fin (m + 1), t k ∈ B := fun k =>
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem sorted ⟨k.val, hm_succ ▸ k.isLt⟩)
    have ht0 : t 0 = 0 := by
      have hge := (Finset.mem_filter.mp (ht_mem 0)).2.1
      have h0in : (0 : ℝ) ∈ sorted := (Finset.mem_sort (· ≤ ·)).mpr h0B
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h0in
      have hle : t 0 ≤ sorted.get idx := by
        by_cases h : (0 : ℕ) = idx.val
        · exact le_of_eq (congrArg sorted.get (Fin.ext h))
        · exact List.pairwise_iff_get.mp (B.pairwise_sort (· ≤ ·))
            ⟨0, by linarith⟩ idx (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (Ne.symm h)))
      linarith [hidx ▸ hle]
    have htm : t (Fin.last m) = 1 := by
      have hle := (Finset.mem_filter.mp (ht_mem (Fin.last m))).2.2
      have h1in : (1 : ℝ) ∈ sorted := (Finset.mem_sort (· ≤ ·)).mpr h1B
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h1in
      have hge : sorted.get idx ≤ t (Fin.last m) := by
        by_cases h : idx.val = m
        · exact le_of_eq (congrArg sorted.get (Fin.ext h))
        · have hidx_lt : idx.val < m :=
            lt_of_le_of_ne (Nat.le_of_lt_succ (by have := idx.isLt; omega)) h
          exact List.pairwise_iff_get.mp (B.pairwise_sort (· ≤ ·))
            idx ⟨m, hm_succ ▸ (Fin.last m).isLt⟩ (Fin.mk_lt_mk.mpr hidx_lt)
      linarith [hidx ▸ hge]
    -- Apply `dist_le_of_finite_partition` on `EuclideanSpace ℝ (Fin p)`!
    let fE (s : ℝ) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Tbot (γ s))
    have hdist_eq : ∀ u v : Fin p → ℝ, dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) = euclNorm (u - v) :=
      fun u v => by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        unfold euclNorm euclNormSq; congr 1
        refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
    have hstep : ∀ k : Fin m,
        dist (fE (t k.succ)) (fE (t k.castSucc)) ≤
          ((1 / 2 : ℝ) * euclNorm (y - x)) * (t k.succ - t k.castSucc) := fun k => by
      by_cases heq : t k.castSucc = t k.succ
      · rw [heq]; simp
      have hlt : t k.castSucc < t k.succ := lt_of_le_of_ne (ht_sorted k) heq
      let mid : ℝ := (t k.castSucc + t k.succ) / 2
      have hmid_l : t k.castSucc < mid := by dsimp only [mid]; linarith
      have hmid_r : mid < t k.succ := by dsimp only [mid]; linarith
      have hmid_01 : 0 < mid ∧ mid < 1 := by
        have h0' := (Finset.mem_filter.mp (ht_mem k.castSucc)).2.1
        have h1' := (Finset.mem_filter.mp (ht_mem k.succ)).2.2
        exact ⟨by linarith, by linarith⟩
      -- No breakpoint lies in `(t k.castSucc, t k.succ)`!
      have hno_bp : ∀ s ∈ B, s ≤ t k.castSucc ∨ t k.succ ≤ s := fun s hs => by
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hs)
        by_cases h : idx.val ≤ k.val
        · left
          by_cases he : idx.val = k.val
          · exact le_of_eq (congrArg sorted.get (Fin.ext he))
          · have hlt' : idx.val < k.val := lt_of_le_of_ne h he
            have hk_lt : k.val < sorted.length := by have := k.isLt; omega
            exact List.pairwise_iff_get.mp (B.pairwise_sort (· ≤ ·))
              idx ⟨k.val, hk_lt⟩ (Fin.mk_lt_mk.mpr hlt')
        · right
          by_cases he : idx.val = k.val + 1
          · exact le_of_eq (congrArg sorted.get (Fin.ext he)).symm
          · have hlt' : k.val + 1 < idx.val := by omega
            exact List.pairwise_iff_get.mp (B.pairwise_sort (· ≤ ·))
              ⟨k.val + 1, hm_succ ▸ k.succ.isLt⟩ idx (Fin.mk_lt_mk.mpr hlt')
      -- Choose cube `c` from `⌊n * γ mid i⌋`!
      have hγ_01 : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ i : Fin p, 0 ≤ γ s i ∧ γ s i ≤ 1 := fun s hs0 hs1 i => by
        have hx' := hx i; have hy' := hy i
        exact ⟨by unfold γ; nlinarith [hx'.1, hy'.1], by unfold γ; nlinarith [hx'.2, hy'.2]⟩
      have hcube_ex : ∀ i : Fin p, ∃ a : Fin n,
          (a.val : ℝ) ≤ (n : ℝ) * γ (t k.castSucc) i ∧ (n : ℝ) * γ (t k.castSucc) i ≤ (a.val : ℝ) + 1 ∧
          (a.val : ℝ) ≤ (n : ℝ) * γ (t k.succ) i ∧ (n : ℝ) * γ (t k.succ) i ≤ (a.val : ℝ) + 1 := fun i => by
        have hmid_mem := hγ_01 mid hmid_01.1.le hmid_01.2.le i
        let a_nat : ℕ := min (n - 1) (Nat.floor ((n : ℝ) * γ mid i))
        let a : Fin n := ⟨a_nat, by omega⟩
        have hmid_lo : (a.val : ℝ) ≤ (n : ℝ) * γ mid i := by
          have : a_nat ≤ Nat.floor ((n : ℝ) * γ mid i) := min_le_right _ _
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity [hmid_mem.1]))
        have hmid_hi : (n : ℝ) * γ mid i ≤ (a.val : ℝ) + 1 := by
          by_cases hfl : Nat.floor ((n : ℝ) * γ mid i) ≤ n - 1
          · have ha : a.val = Nat.floor ((n : ℝ) * γ mid i) := min_eq_right hfl
            rw [ha]; exact (Nat.lt_floor_add_one _).le
          · have ha : a.val = n - 1 := min_eq_left (by omega)
            rw [ha]
            have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
            rw [this]; nlinarith [hmid_mem.2]
        have hstay : ∀ (m : Fin (n + 1)),
            ((m.val : ℝ) ≤ (n : ℝ) * γ mid i → (m.val : ℝ) ≤ (n : ℝ) * γ (t k.castSucc) i ∧
              (m.val : ℝ) ≤ (n : ℝ) * γ (t k.succ) i) ∧
            ((n : ℝ) * γ mid i ≤ (m.val : ℝ) → (n : ℝ) * γ (t k.castSucc) i ≤ (m.val : ℝ) ∧
              (n : ℝ) * γ (t k.succ) i ≤ (m.val : ℝ)) := fun m => by
          by_cases hd : y i = x i
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · unfold γ at h ⊢; simp [hd] at h ⊢; exact h
            · unfold γ at h ⊢; simp [hd] at h ⊢; exact h
          · have hsub_ne : y i - x i ≠ 0 := sub_ne_zero.mpr hd
            let s0 : ℝ := ((m.val : ℝ) / (n : ℝ) - x i) / (y i - x i)
            have hs0_val : (n : ℝ) * γ s0 i = (m.val : ℝ) := by
              unfold γ; simp only [s0]; field_simp [hsub_ne, hn_real_pos.ne']; ring
            have hnot_in : ¬(t k.castSucc < s0 ∧ s0 < t k.succ) := fun ⟨h1, h2⟩ => by
              have hs0B : s0 ∈ B := Finset.mem_filter.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨(i, m), Finset.mem_univ _, rfl⟩)),
                  by linarith [(Finset.mem_filter.mp (ht_mem k.castSucc)).2.1],
                  by linarith [(Finset.mem_filter.mp (ht_mem k.succ)).2.2]⟩
              rcases hno_bp s0 hs0B with hl | hr <;> linarith
            have hlin_s : ∀ s : ℝ, (n : ℝ) * γ s i - (m.val : ℝ) = (n : ℝ) * (y i - x i) * (s - s0) :=
              fun s => by rw [← hs0_val]; unfold γ; ring
            constructor
            · intro h; rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
              · have hslope_neg : (n : ℝ) * (y i - x i) < 0 := mul_neg_of_pos_of_neg hn_real_pos hneg
                have hs0_ge : mid ≤ s0 := by
                  have hm := hlin_s mid
                  have hnn : 0 ≤ (n : ℝ) * (y i - x i) * (mid - s0) := by linarith
                  by_contra hlt'; push Not at hlt'
                  linarith [mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hlt')]
                have hs0_ge' : t k.succ ≤ s0 := by
                  by_contra hlt'; exact hnot_in ⟨by linarith, by linarith⟩
                exact ⟨by linarith [hlin_s (t k.castSucc), mul_nonneg_of_nonpos_of_nonpos hslope_neg.le (by linarith : t k.castSucc - s0 ≤ 0)],
                       by linarith [hlin_s (t k.succ), mul_nonneg_of_nonpos_of_nonpos hslope_neg.le (by linarith : t k.succ - s0 ≤ 0)]⟩
              · have hslope_pos : 0 < (n : ℝ) * (y i - x i) := mul_pos hn_real_pos hpos
                have hs0_le : s0 ≤ mid := by
                  have hm := hlin_s mid
                  have hnn : 0 ≤ (n : ℝ) * (y i - x i) * (mid - s0) := by linarith
                  by_contra hgt'; push Not at hgt'
                  linarith [mul_neg_of_pos_of_neg hslope_pos (sub_neg.mpr hgt')]
                have hs0_le' : s0 ≤ t k.castSucc := by
                  by_contra hgt'; exact hnot_in ⟨by linarith, by linarith⟩
                exact ⟨by linarith [hlin_s (t k.castSucc), mul_nonneg hslope_pos.le (by linarith : 0 ≤ t k.castSucc - s0)],
                       by linarith [hlin_s (t k.succ), mul_nonneg hslope_pos.le (by linarith : 0 ≤ t k.succ - s0)]⟩
            · intro h; rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
              · have hslope_neg : (n : ℝ) * (y i - x i) < 0 := mul_neg_of_pos_of_neg hn_real_pos hneg
                have hs0_le : s0 ≤ mid := by
                  have hm := hlin_s mid
                  have hnp : (n : ℝ) * (y i - x i) * (mid - s0) ≤ 0 := by linarith
                  by_contra hgt'; push Not at hgt'
                  linarith [mul_pos_of_neg_of_neg hslope_neg (sub_neg.mpr hgt')]
                have hs0_le' : s0 ≤ t k.castSucc := by
                  by_contra hgt'; exact hnot_in ⟨by linarith, by linarith⟩
                exact ⟨by linarith [hlin_s (t k.castSucc), mul_nonpos_of_nonpos_of_nonneg hslope_neg.le (by linarith : 0 ≤ t k.castSucc - s0)],
                       by linarith [hlin_s (t k.succ), mul_nonpos_of_nonpos_of_nonneg hslope_neg.le (by linarith : 0 ≤ t k.succ - s0)]⟩
              · have hslope_pos : 0 < (n : ℝ) * (y i - x i) := mul_pos hn_real_pos hpos
                have hs0_ge : mid ≤ s0 := by
                  have hm := hlin_s mid
                  have hnp : (n : ℝ) * (y i - x i) * (mid - s0) ≤ 0 := by linarith
                  by_contra hlt'; push Not at hlt'
                  linarith [mul_pos hslope_pos (sub_pos.mpr hlt')]
                have hs0_ge' : t k.succ ≤ s0 := by
                  by_contra hlt'; exact hnot_in ⟨by linarith, by linarith⟩
                exact ⟨by linarith [hlin_s (t k.castSucc), mul_nonpos_of_nonneg_of_nonpos hslope_pos.le (by linarith : t k.castSucc - s0 ≤ 0)],
                       by linarith [hlin_s (t k.succ), mul_nonpos_of_nonneg_of_nonpos hslope_pos.le (by linarith : t k.succ - s0 ≤ 0)]⟩
        have h1 := (hstay ⟨a.val, by omega⟩).1 hmid_lo
        have h2 := (hstay ⟨a.val + 1, by omega⟩).2 (by push_cast; exact hmid_hi)
        exact ⟨a, h1.1, by push_cast at h2; exact h2.1, h1.2, by push_cast at h2; exact h2.2⟩
      choose c hc_lo1 hc_hi1 hc_lo2 hc_hi2 using hcube_ex
      -- Choose permutation `π` sorting `n * γ mid - c` in descending order.
      obtain ⟨π, hπ_mid⟩ := exists_perm_antitone (fun i : Fin p => (n : ℝ) * γ mid i - (c i).val)
      have hord_end : ∀ (i j : Fin p), i ≤ j →
          ((n : ℝ) * γ (t k.castSucc) (π j) - (c (π j)).val ≤ (n : ℝ) * γ (t k.castSucc) (π i) - (c (π i)).val) ∧
          ((n : ℝ) * γ (t k.succ) (π j) - (c (π j)).val ≤ (n : ℝ) * γ (t k.succ) (π i) - (c (π i)).val) := by
        intro i j hij
        set i' := π i; set j' := π j
        let d : ℤ := (c i').val - (c j').val
        have hd_bd : d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
          simp only [Finset.mem_Icc]; have := (c i').isLt; have := (c j').isLt; omega
        have hmid_ineq : (d : ℝ) / (n : ℝ) ≤ γ mid i' - γ mid j' := by
          have h := hπ_mid i j hij
          have h1 : ((c i').val : ℝ) - (c j').val ≤ (n : ℝ) * (γ mid i' - γ mid j') := by linarith
          rw [div_le_iff₀ hn_real_pos]; push_cast [d]; linarith
        by_cases hd : (y i' - x i') - (y j' - x j') = 0
        · have heq_s : ∀ s, γ s i' - γ s j' = γ mid i' - γ mid j' := fun s => by
            unfold γ; linear_combination (s - mid) * hd
          have hm1 : (d : ℝ) ≤ (n : ℝ) * (γ mid i' - γ mid j') :=
            (div_le_iff₀ hn_real_pos).mp hmid_ineq |>.trans_eq (mul_comm _ _)
          push_cast [d] at hm1
          exact ⟨by have h := congrArg ((n : ℝ) * ·) (heq_s (t k.castSucc)); linarith,
                 by have h := congrArg ((n : ℝ) * ·) (heq_s (t k.succ)); linarith⟩
        · let s0 : ℝ := ((d : ℝ) / (n : ℝ) - (x i' - x j')) / ((y i' - x i') - (y j' - x j'))
          have hs0_val : (n : ℝ) * (γ s0 i' - γ s0 j') = (d : ℝ) := by
            unfold γ; simp only [s0]; field_simp [hd, hn_real_pos.ne']; ring
          have hnot_in : ¬(t k.castSucc < s0 ∧ s0 < t k.succ) := fun ⟨h1, h2⟩ => by
            have hs0B : s0 ∈ B := Finset.mem_filter.mpr
              ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨((i', j'), d), Finset.mem_product.mpr ⟨Finset.mem_univ _, hd_bd⟩, rfl⟩),
                by linarith [(Finset.mem_filter.mp (ht_mem k.castSucc)).2.1],
                by linarith [(Finset.mem_filter.mp (ht_mem k.succ)).2.2]⟩
            rcases hno_bp s0 hs0B with hl | hr <;> linarith
          have hlin_s : ∀ s : ℝ, (n : ℝ) * (γ s i' - γ s j') - (d : ℝ) =
              (n : ℝ) * ((y i' - x i') - (y j' - x j')) * (s - s0) := fun s => by
            rw [← hs0_val]; unfold γ; ring
          have hm0 : 0 ≤ (n : ℝ) * (γ mid i' - γ mid j') - (d : ℝ) := by
            have := (div_le_iff₀ hn_real_pos).mp hmid_ineq; linarith
          have hboth : 0 ≤ (n : ℝ) * (γ (t k.castSucc) i' - γ (t k.castSucc) j') - (d : ℝ) ∧
              0 ≤ (n : ℝ) * (γ (t k.succ) i' - γ (t k.succ) j') - (d : ℝ) := by
            rcases lt_or_gt_of_ne hd with hneg | hpos
            · have hslope_neg : (n : ℝ) * ((y i' - x i') - (y j' - x j')) < 0 :=
                mul_neg_of_pos_of_neg hn_real_pos hneg
              have hs0_ge : mid ≤ s0 := by
                have hm := hlin_s mid
                have hnn : 0 ≤ (n : ℝ) * ((y i' - x i') - (y j' - x j')) * (mid - s0) := by linarith
                by_contra hlt'; push Not at hlt'
                linarith [mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hlt')]
              have hs0_ge' : t k.succ ≤ s0 := by
                by_contra hlt'; exact hnot_in ⟨by linarith, by linarith⟩
              exact ⟨by linarith [hlin_s (t k.castSucc), mul_nonneg_of_nonpos_of_nonpos hslope_neg.le (by linarith : t k.castSucc - s0 ≤ 0)],
                     by linarith [hlin_s (t k.succ), mul_nonneg_of_nonpos_of_nonpos hslope_neg.le (by linarith : t k.succ - s0 ≤ 0)]⟩
            · have hslope_pos : 0 < (n : ℝ) * ((y i' - x i') - (y j' - x j')) :=
                mul_pos hn_real_pos hpos
              have hs0_le : s0 ≤ mid := by
                have hm := hlin_s mid
                have hnn : 0 ≤ (n : ℝ) * ((y i' - x i') - (y j' - x j')) * (mid - s0) := by linarith
                by_contra hgt'; push Not at hgt'
                linarith [mul_neg_of_pos_of_neg hslope_pos (sub_neg.mpr hgt')]
              have hs0_le' : s0 ≤ t k.castSucc := by
                by_contra hgt'; exact hnot_in ⟨by linarith, by linarith⟩
              exact ⟨by linarith [hlin_s (t k.castSucc), mul_nonneg hslope_pos.le (by linarith : 0 ≤ t k.castSucc - s0)],
                     by linarith [hlin_s (t k.succ), mul_nonneg hslope_pos.le (by linarith : 0 ≤ t k.succ - s0)]⟩
          push_cast [d] at hboth
          exact ⟨by linarith [hboth.1], by linarith [hboth.2]⟩
      have hlip := hTbot_lip_simplex c π (γ (t k.succ)) (γ (t k.castSucc))
        (fun i => ⟨hc_lo2 i, hc_hi2 i⟩) (fun i => ⟨hc_lo1 i, hc_hi1 i⟩)
        (fun i j hij => (hord_end i j hij).2) (fun i j hij => (hord_end i j hij).1)
      rw [hdist_eq]
      have hlen_seg : euclNorm (γ (t k.succ) - γ (t k.castSucc)) =
          (t k.succ - t k.castSucc) * euclNorm (y - x) := by
        have hsub : γ (t k.succ) - γ (t k.castSucc) = (t k.succ - t k.castSucc) • (y - x) := by
          funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, γ]; ring
        rw [hsub, euclNorm_smul, abs_of_nonneg (sub_nonneg.mpr (ht_sorted k))]
      rw [hlen_seg] at hlip
      calc euclNorm (Tbot (γ (t k.succ)) - Tbot (γ (t k.castSucc)))
          ≤ (1 / 2 : ℝ) * ((t k.succ - t k.castSucc) * euclNorm (y - x)) := hlip
        _ = (1 / 2 : ℝ) * euclNorm (y - x) * (t k.succ - t k.castSucc) := by ring
    have hfin := dist_le_of_finite_partition fE t ht0 htm ht_sorted hstep
    have hg0_eq : γ 0 = x := by funext i; simp [γ]
    have hg1_eq : γ 1 = y := by funext i; simp [γ]
    simp only [fE, hg0_eq, hg1_eq] at hfin
    rw [hdist_eq] at hfin
    have hcomm : euclNorm (y - x) = euclNorm (x - y) := by
      unfold euclNorm euclNormSq; congr 1; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    have hcomm2 : euclNorm (Tbot y - Tbot x) = euclNorm (Tbot x - Tbot y) := by
      unfold euclNorm euclNormSq; congr 1; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [hcomm, hcomm2] at hfin; exact hfin
  -- Unique zero of `gBot` on `[0, 1]^p` via `exists_unique_fixed_point_closedBall`!
  have huniq_bot : ∀ x y : Fin p → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → gBot x = 0 → gBot y = 0 → x = y := fun x y hx hy hgx hgy => by
    have hTx : Tbot x = x := by simp [Tbot, hgx]
    have hTy : Tbot y = y := by simp [Tbot, hgy]
    have hle := hTbot_lip x y hx hy
    rw [hTx, hTy] at hle
    have h0 : euclNormSq (x - y) = 0 := by
      have := euclNorm_sq (x - y); nlinarith [euclNorm_nonneg (x - y), euclNormSq_nonneg (x - y)]
    exact funext fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - y j))).mp h0 i (Finset.mem_univ _)))
  have hex_bot : ∃ x : Fin p → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ gBot x = 0 := by
    let TE (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Tbot z.ofLp)
    let z0 : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x0
    have hdist_E : ∀ u v : EuclideanSpace ℝ (Fin p), dist u v = euclNorm (u.ofLp - v.ofLp) := fun u v => by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]; unfold euclNorm euclNormSq
      congr 1; exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
    have hball_in : ∀ z ∈ Metric.closedBall z0 (margin / 2), ∀ i : Fin p, z.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by
      intro z hz i
      have hd : |z.ofLp i - x0 i| ≤ margin / 2 := by
        have h1 : dist z z0 ≤ margin / 2 := Metric.mem_closedBall.mp hz
        rw [hdist_E] at h1
        have hsq : (z.ofLp i - x0 i) ^ 2 ≤ euclNormSq (z.ofLp - x0) :=
          Finset.single_le_sum (f := fun j => (z.ofLp j - x0 j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq_eq_abs] at hrt
        exact hrt.trans h1
      have hm : margin ≤ min (x0 i) (1 - x0 i) := Finset.inf'_le _ (Finset.mem_univ i)
      exact ⟨by linarith [(abs_le.mp hd).1, le_trans hm (min_le_left _ _)],
             by linarith [(abs_le.mp hd).2, le_trans hm (min_le_right _ _)]⟩
    have hTE_lip : ∀ u ∈ Metric.closedBall z0 (margin / 2), ∀ v ∈ Metric.closedBall z0 (margin / 2),
        dist (TE u) (TE v) ≤ (1 / 2 : ℝ) * dist u v := fun u hu v hv => by
      rw [hdist_E, hdist_E]; exact hTbot_lip u.ofLp v.ofLp (hball_in u hu) (hball_in v hv)
    -- Bound `dist (TE z0) z0 = euclNorm (D.symm (gBot x0)) ≤ margin / 4`!
    have hTE_z0 : dist (TE z0) z0 ≤ (margin / 2) / 2 := by
      rw [hdist_E]
      have hsub : (TE z0).ofLp - z0.ofLp = -(D.symm (gBot x0)) := by
        funext i; simp [TE, z0, Tbot]
      rw [hsub, show -(D.symm (gBot x0)) = (-1 : ℝ) • D.symm (gBot x0) by simp,
        euclNorm_smul]; norm_num
      refine (hM_bd (gBot x0)).trans ?_
      -- Express `gBot x0` as a convex combination of vertex values within `1/n` of `x0`.
      have hx0_mem : ∀ i, x0 i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨(hx0 i).1.le, (hx0 i).2.le⟩
      have hc_ex : ∀ i : Fin p, ∃ a : Fin n,
          (a.val : ℝ) ≤ (n : ℝ) * x0 i ∧ (n : ℝ) * x0 i ≤ (a.val : ℝ) + 1 := fun i => by
        let a_nat := min (n - 1) (Nat.floor ((n : ℝ) * x0 i))
        refine ⟨⟨a_nat, by omega⟩, ?_, ?_⟩
        · exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity [(hx0 i).1.le]))
        · by_cases hfl : Nat.floor ((n : ℝ) * x0 i) ≤ n - 1
          · change (n : ℝ) * x0 i ≤ (a_nat : ℝ) + 1
            dsimp only [a_nat]; rw [min_eq_right hfl]; exact (Nat.lt_floor_add_one _).le
          · change (n : ℝ) * x0 i ≤ (a_nat : ℝ) + 1
            dsimp only [a_nat]; rw [min_eq_left (by omega)]
            have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
            rw [this]; nlinarith [(hx0 i).2]
      choose c0 hc0_lo hc0_hi using hc_ex
      let t0 : Fin p → ℝ := fun i => (n : ℝ) * x0 i - (c0 i).val
      obtain ⟨π0, hπ0⟩ := exists_perm_antitone t0
      let vtx0 (k : Fin (p + 1)) : Fin p → Fin (n + 1) :=
        fun i => ⟨(c0 i).val + if (π0.symm i).val < k.val then 1 else 0, by
          have := (c0 i).isLt; split_ifs <;> omega⟩
      let lam0 (k : Fin (p + 1)) : ℝ :=
        (if h0 : k.val = 0 then 1 else t0 (π0 ⟨k.val - 1, by omega⟩)) -
        (if h1 : k.val = p then 0 else t0 (π0 ⟨k.val, by omega⟩))
      have hgb0 : gBot x0 = ∑ k : Fin (p + 1), lam0 k • gb (vtx0 k) := by
        unfold gBot
        rw [show (fun i => (n : ℝ) * x0 i) = fun i => (c0 i).val + t0 i by funext i; simp [t0]]
        exact plBot_eq_bary hp gb c0 t0 (fun i => by linarith [hc0_lo i]) (fun i => by linarith [hc0_hi i]) π0 hπ0
      have hlam0_nn : ∀ k, 0 ≤ lam0 k := fun k => by
        unfold lam0; split_ifs with h0 h1
        · norm_num
        · linarith [hc0_hi (π0 ⟨k.val, by omega⟩)]
        · linarith [hc0_lo (π0 ⟨k.val - 1, by omega⟩)]
        · have := hπ0 ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega)); linarith
      have hlam0_sum : ∑ k, lam0 k = 1 := lam_sum_eq_one t0 π0
      have hv_bd : ∀ k : Fin (p + 1),
          euclNorm (gb (vtx0 k) - 0) ≤ 2 * K * Real.sqrt (p : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2 := fun k => by
        rw [sub_zero]
        let vk : Fin p → ℝ := fun i => (vtx0 k i).val / (n : ℝ)
        have hvk_mem : ∀ i, vk i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
          have := (vtx0 k i).isLt
          exact ⟨by positivity, (div_le_one hn_real_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ this)⟩
        have hdx_vk : euclNorm (vk - x0) ≤ Real.sqrt (p : ℝ) / (n : ℝ) := by
          have hsq : euclNormSq (vk - x0) ≤ (p : ℝ) * (1 / (n : ℝ)) ^ 2 := by
            unfold euclNormSq
            calc ∑ i : Fin p, (vk i - x0 i) ^ 2
                ≤ ∑ _i : Fin p, (1 / (n : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
                  have hd : |vk i - x0 i| ≤ 1 / (n : ℝ) := by
                    simp only [vk, vtx0, abs_le]
                    have hl := hc0_lo i; have hr := hc0_hi i
                    constructor
                    · rw [show -(1 / (n : ℝ)) = (-1) / (n : ℝ) by ring, le_sub_iff_add_le]
                      split_ifs
                      · rw [show (-1) / (n : ℝ) + x0 i = ((n : ℝ) * x0 i - 1) / (n : ℝ) by field_simp [hn_real_pos.ne']; ring]
                        exact div_le_div_of_nonneg_right (by push_cast; linarith) hn_real_pos.le
                      · rw [show (-1) / (n : ℝ) + x0 i = ((n : ℝ) * x0 i - 1) / (n : ℝ) by field_simp [hn_real_pos.ne']; ring]
                        exact div_le_div_of_nonneg_right (by push_cast; linarith) hn_real_pos.le
                    · rw [sub_le_iff_le_add]
                      split_ifs
                      · rw [show 1 / (n : ℝ) + x0 i = ((n : ℝ) * x0 i + 1) / (n : ℝ) by field_simp [hn_real_pos.ne']; ring]
                        exact div_le_div_of_nonneg_right (by push_cast; linarith) hn_real_pos.le
                      · rw [show 1 / (n : ℝ) + x0 i = ((n : ℝ) * x0 i + 1) / (n : ℝ) by field_simp [hn_real_pos.ne']; ring]
                        exact div_le_div_of_nonneg_right (by push_cast; linarith) hn_real_pos.le
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
              _ = (p : ℝ) * (1 / (n : ℝ)) ^ 2 := by simp
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq (by positivity), mul_one_div] at this
        -- `‖F(vk, 0)‖ = ‖D (vk - x0 - r(vk) + r(x0))‖ ≤ K * (1 + 1/(4√p)) * ‖vk - x0‖`
        have hF_bd : euclNorm (F (Fin.snoc vk 0)) ≤ 2 * K * Real.sqrt (p : ℝ) / (n : ℝ) := by
          have h1 := hbot_lip vk x0 hvk_mem hx0_mem
          rw [hbot_zero, map_zero, sub_zero] at h1
          have hD_eq : F (Fin.snoc vk 0) = D (vk - x0 - ((vk - D.symm (F (Fin.snoc vk 0))) - x0)) := by
            simp [map_sub]
          have hnorm_in : euclNorm (vk - x0 - ((vk - D.symm (F (Fin.snoc vk 0))) - x0)) ≤
              2 * euclNorm (vk - x0) := by
            have := euclNorm_sub_le (vk - x0) ((vk - D.symm (F (Fin.snoc vk 0))) - x0)
            have hsp : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
              have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
              simpa [Real.sqrt_one] using Real.sqrt_le_sqrt this
            have hq : 1 / (4 * Real.sqrt (p : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith [mul_le_mul_of_nonneg_right hq (euclNorm_nonneg (vk - x0))]
          rw [hD_eq]
          calc euclNorm (D _) ≤ K * euclNorm _ := hK_bd _
            _ ≤ K * (2 * euclNorm (vk - x0)) := mul_le_mul_of_nonneg_left hnorm_in (by linarith)
            _ ≤ K * (2 * (Real.sqrt (p : ℝ) / (n : ℝ))) :=
                mul_le_mul_of_nonneg_left (by linarith [hdx_vk]) (by linarith)
            _ = 2 * K * Real.sqrt (p : ℝ) / (n : ℝ) := by ring
        have herr := (hg_err (Fin.snoc (vtx0 k) ⟨0, Nat.zero_lt_succ n⟩)).trans (min_le_right _ _)
        have hpt : toPt (Fin.snoc (vtx0 k) ⟨0, Nat.zero_lt_succ n⟩) = Fin.snoc vk 0 := by
          funext r; refine Fin.lastCases ?_ ?_ r <;> simp [toPt, vk]
        have htri := euclNorm_add_le (gb (vtx0 k) - F (Fin.snoc vk 0)) (F (Fin.snoc vk 0))
        rw [sub_add_cancel] at htri
        refine htri.trans ?_
        have h1 : gb (vtx0 k) - F (Fin.snoc vk 0) = g (Fin.snoc (vtx0 k) ⟨0, Nat.zero_lt_succ n⟩) - g0 (Fin.snoc (vtx0 k) ⟨0, Nat.zero_lt_succ n⟩) := by
          dsimp only [gb, g0]; rw [hpt]
        rw [h1]; linarith [herr, hF_bd]
      have hconv := euclNorm_convex_sub_le lam0 (fun k => gb (vtx0 k)) 0 hlam0_nn hlam0_sum hv_bd
      rw [← hgb0, sub_zero] at hconv
      exact (mul_le_mul_of_nonneg_left hconv (by linarith)).trans (by linarith [hbot_small])
    obtain ⟨z, ⟨hz_mem, hz_fix⟩, _⟩ :=
      exists_unique_fixed_point_closedBall z0 (by linarith : 0 < margin / 2) hTE_lip hTE_z0
    refine ⟨z.ofLp, hball_in z hz_mem, ?_⟩
    have h1 : Tbot z.ofLp = z.ofLp := congrArg WithLp.ofLp hz_fix
    have h2 : D.symm (gBot z.ofLp) = 0 := by
      funext i
      have hi := congrFun h1 i
      change z.ofLp i - D.symm (gBot z.ofLp) i = z.ofLp i at hi
      change D.symm (gBot z.ofLp) i = 0
      linarith
    exact D.symm.injective (h2.trans D.symm.map_zero.symm)
  obtain ⟨xStar, hxStar_mem, hxStar_zero⟩ := hex_bot
  -- Pick the bottom simplex `(cStar, πStar)` containing `xStar` and show `bdryF = {(liftBot cStar πStar, last)}`.
  have hcS_ex : ∀ i : Fin p, ∃ a : Fin n,
      (a.val : ℝ) ≤ (n : ℝ) * xStar i ∧ (n : ℝ) * xStar i ≤ (a.val : ℝ) + 1 := fun i => by
    let a_nat := min (n - 1) (Nat.floor ((n : ℝ) * xStar i))
    refine ⟨⟨a_nat, by omega⟩, ?_, ?_⟩
    · exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity [(hxStar_mem i).1]))
    · by_cases hfl : Nat.floor ((n : ℝ) * xStar i) ≤ n - 1
      · change (n : ℝ) * xStar i ≤ (a_nat : ℝ) + 1
        dsimp only [a_nat]; rw [min_eq_right hfl]; exact (Nat.lt_floor_add_one _).le
      · change (n : ℝ) * xStar i ≤ (a_nat : ℝ) + 1
        dsimp only [a_nat]; rw [min_eq_left (by omega)]
        have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
        rw [this]; nlinarith [(hxStar_mem i).2]
  choose cStar hcS_lo hcS_hi using hcS_ex
  let tStar (i : Fin p) : ℝ := (n : ℝ) * xStar i - (cStar i).val
  obtain ⟨πStar, hπStar⟩ := exists_perm_antitone tStar
  let qStar : PosSimplex p n × Fin (p + 2) := (liftBot cStar πStar, Fin.last (p + 1))
  have hqStar_mem : qStar ∈ bdryF := by
    let vtxS (k : Fin (p + 1)) : Fin p → Fin (n + 1) :=
      fun i => ⟨(cStar i).val + if (πStar.symm i).val < k.val then 1 else 0, by
        have := (cStar i).isLt; split_ifs <;> omega⟩
    let lamS (k : Fin (p + 1)) : ℝ :=
      (if h0 : k.val = 0 then 1 else tStar (πStar ⟨k.val - 1, by omega⟩)) -
      (if h1 : k.val = p then 0 else tStar (πStar ⟨k.val, by omega⟩))
    have hsum1 : ∑ k, lamS k = 1 := lam_sum_eq_one tStar πStar
    have hnn : ∀ k, 0 ≤ lamS k := fun k => by
      unfold lamS; split_ifs with h0 h1
      · norm_num
      · linarith [hcS_hi (πStar ⟨k.val, by omega⟩)]
      · linarith [hcS_lo (πStar ⟨k.val - 1, by omega⟩)]
      · have := hπStar ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega)); linarith
    have hz : ∑ k : Fin (p + 1), lamS k • gb (vtxS k) = 0 := by
      have h := plBot_eq_bary hp gb cStar tStar
        (fun i => by linarith [hcS_lo i]) (fun i => by linarith [hcS_hi i]) πStar hπStar
      rw [← h]
      convert hxStar_zero using 2; funext i; simp [tStar]
    have hpos : ∀ j : Fin (p + 1), 0 < lamS j := fun j => by
      let lamExt : Fin (p + 2) → ℝ := qStar.2.insertNth (α := fun _ => ℝ) 0 lamS
      have hins_nn : ∀ i : Fin (p + 2), 0 ≤ lamExt i := fun i => by
        by_cases hi : i = qStar.2
        · subst hi; simp [lamExt]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [lamExt, Fin.insertNth_apply_succAbove]
          exact hnn r
      have hins_sum : ∑ i : Fin (p + 2), lamExt i = 1 := by
        rw [Fin.sum_univ_succAbove _ qStar.2]; simp [lamExt, hsum1]
      have hins_zero : ∑ i : Fin (p + 2), lamExt i • g (posVert qStar.1 i) = 0 := by
        rw [Fin.sum_univ_succAbove _ qStar.2]; simp only [lamExt, Fin.insertNth_apply_same, zero_smul, zero_add,
          Fin.insertNth_apply_succAbove]
        rw [← hz]; refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; exact congrArg g (hlift_vert cStar πStar k)
      have h := (hgen qStar.1).facet_zero_strict_pos hins_nn hins_sum hins_zero
        (Fin.insertNth_apply_same (α := fun _ => ℝ) qStar.2 0 lamS) (qStar.2.succAbove_ne j)
      simpa [lamExt] using h
    have hhz : facetHasZero g qStar.1 qStar.2 := ⟨lamS, hpos, hsum1, by
      rw [← hz]; refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; exact congrArg g (hlift_vert cStar πStar k)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, qStar.2, hhz⟩, hhz⟩, hlift_bdry cStar πStar⟩
  have hbdry_sub : bdryF ⊆ {qStar} := by
    intro ⟨s, k⟩ hq
    have hbd : IsPosBdry s k := (Finset.mem_filter.mp hq).2
    have hhz : facetHasZero g s k := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
    have hbot : k.val = p + 1 ∧ s.perm (Fin.last p) = Fin.last p := by
      by_contra hn; exact hno_side_top s k hbd hn hhz
    have hk_eq : k = Fin.last (p + 1) := Fin.ext hbot.1
    have hcube_last : (s.cube (Fin.last p)).val = 0 := by
      rcases hbd with ⟨hk0, _⟩ | ⟨_, h0⟩
      · omega
      · rwa [hbot.2] at h0
    let c (i : Fin p) : Fin n := s.cube i.castSucc
    let π : Equiv.Perm (Fin p) :=
      { toFun := fun i => ⟨(s.perm i.castSucc).val, by
          have hne : s.perm i.castSucc ≠ Fin.last p := fun h =>
            Fin.castSucc_ne_last i (s.perm.injective (h.trans hbot.2.symm))
          have := (s.perm i.castSucc).isLt
          by_contra hge; exact hne (Fin.ext (by simp [Fin.last]; omega))⟩
        invFun := fun i => ⟨(s.perm.symm i.castSucc).val, by
          have hne : s.perm.symm i.castSucc ≠ Fin.last p := fun h =>
            Fin.castSucc_ne_last i (by rw [← s.perm.apply_symm_apply i.castSucc, h, hbot.2])
          have := (s.perm.symm i.castSucc).isLt
          by_contra hge; exact hne (Fin.ext (by simp [Fin.last]; omega))⟩
        left_inv := fun i => by apply Fin.ext; simp
        right_inv := fun i => by apply Fin.ext; simp }
    have hs_eq : s = liftBot c π := by
      cases s with | mk sc sp =>
      congr 1
      · funext i; refine Fin.lastCases ?_ ?_ i
        · apply Fin.ext
          change (sc (Fin.last p)).val = (Fin.snoc (α := fun _ => Fin n) c ⟨0, hn_pos⟩ (Fin.last p)).val
          rw [Fin.snoc_last]; exact hcube_last
        · intro j
          change sc j.castSucc = Fin.snoc (α := fun _ => Fin n) c ⟨0, hn_pos⟩ j.castSucc
          rw [Fin.snoc_castSucc]
      · apply Equiv.ext; intro i; refine Fin.lastCases ?_ ?_ i
        · simp [liftBot, hbot.2]
        · intro j; apply Fin.ext; simp [liftBot, π]
    have hhz' : facetHasZero g (liftBot c π) (Fin.last (p + 1)) := by
      rwa [← hs_eq, ← hk_eq]
    obtain ⟨lam, hlp, hls, hlz⟩ := hhz'
    -- Recover the unique point `x = ∑ lam_j • vtx_j ∈ (0, 1)^p` with `gBot x = 0`!
    let t (i : Fin p) : ℝ := ∑ j : Fin (p + 1), if (π.symm i).val < j.val then lam j else 0
    have ht_strict : ∀ i j : Fin p, i < j → t (π j) < t (π i) := fun i j hij => by
      simp only [t, Equiv.symm_apply_apply]
      have hsub : ∀ r : Fin (p + 1),
          (if i.val < r.val then lam r else 0) - (if j.val < r.val then lam r else 0) =
          if i.val < r.val ∧ r.val ≤ j.val then lam r else 0 := fun r => by
        by_cases hi : i.val < r.val <;> by_cases hj : j.val < r.val
        · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_right (by omega), sub_self]
        · rw [ite_eq_left hi, ite_eq_right hj, ite_eq_left ⟨hi, by omega⟩, sub_zero]
        · exfalso; omega
        · rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right (by omega), sub_self]
      have hdiff : (∑ r, if i.val < r.val then lam r else 0) - (∑ r, if j.val < r.val then lam r else 0) =
          ∑ r : Fin (p + 1), if i.val < r.val ∧ r.val ≤ j.val then lam r else 0 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => hsub r
      have hpos_d : 0 < ∑ r : Fin (p + 1), if i.val < r.val ∧ r.val ≤ j.val then lam r else 0 := by
        let r0 : Fin (p + 1) := ⟨i.val + 1, by omega⟩
        refine lt_of_lt_of_le (hlp r0) ?_
        have hterm : (if i.val < r0.val ∧ r0.val ≤ j.val then lam r0 else 0) = lam r0 :=
          ite_eq_left ⟨by dsimp only [r0]; omega, by dsimp only [r0]; omega⟩
        rw [← hterm]
        exact Finset.single_le_sum
          (f := fun r : Fin (p + 1) => if i.val < r.val ∧ r.val ≤ j.val then lam r else 0)
          (fun r _ => by
            by_cases hr : i.val < r.val ∧ r.val ≤ j.val
            · rw [ite_eq_left hr]; exact (hlp r).le
            · rw [ite_eq_right hr]) (Finset.mem_univ r0)
      linarith
    have ht_01 : ∀ i : Fin p, 0 < t i ∧ t i < 1 := fun i => by
      simp only [t]
      constructor
      · refine lt_of_lt_of_le (hlp (Fin.last p)) ?_
        have : (if (π.symm i).val < (Fin.last p).val then lam (Fin.last p) else 0) = lam (Fin.last p) :=
          ite_eq_left (by simp [Fin.last])
        rw [← this]
        exact Finset.single_le_sum
          (f := fun r : Fin (p + 1) => if (π.symm i).val < r.val then lam r else 0)
          (fun r _ => by
            by_cases hr : (π.symm i).val < r.val
            · rw [ite_eq_left hr]; exact (hlp r).le
            · rw [ite_eq_right hr]) (Finset.mem_univ (Fin.last p))
      · have hle : ∑ r : Fin (p + 1), (if (π.symm i).val < r.val then lam r else 0) ≤
            (∑ r : Fin (p + 1), lam r) - lam 0 := by
          have : (∑ r : Fin (p + 1), lam r) - (∑ r : Fin (p + 1), if (π.symm i).val < r.val then lam r else 0) =
              ∑ r : Fin (p + 1), if r.val ≤ (π.symm i).val then lam r else 0 := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by
              by_cases hr : (π.symm i).val < r.val
              · rw [ite_eq_left hr, ite_eq_right (by omega), sub_self]
              · rw [ite_eq_right hr, ite_eq_left (by omega), sub_zero]
          have hge0 : lam 0 ≤ ∑ r : Fin (p + 1), if r.val ≤ (π.symm i).val then lam r else 0 := by
            have : (if (0 : Fin (p + 1)).val ≤ (π.symm i).val then lam 0 else 0) = lam 0 :=
              ite_eq_left (Nat.zero_le _)
            rw [← this]
            exact Finset.single_le_sum
              (f := fun r : Fin (p + 1) => if r.val ≤ (π.symm i).val then lam r else 0)
              (fun r _ => by
                by_cases hr : r.val ≤ (π.symm i).val
                · rw [ite_eq_left hr]; exact (hlp r).le
                · rw [ite_eq_right hr]) (Finset.mem_univ 0)
          linarith
        linarith [hlp 0]
    let x : Fin p → ℝ := fun i => ((c i).val + t i) / (n : ℝ)
    have hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
      have hc_lt := (c i).isLt
      have ht_i := ht_01 i
      have h1 : ((c i).val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hc_lt
      exact ⟨div_nonneg (by linarith [ht_i.1, Nat.cast_nonneg (α := ℝ) (c i).val]) hn_real_pos.le,
        (div_le_one hn_real_pos).mpr (by linarith [ht_i.2])⟩
    have hlam_eq : ∀ k : Fin (p + 1),
        lam k = (if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
                (if h1 : k.val = p then 0 else t (π ⟨k.val, by omega⟩)) := fun k => by
      by_cases h0 : k.val = 0 <;> by_cases h1 : k.val = p
      · omega
      · simp only [h0, dite_true, t, Equiv.symm_apply_apply]
        rw [dif_neg (by omega : ¬(0 = p))]
        have hsum_diff : (∑ r : Fin (p + 1), lam r) - (∑ r : Fin (p + 1), if 0 < r.val then lam r else 0) = lam k := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
          · simp [h0]
          · intro r _ hr
            have hpos_r : 0 < r.val := by by_contra h; exact hr (Fin.ext (by omega))
            simp [hpos_r]
          · intro h; exact absurd (Finset.mem_univ k) h
        linarith [hls, hsum_diff]
      · simp only [h1, dite_true, sub_zero, t, Equiv.symm_apply_apply]
        rw [dif_neg (by omega : ¬(p = 0))]
        rw [Finset.sum_eq_single k]
        · simp [h1, show p - 1 < p by omega]
        · intro r _ hr
          have hnr : ¬(p - 1 < r.val) := by
            have := r.isLt; by_contra h; exact hr (Fin.ext (by omega))
          simp [hnr]
        · intro h; exact absurd (Finset.mem_univ k) h
      · simp only [h0, h1, dite_false, t, Equiv.symm_apply_apply]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp [show k.val - 1 < k.val by omega]
        · intro r _ hr
          by_cases h1r : k.val - 1 < r.val <;> by_cases h2r : k.val < r.val
          · rw [ite_eq_left h1r, ite_eq_left h2r, sub_self]
          · exfalso; apply hr; apply Fin.ext; omega
          · exfalso; omega
          · rw [ite_eq_right h1r, ite_eq_right h2r, sub_self]
        · intro h; exact absurd (Finset.mem_univ k) h
    have hgx_zero : gBot x = 0 := by
      unfold gBot
      have heq_nx : (fun i => (n : ℝ) * x i) = fun i => (c i).val + t i := by
        funext i; simp only [x]; field_simp [hn_real_pos.ne']
      rw [heq_nx, plBot_eq_bary hp gb c t (fun i => (ht_01 i).1.le) (fun i => (ht_01 i).2.le) π
        (fun i j hij => by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact (ht_strict i j hlt).le)]
      rw [← hlz]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [← hlam_eq k]; congr 1; exact congrArg g (hlift_vert c π k).symm
    have hx_eq : x = xStar := huniq_bot x xStar hx_mem hxStar_mem hgx_zero hxStar_zero
    -- Since `0 < t i < 1` and `t (π 0) > ... > t (π (p - 1))`, `c = cStar` and `π = πStar`!
    have hc_eq : c = cStar := funext fun i => by
      have hi : (c i).val + t i = (cStar i).val + tStar i := by
        have := congrFun hx_eq i; simp only [x] at this
        have hmul := congrArg ((n : ℝ) * ·) this
        field_simp [hn_real_pos.ne'] at hmul; simp [tStar, hmul]
      have ht1 := ht_01 i
      have hts0 : 0 ≤ tStar i := by linarith [hcS_lo i]
      have hts1 : tStar i ≤ 1 := by linarith [hcS_hi i]
      have h1 : (c i).val < (cStar i).val + 1 := by exact_mod_cast (show ((c i).val : ℝ) < (cStar i).val + 1 by linarith)
      have h2 : (cStar i).val < (c i).val + 1 := by exact_mod_cast (show ((cStar i).val : ℝ) < (c i).val + 1 by linarith)
      exact Fin.ext (by omega)
    have hπ_eq : π = πStar := by
      have ht_eq : ∀ i, t i = tStar i := fun i => by
        have := congrFun hx_eq i; simp only [x, hc_eq] at this
        have hmul := congrArg ((n : ℝ) * ·) this
        field_simp [hn_real_pos.ne'] at hmul; dsimp only [tStar]; linarith
      have hmono : ∀ i j : Fin p, i < j → (πStar.symm (π i)).val < (πStar.symm (π j)).val := by
        intro i j hij
        by_contra hge; push Not at hge
        have h1 := hπStar (πStar.symm (π j)) (πStar.symm (π i)) (Fin.mk_le_mk.mpr hge)
        simp only [Equiv.apply_symm_apply] at h1
        rw [← ht_eq, ← ht_eq] at h1
        exact not_lt_of_ge h1 (ht_strict i j hij)
      -- Strictly increasing map `Fin p → Fin p` must be the identity!
      have hid : ∀ i : Fin p, (πStar.symm (π i)).val = i.val := by
        have hle_id : ∀ (m : ℕ) (hm : m < p), m ≤ (πStar.symm (π ⟨m, hm⟩)).val := by
          intro m; induction m with
          | zero => intro _; exact Nat.zero_le _
          | succ m ih =>
            intro hm
            have h1 := hmono ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
            have h2 := ih (by omega); omega
        have hge_id : ∀ (d : ℕ) (i : Fin p), p - 1 - i.val = d → (πStar.symm (π i)).val ≤ i.val := by
          intro d; induction d with
          | zero => intro i hi; have h1 := (πStar.symm (π i)).isLt; have h2 := i.isLt; omega
          | succ d ih =>
            intro i hi
            have hlt : i.val + 1 < p := by omega
            have h1 := hmono i ⟨i.val + 1, hlt⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
            have h2 := ih ⟨i.val + 1, hlt⟩ (by dsimp only; omega)
            dsimp only at h2; omega
        intro i; exact le_antisymm (hge_id (p - 1 - i.val) i rfl) (hle_id i.val i.isLt)
      apply Equiv.ext; intro i
      exact πStar.symm.injective (by simp [Fin.ext (hid i)])
    have hpair_eq : (s, k) = qStar := Prod.ext (hs_eq.trans (by simp [qStar, hc_eq, hπ_eq])) hk_eq
    simpa [Set.mem_singleton_iff] using hpair_eq
  have hcard1 : bdryF.card = 1 := by
    have heq : bdryF = {qStar} := Finset.Subset.antisymm hbdry_sub (Finset.singleton_subset_iff.mpr hqStar_mem)
    rw [heq, Finset.card_singleton]
  rw [hcard1] at hbdry_even
  exact Nat.not_even_one hbdry_even

end DirichletHalfOrder
