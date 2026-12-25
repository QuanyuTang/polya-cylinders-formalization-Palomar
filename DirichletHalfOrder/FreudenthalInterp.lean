module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Basic
public import DirichletHalfOrder.ParityCont

/-!
# Globally continuous `G`-equivariant Freudenthal interpolation (`lem:grid`)

This module constructs the exact continuous, `G`-equivariant, piecewise-affine Freudenthal
interpolant on the box `[-R, R]^p × [0, 1]` using the canonical layer-cake barycentric weight:
```
  lowSym(u, m)  = 1                               if m = 0
                = max 0 (min 1 (u - (m - 1)))     if m > 0
                = max 0 (min 1 (-u - (-m - 1)))   if m < 0
  highSym(u, m) = min 1 |u|                       if m = 0
                = max 0 (min 1 (u - m))           if m > 0
                = max 0 (min 1 (-u - (-m)))       if m < 0
  freudWt(u, v) = max 0 (min_i lowSym(u_i, v_i) - max_i highSym(u_i, v_i)).
```
For every `u ∈ [-n, n]^p × [0, n]` and every `v ∈ ℤ^{p+1}`:
* `freudWt` is continuous in `u` and invariant under all spatial sign flips `u_i ↦ -u_i, v_i ↦ -v_i`.
* `freudWt u v > 0` only for vertices `v` of a single Freudenthal simplex containing `u`.
* `∑ v ∈ boxVerts p n, freudWt u v = 1` and `∑ v ∈ boxVerts p n, freudWt u v * v i = u i`.
* `freudWt (fun i => (v₀ i : ℝ)) v = if v = v₀ then 1 else 0`.
-/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace DirichletHalfOrder

/-- Symmetric lower bracket `lowSym(u, m) ∈ [0, 1]`. -/
def lowSym (u : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then 1
  else if 0 < m then max 0 (min 1 (u - ((m : ℝ) - 1)))
  else max 0 (min 1 (-u - ((-(m : ℝ)) - 1)))

/-- Symmetric upper bracket `highSym(u, m) ∈ [0, 1]`. -/
def highSym (u : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then min 1 |u|
  else if 0 < m then max 0 (min 1 (u - (m : ℝ)))
  else max 0 (min 1 (-u - (-(m : ℝ))))

theorem lowSym_neg (u : ℝ) (m : ℤ) : lowSym (-u) (-m) = lowSym u m := by
  unfold lowSym
  by_cases h0 : m = 0
  · subst h0; simp
  · by_cases hp : 0 < m
    · rw [ite_eq_right (show -m ≠ 0 by omega), ite_eq_right (show ¬(0 < -m) by omega),
        ite_eq_right h0, ite_eq_left hp]
      congr 2; push_cast; ring
    · rw [ite_eq_right (show -m ≠ 0 by omega), ite_eq_left (show 0 < -m by omega),
        ite_eq_right h0, ite_eq_right hp]
      congr 2; push_cast; ring

theorem highSym_neg (u : ℝ) (m : ℤ) : highSym (-u) (-m) = highSym u m := by
  unfold highSym
  by_cases h0 : m = 0
  · subst h0; simp [abs_neg]
  · by_cases hp : 0 < m
    · rw [ite_eq_right (show -m ≠ 0 by omega), ite_eq_right (show ¬(0 < -m) by omega),
        ite_eq_right h0, ite_eq_left hp]
      congr 2; push_cast; ring
    · rw [ite_eq_right (show -m ≠ 0 by omega), ite_eq_left (show 0 < -m by omega),
        ite_eq_right h0, ite_eq_right hp]
      congr 2; push_cast; ring

theorem lowSym_continuous (m : ℤ) : Continuous (fun u : ℝ => lowSym u m) := by
  unfold lowSym; split_ifs <;> fun_prop

theorem highSym_continuous (m : ℤ) : Continuous (fun u : ℝ => highSym u m) := by
  unfold highSym; split_ifs <;> fun_prop

theorem lowSym_mem_Icc (u : ℝ) (m : ℤ) : 0 ≤ lowSym u m ∧ lowSym u m ≤ 1 := by
  unfold lowSym; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem highSym_mem_Icc (u : ℝ) (m : ℤ) : 0 ≤ highSym u m ∧ highSym u m ≤ 1 := by
  unfold highSym; split_ifs
  · exact ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Clean `lowSym`/`highSym` for `u ≥ 0`:
for `m < 0` and `u ≥ 0`, `lowSym u m = 0` (since `-u ≤ 0 ≤ -m - 1`). -/
theorem lowSym_eq_zero_of_neg_of_nonneg {u : ℝ} (hu : 0 ≤ u) {m : ℤ} (hm : m < 0) :
    lowSym u m = 0 := by
  have h0 : m ≠ 0 := by omega
  have hnp : ¬(0 < m) := by omega
  have hm1 : (1 : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -m)
  simp only [lowSym, ite_eq_right h0, ite_eq_right hnp]
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- For `u ≥ 0` and `m ≥ 0`, `lowSym u m = 1` if `m = 0` else `max 0 (min 1 (u - (m - 1)))`,
and `highSym u m = max 0 (min 1 (u - m))`! -/
theorem highSym_of_nonneg {u : ℝ} (hu : 0 ≤ u) {m : ℤ} (hm : 0 ≤ m) :
    highSym u m = max 0 (min 1 (u - (m : ℝ))) := by
  unfold highSym
  by_cases h0 : m = 0
  · subst h0; simp only [ite_true, Int.cast_zero, sub_zero, abs_of_nonneg hu]
    exact (max_eq_right (le_min zero_le_one hu)).symm
  · have hp : 0 < m := by omega
    simp [h0, hp]

/-- For `c ∈ ℕ`, `t ∈ [0, 1]`, and `m : ℤ`:
`lowSym (c + t) m = 1` if `m ≤ c`, `t` if `m = c + 1`, `0` otherwise (when `m ≥ 0`). -/
theorem lowSym_cube {c : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℤ) :
    lowSym ((c : ℝ) + t) m =
      if m < 0 then 0
      else if m ≤ (c : ℤ) then 1
      else if m = (c : ℤ) + 1 then t
      else 0 := by
  have hu : 0 ≤ (c : ℝ) + t := by positivity
  by_cases hm_neg : m < 0
  · simp [hm_neg, lowSym_eq_zero_of_neg_of_nonneg hu hm_neg]
  · simp only [ite_eq_right hm_neg]
    by_cases hm0 : m = 0
    · subst hm0; simp [lowSym]
    · have hmp : 0 < m := by omega
      simp only [lowSym, ite_eq_right hm0, ite_eq_left hmp]
      by_cases hle : m ≤ (c : ℤ)
      · rw [ite_eq_left hle]
        have hm' : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
        exact (max_eq_right (by linarith [min_eq_left (by linarith : (1 : ℝ) ≤ (c : ℝ) + t - ((m : ℝ) - 1))])).trans
          (min_eq_left (by linarith))
      · rw [ite_eq_right hle]
        by_cases heq : m = (c : ℤ) + 1
        · rw [ite_eq_left heq, heq]; push_cast
          rw [show (c : ℝ) + t - ((c : ℝ) + 1 - 1) = t by ring, min_eq_right ht1, max_eq_right ht0]
        · rw [ite_eq_right heq]
          have hm' : (c : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : (c : ℤ) + 2 ≤ m)
          exact max_eq_left (min_le_of_right_le (by linarith))

theorem highSym_cube {c : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℤ) :
    highSym ((c : ℝ) + t) m =
      if m < 0 then 0
      else if m < (c : ℤ) then 1
      else if m = (c : ℤ) then t
      else 0 := by
  have hu : 0 ≤ (c : ℝ) + t := by positivity
  by_cases hm_neg : m < 0
  · rw [ite_eq_left hm_neg]
    have h0 : m ≠ 0 := by omega
    have hnp : ¬(0 < m) := by omega
    simp only [highSym, ite_eq_right h0, ite_eq_right hnp]
    have hm1 : (1 : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -m)
    exact max_eq_left (min_le_of_right_le (by linarith))
  · rw [ite_eq_right hm_neg, highSym_of_nonneg hu (by omega)]
    by_cases hlt : m < (c : ℤ)
    · rw [ite_eq_left hlt]
      have hm' : (m : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ (c : ℤ))
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · rw [ite_eq_right hlt]
      by_cases heq : m = (c : ℤ)
      · rw [ite_eq_left heq, heq]; push_cast
        rw [show (c : ℝ) + t - (c : ℝ) = t by ring, min_eq_right ht1, max_eq_right ht0]
      · rw [ite_eq_right heq]
        have hm' : (c : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : (c : ℤ) + 1 ≤ m)
        exact max_eq_left (min_le_of_right_le (by linarith))

/-- Finite lower/upper bracket across all `p + 1` coordinates. -/
noncomputable def freudLo {p : ℕ} (u : Fin (p + 1) → ℝ) (v : Fin (p + 1) → ℤ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => lowSym (u i) (v i)

noncomputable def freudHi {p : ℕ} (u : Fin (p + 1) → ℝ) (v : Fin (p + 1) → ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => highSym (u i) (v i)

/-- **Canonical `G`-equivariant continuous Freudenthal barycentric weight.** -/
noncomputable def freudWt {p : ℕ} (u : Fin (p + 1) → ℝ) (v : Fin (p + 1) → ℤ) : ℝ :=
  max 0 (freudLo u v - freudHi u v)

theorem freudWt_nonneg {p : ℕ} (u : Fin (p + 1) → ℝ) (v : Fin (p + 1) → ℤ) :
    0 ≤ freudWt u v := le_max_left _ _

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs (fun i => f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have h1 := hf i (Finset.mem_cons_self i t)
    have h2 := ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
    have heq : (fun a => (Finset.cons i t hi).inf' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => min (f i a) (t.inf' ht (fun j => f j a)) :=
      funext fun a => Finset.inf'_cons ht (fun j => f j a)
    rw [heq]; exact h1.min h2

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have h1 := hf i (Finset.mem_cons_self i t)
    have h2 := ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
    have heq : (fun a => (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => max (f i a) (t.sup' ht (fun j => f j a)) :=
      funext fun a => Finset.sup'_cons ht (fun j => f j a)
    rw [heq]; exact h1.max h2

theorem freudWt_continuous {p : ℕ} (v : Fin (p + 1) → ℤ) :
    Continuous (fun u : Fin (p + 1) → ℝ => freudWt u v) := by
  have hlo : Continuous (fun u : Fin (p + 1) → ℝ => freudLo u v) := by
    unfold freudLo
    exact continuous_finset_inf' (α := Fin (p + 1) → ℝ) Finset.univ_nonempty
      (f := fun i (u : Fin (p + 1) → ℝ) => lowSym (u i) (v i)) fun i _ =>
      (lowSym_continuous (v i)).comp (continuous_apply i)
  have hhi : Continuous (fun u : Fin (p + 1) → ℝ => freudHi u v) := by
    unfold freudHi
    exact continuous_finset_sup' (α := Fin (p + 1) → ℝ) Finset.univ_nonempty
      (f := fun i (u : Fin (p + 1) → ℝ) => highSym (u i) (v i)) fun i _ =>
      (highSym_continuous (v i)).comp (continuous_apply i)
  unfold freudWt
  exact continuous_const.max (hlo.sub hhi)

/-- Exact `G`-equivariance: reflecting any subset of coordinates preserves `freudWt`! -/
theorem freudWt_reflect {p : ℕ} (ε : Fin p → Bool) (u : Fin (p + 1) → ℝ) (v : Fin (p + 1) → ℤ) :
    freudWt (fun i => if h : i.val < p then if ε ⟨i.val, h⟩ then u i else -u i else u i)
            (reflectGrid ε v) =
    freudWt u v := by
  unfold freudWt freudLo freudHi
  have hlo : ∀ i : Fin (p + 1),
      lowSym (if h : i.val < p then if ε ⟨i.val, h⟩ then u i else -u i else u i) (reflectGrid ε v i) =
      lowSym (u i) (v i) := fun i => by
    unfold reflectGrid
    split_ifs with h hε
    · rfl
    · exact lowSym_neg (u i) (v i)
    · rfl
  have hhi : ∀ i : Fin (p + 1),
      highSym (if h : i.val < p then if ε ⟨i.val, h⟩ then u i else -u i else u i) (reflectGrid ε v i) =
      highSym (u i) (v i) := fun i => by
    unfold reflectGrid
    split_ifs with h hε
    · rfl
    · exact highSym_neg (u i) (v i)
    · rfl
  simp_rw [hlo, hhi]

/-- Exact vertex interpolation: `freudWt (fun i => (v₀ i : ℝ)) v = if v = v₀ then 1 else 0`. -/
theorem freudWt_grid {p : ℕ} (v₀ v : Fin (p + 1) → ℤ) :
    freudWt (fun i => (v₀ i : ℝ)) v = if v = v₀ then 1 else 0 := by
  by_cases heq : v = v₀
  · subst heq; rw [ite_eq_left rfl]
    have hlo1 : ∀ i : Fin (p + 1), lowSym (v i : ℝ) (v i) = 1 := fun i => by
      unfold lowSym
      by_cases h0 : v i = 0
      · simp [h0]
      · by_cases hp : 0 < v i
        · simp [h0, hp]
        · simp [h0, hp]
    have hhi0 : ∀ i : Fin (p + 1), highSym (v i : ℝ) (v i) = 0 := fun i => by
      unfold highSym
      by_cases h0 : v i = 0
      · simp [h0]
      · by_cases hp : 0 < v i
        · simp [h0, hp]
        · simp [h0, hp]
    unfold freudWt freudLo freudHi
    simp_rw [hlo1, hhi0]; simp
  · rw [ite_eq_right heq]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ v₀ i := by
      by_contra h; push Not at h; exact heq (funext h)
    have hle : lowSym (v₀ i : ℝ) (v i) ≤ highSym (v₀ i : ℝ) (v i) ∨
        lowSym (v₀ i : ℝ) (v i) = 0 ∨ highSym (v₀ i : ℝ) (v i) = 1 := by
      by_cases hnn : 0 ≤ v₀ i
      · let c : ℕ := (v₀ i).toNat
        have hc_int : (c : ℤ) = v₀ i := Int.toNat_of_nonneg hnn
        have hc : (v₀ i : ℝ) = (c : ℝ) + 0 := by
          rw [add_zero, ← hc_int]; norm_cast
        rw [hc, lowSym_cube le_rfl zero_le_one, highSym_cube le_rfl zero_le_one]
        have hne : v i ≠ (c : ℤ) := by rwa [hc_int]
        split_ifs <;> first | exact Or.inl le_rfl | exact Or.inr (Or.inl rfl) | omega
      · have hneg : 0 ≤ -v₀ i := by omega
        let c : ℕ := (-v₀ i).toNat
        have hc_int : (c : ℤ) = -v₀ i := Int.toNat_of_nonneg hneg
        have hc : -(v₀ i : ℝ) = (c : ℝ) + 0 := by
          rw [add_zero]; exact_mod_cast hc_int.symm
        rw [← lowSym_neg (v₀ i : ℝ) (v i), ← highSym_neg (v₀ i : ℝ) (v i),
          hc, lowSym_cube le_rfl zero_le_one, highSym_cube le_rfl zero_le_one]
        have hne : -v i ≠ (c : ℤ) := by omega
        split_ifs <;> first | exact Or.inl le_rfl | exact Or.inr (Or.inl rfl) | omega
    unfold freudWt
    refine max_eq_left ?_
    have hlo_le : freudLo (fun i => (v₀ i : ℝ)) v ≤ lowSym (v₀ i : ℝ) (v i) :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hhi_ge : highSym (v₀ i : ℝ) (v i) ≤ freudHi (fun i => (v₀ i : ℝ)) v :=
      Finset.le_sup' (fun j => highSym (v₀ j : ℝ) (v j)) (Finset.mem_univ i)
    have hhi_nn : 0 ≤ freudHi (fun i => (v₀ i : ℝ)) v :=
      (highSym_mem_Icc _ _).1.trans hhi_ge
    have hlo_le1 : freudLo (fun i => (v₀ i : ℝ)) v ≤ 1 :=
      hlo_le.trans (lowSym_mem_Icc _ _).2
    rcases hle with h | h | h <;> linarith

/-- Finite set of all grid vertices `[-n, n]^p × [0, n]`. -/
def boxVerts (p n : ℕ) : Finset (Fin (p + 1) → ℤ) :=
  Fintype.piFinset fun i : Fin (p + 1) =>
    if i.val < p then Finset.Icc (-(n : ℤ)) (n : ℤ) else Finset.Icc 0 (n : ℤ)

theorem mem_boxVerts_iff {p n : ℕ} (v : Fin (p + 1) → ℤ) :
    v ∈ boxVerts p n ↔
      ∀ i : Fin (p + 1),
        if i.val < p then -(n : ℤ) ≤ v i ∧ v i ≤ n else 0 ≤ v i ∧ v i ≤ n := by
  simp only [boxVerts, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  split_ifs <;> simp

/-- **Exact sum on a positive cube `[c, c + 1]^{p+1}`:**
for any `c : Fin (p + 1) → ℕ` and any `t : Fin (p + 1) → ℝ` with `t i ∈ [0, 1]`,
for any descending permutation `π` (`t (π 0) ≥ ... ≥ t (π p)`),
`freudWt (c + t)` is supported on the vertices of the Freudenthal simplex `(c, π)`
with exact telescoping weights `1 - t(π 0), t(π 0) - t(π 1), ..., t(π p)`! -/
theorem freudWt_pos_cube_eq_simplex {p : ℕ} (c : Fin (p + 1) → ℕ) (t : Fin (p + 1) → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (π : Equiv.Perm (Fin (p + 1)))
    (hsort : ∀ i j : Fin (p + 1), i ≤ j → t (π j) ≤ t (π i))
    (k : Fin (p + 2)) :
    let v : Fin (p + 1) → ℤ := fun i => (c i : ℤ) + if (π.symm i).val < k.val then 1 else 0
    freudWt (fun i => (c i : ℝ) + t i) v =
      (if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
      (if h1 : k.val = p + 1 then 0 else t (π ⟨k.val, by omega⟩)) := by
  intro v
  have hlo_i : ∀ i : Fin (p + 1),
      lowSym ((c i : ℝ) + t i) (v i) = if (π.symm i).val < k.val then t i else 1 := fun i => by
    rw [lowSym_cube (ht0 i) (ht1 i)]
    by_cases hlt : (π.symm i).val < k.val
    · simp [v, hlt, show ¬((c i : ℤ) + 1 < 0) by omega, show ¬((c i : ℤ) + 1 ≤ (c i : ℤ)) by omega]
    · simp [v, hlt, show ¬((c i : ℤ) < 0) by omega]
  have hhi_i : ∀ i : Fin (p + 1),
      highSym ((c i : ℝ) + t i) (v i) = if (π.symm i).val < k.val then 0 else t i := fun i => by
    rw [highSym_cube (ht0 i) (ht1 i)]
    by_cases hlt : (π.symm i).val < k.val
    · simp [v, hlt, show ¬((c i : ℤ) + 1 < 0) by omega,
        show ¬((c i : ℤ) + 1 < (c i : ℤ)) by omega, show (c i : ℤ) + 1 ≠ (c i : ℤ) by omega]
    · simp [v, hlt, show ¬((c i : ℤ) < 0) by omega]
  have hlo_eq : freudLo (fun i => (c i : ℝ) + t i) v =
      if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩) := by
    unfold freudLo; simp_rw [hlo_i]
    split_ifs with h0
    · apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (p + 1)))).trans_eq (by simp [h0])
      · exact Finset.le_inf' _ _ fun i _ => by simp [h0]
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (π ⟨k.val - 1, by omega⟩))).trans_eq ?_
        simp [show k.val - 1 < k.val by omega]
      · refine Finset.le_inf' _ _ fun i _ => ?_
        split_ifs with hlt
        · have hle : (⟨(π.symm i).val, (π.symm i).isLt⟩ : Fin (p + 1)) ≤
              ⟨k.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
          have h := hsort _ _ hle
          have hpi : π ⟨(π.symm i).val, (π.symm i).isLt⟩ = i := by simp
          rwa [hpi] at h
        · exact ht1 _
  have hhi_eq : freudHi (fun i => (c i : ℝ) + t i) v =
      if h1 : k.val = p + 1 then 0 else t (π ⟨k.val, by omega⟩) := by
    unfold freudHi; simp_rw [hhi_i]
    split_ifs with h1
    · apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ => by simp [show (π.symm i).val < k.val by omega]
      · exact (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (p + 1)))).trans_eq' (by simp [show (π.symm 0).val < k.val by omega])
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        split_ifs with hlt
        · exact ht0 _
        · have hle : (⟨k.val, by omega⟩ : Fin (p + 1)) ≤
              ⟨(π.symm i).val, (π.symm i).isLt⟩ := Fin.mk_le_mk.mpr (by omega)
          have h := hsort _ _ hle
          have hpi : π ⟨(π.symm i).val, (π.symm i).isLt⟩ = i := by simp
          rwa [hpi] at h
      · refine (Finset.le_sup' (fun i => if (π.symm i).val < k.val then 0 else t i)
          (Finset.mem_univ (π ⟨k.val, by omega⟩))).trans_eq' ?_
        simp
  have hge0 : 0 ≤ (if h0 : k.val = 0 then 1 else t (π ⟨k.val - 1, by omega⟩)) -
      (if h1 : k.val = p + 1 then 0 else t (π ⟨k.val, by omega⟩)) := by
    split_ifs with h0 h1
    · norm_num
    · linarith [ht1 (π ⟨k.val, by omega⟩)]
    · linarith [ht0 (π ⟨k.val - 1, by omega⟩)]
    · have hle : (⟨k.val - 1, by omega⟩ : Fin (p + 1)) ≤ ⟨k.val, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      have := hsort _ _ hle
      linarith
  unfold freudWt; rw [hlo_eq, hhi_eq, max_eq_right hge0]

/-- On a positive cube `[c, c + 1]^{p+1}`, `freudWt (c + t) v = 0` for every vertex `v` NOT
among the `p + 2` vertices of any descending-order simplex `(c, π)`. -/
theorem freudWt_pos_cube_eq_zero_of_not_mem {p : ℕ} (c : Fin (p + 1) → ℕ) (t : Fin (p + 1) → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (π : Equiv.Perm (Fin (p + 1)))
    (hsort : ∀ i j : Fin (p + 1), i ≤ j → t (π j) ≤ t (π i))
    (v : Fin (p + 1) → ℤ)
    (hnot : ∀ k : Fin (p + 2),
      v ≠ fun i => (c i : ℤ) + if (π.symm i).val < k.val then 1 else 0) :
    freudWt (fun i => (c i : ℝ) + t i) v = 0 := by
  -- Either some coord is outside `{c i, c i + 1}` (giving `lo ≤ hi`), or `v` is not an upper set
  -- of `t` (giving `i, j` with `v i = c i + 1`, `v j = c j`, `t i ≤ t j`, so `lo ≤ t i ≤ t j ≤ hi`)!
  unfold freudWt
  refine max_eq_left ?_
  by_cases hbox : ∀ i : Fin (p + 1), v i = (c i : ℤ) ∨ v i = (c i : ℤ) + 1
  · -- Define `S = {i | v i = c i + 1}`. If `S` is not an upper set of `t`, done!
    by_cases hup : ∀ i j : Fin (p + 1), v i = (c i : ℤ) + 1 → v j = (c j : ℤ) → t i ≤ t j → False
    · -- Then every `i ∈ S` has strictly greater `t` than every `j ∉ S`, so sorting `S` yields `k`!
      exfalso
      let S : Finset (Fin (p + 1)) := Finset.univ.filter fun i => v i = (c i : ℤ) + 1
      let k : Fin (p + 2) := ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
      refine hnot k (funext fun i => ?_)
      have hcard_iff : ∀ j : Fin (p + 1), (π.symm j).val < S.card ↔ j ∈ S := fun j => by
        constructor
        · intro hlt
          by_contra hnotS
          have hsub : S ⊆ Finset.univ.filter fun r => (π.symm r).val < (π.symm j).val := by
            intro r hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge; push Not at hge
            have htj := hsort (π.symm j) (π.symm r) (by show _ ≤ _; exact hge)
            simp only [Equiv.apply_symm_apply] at htj
            have hvj : v j = (c j : ℤ) :=
              (hbox j).resolve_right (by simpa [S] using hnotS)
            exact hup r j (Finset.mem_filter.mp hr).2 hvj htj
          have hc1 := Finset.card_le_card hsub
          have hc2 : (Finset.univ.filter fun r : Fin (p + 1) => (π.symm r).val < (π.symm j).val).card =
              (π.symm j).val := by
            have heq : (Finset.univ.filter fun r : Fin (p + 1) => (π.symm r).val < (π.symm j).val).card =
                (Finset.range (π.symm j).val).card :=
              Finset.card_bij (fun r _ => (π.symm r).val)
                (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
                (fun _ _ _ _ h => π.symm.injective (Fin.ext h))
                (fun m hm => ⟨π ⟨m, lt_trans (Finset.mem_range.mp hm) (π.symm j).isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hm]⟩,
                  by simp⟩)
            rw [heq, Finset.card_range]
          omega
        · intro hjS
          by_contra hge; push Not at hge
          have hsub : (Finset.univ.filter fun r : Fin (p + 1) => (π.symm r).val < (π.symm j).val) ⊆ S := by
            intro r hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hvr
            have hvr0 : v r = (c r : ℤ) := (hbox r).resolve_right hvr
            have htj := hsort (π.symm r) (π.symm j) (by show _ ≤ _; exact (Finset.mem_filter.mp hr).2.le)
            simp only [Equiv.apply_symm_apply] at htj
            exact hup j r (Finset.mem_filter.mp hjS).2 hvr0 htj
          have hmem_not : j ∉ Finset.univ.filter fun r : Fin (p + 1) => (π.symm r).val < (π.symm j).val := by
            simp
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq => hmem_not (heq ▸ hjS)⟩)
          have hc2 : (Finset.univ.filter fun r : Fin (p + 1) => (π.symm r).val < (π.symm j).val).card =
              (π.symm j).val := by
            have heq : (Finset.univ.filter fun r : Fin (p + 1) => (π.symm r).val < (π.symm j).val).card =
                (Finset.range (π.symm j).val).card :=
              Finset.card_bij (fun r _ => (π.symm r).val)
                (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
                (fun _ _ _ _ h => π.symm.injective (Fin.ext h))
                (fun m hm => ⟨π ⟨m, lt_trans (Finset.mem_range.mp hm) (π.symm j).isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hm]⟩,
                  by simp⟩)
            rw [heq, Finset.card_range]
          omega
      by_cases hiS : i ∈ S
      · rw [ite_eq_left (by simpa [k] using (hcard_iff i).mpr hiS)]
        exact (Finset.mem_filter.mp hiS).2
      · rw [ite_eq_right (show ¬((π.symm i).val < k.val) from fun h => hiS ((hcard_iff i).mp h)),
          add_zero]
        exact (hbox i).resolve_right (by simpa [S] using hiS)
    · push Not at hup
      obtain ⟨i, j, hvi, hvj, hle⟩ := hup
      have hlo : freudLo (fun r => (c r : ℝ) + t r) v ≤ t i := by
        refine (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq ?_
        rw [hvi, lowSym_cube (ht0 i) (ht1 i)]
        simp [show ¬((c i : ℤ) + 1 < 0) by omega, show ¬((c i : ℤ) + 1 ≤ (c i : ℤ)) by omega]
      have hhi : t j ≤ freudHi (fun r => (c r : ℝ) + t r) v := by
        refine (Finset.le_sup' (fun r => highSym ((c r : ℝ) + t r) (v r)) (Finset.mem_univ j)).trans_eq' ?_
        rw [hvj, highSym_cube (ht0 j) (ht1 j)]
        simp [show ¬((c j : ℤ) < 0) by omega]
      linarith
  · push Not at hbox
    obtain ⟨i, hne0, hne1⟩ := hbox
    have hlo_le : freudLo (fun r => (c r : ℝ) + t r) v ≤ lowSym ((c i : ℝ) + t i) (v i) :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hhi_ge : highSym ((c i : ℝ) + t i) (v i) ≤ freudHi (fun r => (c r : ℝ) + t r) v :=
      Finset.le_sup' (fun r => highSym ((c r : ℝ) + t r) (v r)) (Finset.mem_univ i)
    have hlo1 : freudLo (fun r => (c r : ℝ) + t r) v ≤ 1 := hlo_le.trans (lowSym_mem_Icc _ _).2
    have hhi0 : 0 ≤ freudHi (fun r => (c r : ℝ) + t r) v := (highSym_mem_Icc _ _).1.trans hhi_ge
    by_cases hneg : v i < 0
    · have := lowSym_cube (c := c i) (ht0 i) (ht1 i) (v i)
      simp only [ite_eq_left hneg] at this; linarith
    · by_cases hlt : v i < (c i : ℤ)
      · have := highSym_cube (c := c i) (ht0 i) (ht1 i) (v i)
        simp only [ite_eq_right hneg, ite_eq_left hlt] at this; linarith
      · have hgt : (c i : ℤ) + 1 < v i := by omega
        have := lowSym_cube (c := c i) (ht0 i) (ht1 i) (v i)
        simp only [ite_eq_right hneg, ite_eq_right (by omega : ¬(v i ≤ (c i : ℤ))),
          ite_eq_right (by omega : v i ≠ (c i : ℤ) + 1)] at this
        linarith

/-- **Global continuous `G`-equivariant Freudenthal interpolant** on `[-R, R]^p × [0, 1]`. -/
noncomputable def freudInterp {p n : ℕ} (R : ℝ)
    (g : (Fin (p + 1) → ℤ) → (Fin p → ℝ)) (x : Fin (p + 1) → ℝ) : Fin p → ℝ :=
  ∑ v ∈ boxVerts p n,
    freudWt (fun i => if i.val < p then x i * (n : ℝ) / R else x i * (n : ℝ)) v • g v

theorem freudInterp_continuous {p n : ℕ} (R : ℝ) (g : (Fin (p + 1) → ℤ) → (Fin p → ℝ)) :
    Continuous (freudInterp (n := n) R g) := by
  unfold freudInterp
  classical
  have hcont_sum : ∀ s : Finset (Fin (p + 1) → ℤ),
      Continuous (fun x : Fin (p + 1) → ℝ =>
        ∑ v ∈ s, freudWt (fun i => if i.val < p then x i * (n : ℝ) / R else x i * (n : ℝ)) v • g v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hterm : Continuous (fun x : Fin (p + 1) → ℝ =>
          freudWt (fun i => if i.val < p then x i * (n : ℝ) / R else x i * (n : ℝ)) a • g a) :=
        ((freudWt_continuous a).comp (continuous_pi fun i => by split_ifs <;> fun_prop)).smul
          continuous_const
      exact hterm.add ih
  exact hcont_sum (boxVerts p n)

theorem freudInterp_equiv {p n : ℕ} (R : ℝ)
    (g : (Fin (p + 1) → ℤ) → (Fin p → ℝ))
    (act : (Fin p → Bool) → (Fin p → ℝ) → (Fin p → ℝ))
    (hact_lin : ∀ ε, ∀ (c : ℝ) y, act ε (c • y) = c • act ε y)
    (hact_add : ∀ ε, ∀ y₁ y₂, act ε (y₁ + y₂) = act ε y₁ + act ε y₂)
    (hg_eq : ∀ ε v, g (reflectGrid ε v) = act ε (g v))
    (ε : Fin p → Bool) (x : Fin (p + 1) → ℝ) :
    freudInterp (n := n) R g
      (fun i => if h : i.val < p then if ε ⟨i.val, h⟩ then x i else -x i else x i) =
    act ε (freudInterp (n := n) R g x) := by
  have hact_sum : ∀ (s : Finset (Fin (p + 1) → ℤ)) (f : (Fin (p + 1) → ℤ) → (Fin p → ℝ)),
      act ε (∑ v ∈ s, f v) = ∑ v ∈ s, act ε (f v) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : act ε 0 = 0 := by simpa using hact_lin ε 0 0
      simp [h0]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [hact_add, ih]
  unfold freudInterp
  rw [hact_sum]
  have hmem_refl : ∀ v ∈ boxVerts p n, reflectGrid ε v ∈ boxVerts p n := fun v hv => by
    rw [mem_boxVerts_iff] at hv ⊢; intro i
    have hi := hv i; unfold reflectGrid
    split_ifs at hi ⊢ <;> omega
  have hbij : ∑ v ∈ boxVerts p n,
      freudWt (fun i => if i.val < p then
        (if h : i.val < p then if ε ⟨i.val, h⟩ then x i else -x i else x i) * (n : ℝ) / R
        else (if h : i.val < p then if ε ⟨i.val, h⟩ then x i else -x i else x i) * (n : ℝ)) v • g v =
      ∑ v ∈ boxVerts p n,
        freudWt (fun i => if i.val < p then
          (if h : i.val < p then if ε ⟨i.val, h⟩ then x i else -x i else x i) * (n : ℝ) / R
          else (if h : i.val < p then if ε ⟨i.val, h⟩ then x i else -x i else x i) * (n : ℝ))
          (reflectGrid ε v) • g (reflectGrid ε v) := by
    refine (Finset.sum_bij (fun v _ => reflectGrid ε v) hmem_refl ?_ ?_ (fun _ _ => rfl)).symm
    · intro a _ b _ h; ext i
      have hi := congrFun h i; unfold reflectGrid at hi
      split_ifs at hi <;> omega
    · intro v hv; refine ⟨reflectGrid ε v, hmem_refl v hv, ?_⟩
      ext i; unfold reflectGrid; split_ifs <;> omega
  rw [hbij]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hu_eq : (fun i : Fin (p + 1) =>
      if i.val < p then
        (if h : i.val < p then if ε ⟨i.val, h⟩ then x i else -x i else x i) * (n : ℝ) / R
      else (if h : i.val < p then if ε ⟨i.val, h⟩ then x i else -x i else x i) * (n : ℝ)) =
      fun i => if h : i.val < p then
        if ε ⟨i.val, h⟩ then (if i.val < p then x i * (n : ℝ) / R else x i * (n : ℝ))
        else -(if i.val < p then x i * (n : ℝ) / R else x i * (n : ℝ))
        else (if i.val < p then x i * (n : ℝ) / R else x i * (n : ℝ)) := by
    ext i; split_ifs <;> ring
  rw [hu_eq, freudWt_reflect, hg_eq, hact_lin]

end DirichletHalfOrder