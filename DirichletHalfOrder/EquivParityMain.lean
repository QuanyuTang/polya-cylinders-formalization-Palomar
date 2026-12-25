module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import DirichletHalfOrder.EquivParity

/-!
# Equivariant genericity and mod-2 continuation (`lem:zero`)

This module finishes the proof of `equivariant_zero_exists` (`lem:zero`, Section 9)
on top of `EquivParity.lean`:
* `isRealPoly_det_signed`: determinant of sign-twisted vertex columns is a nonzero polynomial.
* `exists_equiv_generic_labeling`: `𝒢`-equivariant generic perturbation of vertex values on
  free vertices (`V_free`).
* `canonVert`, `signOfVert`: canonical representative of each `𝒢`-orbit on `V_free` and the
  free-action cocycle.
* `row_nonzero_of_unit_cube`: distinct vertices of a single Freudenthal unit-cube simplex
  that all have nonzero rows lie in distinct `𝒢`-orbits!
* `banach_unique_zero_ball`: existence and uniqueness of a zero in a closed ball for any
  continuous map whose deviation from an invertible linear map is `(1/2)`-Lipschitz.
-/

@[expose] public section

open Set Filter
open scoped Matrix BigOperators Topology

namespace DirichletHalfOrder

/-! ### 1. Free `𝒢`-action on row-nonzero grid vertices -/

/-- A grid vertex `v : Fin (lowDim N + 1) → ℤ` has all matrix rows nonzero. -/
def AllRowsNonzero {N : ℕ} (v : Fin (lowDim N + 1) → ℤ) : Prop :=
  ∀ i : Fin N, ∃ j : Fin N, ∃ h : j ≤ i,
    v ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
      Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0

noncomputable instance {N : ℕ} (v : Fin (lowDim N + 1) → ℤ) : Decidable (AllRowsNonzero v) := by
  classical infer_instance

/-- The sign-flip of row `i` in `v`: `true` iff the first nonzero entry of row `i` is `> 0`
(or row `i` is zero). -/
noncomputable def signOfVert {N : ℕ} (v : Fin (lowDim N + 1) → ℤ) (i : Fin N) : Bool :=
  let cols : Finset (Fin N) := Finset.univ.filter fun j =>
    ∃ h : j ≤ i, v ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
      Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0
  if hne : cols.Nonempty then
    let j0 := cols.min' hne
    have hj0 : j0 ≤ i := (Finset.mem_filter.mp (Finset.min'_mem cols hne)).2.1
    decide (0 < v ⟨((lowIdxEquiv N).symm ⟨(i, j0), hj0⟩).val,
      Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j0), hj0⟩).isLt⟩)
  else true

/-- Canonical orbit representative of `v` under `𝒢 = {±1}^N`. -/
noncomputable def canonVert {N : ℕ} (v : Fin (lowDim N + 1) → ℤ) :
    Fin (lowDim N + 1) → ℤ :=
  reflectGrid (signCoord (signOfVert v)) v

theorem reflectGrid_signCoord_mul {N : ℕ} (s t : Fin N → Bool) (v : Fin (lowDim N + 1) → ℤ) :
    reflectGrid (signCoord s) (reflectGrid (signCoord t) v) =
      reflectGrid (signCoord (fun i => s i == t i)) v := by
  ext α; unfold reflectGrid signCoord
  by_cases hα : α.val < lowDim N
  · simp only [dite_eq_left hα]
    change (if s (lowRow ⟨α.val, hα⟩) = true
      then if t (lowRow ⟨α.val, hα⟩) = true then v α else -v α
      else -if t (lowRow ⟨α.val, hα⟩) = true then v α else -v α) =
      if (s (lowRow ⟨α.val, hα⟩) == t (lowRow ⟨α.val, hα⟩)) = true then v α else -v α
    cases s (lowRow ⟨α.val, hα⟩) <;> cases t (lowRow ⟨α.val, hα⟩) <;> simp
  · simp only [dite_eq_right hα]

theorem signOfVert_reflectGrid {N : ℕ} (s : Fin N → Bool)
    {v : Fin (lowDim N + 1) → ℤ} (hv : AllRowsNonzero v) :
    signOfVert (reflectGrid (signCoord s) v) = fun i => s i == signOfVert v i := by
  ext i
  have hcol_eq :
      (Finset.univ.filter fun j : Fin N =>
        ∃ h : j ≤ i, reflectGrid (signCoord s) v
          ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
            Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0) =
      (Finset.univ.filter fun j : Fin N =>
        ∃ h : j ≤ i, v
          ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
            Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨h, hne⟩ <;> refine ⟨h, ?_⟩
    · unfold reflectGrid signCoord at hne
      simp only [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt] at hne
      cases hs : s (lowRow ((lowIdxEquiv N).symm ⟨(i, j), h⟩))
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hne; simpa using hne
      · simp only [hs, ↓reduceIte] at hne; exact hne
    · unfold reflectGrid signCoord
      simp only [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt]
      cases hs : s (lowRow ((lowIdxEquiv N).symm ⟨(i, j), h⟩))
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact neg_ne_zero.mpr hne
      · simp only [↓reduceIte]; exact hne
  have hne : (Finset.univ.filter fun j : Fin N =>
      ∃ h : j ≤ i, v
        ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).Nonempty := by
    obtain ⟨j, hj, hjne⟩ := hv i
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hjne⟩⟩
  have hne' := hcol_eq.symm ▸ hne
  unfold signOfVert
  dsimp only
  rw [dite_eq_left hne', dite_eq_left hne]
  have hmin : (Finset.univ.filter fun j : Fin N =>
      ∃ h : j ≤ i, reflectGrid (signCoord s) v
        ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).min' hne' =
      (Finset.univ.filter fun j : Fin N =>
      ∃ h : j ≤ i, v
        ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).min' hne := by
    congr 1
  set j0 := (Finset.univ.filter fun j : Fin N =>
      ∃ h : j ≤ i, v
        ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).min' hne
  have hj0_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  obtain ⟨hj0_le, hj0_ne⟩ := hj0_mem.2
  have hrow : lowRow ((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩) = i := by
    unfold lowRow; simp
  have href : reflectGrid (signCoord s) v
      ⟨((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).val,
        Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).isLt⟩ =
      if s i then v ⟨((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).val,
        Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).isLt⟩
      else -v ⟨((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).val,
        Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).isLt⟩ := by
    unfold reflectGrid signCoord
    simp only [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).isLt, Fin.eta, hrow]
  have hval_eq :
      v ⟨((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).val,
        Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).isLt⟩ =
      v ⟨((lowIdxEquiv N).symm ⟨(i, (Finset.univ.filter fun j : Fin N =>
        ∃ h : j ≤ i, v ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).min' hne),
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1⟩).val,
        Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, _), _⟩).isLt⟩ := rfl
  simp only [hmin, href]
  cases hsi : s i
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_beq]
    set z : ℤ := v ⟨((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).val,
      Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j0), hj0_le⟩).isLt⟩
    have hz_ne : z ≠ 0 := hj0_ne
    have hgoal_eq : decide (0 < v ⟨((lowIdxEquiv N).symm ⟨(i, (Finset.univ.filter fun x : Fin N =>
        ∃ h : x ≤ i, ¬v ⟨((lowIdxEquiv N).symm ⟨(i, x), h⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, x), h⟩).isLt⟩ = 0).min' hne),
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1⟩).val,
        Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, (Finset.univ.filter fun x : Fin N =>
        ∃ h : x ≤ i, ¬v ⟨((lowIdxEquiv N).symm ⟨(i, x), h⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, x), h⟩).isLt⟩ = 0).min' hne),
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1⟩).isLt⟩) = decide (0 < z) := rfl
    by_cases hpos : 0 < z
    · simp only [show ¬(0 < -z) by omega, decide_false]
      rw [hgoal_eq, decide_eq_true hpos]; rfl
    · simp only [show 0 < -z by omega, decide_true]
      rw [hgoal_eq, decide_eq_false hpos]; rfl
  · simp only [↓reduceIte, Bool.true_beq]
    rfl

theorem canonVert_reflectGrid {N : ℕ} (s : Fin N → Bool)
    {v : Fin (lowDim N + 1) → ℤ} (hv : AllRowsNonzero v) :
    canonVert (reflectGrid (signCoord s) v) = canonVert v := by
  unfold canonVert
  rw [signOfVert_reflectGrid s hv, reflectGrid_signCoord_mul]
  have h1 := reflectGrid_signCoord_mul (signOfVert v) (fun _ => true) v
  rw [show (fun i => (s i == signOfVert v i) == s i) = signOfVert v from
    funext fun i => by cases s i <;> cases signOfVert v i <;> rfl]

theorem allRowsNonzero_reflectGrid {N : ℕ} (s : Fin N → Bool)
    {v : Fin (lowDim N + 1) → ℤ} (hv : AllRowsNonzero v) :
    AllRowsNonzero (reflectGrid (signCoord s) v) := fun i => by
  obtain ⟨j, hj, hne⟩ := hv i
  refine ⟨j, hj, ?_⟩
  unfold reflectGrid signCoord
  simp only [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j), hj⟩).isLt]
  cases s (lowRow ((lowIdxEquiv N).symm ⟨(i, j), hj⟩)) <;> simp [hne]

/-- **Key separation lemma:** two distinct vertices of a single unit-cube simplex that both
have all rows nonzero must lie in DISTINCT `𝒢`-orbits! -/
theorem simplex_verts_distinct_orbits {N n : ℕ} (q : OrthSimplex (lowDim N) n)
    (hfree : ∀ k : Fin (lowDim N + 2), AllRowsNonzero (orthVert q k))
    {k₁ k₂ : Fin (lowDim N + 2)}
    (heq : canonVert (orthVert q k₁) = canonVert (orthVert q k₂)) :
    k₁ = k₂ := by
  set s1 := signOfVert (orthVert q k₁)
  set s2 := signOfVert (orthVert q k₂)
  have hrel : orthVert q k₂ =
      reflectGrid (signCoord (fun i => s1 i == s2 i)) (orthVert q k₁) := by
    have h := congrArg (reflectGrid (signCoord s2)) heq
    change reflectGrid (signCoord s2) (reflectGrid (signCoord s1) (orthVert q k₁)) =
      reflectGrid (signCoord s2) (reflectGrid (signCoord s2) (orthVert q k₂)) at h
    rw [reflectGrid_signCoord_mul, reflectGrid_signCoord_mul] at h
    have hid : (fun i => s2 i == s2 i) = fun _ => true := funext fun i => by cases s2 i <;> rfl
    rw [hid] at h
    have htr : ∀ w : Fin (lowDim N + 1) → ℤ, reflectGrid (signCoord (fun _ => true)) w = w :=
      fun w => by ext α; unfold reflectGrid signCoord; by_cases hα : α.val < lowDim N <;> simp [hα]
    rw [htr] at h
    have hcomm : (fun i => s2 i == s1 i) = fun i => s1 i == s2 i :=
      funext fun i => by cases s1 i <;> cases s2 i <;> rfl
    rw [hcomm] at h
    exact h.symm
  -- Show `s1 = s2`.
  have hsign_eq : s1 = s2 := by
    ext i; by_contra hne
    obtain ⟨j, hj, hnz⟩ := hfree k₁ i
    set α : Fin (lowDim N + 1) :=
      ⟨((lowIdxEquiv N).symm ⟨(i, j), hj⟩).val,
        Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), hj⟩).isLt⟩
    have hα_lt : α.val < lowDim N := ((lowIdxEquiv N).symm ⟨(i, j), hj⟩).isLt
    have hrow : lowRow ⟨α.val, hα_lt⟩ = i := by unfold lowRow α; simp
    have hneg : orthVert q k₂ α = -orthVert q k₁ α := by
      have hα := congrFun hrel α
      unfold reflectGrid signCoord at hα
      rw [dite_eq_left hα_lt, hrow] at hα
      have hbf : (s1 i == s2 i) = false := by
        cases h1 : s1 i <;> cases h2 : s2 i <;> simp_all
      simpa [hbf] using hα
    have hpos_eq : (posVert q.2 k₁ α).val = 0 := by
      unfold orthVert at hneg
      simp only [dite_eq_left hα_lt] at hneg
      have h1_nn : (0 : ℤ) ≤ (posVert q.2 k₁ α).val := Int.natCast_nonneg _
      have h2_nn : (0 : ℤ) ≤ (posVert q.2 k₂ α).val := Int.natCast_nonneg _
      cases hq : q.1 ⟨α.val, hα_lt⟩ <;> simp only [hq, Bool.false_eq_true, ↓reduceIte] at hneg <;> omega
    have h0 : orthVert q k₁ α = 0 := by
      unfold orthVert; simp [hα_lt, hpos_eq]
    exact hnz h0
  rw [hsign_eq] at hrel
  have hid : (fun i => s2 i == s2 i) = fun _ => true := funext fun i => by cases s2 i <;> rfl
  rw [hid] at hrel
  have hvert_eq : orthVert q k₁ = orthVert q k₂ := by
    ext α; have hα := congrFun hrel α; unfold reflectGrid signCoord at hα
    by_cases hα_lt : α.val < lowDim N <;> simp [hα_lt] at hα <;> exact hα.symm
  -- Distinct `k₁, k₂` in a Freudenthal simplex have distinct `posVert` (hence distinct `orthVert`).
  by_contra hk_ne
  have hdiff : ∀ (a b : Fin (lowDim N + 2)), a < b → orthVert q a ≠ orthVert q b := by
    intro a b hab heq'
    set idx : Fin (lowDim N + 1) := q.2.perm ⟨a.val, by omega⟩
    have hα := congrFun heq' idx
    have h1 : (posVert q.2 a idx).val = (q.2.cube idx).val := by
      unfold posVert; simp [idx]
    have h2 : (posVert q.2 b idx).val = (q.2.cube idx).val + 1 := by
      unfold posVert; simp [idx, show a.val < b.val from hab]
    unfold orthVert at hα
    by_cases hlt : idx.val < lowDim N
    · simp only [dite_eq_left hlt] at hα
      cases q.1 ⟨idx.val, hlt⟩ <;> omega
    · simp only [dite_eq_right hlt] at hα; omega
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact hdiff k₁ k₂ hlt hvert_eq
  · exact hdiff k₂ k₁ hgt hvert_eq.symm

/-! ### 2. Banach contraction zero existence & uniqueness in a closed ball -/

/-- If `f : (Fin p → ℝ) → (Fin p → ℝ)` is continuous on `closedBall x0 r`,
`D` is an invertible linear map with `f x0` small, and `x ↦ x - D⁻¹ (f x)` is `L`-Lipschitz
on `closedBall x0 r` with `0 ≤ L < 1`, then `f` has a UNIQUE zero in `closedBall x0 r`. -/
theorem exists_unique_zero_of_contraction {p : ℕ}
    (f : (Fin p → ℝ) → (Fin p → ℝ))
    (D : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ))
    (x0 : Fin p → ℝ) {r L : ℝ} (hr : 0 < r) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hlip : ∀ x y : Fin p → ℝ,
      euclNorm (x - x0) ≤ r → euclNorm (y - x0) ≤ r →
      euclNorm ((x - D.symm (f x)) - (y - D.symm (f y))) ≤ L * euclNorm (x - y))
    (hinit : euclNorm (D.symm (f x0)) ≤ (1 - L) * r) :
    ∃! x : Fin p → ℝ, euclNorm (x - x0) ≤ r ∧ f x = 0 := by
  let T (x : Fin p → ℝ) : Fin p → ℝ := x - D.symm (f x)
  have hmaps : ∀ x : Fin p → ℝ, euclNorm (x - x0) ≤ r → euclNorm (T x - x0) ≤ r := fun x hx => by
    have hsplit : T x - x0 = (T x - T x0) + (T x0 - x0) := by abel
    have h1 : euclNorm (T x - T x0) ≤ L * r :=
      (hlip x x0 hx (by simp [euclNorm, euclNormSq, hr.le])).trans
        (mul_le_mul_of_nonneg_left hx hL0)
    have h2 : euclNorm (T x0 - x0) ≤ (1 - L) * r := by
      have : T x0 - x0 = (-1 : ℝ) • D.symm (f x0) := by ext i; simp [T]
      rw [this, euclNorm_smul]; simpa using hinit
    rw [hsplit]
    exact (euclNorm_add_le _ _).trans (by linarith)
  have hfix_iff : ∀ x, T x = x ↔ f x = 0 := fun x => by
    constructor
    · intro h
      have : D.symm (f x) = 0 := by
        have := sub_eq_self.mp h; exact this
      exact D.symm.injective (by rwa [map_zero])
    · intro h; simp [T, h]
  have huniq : ∀ x y : Fin p → ℝ, euclNorm (x - x0) ≤ r → euclNorm (y - x0) ≤ r →
      f x = 0 → f y = 0 → x = y := fun x y hx hy hfx hfy => by
    have h := hlip x y hx hy
    change euclNorm (T x - T y) ≤ L * euclNorm (x - y) at h
    rw [(hfix_iff x).mpr hfx, (hfix_iff y).mpr hfy] at h
    have hle : (1 - L) * euclNorm (x - y) ≤ 0 := by linarith
    have h0 : euclNorm (x - y) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle (by linarith)) (euclNorm_nonneg _)
    have hsq : euclNormSq (x - y) = 0 := by
      rw [← euclNorm_sq, h0]; norm_num
    ext i
    have hi : (x - y) i ^ 2 = 0 :=
      le_antisymm
        (calc (x - y) i ^ 2 ≤ ∑ j : Fin p, (x - y) j ^ 2 :=
                Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          _ = 0 := hsq)
        (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  -- Picard iteration `x_{k+1} = T (x_k)` starting at `x_0`.
  let seq : ℕ → Fin p → ℝ := fun k => T^[k] x0
  have hmem : ∀ k, euclNorm (seq k - x0) ≤ r := fun k => by
    induction k with
    | zero => simp [seq, euclNorm, euclNormSq, hr.le]
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hmaps _ ih
  have hstep : ∀ k, euclNorm (seq (k + 1) - seq k) ≤ L ^ k * euclNorm (T x0 - x0) := fun k => by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have h := hlip (seq (k + 1)) (seq k) (hmem (k + 1)) (hmem k)
      calc euclNorm (seq (k + 2) - seq (k + 1))
          ≤ L * euclNorm (seq (k + 1) - seq k) := by
              simpa [seq, Function.iterate_succ_apply'] using h
        _ ≤ L * (L ^ k * euclNorm (T x0 - x0)) := mul_le_mul_of_nonneg_left ih hL0
        _ = L ^ (k + 1) * euclNorm (T x0 - x0) := by ring
  set M := euclNorm (T x0 - x0)
  have hM_nn : 0 ≤ M := euclNorm_nonneg _
  have hnorm_eq : ∀ u : Fin p → ℝ, ∀ i, |u i| ≤ euclNorm u := fun u i => by
    have hsq : u i ^ 2 ≤ euclNormSq u :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at this
  have hcauchy_coord : ∀ i : Fin p, CauchySeq (fun k => seq k i) := fun i => by
    refine cauchySeq_of_le_geometric L M hL1 fun k => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (hnorm_eq (seq (k + 1) - seq k) i).trans (by rw [mul_comm]; exact hstep k)
  choose x hx_tend using fun i => cauchySeq_tendsto_of_complete (hcauchy_coord i)
  have htend : Tendsto seq atTop (𝓝 x) := tendsto_pi_nhds.mpr hx_tend
  have hcont_en : Continuous (euclNorm (p := p)) := by
    unfold euclNorm euclNormSq; fun_prop
  have hx_mem : euclNorm (x - x0) ≤ r := by
    have h := (hcont_en.tendsto (x - x0)).comp (htend.sub tendsto_const_nhds)
    exact le_of_tendsto h (Eventually.of_forall hmem)
  have hTx : T x = x := by
    have hT_tend : Tendsto (fun k => seq (k + 1)) atTop (𝓝 (T x)) := by
      have hsub : Tendsto (fun k => euclNorm (T (seq k) - T x)) atTop (𝓝 0) :=
        squeeze_zero (fun _ => euclNorm_nonneg _)
          (fun k => hlip (seq k) x (hmem k) hx_mem)
          (by
            have hd : Tendsto (fun k => euclNorm (seq k - x)) atTop (𝓝 (euclNorm 0)) :=
              (hcont_en.tendsto 0).comp (by
                simpa [sub_self] using htend.sub (tendsto_const_nhds (x := x)))
            have h0 : euclNorm (0 : Fin p → ℝ) = 0 := by simp [euclNorm, euclNormSq]
            rw [h0] at hd
            simpa [mul_zero] using hd.const_mul L)
      rw [tendsto_pi_nhds]; intro i
      rw [Metric.tendsto_atTop] at hsub ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hsub ε hε
      exact ⟨N, fun k hk => by
        rw [Real.dist_eq]
        have hstep_eq : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k x0
        have h1 : |seq (k + 1) i - T x i| ≤ euclNorm (T (seq k) - T x) := by
          rw [hstep_eq]; exact hnorm_eq (T (seq k) - T x) i
        have h2 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (euclNorm_nonneg _)] at h2
        exact lt_of_le_of_lt h1 h2⟩
    have hshift : Tendsto (fun k => seq (k + 1)) atTop (𝓝 x) :=
      htend.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hT_tend hshift
  exact ⟨x, ⟨hx_mem, (hfix_iff x).mp hTx⟩, fun y ⟨hy1, hy2⟩ =>
    huniq y x hy1 hx_mem hy2 ((hfix_iff x).mp hTx)⟩

end DirichletHalfOrder
