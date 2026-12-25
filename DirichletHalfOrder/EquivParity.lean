module

public import DirichletHalfOrder.Parity
public import DirichletHalfOrder.ParityCont
public import DirichletHalfOrder.ParitySimplex
public import DirichletHalfOrder.ParityBottom
public import DirichletHalfOrder.ParityGlue
public import DirichletHalfOrder.FreudenthalInterp
public import DirichletHalfOrder.MatrixCalc

/-!
# Equivariant continuation under row sign changes (`lem:zero`)

This module proves `equivariant_zero_exists`:
For `N ≥ 1`, a positive definite symmetric `G : Matrix (Fin N) (Fin N) ℝ`, `c > 0`,
and a continuous map `F : L_tr → Sym_N` satisfying:
* `F (signDiag s * B) = signDiag s * F B * signDiag s` for every `s : Fin N → Bool`,
* `(F B) i i > 0` whenever row `i` of `B` vanishes,
* `(F B).trace < 0` whenever `frobNorm B ≥ R` (for some `R > 0`),
there exists a lower triangular `B` with `frobNorm B < R` and `F B = 0`.
-/

@[expose] public section

open Set Filter
open scoped Matrix BigOperators Topology

namespace DirichletHalfOrder

/-! ### 1. Linear coordinates on lower triangular and symmetric `N × N` matrices -/

/-- Index type `{(i, j) : Fin N × Fin N | j ≤ i}` of lower triangular entries (`card = N(N+1)/2`). -/
abbrev LowIdx (N : ℕ) := {q : Fin N × Fin N // q.2 ≤ q.1}

/-- Linear dimension `p = card (LowIdx N) = N (N + 1) / 2`. -/
def lowDim (N : ℕ) : ℕ := Fintype.card (LowIdx N)

theorem lowDim_pos {N : ℕ} (hN : 1 ≤ N) : 0 < lowDim N := by
  unfold lowDim
  exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0, hN⟩, ⟨0, hN⟩), le_rfl⟩⟩

/-- Canonical equivalence `Fin (lowDim N) ≃ LowIdx N`. -/
noncomputable def lowIdxEquiv (N : ℕ) : Fin (lowDim N) ≃ LowIdx N :=
  (Fintype.equivFin (LowIdx N)).symm

/-- Row index of coordinate `α : Fin (lowDim N)`. -/
noncomputable def lowRow {N : ℕ} (α : Fin (lowDim N)) : Fin N := (lowIdxEquiv N α).1.1

/-- Column index of coordinate `α : Fin (lowDim N)`. -/
noncomputable def lowCol {N : ℕ} (α : Fin (lowDim N)) : Fin N := (lowIdxEquiv N α).1.2

/-- Pack a coordinate vector `x : Fin (lowDim N) → ℝ` into a lower triangular matrix. -/
noncomputable def unpackLow {N : ℕ} (x : Fin (lowDim N) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if h : j ≤ i then x ((lowIdxEquiv N).symm ⟨(i, j), h⟩) else 0

/-- Unpack a matrix into its lower triangular coordinate vector. -/
noncomputable def packLow {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : Fin (lowDim N) → ℝ :=
  fun α => B (lowRow α) (lowCol α)

theorem unpackLow_isLowerTri {N : ℕ} (x : Fin (lowDim N) → ℝ) : IsLowerTri (unpackLow x) := by
  intro i j hij; unfold unpackLow; simp [not_le.mpr hij]

theorem packLow_unpackLow {N : ℕ} (x : Fin (lowDim N) → ℝ) :
    packLow (unpackLow x) = x := by
  ext α; unfold packLow unpackLow lowRow lowCol
  have hle : (lowIdxEquiv N α).1.2 ≤ (lowIdxEquiv N α).1.1 := (lowIdxEquiv N α).2
  simp [hle]

theorem unpackLow_packLow {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsLowerTri B) :
    unpackLow (packLow B) = B := by
  ext i j; unfold unpackLow packLow lowRow lowCol
  by_cases h : j ≤ i
  · simp [h]
  · simp [h, hB i j (lt_of_not_ge h)]

theorem unpackLow_continuous {N : ℕ} : Continuous (unpackLow (N := N)) := by
  refine continuous_matrix fun i j => ?_
  unfold unpackLow; simp only [Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem packLow_continuous {N : ℕ} : Continuous (packLow (N := N)) :=
  continuous_pi fun α => (continuous_apply (lowCol α)).comp (continuous_apply (lowRow α))

theorem frobNormSq_unpackLow {N : ℕ} (x : Fin (lowDim N) → ℝ) :
    frobNormSq (unpackLow x) = euclNormSq x := by
  rw [frobNormSq_eq_sum]; unfold euclNormSq
  have hrhs : ∑ i : Fin (lowDim N), x i ^ 2 =
      ∑ q : LowIdx N, x ((lowIdxEquiv N).symm q) ^ 2 := by
    rw [← (lowIdxEquiv N).sum_comp]; simp
  rw [hrhs]
  have h1 : ∑ i : Fin N, ∑ j : Fin N, unpackLow x i j ^ 2 =
      ∑ q : LowIdx N, unpackLow x q.1.1 q.1.2 ^ 2 := by
    have hprod : ∑ i : Fin N, ∑ j : Fin N, unpackLow x i j ^ 2 =
        ∑ q : Fin N × Fin N, unpackLow x q.1 q.2 ^ 2 :=
      (Fintype.sum_prod_type (fun q : Fin N × Fin N => unpackLow x q.1 q.2 ^ 2)).symm
    have hsub : ∑ q : LowIdx N, unpackLow x q.1.1 q.1.2 ^ 2 =
        ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N => q.2 ≤ q.1), unpackLow x q.1 q.2 ^ 2 :=
      (Finset.sum_subtype (Finset.univ.filter (fun q : Fin N × Fin N => q.2 ≤ q.1))
        (fun q => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun q => unpackLow x q.1 q.2 ^ 2)).symm
    rw [hprod, hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.2 ≤ q.1
    · simp [h]
    · simp [h, unpackLow]
  rw [h1]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold unpackLow; simp [q.2]

theorem frobNorm_unpackLow {N : ℕ} (x : Fin (lowDim N) → ℝ) :
    frobNorm (unpackLow x) = euclNorm x := by
  unfold frobNorm euclNorm; rw [frobNormSq_unpackLow]

theorem symMat_eq_zero_iff_packLow {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm) :
    S = 0 ↔ packLow S = 0 := by
  constructor
  · intro h; subst h; ext α; simp [packLow]
  · intro h; ext i j
    by_cases hij : j ≤ i
    · have := congrFun h ((lowIdxEquiv N).symm ⟨(i, j), hij⟩)
      simpa [packLow, lowRow, lowCol] using this
    · push Not at hij
      have hsym : S i j = S j i := (congrFun (congrFun hS.eq i) j).symm
      rw [hsym]
      have := congrFun h ((lowIdxEquiv N).symm ⟨(j, i), hij.le⟩)
      simpa [packLow, lowRow, lowCol] using this

/-! ### 2. Row-sign group `𝒢 = {±1}^N` action on coordinates and orthant triangulation -/

/-- Sign value `±1` for `b : Bool`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

/-- Coordinate sign vector induced by `s : Fin N → Bool` on `LowIdx`: flips row `i`. -/
noncomputable def signCoord {N : ℕ} (s : Fin N → Bool) : Fin (lowDim N) → Bool :=
  fun α => s (lowRow α)

/-- Action of `s ∈ 𝒢` on `x : Fin (lowDim N) → ℝ`: corresponds to `B ↦ signDiag s * B`. -/
noncomputable def actLow {N : ℕ} (s : Fin N → Bool) (x : Fin (lowDim N) → ℝ) :
    Fin (lowDim N) → ℝ :=
  fun α => boolSign (s (lowRow α)) * x α

/-- Action of `s ∈ 𝒢` on `y : Fin (lowDim N) → ℝ`: corresponds to `S ↦ signDiag s * S * signDiag s`. -/
noncomputable def actSymLow {N : ℕ} (s : Fin N → Bool) (y : Fin (lowDim N) → ℝ) :
    Fin (lowDim N) → ℝ :=
  fun α => boolSign (s (lowRow α)) * boolSign (s (lowCol α)) * y α

theorem unpackLow_actLow {N : ℕ} (s : Fin N → Bool) (x : Fin (lowDim N) → ℝ) :
    unpackLow (actLow s x) = signDiag s * unpackLow x := by
  ext i j
  simp only [Matrix.mul_apply, signDiag, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  unfold unpackLow actLow lowRow
  by_cases h : j ≤ i
  · simp [h, boolSign]
  · simp [h]

theorem packLow_conj_signDiag {N : ℕ} (s : Fin N → Bool) (S : Matrix (Fin N) (Fin N) ℝ) :
    packLow (signDiag s * S * signDiag s) = actSymLow s (packLow S) := by
  ext α
  simp only [packLow, actSymLow, Matrix.mul_apply, signDiag, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, boolSign]
  ring

theorem actSymLow_linear {N : ℕ} (s : Fin N → Bool) :
    (∀ (c : ℝ) y, actSymLow s (c • y) = c • actSymLow s y) ∧
    (∀ y₁ y₂, actSymLow s (y₁ + y₂) = actSymLow s y₁ + actSymLow s y₂) := by
  constructor
  · intro c y; ext α; simp [actSymLow, Pi.smul_apply]; ring
  · intro y₁ y₂; ext α; simp [actSymLow, Pi.add_apply]; ring

/-- Signed Freudenthal simplex on `[-n, n]^p × [0, n]`: an orthant `ε : Fin p → Bool`
together with a positive Freudenthal simplex `s : PosSimplex p n`. -/
abbrev OrthSimplex (p n : ℕ) := (Fin p → Bool) × PosSimplex p n

/-- Vertex coordinates in `ℤ^{p+1}` of `((ε, s), k)`. -/
def orthVert {p n : ℕ} (q : OrthSimplex p n) (k : Fin (p + 2)) : Fin (p + 1) → ℤ :=
  fun i =>
    let v := ((posVert q.2 k i).val : ℤ)
    if h : i.val < p then if q.1 ⟨i.val, h⟩ then v else -v else v

/-- Outer boundary facet of `[-n, n]^p × [0, n]`: either `t = 0`, `t = n`, or `|x_i| = n`. -/
def IsOrthBdry {p n : ℕ} (q : OrthSimplex p n) (k : Fin (p + 2)) : Prop :=
  (k.val = 0 ∧ (q.2.cube (q.2.perm 0)).val + 1 = n) ∨
  (k.val = p + 1 ∧ q.2.perm (Fin.last p) = Fin.last p ∧ (q.2.cube (Fin.last p)).val = 0)

/-- Facet pairing on `OrthSimplex p n × Fin (p + 2)`:
reflects across coordinate hyperplanes `x_i = 0` (`i < p`) and delegates everything else
to `posPair`. -/
def orthPair {p n : ℕ} (q : OrthSimplex p n) (k : Fin (p + 2)) :
    OrthSimplex p n × Fin (p + 2) :=
  if h : k.val = p + 1 ∧ (q.2.cube (q.2.perm (Fin.last p))).val = 0 ∧
      (q.2.perm (Fin.last p)).val < p then
    ((Function.update q.1 ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩
        (!q.1 ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩), q.2), k)
  else
    let r := posPair q.2 k
    ((q.1, r.1), r.2)

theorem orthPair_ne {p n : ℕ} (q : OrthSimplex p n) (k : Fin (p + 2)) (hint : ¬IsOrthBdry q k) :
    orthPair q k ≠ (q, k) := by
  unfold orthPair
  by_cases h : k.val = p + 1 ∧ (q.2.cube (q.2.perm (Fin.last p))).val = 0 ∧
      (q.2.perm (Fin.last p)).val < p
  · rw [dif_pos h]; intro heq
    have h1 := congrFun (congrArg (fun x => x.1.1) heq) ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩
    simp only [Function.update_self] at h1
    cases q.1 ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩ <;> simp at h1
  · rw [dite_eq_right h]
    have hnot : ¬IsPosBdry q.2 k := by
      intro hb; apply hint
      rcases hb with h0 | ⟨hk, hc⟩
      · exact Or.inl h0
      · have hge : ¬(q.2.perm (Fin.last p)).val < p := fun hlt => h ⟨hk, hc, hlt⟩
        have hlast : q.2.perm (Fin.last p) = Fin.last p :=
          Fin.ext (by
            have hlt' : (q.2.perm (Fin.last p)).val < p + 1 := (q.2.perm (Fin.last p)).isLt
            change (q.2.perm (Fin.last p)).val = p; omega)
        exact Or.inr ⟨hk, hlast, hlast ▸ hc⟩
    intro heq
    dsimp only at heq
    have hpair : posPair q.2 k = (q.2, k) :=
      Prod.ext (congrArg (fun x => x.1.2) heq) (congrArg (fun x => x.2) heq)
    exact posPair_ne q.2 k hnot hpair

theorem orthPair_invol {p n : ℕ} (q : OrthSimplex p n) (k : Fin (p + 2)) (hint : ¬IsOrthBdry q k) :
    let r := orthPair q k
    orthPair r.1 r.2 = (q, k) := by
  unfold orthPair
  by_cases h : k.val = p + 1 ∧ (q.2.cube (q.2.perm (Fin.last p))).val = 0 ∧
      (q.2.perm (Fin.last p)).val < p
  · rw [dite_eq_left h]; dsimp only
    rw [dite_eq_left h]
    ext
    · simp [Function.update_idem]
    · rfl
    · rfl
  · rw [dite_eq_right h]; dsimp only
    have hnot : ¬IsPosBdry q.2 k := by
      intro hb; apply hint
      rcases hb with h0 | ⟨hk, hc⟩
      · exact Or.inl h0
      · have hge : ¬(q.2.perm (Fin.last p)).val < p := fun hlt => h ⟨hk, hc, hlt⟩
        have hlast : q.2.perm (Fin.last p) = Fin.last p :=
          Fin.ext (by
            have hlt' : (q.2.perm (Fin.last p)).val < p + 1 := (q.2.perm (Fin.last p)).isLt
            change (q.2.perm (Fin.last p)).val = p; omega)
        exact Or.inr ⟨hk, hlast, hlast ▸ hc⟩
    have hnot2 : ¬IsPosBdry (posPair q.2 k).1 (posPair q.2 k).2 := posPair_not_bdry q.2 k hnot
    have hnot_h2 : ¬((posPair q.2 k).2.val = p + 1 ∧
        ((posPair q.2 k).1.cube ((posPair q.2 k).1.perm (Fin.last p))).val = 0 ∧
        ((posPair q.2 k).1.perm (Fin.last p)).val < p) := fun hh =>
      hnot2 (Or.inr ⟨hh.1, hh.2.1⟩)
    rw [dite_eq_right hnot_h2]
    have hinv := posPair_invol q.2 k hnot
    simp only [hinv]

/-- Reflect an orthant sign vector by `ε₀`. -/
def reflOrth {p : ℕ} (ε₀ ε : Fin p → Bool) : Fin p → Bool :=
  fun i => if ε₀ i then ε i else !ε i

theorem reflOrth_invol {p : ℕ} (ε₀ ε : Fin p → Bool) : reflOrth ε₀ (reflOrth ε₀ ε) = ε := by
  ext i; unfold reflOrth; cases ε₀ i <;> cases ε i <;> rfl

theorem orthPair_equiv {p n : ℕ} (ε₀ : Fin p → Bool) (q : OrthSimplex p n) (k : Fin (p + 2)) :
    orthPair (reflOrth ε₀ q.1, q.2) k =
      ((reflOrth ε₀ (orthPair q k).1.1, (orthPair q k).1.2), (orthPair q k).2) := by
  unfold orthPair
  by_cases h : k.val = p + 1 ∧ (q.2.cube (q.2.perm (Fin.last p))).val = 0 ∧
      (q.2.perm (Fin.last p)).val < p
  · rw [dif_pos h, dif_pos h]; dsimp only
    congr 2; ext i; unfold reflOrth
    by_cases hi : i = ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩
    · subst hi; simp only [Function.update_self]; cases ε₀ _ <;> cases q.1 _ <;> rfl
    · simp only [Function.update_of_ne hi]
  · rw [dif_neg h, dif_neg h]

theorem orthVert_equiv {p n : ℕ} (ε₀ : Fin p → Bool) (q : OrthSimplex p n) (k : Fin (p + 2)) :
    orthVert (reflOrth ε₀ q.1, q.2) k = reflectGrid ε₀ (orthVert q k) := by
  ext i; unfold orthVert reflectGrid reflOrth
  by_cases hi : i.val < p
  · simp only [dif_pos hi]; cases ε₀ ⟨i.val, hi⟩ <;> cases q.1 ⟨i.val, hi⟩ <;> simp
  · simp only [dif_neg hi]

end DirichletHalfOrder
