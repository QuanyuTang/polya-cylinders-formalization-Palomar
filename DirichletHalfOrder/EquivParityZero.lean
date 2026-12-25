module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import DirichletHalfOrder.EquivParityMain

/-!
# Equivariant generic labeling and quotient involution parity (`lem:zero`)

This module proves:
* `exists_equiv_generic_labeling`: perturb any vertex assignment `g0 : V → Fin (lowDim N) → ℝ`
  by `< ε` so every sign-twisted `p`-tuple has `det ≠ 0` and every sign-twisted `(p + 1)`-tuple
  is affinely independent (`FacetAffineIndep`).
* `even_card_of_free_invol`: any finite set carrying a fixed-point-free involution has even card.
* `orthPair_not_same_orbit`: on any simplex whose vertices all have nonzero rows, `orthPair`
  never maps a facet to another facet in its own `𝒢`-orbit!
* `even_bdry_orbits`: the number of `𝒢`-orbits of boundary zero-facets on `[-n, n]^p × [0, n]`
  is even!
-/

@[expose] public section

open Set Filter
open scoped Matrix BigOperators Topology

namespace DirichletHalfOrder

/-! ### 1. Equivariant generic labeling via `IsRealPoly` -/

private lemma isRealPoly_prod_finset {K : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → (Fin K → ℝ) → ℝ) (hf : ∀ i ∈ s, IsRealPoly (f i)) :
    IsRealPoly (fun y => ∏ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsRealPoly.const 1
  | @insert a t ha ih =>
    have h1 : (fun y => ∏ i ∈ insert a t, f i y) = fun y => f a y * ∏ i ∈ t, f i y :=
      funext fun y => Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isRealPoly_sum_finset {K : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → (Fin K → ℝ) → ℝ) (hf : ∀ i ∈ s, IsRealPoly (f i)) :
    IsRealPoly (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsRealPoly.const 0
  | @insert a t ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y :=
      funext fun y => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isRealPoly_det' {K p : ℕ} (M : Fin p → Fin p → (Fin K → ℝ) → ℝ)
    (hM : ∀ i j, IsRealPoly (M i j)) :
    IsRealPoly (fun y => (Matrix.of fun i j => M i j y).det) := by
  have hdet : (fun y => (Matrix.of fun i j => M i j y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin p, M (σ i) i y :=
    funext fun y => by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, Matrix.of_apply]
  rw [hdet]
  refine isRealPoly_sum_finset Finset.univ _ fun σ _ => ?_
  exact (IsRealPoly.const _).mul (isRealPoly_prod_finset Finset.univ _ fun i _ => hM (σ i) i)

private lemma exists_poly_prod_ne_zero' {K : ℕ} {ι : Type*} [DecidableEq ι]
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
      isOpen_ne_fun (hcont_poly _ (isRealPoly_prod_finset _ _ fun j hj =>
        hfp j (Finset.mem_insert_of_mem hj))) continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen y1 hy1
    obtain ⟨y2, hy2_box, hy2_ne⟩ := exists_ne_zero_of_isRealPoly (hfp i (Finset.mem_insert_self i t))
      (hfnz i (Finset.mem_insert_self i t)) (fun r => y1 r - δ / 2) (fun r => y1 r + δ / 2)
      (fun _ => by linarith)
    have hy2_ball : y2 ∈ Metric.ball y1 δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]; intro r
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hy2_box r).1], by linarith [(hy2_box r).2]⟩
    refine ⟨y2, ?_⟩
    rw [Finset.prod_insert hi]; exact mul_ne_zero hy2_ne (hδ hy2_ball)

/-- Equivariant generic labeling on a finite set `V` of orbit representatives:
every sign-twisted `p`-tuple has nonzero determinant and every sign-twisted `(p + 1)`-tuple
is affinely independent (`FacetAffineIndep`). -/
theorem exists_equiv_generic_labeling {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (g0 : V → Fin (lowDim N) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → Fin (lowDim N) → ℝ,
      (∀ v j, |g v j - g0 v j| < ε) ∧
      (∀ (w : Fin (lowDim N) → V) (σ : Fin (lowDim N) → Fin N → Bool),
        Function.Injective w →
        (Matrix.of (fun i j : Fin (lowDim N) => actSymLow (σ j) (g (w j)) i)).det ≠ 0) ∧
      (∀ (w : Fin (lowDim N + 1) → V) (σ : Fin (lowDim N + 1) → Fin N → Bool),
        Function.Injective w →
        FacetAffineIndep (fun i => actSymLow (σ i) (g (w i)))) := by
  classical
  let p := lowDim N
  let K := Fintype.card (V × Fin p)
  let e : V × Fin p ≃ Fin K := Fintype.equivFin (V × Fin p)
  let sgn (s : Fin N → Bool) (i : Fin p) : ℝ := boolSign (s (lowRow i)) * boolSign (s (lowCol i))
  have hsgn_ne : ∀ s i, sgn s i ≠ 0 := fun s i => by
    unfold sgn boolSign; cases s (lowRow i) <;> cases s (lowCol i) <;> norm_num
  let polyP (q : (Fin p → V) × (Fin p → Fin N → Bool)) (y : Fin K → ℝ) : ℝ :=
    (Matrix.of fun i j : Fin p => sgn (q.2 j) i * y (e (q.1 j, i))).det
  let polyA (q : (Fin (p + 1) → V) × (Fin (p + 1) → Fin N → Bool)) (y : Fin K → ℝ) : ℝ :=
    (Matrix.of fun i j : Fin p =>
      sgn (q.2 j.succ) i * y (e (q.1 j.succ, i)) - sgn (q.2 0) i * y (e (q.1 0, i))).det
  let S1 := Finset.univ.filter fun q : (Fin p → V) × (Fin p → Fin N → Bool) =>
    Function.Injective q.1
  let S2 := Finset.univ.filter fun q : (Fin (p + 1) → V) × (Fin (p + 1) → Fin N → Bool) =>
    Function.Injective q.1
  let idx := S1 ⊕ S2
  let fAll : (Fin p → V) × (Fin p → Fin N → Bool) ⊕
      (Fin (p + 1) → V) × (Fin (p + 1) → Fin N → Bool) → (Fin K → ℝ) → ℝ :=
    Sum.elim polyP polyA
  let T : Finset _ := Finset.disjSum S1 S2
  have hpoly : ∀ q ∈ T, IsRealPoly (fAll q) := by
    rintro (q | q) hq
    · refine isRealPoly_det' _ fun i j => ?_
      exact (IsRealPoly.const _).mul (IsRealPoly.coord _)
    · refine isRealPoly_det' _ fun i j => ?_
      simpa [sub_eq_add_neg] using ((IsRealPoly.const _).mul (IsRealPoly.coord _)).add
        (((IsRealPoly.const _).mul (IsRealPoly.coord _)).neg)
  have hnz : ∀ q ∈ T, ∃ y, fAll q y ≠ 0 := by
    rintro (⟨w, σ⟩ | ⟨w, σ⟩) hq
    · have hinj : Function.Injective w := by
        rcases Finset.mem_disjSum.mp hq with ⟨a, ha, hEq⟩ | ⟨b, _, hEq⟩
        · cases hEq; exact (Finset.mem_filter.mp ha).2
        · cases hEq
      let y0 : Fin K → ℝ := fun r =>
        let vp := e.symm r
        if ∃ j : Fin p, w j = vp.1 ∧ j = vp.2 then 1 else 0
      refine ⟨y0, ?_⟩
      change (Matrix.of fun i j : Fin p => sgn (σ j) i * y0 (e (w j, i))).det ≠ 0
      have hdiag : (Matrix.of fun i j : Fin p => sgn (σ j) i * y0 (e (w j, i))) =
          Matrix.diagonal fun i => sgn (σ i) i := by
        ext i j; simp only [Matrix.of_apply, Matrix.diagonal_apply, y0, Equiv.symm_apply_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, hinj.eq_iff]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hsgn_ne (σ i) i
    · have hinj : Function.Injective w := by
        rcases Finset.mem_disjSum.mp hq with ⟨a, _, hEq⟩ | ⟨b, hb, hEq⟩
        · cases hEq
        · cases hEq; exact (Finset.mem_filter.mp hb).2
      let y0 : Fin K → ℝ := fun r =>
        let vp := e.symm r
        if ∃ j : Fin p, w j.succ = vp.1 ∧ j = vp.2 then 1 else 0
      refine ⟨y0, ?_⟩
      change (Matrix.of fun i j : Fin p =>
        sgn (σ j.succ) i * y0 (e (w j.succ, i)) - sgn (σ 0) i * y0 (e (w 0, i))).det ≠ 0
      have hdiag : (Matrix.of fun i j : Fin p =>
          sgn (σ j.succ) i * y0 (e (w j.succ, i)) - sgn (σ 0) i * y0 (e (w 0, i))) =
          Matrix.diagonal fun i => sgn (σ i.succ) i := by
        ext i j; simp only [Matrix.of_apply, Matrix.diagonal_apply, y0, Equiv.symm_apply_apply]
        have h0 : ¬∃ k : Fin p, w k.succ = w 0 ∧ k = i := by
          rintro ⟨k, hk1, _⟩; exact Fin.succ_ne_zero k (hinj hk1)
        simp only [h0, ↓reduceIte, mul_zero, sub_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]; intro h; exact absurd (Fin.succ_injective _ (hinj h)) hij
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hsgn_ne (σ i.succ) i
  -- Choose a zero-avoiding `y` in the `ε`-box around `g0`.
  let y_base : Fin K → ℝ := fun r => g0 (e.symm r).1 (e.symm r).2
  have hprod_poly : IsRealPoly (fun y => ∏ q ∈ T, fAll q y) := isRealPoly_prod_finset T fAll hpoly
  obtain ⟨y_nz, hy_nz⟩ := exists_poly_prod_ne_zero' T fAll hpoly hnz
  obtain ⟨y, hy_box, hy_ne⟩ := exists_ne_zero_of_isRealPoly hprod_poly ⟨y_nz, hy_nz⟩
    (fun r => y_base r - ε / 2) (fun r => y_base r + ε / 2) (fun _ => by linarith)
  refine ⟨fun v i => y (e (v, i)), ?_, ?_, ?_⟩
  · intro v i
    have hb := hy_box (e (v, i))
    have heq : y_base (e (v, i)) = g0 v i := by simp [y_base]
    rw [heq] at hb; dsimp only; rw [abs_lt]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · intro w σ hinj
    have hm : Sum.inl (w, σ) ∈ T :=
      Finset.mem_disjSum.mpr (Or.inl ⟨(w, σ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩, rfl⟩)
    exact Finset.prod_ne_zero_iff.mp hy_ne _ hm
  · intro w σ hinj
    have hm : Sum.inr (w, σ) ∈ T :=
      Finset.mem_disjSum.mpr (Or.inr ⟨(w, σ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩, rfl⟩)
    exact Finset.prod_ne_zero_iff.mp hy_ne _ hm

/-! ### 2. Fixed-point-free involution parity -/

theorem even_card_of_free_invol {α : Type*} [DecidableEq α] (S : Finset α) (τ : α → α)
    (hmaps : ∀ a ∈ S, τ a ∈ S) (hinv : ∀ a ∈ S, τ (τ a) = a) (hne : ∀ a ∈ S, τ a ≠ a) :
    Even S.card := by
  suffices h : ∀ m : ℕ, ∀ T : Finset α, (∀ a ∈ T, τ a ∈ T) → (∀ a ∈ T, τ (τ a) = a) →
      (∀ a ∈ T, τ a ≠ a) → T.card = m → Even T.card from h S.card S hmaps hinv hne rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T hm hi hn hc
    by_cases hemp : T = ∅
    · subst hemp; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let T' := (T.erase a).erase (τ a)
      have hc' : T'.card + 2 = T.card := by
        have h1 : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one ha
        have h2 : τ a ∈ T.erase a := Finset.mem_erase.mpr ⟨hn a ha, hm a ha⟩
        have h3 : T'.card + 1 = (T.erase a).card := Finset.card_erase_add_one h2
        omega
      have hev := ih T'.card (by omega) T'
        (fun b hb => by
          have hb1 := (Finset.mem_erase.mp hb).1
          have hb2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          have hbT := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
          exact Finset.mem_erase.mpr ⟨fun h => hb2 (by rw [← hi b hbT, h, hi a ha]),
            Finset.mem_erase.mpr ⟨fun h => hb1 (by rw [← hi b hbT, h]), hm b hbT⟩⟩)
        (fun b hb => hi b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2)
        (fun b hb => hn b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2) rfl
      rw [← hc']
      exact hev.add ⟨1, rfl⟩

/-! ### 3. `orthPair` never stays in the same `𝒢`-orbit on free simplices -/

theorem orthPair_not_same_orbit {N n : ℕ} (q : OrthSimplex (lowDim N) n) (k : Fin (lowDim N + 2))
    (hint : ¬IsOrthBdry q k)
    (hfree : ∀ k' : Fin (lowDim N + 2), AllRowsNonzero (orthVert q k'))
    (s : Fin N → Bool) :
    orthPair q k ≠ ((reflOrth (signCoord s) q.1, q.2), k) := by
  unfold orthPair
  by_cases h : k.val = lowDim N + 1 ∧ (q.2.cube (q.2.perm (Fin.last (lowDim N)))).val = 0 ∧
      (q.2.perm (Fin.last (lowDim N))).val < lowDim N
  · rw [dite_eq_left h]; intro heq
    set idx : Fin (lowDim N) := ⟨(q.2.perm (Fin.last (lowDim N))).val, h.2.2⟩
    have hε_eq : Function.update q.1 idx (!q.1 idx) = reflOrth (signCoord s) q.1 :=
      congrArg (fun x => x.1.1) heq
    -- `s` flips row `lowRow idx` and fixes all other rows!
    have hs_idx : s (lowRow idx) = false := by
      have h1 := congrFun hε_eq idx
      simp only [Function.update_self, reflOrth, signCoord] at h1
      cases hsr : s (lowRow idx)
      · rfl
      · simp only [hsr, ↓reduceIte] at h1
        cases hq : q.1 idx <;> rw [hq] at h1 <;> cases h1
    have hs_other : ∀ α : Fin (lowDim N), α ≠ idx → s (lowRow α) = true := by
      intro α hα
      have h1 := congrFun hε_eq α
      simp only [Function.update_of_ne hα, reflOrth, signCoord] at h1
      cases hsr : s (lowRow α)
      · simp only [hsr, Bool.false_eq_true, ↓reduceIte] at h1
        cases hq : q.1 α <;> rw [hq] at h1 <;> cases h1
      · rfl
    -- Therefore row `lowRow idx` has ONLY coordinate `idx` (i.e. `lowRow idx = 0`).
    have honly : ∀ j : Fin N, ∀ hj : j ≤ lowRow idx,
        (lowIdxEquiv N).symm ⟨(lowRow idx, j), hj⟩ = idx := by
      intro j hj
      by_contra hne
      have ht := hs_other ((lowIdxEquiv N).symm ⟨(lowRow idx, j), hj⟩) hne
      have hrow : lowRow ((lowIdxEquiv N).symm ⟨(lowRow idx, j), hj⟩) = lowRow idx := by
        unfold lowRow; simp
      rw [hrow, hs_idx] at ht; exact Bool.false_ne_true ht
    -- On vertex `0` of `q`, coordinate `idx` equals `0` (since `cube idx = 0` and `0 < 0` is false)!
    have hzero0 : orthVert q 0 ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ = 0 := by
      unfold orthVert posVert
      have hidx_eq : (⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ : Fin (lowDim N + 1)) =
          q.2.perm (Fin.last (lowDim N)) := Fin.ext rfl
      simp [idx.isLt, hidx_eq, h.2.1]
    obtain ⟨j, hj, hnz⟩ := hfree 0 (lowRow idx)
    have hEq := honly j hj
    exact hnz (by
      have hfin : (⟨((lowIdxEquiv N).symm ⟨(lowRow idx, j), hj⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(lowRow idx, j), hj⟩).isLt⟩ :
            Fin (lowDim N + 1)) = ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ :=
        Fin.ext (show ((lowIdxEquiv N).symm ⟨(lowRow idx, j), hj⟩).val = idx.val from
          congrArg Fin.val hEq)
      rw [hfin]; exact hzero0)
  · rw [dite_eq_right h]; intro heq
    have hnot : ¬IsPosBdry q.2 k := by
      intro hb; apply hint
      rcases hb with h0 | ⟨hk, hc⟩
      · exact Or.inl h0
      · have hge : ¬(q.2.perm (Fin.last (lowDim N))).val < lowDim N :=
          fun hlt => h ⟨hk, hc, hlt⟩
        have hlast : q.2.perm (Fin.last (lowDim N)) = Fin.last (lowDim N) :=
          Fin.ext (by
            have hlt' := (q.2.perm (Fin.last (lowDim N))).isLt
            change (q.2.perm (Fin.last (lowDim N))).val = lowDim N; omega)
        exact Or.inr ⟨hk, hlast, hlast ▸ hc⟩
    dsimp only at heq
    have hpair : posPair q.2 k = (q.2, k) :=
      Prod.ext (congrArg (fun x => x.1.2) heq) (congrArg (fun x => x.2) heq)
    exact posPair_ne q.2 k hnot hpair

end DirichletHalfOrder
