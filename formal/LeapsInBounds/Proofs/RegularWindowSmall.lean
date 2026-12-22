module

public import LeapsInBounds.Proofs.RegularWindowGeneral
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Window certificates for `e ≤ d`

For `DefE G d k e` walks of length at most `k - 1` are determined by their ends, so
`F 0, …, F (k-1)` are `0/1` matrices with disjoint supports and `tr (F i B) = 0` for `i ≤ k - 2`.
With `p = tr (F (k-1) B)` and `m i = tr (F i T)`, `r i = tr (F i R)`:

* `p ≤ 2 ⌊e/2⌋ n`, since each row sum of `B` on the walks of length `k - 1` is even;
* `p ≤ m 1`;
* `∑_{i<k} m i ≤ (e² - e) n` and `∑_{i<k} r i ≤ e (e-1)² n`.

`budgetSmall` is the resulting bound and `no_defE_of_cert` the exclusion theorem.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset Matrix LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d D e : ℕ}

/-! ### The walk matrices -/

/-- `F 0 + … + F (D-1) ≤ J`. -/
lemma sum_walk_le_one (h : DefE G d D e) (x y : V) : ∑ i ∈ range D, walkMat G ℝ i x y ≤ 1 := by
  have hD := h.two_le
  have e1 : ∑ i ∈ range D, walkNum G i x y = mult (G := G) x (D - 1) y := by
    rw [mult_eq_sum_walkNum, show D - 1 + 1 = D by omega]
  have e2 : mult (G := G) x (D - 1) y ≤ 1 := by
    unfold mult
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha, ea⟩ := mem_filter.mp ha
    obtain ⟨hb, eb⟩ := mem_filter.mp hb
    exact h.unique x ha hb (ea.trans eb.symm)
  simp only [walkMat, Matrix.of_apply]
  rw [← Nat.cast_sum, e1]
  exact_mod_cast e2

lemma walk_le_one (h : DefE G d D e) {i : ℕ} (hi : i < D) (x y : V) : walkMat G ℝ i x y ≤ 1 :=
  le_trans (single_le_sum (f := fun j => walkMat G ℝ j x y) (fun j _ => walk_nonneg j x y)
    (mem_range.mpr hi)) (sum_walk_le_one h x y)

/-- No closed walks of length `1, …, D`. -/
lemma trace_walk (h : DefE G d D e) {i : ℕ} (hi : i ≤ D) :
    t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0 := by
  simp only [t0, Matrix.trace, Matrix.diag, walkMat, Matrix.of_apply]
  split_ifs with h0
  · subst h0
    simp [walkNum_zero]
  · refine sum_eq_zero fun x _ => ?_
    have : walkNum G i x x = 0 := by
      unfold walkNum
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l hl c
      exact h.toGir.no_closed x hl (by omega) hi c
    rw [this, Nat.cast_zero]

/-- A sum over `i < D` of `tr (F i X)` is at most the sum of the entries of `X`. -/
lemma sum_trace_le (h : DefE G d D e) {X : Matrix V V ℝ} (hX : ∀ x y, 0 ≤ X x y)
    (symm : ∀ x y, X y x = X x y) (row : ℝ) (hrow : ∀ x, ∑ y, X x y = row) :
    ∑ i ∈ range D, (walkMat G ℝ i * X).trace ≤ row * Fintype.card V := by
  simp only [tr_mul_eq]
  rw [sum_comm]
  calc ∑ x, ∑ i ∈ range D, ∑ y, walkMat G ℝ i x y * X y x
      ≤ ∑ x : V, ∑ y, X x y := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun y _ => ?_
        rw [← sum_mul, symm x y]
        exact mul_le_of_le_one_left (hX x y) (sum_walk_le_one h x y)
    _ = row * Fintype.card V := by
        rw [sum_congr rfl fun x _ => hrow x, sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- `tr (F i B) = 0` for `i ≤ D - 2`. -/
lemma trace_walk_defect (h : DefE G d D e) {i : ℕ} (hi : i + 2 ≤ D) : t1 G D i = 0 := by
  rw [t1, tr_mul_eq]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  rw [def_symm y x] at h2
  simp only [walkMat, Matrix.of_apply, Nat.cast_ne_zero] at h1
  simp only [defectMatrix, Matrix.of_apply, Nat.cast_ne_zero] at h2
  obtain ⟨U, hU⟩ := card_ne_zero.mp h1
  obtain ⟨hU, eU⟩ := mem_filter.mp hU
  have two : 1 < mult (G := G) x D y := by unfold defect at h2; omega
  obtain ⟨W, hW, hWU⟩ := exists_mem_ne two U
  obtain ⟨hW, eW⟩ := mem_filter.mp hW
  obtain ⟨j, hj, mW⟩ := mem_biUnion.mp hW
  rw [mem_range] at hj
  have := h.toGir.two_mul_sub_one_le_add hU mW (eU.trans eW.symm) (Ne.symm hWU)
  omega

/-! ### The predecessors of a vertex reached by a walk of length `D - 1` -/

/-- Let `U` be a walk of length `D - 1` from `x` to `y`. The other walks from `x` to `y` have
length `D`; their last but one vertices `w` are `B(x, y)` different neighbours of `y`, and each
`w` again has a walk of length `D - 1` from `x`, and `y` is one of its predecessors. -/
lemma predecessors (h : DefE G d D e) {x y : V} (h0 : walkNum G (D - 1) x y ≠ 0) :
    let P : V → Finset V := fun z =>
      ((nbw G x D).filter fun l => l.headD x = z).image fun W => W.tail.headD x
    #(P y) = defect G D x y ∧
      ∀ w ∈ P y, G.Adj w y ∧ walkNum G (D - 1) x w ≠ 0 ∧ defect G D x w ≠ 0 ∧ y ∈ P w := by
  intro P
  have hD := h.two_le
  obtain ⟨U, hU⟩ := card_ne_zero.mp h0
  obtain ⟨hU, eU⟩ := mem_filter.mp hU
  -- a walk of length `D` is a step after a walk of length `D - 1`
  have long : ∀ z, ∀ W ∈ (nbw G x D).filter (fun l => l.headD x = z), ∃ W', W = z :: W' ∧
      W' ∈ nbw G x (D - 1) ∧ G.Adj (W'.headD x) z := by
    intro z W hW
    obtain ⟨mW, eW⟩ := mem_filter.mp hW
    obtain ⟨u, W', rfl, hW', hadj, -⟩ := mem_nbw_succ.mp
      (show W ∈ nbw G x (D - 1 + 1) by rw [show D - 1 + 1 = D by omega]; exact mW)
    simp only [List.headD_cons] at eW
    subst eW
    exact ⟨W', rfl, hW', hadj⟩
  set S := (nbwLE G x D).filter fun l => l.headD x = y with hS
  have US : U ∈ S := mem_filter.mpr ⟨mem_nbwLE hU (by omega), eU⟩
  have lenU := length_of_mem_nbw hU
  -- the walks to `y` other than `U` are those of length `D`
  have other : S.erase U = (nbw G x D).filter fun l => l.headD x = y := by
    ext W
    constructor
    · intro hW
      obtain ⟨hne, hW⟩ := mem_erase.mp hW
      obtain ⟨hW, eW⟩ := mem_filter.mp hW
      obtain ⟨j, hj, mW⟩ := mem_biUnion.mp hW
      rw [mem_range] at hj
      have jD : j = D := by
        have := h.toGir.two_mul_sub_one_le_add hU mW (eU.trans eW.symm) (Ne.symm hne)
        omega
      exact mem_filter.mpr ⟨jD ▸ mW, eW⟩
    · intro hW
      obtain ⟨mW, eW⟩ := mem_filter.mp hW
      have lenW := length_of_mem_nbw mW
      refine mem_erase.mpr ⟨fun c => ?_, mem_filter.mpr ⟨mem_nbwLE mW le_rfl, eW⟩⟩
      rw [c] at lenW
      omega
  have card : #((nbw G x D).filter fun l => l.headD x = y) = defect G D x y := by
    have : #S = mult (G := G) x D y := rfl
    rw [← other, card_erase_of_mem US, this]; rfl
  have inj : Set.InjOn (fun W : List V => W.tail.headD x)
      ((nbw G x D).filter (fun l => l.headD x = y) : Set (List V)) := by
    intro W₁ h₁ W₂ h₂ he
    rw [mem_coe] at h₁ h₂
    obtain ⟨W₁', rfl, hW₁, -⟩ := long y W₁ h₁
    obtain ⟨W₂', rfl, hW₂, -⟩ := long y W₂ h₂
    have : W₁' = W₂' := by
      by_contra hne
      have := h.toGir.two_mul_sub_one_le_add hW₁ hW₂ he hne
      omega
    rw [this]
  refine ⟨by rw [show #(P y) = _ from card_image_of_injOn inj, card], fun w hw => ?_⟩
  obtain ⟨W, hW, ew⟩ := mem_image.mp hw
  obtain ⟨W', rfl, hW', hadj⟩ := long y W hW
  simp only [List.tail_cons] at ew
  rw [ew] at hadj
  have hUw : some w ≠ U.tail.head? := by
    intro c
    rcases U with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at c
    · simp at c
    · have hb' : b = w := by simpa using c.symm
      obtain ⟨u, l', e1, hl', -, -⟩ := mem_nbw_succ.mp
        (show a :: b :: r ∈ nbw G x (D - 2 + 1) by
          rw [show D - 2 + 1 = D - 1 by omega]; exact hU)
      obtain ⟨-, rfl⟩ := List.cons.inj e1
      have := h.toGir.two_mul_sub_one_le_add hW' hl' (by rw [ew, ← hb']; rfl) (by
        intro e2
        have l1 := length_of_mem_nbw hW'
        have l2 := length_of_mem_nbw hl'
        rw [e2] at l1
        omega)
      omega
  have ext : w :: U ∈ nbw G x D := by
    have : w :: U ∈ nbw G x (D - 1 + 1) :=
      mem_nbw_succ.mpr ⟨w, U, rfl, hU, eU.symm ▸ hadj.symm, hUw⟩
    rwa [show D - 1 + 1 = D by omega] at this
  have two : 2 ≤ mult (G := G) x D w := by
    refine two_le_mult (mem_nbwLE hW' (by omega)) (mem_nbwLE ext le_rfl) ?_ ew rfl
    intro e1
    have l1 := length_of_mem_nbw hW'
    have l2 := length_of_mem_nbw ext
    rw [e1] at l1
    omega
  refine ⟨hadj, card_ne_zero.mpr ⟨W', mem_filter.mpr ⟨hW', ew⟩⟩, by unfold defect; omega, ?_⟩
  exact mem_image.mpr ⟨w :: U, mem_filter.mpr ⟨ext, rfl⟩, by simpa using eU⟩

/-- The sum of `B(x, y)` over the `y` reached from `x` by a walk of length `D - 1` is even. -/
lemma even_row (h : DefE G d D e) (x : V) :
    Even (∑ y ∈ univ.filter (fun y => walkNum G (D - 1) x y ≠ 0 ∧ defect G D x y ≠ 0),
      defect G D x y) := by
  set Y := univ.filter (fun y => walkNum G (D - 1) x y ≠ 0 ∧ defect G D x y ≠ 0) with hY
  let P : V → Finset V := fun z =>
    ((nbw G x D).filter fun l => l.headD x = z).image fun W => W.tail.headD x
  have step : ∀ y ∈ Y, #(P y) = defect G D x y ∧ ∀ w ∈ P y, G.Adj w y ∧ w ∈ Y ∧ y ∈ P w := by
    intro y hy
    obtain ⟨-, h0, -⟩ := mem_filter.mp hy
    obtain ⟨c, rest⟩ := predecessors h h0
    refine ⟨c, fun w hw => ?_⟩
    obtain ⟨a, b1, b2, m⟩ := rest w hw
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, b1, b2⟩, m⟩
  let H : SimpleGraph V :=
    { Adj := fun y w => y ∈ Y ∧ w ∈ P y
      symm := ⟨fun y w hyw => ⟨((step y hyw.1).2 w hyw.2).2.1, ((step y hyw.1).2 w hyw.2).2.2⟩⟩
      loopless := ⟨fun y hy => G.irrefl ((step y hy.1).2 y hy.2).1⟩ }
  classical
  have degree : ∀ y, H.degree y = if y ∈ Y then defect G D x y else 0 := by
    intro y
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hy
    · rw [← (step y hy).1]
      congr 1
      ext w
      rw [mem_neighborFinset]
      exact ⟨fun c => c.2, fun c => ⟨hy, c⟩⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_neighborFinset] at hw
      exact hy hw.1
  have := H.sum_degrees_eq_twice_card_edges
  simp only [degree, sum_ite_mem, univ_inter] at this
  rw [this]
  exact even_two_mul _

/-- **`p ≤ 2 ⌊e/2⌋ n`.** -/
lemma p_le_even (h : DefE G d D e) : t1 G D (D - 1) ≤ (2 * (e / 2) : ℕ) * Fintype.card V := by
  have hD := h.two_le
  have row : ∀ x : V, ∑ y, walkNum G (D - 1) x y * defect G D x y ≤ 2 * (e / 2) := by
    intro x
    set Y := univ.filter (fun y => walkNum G (D - 1) x y ≠ 0 ∧ defect G D x y ≠ 0) with hY
    have one : ∀ y, walkNum G (D - 1) x y ≤ 1 := fun y => by
      have := walk_le_one h (show D - 1 < D by omega) x y
      simp only [walkMat, Matrix.of_apply] at this
      exact_mod_cast this
    have e1 : ∑ y, walkNum G (D - 1) x y * defect G D x y = ∑ y ∈ Y, defect G D x y := by
      rw [hY, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (one y) with c | c
      · simp [c]
      · by_cases hb : defect G D x y = 0
        · simp [hb]
        · simp [c, hb]
    have le : ∑ y ∈ Y, defect G D x y ≤ e :=
      (sum_le_sum_of_subset (subset_univ Y)).trans_eq (h.toReg.sum_defect x)
    have := even_row h x
    rw [← hY] at this
    obtain ⟨m, hm⟩ := this
    omega
  have e2 : t1 G D (D - 1) =
      ((∑ x : V, ∑ y, walkNum G (D - 1) x y * defect G D x y : ℕ) : ℝ) := by
    rw [t1, tr_mul_eq, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [def_symm y x, Nat.cast_mul]
    rfl
  rw [e2, ← Nat.cast_mul]
  have : ∑ x : V, ∑ y, walkNum G (D - 1) x y * defect G D x y ≤
      2 * (e / 2) * Fintype.card V := by
    refine (sum_le_sum fun x _ => row x).trans_eq ?_
    rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  exact_mod_cast this

/-- **`p ≤ m 1`.** -/
lemma p_le_m1 (h : DefE G d D e) : t1 G D (D - 1) ≤ t2 G D e 1 := by
  have hD := h.two_le
  have A1 : walkMat G ℝ 1 = G.adjMatrix ℝ := by
    rw [← aeval_wp h.regular ℝ 1]; simp [wp]
  have eM : t2 G D e 1 = (defectMatrix G ℝ D * G.adjMatrix ℝ * defectMatrix G ℝ D).trace := by
    rw [t2, Tm, A1, Matrix.mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul,
      G.trace_adjMatrix ℝ, smul_zero, sub_zero, ← Matrix.mul_assoc, trace_mul_cycle]
  rw [eM, t1, tr_mul_eq, tr_mul_eq]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [def_symm y x]
  have BA : (defectMatrix G ℝ D * G.adjMatrix ℝ) x y =
      ((∑ w ∈ G.neighborFinset y, defect G D x w : ℕ) : ℝ) := by
    rw [mul_adjMatrix_apply, Nat.cast_sum]
    rfl
  have B : defectMatrix G ℝ D x y = (defect G D x y : ℝ) := rfl
  rw [BA, B]
  by_cases h0 : walkNum G (D - 1) x y = 0
  · rw [show walkMat G ℝ (D - 1) x y = 0 by simp [walkMat, h0], zero_mul]
    positivity
  obtain ⟨card, rest⟩ := predecessors h h0
  have key : defect G D x y ≤ ∑ w ∈ G.neighborFinset y, defect G D x w := by
    set P := ((nbw G x D).filter fun l => l.headD x = y).image fun W => W.tail.headD x
    calc defect G D x y = ∑ _w ∈ P, 1 := by rw [← card, card_eq_sum_ones]
      _ ≤ ∑ w ∈ P, defect G D x w := by
          refine sum_le_sum fun w hw => ?_
          have := (rest w hw).2.2.1
          omega
      _ ≤ ∑ w ∈ G.neighborFinset y, defect G D x w := by
          refine sum_le_sum_of_subset fun w hw => ?_
          rw [mem_neighborFinset]
          exact (rest w hw).1.symm
  have one : walkMat G ℝ (D - 1) x y ≤ 1 := walk_le_one h (by omega) x y
  refine le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) one) ?_
  have : defect G D x y ≤ (∑ w ∈ G.neighborFinset y, defect G D x w) * defect G D x y := by
    rcases Nat.eq_zero_or_pos (defect G D x y) with hb | hb
    · rw [hb, mul_zero]
    · exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le hb key)
  exact_mod_cast this

/-! ### The bound -/

/-- The bound on `∑_{i<k} (c_i1 tr(F i B) + c_i2 m i + c_i3 r i)`: the smaller of the bound from
`p ≤ 2 ⌊e/2⌋ n` and the one that uses `p ≤ m 1` as well. -/
def budgetSmall (k e : ℕ) (n : ℤ) (c : Cert) : ℤ :=
  let H : ℤ := (2 * (e / 2) : ℕ) * n
  let R : ℤ := ((e : ℤ) ^ 2 - e) * n
  let cp : ℤ := max 0 (c.co (k - 1) 1)
  let c2 : ℤ := imax (fun i => c.co i 2) k
  let o : ℤ := imax (fun i => if i = 1 then 0 else c.co i 2) k
  let c12 : ℤ := c.co 1 2
  min (H * cp + R * c2) (max (R * o) (max (H * (cp + c12) + (R - H) * o) (H * cp + R * c12))) +
    (e : ℤ) * ((e : ℤ) - 1) ^ 2 * n * imax (fun i => c.co i 3) k

lemma budgetSmall_spec (h : DefE G d D e) (c : Cert) :
    ∑ i ∈ range D, ((c.co i 1 : ℝ) * t1 G D i + c.co i 2 * t2 G D e i +
      c.co i 3 * t3 G D e i) ≤ (budgetSmall D e (Fintype.card V) c : ℝ) := by
  have hD := h.two_le
  have hR := h.toReg
  have one : 1 ∈ range D := mem_range.mpr (by omega)
  set n := Fintype.card V with hn
  set p := t1 G D (D - 1) with hp
  have p0 : 0 ≤ p := tr_mul_nonneg (fun x y => walk_nonneg _ x y) fun x y => def_nonneg x y
  have pe := p_le_even h
  have pm := p_le_m1 h
  rw [← hn, ← hp] at pe
  rw [← hp] at pm
  have m0 : ∀ i, 0 ≤ t2 G D e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => T_nonneg hR x y
  have r0 : ∀ i, 0 ≤ t3 G D e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => R_nonneg hR h.defect_self x y
  have msum : ∑ i ∈ range D, t2 G D e i ≤ ((e : ℝ) ^ 2 - e) * n :=
    sum_trace_le h (fun x y => T_nonneg hR x y) (fun x y => T_symm x y) _ (T_row hR)
  have rsum : ∑ i ∈ range D, t3 G D e i ≤ (e : ℝ) * ((e : ℝ) - 1) ^ 2 * n :=
    sum_trace_le h (fun x y => R_nonneg hR h.defect_self x y) (fun x y => R_symm x y) _ (R_row hR)
  have only : ∑ i ∈ range D, (c.co i 1 : ℝ) * t1 G D i = c.co (D - 1) 1 * p := by
    rw [sum_eq_single (D - 1)]
    · intro i hi hne
      rw [mem_range] at hi
      rw [trace_walk_defect h (by omega), mul_zero]
    · intro c1; exact absurd (mem_range.mpr (by omega)) c1
  rw [sum_add_distrib, sum_add_distrib, only]
  set cp : ℤ := max 0 (c.co (D - 1) 1) with hcp
  set c2 : ℤ := imax (fun i => c.co i 2) D with hc2
  set o : ℤ := imax (fun i => if i = 1 then 0 else c.co i 2) D with ho
  set c3 : ℤ := imax (fun i => c.co i 3) D with hc3
  set H : ℤ := (2 * (e / 2) : ℕ) * n with hH
  set R : ℤ := ((e : ℤ) ^ 2 - e) * n with hRR
  have cp0 : (0 : ℝ) ≤ cp := by exact_mod_cast le_max_left 0 (c.co (D - 1) 1)
  have c20 : (0 : ℝ) ≤ c2 := by exact_mod_cast imax_nonneg (fun i => c.co i 2) D
  have o0 : (0 : ℝ) ≤ o := by
    exact_mod_cast imax_nonneg (fun i => if i = 1 then 0 else c.co i 2) D
  have c30 : (0 : ℝ) ≤ c3 := by exact_mod_cast imax_nonneg (fun i => c.co i 3) D
  have Hr : (H : ℝ) = (2 * (e / 2) : ℕ) * (n : ℝ) := by
    rw [hH, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have Rr : (R : ℝ) = ((e : ℝ) ^ 2 - e) * n := by rw [hRR]; push_cast; ring
  have part3 : ∑ i ∈ range D, (c.co i 3 : ℝ) * t3 G D e i ≤
      (e : ℝ) * ((e : ℝ) - 1) ^ 2 * n * c3 := by
    calc ∑ i ∈ range D, (c.co i 3 : ℝ) * t3 G D e i
        ≤ ∑ i ∈ range D, (c3 : ℝ) * t3 G D e i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (r0 i)
          exact_mod_cast le_imax (fun i => c.co i 3) (mem_range.mp hi)
      _ = c3 * ∑ i ∈ range D, t3 G D e i := by rw [mul_sum]
      _ ≤ c3 * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * n) := mul_le_mul_of_nonneg_left rsum c30
      _ = _ := by ring
  have p1 : (c.co (D - 1) 1 : ℝ) * p ≤ cp * p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 0 (c.co (D - 1) 1)) p0
  have pH : p ≤ H := by rw [Hr]; exact pe
  -- the first bound
  have A : (c.co (D - 1) 1 : ℝ) * p + ∑ i ∈ range D, (c.co i 2 : ℝ) * t2 G D e i ≤
      H * cp + R * c2 := by
    have part2 : ∑ i ∈ range D, (c.co i 2 : ℝ) * t2 G D e i ≤ c2 * R := by
      calc ∑ i ∈ range D, (c.co i 2 : ℝ) * t2 G D e i
          ≤ ∑ i ∈ range D, (c2 : ℝ) * t2 G D e i := by
            refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (m0 i)
            exact_mod_cast le_imax (fun i => c.co i 2) (mem_range.mp hi)
        _ = c2 * ∑ i ∈ range D, t2 G D e i := by rw [mul_sum]
        _ ≤ c2 * R := by rw [Rr]; exact mul_le_mul_of_nonneg_left msum c20
    have := mul_le_mul_of_nonneg_left pH cp0
    linarith
  -- the second bound
  have B : (c.co (D - 1) 1 : ℝ) * p + ∑ i ∈ range D, (c.co i 2 : ℝ) * t2 G D e i ≤
      max ((R : ℝ) * o) (max ((H : ℝ) * (cp + c.co 1 2) + (R - H) * o)
        ((H : ℝ) * cp + R * c.co 1 2)) := by
    have split := add_sum_erase (range D) (fun i => (c.co i 2 : ℝ) * t2 G D e i) one
    have split' := add_sum_erase (range D) (fun i => t2 G D e i) one
    have rest : ∑ i ∈ (range D).erase 1, (c.co i 2 : ℝ) * t2 G D e i ≤
        o * ∑ i ∈ (range D).erase 1, t2 G D e i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (m0 i)
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      have := le_imax (fun i => if i = 1 then 0 else c.co i 2) (mem_range.mp hi)
      rw [ite_eq_right hne] at this
      exact_mod_cast this
    set m1 := t2 G D e 1 with hm1
    set S := ∑ i ∈ (range D).erase 1, t2 G D e i with hS
    have hS1 : S ≤ R - m1 := by
      have := msum
      rw [← split', ← Rr] at this
      linarith
    have m1R : m1 ≤ R := by
      have : 0 ≤ S := sum_nonneg fun i _ => m0 i
      linarith
    have main : ∑ i ∈ range D, (c.co i 2 : ℝ) * t2 G D e i ≤ c.co 1 2 * m1 + o * (R - m1) := by
      rw [← split]
      have := mul_le_mul_of_nonneg_left hS1 o0
      linarith
    have q : (c.co (D - 1) 1 : ℝ) * p + ∑ i ∈ range D, (c.co i 2 : ℝ) * t2 G D e i ≤
        cp * p + o * R + (c.co 1 2 - o) * m1 := by linear_combination p1 + main
    rcases le_total (o : ℝ) (c.co 1 2) with s | s
    · refine le_trans q (le_trans ?_ (le_max_of_le_right (le_max_right _ _)))
      have a1 := mul_le_mul_of_nonneg_left m1R (sub_nonneg.mpr s)
      have a2 := mul_le_mul_of_nonneg_left pH cp0
      linear_combination a1 + a2
    · have a1 := mul_le_mul_of_nonpos_left pm (sub_nonpos.mpr s)
      have q' : (c.co (D - 1) 1 : ℝ) * p + ∑ i ∈ range D, (c.co i 2 : ℝ) * t2 G D e i ≤
          o * R + (cp + c.co 1 2 - o) * p := by linear_combination q + a1
      rcases le_total ((cp : ℝ) + c.co 1 2 - o) 0 with s' | s'
      · refine le_trans q' (le_trans ?_ (le_max_left _ _))
        have := mul_nonpos_of_nonpos_of_nonneg s' p0
        linarith
      · refine le_trans q' (le_trans ?_ (le_max_of_le_right (le_max_left _ _)))
        have := mul_le_mul_of_nonneg_left pH s'
        linear_combination this
  have both := le_min A B
  have cast : (budgetSmall D e n c : ℝ) =
      min ((H : ℝ) * cp + R * c2) (max ((R : ℝ) * o) (max ((H : ℝ) * (cp + c.co 1 2) +
        (R - H) * o) ((H : ℝ) * cp + R * c.co 1 2))) +
      (e : ℝ) * ((e : ℝ) - 1) ^ 2 * n * c3 := by
    simp only [budgetSmall, ← hcp, ← hc2, ← ho, ← hc3, ← hH, ← hRR]
    push_cast
    ring
  rw [cast]
  linarith

/-! ### The theorems -/

/-- Each certificate bounds a weighted count of the eigenvalues in the windows. -/
theorem cert_sum_small {k : ℕ} (h : DefE G d k e) {DW : ℤ} {win : List (ℤ × ℤ)}
    (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Cert,
        certOK d k e (Fintype.card V) (budgetSmall k e (Fintype.card V) c) DW win c = true →
          ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit :=
  cert_sum h.toReg h.defect_self
    (fun i hi => trace_walk h (by omega)) (budgetSmall k e (Fintype.card V))
    (budgetSmall_spec h) hw

def checkCert (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert) : Bool :=
  pairOK d k e ((moore d k : ℤ) - e) (budgetSmall k e ((moore d k : ℤ) - e)) DW win c₁ c₂

/-- **Exclusion by certificate**, `e ≤ d`. -/
theorem no_defE_of_cert {k : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (hc : checkCert d k e DW win c₁ c₂ = true) : ¬ DefE G d k e := by
  intro h
  have hn : (moore d k : ℤ) - e = Fintype.card V := by have := h.card; omega
  unfold checkCert at hc
  rw [hn] at hc
  refine not_pairOK hc fun hw => ?_
  obtain ⟨N, -, H⟩ := cert_sum_small h hw
  exact ⟨N, H⟩

end LeapsInBounds.Proofs.RegularWindow
