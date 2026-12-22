module

public import LeapsInBounds.Proofs.RegularDefectTwo
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic

/-!
# The walk-count matrix commutes with the adjacency matrix

`N(x, y) = mult x k y` is the number of non-backtracking walks of length at most `k` from `x` to
`y`. It is symmetric (read a walk backwards), and in a regular graph it commutes with the
adjacency matrix: `∑_{z ~ x} N(z, y) = ∑_{w ~ y} N(x, w)`. In a defect-2 graph `N = J + B` where
`B = defect` is a symmetric matrix of natural numbers with all row sums `2`, and `B` commutes with
the adjacency matrix too.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWalks

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

variable (G) in
/-- The number of non-backtracking walks of length exactly `i` from `x` to `y`. -/
noncomputable def walkNum (i : ℕ) (x y : V) : ℕ := #((nbw G x i).filter fun l => l.headD x = y)

/-- Reading walks backwards. -/
lemma walkNum_comm (i : ℕ) (x y : V) : walkNum G i x y = walkNum G i y x := by
  unfold walkNum
  have key : ∀ a b : V, ∀ l ∈ (nbw G a i).filter (fun l => l.headD a = b),
      l.reverse ∈ (nbw G b i).filter (fun l => l.headD b = a) := by
    intro a b l hl
    obtain ⟨hm, rfl⟩ := mem_filter.mp hl
    obtain ⟨h1, h2⟩ := reverse_mem_nbw hm
    refine mem_filter.mpr ⟨h1, ?_⟩
    have hne := ne_nil_of_mem_nbw h1
    rcases hr : l.reverse with _ | ⟨c, r⟩
    · exact absurd hr hne
    · rw [hr] at h2; simpa using h2
  exact card_bij' (fun l _ => l.reverse) (fun l _ => l.reverse) (key x y) (key y x)
    (fun l _ => List.reverse_reverse l) (fun l _ => List.reverse_reverse l)

/-- A walk of length `i + 1` followed by any step is a walk of length `i + 2`, or a walk of length
`i` followed by a step out and back. -/
lemma sum_walkNum_succ (hreg : G.IsRegularOfDegree d) (i : ℕ) (x y : V) :
    ∑ w ∈ G.neighborFinset y, walkNum G (i + 1) x w =
      walkNum G (i + 2) x y + (if i = 0 then d else d - 1) * walkNum G i x y := by
  set S := (nbw G x (i + 1)).filter fun l => G.Adj (l.headD x) y with hS
  have hsum : ∑ w ∈ G.neighborFinset y, walkNum G (i + 1) x w = #S := by
    rw [card_eq_sum_card_fiberwise (f := fun l : List V => l.headD x) (t := G.neighborFinset y)]
    · refine sum_congr rfl fun w hw => ?_
      unfold walkNum
      congr 1
      rw [hS, filter_filter]
      refine filter_congr fun l _ => ⟨fun e => ⟨?_, e⟩, fun e => e.2⟩
      rw [e]; exact ((mem_neighborFinset _ _ _).mp hw).symm
    · intro l hl
      have := (mem_filter.mp hl).2
      simpa using this.symm
  have h1 : #(S.filter fun l => some y ≠ l.tail.head?) = walkNum G (i + 2) x y := by
    refine card_bij (fun l _ => y :: l) (fun l hl => ?_) (fun a _ b _ e => (List.cons.inj e).2)
      (fun m hm => ?_)
    · obtain ⟨hl, hnb⟩ := mem_filter.mp hl
      obtain ⟨hl, hadj⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_nbw_succ.mpr ⟨y, l, rfl, hl, hadj, hnb⟩, rfl⟩
    · obtain ⟨hm, hy⟩ := mem_filter.mp hm
      obtain ⟨u, l, rfl, hl, hadj, hnb⟩ := mem_nbw_succ.mp hm
      simp only [List.headD_cons] at hy
      subst hy
      exact ⟨l, mem_filter.mpr ⟨mem_filter.mpr ⟨hl, hadj⟩, hnb⟩, rfl⟩
  have h2 : #(S.filter fun l => ¬ some y ≠ l.tail.head?) =
      (if i = 0 then d else d - 1) * walkNum G i x y := by
    have e : (S.filter fun l => ¬ some y ≠ l.tail.head?) =
        ((nbw G x i).filter fun l => l.headD x = y).biUnion fun l =>
          ((G.neighborFinset (l.headD x)).filter fun u => some u ≠ l.tail.head?).image
            fun u => u :: l := by
      ext m
      simp only [hS, mem_filter, mem_biUnion, mem_image, mem_neighborFinset, not_not]
      constructor
      · rintro ⟨⟨hm, hadj⟩, hy⟩
        obtain ⟨u, l, rfl, hl, hadj', hnb⟩ := mem_nbw_succ.mp hm
        rw [List.tail_cons] at hy
        refine ⟨l, ⟨hl, ?_⟩, u, ⟨hadj', hnb⟩, rfl⟩
        rcases l with _ | ⟨a, r⟩
        · exact absurd rfl (ne_nil_of_mem_nbw hl)
        · simpa using hy.symm
      · rintro ⟨l, ⟨hl, hy⟩, u, ⟨hadj, hnb⟩, rfl⟩
        refine ⟨⟨mem_nbw_succ.mpr ⟨u, l, rfl, hl, hadj, hnb⟩, ?_⟩, ?_⟩
        · rw [List.headD_cons, ← hy]; exact hadj.symm
        · rw [List.tail_cons]
          rcases l with _ | ⟨a, r⟩
          · exact absurd rfl (ne_nil_of_mem_nbw hl)
          · simpa using hy.symm
    rw [e, card_biUnion]
    · unfold walkNum
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun l hl => ?_
      rw [card_image_of_injective _ (fun a b h => by simpa using h),
        card_filter_ext hreg (mem_filter.mp hl).1]
    · intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w h₁ h₂
      simp only [mem_image] at h₁ h₂
      obtain ⟨u₁, -, rfl⟩ := h₁
      obtain ⟨u₂, -, h⟩ := h₂
      exact hne (List.cons.inj h).2.symm
  rw [hsum, ← h1, ← h2, card_filter_add_card_filter_not]

lemma walkNum_one (x y : V) : walkNum G 1 x y = if G.Adj x y then 1 else 0 := by
  unfold walkNum
  have mem : ∀ l, l ∈ nbw G x 1 ↔ ∃ u, l = [u, x] ∧ G.Adj x u := by
    intro l
    rw [mem_nbw_succ]
    constructor
    · rintro ⟨u, l', rfl, hl', hadj, -⟩
      rw [mem_nbw_zero.mp hl'] at hadj ⊢
      exact ⟨u, rfl, hadj⟩
    · rintro ⟨u, rfl, hadj⟩
      exact ⟨u, [x], rfl, mem_nbw_zero.mpr rfl, hadj, by simp⟩
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨[y, x], ?_⟩
    ext l
    rw [mem_filter, mem, mem_singleton]
    constructor
    · rintro ⟨⟨u, rfl, -⟩, e⟩
      simp only [List.headD_cons] at e
      rw [e]
    · rintro rfl
      exact ⟨⟨y, rfl, h⟩, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro l hl e
    obtain ⟨u, rfl, hadj⟩ := (mem l).mp hl
    simp only [List.headD_cons] at e
    exact h (e ▸ hadj)

lemma sum_walkNum_zero (x y : V) :
    ∑ w ∈ G.neighborFinset y, walkNum G 0 x w = walkNum G 1 x y := by
  have h0 : ∀ w, walkNum G 0 x w = if x = w then 1 else 0 := by
    intro w
    unfold walkNum
    split_ifs with h
    · rw [filter_true_of_mem, show nbw G x 0 = {[x]} from rfl, card_singleton]
      intro l hl
      rw [mem_nbw_zero.mp hl]; exact h
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro l hl e
      rw [mem_nbw_zero.mp hl] at e
      exact h e
  rw [sum_congr rfl fun w _ => h0 w, sum_ite_eq, walkNum_one]
  simp only [mem_neighborFinset, adj_comm]

/-- In a regular graph the walk counts of each length commute with adjacency. -/
theorem walkNum_commute (hreg : G.IsRegularOfDegree d) (i : ℕ) (x y : V) :
    ∑ z ∈ G.neighborFinset x, walkNum G i z y = ∑ w ∈ G.neighborFinset y, walkNum G i x w := by
  rw [sum_congr rfl fun z _ => walkNum_comm i z y]
  rcases i with _ | i
  · rw [sum_walkNum_zero, sum_walkNum_zero, walkNum_comm]
  · rw [sum_walkNum_succ hreg, sum_walkNum_succ hreg, walkNum_comm (i + 2), walkNum_comm i y x]

/-- `N(x, y)` is the sum of the walk counts of the lengths `0, …, D`. -/
lemma mult_eq_sum_walkNum (x : V) (D : ℕ) (y : V) :
    mult (G := G) x D y = ∑ i ∈ range (D + 1), walkNum G i x y := by
  unfold mult nbwLE walkNum
  rw [filter_biUnion, card_biUnion]
  intro i _ k _ hik
  rw [Function.onFun, Finset.disjoint_left]
  intro l hi hk
  have h1 := length_of_mem_nbw (mem_filter.mp hi).1
  have h2 := length_of_mem_nbw (mem_filter.mp hk).1
  exact hik (by omega)

/-- **`N` is symmetric.** -/
theorem mult_symm (D : ℕ) (x y : V) : mult (G := G) x D y = mult (G := G) y D x := by
  rw [mult_eq_sum_walkNum, mult_eq_sum_walkNum]
  exact sum_congr rfl fun i _ => walkNum_comm i x y

/-- **`A N = N A`** in a regular graph. -/
theorem mult_commute (hreg : G.IsRegularOfDegree d) (D : ℕ) (x y : V) :
    ∑ z ∈ G.neighborFinset x, mult (G := G) z D y =
      ∑ w ∈ G.neighborFinset y, mult (G := G) x D w := by
  simp only [mult_eq_sum_walkNum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => walkNum_commute hreg i x y

end LeapsInBounds.Proofs.RegularWalks

namespace LeapsInBounds.Proofs.RegularDefectTwo

open SimpleGraph Finset Matrix LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularGirth

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- `B(x, y) = N(x, y) - 1`: the number of extra walks of length at most `D` from `x` to `y`. -/
noncomputable def defect (D : ℕ) (x y : V) : ℕ := mult (G := G) x D y - 1

theorem defect_symm (D : ℕ) (x y : V) : defect G D x y = defect G D y x := by
  unfold defect; rw [mult_symm]

variable (G) in
/-- `B` as a matrix. -/
noncomputable def defectMatrix (R : Type*) [NatCast R] (D : ℕ) : Matrix V V R :=
  Matrix.of fun x y => (defect G D x y : R)

theorem defectMatrix_isSymm (R : Type*) [NatCast R] (D : ℕ) : (defectMatrix G R D).IsSymm := by
  ext x y
  exact congrArg Nat.cast (defect_symm D y x)

namespace Def2

variable {d D : ℕ} (h : Def2 G d D)
include h

/-- `N = B + 1`. -/
theorem mult_eq_defect_add_one (x y : V) : mult (G := G) x D y = defect G D x y + 1 := by
  have := h.one_le x y
  unfold defect; omega

/-- **The row sums of `B` are `2`.** -/
theorem sum_defect (x : V) : ∑ y, defect G D x y = 2 := by
  have := h.budget_eq x
  have e : ∀ y, ((mult (G := G) x D y : ℤ) - 1) = (defect G D x y : ℤ) := fun y => by
    rw [h.mult_eq_defect_add_one x y]; push_cast; ring
  rw [sum_congr rfl fun y _ => e y, ← Nat.cast_sum] at this
  exact_mod_cast this

/-- **`A B = B A`**, as sums over neighbours. -/
theorem defect_commute (x y : V) :
    ∑ z ∈ G.neighborFinset x, defect G D z y = ∑ w ∈ G.neighborFinset y, defect G D x w := by
  have key := mult_commute (G := G) h.regular D x y
  simp only [h.mult_eq_defect_add_one, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    card_neighborFinset_eq_degree, h.regular.degree_eq] at key
  omega

/-- **`A B = B A`**, as matrices. -/
theorem adjMatrix_mul_defectMatrix (R : Type*) [Semiring R] :
    G.adjMatrix R * defectMatrix G R D = defectMatrix G R D * G.adjMatrix R := by
  ext x y
  rw [adjMatrix_mul_apply, mul_adjMatrix_apply]
  simp only [defectMatrix, Matrix.of_apply]
  rw [← Nat.cast_sum, ← Nat.cast_sum, h.defect_commute x y]

/-- **Two walks, any lengths.** Two different non-backtracking walks with the same two endpoints
have total length at least `2D - 1`. -/
theorem two_mul_sub_one_le_add {v : V} {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G v L₁)
    (h₂ : W₂ ∈ nbw G v L₂) (he : W₁.headD v = W₂.headD v) (hne : W₁ ≠ W₂) :
    2 * D - 1 ≤ L₁ + L₂ :=
  h.toGir.two_mul_sub_one_le_add h₁ h₂ he hne

/-- `B(x, x) = 0`. -/
theorem defect_self (x : V) : defect G D x x = 0 := by
  have hD := h.two_le
  have : mult (G := G) x D x ≤ 1 := by
    unfold mult
    refine card_le_one.mpr fun a ha b hb => ?_
    have only : ∀ l ∈ (nbwLE G x D).filter (fun l => l.headD x = x), l = [x] := by
      intro l hl
      obtain ⟨hl, e⟩ := mem_filter.mp hl
      obtain ⟨L, hL, m⟩ := mem_biUnion.mp hl
      rw [mem_range] at hL
      by_contra hne
      have := h.two_mul_sub_one_le_add (L₁ := 0) (mem_nbw_zero.mpr rfl) m (by rw [e]; rfl)
        (Ne.symm hne)
      omega
    rw [only a ha, only b hb]
  unfold defect; omega

/-- `B(x, y) = 0` for adjacent `x`, `y`, if `D ≥ 3`. -/
theorem defect_adj (hD : 3 ≤ D) {x y : V} (hxy : G.Adj x y) : defect G D x y = 0 := by
  have : mult (G := G) x D y ≤ 1 := by
    unfold mult
    refine card_le_one.mpr fun a ha b hb => ?_
    have step : [y, x] ∈ nbw G x 1 :=
      mem_nbw_succ.mpr ⟨y, [x], rfl, mem_nbw_zero.mpr rfl, by simpa using hxy, by simp⟩
    have only : ∀ l ∈ (nbwLE G x D).filter (fun l => l.headD x = y), l = [y, x] := by
      intro l hl
      obtain ⟨hl, e⟩ := mem_filter.mp hl
      obtain ⟨L, hL, m⟩ := mem_biUnion.mp hl
      rw [mem_range] at hL
      by_contra hne
      have := h.two_mul_sub_one_le_add step m (by rw [e]; rfl) (Ne.symm hne)
      omega
    rw [only a ha, only b hb]
  unfold defect; omega

end Def2

end LeapsInBounds.Proofs.RegularDefectTwo
