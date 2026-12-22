module

public import LeapsInBounds.Proofs.RegularMatrix
import Mathlib.Tactic

/-!
# Regular graphs of small defect: walks

`DefE G d D e`: `G` is connected and `d`-regular, every two vertices are within distance `D ≥ 2`,
and `G` has `M(d, D) - e` vertices with `e ≤ d`. A graph of maximum degree `d` and diameter at most
`D` of that order is `d`-regular if `d, D ≥ 3` (`DefE.of_hasDegreeDiameter`).

* `sum_defect`: `B = N - J` has row sums `e`, where `N(x, y)` counts the non-backtracking walks of
  length at most `D` from `x` to `y`.
* `unique_nbw`, `toGir`: walks of length at most `D - 1` are determined by their ends, because two
  different ones give `d + 1` vertices reached twice.
* `defect_self`: `B(x, x) = 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularGirth LeapsInBounds.Proofs.RegularDefectTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A `d`-regular graph of diameter at most `D` with `M(d, D) - e` vertices, `e ≤ d`, `D ≥ 2`. -/
structure DefE (G : SimpleGraph V) [DecidableRel G.Adj] (d D e : ℕ) : Prop where
  conn : G.Connected
  regular : G.IsRegularOfDegree d
  diam : ∀ x w, G.dist x w ≤ D
  card : Fintype.card V + e = moore d D
  e_le : e ≤ d
  two_le : 2 ≤ D

/-- A graph of maximum degree `d` and diameter at most `D` of order `M(d, D) - e` satisfies
`DefE` if `3 ≤ d`, `3 ≤ D` and `e ≤ d`. -/
theorem DefE.of_hasDegreeDiameter {d D e : ℕ} (h : DegreeDiameter.HasDegreeDiameter G d D)
    (hcard : Fintype.card V + e = moore d D) (he : e ≤ d) (hd : 3 ≤ d) (hD : 3 ≤ D) :
    DefE G d D e := by
  have hsum : d < ∑ j ∈ range D, (d - 1) ^ j := by
    have := sum_le_sum_of_subset (f := fun j => (d - 1) ^ j) (range_subset_range.mpr hD)
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at this
    have h2 : d - 1 ≤ (d - 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hM : 1 + d ≤ moore d D := by
    unfold moore
    have := Nat.mul_le_mul_left d (show 1 ≤ ∑ j ∈ range D, (d - 1) ^ j by omega)
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨fun u v => (h.2 u v).choose.reachable⟩,
    isRegularOfDegree_of_moore_lt h (by omega), fun x w => ?_, hcard, he, by omega⟩
  obtain ⟨p, hp⟩ := h.2 x w
  exact (dist_le p).trans hp

/-! ### Extending a walk to a neighbour of its end -/

/-- The walk `l` followed by the step to `v`, or `l` without its last step if that came
from `v`. -/
def stepTo (v : V) (l : List V) : List V := if l.tail.head? = some v then l.tail else v :: l

lemma no_back {x a b : V} {j : ℕ} {r : List V} (h : a :: b :: a :: r ∈ nbw G x j) : False := by
  rcases j with _ | j
  · rw [mem_nbw_zero] at h; simp at h
  · obtain ⟨u, l', e, -, -, hnb⟩ := mem_nbw_succ.mp h
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact hnb rfl

lemma eq_cons_of_mem {x : V} {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) :
    l = l.headD x :: l.tail := by
  rcases l with _ | ⟨a, r⟩
  · exact absurd rfl (ne_nil_of_mem_nbw hl)
  · rfl

lemma stepTo_mem {x v : V} {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hv : G.Adj (l.headD x) v) :
    (stepTo v l).headD x = v ∧ ∃ i ≤ j + 1, stepTo v l ∈ nbw G x i := by
  unfold stepTo
  split_ifs with h
  · rcases j with _ | j
    · rw [mem_nbw_zero.mp hl] at h; simp at h
    · obtain ⟨u, l', rfl, hl', -, -⟩ := mem_nbw_succ.mp hl
      simp only [List.tail_cons] at h ⊢
      refine ⟨?_, j, by omega, hl'⟩
      rcases l' with _ | ⟨a, r⟩
      · exact absurd rfl (ne_nil_of_mem_nbw hl')
      · simpa using h
  · exact ⟨rfl, j + 1, le_rfl, mem_nbw_succ.mpr ⟨v, l, rfl, hl, hv, Ne.symm h⟩⟩

/-- Walks with the same end and different last steps stay different after `stepTo`. -/
lemma stepTo_ne {x v y : V} {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (e₁ : l₁.headD x = y) (e₂ : l₂.headD x = y) (hne : l₁ ≠ l₂)
    (hp : l₁.tail.head? ≠ l₂.tail.head?) : stepTo v l₁ ≠ stepTo v l₂ := by
  have c₁ : l₁ = y :: l₁.tail := by rw [← e₁]; exact eq_cons_of_mem h₁
  have c₂ : l₂ = y :: l₂.tail := by rw [← e₂]; exact eq_cons_of_mem h₂
  intro e
  unfold stepTo at e
  split_ifs at e with a b b
  · exact hp (a.trans b.symm)
  · rw [e, c₂] at c₁
    exact no_back (c₁ ▸ h₁)
  · rw [← e, c₁] at c₂
    exact no_back (c₂ ▸ h₂)
  · exact hne (List.cons.inj e).2

namespace DefE

variable {d D e : ℕ} (h : DefE G d D e)
include h

theorem budget (x : V) (W : Finset V) : ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) ≤ e := by
  have := sum_mult_sub_one_le h.conn h.regular x D (h.diam x) W
  have := h.card
  omega

theorem budget_eq (x : V) : ∑ w, ((mult (G := G) x D w : ℤ) - 1) = e := by
  have := sum_mult_sub_one_eq (G := G) h.regular x D
  have := h.card
  omega

theorem one_le (x w : V) : 1 ≤ mult (G := G) x D w := one_le_mult h.conn (h.diam x w)

theorem mult_eq_defect_add_one (x y : V) : mult (G := G) x D y = defect G D x y + 1 := by
  have := h.one_le x y
  unfold defect; omega

/-- **The row sums of `B` are `e`.** -/
theorem sum_defect (x : V) : ∑ y, defect G D x y = e := by
  have := h.budget_eq x
  have c : ∀ y, ((mult (G := G) x D y : ℤ) - 1) = (defect G D x y : ℤ) := fun y => by
    rw [h.mult_eq_defect_add_one x y]; push_cast; ring
  rw [sum_congr rfl fun y _ => c y, ← Nat.cast_sum] at this
  exact_mod_cast this

/-- Walks of length at most `D - 1` from `x` with the same end are equal. -/
theorem unique_nbw (x : V) : ∀ (j₁ j₂ : ℕ) (l₁ l₂ : List V), l₁ ∈ nbw G x j₁ → l₂ ∈ nbw G x j₂ →
    j₁ + 1 ≤ D → j₂ + 1 ≤ D → l₁.headD x = l₂.headD x → l₁ = l₂ := by
  intro j₁
  induction j₁ using Nat.strong_induction_on with
  | _ j₁ ih =>
    intro j₂ l₁ l₂ h₁ h₂ hj₁ hj₂ he
    by_contra hne
    by_cases hp : l₁.tail.head? = l₂.tail.head?
    · -- same last step: cancel it
      rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
      · exact hne (by rw [mem_nbw_zero.mp h₁, mem_nbw_zero.mp h₂])
      · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₂
        rw [mem_nbw_zero.mp h₁, hs] at hp; simp at hp
      · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₁
        rw [mem_nbw_zero.mp h₂, hs] at hp; simp at hp
      · obtain ⟨u₁, l₁', rfl, hl₁, -, -⟩ := mem_nbw_succ.mp h₁
        obtain ⟨u₂, l₂', rfl, hl₂, -, -⟩ := mem_nbw_succ.mp h₂
        simp only [List.headD_cons] at he
        subst he
        simp only [List.tail_cons] at hp
        have hh : l₁'.headD x = l₂'.headD x := by
          rcases l₁' with _ | ⟨a, r⟩
          · exact absurd rfl (ne_nil_of_mem_nbw hl₁)
          · rcases l₂' with _ | ⟨b, r'⟩
            · exact absurd rfl (ne_nil_of_mem_nbw hl₂)
            · simpa using hp
        exact hne (by
          rw [ih j₁ (by omega) j₂ l₁' l₂' hl₁ hl₂ (by omega) (by omega) hh])
    · -- different last steps: the end and all its neighbours are reached twice
      set y := l₁.headD x with hy
      have two : ∀ v ∈ insert y (G.neighborFinset y), 2 ≤ mult (G := G) x D v := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact two_le_mult (mem_nbwLE h₁ (by omega)) (mem_nbwLE h₂ (by omega)) hne hy.symm
            he.symm
        · rw [mem_neighborFinset] at hv
          obtain ⟨a₁, i₁, hi₁, m₁⟩ := stepTo_mem h₁ (hy ▸ hv)
          obtain ⟨a₂, i₂, hi₂, m₂⟩ := stepTo_mem h₂ (he ▸ hv)
          exact two_le_mult (mem_nbwLE m₁ (by omega)) (mem_nbwLE m₂ (by omega))
            (stepTo_ne h₁ h₂ hy.symm he.symm hne hp) a₁ a₂
      have hb := h.budget x (insert y (G.neighborFinset y))
      have hc : #(insert y (G.neighborFinset y)) = d + 1 := by
        rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.regular.degree_eq]
      have : ((d : ℤ) + 1) ≤ ∑ w ∈ insert y (G.neighborFinset y),
          ((mult (G := G) x D w : ℤ) - 1) := by
        have := sum_le_sum (s := insert y (G.neighborFinset y)) (f := fun _ => (1 : ℤ))
          (g := fun w => (mult (G := G) x D w : ℤ) - 1) fun w hw => by
            have := two w hw; omega
        rw [sum_const, hc] at this
        simpa using this
      have := h.e_le
      omega

theorem unique (x : V) {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x (D - 1))
    (h₂ : l₂ ∈ nbwLE G x (D - 1)) (he : l₁.headD x = l₂.headD x) : l₁ = l₂ := by
  have hD := h.two_le
  obtain ⟨j₁, hj₁, m₁⟩ := mem_biUnion.mp h₁
  obtain ⟨j₂, hj₂, m₂⟩ := mem_biUnion.mp h₂
  rw [mem_range] at hj₁ hj₂
  exact h.unique_nbw x j₁ j₂ l₁ l₂ m₁ m₂ (by omega) (by omega) he

/-- So all the lemmas of `RegularGirth` apply. -/
theorem toGir : Gir G D :=
  ⟨h.conn, h.two_le, fun x _ _ h₁ h₂ he => h.unique x h₁ h₂ he⟩

/-- `B(x, x) = 0`. -/
theorem defect_self (x : V) : defect G D x x = 0 := by
  have hD := h.two_le
  have : mult (G := G) x D x ≤ 1 := by
    unfold mult
    refine card_le_one.mpr fun a ha b hb => ?_
    have only : ∀ l ∈ (nbwLE G x D).filter (fun l => l.headD x = x), l = [x] := by
      intro l hl
      obtain ⟨hl, c⟩ := mem_filter.mp hl
      obtain ⟨L, hL, m⟩ := mem_biUnion.mp hl
      rw [mem_range] at hL
      by_contra hne
      have := h.toGir.two_mul_sub_one_le_add (L₁ := 0) (mem_nbw_zero.mpr rfl) m
        (by rw [c]; rfl) (Ne.symm hne)
      omega
    rw [only a ha, only b hb]
  unfold defect; omega

end DefE

end LeapsInBounds.Proofs.RegularWindow
