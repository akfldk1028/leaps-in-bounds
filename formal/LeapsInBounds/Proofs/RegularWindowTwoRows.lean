module

public import LeapsInBounds.Proofs.RegularWindowTwoGirth
import Mathlib.Tactic

/-!
# Regular graphs of defect less than `2d`: the rows

`Reg G d k e` with `k ≥ 4`, `e < 2d`. Fix a vertex `x`, let `f i y = walkNum G i x y` be the number
of non-backtracking walks of length `i` from `x` to `y` and `b y = defect G k x y`, so that
`b y + 1 = f 0 y + … + f k y`. By the girth, `f 0, …, f (k-2)` take the values `0, 1` and at most one
of `f 0 y, …, f (k-1) y` is positive.

* `le_two`: `f (k-1) y ≤ 2`. Three walks would reach `y` and its `d` neighbours three times.
* `antipode_unique`: `f (k-1) y = 2` for at most one `y`. Two such vertices and their neighbours are
  at least `2d` vertices, and all are reached twice.
* `sum_two`: `∑ y, f (k-2) y * b y` is `2` if there is such a `y`, and `0` otherwise.
* `sum_one_le`: `∑ y, f (k-1) y * b y ≤ 2e - 2d` if there is such a `y`.

The last two follow from `∑_{w ~ y} f (i+1) w = f (i+2) y + (d-1) f i y`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-! ### Walk numbers and girth -/

namespace LongPairs

variable {g : ℕ} (P : LongPairs G g)
include P

lemma le_add {i j : ℕ} {x y : V} (hi : 1 ≤ walkNum G i x y) (hj : 1 ≤ walkNum G j x y)
    (hij : i ≠ j) : g ≤ i + j := by
  obtain ⟨U, hU⟩ := card_pos.mp hi
  obtain ⟨W, hW⟩ := card_pos.mp hj
  obtain ⟨mU, eU⟩ := mem_filter.mp hU
  obtain ⟨mW, eW⟩ := mem_filter.mp hW
  refine P x i j U W mU mW (eU.trans eW.symm) fun c => hij ?_
  have h1 := length_of_mem_nbw mU
  have h2 := length_of_mem_nbw mW
  rw [c] at h1; omega

lemma le_two_mul {i : ℕ} {x y : V} (hi : 2 ≤ walkNum G i x y) : g ≤ i + i := by
  obtain ⟨U, hU, W, hW, hne⟩ := one_lt_card.mp hi
  obtain ⟨mU, eU⟩ := mem_filter.mp hU
  obtain ⟨mW, eW⟩ := mem_filter.mp hW
  exact P x i i U W mU mW (eU.trans eW.symm) hne

/-- Two walks of total length at most `g + 1` have different last steps. -/
lemma last_ne {x : V} {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁) (h₂ : W₂ ∈ nbw G x L₂)
    (he : W₁.headD x = W₂.headD x) (hne : W₁ ≠ W₂) (hL : L₁ + L₂ ≤ g + 1) :
    W₁.tail.head? ≠ W₂.tail.head? := by
  intro hp
  rcases L₁ with _ | j₁ <;> rcases L₂ with _ | j₂
  · exact hne (by rw [mem_nbw_zero.mp h₁, mem_nbw_zero.mp h₂])
  · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₂
    rw [mem_nbw_zero.mp h₁, hs] at hp; simp at hp
  · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₁
    rw [mem_nbw_zero.mp h₂, hs] at hp; simp at hp
  · obtain ⟨u₁, l₁, rfl, hl₁, -, -⟩ := mem_nbw_succ.mp h₁
    obtain ⟨u₂, l₂, rfl, hl₂, -, -⟩ := mem_nbw_succ.mp h₂
    simp only [List.headD_cons] at he
    subst he
    simp only [List.tail_cons] at hp
    have hh : l₁.headD x = l₂.headD x := by
      rcases l₁ with _ | ⟨a, r⟩
      · exact absurd rfl (ne_nil_of_mem_nbw hl₁)
      · rcases l₂ with _ | ⟨b, r'⟩
        · exact absurd rfl (ne_nil_of_mem_nbw hl₂)
        · simpa using hp
    have := P x j₁ j₂ l₁ l₂ hl₁ hl₂ hh (fun c => hne (by rw [c]))
    omega

/-- No closed walks. -/
lemma walkNum_self {i : ℕ} (h1 : 1 ≤ i) (hi : i < g) (x : V) : walkNum G i x x = 0 := by
  by_contra hne
  have := P.le_add (i := 0) (j := i) (x := x) (y := x) (by rw [walkNum_zero]; simp) (by omega)
    (by omega)
  omega

/-- No triangles and no `4`-cycles: two vertices have at most one common neighbour, and none if
they are adjacent. So the closed neighbourhoods of two vertices cover `2d` vertices. -/
lemma two_d_le (hg : 5 ≤ g) (hreg : G.IsRegularOfDegree d) {p q : V} (hpq : p ≠ q) :
    2 * d ≤ #(insert p (G.neighborFinset p) ∪ insert q (G.neighborFinset q)) := by
  have one : ∀ {a b : V}, G.Adj a b → [b, a] ∈ nbw G a 1 := fun {a b} hz =>
    mem_nbw_succ.mpr ⟨b, [a], rfl, mem_nbw_zero.mpr rfl, by simpa using hz, by simp⟩
  have two : ∀ {z}, G.Adj p z → G.Adj z q → [q, z, p] ∈ nbw G p 2 := fun {z} h1 h2 =>
    mem_nbw_succ.mpr ⟨q, _, rfl, one h1, by simpa using h2, by simpa using hpq.symm⟩
  have cp : #(G.neighborFinset p) = d := by rw [card_neighborFinset_eq_degree, hreg.degree_eq]
  have cq : #(G.neighborFinset q) = d := by rw [card_neighborFinset_eq_degree, hreg.degree_eq]
  have ui := card_union_add_card_inter (G.neighborFinset p) (G.neighborFinset q)
  by_cases adj : G.Adj p q
  · have : #(G.neighborFinset p ∩ G.neighborFinset q) = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
      have := P p 1 2 _ _ (one adj) (two hz.1 hz.2.symm) rfl (by simp)
      omega
    have sub : G.neighborFinset p ∪ G.neighborFinset q ⊆
        insert p (G.neighborFinset p) ∪ insert q (G.neighborFinset q) :=
      union_subset_union (subset_insert _ _) (subset_insert _ _)
    have := card_le_card sub
    omega
  · have : #(G.neighborFinset p ∩ G.neighborFinset q) ≤ 1 := by
      refine card_le_one.mpr fun z hz z' hz' => ?_
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz hz'
      by_contra hne
      have := P p 2 2 _ _ (two hz.1 hz.2.symm) (two hz'.1 hz'.2.symm) rfl (by simp [hne])
      omega
    have sub : insert p (G.neighborFinset p ∪ G.neighborFinset q) ⊆
        insert p (G.neighborFinset p) ∪ insert q (G.neighborFinset q) := by
      intro z hz
      simp only [mem_insert, mem_union] at hz ⊢
      tauto
    have := card_le_card sub
    rw [card_insert_of_notMem (by simpa using fun c => adj c.symm)] at this
    omega

end LongPairs

variable (G) in
/-- The number of vertices `p` with two walks of length `k - 1` from `x` to `p`. -/
noncomputable def ant (k : ℕ) (x : V) : ℕ :=
  #(univ.filter fun p => 2 ≤ walkNum G (k - 1) x p)

lemma sum_walkNum (i : ℕ) (x : V) : ∑ y, walkNum G i x y = #(nbw G x i) :=
  (card_eq_sum_card_fiberwise (f := fun l : List V => l.headD x) (t := univ)
    (fun _ _ => mem_univ _)).symm

/-- Summation over the edges, from either side. -/
lemma sum_mul_nbr (a b : V → ℕ) : ∑ y, a y * ∑ w ∈ G.neighborFinset y, b w =
    ∑ w, b w * ∑ y ∈ G.neighborFinset w, a y := by
  simp only [mul_sum, neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  by_cases c : G.Adj w y
  · rw [ite_eq_left c, ite_eq_left c.symm, mul_comm]
  · rw [ite_eq_right c, ite_eq_right fun a => c a.symm, mul_zero, mul_zero]

/-! ### At most one antipode, with exactly two walks -/

section rows

variable (h : Reg G d k e) (hk : 4 ≤ k) (he : e < 2 * d)
include h hk he

/-- Two walks of length `k - 1` to `y`: then `y` and its neighbours are reached twice. -/
lemma one_le_defect_of_two {x y : V} (hy : 2 ≤ walkNum G (k - 1) x y) :
    ∀ v ∈ insert y (G.neighborFinset y), 1 ≤ defect G k x v := by
  have P := h.longPairs hk he
  obtain ⟨U, hU, W, hW, hne⟩ := one_lt_card.mp hy
  obtain ⟨mU, eU⟩ := mem_filter.mp hU
  obtain ⟨mW, eW⟩ := mem_filter.mp hW
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact one_le_defect mU mW (by omega) (by omega) hne eU eW
  · rw [mem_neighborFinset] at hv
    exact one_le_defect_nbr mU mW (by omega) (by omega) eU eW
      (P.last_ne mU mW (eU.trans eW.symm) hne (by omega)) hv

/-- **At most two walks of length `k - 1`** with the same ends. -/
lemma le_two (x y : V) : walkNum G (k - 1) x y ≤ 2 := by
  have P := h.longPairs hk he
  by_contra hy
  obtain ⟨U₁, h₁, U₂, h₂, U₃, h₃, n₁₂, n₁₃, n₂₃⟩ := two_lt_card.mp (not_le.mp hy)
  obtain ⟨m₁, e₁⟩ := mem_filter.mp h₁
  obtain ⟨m₂, e₂⟩ := mem_filter.mp h₂
  obtain ⟨m₃, e₃⟩ := mem_filter.mp h₃
  have p₁₂ := P.last_ne m₁ m₂ (e₁.trans e₂.symm) n₁₂ (by omega)
  have p₁₃ := P.last_ne m₁ m₃ (e₁.trans e₃.symm) n₁₃ (by omega)
  have p₂₃ := P.last_ne m₂ m₃ (e₂.trans e₃.symm) n₂₃ (by omega)
  have key := h.sum_le x (insert y (G.neighborFinset y)) (fun _ => 2) (by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact two_le_defect m₁ m₂ m₃ (by omega) (by omega) (by omega) n₁₂ n₁₃ n₂₃ e₁ e₂ e₃
    · rw [mem_neighborFinset] at hv
      obtain ⟨a₁, j₁, hj₁, s₁⟩ := stepTo_mem m₁ (e₁ ▸ hv)
      obtain ⟨a₂, j₂, hj₂, s₂⟩ := stepTo_mem m₂ (e₂ ▸ hv)
      obtain ⟨a₃, j₃, hj₃, s₃⟩ := stepTo_mem m₃ (e₃ ▸ hv)
      exact two_le_defect s₁ s₂ s₃ (by omega) (by omega) (by omega)
        (stepTo_ne m₁ m₂ e₁ e₂ n₁₂ p₁₂) (stepTo_ne m₁ m₃ e₁ e₃ n₁₃ p₁₃)
        (stepTo_ne m₂ m₃ e₂ e₃ n₂₃ p₂₃) a₁ a₂ a₃)
  rw [sum_const, card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
    h.regular.degree_eq, smul_eq_mul] at key
  omega

/-- **At most one antipode.** -/
lemma antipode_unique {x p q : V} (hp : 2 ≤ walkNum G (k - 1) x p)
    (hq : 2 ≤ walkNum G (k - 1) x q) : p = q := by
  by_contra hne
  have := (h.longPairs hk he).two_d_le (by omega) h.regular hne
  have := h.card_le x _ fun v hv => (mem_union.mp hv).elim
    (one_le_defect_of_two h hk he hp v) (one_le_defect_of_two h hk he hq v)
  omega

/-! ### The entries of a row of `B` -/

lemma defect_add_one (x y : V) :
    defect G k x y + 1 = ∑ i ∈ range (k + 1), walkNum G i x y := by
  rw [← h.mult_eq_defect_add_one, mult_eq_sum_walkNum]

/-- A vertex at distance `i ≤ k - 2` is reached by one walk of length less than `k`. -/
lemma defect_eq {i : ℕ} (hi : i + 2 ≤ k) {x y : V} (hy : 1 ≤ walkNum G i x y) :
    walkNum G i x y = 1 ∧ defect G k x y = walkNum G k x y := by
  have P := h.longPairs hk he
  have key := defect_add_one h hk he x y
  rw [sum_range_succ, sum_eq_single_of_mem i (mem_range.mpr (by omega)) fun j hj hji => by
    rw [mem_range] at hj
    by_contra c
    have := P.le_add hy (Nat.one_le_iff_ne_zero.mpr c) (Ne.symm hji)
    omega] at key
  have : ¬ 2 ≤ walkNum G i x y := fun c => by have := P.le_two_mul c; omega
  omega

/-- A vertex at distance at most `k - 3` is reached once. -/
lemma defect_eq_zero {i : ℕ} (hi : i + 3 ≤ k) {x y : V} (hy : 1 ≤ walkNum G i x y) :
    defect G k x y = 0 := by
  rw [(defect_eq h hk he (by omega) hy).2]
  by_contra c
  have := (h.longPairs hk he).le_add hy (Nat.one_le_iff_ne_zero.mpr c) (by omega)
  omega

/-- `F 0 + … + F (k-1) ≤ 1`, except for the antipode. -/
lemma sum_walkNum_le (x y : V) : ∑ i ∈ range k, walkNum G i x y ≤ 1 ∨
    (walkNum G (k - 1) x y = 2 ∧ ∑ i ∈ range k, walkNum G i x y = 2) := by
  have P := h.longPairs hk he
  by_cases c : ∃ i ∈ range k, walkNum G i x y ≠ 0
  · obtain ⟨i, hi, ci⟩ := c
    have hi' := mem_range.mp hi
    have : ∑ j ∈ range k, walkNum G j x y = walkNum G i x y :=
      sum_eq_single_of_mem i hi fun j hj hji => by
        rw [mem_range] at hj
        by_contra c
        have := P.le_add (Nat.one_le_iff_ne_zero.mpr ci) (Nat.one_le_iff_ne_zero.mpr c)
          (Ne.symm hji)
        omega
    rw [this]
    by_cases c2 : 2 ≤ walkNum G i x y
    · have := P.le_two_mul c2
      obtain rfl : i = k - 1 := by omega
      have := le_two h hk he x y
      omega
    · omega
  · push Not at c
    rw [sum_eq_zero c]; omega

/-- `f (k-2) y + f (k-1) y + f k y ≤ b y + 1`. -/
lemma le_defect_add_one (x y : V) :
    walkNum G (k - 2) x y + walkNum G (k - 1) x y + walkNum G k x y ≤ defect G k x y + 1 := by
  rw [defect_add_one h hk he x y]
  have sub : ({k - 2, k - 1, k} : Finset ℕ) ⊆ range (k + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]; omega
  have := sum_le_sum_of_subset (f := fun i => walkNum G i x y) sub
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at this
  omega

/-! ### The two row sums -/

/-- `∑_y f (k-2) y * f k y = ∑_y f (k-1) y * (f (k-1) y - 1)`: move the last step of the walk of
length `k` to the other walk. -/
lemma sum_mul_walkNum (x : V) : ∑ y, walkNum G (k - 2) x y * walkNum G k x y =
    ∑ y, walkNum G (k - 1) x y * (walkNum G (k - 1) x y - 1) := by
  have P := h.longPairs hk he
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 + 3 := ⟨k - 4, by omega⟩
  have r1 : ∀ y, ∑ w ∈ G.neighborFinset y, walkNum G (i + 3) x w =
      walkNum G (i + 4) x y + (d - 1) * walkNum G (i + 2) x y := fun y => by
    have := sum_walkNum_succ h.regular (i + 2) x y
    rwa [ite_eq_right (by omega)] at this
  have r2 : ∀ w, ∑ y ∈ G.neighborFinset w, walkNum G (i + 2) x y =
      walkNum G (i + 3) x w + (d - 1) * walkNum G (i + 1) x w := fun w => by
    have := sum_walkNum_succ h.regular (i + 1) x w
    rwa [ite_eq_right (by omega)] at this
  have e1 := sum_mul_nbr (G := G) (walkNum G (i + 2) x) (walkNum G (i + 3) x)
  simp only [r1, r2, mul_add, sum_add_distrib] at e1
  have z : ∑ y, walkNum G (i + 3) x y * ((d - 1) * walkNum G (i + 1) x y) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    by_contra c
    rw [mul_eq_zero, mul_eq_zero, not_or, not_or] at c
    have := P.le_add (Nat.one_le_iff_ne_zero.mpr c.1) (Nat.one_le_iff_ne_zero.mpr c.2.2)
      (by omega)
    omega
  have sq : ∑ y, walkNum G (i + 2) x y * ((d - 1) * walkNum G (i + 2) x y) =
      ∑ y, walkNum G (i + 3) x y := by
    rw [sum_walkNum, card_nbw_succ h.regular, ite_eq_right (by omega), ← sum_walkNum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have : ¬ 2 ≤ walkNum G (i + 2) x y := fun c => by have := P.le_two_mul c; omega
    rcases (show walkNum G (i + 2) x y = 0 ∨ walkNum G (i + 2) x y = 1 by omega) with c | c <;>
      simp [c]
  have split : ∑ y, walkNum G (i + 3) x y * walkNum G (i + 3) x y =
      ∑ y, walkNum G (i + 3) x y + ∑ y, walkNum G (i + 3) x y * (walkNum G (i + 3) x y - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases walkNum G (i + 3) x y with _ | n
    · rfl
    · rw [Nat.add_sub_cancel]; ring
  rw [z, sq, split, add_zero, add_comm] at e1
  exact Nat.add_left_cancel e1

/-- There is at most one antipode. -/
lemma ant_le_one (x : V) : ant G k x ≤ 1 :=
  card_le_one.mpr fun _ hp _ hq =>
    antipode_unique h hk he (mem_filter.mp hp).2 (mem_filter.mp hq).2

/-- **`∑_y f (k-2) y * b y = 2 r_x`.** -/
theorem sum_two (x : V) : ∑ y, walkNum G (k - 2) x y * defect G k x y = 2 * ant G k x := by
  have e1 : ∑ y, walkNum G (k - 2) x y * defect G k x y =
      ∑ y, walkNum G (k - 2) x y * walkNum G k x y := by
    refine sum_congr rfl fun y _ => ?_
    rcases Nat.eq_zero_or_pos (walkNum G (k - 2) x y) with c | c
    · rw [c, zero_mul, zero_mul]
    · rw [(defect_eq h hk he (by omega) c).2]
  rw [e1, sum_mul_walkNum h hk he, ant, card_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have := le_two h hk he x y
  rcases (show walkNum G (k - 1) x y = 0 ∨ walkNum G (k - 1) x y = 1 ∨ walkNum G (k - 1) x y = 2
    by omega) with c | c | c <;> simp [c]

/-- **`∑_y f (k-1) y * b y ≤ e - (2d - e) r_x`.** -/
theorem sum_one_le (x : V) :
    ∑ y, walkNum G (k - 1) x y * defect G k x y + 2 * d * ant G k x ≤ e + e * ant G k x := by
  have row := h.sum_defect x
  have small : ∀ y, walkNum G (k - 1) x y < 2 →
      walkNum G (k - 1) x y * defect G k x y ≤ defect G k x y := fun y hy => by
    rcases (show walkNum G (k - 1) x y = 0 ∨ walkNum G (k - 1) x y = 1 by omega) with c | c <;>
      simp [c]
  rcases (show ant G k x = 0 ∨ ant G k x = 1 by have := ant_le_one h hk he x; omega) with r | r
  · rw [r, mul_zero, mul_zero, add_zero, add_zero, ← row]
    refine sum_le_sum fun y _ => small y ?_
    by_contra c
    rw [ant, card_eq_zero, filter_eq_empty_iff] at r
    exact r (mem_univ y) (not_lt.mp c)
  -- the antipode `p`; `s` counts its neighbours at distance `k - 1`
  obtain ⟨p, hp⟩ := card_eq_one.mp r
  have p2 : 2 ≤ walkNum G (k - 1) x p :=
    (mem_filter.mp (hp ▸ mem_singleton_self p : p ∈ univ.filter _)).2
  have only : ∀ y, y ≠ p → walkNum G (k - 1) x y < 2 := fun y hy => by
    by_contra c
    exact hy (antipode_unique h hk he (not_lt.mp c) p2)
  have pe : walkNum G (k - 1) x p = 2 := le_antisymm (le_two h hk he x p) p2
  have P := h.longPairs hk he
  have pz : walkNum G (k - 2) x p = 0 := by
    by_contra c
    have := P.le_add (Nat.one_le_iff_ne_zero.mpr c) (show 1 ≤ walkNum G (k - 1) x p by omega)
      (by omega)
    omega
  set s := ∑ z ∈ G.neighborFinset p, walkNum G (k - 1) x z with hs
  have N1 : s = walkNum G k x p := by
    have := sum_walkNum_succ h.regular (k - 2) x p
    rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega, pz, mul_zero,
      add_zero] at this
    exact this
  have N0 : 2 ≤ ∑ z ∈ G.neighborFinset p, walkNum G (k - 2) x z := by
    have := sum_walkNum_succ h.regular (k - 3) x p
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, pe] at this
    omega
  have N2 : 2 * (d - 1) ≤ ∑ z ∈ G.neighborFinset p, walkNum G k x z := by
    have := sum_walkNum_succ h.regular (k - 1) x p
    rw [show k - 1 + 1 = k by omega, pe, ite_eq_right (by omega)] at this
    omega
  have bp : defect G k x p = 1 + s := by
    have key := defect_add_one h hk he x p
    rw [sum_range_succ, ← N1] at key
    rcases sum_walkNum_le h hk he x p with c | c
    · have := single_le_sum (f := fun i => walkNum G i x p) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (show k - 1 < k by omega))
      simp only [pe] at this
      omega
    · omega
  have bz := sum_le_sum fun z (_ : z ∈ G.neighborFinset p) => le_defect_add_one h hk he x z
  have cd : #(G.neighborFinset p) = d := by
    rw [card_neighborFinset_eq_degree, h.regular.degree_eq]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, cd, smul_eq_mul, mul_one,
    ← hs] at bz
  have total := h.sum_le x (insert p (G.neighborFinset p)) (defect G k x) fun _ _ => le_rfl
  rw [sum_insert (by simp), bp] at total
  have point : ∀ y, walkNum G (k - 1) x y * defect G k x y +
      (if y ∈ G.neighborFinset p then 1 else 0) ≤ defect G k x y +
        (if y ∈ G.neighborFinset p then walkNum G (k - 1) x y else 0) +
          (if y = p then defect G k x y else 0) := by
    intro y
    by_cases c1 : y = p
    · subst c1
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left rfl, pe]; omega
    rw [ite_eq_right c1]
    by_cases c2 : y ∈ G.neighborFinset p
    · rw [ite_eq_left c2, ite_eq_left c2]
      have h1 := one_le_defect_of_two h hk he p2 y (mem_insert_of_mem c2)
      have h2 := only y c1
      rcases (show walkNum G (k - 1) x y = 0 ∨ walkNum G (k - 1) x y = 1 by omega) with c | c <;>
        rw [c] <;> omega
    · rw [ite_eq_right c2, ite_eq_right c2]
      have := small y (only y c1)
      omega
  have all := sum_le_sum fun y (_ : y ∈ univ) => point y
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, row, sum_ite_eq' univ p,
    ite_eq_left (mem_univ p), bp, sum_ite_mem, sum_ite_mem, univ_inter, ← hs, sum_const, cd,
    smul_eq_mul, mul_one] at all
  rw [r]
  omega

end rows

end LeapsInBounds.Proofs.RegularWindow
