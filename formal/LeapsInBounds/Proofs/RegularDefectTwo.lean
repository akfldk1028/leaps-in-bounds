module

public import LeapsInBounds.Proofs.RegularWalks
public import LeapsInBounds.Proofs.RegularGirth
import Mathlib.Tactic

/-!
# Regular graphs of defect 2: the setting

`Def2 G d D`: `G` is connected and `d`-regular, every two vertices are within distance `D ≥ 2`,
`d ≥ 4`, and `G` has `M(d, D) - 2` vertices.

* `budget_eq`, `repeat_cases`: each vertex has exactly two repeats, counted with multiplicity:
  one vertex reached by three walks, or two vertices each reached by two.
* `unique`, `le_of_isCycleMap`: walks of length at most `D - 1` are determined by their ends, so the
  girth is at least `2D - 1`.
* `exists_short_cycle`: every vertex lies on a cycle of length `2D - 1` or `2D`.
* `types`: every vertex lies on a `(2D-1)`-cycle, or has a repeat reached by three walks of
  length `D` (the theta graph), or lies on two `2D`-cycles with different antipodes of it.
* `odd_cycle_repeats`, `odd_saturated`, `even_saturated`: the repeats of a vertex on such cycles,
  and that it lies on no further cycle of length at most `2D`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularDefectTwo

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.CubicCycles
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularGirth

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A `d`-regular graph of diameter at most `D` with `M(d, D) - 2` vertices, `d ≥ 4`, `D ≥ 2`. -/
structure Def2 (G : SimpleGraph V) [DecidableRel G.Adj] (d D : ℕ) : Prop where
  conn : G.Connected
  regular : G.IsRegularOfDegree d
  diam : ∀ x w, G.dist x w ≤ D
  card : Fintype.card V + 2 = moore d D
  four_le_deg : 4 ≤ d
  two_le : 2 ≤ D

/-- A graph of maximum degree `d` and diameter at most `D` of order `M(d, D) - 2` is `d`-regular,
so it satisfies `Def2`. -/
theorem Def2.of_hasDegreeDiameter {d D : ℕ} (h : DegreeDiameter.HasDegreeDiameter G d D)
    (hcard : Fintype.card V + 2 = moore d D) (hd : 4 ≤ d) (hD : 2 ≤ D) : Def2 G d D := by
  have hM : 1 + d ≤ moore d D := by
    unfold moore
    have := le_geom_sum (d := d) hD
    have := Nat.mul_le_mul_left d (show 1 ≤ ∑ j ∈ range D, (d - 1) ^ j by omega)
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨fun u v => (h.2 u v).choose.reachable⟩,
    isRegularOfDegree_of_defect_two h (by omega) hD hcard, fun x w => ?_, hcard, hd, hD⟩
  obtain ⟨p, hp⟩ := h.2 x w
  exact (dist_le p).trans hp

/-- A walk whose multiplicity is at most `2` is one of two known ones. -/
lemma eq_or_eq_of_mult_le_two {x w : V} {D : ℕ} {A B U : List V}
    (hm : mult (G := G) x D w ≤ 2) (hA : A ∈ nbwLE G x D) (hB : B ∈ nbwLE G x D)
    (hU : U ∈ nbwLE G x D) (eA : A.headD x = w) (eB : B.headD x = w) (eU : U.headD x = w)
    (hne : A ≠ B) : U = A ∨ U = B := by
  by_contra h
  push Not at h
  have hsub : ({U, A, B} : Finset (List V)) ⊆ (nbwLE G x D).filter fun l => l.headD x = w := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hU, eU⟩
    · exact mem_filter.mpr ⟨hA, eA⟩
    · exact mem_filter.mpr ⟨hB, eB⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [h.1, h.2]), card_pair hne] at this
  unfold mult at hm
  omega

namespace Def2

variable {d D : ℕ} (h : Def2 G d D)
include h

/-! ### The budget of two repeats -/

/-- Each vertex has at most two repeats, counted with multiplicity. -/
theorem budget (x : V) (W : Finset V) : ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) ≤ 2 := by
  have := sum_mult_sub_one_le h.conn h.regular x D (h.diam x) W
  have hc := h.card
  omega

/-- The budget is used up exactly: `∑_w (mult w - 1) = 2`. -/
theorem budget_eq (x : V) : ∑ w, ((mult (G := G) x D w : ℤ) - 1) = 2 := by
  have := sum_mult_sub_one_eq (G := G) h.regular x D
  have hc := h.card
  omega

theorem one_le (x w : V) : 1 ≤ mult (G := G) x D w := one_le_mult h.conn (h.diam x w)

/-- **The two repeats** of `x`: one vertex reached three times, or two vertices reached twice; all
other vertices are reached once. -/
theorem repeat_cases (x : V) :
    (∃ r, mult (G := G) x D r = 3 ∧ ∀ w, w ≠ r → mult (G := G) x D w = 1) ∨
    (∃ r₁ r₂, r₁ ≠ r₂ ∧ mult (G := G) x D r₁ = 2 ∧ mult (G := G) x D r₂ = 2 ∧
      ∀ w, w ≠ r₁ → w ≠ r₂ → mult (G := G) x D w = 1) := by
  have h1 := h.one_le x
  set f : V → ℕ := fun w => mult (G := G) x D w - 1 with hf
  have hm : ∀ w, mult (G := G) x D w = f w + 1 := fun w => by
    have := h1 w
    simp only [hf]; omega
  have hsum : ∑ w, f w = 2 := by
    have := h.budget_eq x
    have e : ∀ w, ((mult (G := G) x D w : ℤ) - 1) = (f w : ℤ) := fun w => by
      rw [hm w]; push_cast; ring
    rw [sum_congr rfl fun w _ => e w, ← Nat.cast_sum] at this
    exact_mod_cast this
  obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w, f w ≠ 0 by omega)
  have hsplit := add_sum_erase univ f (mem_univ r)
  rcases (show f r = 2 ∨ f r = 1 by omega) with hr2 | hr1
  · left
    have h0 : ∑ w ∈ univ.erase r, f w = 0 := by omega
    refine ⟨r, by rw [hm, hr2], fun w hw => ?_⟩
    rw [hm, sum_eq_zero_iff.mp h0 w (mem_erase.mpr ⟨hw, mem_univ _⟩)]
  · right
    have h0 : ∑ w ∈ univ.erase r, f w = 1 := by omega
    obtain ⟨s, hs, hs0⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ w ∈ univ.erase r, f w ≠ 0 by omega)
    have hsplit' := add_sum_erase (univ.erase r) f hs
    have h00 : ∑ w ∈ (univ.erase r).erase s, f w = 0 := by omega
    refine ⟨r, s, (ne_of_mem_erase hs).symm, by rw [hm, hr1], ?_, fun w hwr hws => ?_⟩
    · rw [hm, show f s = 1 by omega]
    · rw [hm, sum_eq_zero_iff.mp h00 w (mem_erase.mpr ⟨hws, mem_erase.mpr ⟨hwr, mem_univ _⟩⟩)]

/-- If known lower bounds `m` on the multiplicities over `W` already use the whole budget, they
are exact and every other vertex is reached once. -/
theorem mult_exact (x : V) (W : Finset V) (m : V → ℕ) (hm : ∀ w ∈ W, m w ≤ mult (G := G) x D w)
    (hsum : ∑ w ∈ W, ((m w : ℤ) - 1) = 2) :
    (∀ w ∈ W, mult (G := G) x D w = m w) ∧ (∀ v ∉ W, mult (G := G) x D v = 1) := by
  have hb := h.budget x W
  have hle : ∀ w ∈ W, ((m w : ℤ) - 1) ≤ ((mult (G := G) x D w : ℤ) - 1) := by
    intro w hw; have := hm w hw; omega
  have heq : ∑ w ∈ W, ((m w : ℤ) - 1) = ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) := by
    have := sum_le_sum hle; omega
  refine ⟨fun w hw => ?_, fun v hv => ?_⟩
  · have := (sum_eq_sum_iff_of_le hle).mp heq w hw
    omega
  · have hb' := h.budget x (insert v W)
    rw [sum_insert hv] at hb'
    have := sum_le_sum hle
    have := h.one_le x v
    omega

/-- Three known walks to one vertex: every pair of different walks with a common end is among
them. -/
theorem sat3 (x : V) {A B C : List V} (hA : A ∈ nbwLE G x D) (hB : B ∈ nbwLE G x D)
    (hC : C ∈ nbwLE G x D) (eB : B.headD x = A.headD x) (eC : C.headD x = A.headD x)
    (nAB : A ≠ B) (nAC : A ≠ C) (nBC : B ≠ C) {U U' : List V} (hU : U ∈ nbwLE G x D)
    (hU' : U' ∈ nbwLE G x D) (he : U.headD x = U'.headD x) (hne : U ≠ U') :
    U.headD x = A.headD x ∧ (U = A ∨ U = B ∨ U = C) := by
  set r := A.headD x with hr
  have hsub : ({A, B, C} : Finset (List V)) ⊆ (nbwLE G x D).filter fun l => l.headD x = r := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hA, hr.symm⟩
    · exact mem_filter.mpr ⟨hB, eB⟩
    · exact mem_filter.mpr ⟨hC, eC⟩
  have h3 : #({A, B, C} : Finset (List V)) = 3 := by
    rw [card_insert_of_notMem (by simp [nAB, nAC]), card_pair nBC]
  have m3 : 3 ≤ mult (G := G) x D r := by
    have := card_le_card hsub
    unfold mult
    omega
  obtain ⟨hex, hout⟩ := h.mult_exact x {r} (fun _ => 3) (by simpa using m3) (by simp)
  have mw := two_le_mult hU hU' hne rfl he.symm
  have hUr : U.headD x = r := by
    by_contra hn
    have := hout _ (show U.headD x ∉ ({r} : Finset V) by simpa using hn)
    omega
  refine ⟨hUr, ?_⟩
  have heq : ({A, B, C} : Finset (List V)) = (nbwLE G x D).filter fun l => l.headD x = r := by
    apply eq_of_subset_of_card_le hsub
    have := hex r (by simp)
    unfold mult at this
    omega
  have : U ∈ ({A, B, C} : Finset (List V)) := by
    rw [heq]; exact mem_filter.mpr ⟨hU, hUr⟩
  simpa using this

/-- Two known pairs of walks to different vertices: every pair of different walks with a common end
is one of these. -/
theorem sat22 (x : V) {A₁ B₁ A₂ B₂ : List V} (hA₁ : A₁ ∈ nbwLE G x D) (hB₁ : B₁ ∈ nbwLE G x D)
    (hA₂ : A₂ ∈ nbwLE G x D) (hB₂ : B₂ ∈ nbwLE G x D) (e₁ : B₁.headD x = A₁.headD x)
    (e₂ : B₂.headD x = A₂.headD x) (n₁ : A₁ ≠ B₁) (n₂ : A₂ ≠ B₂)
    (n12 : A₁.headD x ≠ A₂.headD x) {U U' : List V} (hU : U ∈ nbwLE G x D)
    (hU' : U' ∈ nbwLE G x D) (he : U.headD x = U'.headD x) (hne : U ≠ U') :
    (U.headD x = A₁.headD x ∧ (U = A₁ ∨ U = B₁)) ∨
      (U.headD x = A₂.headD x ∧ (U = A₂ ∨ U = B₂)) := by
  have m₁ := two_le_mult hA₁ hB₁ n₁ rfl e₁
  have m₂ := two_le_mult hA₂ hB₂ n₂ rfl e₂
  obtain ⟨hex, hout⟩ := h.mult_exact x {A₁.headD x, A₂.headD x} (fun _ => 2)
    (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    (by rw [sum_pair n12]; norm_num)
  have mw := two_le_mult hU hU' hne rfl he.symm
  by_cases h1 : U.headD x = A₁.headD x
  · left
    have := hex _ (show A₁.headD x ∈ ({A₁.headD x, A₂.headD x} : Finset V) by simp)
    exact ⟨h1, eq_or_eq_of_mult_le_two this.le hA₁ hB₁ hU rfl e₁ h1 n₁⟩
  by_cases h2 : U.headD x = A₂.headD x
  · right
    have := hex _ (show A₂.headD x ∈ ({A₁.headD x, A₂.headD x} : Finset V) by simp)
    exact ⟨h2, eq_or_eq_of_mult_le_two this.le hA₂ hB₂ hU rfl e₂ h2 n₂⟩
  have := hout (U.headD x) (by rw [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩)
  omega

/-! ### Girth at least `2D - 1` -/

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
    · -- different last steps: two more neighbours of the end are repeats
      have hd := h.four_le_deg
      set w := l₁.headD x with hw
      set N := (G.neighborFinset w).filter fun u =>
        some u ≠ l₁.tail.head? ∧ some u ≠ l₂.tail.head? with hN
      have hNc : 1 < #N := by
        set P := (G.neighborFinset w).filter fun u =>
          ¬ (some u ≠ l₁.tail.head? ∧ some u ≠ l₂.tail.head?) with hP
        have hPc : #P ≤ 2 := by
          have hopt : ∀ o : Option V, #((G.neighborFinset w).filter fun u => some u = o) ≤ 1 := by
            intro o
            refine card_le_one.mpr fun a ha b hb => ?_
            have := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
            exact Option.some.inj this
          have hsub : P ⊆ ((G.neighborFinset w).filter fun u => some u = l₁.tail.head?) ∪
              ((G.neighborFinset w).filter fun u => some u = l₂.tail.head?) := by
            intro u hu
            rw [hP, mem_filter] at hu
            rw [mem_union, mem_filter, mem_filter]
            by_cases h1 : some u = l₁.tail.head?
            · exact Or.inl ⟨hu.1, h1⟩
            · exact Or.inr ⟨hu.1, not_not.mp fun h2 => hu.2 ⟨h1, h2⟩⟩
          have := (card_le_card hsub).trans (card_union_le _ _)
          have := hopt l₁.tail.head?
          have := hopt l₂.tail.head?
          omega
        have htot : #N + #P = #(G.neighborFinset w) := card_filter_add_card_filter_not _
        rw [card_neighborFinset_eq_degree, h.regular.degree_eq] at htot
        omega
      obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := one_lt_card.mp hNc
      have key : ∀ u ∈ N, G.Adj w u ∧ 2 ≤ mult (G := G) x D u := by
        intro u hu
        rw [hN, mem_filter, mem_neighborFinset] at hu
        obtain ⟨hadj, hu1, hu2⟩ := hu
        have c₁ : u :: l₁ ∈ nbw G x (j₁ + 1) :=
          mem_nbw_succ.mpr ⟨u, l₁, rfl, h₁, hadj, hu1⟩
        have c₂ : u :: l₂ ∈ nbw G x (j₂ + 1) :=
          mem_nbw_succ.mpr ⟨u, l₂, rfl, h₂, he ▸ hadj, hu2⟩
        exact ⟨hadj, two_le_mult (mem_nbwLE c₁ (by omega)) (mem_nbwLE c₂ (by omega))
          (fun e => hne (List.cons.inj e).2) rfl rfl⟩
      obtain ⟨a₁, m₁⟩ := key u₁ hu₁
      obtain ⟨a₂, m₂⟩ := key u₂ hu₂
      have m₀ : 2 ≤ mult (G := G) x D w :=
        two_le_mult (mem_nbwLE h₁ (by omega)) (mem_nbwLE h₂ (by omega)) hne hw.symm he.symm
      have hb := h.budget x {w, u₁, u₂}
      rw [sum_insert (by simp [a₁.ne, a₂.ne]), sum_pair h12] at hb
      omega

theorem unique (x : V) {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x (D - 1))
    (h₂ : l₂ ∈ nbwLE G x (D - 1)) (he : l₁.headD x = l₂.headD x) : l₁ = l₂ := by
  have hD := h.two_le
  obtain ⟨j₁, hj₁, m₁⟩ := mem_biUnion.mp h₁
  obtain ⟨j₂, hj₂, m₂⟩ := mem_biUnion.mp h₂
  rw [mem_range] at hj₁ hj₂
  exact h.unique_nbw x j₁ j₂ l₁ l₂ m₁ m₂ (by omega) (by omega) he

/-- A defect-2 graph is a `Gir` graph, so all the lemmas of `RegularGirth` apply. -/
theorem toGir : Gir G D :=
  ⟨h.conn, h.two_le, fun x _ _ h₁ h₂ he => h.unique x h₁ h₂ he⟩

/-- **Girth.** There is no cycle of length less than `2D - 1`. -/
theorem le_of_isCycleMap {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → V} (hc : IsCycleMap G n c) :
    2 * D - 1 ≤ n :=
  h.toGir.le_of_isCycleMap hn hc

/-- Every vertex lies on a cycle of length `2D - 1` or `2D`. -/
theorem exists_short_cycle (x : V) :
    ∃ n, (n = 2 * D - 1 ∨ n = 2 * D) ∧ ∃ c : ZMod n → V, IsCycleMap G n c ∧ c 0 = x := by
  have hrep : ∃ r, 2 ≤ mult (G := G) x D r := by
    rcases h.repeat_cases x with ⟨r, hr, -⟩ | ⟨r, -, -, hr, -, -⟩ <;> exact ⟨r, by omega⟩
  obtain ⟨r, hr⟩ := hrep
  obtain ⟨W₁, h₁, W₂, h₂, hne⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le one_lt_two hr)
  obtain ⟨h₁, e₁⟩ := mem_filter.mp h₁
  obtain ⟨h₂, e₂⟩ := mem_filter.mp h₂
  obtain ⟨L₁, hL₁, m₁⟩ := mem_biUnion.mp h₁
  obtain ⟨L₂, hL₂, m₂⟩ := mem_biUnion.mp h₂
  rw [mem_range] at hL₁ hL₂
  have he : W₁.headD x = W₂.headD x := e₁.trans e₂.symm
  obtain ⟨-, -, hlen⟩ := h.toGir.repeat_lengths x m₁ m₂ (by omega) (by omega) he hne
  obtain ⟨c, hc, hlo, -⟩ :=
    h.toGir.cycle_of_repeat x m₁ m₂ (by omega) (by omega) he hne _ rfl
  refine ⟨L₁ + L₂, by omega, c, hc, ?_⟩
  have := hlo 0 (by omega)
  rwa [Nat.cast_zero, pos_zero m₁] at this

/-! ### Vertices on a `(2D-1)`-cycle -/

/-- A vertex on a `(2D-1)`-cycle has the two opposite vertices as repeats, each reached twice, and
no other repeat. -/
theorem odd_cycle_repeats {c : ZMod (2 * D - 1) → V} (hc : IsCycleMap G (2 * D - 1) c) :
    c (D - 1 : ℕ) ≠ c (D : ℕ) ∧ mult (G := G) (c 0) D (c (D - 1 : ℕ)) = 2 ∧
      mult (G := G) (c 0) D (c (D : ℕ)) = 2 ∧
      ∀ w, w ≠ c (D - 1 : ℕ) → w ≠ c (D : ℕ) → mult (G := G) (c 0) D w = 1 := by
  have hD := h.two_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  have hne : c (D - 1 : ℕ) ≠ c (D : ℕ) := by
    intro e
    have := congrArg ZMod.val (hc.inj e)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega
  have m₁ := two_le_mult_of_cycle hn hc (D := D) (k₁ := D - 1) (k₂ := D)
    (by omega) (by omega) (by omega) (by omega) le_rfl
  have m₂ := two_le_mult_of_cycle hn hc (D := D) (k₁ := D) (k₂ := D - 1)
    (by omega) (by omega) (by omega) le_rfl (by omega)
  obtain ⟨hex, hout⟩ := h.mult_exact (c 0) {c (D - 1 : ℕ), c (D : ℕ)} (fun _ => 2)
    (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    (by rw [sum_pair hne]; norm_num)
  exact ⟨hne, hex _ (by simp), hex _ (by simp), fun w hw₁ hw₂ => hout w (by simp [hw₁, hw₂])⟩

/-- A vertex on a `(2D-1)`-cycle lies on no other cycle of length at most `2D`. -/
theorem odd_saturated {c : ZMod (2 * D - 1) → V} (hc : IsCycleMap G (2 * D - 1) c)
    {n : ℕ} {e : ZMod n → V} (he : IsCycleMap G n e) (hn : 3 ≤ n) (hnD : n ≤ 2 * D)
    (h0 : e 0 = c 0) :
    n = 2 * D - 1 ∧
      ((∀ i : ℕ, e i = c i) ∨ (∀ i : ℕ, e i = c (-(i : ZMod (2 * D - 1))))) := by
  have hD := h.two_le
  have hN : 3 ≤ 2 * D - 1 := by omega
  set x := c 0 with hx
  -- the two known pairs
  obtain ⟨p₁, q₁, e₁p, e₁q, n₁⟩ := cycle_walks hN hc (k₁ := D - 1) (k₂ := D) (by omega)
  obtain ⟨p₂, q₂, e₂p, e₂q, n₂⟩ := cycle_walks hN hc (k₁ := D) (k₂ := D - 1) (by omega)
  obtain ⟨pe, qe, epe, eqe, ne⟩ := cycle_walks hn he (k₁ := n / 2) (k₂ := n - n / 2) (by omega)
  rw [h0] at pe qe epe eqe
  rw [← hx] at p₁ q₁ e₁p e₁q p₂ q₂ e₂p e₂q
  have n12 := (h.odd_cycle_repeats hc).1
  rw [← e₁p, ← e₂p] at n12
  have Pe := mem_nbwLE (D := D) pe (by omega)
  have Qe := mem_nbwLE (D := D) qe (by omega)
  have P₁ := mem_nbwLE (D := D) p₁ (by omega)
  have Q₁ := mem_nbwLE (D := D) q₁ le_rfl
  have P₂ := mem_nbwLE (D := D) p₂ le_rfl
  have Q₂ := mem_nbwLE (D := D) q₂ (by omega)
  have s := h.sat22 x P₁ Q₁ P₂ Q₂ (e₁q.trans e₁p.symm) (e₂q.trans e₂p.symm) n₁ n₂ n12
    Pe Qe (epe.trans eqe.symm) ne
  have t := h.sat22 x P₁ Q₁ P₂ Q₂ (e₁q.trans e₁p.symm) (e₂q.trans e₂p.symm) n₁ n₂ n12
    Qe Pe (eqe.trans epe.symm) ne.symm
  -- the two halves of `e` are one of the pairs
  have lpe := length_of_mem_nbw pe
  have lqe := length_of_mem_nbw qe
  have lp₁ := length_of_mem_nbw p₁
  have lq₁ := length_of_mem_nbw q₁
  have lp₂ := length_of_mem_nbw p₂
  have lq₂ := length_of_mem_nbw q₂
  have len : ∀ {l l' : List V}, l = l' → l.length = l'.length := fun h => congrArg _ h
  have hends := epe.trans eqe.symm
  have main : n = 2 * D - 1 ∧
      ((arc e 0 (n / 2) = arc c 0 (D - 1) ∧
          arc (fun j => e (-j)) 0 (n - n / 2) = arc (fun j => c (-j)) 0 D) ∨
        (arc e 0 (n / 2) = arc (fun j => c (-j)) 0 (D - 1) ∧
          arc (fun j => e (-j)) 0 (n - n / 2) = arc c 0 D)) := by
    rcases s with ⟨hs, s | s⟩ | ⟨hs, s | s⟩ <;> rcases t with ⟨ht, t | t⟩ | ⟨ht, t | t⟩ <;>
      first
      | exact absurd (s.trans t.symm) ne
      | exact absurd (hs.symm.trans (hends.trans ht)) n12
      | exact absurd (ht.symm.trans (hends.symm.trans hs)) n12
      | (have a := len s; have b := len t; refine ⟨by omega, ?_⟩
         first
         | (have hk : n / 2 = D - 1 := by omega
            have hk' : n - n / 2 = D := by omega
            first
            | exact Or.inl ⟨s, t⟩
            | exact Or.inr ⟨s, t⟩)
         | (exfalso; omega))
  obtain ⟨hn', hcase⟩ := main
  refine ⟨hn', ?_⟩
  subst hn'
  have : NeZero (2 * D - 1) := ⟨by omega⟩
  have hk : (2 * D - 1) / 2 = D - 1 := by omega
  have hk' : 2 * D - 1 - (D - 1) = D := by omega
  rw [hk, hk'] at hcase
  rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
  · left
    have := cycle_ext (k₁ := D - 1) (k₂ := D) (by omega) a b
    intro i; rw [this]
  · right
    have := cycle_ext (e := fun j => c (-j)) (k₁ := D - 1) (k₂ := D) (by omega) a
      (by simpa only [neg_neg] using b)
    intro i; rw [this]

/-! ### Vertices on two `2D`-cycles -/

/-- A vertex on two `2D`-cycles with different antipodes of it lies on no other cycle of length at
most `2D`. -/
theorem even_saturated {c₁ c₂ : ZMod (2 * D) → V} (hc₁ : IsCycleMap G (2 * D) c₁)
    (hc₂ : IsCycleMap G (2 * D) c₂) (h12 : c₂ 0 = c₁ 0) (hr : c₁ (D : ℕ) ≠ c₂ (D : ℕ))
    {n : ℕ} {e : ZMod n → V} (he : IsCycleMap G n e) (hn : 3 ≤ n) (hnD : n ≤ 2 * D)
    (h0 : e 0 = c₁ 0) :
    n = 2 * D ∧
      ((∀ i : ℕ, e i = c₁ i) ∨ (∀ i : ℕ, e i = c₁ (-(i : ZMod (2 * D)))) ∨
        (∀ i : ℕ, e i = c₂ i) ∨ (∀ i : ℕ, e i = c₂ (-(i : ZMod (2 * D))))) := by
  have hD := h.two_le
  have hN : 3 ≤ 2 * D := by omega
  set x := c₁ 0 with hx
  obtain ⟨p₁, q₁, e₁p, e₁q, n₁⟩ := cycle_walks hN hc₁ (k₁ := D) (k₂ := D) (by omega)
  obtain ⟨p₂, q₂, e₂p, e₂q, n₂⟩ := cycle_walks hN hc₂ (k₁ := D) (k₂ := D) (by omega)
  obtain ⟨pe, qe, epe, eqe, ne⟩ := cycle_walks hn he (k₁ := n / 2) (k₂ := n - n / 2) (by omega)
  rw [h0] at pe qe epe eqe
  rw [h12] at p₂ q₂ e₂p e₂q
  rw [← hx] at p₁ q₁ e₁p e₁q
  rw [← e₁p, ← e₂p] at hr
  have Pe := mem_nbwLE (D := D) pe (by omega)
  have Qe := mem_nbwLE (D := D) qe (by omega)
  have P₁ := mem_nbwLE (D := D) p₁ le_rfl
  have Q₁ := mem_nbwLE (D := D) q₁ le_rfl
  have P₂ := mem_nbwLE (D := D) p₂ le_rfl
  have Q₂ := mem_nbwLE (D := D) q₂ le_rfl
  have s := h.sat22 x P₁ Q₁ P₂ Q₂ (e₁q.trans e₁p.symm) (e₂q.trans e₂p.symm) n₁ n₂ hr
    Pe Qe (epe.trans eqe.symm) ne
  have t := h.sat22 x P₁ Q₁ P₂ Q₂ (e₁q.trans e₁p.symm) (e₂q.trans e₂p.symm) n₁ n₂ hr
    Qe Pe (eqe.trans epe.symm) ne.symm
  have lpe := length_of_mem_nbw pe
  have lqe := length_of_mem_nbw qe
  have lp₁ := length_of_mem_nbw p₁
  have lq₁ := length_of_mem_nbw q₁
  have lp₂ := length_of_mem_nbw p₂
  have lq₂ := length_of_mem_nbw q₂
  have len : ∀ {l l' : List V}, l = l' → l.length = l'.length := fun h => congrArg _ h
  have hn' : n = 2 * D := by
    have a : (arc e 0 (n / 2)).length = D + 1 := by
      rcases s with ⟨-, s | s⟩ | ⟨-, s | s⟩ <;> (have := len s; omega)
    have b : (arc (fun j => e (-j)) 0 (n - n / 2)).length = D + 1 := by
      rcases t with ⟨-, t | t⟩ | ⟨-, t | t⟩ <;> (have := len t; omega)
    omega
  refine ⟨hn', ?_⟩
  have hends := epe.trans eqe.symm
  subst hn'
  have : NeZero (2 * D) := ⟨by omega⟩
  simp only [show 2 * D / 2 = D by omega, show 2 * D - D = D by omega] at s t ne hends
  -- the two halves of `e` are one of the known pairs, in one of the two orders
  have ext₀ : ∀ c : ZMod (2 * D) → V, arc e 0 D = arc c 0 D →
      arc (fun j => e (-j)) 0 D = arc (fun j => c (-j)) 0 D → ∀ i : ℕ, e i = c i := by
    intro c a b i
    rw [cycle_ext (k₁ := D) (k₂ := D) (by omega) a b]
  have ext₁ : ∀ c : ZMod (2 * D) → V, arc e 0 D = arc (fun j => c (-j)) 0 D →
      arc (fun j => e (-j)) 0 D = arc c 0 D → ∀ i : ℕ, e i = c (-(i : ZMod (2 * D))) := by
    intro c a b i
    have := cycle_ext (c := e) (e := fun j => c (-j)) (k₁ := D) (k₂ := D) (by omega) a
      (by simpa only [neg_neg] using b)
    rw [this]
  rcases s with ⟨hs, s | s⟩ | ⟨hs, s | s⟩ <;> rcases t with ⟨ht, t | t⟩ | ⟨ht, t | t⟩ <;>
    first
    | exact absurd (s.trans t.symm) ne
    | exact absurd (hs.symm.trans (hends.trans ht)) hr
    | exact absurd (ht.symm.trans (hends.symm.trans hs)) hr
    | exact Or.inl (ext₀ c₁ s t)
    | exact Or.inr (Or.inl (ext₁ c₁ s t))
    | exact Or.inr (Or.inr (Or.inl (ext₀ c₂ s t)))
    | exact Or.inr (Or.inr (Or.inr (ext₁ c₂ s t)))

/-! ### The three types of vertex -/

/-- If `x` is on no `(2D-1)`-cycle, two different walks from `x` with a common end both have
length `D`. -/
theorem length_of_no_odd (x : V)
    (hodd : ¬ ∃ c : ZMod (2 * D - 1) → V, IsCycleMap G (2 * D - 1) c ∧ c 0 = x)
    {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁) (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D)
    (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x) (hne : W₁ ≠ W₂) : L₁ = D ∧ L₂ = D := by
  obtain ⟨-, -, hlen⟩ := h.toGir.repeat_lengths x h₁ h₂ hL₁ hL₂ he hne
  by_contra hcon
  apply hodd
  obtain ⟨c, hc, hlo, -⟩ :=
    h.toGir.cycle_of_repeat x h₁ h₂ hL₁ hL₂ he hne (2 * D - 1) (by omega)
  refine ⟨c, hc, ?_⟩
  have := hlo 0 (by omega)
  rwa [Nat.cast_zero, pos_zero h₁] at this

/-- **The three types.** Every vertex lies on a `(2D-1)`-cycle, or has a repeat reached by three
walks of length `D`, or lies on two `2D`-cycles on which its antipodes are different. -/
theorem types (x : V) :
    (∃ c : ZMod (2 * D - 1) → V, IsCycleMap G (2 * D - 1) c ∧ c 0 = x) ∨
    (∃ r, mult (G := G) x D r = 3 ∧ (∀ w, w ≠ r → mult (G := G) x D w = 1) ∧
      ∃ A B C : List V, A ∈ nbw G x D ∧ B ∈ nbw G x D ∧ C ∈ nbw G x D ∧
        A.headD x = r ∧ B.headD x = r ∧ C.headD x = r ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C) ∨
    (∃ c₁ c₂ : ZMod (2 * D) → V, IsCycleMap G (2 * D) c₁ ∧ IsCycleMap G (2 * D) c₂ ∧
      c₁ 0 = x ∧ c₂ 0 = x ∧ c₁ (D : ℕ) ≠ c₂ (D : ℕ) ∧
      mult (G := G) x D (c₁ (D : ℕ)) = 2 ∧ mult (G := G) x D (c₂ (D : ℕ)) = 2 ∧
      ∀ w, w ≠ c₁ (D : ℕ) → w ≠ c₂ (D : ℕ) → mult (G := G) x D w = 1) := by
  by_cases hodd : ∃ c : ZMod (2 * D - 1) → V, IsCycleMap G (2 * D - 1) c ∧ c 0 = x
  · exact Or.inl hodd
  refine Or.inr ?_
  -- walks to a repeat have length `D`
  have full : ∀ {W W' : List V}, W ∈ nbwLE G x D → W' ∈ nbwLE G x D → W.headD x = W'.headD x →
      W ≠ W' → W ∈ nbw G x D := by
    intro W W' hW hW' he hne
    obtain ⟨L, hL, m⟩ := mem_biUnion.mp hW
    obtain ⟨L', hL', m'⟩ := mem_biUnion.mp hW'
    rw [mem_range] at hL hL'
    obtain ⟨rfl, -⟩ := h.length_of_no_odd x hodd m m' (by omega) (by omega) he hne
    exact m
  rcases h.repeat_cases x with ⟨r, hr, hrest⟩ | ⟨r₁, r₂, h12, hr₁, hr₂, hrest⟩
  · left
    refine ⟨r, hr, hrest, ?_⟩
    obtain ⟨A, B, C, hA, hB, hC, nAB, nAC, nBC⟩ := two_lt_card_iff.mp
      (show 2 < #((nbwLE G x D).filter fun l => l.headD x = r) by
        unfold mult at hr; omega)
    obtain ⟨hA, eA⟩ := mem_filter.mp hA
    obtain ⟨hB, eB⟩ := mem_filter.mp hB
    obtain ⟨hC, eC⟩ := mem_filter.mp hC
    exact ⟨A, B, C, full hA hB (eA.trans eB.symm) nAB, full hB hA (eB.trans eA.symm) nAB.symm,
      full hC hA (eC.trans eA.symm) nAC.symm, eA, eB, eC, nAB, nAC, nBC⟩
  · right
    have cyc : ∀ r, mult (G := G) x D r = 2 →
        ∃ c : ZMod (2 * D) → V, IsCycleMap G (2 * D) c ∧ c 0 = x ∧ c (D : ℕ) = r := by
      intro r hr
      obtain ⟨A, hA, B, hB, nAB⟩ := one_lt_card.mp
        (show 1 < #((nbwLE G x D).filter fun l => l.headD x = r) by
          unfold mult at hr; omega)
      obtain ⟨hA, eA⟩ := mem_filter.mp hA
      obtain ⟨hB, eB⟩ := mem_filter.mp hB
      have mA := full hA hB (eA.trans eB.symm) nAB
      have mB := full hB hA (eB.trans eA.symm) nAB.symm
      obtain ⟨c, hc, hlo, -⟩ := h.toGir.cycle_of_repeat x mA mB le_rfl le_rfl
        (eA.trans eB.symm) nAB (2 * D) (by omega)
      refine ⟨c, hc, ?_, ?_⟩
      · have := hlo 0 (by omega)
        rwa [Nat.cast_zero, pos_zero mA] at this
      · rw [hlo D le_rfl, pos_length mA, eA]
    obtain ⟨c₁, hc₁, z₁, a₁⟩ := cyc r₁ hr₁
    obtain ⟨c₂, hc₂, z₂, a₂⟩ := cyc r₂ hr₂
    subst a₁ a₂
    exact ⟨c₁, c₂, hc₁, hc₂, z₁, z₂, h12, hr₁, hr₂, hrest⟩

end Def2

end LeapsInBounds.Proofs.RegularDefectTwo
