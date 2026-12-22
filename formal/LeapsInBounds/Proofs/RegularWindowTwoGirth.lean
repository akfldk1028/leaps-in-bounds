module

public import LeapsInBounds.Proofs.RegularWindowBase
import Mathlib.Tactic

/-!
# Regular graphs of defect less than `2d`: the girth

`LongPairs G g`: two different non-backtracking walks with the same two ends have total length at
least `g` (this is "girth at least `g`", in the form in which it is used).

`Reg.longPairs`: in a connected `d`-regular graph of diameter at most `k ≥ 4` with `M(d, k) - e`
vertices and `e < 2d`, `LongPairs G (2k - 2)` holds. Otherwise there are two walks of lengths at
most `k - 1` and `k - 2` from some `x` to some `y` with different last steps
(`longPairs_of_balanced`). Let `u` come before `y` on the first of them. Then all neighbours of
`y` and of `u` are reached twice from `x`, which are `2d` vertices if there are no triangles; and a
triangle at `x` costs `2d` as well (`triangle`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

variable (G) in
/-- Two different non-backtracking walks with the same two ends have total length at least `g`. -/
def LongPairs (g : ℕ) : Prop :=
  ∀ (x : V) (L₁ L₂ : ℕ) (W₁ W₂ : List V), W₁ ∈ nbw G x L₁ → W₂ ∈ nbw G x L₂ →
    W₁.headD x = W₂.headD x → W₁ ≠ W₂ → g ≤ L₁ + L₂

/-! ### Balancing two walks -/

/-- The end of the longer walk is moved to the shorter one until the lengths differ by at
most `1`. -/
lemma false_of_balanced {g : ℕ}
    (H : ∀ (x : V) (L₁ L₂ : ℕ) (W₁ W₂ : List V), W₁ ∈ nbw G x L₁ → W₂ ∈ nbw G x L₂ →
      W₁.headD x = W₂.headD x → W₁.tail.head? ≠ W₂.tail.head? → L₂ ≤ L₁ → L₁ ≤ L₂ + 1 →
      L₁ + L₂ < g → False) (x : V) :
    ∀ (m L₁ L₂ : ℕ) (W₁ W₂ : List V), L₁ = L₂ + m → W₁ ∈ nbw G x L₁ → W₂ ∈ nbw G x L₂ →
      W₁.headD x = W₂.headD x → W₁.tail.head? ≠ W₂.tail.head? → L₁ + L₂ < g → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L₁ L₂ W₁ W₂ hm h₁ h₂ he hp hg
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · exact H x L₁ L₂ W₁ W₂ h₁ h₂ he hp (by omega) (by omega) hg
    obtain ⟨L, rfl⟩ : ∃ L, L₁ = L + 1 := ⟨L₁ - 1, by omega⟩
    obtain ⟨u, l, rfl, hl, hadj, hnb⟩ := mem_nbw_succ.mp h₁
    rw [List.headD_cons] at he
    rw [List.tail_cons] at hp
    have hh : l.head? = some (l.headD x) := by
      rcases l with _ | ⟨a, r⟩
      · exact absurd rfl (ne_nil_of_mem_nbw hl)
      · rfl
    have hh₂ : W₂.head? = some u := by
      rcases W₂ with _ | ⟨a, r⟩
      · exact absurd rfl (ne_nil_of_mem_nbw h₂)
      · rw [he]; rfl
    rw [hh] at hp
    refine ih (m - 2) (by omega) L (L₂ + 1) l (l.headD x :: W₂) (by omega) hl
      (mem_nbw_succ.mpr ⟨_, W₂, rfl, h₂, by rw [← he]; exact hadj.symm, hp⟩) rfl ?_ (by omega)
    rw [List.tail_cons, hh₂]
    exact Ne.symm hnb

/-- It is enough to exclude two walks of almost the same length with different last steps. -/
theorem longPairs_of_balanced {g : ℕ}
    (H : ∀ (x : V) (L₁ L₂ : ℕ) (W₁ W₂ : List V), W₁ ∈ nbw G x L₁ → W₂ ∈ nbw G x L₂ →
      W₁.headD x = W₂.headD x → W₁.tail.head? ≠ W₂.tail.head? → L₂ ≤ L₁ → L₁ ≤ L₂ + 1 →
      L₁ + L₂ < g → False) : LongPairs G g := by
  intro x L₁
  induction L₁ using Nat.strong_induction_on with
  | _ L₁ ih =>
    intro L₂ W₁ W₂ h₁ h₂ he hne
    by_contra hg
    by_cases hp : W₁.tail.head? = W₂.tail.head?
    · -- same last step: cancel it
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
        have := ih j₁ (by omega) j₂ l₁ l₂ hl₁ hl₂ hh (fun c => hne (by rw [c]))
        omega
    · rcases le_total L₂ L₁ with hle | hle
      · exact false_of_balanced H x (L₁ - L₂) L₁ L₂ W₁ W₂ (by omega) h₁ h₂ he hp (by omega)
      · exact false_of_balanced H x (L₂ - L₁) L₂ L₁ W₂ W₁ (by omega) h₂ h₁ he.symm (Ne.symm hp)
          (by omega)

/-! ### Repeated vertices cost defect -/

namespace Reg

/-- Lower bounds for the entries of a row of `B` add up to at most `e`. -/
lemma sum_le (h : Reg G d k e) (x : V) (W : Finset V) (m : V → ℕ)
    (hm : ∀ w ∈ W, m w ≤ defect G k x w) : ∑ w ∈ W, m w ≤ e := by
  rw [← h.sum_defect x]
  exact (sum_le_sum hm).trans (sum_le_sum_of_subset (subset_univ W))

/-- At most `e` vertices are reached twice. -/
lemma card_le (h : Reg G d k e) (x : V) (W : Finset V) (hm : ∀ w ∈ W, 1 ≤ defect G k x w) :
    #W ≤ e := by
  have := h.sum_le x W (fun _ => 1) hm
  simpa using this

end Reg

lemma one_le_defect {x y : V} {i₁ i₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x i₁)
    (h₂ : l₂ ∈ nbw G x i₂) (k₁ : i₁ ≤ k) (k₂ : i₂ ≤ k) (hne : l₁ ≠ l₂) (e₁ : l₁.headD x = y)
    (e₂ : l₂.headD x = y) : 1 ≤ defect G k x y := by
  have := two_le_mult (mem_nbwLE h₁ k₁) (mem_nbwLE h₂ k₂) hne e₁ e₂
  unfold defect; omega

lemma two_le_defect {x y : V} {i₁ i₂ i₃ : ℕ} {l₁ l₂ l₃ : List V} (h₁ : l₁ ∈ nbw G x i₁)
    (h₂ : l₂ ∈ nbw G x i₂) (h₃ : l₃ ∈ nbw G x i₃) (k₁ : i₁ ≤ k) (k₂ : i₂ ≤ k) (k₃ : i₃ ≤ k)
    (n₁₂ : l₁ ≠ l₂) (n₁₃ : l₁ ≠ l₃) (n₂₃ : l₂ ≠ l₃) (e₁ : l₁.headD x = y)
    (e₂ : l₂.headD x = y) (e₃ : l₃.headD x = y) : 2 ≤ defect G k x y := by
  have : ({l₁, l₂, l₃} : Finset (List V)) ⊆ (nbwLE G x k).filter fun l => l.headD x = y := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_nbwLE h₁ k₁, e₁⟩
    · exact mem_filter.mpr ⟨mem_nbwLE h₂ k₂, e₂⟩
    · exact mem_filter.mpr ⟨mem_nbwLE h₃ k₃, e₃⟩
  have := card_le_card this
  rw [card_insert_of_notMem (by simp [n₁₂, n₁₃]), card_pair n₂₃] at this
  unfold defect mult; omega

/-- Two walks of length less than `k` to `y` with different last steps: every neighbour of `y` is
reached twice. -/
lemma one_le_defect_nbr {x y v : V} {i₁ i₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x i₁)
    (h₂ : l₂ ∈ nbw G x i₂) (k₁ : i₁ + 1 ≤ k) (k₂ : i₂ + 1 ≤ k) (e₁ : l₁.headD x = y)
    (e₂ : l₂.headD x = y) (hp : l₁.tail.head? ≠ l₂.tail.head?) (hv : G.Adj y v) :
    1 ≤ defect G k x v := by
  obtain ⟨a₁, j₁, hj₁, m₁⟩ := stepTo_mem h₁ (e₁ ▸ hv)
  obtain ⟨a₂, j₂, hj₂, m₂⟩ := stepTo_mem h₂ (e₂ ▸ hv)
  exact one_le_defect m₁ m₂ (by omega) (by omega)
    (stepTo_ne h₁ h₂ e₁ e₂ (fun c => hp (by rw [c])) hp) a₁ a₂

/-- **A triangle costs `2d`.** -/
lemma triangle (h : Reg G d k e) (hk : 4 ≤ k) {x a b : V} (hxa : G.Adj x a) (hab : G.Adj a b)
    (hbx : G.Adj b x) : 2 * d ≤ e := by
  have w0 : [x] ∈ nbw G x 0 := mem_nbw_zero.mpr rfl
  have one : ∀ z, G.Adj x z → [z, x] ∈ nbw G x 1 := fun z hz =>
    mem_nbw_succ.mpr ⟨z, [x], rfl, w0, by simpa using hz, by simp⟩
  have two : ∀ {p q}, G.Adj x p → G.Adj p q → G.Adj q x → [q, p, x] ∈ nbw G x 2 :=
    fun {p q} h1 h2 h3 => mem_nbw_succ.mpr ⟨q, _, rfl, one p h1, by simpa using h2,
      by simpa using h3.ne⟩
  have three : ∀ {p q}, G.Adj x p → G.Adj p q → G.Adj q x → [x, q, p, x] ∈ nbw G x 3 :=
    fun {p q} h1 h2 h3 => mem_nbw_succ.mpr ⟨x, _, rfl, two h1 h2 h3, by simpa using h3,
      by simpa using h1.ne⟩
  have four : ∀ {p q z}, G.Adj x p → G.Adj p q → G.Adj q x → G.Adj x z → z ≠ q →
      [z, x, q, p, x] ∈ nbw G x 4 :=
    fun {p q z} h1 h2 h3 h4 h5 => mem_nbw_succ.mpr ⟨z, _, rfl, three h1 h2 h3, by simpa using h4,
      by simpa using h5⟩
  have hne := hab.ne
  have key := h.sum_le x (insert x (G.neighborFinset x)) (fun w => if w = a ∨ w = b then 1 else 2)
    (by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · rw [ite_eq_right (by rintro (c | c); exacts [hxa.ne c, hbx.ne c.symm])]
        exact two_le_defect w0 (three hxa hab hbx) (three hbx.symm hab.symm hxa.symm) (by omega)
          (by omega) (by omega) (by simp) (by simp) (by simp [hne.symm]) rfl rfl rfl
      · rw [mem_neighborFinset] at hw
        split_ifs with c
        · rcases c with rfl | rfl
          · exact one_le_defect (one _ hxa) (two hbx.symm hab.symm hxa.symm) (by omega) (by omega)
              (by simp) rfl rfl
          · exact one_le_defect (one _ hbx.symm) (two hxa hab hbx) (by omega) (by omega)
              (by simp) rfl rfl
        · push Not at c
          exact two_le_defect (one _ hw) (four hxa hab hbx hw c.2)
            (four hbx.symm hab.symm hxa.symm hw c.1) (by omega) (by omega) (by omega) (by simp)
            (by simp) (by simp [hne.symm]) rfl rfl rfl)
  rw [sum_insert (by simp), ite_eq_right (by rintro (c | c); exacts [hxa.ne c, hbx.ne c.symm])]
    at key
  have total : ∑ w ∈ G.neighborFinset x, ((if w = a ∨ w = b then 1 else 2) +
      ((if w = a then 1 else 0) + if w = b then 1 else 0)) = ∑ w ∈ G.neighborFinset x, 2 := by
    refine sum_congr rfl fun w _ => ?_
    by_cases c1 : w = a
    · subst c1; simp [hne]
    · by_cases c2 : w = b
      · subst c2; simp [c1]
      · simp [c1, c2]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (by simpa using hxa),
    ite_eq_left (by simpa using hbx.symm), sum_const, card_neighborFinset_eq_degree,
    h.regular.degree_eq, smul_eq_mul] at total
  omega

/-- **Girth.** If `k ≥ 4` and `e < 2d`, two different walks with the same two ends have total
length at least `2k - 2`. -/
theorem Reg.longPairs (h : Reg G d k e) (hk : 4 ≤ k) (he : e < 2 * d) :
    LongPairs G (2 * k - 2) := by
  refine longPairs_of_balanced fun x L₁ L₂ W₁ W₂ h₁ h₂ hend hp hle hle' hg => ?_
  rcases L₁ with _ | L
  · obtain rfl : L₂ = 0 := by omega
    rw [mem_nbw_zero.mp h₁, mem_nbw_zero.mp h₂] at hp
    exact hp rfl
  obtain ⟨y, l, rfl, hl, hadj, hnb⟩ := mem_nbw_succ.mp h₁
  rw [List.headD_cons] at hend
  set u := l.headD x with hu
  have hh : l.head? = some u := by
    rcases l with _ | ⟨a, r⟩
    · exact absurd rfl (ne_nil_of_mem_nbw hl)
    · rfl
  have hh₂ : W₂.head? = some y := by
    rcases W₂ with _ | ⟨a, r⟩
    · exact absurd rfl (ne_nil_of_mem_nbw h₂)
    · rw [hend]; rfl
  have hp' : some u ≠ W₂.tail.head? := by rwa [List.tail_cons, hh] at hp
  have h₂' : u :: W₂ ∈ nbw G x (L₂ + 1) :=
    mem_nbw_succ.mpr ⟨_, W₂, rfl, h₂, by rw [← hend]; exact hadj.symm, hp'⟩
  by_cases tri : ∃ z, G.Adj y z ∧ G.Adj z u
  · obtain ⟨z, h1, h2⟩ := tri
    have := triangle h hk h1 h2 hadj
    omega
  have disj : Disjoint (G.neighborFinset y) (G.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro z hy hz
    rw [mem_neighborFinset] at hy hz
    exact tri ⟨z, hy, hz.symm⟩
  have := h.card_le x (G.neighborFinset y ∪ G.neighborFinset u) (by
    intro v hv
    rcases mem_union.mp hv with hv | hv <;> rw [mem_neighborFinset] at hv
    · exact one_le_defect_nbr h₁ h₂ (by omega) (by omega) rfl hend.symm hp hv
    · exact one_le_defect_nbr hl h₂' (by omega) (by omega) rfl rfl
        (by rw [List.tail_cons, hh₂]; exact Ne.symm hnb) hv)
  rw [card_union_of_disjoint disj, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    h.regular.degree_eq, h.regular.degree_eq] at this
  omega

end LeapsInBounds.Proofs.RegularWindow
