module

public import LeapsInBounds.Proofs.CubicCycles
import Mathlib.Tactic

/-!
# Graphs in which short walks are determined by their ends, any degree

`Gir G D`: `G` is connected and non-backtracking walks of length at most `D - 1` from a vertex are
determined by their ends (girth at least `2D - 1`). No degree assumption. Every pair of walks of
length at most `D` with a common end then comes from a cycle (`cycle_of_repeat`). The lemmas up to
`cycle_of_repeat` are those of `CubicGirth`, whose proofs do not use the degree.

The last section has facts about a cycle through a vertex: its two halves are walks with a common
end (`cycle_walks`), and they determine the cycle (`cycle_ext`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularGirth

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Connected, `D ≥ 2`, and walks of length `≤ D - 1` unique (no degree or diameter assumption). -/
structure Gir (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Prop where
  conn : G.Connected
  two_le : 2 ≤ D
  uniq : ∀ x (l₁ l₂ : List V), l₁ ∈ nbwLE G x (D - 1) → l₂ ∈ nbwLE G x (D - 1) →
    l₁.headD x = l₂.headD x → l₁ = l₂

namespace Gir

variable {D : ℕ} (h : Gir G D)
include h

theorem unique (x : V) {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x (D - 1)) (h₂ : l₂ ∈ nbwLE G x (D - 1))
    (he : l₁.headD x = l₂.headD x) : l₁ = l₂ :=
  h.uniq x l₁ l₂ h₁ h₂ he

theorem firstStep_ne (x : V) {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (hj₁ : j₁ ≤ D) (hj₂ : j₂ ≤ D) (he : l₁.headD x = l₂.headD x)
    (hne : l₁ ≠ l₂) : firstStep l₁ ≠ firstStep l₂ := by
  intro hf
  rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
  · exact hne (by rw [mem_nbw_zero.mp h₁, mem_nbw_zero.mp h₂])
  · obtain ⟨s, hs, hadj⟩ := firstStep_adj h₂
    rw [mem_nbw_zero.mp h₁, hs] at hf
    simp [firstStep] at hf
    exact hadj.ne hf
  · obtain ⟨s, hs, hadj⟩ := firstStep_adj h₁
    rw [mem_nbw_zero.mp h₂, hs] at hf
    simp [firstStep] at hf
    exact hadj.ne hf.symm
  · obtain ⟨s₁, hs₁, hd₁, hhd₁⟩ := dropLast_mem_nbw h₁
    obtain ⟨s₂, hs₂, hd₂, hhd₂⟩ := dropLast_mem_nbw h₂
    rw [hs₁, hs₂, Option.some.injEq] at hf
    subst hf
    have := h.unique s₁ (mem_nbwLE hd₁ (by omega)) (mem_nbwLE hd₂ (by omega))
      (by rw [hhd₁, hhd₂, he])
    exact hne (eq_of_dropLast_eq h₁ h₂ this)

/-- Two different walks of length at most `D` to the same vertex arrive from different
vertices. -/
theorem pred_ne (x : V) {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (hj₁ : j₁ ≤ D) (hj₂ : j₂ ≤ D) (he : l₁.headD x = l₂.headD x)
    (hne : l₁ ≠ l₂) : l₁.tail.head? ≠ l₂.tail.head? := by
  intro hp
  rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
  · exact hne (by rw [mem_nbw_zero.mp h₁, mem_nbw_zero.mp h₂])
  · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₂
    rw [mem_nbw_zero.mp h₁] at hp; rw [hs] at hp; simp at hp
  · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₁
    rw [mem_nbw_zero.mp h₂] at hp; rw [hs] at hp; simp at hp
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
    have := h.unique x (mem_nbwLE hl₁ (by omega)) (mem_nbwLE hl₂ (by omega)) hh
    exact hne (by rw [this])

/-- Positions up to `D - 1` along a walk are distances. -/
theorem dist_pos (x : V) {j k : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hk : k ≤ j) (hkD : k + 1 ≤ D) :
    G.dist x (pos x l k) = k := by
  obtain ⟨hp, hph⟩ := prefix_mem_nbw hl hk
  obtain ⟨q, hq, hqh, -⟩ := exists_nbw_of_dist h.conn x (G.dist x (pos x l k)) _ rfl
  have hd := dist_head_le h.conn hp
  rw [hph] at hd
  have := h.unique x (mem_nbwLE hp (by omega)) (mem_nbwLE hq (by omega)) (by rw [hph, hqh])
  have e1 := length_of_mem_nbw hp
  have e2 := length_of_mem_nbw hq
  rw [this] at e1
  omega

/-- There is no closed walk of length between `1` and `D`. -/
theorem no_closed (x : V) {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hj1 : 1 ≤ j) (hjD : j ≤ D)
    (hx : l.headD x = x) : False := by
  have hadj := adj_pos hl (show j - 1 < j by omega)
  rw [show j - 1 + 1 = j by omega, pos_length hl, hx] at hadj
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
  · rw [pos_zero hl] at hadj; exact hadj.ne rfl
  · obtain ⟨u, l', rfl, hl', -, hnb⟩ := mem_nbw_succ.mp hl
    obtain ⟨a, l'', rfl, hl'', -, -⟩ := mem_nbw_succ.mp hl'
    rw [mem_nbw_zero.mp hl''] at hnb
    simp only [List.headD_cons] at hx
    simp [hx] at hnb
  · have hd := h.dist_pos x hl (show j - 1 ≤ j by omega) (by omega)
    rw [dist_eq_one_iff_adj.mpr hadj.symm] at hd
    omega

/-- Positions along a walk of length at most `D` are distinct. -/
theorem pos_inj (x : V) {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hjD : j ≤ D) {a b : ℕ}
    (ha : a ≤ j) (hb : b ≤ j) (he : pos x l a = pos x l b) : a = b := by
  wlog hab : a < b generalizing a b
  · rcases Nat.lt_or_ge b a with h' | h'
    · exact (this hb ha he.symm h').symm
    · omega
  rcases Nat.lt_or_ge b D with hbD | hbD
  · have := h.dist_pos x hl ha (by omega)
    rw [he, h.dist_pos x hl hb (by omega)] at this
    exact this.symm
  · -- `b = j = D`: two prefixes end at the same vertex
    have hbj : b = j := by omega
    subst hbj
    obtain ⟨hpa, hpah⟩ := prefix_mem_nbw hl ha
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rw [pos_zero hl, pos_length hl] at he
      exact (h.no_closed x hl (by omega) hjD he.symm).elim
    · have hne : l.drop (b - a) ≠ l := by
        intro heq
        have := length_of_mem_nbw hpa
        rw [heq, length_of_mem_nbw hl] at this
        omega
      have hfs := h.firstStep_ne x hpa hl (by omega) hjD (by rw [hpah, he, pos_length hl]) hne
      exact (hfs (firstStep_prefix hl ha1 ha)).elim

/-- The two walks of a repeat have length at least `1` and total length at least `2D - 1`. -/
theorem repeat_lengths (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x)
    (hne : W₁ ≠ W₂) : 1 ≤ L₁ ∧ 1 ≤ L₂ ∧ 2 * D - 1 ≤ L₁ + L₂ := by
  have one_le : ∀ {L L' : ℕ} {U U' : List V}, U ∈ nbw G x L → U' ∈ nbw G x L' → L' ≤ D →
      U.headD x = U'.headD x → U ≠ U' → 1 ≤ L := by
    intro L L' U U' hU hU' hL' heU hneU
    by_contra h0
    have : L = 0 := by omega
    subst this
    rw [mem_nbw_zero.mp hU] at heU hneU
    rcases Nat.eq_zero_or_pos L' with rfl | hL'1
    · exact hneU (mem_nbw_zero.mp hU').symm
    · exact h.no_closed x hU' hL'1 hL' (by simpa using heU.symm)
  have hl1 := one_le h₁ h₂ hL₂ he hne
  have hl2 := one_le h₂ h₁ hL₁ he.symm (Ne.symm hne)
  refine ⟨hl1, hl2, ?_⟩
  by_contra hlt
  push Not at hlt
  have hjunc := h.pred_ne x h₁ h₂ hL₁ hL₂ he hne
  have hfirst := h.firstStep_ne x h₁ h₂ hL₁ hL₂ he hne
  rcases le_total L₂ L₁ with hle | hle
  · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, -, -, hUne⟩ :=
      rebalance (R := D - 1) h₁ h₂ he hjunc hfirst (by omega) hle hl2
    exact hUne (h.unique x hU₁ hU₂ hUe)
  · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, -, -, hUne⟩ :=
      rebalance (R := D - 1) h₂ h₁ he.symm (Ne.symm hjunc) (Ne.symm hfirst) (by omega) hle hl1
    exact hUne (h.unique x hU₁ hU₂ hUe)

/-- Two walks of a repeat do not meet before their common end. -/
theorem repeat_cross (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x)
    (hne : W₁ ≠ W₂) {a b : ℕ} (ha : a ≤ L₁) (hb1 : 1 ≤ b) (hb : b + 1 ≤ L₂) :
    pos x W₁ a ≠ pos x W₂ b := by
  intro heq
  rcases Nat.lt_or_ge a D with haD | haD
  · have da := h.dist_pos x h₁ ha (by omega)
    have db := h.dist_pos x h₂ (show b ≤ L₂ by omega) (by omega)
    rw [heq, db] at da
    rw [← da] at ha heq
    obtain ⟨p₁, hp₁⟩ := prefix_mem_nbw h₁ ha
    obtain ⟨p₂, hp₂⟩ := prefix_mem_nbw h₂ (show b ≤ L₂ by omega)
    have := h.unique x (mem_nbwLE p₁ (by omega)) (mem_nbwLE p₂ (by omega)) (by rw [hp₁, hp₂, heq])
    have hf := congrArg firstStep this
    rw [firstStep_prefix h₁ hb1 ha, firstStep_prefix h₂ hb1 (by omega)] at hf
    exact h.firstStep_ne x h₁ h₂ hL₁ hL₂ he hne hf
  · have haL : a = L₁ := by omega
    rw [haL, pos_length h₁, he, ← pos_length h₂] at heq
    have := h.pos_inj x h₂ hL₂ le_rfl (show b ≤ L₂ by omega) heq
    omega

/-- **Repeat ⇒ cycle.** The two walks of a repeat at `x` form a cycle of length `L₁ + L₂`
through `x`: `c k` is `k` steps along `W₁`, and `c (-k)` is `k` steps along `W₂`. -/
theorem cycle_of_repeat (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x)
    (hne : W₁ ≠ W₂) (N : ℕ) (hN : L₁ + L₂ = N) :
    ∃ c : ZMod N → V, IsCycleMap G N c ∧
      (∀ k, k ≤ L₁ → c k = pos x W₁ k) ∧ (∀ k, k ≤ L₂ → c (-(k : ZMod N)) = pos x W₂ k) := by
  subst hN
  obtain ⟨hl1, hl2, hsum⟩ := h.repeat_lengths x h₁ h₂ hL₁ hL₂ he hne
  have hD := h.two_le
  set n := L₁ + L₂ with hn
  have : NeZero n := ⟨by omega⟩
  have hheads : pos x W₁ L₁ = pos x W₂ L₂ := by rw [pos_length h₁, pos_length h₂, he]
  have hx : pos x W₁ 0 = pos x W₂ 0 := by rw [pos_zero h₁, pos_zero h₂]
  let c : ZMod n → V := fun i => if i.val ≤ L₁ then pos x W₁ i.val else pos x W₂ (n - i.val)
  have hc_lo : ∀ v, v ≤ L₁ → c (v : ZMod n) = pos x W₁ v := by
    intro v hv
    simp only [c, ZMod.val_natCast_of_lt (show v < n by omega), ite_eq_left hv]
  have hc_hi : ∀ v, L₁ < v → v < n → c (v : ZMod n) = pos x W₂ (n - v) := by
    intro v hv1 hv2
    simp only [c, ZMod.val_natCast_of_lt hv2, ite_eq_right (show ¬ v ≤ L₁ by omega)]
  have hcast : ∀ i : ZMod n, i = (i.val : ZMod n) := fun i => (ZMod.natCast_zmod_val i).symm
  refine ⟨c, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- adjacency
    intro i
    obtain ⟨v, hv, rfl⟩ : ∃ v, v < n ∧ i = (v : ZMod n) := ⟨i.val, ZMod.val_lt i, hcast i⟩
    rcases Nat.lt_or_ge v L₁ with h1 | h1
    · rw [show ((v : ZMod n) + 1) = ((v + 1 : ℕ) : ZMod n) by push_cast; ring,
        hc_lo v h1.le, hc_lo (v + 1) h1]
      exact adj_pos h₁ h1
    · rcases Nat.lt_or_ge (v + 1) n with h2 | h2
      · rw [show ((v : ZMod n) + 1) = ((v + 1 : ℕ) : ZMod n) by push_cast; ring,
          hc_hi (v + 1) (by omega) h2]
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · subst h3
          rw [hc_lo _ le_rfl, hheads, show n - (L₁ + 1) = L₂ - 1 by omega]
          have := adj_pos h₂ (show L₂ - 1 < L₂ by omega)
          rw [show L₂ - 1 + 1 = L₂ by omega] at this
          exact this.symm
        · rw [hc_hi v h3 hv]
          have := adj_pos h₂ (show n - (v + 1) < L₂ by omega)
          rw [show n - (v + 1) + 1 = n - v by omega] at this
          exact this.symm
      · have hvn : v = n - 1 := by omega
        rw [show ((v : ZMod n) + 1) = ((0 : ℕ) : ZMod n) by
          rw [hvn, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, Nat.cast_zero]; ring]
        rw [hc_lo 0 (by omega), hx]
        have hlast := (adj_pos h₂ (show 0 < L₂ by omega)).symm
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · have h4 : L₂ = 1 := by omega
          rw [← h3, hc_lo _ le_rfl, hheads, h4]
          exact hlast
        · rw [hc_hi v h3 hv, show n - v = 1 by omega]
          exact hlast
  · -- injectivity
    intro i i' heq
    apply ZMod.val_injective
    have hv := ZMod.val_lt i
    have hv' := ZMod.val_lt i'
    rw [hcast i, hcast i'] at heq
    rcases Nat.lt_or_ge L₁ i.val with a1 | a1 <;> rcases Nat.lt_or_ge L₁ i'.val with a2 | a2
    · rw [hc_hi _ a1 hv, hc_hi _ a2 hv'] at heq
      have := h.pos_inj x h₂ hL₂ (show n - i.val ≤ L₂ by omega) (show n - i'.val ≤ L₂ by omega) heq
      omega
    · rw [hc_hi _ a1 hv, hc_lo _ a2] at heq
      exact absurd heq.symm (h.repeat_cross x h₁ h₂ hL₁ hL₂ he hne a2 (by omega) (by omega))
    · rw [hc_lo _ a1, hc_hi _ a2 hv'] at heq
      exact absurd heq (h.repeat_cross x h₁ h₂ hL₁ hL₂ he hne a1 (by omega) (by omega))
    · rw [hc_lo _ a1, hc_lo _ a2] at heq
      exact h.pos_inj x h₁ hL₁ a1 a2 heq
  · exact hc_lo
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.cast_zero, neg_zero]
      rw [show (0 : ZMod n) = ((0 : ℕ) : ZMod n) by simp, hc_lo 0 (by omega), hx]
    · have hneg : -(k : ZMod n) = ((n - k : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hneg]
      rcases Nat.eq_or_lt_of_le hk with hk2 | hk2
      · rw [hk2, show n - L₂ = L₁ by omega, hc_lo _ le_rfl, hheads]
      · rw [hc_hi _ (by omega) (by omega), show n - (n - k) = k by omega]

/-- **Girth.** There is no cycle of length less than `2D - 1`. -/
theorem le_of_isCycleMap {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → V} (hc : IsCycleMap G n c) :
    2 * D - 1 ≤ n := by
  by_contra hlt
  have hm₁ := arc_mem_nbw hn hc 0 (n / 2)
  have hm₂ := arc_mem_nbw hn hc.reflect 0 (n - n / 2)
  simp only [neg_zero] at hm₂
  have he : (arc c 0 (n / 2)).headD (c 0) =
      (arc (fun j => c (-j)) 0 (n - n / 2)).headD (c 0) := by
    rw [headD_arc, headD_arc]
    have : ((n / 2 : ℕ) : ZMod n) + ((n - n / 2 : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_add, show n / 2 + (n - n / 2) = n by omega, ZMod.natCast_self]
    exact congrArg c (by linear_combination this)
  have heq := h.unique (c 0) (mem_nbwLE hm₁ (by omega)) (mem_nbwLE hm₂ (by omega)) he
  have e₁ := reverse_arc_getElem? c 0 (n / 2) (by omega)
  have e₂ := reverse_arc_getElem? (fun j => c (-j)) 0 (n - n / 2) (by omega)
  rw [heq, e₂] at e₁
  simp only [zero_add, Option.some.injEq] at e₁
  have := hc.inj e₁
  exact two_ne_zero_zmod hn (by linear_combination -this)

/-- **Two walks, any lengths.** Two different non-backtracking walks with the same two endpoints
have total length at least `2D - 1`. -/
theorem two_mul_sub_one_le_add {v : V} {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G v L₁)
    (h₂ : W₂ ∈ nbw G v L₂) (he : W₁.headD v = W₂.headD v) (hne : W₁ ≠ W₂) :
    2 * D - 1 ≤ L₁ + L₂ := by
  have hD := h.two_le
  suffices key : ∀ n, n + 1 < 2 * D → ∀ (v : V) (L₁ L₂ : ℕ) (W₁ W₂ : List V), L₁ + L₂ = n →
      W₁ ∈ nbw G v L₁ → W₂ ∈ nbw G v L₂ → W₁.headD v = W₂.headD v → W₁ = W₂ by
    by_contra hlt
    exact hne (key _ (by omega) v L₁ L₂ W₁ W₂ rfl h₁ h₂ he)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    -- both walks of positive length
    have pos : ∀ (v : V) (L₁ L₂ : ℕ) (W₁ W₂ : List V), L₁ + L₂ = n → 1 ≤ L₁ → 1 ≤ L₂ →
        W₁ ∈ nbw G v L₁ → W₂ ∈ nbw G v L₂ → W₁.headD v = W₂.headD v → W₁ = W₂ := by
      intro v L₁ L₂ W₁ W₂ hs h1 h2 h₁ h₂ he
      by_contra hne
      obtain ⟨a, rfl⟩ : ∃ a, L₁ = a + 1 := ⟨L₁ - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, L₂ = b + 1 := ⟨L₂ - 1, by omega⟩
      by_cases hp : W₁.tail.head? = W₂.tail.head?
      · -- cancel the last step
        obtain ⟨u₁, l₁, rfl, m₁, -, -⟩ := mem_nbw_succ.mp h₁
        obtain ⟨u₂, l₂, rfl, m₂, -, -⟩ := mem_nbw_succ.mp h₂
        simp only [List.headD_cons] at he
        subst he
        simp only [List.tail_cons] at hp
        have hh : l₁.headD v = l₂.headD v := by
          rcases l₁ with _ | ⟨x, r⟩
          · exact absurd rfl (ne_nil_of_mem_nbw m₁)
          · rcases l₂ with _ | ⟨y, r'⟩
            · exact absurd rfl (ne_nil_of_mem_nbw m₂)
            · simpa using hp
        exact hne (by rw [ih (a + b) (by omega) (by omega) v a b l₁ l₂ rfl m₁ m₂ hh])
      by_cases hf : firstStep W₁ = firstStep W₂
      · -- cancel the first step
        obtain ⟨s₁, hs₁, hd₁, hhd₁⟩ := dropLast_mem_nbw h₁
        obtain ⟨s₂, hs₂, hd₂, hhd₂⟩ := dropLast_mem_nbw h₂
        rw [hs₁, hs₂, Option.some.injEq] at hf
        subst hf
        have := ih (a + b) (by omega) (by omega) s₁ a b _ _ rfl hd₁ hd₂ (by rw [hhd₁, hhd₂, he])
        exact hne (eq_of_dropLast_eq h₁ h₂ this)
      rcases le_total (b + 1) (a + 1) with hle | hle
      · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, -, -, hUne⟩ :=
          rebalance (R := D - 1) h₁ h₂ he hp hf (by omega) hle h2
        exact hUne (h.unique v hU₁ hU₂ hUe)
      · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, -, -, hUne⟩ :=
          rebalance (R := D - 1) h₂ h₁ he.symm (Ne.symm hp) (Ne.symm hf) (by omega) hle h1
        exact hUne (h.unique v hU₁ hU₂ hUe)
    -- one walk of length zero: split the closed walk into its last edge and the rest
    have zero : ∀ (v : V) (L : ℕ) (W : List V), L = n → W ∈ nbw G v L → W.headD v = v →
        W = [v] := by
      intro v L W hL hW hWv
      rcases L with _ | L
      · exact mem_nbw_zero.mp hW
      exfalso
      obtain ⟨u, l, rfl, m, hadj, hnb⟩ := mem_nbw_succ.mp hW
      simp only [List.headD_cons] at hWv
      rw [hWv] at hadj hnb
      have step : [l.headD v, v] ∈ nbw G v 1 :=
        mem_nbw_succ.mpr ⟨_, [v], rfl, mem_nbw_zero.mpr rfl, by simpa using hadj.symm, by simp⟩
      have hL1 : 1 ≤ L := by
        rcases L with _ | L
        · rw [mem_nbw_zero.mp m] at hadj
          exact (hadj.ne rfl).elim
        · omega
      have hl := pos v L 1 l _ (by omega) hL1 le_rfl m step rfl
      apply hnb
      rw [hl]
      rfl
    intro v L₁ L₂ W₁ W₂ hs h₁ h₂ he
    rcases Nat.eq_zero_or_pos L₁ with h1 | h1
    · subst h1
      have e : W₂.headD v = v := by rw [← he, mem_nbw_zero.mp h₁]; rfl
      rw [mem_nbw_zero.mp h₁, zero v L₂ W₂ (by omega) h₂ e]
    rcases Nat.eq_zero_or_pos L₂ with h2 | h2
    · subst h2
      have e : W₁.headD v = v := by rw [he, mem_nbw_zero.mp h₂]; rfl
      rw [mem_nbw_zero.mp h₂, zero v L₁ W₁ (by omega) h₁ e]
    exact pos v L₁ L₂ W₁ W₂ hs h1 h2 h₁ h₂ he

end Gir

/-! ### A cycle through a vertex -/

/-- The two ways round a cycle from `c 0`, of lengths `k₁ + k₂ = n`, are different walks with a
common end. -/
theorem cycle_walks {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → V} (hc : IsCycleMap G n c) {k₁ k₂ : ℕ}
    (hk : k₁ + k₂ = n) :
    arc c 0 k₁ ∈ nbw G (c 0) k₁ ∧ arc (fun j => c (-j)) 0 k₂ ∈ nbw G (c 0) k₂ ∧
      (arc c 0 k₁).headD (c 0) = c (k₁ : ZMod n) ∧
      (arc (fun j => c (-j)) 0 k₂).headD (c 0) = c (k₁ : ZMod n) ∧
      arc c 0 k₁ ≠ arc (fun j => c (-j)) 0 k₂ := by
  have hm₁ := arc_mem_nbw hn hc 0 k₁
  have hm₂ := arc_mem_nbw hn hc.reflect 0 k₂
  simp only [neg_zero] at hm₂
  refine ⟨hm₁, hm₂, by rw [headD_arc, zero_add], ?_, ?_⟩
  · rw [headD_arc, zero_add]
    have : ((k₁ : ℕ) : ZMod n) + (k₂ : ℕ) = 0 := by
      rw [← Nat.cast_add, hk, ZMod.natCast_self]
    exact congrArg c (by linear_combination -this)
  · intro heq
    have l₁ := length_of_mem_nbw hm₁
    have l₂ := length_of_mem_nbw hm₂
    rw [heq, l₂] at l₁
    have e₁ := reverse_arc_getElem? c 0 k₁ (by omega)
    have e₂ := reverse_arc_getElem? (fun j => c (-j)) 0 k₂ (by omega)
    rw [heq, e₂] at e₁
    simp only [zero_add, Option.some.injEq] at e₁
    have := hc.inj e₁
    exact two_ne_zero_zmod hn (by linear_combination -this)

lemma eq_on_of_arc_eq {n : ℕ} {c e : ZMod n → V} {i : ZMod n} :
    ∀ {k : ℕ}, arc c i k = arc e i k → ∀ v, v ≤ k → c (i + v) = e (i + v)
  | 0, h, v, hv => by
    obtain rfl : v = 0 := by omega
    simpa [arc] using h
  | k + 1, h, v, hv => by
    rw [arc, arc] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rcases Nat.eq_or_lt_of_le hv with rfl | hv'
    · exact h1
    · exact eq_on_of_arc_eq h2 v (by omega)

/-- A cycle is determined by its two halves from `0`. -/
theorem cycle_ext {n : ℕ} [NeZero n] {c e : ZMod n → V} {k₁ k₂ : ℕ} (hk : k₁ + k₂ = n)
    (h₁ : arc c 0 k₁ = arc e 0 k₁)
    (h₂ : arc (fun j => c (-j)) 0 k₂ = arc (fun j => e (-j)) 0 k₂) : c = e := by
  funext i
  obtain ⟨v, hv, rfl⟩ : ∃ v, v < n ∧ i = (v : ZMod n) :=
    ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
  by_cases hvk : v ≤ k₁
  · simpa using eq_on_of_arc_eq h₁ v hvk
  · have := eq_on_of_arc_eq h₂ (n - v) (by omega)
    simp only [zero_add] at this
    rw [Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub, neg_neg] at this
    exact this

end LeapsInBounds.Proofs.RegularGirth
