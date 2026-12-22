module

public import LeapsInBounds.Proofs.RegularWindowFacts
public import LeapsInBounds.Proofs.RegularWindowTwoRows
import Mathlib.Tactic

/-!
# Regular graphs of defect less than `2d`: the trace facts

`two_facts`: a connected `d`-regular graph of diameter at most `k ≥ 4` with `M(d, k) - e` vertices,
`d < e < 2d`, satisfies `TwoFacts G d k e r`, where `r` counts the pairs `(x, p)` with two walks of
length `k - 1` from `x` to `p`; there is at most one `p` for each `x`. This sums the statements of
`RegularWindowTwoRows` over the rows. The lower bound on `e` is not needed (`two_facts_of_lt`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

lemma t1_eq (i : ℕ) :
    t1 G k i = ((∑ x, ∑ y, walkNum G i x y * defect G k x y : ℕ) : ℝ) := by
  rw [t1, tr_mul_eq]
  push_cast
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [def_symm y x]
  rfl

section

variable (h : Reg G d k e) (hk : 4 ≤ k) (he : e < 2 * d)
include h hk he

/-- `∑_{i < k} tr (F i M) ≤ c (n + r)` for a symmetric `M ≥ 0` with row sums `c`. -/
lemma sum_trace_le_ant (M : Matrix V V ℝ) (nn : ∀ x y, 0 ≤ M x y) (sym : ∀ x y, M y x = M x y)
    {c : ℝ} (row : ∀ x, ∑ y, M x y = c) :
    ∑ i ∈ range k, (walkMat G ℝ i * M).trace ≤
      c * (Fintype.card V + (∑ x, ant G k x : ℕ)) := by
  simp only [tr_mul_eq]
  rw [sum_comm]
  have one : ∀ x, ∑ i ∈ range k, ∑ y, walkMat G ℝ i x y * M y x ≤ c * (1 + (ant G k x : ℝ)) := by
    intro x
    rw [sum_comm]
    have point : ∀ y, ∑ i ∈ range k, walkMat G ℝ i x y * M y x ≤
        M x y + if 2 ≤ walkNum G (k - 1) x y then M x y else 0 := by
      intro y
      rw [← sum_mul, sym x y]
      simp only [walkMat, Matrix.of_apply]
      rw [← Nat.cast_sum]
      have pos := nn x y
      rcases sum_walkNum_le h hk he x y with a | ⟨a, b⟩
      · have : ((∑ i ∈ range k, walkNum G i x y : ℕ) : ℝ) ≤ 1 := by exact_mod_cast a
        have := mul_le_of_le_one_left pos this
        split_ifs <;> linarith
      · rw [b, ite_eq_left (by omega)]
        push_cast; linarith
    refine (sum_le_sum fun y _ => point y).trans ?_
    rw [sum_add_distrib, row x, ← sum_filter, mul_add, mul_one]
    gcongr
    have : ∀ p ∈ univ.filter (fun p => 2 ≤ walkNum G (k - 1) x p), M x p ≤ c := fun p _ => by
      rw [← row x]
      exact single_le_sum (f := fun y => M x y) (fun y _ => nn x y) (mem_univ p)
    have := sum_le_card_nsmul _ _ _ this
    rwa [nsmul_eq_mul, mul_comm] at this
  refine (sum_le_sum fun x _ => one x).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_sum]

/-- The trace facts, for every `e < 2d`. -/
theorem two_facts_of_lt : TwoFacts G d k e (∑ x, ant G k x) := by
  have P := h.longPairs hk he
  have diag : ∀ x, defect G k x x = 0 := fun x =>
    defect_eq_zero h hk he (i := 0) (by omega) (by rw [walkNum_zero]; simp)
  refine ⟨?_, diag, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := sum_le_sum fun x (_ : x ∈ univ) => ant_le_one h hk he x
    simpa using this
  · simp only [t0, Matrix.trace, Matrix.diag, walkMat, Matrix.of_apply]
    split_ifs with h0
    · subst h0; simp [walkNum_zero]
    · exact sum_eq_zero fun x _ => by
        rw [P.walkNum_self (by omega) (by omega), Nat.cast_zero]
  · rw [t1_eq, Nat.cast_eq_zero]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    rcases Nat.eq_zero_or_pos (walkNum G i x y) with c | c
    · rw [c, zero_mul]
    · rw [defect_eq_zero h hk he hi c, mul_zero]
  · rw [t1_eq, sum_congr rfl fun x _ => sum_two h hk he x, ← mul_sum]
    push_cast; ring
  · have key := sum_le_sum fun x (_ : x ∈ univ) => sum_one_le h hk he x
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
      ← mul_sum] at key
    have key' : ((∑ x, ∑ y, walkNum G (k - 1) x y * defect G k x y : ℕ) : ℝ) +
        2 * d * ((∑ x, ant G k x : ℕ) : ℝ) ≤
          Fintype.card V * e + e * ((∑ x, ant G k x : ℕ) : ℝ) := by exact_mod_cast key
    rw [t1_eq]
    linarith
  · exact sum_trace_le_ant h hk he _ (T_nonneg h) T_symm (T_row h)
  · exact sum_trace_le_ant h hk he _ (R_nonneg h diag) R_symm (R_row h)

end

/-- **The trace facts for `d < e < 2d`**, `k ≥ 4`. -/
theorem two_facts (h : Reg G d k e) (_hd : 3 ≤ d) (hk : 4 ≤ k) (_he : d < e)
    (he' : e + 1 ≤ 2 * d) : ∃ r, TwoFacts G d k e r :=
  ⟨_, two_facts_of_lt h hk he'⟩

end LeapsInBounds.Proofs.RegularWindow
