module

public import LeapsInBounds.Proofs.RegularWindowGeneral
public import LeapsInBounds.Proofs.RegularWindowTwoGraph
import Mathlib.Tactic

/-!
# Window certificates for `d < e < 2d`

For `k ≥ 4` the graph has girth at least `2k - 2`; with `r` the number of vertices on a cycle of
length `2k - 2` (`TwoFacts`, proved in `RegularWindowTwoGraph`): `tr (F (k-2) B) = 2 r`,
`0 ≤ tr (F (k-1) B) ≤ e n - (2d - e) r`, `∑_{i<k} tr (F i T) ≤ (e² - e)(n + r)` and the same for
`R` with `e (e-1)²`. The bound is affine in `r`, so `budgetTwo` takes its value at `r = 0` or
`r = n`. `no_reg_of_cert2` is the exclusion theorem.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset Matrix LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-- The bound on `∑_{i<k} (c_i1 tr(F i B) + c_i2 tr(F i T) + c_i3 tr(F i R))` for given `r`. -/
def phi (d k e : ℕ) (n r : ℤ) (c : Cert) : ℤ :=
  2 * r * c.co (k - 2) 1 + max 0 (c.co (k - 1) 1) * (e * n - (2 * d - e) * r) +
    imax (fun i => c.co i 2) k * (((e : ℤ) ^ 2 - e) * (n + r)) +
    imax (fun i => c.co i 3) k * ((e : ℤ) * ((e : ℤ) - 1) ^ 2 * (n + r))

def budgetTwo (d k e : ℕ) (n : ℤ) (c : Cert) : ℤ := max (phi d k e n 0 c) (phi d k e n n c)

/-- `phi` is affine in `r`. -/
lemma phi_le (d k e : ℕ) (n r : ℤ) (c : Cert) (r0 : 0 ≤ r) (rn : r ≤ n) :
    phi d k e n r c ≤ budgetTwo d k e n c := by
  set s : ℤ := 2 * c.co (k - 2) 1 - max 0 (c.co (k - 1) 1) * (2 * d - e) +
    imax (fun i => c.co i 2) k * ((e : ℤ) ^ 2 - e) +
    imax (fun i => c.co i 3) k * ((e : ℤ) * ((e : ℤ) - 1) ^ 2) with hs
  have line : ∀ x : ℤ, phi d k e n x c = phi d k e n 0 c + x * s := fun x => by
    unfold phi; rw [hs]; ring
  unfold budgetTwo
  rw [line r, line n]
  rcases le_total 0 s with h | h
  · exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_right rn h])
  · exact le_max_of_le_left (by nlinarith [mul_nonpos_of_nonneg_of_nonpos r0 h])

lemma budgetTwo_spec {r : ℕ} (h : Reg G d k e) (F : TwoFacts G d k e r) (hk : 4 ≤ k)
    (c : Cert) :
    ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
      c.co i 3 * t3 G k e i) ≤ (budgetTwo d k e (Fintype.card V) c : ℝ) := by
  set n := Fintype.card V with hn
  have m0 : ∀ i, 0 ≤ t2 G k e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => T_nonneg h x y
  have r0 : ∀ i, 0 ≤ t3 G k e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => R_nonneg h F.diag x y
  have p0 : 0 ≤ t1 G k (k - 1) :=
    tr_mul_nonneg (fun x y => walk_nonneg _ x y) fun x y => def_nonneg x y
  have msum := F.sum2
  have rsum := F.sum3
  have p1 := F.tr1_one
  rw [← hn] at msum rsum p1
  have only : ∑ i ∈ range k, (c.co i 1 : ℝ) * t1 G k i =
      c.co (k - 2) 1 * (2 * r) + c.co (k - 1) 1 * t1 G k (k - 1) := by
    have sub : ({k - 2, k - 1} : Finset ℕ) ⊆ range k := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_range]; omega
    rw [← sum_subset sub, sum_pair (by omega), F.tr1_two]
    intro i hi hni
    simp only [mem_insert, mem_singleton, not_or] at hni
    rw [mem_range] at hi
    rw [F.tr1 i (by omega), mul_zero]
  rw [sum_add_distrib, sum_add_distrib, only]
  have le2 : ∑ i ∈ range k, (c.co i 2 : ℝ) * t2 G k e i ≤
      (imax (fun i => c.co i 2) k : ℤ) * (((e : ℝ) ^ 2 - e) * (n + r)) := by
    calc ∑ i ∈ range k, (c.co i 2 : ℝ) * t2 G k e i
        ≤ ∑ i ∈ range k, ((imax (fun i => c.co i 2) k : ℤ) : ℝ) * t2 G k e i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (m0 i)
          exact_mod_cast le_imax (fun i => c.co i 2) (mem_range.mp hi)
      _ = (imax (fun i => c.co i 2) k : ℤ) * ∑ i ∈ range k, t2 G k e i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left msum
          (by exact_mod_cast imax_nonneg (fun i => c.co i 2) k)
  have le3 : ∑ i ∈ range k, (c.co i 3 : ℝ) * t3 G k e i ≤
      (imax (fun i => c.co i 3) k : ℤ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * (n + r)) := by
    calc ∑ i ∈ range k, (c.co i 3 : ℝ) * t3 G k e i
        ≤ ∑ i ∈ range k, ((imax (fun i => c.co i 3) k : ℤ) : ℝ) * t3 G k e i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (r0 i)
          exact_mod_cast le_imax (fun i => c.co i 3) (mem_range.mp hi)
      _ = (imax (fun i => c.co i 3) k : ℤ) * ∑ i ∈ range k, t3 G k e i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left rsum
          (by exact_mod_cast imax_nonneg (fun i => c.co i 3) k)
  have le1 : (c.co (k - 1) 1 : ℝ) * t1 G k (k - 1) ≤
      (max 0 (c.co (k - 1) 1) : ℤ) * ((e : ℝ) * n - (2 * d - e) * r) := by
    calc (c.co (k - 1) 1 : ℝ) * t1 G k (k - 1)
        ≤ ((max 0 (c.co (k - 1) 1) : ℤ) : ℝ) * t1 G k (k - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 0 (c.co (k - 1) 1)) p0
      _ ≤ _ := mul_le_mul_of_nonneg_left p1 (by exact_mod_cast le_max_left 0 (c.co (k - 1) 1))
  have phiR : (phi d k e n r c : ℝ) = 2 * r * c.co (k - 2) 1 +
      (max 0 (c.co (k - 1) 1) : ℤ) * ((e : ℝ) * n - (2 * d - e) * r) +
      (imax (fun i => c.co i 2) k : ℤ) * (((e : ℝ) ^ 2 - e) * (n + r)) +
      (imax (fun i => c.co i 3) k : ℤ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * (n + r)) := by
    unfold phi
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
      Int.cast_mul]
    push_cast
    ring
  have le := phi_le d k e n r c (by positivity) (by exact_mod_cast F.r_le)
  have leR : (phi d k e n r c : ℝ) ≤ (budgetTwo d k e n c : ℝ) := by exact_mod_cast le
  rw [phiR] at leR
  linarith

/-- Each certificate bounds a weighted count of the eigenvalues in the windows. -/
theorem cert_sum_two {r : ℕ} (h : Reg G d k e) (F : TwoFacts G d k e r) (hk : 4 ≤ k) {DW : ℤ}
    {win : List (ℤ × ℤ)} (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Cert,
        certOK d k e (Fintype.card V) (budgetTwo d k e (Fintype.card V) c) DW win c = true →
          ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit :=
  cert_sum h F.diag F.tr0 (budgetTwo d k e (Fintype.card V)) (budgetTwo_spec h F hk) hw

/-- The range of `e` in which `two_facts` applies. -/
def rangeTwo (d k e : ℕ) : Bool := decide (3 ≤ d ∧ 4 ≤ k ∧ d < e ∧ e + 1 ≤ 2 * d)

def checkCert2 (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert) : Bool :=
  rangeTwo d k e &&
    pairOK d k e ((moore d k : ℤ) - e) (budgetTwo d k e ((moore d k : ℤ) - e)) DW win c₁ c₂

/-- **Exclusion by certificate**, `d < e < 2d`. -/
theorem no_reg_of_cert2 (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (hc : checkCert2 d k e DW win c₁ c₂ = true) : ¬ Reg G d k e := by
  intro h
  have hn : (moore d k : ℤ) - e = Fintype.card V := by have := h.card; omega
  unfold checkCert2 rangeTwo at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hd, hk, he, he'⟩, hc⟩ := hc
  rw [hn] at hc
  obtain ⟨r, F⟩ := two_facts h hd hk he he'
  refine not_pairOK hc fun hw => ?_
  obtain ⟨N, -, H⟩ := cert_sum_two h F hk hw
  exact ⟨N, H⟩

end LeapsInBounds.Proofs.RegularWindow
