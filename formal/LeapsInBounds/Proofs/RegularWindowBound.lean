module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBase
import Mathlib.Tactic

/-!
# From "no graph of defect `e`" to upper bounds

`Reg G d k e`: a connected `d`-regular graph of diameter at most `k` with `M(d, k) - e` vertices.

* `upper_of_no_reg`: if there is none for `e < t` (`t ≤ 1 + (d-1) + … + (d-1)^(k-1)`), then
  `N(d, k) ≤ M(d, k) - t`.
* `upper_of_no_reg_odd`: for odd `d` only the even `e` matter, since `M(d, k)` is even and an
  odd-regular graph has an even number of vertices.
-/

public section

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Reg.toDefE {d k e : ℕ} (h : Reg G d k e) (he : e ≤ d) : DefE G d k e :=
  ⟨h.conn, h.regular, h.diam, h.card, he, h.two_le⟩

/-- A graph of maximum degree `d` and diameter at most `k` with `M(d, k) - e` vertices satisfies
`Reg` if `e < 1 + (d-1) + … + (d-1)^(k-1)`. -/
lemma Reg.of_small {d k e : ℕ} (h : DegreeDiameter.HasDegreeDiameter G d k)
    (hcard : Fintype.card V + e = moore d k) (he : e < ∑ j ∈ range k, (d - 1) ^ j) (hd : 3 ≤ d)
    (hk : 3 ≤ k) : Reg G d k e := by
  have hsum : d ≤ ∑ j ∈ range k, (d - 1) ^ j := le_geom_sum (by omega)
  have hM : moore d k = 1 + d * ∑ j ∈ range k, (d - 1) ^ j := rfl
  have : Nonempty V := by
    rw [← Fintype.card_pos_iff]
    have h2 := Nat.mul_le_mul_right (∑ j ∈ range k, (d - 1) ^ j) (show 1 ≤ d by omega)
    omega
  refine ⟨⟨fun u v => (h.2 u v).choose.reachable⟩,
    isRegularOfDegree_of_moore_lt h (by omega), fun x w => ?_, hcard, by omega⟩
  obtain ⟨p, hp⟩ := h.2 x w
  exact (dist_le p).trans hp

/-- All defects below `t` excluded: `N(d, k) ≤ M(d, k) - t`. -/
theorem upper_of_no_reg (d k t N : ℕ) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (ht : t ≤ ∑ j ∈ range k, (d - 1) ^ j) (hN : moore d k = N + t)
    (h : ∀ e < t, ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], Reg G d k e → False) :
    DegreeDiameter.UpperBound d k N := by
  intro m G hG
  classical
  have hM : m ≤ moore d k := DegreeDiameterMoore.upper d k m G hG
  by_contra hcon
  exact h (moore d k - m) (by omega) m G
    (Reg.of_small hG (by rw [Fintype.card_fin]; omega) (by omega) hd hk)

lemma even_moore {d k : ℕ} (hd : Odd d) (hk : 0 < k) : Even (moore d k) := by
  have h1 : Even (d - 1) := hd.tsub_odd odd_one
  have h2 : Odd (∑ j ∈ range k, (d - 1) ^ j) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_succ', pow_zero]
    refine (even_iff_two_dvd.mpr (dvd_sum fun j _ => ?_)).add_one
    exact even_iff_two_dvd.mp (h1.pow_of_ne_zero (by omega))
  unfold moore
  rw [add_comm]
  exact (hd.mul h2).add_one

/-- For odd `d`, all even defects below `t` excluded: `N(d, k) ≤ M(d, k) - t`. -/
theorem upper_of_no_reg_odd (d k t N : ℕ) (hodd : Odd d) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (ht : t ≤ ∑ j ∈ range k, (d - 1) ^ j) (hN : moore d k = N + t)
    (h : ∀ e < t, Even e → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      Reg G d k e → False) : DegreeDiameter.UpperBound d k N := by
  refine upper_of_no_reg d k t N hd hk ht hN fun e he m G _ hG => ?_
  rcases Nat.even_or_odd e with even | odd
  · exact h e he even m G hG
  · have hm : Even (Fintype.card (Fin m)) := even_card_of_odd_regular hG.regular hodd
    have hM : Even (moore d k) := even_moore hodd (by omega)
    rw [← hG.card, Nat.even_add] at hM
    exact Nat.not_even_iff_odd.mpr odd (hM.mp hm)

end LeapsInBounds.Proofs.RegularWindow
