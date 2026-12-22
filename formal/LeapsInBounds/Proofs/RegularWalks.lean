module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.CubicWalks
public import LeapsInBounds.Proofs.DegreeDiameterMoore
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Non-backtracking walks in `d`-regular graphs and the excess bound

The `d`-regular version of the counting in `CubicWalks`. In a `d`-regular graph there are exactly
`d (d-1)^j` non-backtracking walks of length `j + 1` from a vertex, so `M(d, k)` of length at most
`k`. If every vertex is within distance `k` of `x`, then the walks from `x` reach each vertex at
least once, and in total `M(d, k) - n` times more than once.

Also: a graph of maximum degree `d`, diameter at most `k` and order close to `M(d, k)` is
`d`-regular, and for odd `d` the bound `N(d, k) ≤ M - 4` follows from `N(d, k) ≤ M - 2` and the
nonexistence of graphs of order `M - 2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWalks

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.DegreeDiameterMoore

/-- The Moore bound `M(d, k) = 1 + d (1 + (d-1) + ... + (d-1)^(k-1))`. -/
def moore (d k : ℕ) : ℕ := 1 + d * ∑ j ∈ range k, (d - 1) ^ j

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-! ### Counting walks -/

lemma card_filter_ext (hreg : G.IsRegularOfDegree d) {x : V} {j : ℕ} {l : List V}
    (hl : l ∈ nbw G x j) :
    #((G.neighborFinset (l.headD x)).filter fun u => some u ≠ l.tail.head?) =
      if j = 0 then d else d - 1 := by
  rcases j with _ | j
  · rw [mem_nbw_zero.mp hl]
    have h3 : ((G.neighborFinset (([x] : List V).headD x)).filter fun u =>
        some u ≠ ([x] : List V).tail.head?) = G.neighborFinset (([x] : List V).headD x) := by
      apply filter_true_of_mem
      intro u _
      simp
    rw [h3, card_neighborFinset_eq_degree, ite_eq_left (show (0 : ℕ) = 0 from rfl)]
    exact hreg.degree_eq x
  · obtain ⟨s, hs, hadj⟩ := adj_second_of_mem_nbw hl
    rw [hs, ite_eq_right (by omega)]
    have : ((G.neighborFinset (l.headD x)).filter fun u => some u ≠ some s) =
        (G.neighborFinset (l.headD x)).erase s := by
      ext u; simp [mem_erase, and_comm]
    rw [this, card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj),
      card_neighborFinset_eq_degree, hreg.degree_eq]

lemma card_nbw_succ (hreg : G.IsRegularOfDegree d) (x : V) (j : ℕ) :
    #(nbw G x (j + 1)) = (if j = 0 then d else d - 1) * #(nbw G x j) := by
  rw [nbw, card_biUnion]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun l hl => ?_
    rw [card_image_of_injective _ (fun a b h => by simpa using h), card_filter_ext hreg hl]
  · intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h₁ h₂
    simp only [mem_image] at h₁ h₂
    obtain ⟨u₁, -, rfl⟩ := h₁
    obtain ⟨u₂, -, h⟩ := h₂
    exact hne (List.cons.inj h).2.symm

/-- There are `d (d-1)^j` walks of length `j + 1` from each vertex. -/
lemma card_nbw (hreg : G.IsRegularOfDegree d) (x : V) : ∀ j, #(nbw G x (j + 1)) = d * (d - 1) ^ j
  | 0 => by rw [card_nbw_succ hreg]; simp [nbw]
  | j + 1 => by
    rw [card_nbw_succ hreg, card_nbw hreg x j, ite_eq_right (by omega), pow_succ', Nat.mul_left_comm]

/-- There are `M(d, D)` walks of length at most `D` from each vertex. -/
lemma card_nbwLE (hreg : G.IsRegularOfDegree d) (x : V) (D : ℕ) : #(nbwLE G x D) = moore d D := by
  rw [nbwLE, card_biUnion]
  · have h0 : #(nbw G x 0) = 1 := by simp [nbw]
    rw [sum_range_succ', moore, mul_sum, h0, sum_congr rfl fun j _ => card_nbw hreg x j]
    omega
  · intro i _ k _ hik
    rw [Function.onFun, Finset.disjoint_left]
    intro l hi hk
    have h1 := length_of_mem_nbw hi
    have h2 := length_of_mem_nbw hk
    exact hik (by omega)

/-! ### Excess per endpoint -/

/-- The multiplicities add up to the number of walks. -/
lemma sum_mult (x : V) (D : ℕ) : ∑ w, mult (G := G) x D w = #(nbwLE G x D) :=
  (card_eq_sum_card_fiberwise (f := fun l : List V => l.headD x) (t := univ)
    (fun _ _ => mem_univ _)).symm

/-- Every vertex within distance `D` of `x` ends a walk. -/
lemma one_le_mult (hc : G.Connected) {x w : V} {D : ℕ} (hw : G.dist x w ≤ D) :
    1 ≤ mult (G := G) x D w := by
  obtain ⟨l, hl, hhead, -⟩ := exists_nbw_of_dist hc x (G.dist x w) w rfl
  exact card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_nbwLE hl hw, hhead⟩⟩

/-- **The excess count.** `∑_w (mult w - 1) = M(d, D) - n`. -/
theorem sum_mult_sub_one_eq (hreg : G.IsRegularOfDegree d) (x : V) (D : ℕ) :
    ∑ w, ((mult (G := G) x D w : ℤ) - 1) = moore d D - Fintype.card V := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_sum, sum_mult,
    card_nbwLE hreg]

/-- **Excess bound, per endpoint.** `∑_{w ∈ W} (mult w - 1) ≤ M(d, D) - n`. -/
theorem sum_mult_sub_one_le (hc : G.Connected) (hreg : G.IsRegularOfDegree d) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) (W : Finset V) :
    ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) ≤ moore d D - Fintype.card V := by
  rw [← sum_mult_sub_one_eq hreg x D]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ W) fun w _ _ => ?_
  have := one_le_mult hc (hdiam w)
  omega

/-- **The excess bound.** `|S| - |ends of S| ≤ M(d, D) - n`. -/
theorem card_sub_card_ends_le (hc : G.Connected) (hreg : G.IsRegularOfDegree d) (x : V) (D : ℕ)
    (hdiam : ∀ w, G.dist x w ≤ D) (S : Finset (List V)) (hS : S ⊆ nbwLE G x D) :
    (#S : ℤ) - #(S.image fun l => l.headD x) ≤ moore d D - Fintype.card V := by
  have h := sum_mult_sub_one_le hc hreg x D hdiam (S.image fun l => l.headD x)
  have hle : #S ≤ ∑ w ∈ S.image (fun l => l.headD x), mult (G := G) x D w := by
    rw [card_eq_sum_card_image (fun l => l.headD x) S]
    exact sum_le_sum fun w _ => card_le_card (filter_subset_filter _ hS)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at h
  have := Int.ofNat_le.mpr hle
  omega

/-! ### Regularity near the Moore bound -/

lemma ncard_neighborSet_eq_degree (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- Around a vertex of degree less than `d`, in a graph of maximum degree `d`, the ball of radius
`n` has at most `1 + (d-1)(1 + (d-1) + ... + (d-1)^(n-1))` vertices. -/
lemma card_ball_le_of_degree_lt (hdeg : ∀ w, G.degree w ≤ d) (v : V) (hv : G.degree v < d)
    (n : ℕ) : #(ball G v n) ≤ 1 + (d - 1) * ∑ j ∈ range n, (d - 1) ^ j := by
  have hlayer : ∀ j, #(ball G v (j + 1) \ ball G v j) ≤ (d - 1) * (d - 1) ^ j := by
    intro j
    induction j with
    | zero =>
      have := card_le_card (layer_one_subset (G := G) v)
      rw [card_neighborFinset_eq_degree] at this
      simp only [zero_add, pow_zero, mul_one]
      omega
    | succ j ih =>
      calc _ ≤ (d - 1) * #(ball G v (j + 1) \ ball G v j) := card_layer_succ hdeg v j
        _ ≤ (d - 1) * ((d - 1) * (d - 1) ^ j) := Nat.mul_le_mul_left _ ih
        _ = (d - 1) * (d - 1) ^ (j + 1) := by rw [pow_succ']
  induction n with
  | zero => simpa using card_ball_zero (G := G) v
  | succ n ih =>
    have h1 := card_sdiff_add_card_inter (ball G v (n + 1)) (ball G v n)
    rw [inter_eq_right.mpr (ball_mono (Nat.le_succ n))] at h1
    rw [sum_range_succ, mul_add]
    have := hlayer n
    omega

/-- A graph of maximum degree `d` and diameter at most `k` with more than
`M(d, k) - (1 + (d-1) + ... + (d-1)^(k-1))` vertices is `d`-regular. -/
theorem isRegularOfDegree_of_moore_lt {k : ℕ} (h : DegreeDiameter.HasDegreeDiameter G d k)
    (hcard : moore d k < Fintype.card V + ∑ j ∈ range k, (d - 1) ^ j) :
    G.IsRegularOfDegree d := by
  have hdeg (w : V) : G.degree w ≤ d := by
    rw [← ncard_neighborSet_eq_degree]; exact h.1 w
  intro v
  refine le_antisymm (hdeg v) (le_of_not_gt fun hv => ?_)
  have huniv : DegreeDiameterMoore.ball G v k = univ := by
    ext w
    simp only [mem_univ, iff_true, DegreeDiameterMoore.mem_ball]
    exact h.2 w v
  have := card_ball_le_of_degree_lt hdeg v hv k
  rw [huniv, card_univ] at this
  unfold moore at hcard
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at this hcard
  rw [add_one_mul] at hcard
  omega

/-- For `k ≥ 2` the geometric sum is at least `d`. -/
lemma le_geom_sum {k : ℕ} (hk : 2 ≤ k) : d ≤ ∑ j ∈ range k, (d - 1) ^ j := by
  have := sum_le_sum_of_subset (f := fun j => (d - 1) ^ j) (range_subset_range.mpr hk)
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at this
  omega

/-- **Regularity at order `M(d, k) - 2`**, for `d ≥ 3` and `k ≥ 2`. -/
theorem isRegularOfDegree_of_defect_two {k : ℕ} (h : DegreeDiameter.HasDegreeDiameter G d k)
    (hd : 3 ≤ d) (hk : 2 ≤ k) (hcard : Fintype.card V + 2 = moore d k) :
    G.IsRegularOfDegree d := by
  have := le_geom_sum (d := d) hk
  exact isRegularOfDegree_of_moore_lt h (by omega)

/-! ### Parity, and the reduction `M - 2 → M - 4` for odd `d` -/

lemma even_card_of_odd_regular (hreg : G.IsRegularOfDegree d) (hodd : Odd d) :
    Even (Fintype.card V) := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, sum_const, card_univ, smul_eq_mul] at h
  have : Even (Fintype.card V * d) := by rw [h]; exact even_two_mul _
  rcases Nat.even_mul.mp this with h | h
  · exact h
  · exact absurd h (Nat.not_even_iff_odd.mpr hodd)

lemma even_moore {k : ℕ} (hodd : Odd d) (hk : 1 ≤ k) : Even (moore d k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have he : Even (d - 1) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
  have hs : Odd (∑ j ∈ range (m + 1), (d - 1) ^ j) := by
    rw [sum_range_succ', pow_zero]
    exact Even.add_one (even_sum _ fun j _ => Nat.even_pow.mpr ⟨he, by omega⟩)
  rw [moore, add_comm]
  exact (hodd.mul hs).add_one

/-- For odd `d`: `N(d, k) ≤ M - 4` follows from `N(d, k) ≤ M - 2` and the nonexistence of
`d`-regular graphs of diameter at most `k` with `M - 2` vertices. -/
theorem upper_M4_of_no_defect_two (d k : ℕ) (hd : 3 ≤ d) (hodd : Odd d) (hk : 3 ≤ k)
    (hM2 : DegreeDiameter.UpperBound d k (moore d k - 2))
    (h2 : ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      DegreeDiameter.HasDegreeDiameter G d k → G.IsRegularOfDegree d → m + 2 ≠ moore d k) :
    DegreeDiameter.UpperBound d k (moore d k - 4) := by
  intro m G hG
  classical
  have hm := hM2 m G hG
  have hS : d + (d - 1) ^ 2 ≤ ∑ j ∈ range k, (d - 1) ^ j := by
    have := sum_le_sum_of_subset (f := fun j => (d - 1) ^ j) (range_subset_range.mpr hk)
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at this
    omega
  have h4 : 4 ≤ (d - 1) ^ 2 := Nat.pow_le_pow_left (show 2 ≤ d - 1 by omega) 2
  have hM : 1 + d ≤ moore d k := by
    unfold moore
    have := Nat.mul_le_mul_left d (show 1 ≤ ∑ j ∈ range k, (d - 1) ^ j by omega)
    omega
  have hev := even_moore (k := k) hodd (by omega)
  by_contra hcon
  have hreg : G.IsRegularOfDegree d :=
    isRegularOfDegree_of_moore_lt hG (by rw [Fintype.card_fin]; omega)
  have hmev := even_card_of_odd_regular hreg hodd
  rw [Fintype.card_fin] at hmev
  have := h2 m G hG hreg
  rw [Nat.even_iff] at hmev hev
  omega

end LeapsInBounds.Proofs.RegularWalks
