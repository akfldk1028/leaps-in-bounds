module

public import LeapsInBounds.Proofs.RegularWindowBase

/-!
# The trace facts for `d < e < 2d`

`TwoFacts G d k e r` is what the certificate checker needs to know about a graph with
`Reg G d k e` when `e` exceeds `d`: here `r` counts the vertices on a cycle of length `2k - 2`.
The other facts it uses (`G(A) = J + B`, `B` symmetric with row sums `e`, the traces being `≥ 0`)
follow from `Reg` and `diag` alone.

`t0 G i = tr (F i)`, `t1 G k i = tr (F i B)`, `t2 G k e i = tr (F i (B² - e))`,
`t3 G k e i = tr (F i (B³ - (2e-1) B))`, with `F i = walkMat G ℝ i`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

structure TwoFacts (G : SimpleGraph V) [DecidableRel G.Adj] (d k e r : ℕ) : Prop where
  r_le : r ≤ Fintype.card V
  /-- No closed walk of length `1, …, k` contributes to `B`. -/
  diag : ∀ x, defect G k x x = 0
  tr0 : ∀ i < k, t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0
  tr1 : ∀ i, i + 3 ≤ k → t1 G k i = 0
  tr1_two : t1 G k (k - 2) = 2 * r
  tr1_one : t1 G k (k - 1) ≤ (e : ℝ) * Fintype.card V - (2 * d - e) * r
  sum2 : ∑ i ∈ range k, t2 G k e i ≤ ((e : ℝ) ^ 2 - e) * (Fintype.card V + r)
  sum3 : ∑ i ∈ range k, t3 G k e i ≤ (e : ℝ) * ((e : ℝ) - 1) ^ 2 * (Fintype.card V + r)

end LeapsInBounds.Proofs.RegularWindow
