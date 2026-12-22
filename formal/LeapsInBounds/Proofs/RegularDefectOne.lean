module

public import LeapsInBounds.Proofs.RegularMatrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# Regular graphs of defect 1: the setting

`Def1 G d D`: `G` is connected and `d`-regular, every two vertices are within distance `D ≥ 2`,
`d ≥ 3`, and `G` has `M(d, D) - 1` vertices. A graph of maximum degree `d` and diameter at most
`D` of that order is `d`-regular (`Def1.of_hasDegreeDiameter`).

* `sum_defect`: each vertex has exactly one repeat: `B = N - J` has row sums `1`, where
  `N(x, y)` counts the non-backtracking walks of length at most `D` from `x` to `y`.
* `unique`, `toGir`: walks of length at most `D - 1` are determined by their ends.
* `defect_self`, `defect_adj`: `B(x, x) = 0`, and `B(x, y) = 0` for adjacent `x`, `y` (`D ≥ 3`).
* Over any commutative ring: `B² = 1`, `J B = J`, `A B = B A`, `tr B = 0`, `tr (A B) = 0`, and
  `G_D(A) = J + B`, where `G_D = ∑_{i ≤ D} wp i` is the sum of the walk polynomials
  (`wp 0 = 1`, `wp 1 = X`, `wp (i+2) = X wp (i+1) - c_i wp i`, `c_0 = d`, `c_i = d - 1`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularDefectOne

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularGirth
  LeapsInBounds.Proofs.RegularDefectTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A `d`-regular graph of diameter at most `D` with `M(d, D) - 1` vertices, `d ≥ 3`, `D ≥ 2`. -/
structure Def1 (G : SimpleGraph V) [DecidableRel G.Adj] (d D : ℕ) : Prop where
  conn : G.Connected
  regular : G.IsRegularOfDegree d
  diam : ∀ x w, G.dist x w ≤ D
  card : Fintype.card V + 1 = moore d D
  three_le_deg : 3 ≤ d
  two_le : 2 ≤ D

/-- A graph of maximum degree `d` and diameter at most `D` of order `M(d, D) - 1` is
`d`-regular, so it satisfies `Def1`. -/
theorem Def1.of_hasDegreeDiameter {d D : ℕ} (h : DegreeDiameter.HasDegreeDiameter G d D)
    (hcard : Fintype.card V + 1 = moore d D) (hd : 3 ≤ d) (hD : 2 ≤ D) : Def1 G d D := by
  have hge := le_geom_sum (d := d) hD
  have hM : 1 + d ≤ moore d D := by
    unfold moore
    have := Nat.mul_le_mul_left d (show 1 ≤ ∑ j ∈ range D, (d - 1) ^ j by omega)
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨fun u v => (h.2 u v).choose.reachable⟩,
    isRegularOfDegree_of_moore_lt h (by omega), fun x w => ?_, hcard, hd, hD⟩
  obtain ⟨p, hp⟩ := h.2 x w
  exact (dist_le p).trans hp

/-- The all-ones matrix. -/
def ones (R : Type*) [One R] : Matrix V V R := Matrix.of fun _ _ => 1

namespace Def1

variable {d D : ℕ} (h : Def1 G d D)
include h

/-! ### The budget of one repeat -/

theorem budget (x : V) (W : Finset V) : ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) ≤ 1 := by
  have := sum_mult_sub_one_le h.conn h.regular x D (h.diam x) W
  have hc := h.card
  omega

theorem budget_eq (x : V) : ∑ w, ((mult (G := G) x D w : ℤ) - 1) = 1 := by
  have := sum_mult_sub_one_eq (G := G) h.regular x D
  have hc := h.card
  omega

theorem one_le (x w : V) : 1 ≤ mult (G := G) x D w := one_le_mult h.conn (h.diam x w)

/-- `N = B + 1`. -/
theorem mult_eq_defect_add_one (x y : V) : mult (G := G) x D y = defect G D x y + 1 := by
  have := h.one_le x y
  unfold defect; omega

/-- **The row sums of `B` are `1`.** -/
theorem sum_defect (x : V) : ∑ y, defect G D x y = 1 := by
  have := h.budget_eq x
  have e : ∀ y, ((mult (G := G) x D y : ℤ) - 1) = (defect G D x y : ℤ) := fun y => by
    rw [h.mult_eq_defect_add_one x y]; push_cast; ring
  rw [sum_congr rfl fun y _ => e y, ← Nat.cast_sum] at this
  exact_mod_cast this

/-- **`A B = B A`**, as sums over neighbours. -/
theorem defect_commute (x y : V) :
    ∑ z ∈ G.neighborFinset x, defect G D z y = ∑ w ∈ G.neighborFinset y, defect G D x w := by
  have key := mult_commute (G := G) h.regular D x y
  simp only [h.mult_eq_defect_add_one, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    card_neighborFinset_eq_degree, h.regular.degree_eq] at key
  omega

/-- **`A B = B A`**, as matrices. -/
theorem adjMatrix_mul_defectMatrix (R : Type*) [Semiring R] :
    G.adjMatrix R * defectMatrix G R D = defectMatrix G R D * G.adjMatrix R := by
  ext x y
  rw [adjMatrix_mul_apply, mul_adjMatrix_apply]
  simp only [defectMatrix, Matrix.of_apply]
  rw [← Nat.cast_sum, ← Nat.cast_sum, h.defect_commute x y]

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
    · -- different last steps: a further neighbour of the end is a second repeat
      have hd := h.three_le_deg
      set w := l₁.headD x with hw
      set N := (G.neighborFinset w).filter fun u =>
        some u ≠ l₁.tail.head? ∧ some u ≠ l₂.tail.head? with hN
      have hNc : 0 < #N := by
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
      obtain ⟨u, hu⟩ := card_pos.mp hNc
      rw [hN, mem_filter, mem_neighborFinset] at hu
      obtain ⟨hadj, hu1, hu2⟩ := hu
      have c₁ : u :: l₁ ∈ nbw G x (j₁ + 1) :=
        mem_nbw_succ.mpr ⟨u, l₁, rfl, h₁, hadj, hu1⟩
      have c₂ : u :: l₂ ∈ nbw G x (j₂ + 1) :=
        mem_nbw_succ.mpr ⟨u, l₂, rfl, h₂, he ▸ hadj, hu2⟩
      have m₁ : 2 ≤ mult (G := G) x D u :=
        two_le_mult (mem_nbwLE c₁ (by omega)) (mem_nbwLE c₂ (by omega))
          (fun e => hne (List.cons.inj e).2) rfl rfl
      have m₀ : 2 ≤ mult (G := G) x D w :=
        two_le_mult (mem_nbwLE h₁ (by omega)) (mem_nbwLE h₂ (by omega)) hne hw.symm he.symm
      have hb := h.budget x {w, u}
      rw [sum_pair hadj.ne] at hb
      omega

theorem unique (x : V) {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x (D - 1))
    (h₂ : l₂ ∈ nbwLE G x (D - 1)) (he : l₁.headD x = l₂.headD x) : l₁ = l₂ := by
  have hD := h.two_le
  obtain ⟨j₁, hj₁, m₁⟩ := mem_biUnion.mp h₁
  obtain ⟨j₂, hj₂, m₂⟩ := mem_biUnion.mp h₂
  rw [mem_range] at hj₁ hj₂
  exact h.unique_nbw x j₁ j₂ l₁ l₂ m₁ m₂ (by omega) (by omega) he

/-- A defect-1 graph is a `Gir` graph. -/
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
      obtain ⟨hl, e⟩ := mem_filter.mp hl
      obtain ⟨L, hL, m⟩ := mem_biUnion.mp hl
      rw [mem_range] at hL
      by_contra hne
      have := h.toGir.two_mul_sub_one_le_add (L₁ := 0) (mem_nbw_zero.mpr rfl) m
        (by rw [e]; rfl) (Ne.symm hne)
      omega
    rw [only a ha, only b hb]
  unfold defect; omega

/-- `B(x, y) = 0` for adjacent `x`, `y`, if `D ≥ 3`. -/
theorem defect_adj (hD : 3 ≤ D) {x y : V} (hxy : G.Adj x y) : defect G D x y = 0 := by
  have : mult (G := G) x D y ≤ 1 := by
    unfold mult
    refine card_le_one.mpr fun a ha b hb => ?_
    have step : [y, x] ∈ nbw G x 1 :=
      mem_nbw_succ.mpr ⟨y, [x], rfl, mem_nbw_zero.mpr rfl, by simpa using hxy, by simp⟩
    have only : ∀ l ∈ (nbwLE G x D).filter (fun l => l.headD x = y), l = [y, x] := by
      intro l hl
      obtain ⟨hl, e⟩ := mem_filter.mp hl
      obtain ⟨L, hL, m⟩ := mem_biUnion.mp hl
      rw [mem_range] at hL
      by_contra hne
      have := h.toGir.two_mul_sub_one_le_add step m (by rw [e]; rfl) (Ne.symm hne)
      omega
    rw [only a ha, only b hb]
  unfold defect; omega

/-! ### `B` is a permutation matrix of a fixed-point-free involution -/

/-- Each row of `B` has a single `1`. -/
theorem exists_unique_one (x : V) : ∃ z, defect G D x z = 1 ∧ ∀ y, y ≠ z → defect G D x y = 0 := by
  have hs := h.sum_defect x
  obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ y, defect G D x y ≠ 0 by omega)
  have hsplit := add_sum_erase univ (fun y => defect G D x y) (mem_univ z)
  have hz1 : defect G D x z = 1 := by
    have : defect G D x z ≤ 1 := by
      have := single_le_sum (f := fun y => defect G D x y) (fun _ _ => Nat.zero_le _) (mem_univ z)
      omega
    omega
  refine ⟨z, hz1, fun y hy => ?_⟩
  have h0 : ∑ y ∈ univ.erase z, defect G D x y = 0 := by omega
  exact sum_eq_zero_iff.mp h0 y (mem_erase.mpr ⟨hy, mem_univ _⟩)

theorem defect_eq_ite {x z : V} (hz : defect G D x z = 1) (y : V) :
    defect G D x y = if y = z then 1 else 0 := by
  obtain ⟨z', hz', hz0⟩ := h.exists_unique_one x
  have hzz : z = z' := by
    by_contra hne
    have := hz0 z hne
    omega
  subst hzz
  split_ifs with hy
  · rw [hy, hz]
  · exact hz0 y hy

variable (R : Type*) [CommRing R]

/-- **`B² = 1`.** -/
theorem defectMatrix_mul_self : defectMatrix G R D * defectMatrix G R D = 1 := by
  ext x y
  obtain ⟨z, hz, -⟩ := h.exists_unique_one x
  have hzx : defect G D z x = 1 := by rw [defect_symm]; exact hz
  simp only [Matrix.mul_apply, defectMatrix, Matrix.of_apply]
  rw [sum_eq_single z]
  · rw [hz, h.defect_eq_ite hzx y, Matrix.one_apply]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  · intro w _ hw
    rw [h.defect_eq_ite hz w, ite_eq_right_iff.mpr (fun e => absurd e hw)]; simp
  · simp

/-- **`J B = J`.** -/
theorem ones_mul_defectMatrix : ones R * defectMatrix G R D = ones R := by
  ext x y
  simp only [Matrix.mul_apply, ones, defectMatrix, Matrix.of_apply, one_mul]
  rw [← Nat.cast_sum, sum_congr rfl fun z _ => defect_symm D z y, h.sum_defect y, Nat.cast_one]

/-- **`tr B = 0`.** -/
theorem trace_defectMatrix : (defectMatrix G R D).trace = 0 := by
  simp [Matrix.trace, defectMatrix, h.defect_self]

/-- **`tr (A B) = 0`**, for `D ≥ 3`. -/
theorem trace_adjMatrix_mul_defectMatrix (hD : 3 ≤ D) :
    (G.adjMatrix R * defectMatrix G R D).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, adjMatrix_mul_apply, defectMatrix, Matrix.of_apply]
  refine sum_eq_zero fun x _ => sum_eq_zero fun z hz => ?_
  rw [mem_neighborFinset] at hz
  rw [h.defect_adj hD hz.symm, Nat.cast_zero]

end Def1

/-! ### The walk polynomials -/

/-- `wp 0 = 1`, `wp 1 = X`, `wp (i+2) = X wp (i+1) - c_i wp i` with `c_0 = d`, `c_i = d - 1`:
`wp i (A)` counts the non-backtracking walks of length `i` in a `d`-regular graph. -/
noncomputable def wp (R : Type*) [CommRing R] (d : ℕ) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | (i + 2) => X * wp R d (i + 1) - C (((if i = 0 then d else d - 1 : ℕ)) : R) * wp R d i

variable (G) in
/-- The matrix of walk counts of length `i`. -/
noncomputable def walkMat (R : Type*) [CommRing R] (i : ℕ) : Matrix V V R :=
  Matrix.of fun x y => (walkNum G i x y : R)

lemma walkNum_zero (x y : V) : walkNum G 0 x y = if x = y then 1 else 0 := by
  unfold walkNum
  split_ifs with h
  · rw [filter_true_of_mem, show nbw G x 0 = {[x]} from rfl, card_singleton]
    intro l hl
    rw [mem_nbw_zero.mp hl]; exact h
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro l hl e
    rw [mem_nbw_zero.mp hl] at e
    exact h e

theorem aeval_wp {d : ℕ} (hreg : G.IsRegularOfDegree d) (R : Type*) [CommRing R] :
    ∀ i, aeval (G.adjMatrix R) (wp R d i) = walkMat G R i
  | 0 => by
    ext x y
    simp only [wp, map_one, walkMat, Matrix.of_apply, walkNum_zero, Matrix.one_apply]
    split_ifs <;> simp
  | 1 => by
    ext x y
    simp only [wp, aeval_X, walkMat, Matrix.of_apply, walkNum_one, adjMatrix_apply]
    split_ifs <;> simp
  | (i + 2) => by
    have h1 := aeval_wp hreg R (i + 1)
    have h0 := aeval_wp hreg R i
    rw [wp, mul_comm X, map_sub, map_mul, map_mul, aeval_X, aeval_C, h1, h0,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    ext x y
    rw [Matrix.sub_apply, mul_adjMatrix_apply, Matrix.smul_apply]
    simp only [walkMat, Matrix.of_apply, smul_eq_mul]
    rw [← Nat.cast_sum, sum_walkNum_succ hreg i x y, Nat.cast_add, Nat.cast_mul]
    ring

/-- **`G_D(A) = J + B`** in a defect-1 graph, over any commutative ring. -/
theorem Def1.aeval_sum_wp {d D : ℕ} (h : Def1 G d D) (R : Type*) [CommRing R] :
    aeval (G.adjMatrix R) (∑ i ∈ range (D + 1), wp R d i) =
      ones R + defectMatrix G R D := by
  rw [map_sum]
  simp only [aeval_wp h.regular R]
  ext x y
  simp only [Matrix.sum_apply, walkMat, Matrix.of_apply, Matrix.add_apply, ones,
    defectMatrix]
  rw [← Nat.cast_sum, ← mult_eq_sum_walkNum, h.mult_eq_defect_add_one]
  push_cast
  ring

end LeapsInBounds.Proofs.RegularDefectOne
