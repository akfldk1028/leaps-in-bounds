module

public import LeapsInBounds.Proofs.RegularWindowGraph
public import LeapsInBounds.Proofs.RegularDefectOne
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Regular graphs of order `M(d, D) - e`: matrices, traces and the spectrum

`Reg G d D e`: `G` is connected and `d`-regular of diameter at most `D` with `M(d, D) - e`
vertices. Nothing about `e` is assumed here.

`A` is the adjacency matrix, `F i = walkMat G ℝ i` counts the non-backtracking walks of length `i`
(`F i = wp ℝ d i (A)`), `J` is the all-ones matrix, `B` the matrix of extra walks (row sums `e`),
`G = F 0 + … + F D`, so that `G(A) = J + B`; `T = B² - e` and `R = B³ - (2e-1) B`.

`exists_spectrum`: exactly one eigenvalue of `A` is `d`, all others `l` have `|G l| ≤ e`, and for
every `i` the sums over these others of `F i`, `F i G`, `F i (G² - e)`, `F i (G³ - (2e-1) G)` are
`tr (F i X) - v F i (d)` with `X = I, B, T, R` and `v = 1, e, e² - e, e (e-1)²`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d D e : ℕ}

/-- A connected `d`-regular graph of diameter at most `D` with `M(d, D) - e` vertices. -/
structure Reg (G : SimpleGraph V) [DecidableRel G.Adj] (d D e : ℕ) : Prop where
  conn : G.Connected
  regular : G.IsRegularOfDegree d
  diam : ∀ x w, G.dist x w ≤ D
  card : Fintype.card V + e = moore d D
  two_le : 2 ≤ D

lemma DefE.toReg (h : DefE G d D e) : Reg G d D e := ⟨h.conn, h.regular, h.diam, h.card, h.two_le⟩

namespace Reg

variable (h : Reg G d D e)
include h

theorem mult_eq_defect_add_one (x y : V) : mult (G := G) x D y = defect G D x y + 1 := by
  have := one_le_mult h.conn (h.diam x y)
  unfold defect; omega

/-- **The row sums of `B` are `e`.** -/
theorem sum_defect (x : V) : ∑ y, defect G D x y = e := by
  have := sum_mult_sub_one_eq (G := G) h.regular x D
  have hc := h.card
  have c : ∀ y, ((mult (G := G) x D y : ℤ) - 1) = (defect G D x y : ℤ) := fun y => by
    rw [h.mult_eq_defect_add_one x y]; push_cast; ring
  rw [sum_congr rfl fun y _ => c y, ← Nat.cast_sum] at this
  omega

end Reg

/-! ### Matrices -/

/-- `G = wp 0 + … + wp D`. -/
noncomputable def Gpoly (d D : ℕ) : ℝ[X] := ∑ i ∈ range (D + 1), wp ℝ d i

/-- `wp i (d)`: the row sums of `F i`. -/
noncomputable def Fd (d i : ℕ) : ℝ := (wp ℝ d i).eval (d : ℝ)

variable (G) in
/-- `T = B² - e`. -/
noncomputable def Tm (D e : ℕ) : Matrix V V ℝ :=
  defectMatrix G ℝ D * defectMatrix G ℝ D - (e : ℝ) • 1

variable (G) in
/-- `R = B³ - (2e-1) B`. -/
noncomputable def Rm (D e : ℕ) : Matrix V V ℝ :=
  defectMatrix G ℝ D * defectMatrix G ℝ D * defectMatrix G ℝ D -
    (2 * (e : ℝ) - 1) • defectMatrix G ℝ D

variable (G) in
/-- `tr (F i)`. -/
noncomputable def t0 (i : ℕ) : ℝ := (walkMat G ℝ i).trace

variable (G) in
/-- `tr (F i B)`. -/
noncomputable def t1 (D i : ℕ) : ℝ := (walkMat G ℝ i * defectMatrix G ℝ D).trace

variable (G) in
/-- `tr (F i T)`. -/
noncomputable def t2 (D e i : ℕ) : ℝ := (walkMat G ℝ i * Tm G D e).trace

variable (G) in
/-- `tr (F i R)`. -/
noncomputable def t3 (D e i : ℕ) : ℝ := (walkMat G ℝ i * Rm G D e).trace

lemma tr_mul_eq (X Y : Matrix V V ℝ) : (X * Y).trace = ∑ x, ∑ y, X x y * Y y x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

lemma tr_mul_nonneg {X Y : Matrix V V ℝ} (hX : ∀ x y, 0 ≤ X x y) (hY : ∀ x y, 0 ≤ Y x y) :
    0 ≤ (X * Y).trace := by
  rw [tr_mul_eq]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hX x y) (hY y x)

lemma walk_nonneg (i : ℕ) (x y : V) : 0 ≤ walkMat G ℝ i x y := by
  simp only [walkMat, Matrix.of_apply]; positivity

lemma def_nonneg (x y : V) : 0 ≤ defectMatrix G ℝ D x y := by
  simp only [defectMatrix, Matrix.of_apply]; positivity

lemma def_symm (x y : V) : defectMatrix G ℝ D x y = defectMatrix G ℝ D y x := by
  simp only [defectMatrix, Matrix.of_apply, defect_symm D x y]

lemma def_row (h : Reg G d D e) (x : V) : ∑ y, defectMatrix G ℝ D x y = e := by
  simp only [defectMatrix, Matrix.of_apply]
  exact_mod_cast h.sum_defect x

/-- **`G(A) = J + B`**. -/
theorem aeval_Gpoly (h : Reg G d D e) :
    aeval (G.adjMatrix ℝ) (Gpoly d D) = ones ℝ + defectMatrix G ℝ D := by
  rw [Gpoly, map_sum]
  simp only [aeval_wp h.regular ℝ]
  ext x y
  simp only [Matrix.sum_apply, walkMat, Matrix.of_apply, Matrix.add_apply, ones, defectMatrix]
  rw [← Nat.cast_sum, ← mult_eq_sum_walkNum, h.mult_eq_defect_add_one]
  push_cast
  ring

/-! ### `T` and `R` -/

lemma T_nonneg (h : Reg G d D e) (x y : V) : 0 ≤ Tm G D e x y := by
  simp only [Tm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rcases eq_or_ne x y with rfl | hxy
  · rw [Matrix.one_apply_eq, mul_one, sub_nonneg, ← def_row h x]
    refine sum_le_sum fun z _ => ?_
    rw [def_symm z x]
    simp only [defectMatrix, Matrix.of_apply]
    exact_mod_cast Nat.le_mul_self (defect G D x z)
  · rw [Matrix.one_apply_ne hxy, mul_zero, sub_zero]
    exact sum_nonneg fun z _ => mul_nonneg (def_nonneg x z) (def_nonneg z y)

lemma T_row (h : Reg G d D e) (x : V) : ∑ y, Tm G D e x y = (e : ℝ) ^ 2 - e := by
  simp only [Tm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    sum_sub_distrib, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, def_row h, ← sum_mul, Matrix.one_apply, sum_ite_eq, mem_univ, ite_true]
  ring

lemma T_symm (x y : V) : Tm G D e y x = Tm G D e x y := by
  have : (Tm G D e).IsSymm := by
    have hB : (defectMatrix G ℝ D)ᵀ = defectMatrix G ℝ D := defectMatrix_isSymm ℝ D
    unfold Matrix.IsSymm Tm
    rw [transpose_sub, transpose_mul, transpose_smul, transpose_one, hB]
  exact this.apply x y

/-- **`B³ ≥ (2e-1) B`**, entrywise, for a symmetric `B` with non-negative integer entries, zero
diagonal and row sums `e`. -/
lemma cube_ge (B : V → V → ℕ) (sym : ∀ x y, B x y = B y x) (diag : ∀ x, B x x = 0)
    (row : ∀ x, ∑ y, B x y = e) (x y : V) :
    (2 * e - 1) * B x y ≤ ∑ z, ∑ w, B x z * B z w * B w y := by
  rcases Nat.eq_zero_or_pos (B x y) with h0 | hb
  · rw [h0, mul_zero]; exact Nat.zero_le _
  have hxy : x ≠ y := fun c => by rw [c, diag] at hb; omega
  set b := B x y with hbdef
  -- the sum of squares of a row
  have square : ∀ u v : V, B u v = b → b * b + (e - b) ≤ ∑ z, B u z * B u z ∧ b ≤ e := by
    intro u v huv
    have split := add_sum_erase univ (fun z => B u z) (mem_univ v)
    have split2 := add_sum_erase univ (fun z => B u z * B u z) (mem_univ v)
    rw [row u] at split
    have : ∑ z ∈ univ.erase v, B u z ≤ ∑ z ∈ univ.erase v, B u z * B u z :=
      sum_le_sum fun z _ => Nat.le_mul_self _
    rw [huv] at split split2
    omega
  have sx := square x y rfl
  have sy := square y x (sym y x)
  -- keep the terms with `z = y`, and those with `w = x` and `z ≠ y`
  have inner : ∑ w, B x y * B y w * B w y = b * ∑ w, B y w * B y w := by
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by rw [sym w y, ← hbdef, mul_assoc]
  have rest : ∑ z ∈ univ.erase y, B x z * B z x * B x y ≤
      ∑ z ∈ univ.erase y, ∑ w, B x z * B z w * B w y :=
    sum_le_sum fun z _ => single_le_sum (f := fun w => B x z * B z w * B w y)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
  have rest' : ∑ z ∈ univ.erase y, B x z * B z x * B x y =
      b * ∑ z ∈ univ.erase y, B x z * B x z := by
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by rw [sym z x, ← hbdef, mul_comm]
  have total := add_sum_erase univ (fun z => ∑ w, B x z * B z w * B w y) (mem_univ y)
  have split := add_sum_erase univ (fun z => B x z * B x z) (mem_univ y)
  rw [← hbdef] at split
  have key : b * ∑ w, B y w * B y w + b * ∑ z ∈ univ.erase y, B x z * B x z ≤
      ∑ z, ∑ w, B x z * B z w * B w y := by
    rw [← total, inner, ← rest']
    exact Nat.add_le_add_left rest _
  refine le_trans ?_ key
  rw [← Nat.mul_add, mul_comm]
  refine Nat.mul_le_mul_left b ?_
  have h1 := sx.1
  have h2 := sy.1
  have h3 := sx.2
  have h4 : b + b ≤ b * b + 1 := by
    obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
    rw [hc, this]; omega
  omega

lemma R_nonneg (h : Reg G d D e) (diag : ∀ x, defect G D x x = 0) (x y : V) :
    0 ≤ Rm G D e x y := by
  rw [Rm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_nonneg]
  have c : (defectMatrix G ℝ D * defectMatrix G ℝ D * defectMatrix G ℝ D) x y =
      ((∑ z, ∑ w, defect G D x z * defect G D z w * defect G D w y : ℕ) : ℝ) := by
    rw [Matrix.mul_apply, sum_comm]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    rfl
  rcases Nat.eq_zero_or_pos e with he | he
  · have zero : ∀ a b : V, defect G D a b = 0 := fun a b =>
      sum_eq_zero_iff.mp (by rw [h.sum_defect a, he]) b (mem_univ b)
    rw [c]
    simp [defectMatrix, zero]
  have nat := cube_ge (e := e) (fun a b => defect G D a b) (fun a b => defect_symm D a b)
    diag (fun a => h.sum_defect a) x y
  have two : (((2 * e - 1 : ℕ)) : ℝ) = 2 * (e : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c, ← two]
  simp only [defectMatrix, Matrix.of_apply]
  exact_mod_cast nat

lemma R_row (h : Reg G d D e) (x : V) : ∑ y, Rm G D e x y = (e : ℝ) * ((e : ℝ) - 1) ^ 2 := by
  have r1 : ∀ z, ∑ y, defectMatrix G ℝ D z y = e := def_row h
  have r2 : ∀ z, ∑ y, (defectMatrix G ℝ D * defectMatrix G ℝ D) z y = (e : ℝ) * e := by
    intro z
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, r1, ← sum_mul]
  have r3 : ∑ y, (defectMatrix G ℝ D * defectMatrix G ℝ D * defectMatrix G ℝ D) x y =
      (e : ℝ) * e * e := by
    simp only [Matrix.mul_apply (M := defectMatrix G ℝ D * defectMatrix G ℝ D)]
    rw [sum_comm]
    simp only [← mul_sum, r1, ← sum_mul, r2]
  simp only [Rm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    r1, r3]
  ring

lemma R_symm (x y : V) : Rm G D e y x = Rm G D e x y := by
  have : (Rm G D e).IsSymm := by
    have hB : (defectMatrix G ℝ D)ᵀ = defectMatrix G ℝ D := defectMatrix_isSymm ℝ D
    unfold Matrix.IsSymm Rm
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_smul, hB, Matrix.mul_assoc]
  exact this.apply x y

/-! ### Traces of `F i (J + B)^j` -/

/-- A polynomial in `A` acts on `J` by its value at `d`. -/
lemma aeval_mul_ones (hreg : G.IsRegularOfDegree d) (p : ℝ[X]) :
    aeval (G.adjMatrix ℝ) p * ones ℝ = p.eval (d : ℝ) • ones ℝ := by
  have AJ : G.adjMatrix ℝ * ones ℝ = (d : ℝ) • ones ℝ := by
    ext x y
    rw [adjMatrix_mul_apply]
    simp [ones, hreg.degree_eq]
  have An : ∀ n : ℕ, G.adjMatrix ℝ ^ n * ones ℝ = (d : ℝ) ^ n • ones ℝ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, AJ, Matrix.mul_smul, ih, smul_smul, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, hp, hq, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mul, An, smul_smul, eval_monomial]

lemma walk_ones (hreg : G.IsRegularOfDegree d) (i : ℕ) :
    walkMat G ℝ i * ones ℝ = Fd d i • ones ℝ := by
  rw [← aeval_wp hreg ℝ i, aeval_mul_ones hreg, Fd]

lemma tr_J : (ones ℝ : Matrix V V ℝ).trace = Fintype.card V := by
  simp [Matrix.trace, Matrix.diag, ones]

lemma products (h : Reg G d D e) :
    (ones ℝ : Matrix V V ℝ) * ones ℝ = (Fintype.card V : ℝ) • ones ℝ ∧
      defectMatrix G ℝ D * ones ℝ = (e : ℝ) • ones ℝ ∧
      ones ℝ * defectMatrix G ℝ D = (e : ℝ) • (ones ℝ : Matrix V V ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x y; simp [Matrix.mul_apply, ones]
  · ext x y
    simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one, def_row h, Matrix.smul_apply,
      smul_eq_mul]
  · ext x y
    simp only [Matrix.mul_apply, ones, Matrix.of_apply, one_mul, def_symm _ y, def_row h,
      Matrix.smul_apply, smul_eq_mul, mul_one]

/-- The traces of `F i (J + B)^j` for `j ≤ 3`. -/
lemma traces (h : Reg G d D e) (i : ℕ) :
    (walkMat G ℝ i * (ones ℝ + defectMatrix G ℝ D) ^ 0).trace = t0 G i ∧
    (walkMat G ℝ i * (ones ℝ + defectMatrix G ℝ D) ^ 1).trace =
      Fintype.card V * Fd d i + t1 G D i ∧
    (walkMat G ℝ i * (ones ℝ + defectMatrix G ℝ D) ^ 2).trace =
      (Fintype.card V + 2 * e) * Fintype.card V * Fd d i + t2 G D e i + e * t0 G i ∧
    (walkMat G ℝ i * (ones ℝ + defectMatrix G ℝ D) ^ 3).trace =
      (((Fintype.card V : ℝ) + 2 * e) * (Fintype.card V + e) + e ^ 2) * Fintype.card V *
        Fd d i + t3 G D e i + (2 * e - 1) * t1 G D i := by
  obtain ⟨JJ, BJ, JB⟩ := products h
  set B := defectMatrix G ℝ D with hB
  set J : Matrix V V ℝ := ones ℝ with hJ
  have trF : (walkMat G ℝ i * J).trace = Fintype.card V * Fd d i := by
    rw [hJ, walk_ones h.regular, trace_smul, tr_J, smul_eq_mul, mul_comm]
  have BBJ : B * B * J = ((e : ℝ) * e) • J := by
    rw [Matrix.mul_assoc, BJ, Matrix.mul_smul, BJ, smul_smul]
  have N2 : (J + B) * (J + B) = ((Fintype.card V : ℝ) + 2 * e) • J + B * B := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, JJ, JB, BJ]
    module
  have N3 : (J + B) ^ 3 =
      (((Fintype.card V : ℝ) + 2 * e) * (Fintype.card V + e) + e ^ 2) • J + B * B * B := by
    rw [pow_succ, pow_two, N2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, JJ, JB, BBJ]
    module
  have BB : B * B = Tm G D e + (e : ℝ) • 1 := by rw [Tm, sub_add_cancel]
  have BBB : B * B * B = Rm G D e + (2 * (e : ℝ) - 1) • B := by rw [Rm, sub_add_cancel]
  refine ⟨by rw [pow_zero, Matrix.mul_one]; rfl, ?_, ?_, ?_⟩
  · rw [pow_one, Matrix.mul_add, trace_add, trF]; rfl
  · rw [pow_two, N2, BB, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, Matrix.mul_smul,
      Matrix.mul_smul, trace_smul, trace_smul, trF, Matrix.mul_one]
    simp only [smul_eq_mul, t2, t0]
    ring
  · rw [N3, BBB, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, Matrix.mul_smul,
      Matrix.mul_smul, trace_smul, trace_smul, trF]
    simp only [smul_eq_mul, t3, t1, ← hB]
    ring

/-! ### The spectrum -/

/-- The trace of `p(A)` for a real symmetric matrix `A`. -/
lemma trace_aeval_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (aeval A p).trace = ∑ i, p.eval (hA.eigenvalues i) := by
  have diag : ∀ v : V → ℝ, aeval (diagonal v) p = diagonal fun i => p.eval (v i) := by
    intro v
    have : diagonal v = diagonalAlgHom ℝ v := rfl
    rw [this, aeval_algHom_apply, aeval_pi_apply]
    rfl
  have conj : aeval A p = (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary)
      (diagonal fun i => p.eval (hA.eigenvalues i)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [aeval_algHom_apply, diag]
    rfl
  rw [conj, trace_map', trace_diagonal]

/-- A polynomial in `A` acts on an eigenvector by its value at the eigenvalue. -/
lemma aeval_mulVec_eigen {A : Matrix V V ℝ} {v : V → ℝ} {l : ℝ} (hv : A *ᵥ v = l • v)
    (p : ℝ[X]) : aeval A p *ᵥ v = p.eval l • v := by
  have An : ∀ n : ℕ, A ^ n *ᵥ v = l ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, smul_mulVec, An, smul_smul, eval_monomial]

/-- An eigenvector for an eigenvalue other than the degree has sum `0`. -/
lemma sum_eq_zero_of_eigen (hreg : G.IsRegularOfDegree d) {v : V → ℝ} {l : ℝ}
    (eig : G.adjMatrix ℝ *ᵥ v = l • v) (hl : l ≠ d) : ∑ x, v x = 0 := by
  have h1 : ∑ x, (G.adjMatrix ℝ *ᵥ v) x = d * ∑ x, v x := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul]
    congr 1
    simp only [adjMatrix_apply, G.adj_comm _ y, sum_boole]
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree, hreg.degree_eq]
  have h2 : ∑ x, (G.adjMatrix ℝ *ᵥ v) x = l * ∑ x, v x := by
    rw [eig, mul_sum]; rfl
  have h3 : ((d : ℝ) - l) * ∑ x, v x = 0 := by
    rw [sub_mul, ← h1, ← h2, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hl))

/-- In a connected regular graph, an eigenvector for the degree is constant. -/
lemma const_of_eigen (hc : G.Connected) (hreg : G.IsRegularOfDegree d) {v : V → ℝ}
    (eig : G.adjMatrix ℝ *ᵥ v = (d : ℝ) • v) (x y : V) : v x = v y := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨x0, -, hmax⟩ := exists_max_image univ v ⟨x, mem_univ x⟩
  have step : ∀ a b : V, G.Adj a b → v a = v x0 → v b = v x0 := by
    intro a b hab ha
    have e1 := congrFun eig a
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ha] at e1
    have e2 : ∑ z ∈ G.neighborFinset a, (v x0 - v z) = 0 := by
      rw [sum_sub_distrib, sum_const, card_neighborFinset_eq_degree, hreg.degree_eq,
        nsmul_eq_mul, e1, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun z _ => sub_nonneg.mpr (hmax z (mem_univ z))).mp e2 b
      ((mem_neighborFinset _ _ _).mpr hab)
    linarith
  have walk : ∀ {a b : V} (p : G.Walk a b), v a = v x0 → v b = v x0 := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (step _ _ hab ha)
  have all : ∀ z, v z = v x0 := fun z => by
    obtain ⟨p⟩ := hc.preconnected x0 z
    exact walk p rfl
  rw [all x, all y]

/-- The eigenvalues other than `d` belong to eigenvectors with sum `0`, on which `B` acts as
`G(A)`; as the row sums of `B` are `e`, `|G| ≤ e` there. -/
lemma abs_Gpoly_le (h : Reg G d D e) (hA : (G.adjMatrix ℝ).IsHermitian) (k : V)
    (hk : hA.eigenvalues k ≠ d) : |(Gpoly d D).eval (hA.eigenvalues k)| ≤ e := by
  set A := G.adjMatrix ℝ with hAdef
  set l := hA.eigenvalues k with hl
  set v : V → ℝ := ⇑(hA.eigenvectorBasis k) with hv
  have eig : A *ᵥ v = l • v := hA.mulVec_eigenvectorBasis k
  have sum0 : ∑ x, v x = 0 := sum_eq_zero_of_eigen h.regular eig hk
  have Jv : (ones ℝ : Matrix V V ℝ) *ᵥ v = 0 := by
    ext x
    simp [Matrix.mulVec, dotProduct, ones, sum0]
  have Bv : defectMatrix G ℝ D *ᵥ v = (Gpoly d D).eval l • v := by
    have e1 := aeval_mulVec_eigen eig (Gpoly d D)
    rw [hAdef, aeval_Gpoly h, add_mulVec, Jv, zero_add] at e1
    exact e1
  have ne : ∃ x, v x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA.eigenvectorBasis.orthonormal.ne_zero k (by ext x; simpa [hv] using hc x)
  obtain ⟨x1, hx1⟩ := ne
  obtain ⟨x0, -, hmax⟩ := exists_max_image univ (fun x => |v x|) ⟨x1, mem_univ _⟩
  have pos : 0 < |v x0| := lt_of_lt_of_le (abs_pos.mpr hx1) (hmax x1 (mem_univ _))
  have bound : |(Gpoly d D).eval l| * |v x0| ≤ e * |v x0| := by
    have e1 := congrFun Bv x0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e1
    rw [← abs_mul, ← e1, ← def_row h x0, sum_mul]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (def_nonneg x0 y)]
    exact mul_le_mul_of_nonneg_left (hmax y (mem_univ _)) (def_nonneg x0 y)
  exact le_of_mul_le_mul_right bound pos

/-- **The spectrum and the sums.** -/
theorem exists_spectrum (h : Reg G d D e) : ∃ (l : V → ℝ) (i0 : V),
    (∀ k, k ≠ i0 → |(Gpoly d D).eval (l k)| ≤ e) ∧
    ∀ i : ℕ,
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) = t0 G i - Fd d i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) =
        t1 G D i - e * Fd d i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * ((Gpoly d D).eval (l k) ^ 2 - e) =
        t2 G D e i - ((e : ℝ) ^ 2 - e) * Fd d i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) *
          ((Gpoly d D).eval (l k) ^ 3 - (2 * e - 1) * (Gpoly d D).eval (l k)) =
        t3 G D e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i := by
  have hA : (G.adjMatrix ℝ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  set l := hA.eigenvalues with hl
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have : Nonempty V := h.conn.nonempty
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos (α := V)
  -- `G(d) = n + e`
  have gd : (Gpoly d D).eval (d : ℝ) = n + e := by
    obtain ⟨x⟩ := this
    have e1 := congrFun (congrFun (aeval_mul_ones h.regular (Gpoly d D)) x) x
    rw [aeval_Gpoly h] at e1
    have e2 : (((ones ℝ : Matrix V V ℝ) + defectMatrix G ℝ D) * (ones ℝ : Matrix V V ℝ)) x x =
        n + e := by
      rw [Matrix.mul_apply]
      simp only [Matrix.add_apply, ones, Matrix.of_apply, mul_one, sum_add_distrib, def_row h,
        sum_const, card_univ, nsmul_eq_mul, hn]
    rw [e2] at e1
    simpa [ones] using e1.symm
  -- there is an eigenvalue `d`
  obtain ⟨i0, hi0⟩ : ∃ i0, l i0 = d := by
    by_contra hc
    push Not at hc
    set one : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => (1 : ℝ)) with hone
    have perp : ∀ k, inner ℝ (hA.eigenvectorBasis k) one = 0 := by
      intro k
      have := sum_eq_zero_of_eigen h.regular (hA.mulVec_eigenvectorBasis k) (hc k)
      simpa [PiLp.inner_apply, hone] using this
    have h1 := hA.eigenvectorBasis.sum_inner_mul_inner one one
    rw [sum_eq_zero fun k _ => by rw [perp k, mul_zero]] at h1
    have h2 : inner ℝ one one = n := by
      simp [hone, hn, EuclideanSpace.norm_sq_eq]
    linarith
  -- and only one
  have uniq : ∀ k, k ≠ i0 → l k ≠ d := by
    intro k hk c
    have con : ∀ j, l j = d → ∀ x y, hA.eigenvectorBasis j x = hA.eigenvectorBasis j y := by
      intro j hj x y
      have eig := hA.mulVec_eigenvectorBasis j
      rw [← hl, hj] at eig
      exact const_of_eigen h.conn h.regular eig x y
    obtain ⟨x⟩ := this
    have orth : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis i0) = 0 :=
      hA.eigenvectorBasis.orthonormal.inner_eq_zero hk
    have e1 : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis i0) =
        n * (hA.eigenvectorBasis k x * hA.eigenvectorBasis i0 x) := by
      rw [PiLp.inner_apply, sum_congr rfl (g := fun _ =>
        hA.eigenvectorBasis k x * hA.eigenvectorBasis i0 x) (fun y _ => by
          rw [con k c y x, con i0 hi0 y x]; simp [mul_comm])]
      rw [sum_const, card_univ, nsmul_eq_mul, hn]
    have zero : ∀ j, l j = d → hA.eigenvectorBasis j x = 0 → False := by
      intro j hj hz
      exact hA.eigenvectorBasis.orthonormal.ne_zero j (by ext y; simpa [con j hj y x] using hz)
    rw [e1] at orth
    rcases mul_eq_zero.mp ((mul_eq_zero.mp orth).resolve_left hn0.ne') with hz | hz
    · exact zero k c hz
    · exact zero i0 hi0 hz
  refine ⟨l, i0, fun k hk => abs_Gpoly_le h hA k (uniq k hk), fun i => ?_⟩
  have W : aeval (G.adjMatrix ℝ) (wp ℝ d i) = walkMat G ℝ i := aeval_wp h.regular ℝ i
  have S : ∀ j : ℕ, ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) ^ j =
      (walkMat G ℝ i * (ones ℝ + defectMatrix G ℝ D) ^ j).trace - Fd d i * (n + e) ^ j := by
    intro j
    have E := trace_aeval_eigenvalues hA (wp ℝ d i * Gpoly d D ^ j)
    simp only [eval_mul, eval_pow] at E
    rw [sum_erase_eq_sub (mem_univ i0), ← E, hi0, gd, map_mul, map_pow, W, aeval_Gpoly h, Fd]
  obtain ⟨T0, T1, T2, T3⟩ := traces h i
  have s0 := S 0
  have s1 := S 1
  have s2 := S 2
  have s3 := S 3
  simp only [pow_zero, mul_one] at s0
  simp only [pow_one] at s1
  rw [pow_zero, Matrix.mul_one] at T0
  rw [T0] at s0
  rw [pow_one] at T1
  rw [T1, ← hn] at s1
  rw [T2, ← hn] at s2
  rw [T3, ← hn] at s3
  refine ⟨s0, ?_, ?_, ?_⟩
  · rw [s1]; ring
  · have split : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * ((Gpoly d D).eval (l k) ^ 2 - e) =
        ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) ^ 2 -
          e * ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [split, s2, s0]
    ring
  · have split : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) *
          ((Gpoly d D).eval (l k) ^ 3 - (2 * e - 1) * (Gpoly d D).eval (l k)) =
        ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) ^ 3 -
          (2 * e - 1) * ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) *
            (Gpoly d D).eval (l k) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    have s1' : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) =
        t1 G D i - e * Fd d i := by rw [s1]; ring
    rw [split, s3, s1']
    ring

end LeapsInBounds.Proofs.RegularWindow
