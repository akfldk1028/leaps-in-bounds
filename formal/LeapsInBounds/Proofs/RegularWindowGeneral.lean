module

public import LeapsInBounds.Proofs.RegularWindowBase
public import LeapsInBounds.Proofs.RegularWindowPoly
import Mathlib.Tactic

/-!
# Window certificates: the general checker

A certificate for `(d, k, e)` consists of `k` windows `[a_s / DW, b_s / DW]`, an integer `D > 0`,
weights `w_s`, rows `c_i0 … c_i3` of coefficients (any number of rows) and a `limit`. With `F i`
the walk polynomials, `G = F 0 + … + F k`, `E = (1, G, G² - e, G³ - (2e-1) G)` and
`C = ∑ c_ij F i E j`:

* `winOK` checks that the windows are disjoint and that `G - e` and `G + e` both change sign in
  each. So `|G x| ≤ e` forces `x` into a window (`Windows.mem`), by counting roots.
* `certOK` checks `C ≥ D w_s` on window `s`, that the rows `i ≥ k` are not positive, and that
  `certBase + budget < limit * D`.
* `cert_sum`: if `budget` bounds `∑_{i < k} (c_i1 tr(F i B) + c_i2 tr(F i T) + c_i3 tr(F i R))`,
  then the numbers `n_s` of eigenvalues other than `d` in the windows satisfy `∑ n_s = n - 1` and
  `∑ w_s n_s < limit`.

The budgets depend on how large `e` is; see `RegularWindowSmall` and `RegularWindowTwo`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

/-! ### The polynomials, as integer lists -/

/-- `(wp i, wp (i+1))`, as coefficient lists. -/
def fpair (d : ℕ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [0, 1])
  | i + 1 =>
    match fpair d i with
    | (a, b) => (b, padd (0 :: b) (pscale (-((if i = 0 then d else d - 1 : ℕ) : ℤ)) a))

/-- `wp i`, as a coefficient list. -/
def fpoly (d i : ℕ) : List ℤ := (fpair d i).1

lemma peval_fpair (d : ℕ) (x : ℝ) : ∀ i, peval (fpair d i).1 x = (wp ℝ d i).eval x ∧
    peval (fpair d i).2 x = (wp ℝ d (i + 1)).eval x
  | 0 => by simp [fpair, wp, peval]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := peval_fpair d x i
    refine ⟨h2, ?_⟩
    show peval (padd (0 :: (fpair d i).2)
      (pscale (-((if i = 0 then d else d - 1 : ℕ) : ℤ)) (fpair d i).1)) x = _
    rw [peval_padd, peval_pscale, peval, h1, h2, wp, eval_sub, eval_mul, eval_mul, eval_X,
      eval_C]
    push_cast; ring

lemma peval_fpoly (d : ℕ) (x : ℝ) (i : ℕ) : peval (fpoly d i) x = (wp ℝ d i).eval x :=
  (peval_fpair d x i).1

/-- `G`, as a coefficient list. -/
def gpl (d k : ℕ) : List ℤ := psum (fpoly d) (k + 1)

lemma peval_gpl (d k : ℕ) (x : ℝ) : peval (gpl d k) x = (Gpoly d k).eval x := by
  rw [gpl, peval_psum, Gpoly, eval_finsetSum]
  exact sum_congr rfl fun i _ => peval_fpoly d x i

lemma natDegree_wp (d : ℕ) : ∀ i, (wp ℝ d i).natDegree ≤ i
  | 0 => by simp [wp]
  | 1 => by simp [wp]
  | i + 2 => by
    rw [wp]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 := natDegree_wp d (i + 1)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]; omega
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_wp d i).trans (by omega))

lemma natDegree_Gpoly (d k : ℕ) : (Gpoly d k).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_wp d i).trans (by rw [mem_range] at hi; omega)

/-! ### Windows -/

/-- `p 0 && … && p (n - 1)`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

lemma of_allBelow {p : ℕ → Bool} : ∀ {n}, allBelow p n = true → ∀ i < n, p i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact of_allBelow h.1 i hi
    · exact h.2

/-- Left and right ends of window `s`, in units of `1 / DW`. -/
def wa (win : List (ℤ × ℤ)) (s : ℕ) : ℤ := (win.getD s (0, 0)).1

def wb (win : List (ℤ × ℤ)) (s : ℕ) : ℤ := (win.getD s (0, 0)).2

/-- `G(x) - e` and `G(x) + e` change sign between `a / DW` and `b / DW`. -/
def signsOK (e : ℕ) (DW a b : ℤ) (g : List ℤ) : Bool :=
  (decide (DW * heval a DW g < -(e * DW ^ g.length)) &&
      decide (e * DW ^ g.length < DW * heval b DW g)) ||
    (decide (e * DW ^ g.length < DW * heval a DW g) &&
      decide (DW * heval b DW g < -(e * DW ^ g.length)))

def winOK (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) : Bool :=
  decide (0 < DW) && decide (0 < k) &&
    allBelow (fun s => decide (wa win s < wb win s) &&
      signsOK e DW (wa win s) (wb win s) (gpl d k) &&
      allBelow (fun t => decide (wb win t < wa win s)) s) k

/-- What `winOK` says, for real numbers. -/
structure Windows (d k e : ℕ) (a b : ℕ → ℝ) : Prop where
  pos : 0 < k
  lt : ∀ s < k, a s < b s
  sep : ∀ s < k, ∀ t < s, b t < a s
  signs : ∀ s < k, ((Gpoly d k).eval (a s) < -e ∧ e < (Gpoly d k).eval (b s)) ∨
    (e < (Gpoly d k).eval (a s) ∧ (Gpoly d k).eval (b s) < -e)

lemma windows_of_winOK {d k e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)}
    (h : winOK d k e DW win = true) :
    0 < DW ∧ Windows d k e (fun s => (wa win s : ℝ) / DW) (fun s => (wb win s : ℝ) / DW) := by
  unfold winOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hW, hk⟩, hall⟩ := h
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  have one : ∀ s < k, wa win s < wb win s ∧
      signsOK e DW (wa win s) (wb win s) (gpl d k) = true ∧ ∀ t < s, wb win t < wa win s := by
    intro s hs
    have := of_allBelow hall s hs
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, fun t ht => of_decide_eq_true (of_allBelow this.2 t ht)⟩
  have mono : ∀ x y : ℤ, x < y → (x : ℝ) / DW < (y : ℝ) / DW := fun x y hxy =>
    div_lt_div_of_pos_right (by exact_mod_cast hxy) hW'
  have val : ∀ x : ℤ, (DW : ℝ) * (heval x DW (gpl d k) : ℝ) =
      (DW : ℝ) ^ (gpl d k).length * (Gpoly d k).eval ((x : ℝ) / DW) := fun x => by
    rw [heval_spec x DW hW'.ne', peval_gpl]
  have hP : (0 : ℝ) < (DW : ℝ) ^ (gpl d k).length := pow_pos hW' _
  have up : ∀ x : ℤ, (e : ℤ) * DW ^ (gpl d k).length < DW * heval x DW (gpl d k) →
      (e : ℝ) < (Gpoly d k).eval ((x : ℝ) / DW) := fun x hx => by
    have : ((e : ℝ) * (DW : ℝ) ^ (gpl d k).length) < (DW : ℝ) * (heval x DW (gpl d k) : ℝ) := by
      exact_mod_cast hx
    rw [val, mul_comm] at this
    exact lt_of_mul_lt_mul_left this hP.le
  have down : ∀ x : ℤ, DW * heval x DW (gpl d k) < -((e : ℤ) * DW ^ (gpl d k).length) →
      (Gpoly d k).eval ((x : ℝ) / DW) < -e := fun x hx => by
    have : (DW : ℝ) * (heval x DW (gpl d k) : ℝ) < -((e : ℝ) * (DW : ℝ) ^ (gpl d k).length) := by
      exact_mod_cast hx
    rw [val] at this
    have : (DW : ℝ) ^ (gpl d k).length * (Gpoly d k).eval ((x : ℝ) / DW) <
        (DW : ℝ) ^ (gpl d k).length * (-(e : ℝ)) := by linear_combination this
    exact lt_of_mul_lt_mul_left this hP.le
  refine ⟨hW, hk, fun s hs => mono _ _ (one s hs).1,
    fun s hs t ht => mono _ _ ((one s hs).2.2 t ht), fun s hs => ?_⟩
  have := (one s hs).2.1
  unfold signsOK at this
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
  simp only [decide_eq_true_eq] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨down _ h1, up _ h2⟩
  · exact Or.inr ⟨up _ h1, down _ h2⟩

/-- **`|G x| ≤ e` forces `x` into a window.** -/
theorem Windows.mem {d k e : ℕ} {a b : ℕ → ℝ} (w : Windows d k e a b) (x : ℝ)
    (hx : |(Gpoly d k).eval x| ≤ e) : ∃ s < k, a s ≤ x ∧ x ≤ b s := by
  set g := Gpoly d k with hg
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have cont : Continuous fun t => g.eval t := g.continuous
  -- the windows hold all the roots of `g - c` for `c = ±e`
  have roots : ∀ c : ℝ, c = e ∨ c = -(e : ℝ) → ∀ y, g.eval y = c →
      ∃ s < k, a s ≤ y ∧ y ≤ b s := by
    intro c hc y hy
    have root : ∀ s, ∃ r, s < k → g.eval r = c ∧ a s ≤ r ∧ r ≤ b s := by
      intro s
      by_cases hs : s < k
      · have hab := (w.lt s hs).le
        have mem : c ∈ Set.uIcc (g.eval (a s)) (g.eval (b s)) := by
          rw [Set.mem_uIcc]
          rcases w.signs s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc with rfl | rfl
          · exact Or.inl ⟨by linarith, h2.le⟩
          · exact Or.inl ⟨h1.le, by linarith⟩
          · exact Or.inr ⟨by linarith, h1.le⟩
          · exact Or.inr ⟨h2.le, by linarith⟩
        obtain ⟨r, hr, e1⟩ := intermediate_value_uIcc (cont.continuousOn) mem
        rw [Set.uIcc_of_le hab] at hr
        exact ⟨r, fun _ => ⟨e1, hr.1, hr.2⟩⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose r hr using root
    have inj : Set.InjOn r (range k : Set ℕ) := by
      intro s hs t ht hst
      rw [mem_coe, mem_range] at hs ht
      rcases lt_trichotomy s t with h | h | h
      · have := w.sep t ht s h
        have := (hr s hs).2.2
        have := (hr t ht).2.1
        linarith
      · exact h
      · have := w.sep s hs t h
        have := (hr t ht).2.2
        have := (hr s hs).2.1
        linarith
    set p := g - C c with hp
    have p0 : p ≠ 0 := by
      intro h0
      have h1 : g.eval (a 0) = c := by
        have := congrArg (eval (a 0)) h0
        rwa [hp, eval_sub, eval_C, eval_zero, sub_eq_zero] at this
      rcases w.signs 0 w.pos with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rcases hc with rfl | rfl <;> linarith
    have mem : ∀ z, g.eval z = c → z ∈ p.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots p0, IsRoot, hp, eval_sub, eval_C, hz, sub_self]
    have sub : (range k).image r ⊆ p.roots.toFinset := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
      exact mem _ (hr s (mem_range.mp hs)).1
    have card : #p.roots.toFinset ≤ #((range k).image r) := by
      rw [card_image_of_injOn inj, card_range]
      refine p.roots.toFinset_card_le.trans ((card_roots' p).trans ?_)
      rw [hp, natDegree_sub_C]
      exact natDegree_Gpoly d k
    have := eq_of_subset_of_card_le sub card
    obtain ⟨s, hs, rfl⟩ := mem_image.mp (this ▸ mem y hy)
    rw [mem_range] at hs
    exact ⟨s, hs, (hr s hs).2⟩
  by_contra none
  push Not at none
  -- between `x` and an end of a window there is a root outside all windows
  have find : ∀ z, (e : ℝ) < |g.eval z| → (∀ y ∈ Set.uIcc x z, y ≠ z →
      ∀ s < k, a s ≤ y → b s < y) → False := by
    intro z hz out
    have mem : (e : ℝ) ∈ Set.uIcc |g.eval x| |g.eval z| := by
      rw [Set.mem_uIcc]; exact Or.inl ⟨hx, hz.le⟩
    obtain ⟨y, hy, e1⟩ := intermediate_value_uIcc (f := fun t => |g.eval t|)
      (cont.abs.continuousOn) mem
    simp only at e1
    have yz : y ≠ z := fun c => by rw [c] at e1; linarith
    have : ∃ s < k, a s ≤ y ∧ y ≤ b s := by
      rcases (abs_eq e0).mp e1 with h | h
      · exact roots e (Or.inl rfl) y h
      · exact roots (-e) (Or.inr rfl) y h
    obtain ⟨s, hs, h1, h2⟩ := this
    exact absurd (out y hy yz s hs h1) (not_lt.mpr h2)
  have big : ∀ s < k, (e : ℝ) < |g.eval (a s)| ∧ (e : ℝ) < |g.eval (b s)| := by
    intro s hs
    rcases w.signs s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_abs.mpr (Or.inr (by linarith)), lt_abs.mpr (Or.inl h2)⟩
    · exact ⟨lt_abs.mpr (Or.inl h1), lt_abs.mpr (Or.inr (by linarith))⟩
  set T := (range k).filter fun s => a s ≤ x with hT
  rcases T.eq_empty_or_nonempty with h0 | h0
  · -- left of all windows
    have left : ∀ s < k, x < a s := by
      intro s hs
      by_contra c
      have : s ∈ T := mem_filter.mpr ⟨mem_range.mpr hs, not_lt.mp c⟩
      rw [h0] at this
      exact absurd this (notMem_empty s)
    have h00 : ∀ s < k, a 0 ≤ a s := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | h
      · exact le_rfl
      · exact ((w.lt 0 w.pos).trans (w.sep s hs 0 h)).le
    refine find (a 0) (big 0 w.pos).1 fun y hy yz s hs h1 => ?_
    rw [Set.uIcc_of_le (left 0 w.pos).le] at hy
    have : y < a 0 := lt_of_le_of_ne hy.2 yz
    exact absurd h1 (not_le.mpr (this.trans_le (h00 s hs)))
  · -- right of window `s`, the last one starting before `x`
    set s := T.max' h0 with hs
    have sT := T.max'_mem h0
    rw [← hs, hT, mem_filter, mem_range] at sT
    obtain ⟨sk, sx⟩ := sT
    have bx : b s < x := none s sk sx
    refine find (b s) (big s sk).2 fun y hy yz t ht h1 => ?_
    rw [Set.uIcc_of_ge bx.le] at hy
    have yb : b s < y := lt_of_le_of_ne hy.1 (Ne.symm yz)
    rcases lt_trichotomy t s with h | rfl | h
    · exact ((w.sep s sk t h).trans (w.lt s sk)).trans yb
    · exact yb
    · have : t ∉ T := fun c => absurd (T.le_max' t c) (by omega)
      have : x < a t := by
        by_contra c
        exact this (mem_filter.mpr ⟨mem_range.mpr ht, not_lt.mp c⟩)
      exact absurd (h1.trans hy.2) (not_le.mpr this)

/-! ### Certificates -/

/-- One certificate: the claim is `∑ w_s n_s < limit`. -/
structure Cert where
  D : ℤ
  w : List ℤ
  c : List (List ℤ)
  limit : ℤ

/-- Weight of window `s`. -/
def Cert.wt (c : Cert) (s : ℕ) : ℤ := c.w.getD s 0

/-- Coefficient of `F i E j`. -/
def Cert.co (c : Cert) (i j : ℕ) : ℤ := (c.c.getD i []).getD j 0

lemma Cert.co_of_le (c : Cert) {i : ℕ} (hi : c.c.length ≤ i) (j : ℕ) : c.co i j = 0 := by
  simp [Cert.co, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- `s E`; `E` is not computed if `s = 0`. -/
def scaled (s : ℤ) (E : List ℤ) : List ℤ := if s = 0 then [] else pscale s E

lemma peval_scaled (x : ℝ) (s : ℤ) (E : List ℤ) : peval (scaled s E) x = s * peval E x := by
  unfold scaled
  split_ifs with h
  · simp [h, peval]
  · exact peval_pscale x s E

/-- `C = ∑ c_ij F i E j`. -/
def cpoly (d k e : ℕ) (c : Cert) : List ℤ :=
  psum (fun i => pmul (fpoly d i) (padd [c.co i 0] (padd (scaled (c.co i 1) (gpl d k))
    (padd (scaled (c.co i 2) (padd (pmul (gpl d k) (gpl d k)) [-(e : ℤ)]))
      (scaled (c.co i 3) (padd (pmul (gpl d k) (pmul (gpl d k) (gpl d k)))
        (pscale (-(2 * e - 1)) (gpl d k)))))))) c.c.length

lemma peval_cpoly (d k e : ℕ) (c : Cert) (x : ℝ) :
    peval (cpoly d k e c) x = ∑ i ∈ range c.c.length, (wp ℝ d i).eval x *
      (c.co i 0 + c.co i 1 * (Gpoly d k).eval x +
        c.co i 2 * ((Gpoly d k).eval x ^ 2 - e) +
        c.co i 3 * ((Gpoly d k).eval x ^ 3 - (2 * e - 1) * (Gpoly d k).eval x)) := by
  rw [cpoly, peval_psum]
  refine sum_congr rfl fun i _ => ?_
  simp only [peval_pmul, peval_padd, peval_scaled, peval_pscale, peval_fpoly, peval_gpl, peval,
    mul_zero, add_zero]
  push_cast
  ring

/-- `C ≥ D w_s` on window `s`. -/
def posOK (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : Cert) : Bool :=
  allBelow (fun s => checkOn DW (wa win s) (wb win s)
    (padd (cpoly d k e c) [-(c.D * c.wt s)])) k

/-- The rows `i ≥ k` are not positive. -/
def signOK (k : ℕ) (c : Cert) : Bool :=
  allBelow (fun i => decide (i < k) || (decide (c.co i 0 ≤ 0) && decide (c.co i 1 ≤ 0) &&
    decide (c.co i 2 ≤ 0) && decide (c.co i 3 ≤ 0))) c.c.length

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => isum f n + f n

def imax (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => max (imax f n) (f n)

lemma isum_eq (f : ℕ → ℤ) : ∀ n, isum f n = ∑ i ∈ range n, f i
  | 0 => by simp [isum]
  | n + 1 => by rw [isum, isum_eq f n, sum_range_succ]

lemma imax_nonneg (f : ℕ → ℤ) : ∀ n, 0 ≤ imax f n
  | 0 => le_rfl
  | n + 1 => le_trans (imax_nonneg f n) (le_max_left _ _)

lemma le_imax (f : ℕ → ℤ) : ∀ {n i}, i < n → f i ≤ imax f n
  | 0, i, hi => by omega
  | n + 1, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact le_trans (le_imax f hi) (le_max_left _ _)
    · exact le_max_right _ _

/-- The part of the bound that does not depend on the graph. -/
def certBase (d e : ℕ) (n : ℤ) (c : Cert) : ℤ :=
  c.co 0 0 * n - isum (fun i => zeval (fpoly d i) d *
    (c.co i 0 + e * c.co i 1 + ((e : ℤ) ^ 2 - e) * c.co i 2 +
      (e : ℤ) * ((e : ℤ) - 1) ^ 2 * c.co i 3)) c.c.length

/-- All conditions on one certificate, given the bound `budget` of the graph-dependent part. -/
def certOK (d k e : ℕ) (n budget : ℤ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : Cert) : Bool :=
  decide (0 < c.D) && signOK k c && posOK d k e DW win c &&
    decide (certBase d e n c + budget < c.limit * c.D)

/-- **Each certificate bounds a weighted count of the eigenvalues in the windows.** -/
theorem cert_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (h : Reg G d k e) (diag : ∀ x, defect G k x x = 0)
    (tr0 : ∀ i < k, t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0) (budget : Cert → ℤ)
    (hb : ∀ c : Cert, ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
      c.co i 3 * t3 G k e i) ≤ (budget c : ℝ))
    {DW : ℤ} {win : List (ℤ × ℤ)} (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Cert,
        certOK d k e (Fintype.card V) (budget c) DW win c = true →
          ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit := by
  obtain ⟨l, i0, hg, hS⟩ := exists_spectrum h
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  set a : ℕ → ℝ := fun s => (wa win s : ℝ) / DW with ha
  set b : ℕ → ℝ := fun s => (wb win s : ℝ) / DW with hb'
  set n := Fintype.card V with hn
  set N : ℕ → ℕ := fun s => #((univ.erase i0).filter fun v => a s ≤ l v ∧ l v ≤ b s) with hN
  -- each eigenvalue other than `d` lies in exactly one window
  have only : ∀ v ∈ univ.erase i0, ∀ f : ℕ → ℝ, ∃ s < k, (a s ≤ l v ∧ l v ≤ b s) ∧
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = f s := by
    intro v hv f
    obtain ⟨s, hs, h1, h2⟩ := W.mem (l v) (hg v (ne_of_mem_erase hv))
    refine ⟨s, hs, ⟨h1, h2⟩, ?_⟩
    rw [sum_eq_single s]
    · rw [ite_eq_left ⟨h1, h2⟩, mul_one]
    · intro t ht hts
      rw [mem_range] at ht
      rw [ite_eq_right, mul_zero]
      rintro ⟨h3, h4⟩
      rcases Nat.lt_or_gt_of_ne hts with c1 | c1
      · have := W.sep s hs t c1
        linarith
      · have := W.sep t ht s c1
        linarith
    · intro c1; exact absurd (mem_range.mpr hs) c1
  have count : ∀ f : ℕ → ℝ, ∑ v ∈ univ.erase i0,
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) =
        ∑ t ∈ range k, f t * N t := by
    intro f
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum, sum_boole]
  have total : ∑ s ∈ range k, N s + 1 = n := by
    have h1 := count (fun _ => 1)
    have h2 : ∀ v ∈ univ.erase i0, ∑ t ∈ range k,
        (1 : ℝ) * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = 1 := by
      intro v hv
      obtain ⟨s, -, -, c⟩ := only v hv (fun _ => 1)
      exact c
    rw [sum_congr rfl h2, sum_const, card_erase_of_mem (mem_univ i0), card_univ, ← hn,
      nsmul_eq_mul, mul_one] at h1
    simp only [one_mul] at h1
    have h3 : n - 1 = ∑ s ∈ range k, N s := by exact_mod_cast h1
    have : 0 < n := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  refine ⟨N, total, fun c hc => ?_⟩
  unfold certOK at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hD, hsign⟩, hpos⟩, hbound⟩ := hc
  have hk : 0 < k := W.pos
  have point : ∀ v ∈ univ.erase i0,
      ∑ s ∈ range k, ((c.D : ℝ) * c.wt s) * (if a s ≤ l v ∧ l v ≤ b s then 1 else 0) ≤
        peval (cpoly d k e c) (l v) := by
    intro v hv
    obtain ⟨s, hs, ⟨h1, h2⟩, one⟩ := only v hv (fun s => (c.D : ℝ) * c.wt s)
    have hsw := of_allBelow hpos s hs
    have hab : wa win s < wb win s := by
      have := (div_lt_div_iff_of_pos_right (by exact_mod_cast hW : (0 : ℝ) < DW)).mp (W.lt s hs)
      exact_mod_cast this
    have := checkOn_sound hW hab hsw (l v) h1 h2
    rw [peval_padd] at this
    simp only [peval, mul_zero, add_zero, Int.cast_neg, Int.cast_mul] at this
    rw [one]; linarith
  have sumineq := sum_le_sum point
  rw [count] at sumineq
  set L := c.c.length with hL
  -- the graph-dependent part of each row
  set T : ℕ → ℝ := fun i => (c.co i 0 : ℝ) * t0 G i + c.co i 1 * t1 G k i +
    c.co i 2 * t2 G k e i + c.co i 3 * t3 G k e i with hT
  set U : ℕ → ℝ := fun i => Fd d i * (c.co i 0 + e * c.co i 1 + ((e : ℝ) ^ 2 - e) * c.co i 2 +
    (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.co i 3) with hU
  have rhs : ∑ v ∈ univ.erase i0, peval (cpoly d k e c) (l v) =
      ∑ i ∈ range L, T i - ∑ i ∈ range L, U i := by
    have each : ∀ i ∈ range L, ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
        (c.co i 0 + c.co i 1 * (Gpoly d k).eval (l v) +
          c.co i 2 * ((Gpoly d k).eval (l v) ^ 2 - e) +
          c.co i 3 * ((Gpoly d k).eval (l v) ^ 3 - (2 * e - 1) * (Gpoly d k).eval (l v))) =
        T i - U i := by
      intro i _
      obtain ⟨s0, s1, s2, s3⟩ := hS i
      have split : ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
          (c.co i 0 + c.co i 1 * (Gpoly d k).eval (l v) +
            c.co i 2 * ((Gpoly d k).eval (l v) ^ 2 - e) +
            c.co i 3 * ((Gpoly d k).eval (l v) ^ 3 - (2 * e - 1) * (Gpoly d k).eval (l v))) =
          c.co i 0 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) +
          c.co i 1 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) * (Gpoly d k).eval (l v) +
          c.co i 2 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
            ((Gpoly d k).eval (l v) ^ 2 - e) +
          c.co i 3 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
            ((Gpoly d k).eval (l v) ^ 3 - (2 * e - 1) * (Gpoly d k).eval (l v)) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by ring
      rw [split, s0, s1, s2, s3, hT, hU]
      ring
    simp only [peval_cpoly]
    rw [sum_comm, sum_congr rfl each, sum_sub_distrib]
  -- the rows `i ≥ k` contribute at most `0`
  have high : ∑ i ∈ range L, T i ≤ ∑ i ∈ range k, T i := by
    have pad : ∑ i ∈ range L, T i = ∑ i ∈ range (max L k), T i := by
      refine sum_subset (range_subset_range.mpr (le_max_left _ _)) fun i _ hi => ?_
      rw [mem_range, not_lt] at hi
      simp only [hT, c.co_of_le hi, Int.cast_zero, zero_mul, add_zero]
    rw [pad, ← sum_range_add_sum_Ico T (le_max_right L k)]
    refine add_le_of_nonpos_right (sum_nonpos fun i hi => ?_)
    rw [mem_Ico] at hi
    have iL : i < L := by omega
    have := of_allBelow hsign i iL
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at this
    simp only [decide_eq_true_eq] at this
    rcases this with c1 | ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩
    · omega
    have F := fun x y => walk_nonneg (G := G) i x y
    have p0 : 0 ≤ t0 G i := sum_nonneg fun x _ => F x x
    have p1 : 0 ≤ t1 G k i := tr_mul_nonneg F fun x y => def_nonneg x y
    have p2 : 0 ≤ t2 G k e i := tr_mul_nonneg F fun x y => T_nonneg h x y
    have p3 : 0 ≤ t3 G k e i := tr_mul_nonneg F fun x y => R_nonneg h diag x y
    have q0 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 0 : ℝ) ≤ 0 by exact_mod_cast c0) p0
    have q1 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 1 : ℝ) ≤ 0 by exact_mod_cast c1) p1
    have q2 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 2 : ℝ) ≤ 0 by exact_mod_cast c2) p2
    have q3 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 3 : ℝ) ≤ 0 by exact_mod_cast c3) p3
    simp only [hT]
    linarith
  have low : ∑ i ∈ range k, T i = c.co 0 0 * (n : ℝ) +
      ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
        c.co i 3 * t3 G k e i) := by
    have split : ∀ i ∈ range k, T i = (if i = 0 then (c.co i 0 : ℝ) * n else 0) +
        ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i + c.co i 3 * t3 G k e i) := by
      intro i hi
      simp only [hT, tr0 i (mem_range.mp hi), mul_ite, mul_zero]
      ring
    rw [sum_congr rfl split, sum_add_distrib, sum_ite_eq' (range k) 0,
      ite_eq_left (mem_range.mpr hk)]
  have base : (certBase d e n c : ℝ) = c.co 0 0 * (n : ℝ) - ∑ i ∈ range L, U i := by
    have Fz : ∀ i, Fd d i = (zeval (fpoly d i) d : ℝ) := fun i => by
      rw [Fd, ← peval_fpoly, show ((d : ℕ) : ℝ) = ((d : ℤ) : ℝ) by norm_cast, peval_intCast]
    rw [certBase, isum_eq, ← hL]
    push_cast
    congr 1
    exact sum_congr rfl fun i _ => by rw [hU]; simp only [Fz]
  have bud := hb c
  have final : (certBase d e n c : ℝ) + budget c < c.limit * c.D := by exact_mod_cast hbound
  have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
  have lhs : ∑ s ∈ range k, (c.D : ℝ) * c.wt s * N s =
      (c.D : ℝ) * ∑ s ∈ range k, (c.wt s : ℝ) * N s := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [lhs, rhs] at sumineq
  have : (c.D : ℝ) * ∑ s ∈ range k, (c.wt s : ℝ) * N s < c.D * c.limit := by
    rw [mul_comm (c.D : ℝ) c.limit]; linarith
  have := lt_of_mul_lt_mul_left this hD'.le
  exact_mod_cast this

/-- Two certificates with opposite weights that leave no integer. -/
def pairOK (d k e : ℕ) (n : ℤ) (budget : Cert → ℤ) (DW : ℤ) (win : List (ℤ × ℤ))
    (c₁ c₂ : Cert) : Bool :=
  winOK d k e DW win && certOK d k e n (budget c₁) DW win c₁ &&
    certOK d k e n (budget c₂) DW win c₂ &&
    allBelow (fun s => decide (c₂.wt s = -c₁.wt s)) k && decide (c₁.limit + c₂.limit ≤ 1)

/-- A pair that passes contradicts the bounds it proves. -/
theorem not_pairOK {d k e : ℕ} {n : ℤ} {budget : Cert → ℤ} {DW : ℤ} {win : List (ℤ × ℤ)}
    {c₁ c₂ : Cert} (hc : pairOK d k e n budget DW win c₁ c₂ = true)
    (sums : winOK d k e DW win = true → ∃ N : ℕ → ℕ, ∀ c : Cert,
      certOK d k e n (budget c) DW win c = true → ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit) :
    False := by
  unfold pairOK at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hw, h1⟩, h2⟩, hopp⟩, hlim⟩ := hc
  obtain ⟨N, H⟩ := sums hw
  have b1 := H c₁ h1
  have b2 := H c₂ h2
  have neg : ∑ s ∈ range k, c₂.wt s * (N s : ℤ) = -∑ s ∈ range k, c₁.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  omega

end LeapsInBounds.Proofs.RegularWindow
