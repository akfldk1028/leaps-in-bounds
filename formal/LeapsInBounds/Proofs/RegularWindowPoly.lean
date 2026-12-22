module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# A small positivity checker for integer polynomials

* A polynomial is a list of integer coefficients, constant term first (`peval` is its value).
* `padd`, `pscale`, `pmul`, `psum` compute with such lists, `zeval` evaluates at an integer and
  `heval p a W` is `W ^ (length - 1) * p(a / W)`.
* `check fuel p`: a test that `p ≥ 0` on `[0, 1]` (lower bound by Horner's scheme, else
  bisection); `check_sound` proves it correct.
* `checkOn W a b F`: the same for `F` on `[a/W, b/W]`.

Everything is defined by structural recursion, so that `decide +kernel` can run it.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegularWindow

/-! ### Integer polynomials -/

/-- The value at `x` of the polynomial with coefficient list `p`, constant term first. -/
def peval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: q, x => c + x * peval q x

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: q => (a * b) :: pscale a q

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

/-- `c + (A + S t) r(t)`. -/
def mulLin (A S : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, a :: r => (c + A * a) :: mulLin A S (S * a) r

/-- The coefficients of `t ↦ W ^ (length - 1) p((A + S t) / W)`. -/
def hsub (A S W : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: q => mulLin A S (c * W ^ q.length) (hsub A S W q)

lemma peval_padd (x : ℝ) : ∀ p q, peval (padd p q) x = peval p x + peval q x
  | [], q => by simp [padd, peval]
  | a :: p, [] => by simp [padd, peval]
  | a :: p, b :: q => by
    simp only [padd, peval, peval_padd x p q]; push_cast; ring

lemma peval_pscale (x : ℝ) (a : ℤ) : ∀ q, peval (pscale a q) x = a * peval q x
  | [] => by simp [pscale, peval]
  | b :: q => by
    simp only [pscale, peval, peval_pscale x a q]; push_cast; ring

lemma peval_pmul (x : ℝ) : ∀ p q, peval (pmul p q) x = peval p x * peval q x
  | [], q => by simp [pmul, peval]
  | a :: p, q => by
    simp only [pmul, peval, peval_padd, peval_pscale, peval_pmul x p q]; push_cast; ring

lemma peval_mulLin (t : ℝ) (A S : ℤ) :
    ∀ (r : List ℤ) (c : ℤ), peval (mulLin A S c r) t = c + (A + S * t) * peval r t
  | [], c => by simp [mulLin, peval]
  | a :: r, c => by
    simp only [mulLin, peval, peval_mulLin t A S r]; push_cast; ring

lemma peval_hsub (A S W : ℤ) (hW : (W : ℝ) ≠ 0) (t : ℝ) :
    ∀ p, (W : ℝ) * peval (hsub A S W p) t = (W : ℝ) ^ p.length * peval p ((A + S * t) / W)
  | [] => by simp [hsub, peval]
  | c :: q => by
    have ih := peval_hsub A S W hW t q
    have e : (A : ℝ) + S * t = W * ((A + S * t) / W) := by field_simp
    simp only [hsub, peval_mulLin, peval, List.length_cons]
    push_cast
    generalize (A + S * t : ℝ) / W = x at ih e ⊢
    rw [e]
    linear_combination (W : ℝ) * x * ih

/-! ### Positivity on `[0, 1]` -/

/-- `min 0 x`, by cases, so that the kernel evaluates `x` once. -/
def min0 : ℤ → ℤ
  | .ofNat _ => 0
  | .negSucc n => .negSucc n

lemma min0_eq (x : ℤ) : min0 x = min 0 x := by
  cases x with
  | ofNat n => simp [min0]
  | negSucc n => rw [min0, min_eq_right (show Int.negSucc n ≤ 0 by omega)]

/-- A lower bound on `[0, 1]`. -/
def lb : List ℤ → ℤ
  | [] => 0
  | c :: q => c + min0 (lb q)

lemma lb_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ p, (lb p : ℝ) ≤ peval p t
  | [] => by simp [lb, peval]
  | c :: q => by
    have ih := lb_le t h0 h1 q
    simp only [lb, peval, min0_eq, Int.cast_add, Int.cast_min, Int.cast_zero]
    have hm : min (0 : ℝ) (lb q) ≤ 0 := min_le_left _ _
    have h2 : min (0 : ℝ) (lb q) ≤ peval q t := le_trans (min_le_right _ _) ih
    have h3 : t * min (0 : ℝ) (lb q) ≤ t * peval q t := mul_le_mul_of_nonneg_left h2 h0
    have h4 : min (0 : ℝ) (lb q) ≤ t * min (0 : ℝ) (lb q) := by
      have := mul_le_mul_of_nonpos_right h1 hm
      rwa [one_mul] at this
    linarith

def check : ℕ → List ℤ → Bool
  | 0, p => decide (0 ≤ lb p)
  | n + 1, p => decide (0 ≤ lb p) || (check n (hsub 0 1 2 p) && check n (hsub 1 1 2 p))

lemma nonneg_of_lb (p : List ℤ) (hp : 0 ≤ lb p) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ peval p t :=
  le_trans (by exact_mod_cast hp) (lb_le t h0 h1 p)

theorem check_sound : ∀ (fuel : ℕ) (p : List ℤ), check fuel p = true →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ peval p t
  | 0, p, h, t, h0, h1 => nonneg_of_lb p (of_decide_eq_true h) t h0 h1
  | n + 1, p, h, t, h0, h1 => by
    rw [check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact nonneg_of_lb p (of_decide_eq_true h) t h0 h1
    have half : ∀ (A : ℤ) (s : ℝ), 0 ≤ peval (hsub A 1 2 p) s → 0 ≤ peval p ((A + s) / 2) := by
      intro A s hs
      have e := peval_hsub A 1 2 (by norm_num) s p
      push_cast at e
      rw [one_mul] at e
      have : 0 ≤ (2 : ℝ) ^ p.length * peval p ((A + s) / 2) := by
        rw [← e]; positivity
      exact nonneg_of_mul_nonneg_right this (by positivity)
    rcases le_total t (1 / 2) with ht | ht
    · have := half 0 (2 * t) (check_sound n _ hl (2 * t) (by linarith) (by linarith))
      convert this using 2
      push_cast; ring
    · have := half 1 (2 * t - 1) (check_sound n _ hr (2 * t - 1) (by linarith) (by linarith))
      convert this using 2
      push_cast; ring

/-- A test that `F ≥ 0` on `[a/W, b/W]`. -/
def checkOn (W a b : ℤ) (F : List ℤ) : Bool := check 40 (hsub a (b - a) W F)

theorem checkOn_sound {W a b : ℤ} {F : List ℤ} (hW : 0 < W) (hab : a < b)
    (h : checkOn W a b F = true) (x : ℝ) (ha : (a : ℝ) / W ≤ x) (hb : x ≤ (b : ℝ) / W) :
    0 ≤ peval F x := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hab' : (0 : ℝ) < b - a := by rw [sub_pos]; exact_mod_cast hab
  rw [div_le_iff₀ hW'] at ha
  rw [le_div_iff₀ hW'] at hb
  set t : ℝ := (W * x - a) / (b - a) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hab'.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one hab']; linarith
  have h1 := check_sound 40 _ h t t0 t1
  have e := peval_hsub a (b - a) W hW'.ne' t F
  have ex : ((a : ℝ) + ((b - a : ℤ) : ℝ) * t) / W = x := by
    rw [ht]; push_cast
    rw [mul_div_cancel₀ _ hab'.ne']
    field_simp
    ring
  rw [ex] at e
  have : 0 ≤ (W : ℝ) ^ F.length * peval F x := by
    rw [← e]; exact mul_nonneg hW'.le h1
  exact nonneg_of_mul_nonneg_right this (pow_pos hW' _)

/-! ### Sums and values at rationals -/

/-- `f 0 + ... + f (n - 1)`. -/
def psum (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => padd (psum f n) (f n)

lemma peval_psum (x : ℝ) (f : ℕ → List ℤ) :
    ∀ n, peval (psum f n) x = ∑ i ∈ Finset.range n, peval (f i) x
  | 0 => by simp [psum, peval]
  | n + 1 => by rw [psum, peval_padd, peval_psum x f n, Finset.sum_range_succ]

/-- The value at an integer. -/
def zeval : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: q, x => c + x * zeval q x

lemma peval_intCast (x : ℤ) : ∀ p, peval p x = (zeval p x : ℝ)
  | [] => by simp [peval, zeval]
  | c :: q => by simp [peval, zeval, peval_intCast x q]

/-- `W ^ (length - 1) * p(a / W)`. -/
def heval (a W : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: q => c * W ^ q.length + a * heval a W q

lemma heval_spec (a W : ℤ) (hW : (W : ℝ) ≠ 0) :
    ∀ p, (W : ℝ) * (heval a W p : ℝ) = (W : ℝ) ^ p.length * peval p ((a : ℝ) / W)
  | [] => by simp [heval, peval]
  | c :: q => by
    have ih := heval_spec a W hW q
    have e : (a : ℝ) = W * ((a : ℝ) / W) := by field_simp
    simp only [heval, peval, List.length_cons]
    push_cast
    generalize (a : ℝ) / W = x at ih e ⊢
    rw [e]
    linear_combination (W : ℝ) * x * ih

end LeapsInBounds.Proofs.RegularWindow
