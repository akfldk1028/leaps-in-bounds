module

public import LeapsInBounds.Proofs.RegularWindowGeneral
import Mathlib.Tactic

/-!
# Several inequalities and an enumeration

Each certificate proves `∑ w_s n_s < limit`, and `∑ n_s = n - 1`. When no single pair of them
decides, several do together: the certificates with a single non-zero weight bound each `n_s`
(`boxOf`), and `noPoint` runs through the integer points of this box. `cuts_exclude` says that if
every point breaks one of the inequalities, there is no graph.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegularWindow

open Finset

def dot : List ℤ → List ℤ → ℤ
  | a :: p, b :: q => a * b + dot p q
  | _, _ => 0

/-- `f lo && f (lo + 1) && … && f (lo + n - 1)`. -/
def allFrom (f : ℤ → Bool) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, lo => f lo && allFrom f n (lo + 1)

lemma of_allFrom {f : ℤ → Bool} : ∀ {n lo}, allFrom f n lo = true →
    ∀ v, lo ≤ v → v < lo + n → f v = true
  | 0, lo, _, v, h1, h2 => by omega
  | n + 1, lo, h, v, h1, h2 => by
    rw [allFrom, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact of_allFrom h.2 v (by omega) (by omega)

/-- Some cut `(w, limit)` has `limit ≤ w · p`. -/
def broken (cuts : List (List ℤ × ℤ)) (p : List ℤ) : Bool :=
  cuts.any fun c => decide (c.2 ≤ dot c.1 p)

/-- Every `N` in the box (ranges `(lo, hi)`) with sum `rest`, preceded by `acc` reversed, breaks a
cut. The last entry is determined by the sum. -/
def noPoint (cuts : List (List ℤ × ℤ)) : List (ℤ × ℤ) → ℤ → List ℤ → Bool
  | [], rest, acc => !decide (rest = 0) || broken cuts acc.reverse
  | [(lo, hi)], rest, acc =>
    !decide (lo ≤ rest ∧ rest ≤ hi) || broken cuts (rest :: acc).reverse
  | (lo, hi) :: b :: box, rest, acc =>
    allFrom (fun v => noPoint cuts (b :: box) (rest - v) (v :: acc)) (hi - lo + 1).toNat lo

/-- `N` lies in the box. -/
def InBox : List (ℤ × ℤ) → List ℤ → Prop
  | [], [] => True
  | (lo, hi) :: box, v :: N => (lo ≤ v ∧ v ≤ hi) ∧ InBox box N
  | _, _ => False

lemma of_broken {cuts : List (List ℤ × ℤ)} {p : List ℤ} (h : broken cuts p = true) :
    ∃ c ∈ cuts, c.2 ≤ dot c.1 p := by
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
  exact ⟨c, hc, of_decide_eq_true h⟩

theorem noPoint_sound (cuts : List (List ℤ × ℤ)) : ∀ (box : List (ℤ × ℤ)) (rest : ℤ)
    (acc : List ℤ), noPoint cuts box rest acc = true → ∀ N : List ℤ, InBox box N →
    N.sum = rest → ∃ c ∈ cuts, c.2 ≤ dot c.1 (acc.reverse ++ N)
  | [], rest, acc, h, N, hN, hs => by
    cases N with
    | nil =>
      rw [noPoint, Bool.or_eq_true] at h
      rcases h with h | h
      · simp at hs h; exact absurd hs.symm h
      · simpa using of_broken h
    | cons v N => exact hN.elim
  | [(lo, hi)], rest, acc, h, N, hN, hs => by
    match N, hN with
    | [v], hN =>
      obtain ⟨⟨h1, h2⟩, -⟩ := hN
      have ev : v = rest := by simpa using hs
      subst ev
      rw [noPoint, Bool.or_eq_true] at h
      rcases h with h | h
      · simp [h1, h2] at h
      · simpa using of_broken h
    | [], hN => exact hN.elim
    | v :: w :: N, hN => exact hN.2.elim
  | (lo, hi) :: b :: box, rest, acc, h, N, hN, hs => by
    match N, hN with
    | v :: N, hN =>
      obtain ⟨⟨h1, h2⟩, hN⟩ := hN
      rw [noPoint] at h
      have h' := of_allFrom h v h1 (by omega)
      rw [List.sum_cons] at hs
      obtain ⟨c, hc, hle⟩ := noPoint_sound cuts (b :: box) (rest - v) (v :: acc) h' N hN (by omega)
      refine ⟨c, hc, ?_⟩
      simpa using hle
    | [], hN => exact hN.elim

/-- Only the weight of window `s` is non-zero. -/
def single (c : Cert) (k s : ℕ) : Bool := (List.range k).all fun t => t == s || c.wt t == 0

/-- The bounds on `n_s` that the certificates with a single non-zero weight give. -/
def loOf (k s : ℕ) : List Cert → ℤ → ℤ
  | [], lo => lo
  | c :: cs, lo =>
    loOf k s cs (if single c k s && decide (c.wt s < 0) then
      max lo (-((c.limit - 1) / (-c.wt s))) else lo)

def hiOf (k s : ℕ) : List Cert → ℤ → ℤ
  | [], hi => hi
  | c :: cs, hi =>
    hiOf k s cs (if single c k s && decide (0 < c.wt s) then
      min hi ((c.limit - 1) / c.wt s) else hi)

def boxOf (certs : List Cert) (k : ℕ) (n : ℤ) : List (ℤ × ℤ) :=
  (List.range k).map fun s => (loOf k s certs 0, hiOf k s certs (n - 1))

lemma sum_single {c : Cert} {k s : ℕ} (h : single c k s = true) (hs : s < k) (N : ℕ → ℕ) :
    ∑ t ∈ range k, c.wt t * (N t : ℤ) = c.wt s * N s := by
  refine sum_eq_single s (fun t ht hts => ?_) fun h => absurd (mem_range.mpr hs) h
  have := List.all_eq_true.mp h t (List.mem_range.mpr (mem_range.mp ht))
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at this
  rcases this with c1 | c1
  · exact absurd c1 hts
  · rw [c1, zero_mul]

lemma loOf_le {k s : ℕ} (hs : s < k) (N : ℕ → ℕ) : ∀ (certs : List Cert) (lo : ℤ),
    lo ≤ N s → (∀ c ∈ certs, ∑ t ∈ range k, c.wt t * (N t : ℤ) < c.limit) →
    loOf k s certs lo ≤ N s
  | [], lo, h, _ => h
  | c :: cs, lo, h, H => by
    rw [loOf]
    refine loOf_le hs N cs _ ?_ fun c' hc' => H c' (List.mem_cons_of_mem _ hc')
    split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h1 := H c (List.mem_cons_self ..)
      rw [sum_single hc.1 hs] at h1
      refine max_le h ?_
      have pos : 0 < -c.wt s := by omega
      have : -(N s : ℤ) ≤ (c.limit - 1) / (-c.wt s) := by
        rw [Int.le_ediv_iff_mul_le pos]
        have e : -(N s : ℤ) * -c.wt s = c.wt s * N s := by ring
        omega
      omega
    · exact h

lemma le_hiOf {k s : ℕ} (hs : s < k) (N : ℕ → ℕ) : ∀ (certs : List Cert) (hi : ℤ),
    (N s : ℤ) ≤ hi → (∀ c ∈ certs, ∑ t ∈ range k, c.wt t * (N t : ℤ) < c.limit) →
    (N s : ℤ) ≤ hiOf k s certs hi
  | [], hi, h, _ => h
  | c :: cs, hi, h, H => by
    rw [hiOf]
    refine le_hiOf hs N cs _ ?_ fun c' hc' => H c' (List.mem_cons_of_mem _ hc')
    split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h1 := H c (List.mem_cons_self ..)
      rw [sum_single hc.1 hs] at h1
      refine le_min h ?_
      rw [Int.le_ediv_iff_mul_le hc.2]
      have e : (N s : ℤ) * c.wt s = c.wt s * N s := by ring
      omega
    · exact h

lemma inBox_map (f : ℕ → ℤ × ℤ) (g : ℕ → ℤ) : ∀ (l : List ℕ),
    (∀ s ∈ l, (f s).1 ≤ g s ∧ g s ≤ (f s).2) → InBox (l.map f) (l.map g)
  | [], _ => trivial
  | a :: l, h => ⟨h a (List.mem_cons_self ..),
      inBox_map f g l fun s hs => h s (List.mem_cons_of_mem _ hs)⟩

lemma dot_range : ∀ (w : List ℤ) (f : ℕ → ℤ),
    dot w ((List.range w.length).map f) = ∑ s ∈ range w.length, w.getD s 0 * f s
  | [], f => by simp [dot]
  | a :: w, f => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, dot,
      dot_range w (f ∘ Nat.succ), sum_range_succ']
    simp [add_comm]

lemma sum_map_range (f : ℕ → ℤ) (k : ℕ) : ((List.range k).map f).sum = ∑ s ∈ range k, f s := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- **Exclusion by cuts.** -/
theorem cuts_exclude {k n : ℕ} (certs : List Cert) (N : ℕ → ℕ)
    (total : ∑ s ∈ range k, N s + 1 = n)
    (H : ∀ c ∈ certs, ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit)
    (len : (certs.all fun c => c.w.length == k) = true)
    (no : noPoint (certs.map fun c => (c.w, c.limit)) (boxOf certs k n) ((n : ℤ) - 1) [] = true) :
    False := by
  have tot : ∑ s ∈ range k, (N s : ℤ) = (n : ℤ) - 1 := by
    have : ((∑ s ∈ range k, N s + 1 : ℕ) : ℤ) = n := by rw [total]
    push_cast at this
    omega
  have box : InBox (boxOf certs k n) ((List.range k).map fun s => (N s : ℤ)) := by
    refine inBox_map _ _ _ fun s hs => ?_
    rw [List.mem_range] at hs
    refine ⟨loOf_le hs N certs 0 (Int.natCast_nonneg _) H, le_hiOf hs N certs _ ?_ H⟩
    rw [← tot]
    exact single_le_sum (f := fun t => (N t : ℤ)) (fun _ _ => Int.natCast_nonneg _)
      (mem_range.mpr hs)
  obtain ⟨c, hc, hle⟩ := noPoint_sound _ _ _ _ no _ box (by rw [sum_map_range, tot])
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  have lc : c'.w.length = k := by simpa using List.all_eq_true.mp len c' hc'
  have := H c' hc'
  simp only [List.reverse_nil, List.nil_append] at hle
  rw [← lc] at hle this
  rw [dot_range] at hle
  exact absurd (lt_of_le_of_lt hle this) (lt_irrefl _)

end LeapsInBounds.Proofs.RegularWindow
