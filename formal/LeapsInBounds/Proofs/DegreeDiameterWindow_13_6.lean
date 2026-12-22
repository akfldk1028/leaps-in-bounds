module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(13, 6) ≤ M(13, 6) - 10 = 3528880`

Every order from `M(13, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_13_6_0 : ¬ DefE G 13 6 0 :=
  no_defE_of_cert 1000000000
    [(-6309333005, -6309333000), (-4520287898, -4520287893), (-1822710051, -1822710046), (1286884176, 1286884181), (4167901171, 4167901176), (6197545593, 6197545598)]
    ⟨10000000000, [0, 0, 1, 0, 0, 0],
      [[2506513287, 248762, 0], [-351859734, 283905, 0], [-155892074, -47628, 0], [52539629, -9230, 0], [4549778, 2960, 0], [-5530232, 120, 0]], 884653⟩
    ⟨10000000000, [0, 0, -1, 0, 0, 0],
      [[-2506512578, -248762, 0], [351859734, -283905, 0], [155892074, 47628, 0], [-52539629, 9230, 0], [-4549778, -2960, 0], [5530232, -120, 0]], -884652⟩
    (by decide +kernel)

theorem no_defE_13_6_2 : ¬ DefE G 13 6 2 :=
  no_defE_of_cert 10000000000
    [(-63095832548, -63090826139), (-45210541445, -45195214209), (-18238160713, -18216039779), (12858535268, 12879146716), (41672738657, 41685282981), (61973589114, 61977322097)]
    ⟨1000000000000, [1, 0, 0, 0, 0, 0],
      [[56286106801, 18438033, -5804], [-27327154188, 139835, 88], [9667070887, -1322160, 396], [-2815897895, 585524, -189], [664517182, -165463, 55], [-125160203, 34115, -12]], 198651⟩
    ⟨1000000000000, [-1, 0, 0, 0, 0, 0],
      [[-56286101111, -18438036, 5796], [27327154183, -139835, -86], [-9667070886, 1322160, -396], [2815897895, -585524, 189], [-664517182, 165463, -55], [125160203, -34115, 12]], -198650⟩
    (by decide +kernel)

theorem no_defE_13_6_4 : ¬ DefE G 13 6 4 :=
  no_defE_of_cert 10000000000
    [(-63098333706, -63088320886), (-45218201682, -45187547194), (-18249220474, -18204978579), (12848227155, 12889450070), (41666463755, 41691552409), (61971721583, 61979187550)]
    ⟨10000000000000, [1, -1, 0, 0, 0, 0],
      [[-1124528274407, 578087353, 18670], [313163506474, 109475608, 18670], [16062598523, -68063295, -723], [-46983575315, 14886124, -4894], [20134249206, -1134506, 2642], [-5083412947, -223690, -745]], -396733⟩
    ⟨1000000000000, [-1, 1, 0, 0, 0, 0],
      [[112452854205, -57808729, 3116], [-31316360498, -10947593, -4304], [-1606256408, 6806346, 935], [4698356527, -1488616, 238], [-2013424681, 113451, -205], [508341249, 22369, 63]], 396734⟩
    (by decide +kernel)

theorem no_defE_13_6_6 : ¬ DefE G 13 6 6 :=
  no_defE_of_cert 1000000000
    [(-6310083351, -6308581426), (-4522585968, -4517987790), (-1826027979, -1819391687), (1283791743, 1289975186), (4166018702, 4169782003), (6196985335, 6198105232)]
    ⟨10000000000000, [1, 0, 1, 0, 1, 0],
      [[4994112139485, 188191036, 685], [-8286502554, 401540587, 3447], [-5631894652, -16223445, -1674], [-8671420182, 999880, 3447], [-5012004319, -68524, 39], [-9917921766, 5001, -1240]], 1762645⟩
    ⟨10000000000000, [-1, 0, -1, 0, -1, 0],
      [[-4994112039214, -188191040, 2782], [8286491289, -401542257, -5418], [5631899947, 16223681, 2337], [8671418708, -999867, -3641], [5012004549, 68521, 8], [9917921736, -5000, 1232]], -1762644⟩
    (by decide +kernel)

theorem no_defE_13_6_8 : ¬ DefE G 13 6 8 := by
  intro h
  have hm : moore 13 6 = 3528890 := by decide +kernel
  have n : Fintype.card V = 3528882 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 1000000000)
    (win := [(-6310333195, -6308330627), (-4523351544, -4517220632), (-1827133866, -1818285464), (1282760609, 1291005210), (4165390844, 4170408583), (6196798443, 6198291639)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [0, 1, -1, 2, -2, 2],
      [[19683972379813, 2584679634, -8879], [-2788217994046, -12113832073, -61093], [-206313178100, -640188647, -105623], [120827641188, 75116775, -122272], [513772309661, 4446309, 32213], [278064399153, 2174055, 33297]], 693758⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [0, -1, 1, -2, 2, -2],
      [[-19683971620569, -2584707688, 87379], [2788217998036, 12113833088, 60297], [206313193497, 640188165, 107210], [-120827641667, -75116809, 122163], [-513772310815, -4446207, -32339], [-278064399140, -2174056, -33296]], -693757⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(13, 6) ≤ M(13, 6) - 10 = 3528880`. -/
theorem upper_13_6 : DegreeDiameter.UpperBound 13 6 3528880 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 6, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 6 10 3528880 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_13_6_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_6_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_6_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_6_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_6_8 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
