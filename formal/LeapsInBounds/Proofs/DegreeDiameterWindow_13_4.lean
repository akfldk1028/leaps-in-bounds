module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# `N(13, 4) ≤ M(13, 4) - 6 = 24500`

Every order from `M(13, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_13_4_0 : ¬ DefE G 13 4 0 :=
  no_defE_of_cert 1000000000
    [(-5769087349, -5769087344), (-2521690596, -2521690591), (1804059794, 1804059799), (5486718141, 5486718146)]
    ⟨10000000, [1, 0, 0, 0],
      [[1338033, 3411, 0], [-596548, 904, 0], [172285, -528, 0], [-36125, 138, 0]], 3284⟩
    ⟨10000000, [-1, 0, 0, 0],
      [[-1337931, -3411, 0], [596548, -904, 0], [-172285, 528, 0], [36125, -138, 0]], -3283⟩
    (by decide +kernel)

theorem no_defE_13_4_2 : ¬ DefE G 13 4 2 :=
  no_defE_of_cert 100000000
    [(-577628499, -576183449), (-253945404, -250389674), (178745626, 182061294), (548067559, 549272547)]
    ⟨1000000000, [1, 0, 0, 0],
      [[133796441, 341107, -1604], [-59655519, 90409, -379], [17228977, -52780, 248], [-3612667, 13804, -68]], 3284⟩
    ⟨1000000000, [-1, 0, 0, 0],
      [[-133795500, -341119, 1563], [59655497, -90410, 386], [-17228976, 52782, -249], [3612668, -13804, 68]], -3283⟩
    (by decide +kernel)

private def c_13_4_4_1 : Cert :=
  ⟨10000000000, [1, 0, 0, 0],
      [[1337932863, 3411404, -15875, 5], [-596562529, 904160, -3765, 5], [172294717, -527849, 2481, -11], [-36128045, 138055, -681, 5]], 3285⟩

private def c_13_4_4_2 : Cert :=
  ⟨10000000000, [-1, 0, 0, 0],
      [[-1337918038, -3410390, 15571, -201], [596565043, -903708, 3597, -69], [-172294112, 527973, -2541, 0], [36128127, -138036, 671, -6]], -3282⟩

private def c_13_4_4_3 : Cert :=
  ⟨1000000000, [0, 1, 0, 0],
      [[331769374, -424728, 1133, -25], [-63674116, -373950, -1022, -16], [-13527045, 67476, -179, 0], [8889815, 7606, 179, 0]], 8116⟩

private def c_13_4_4_4 : Cert :=
  ⟨10000000000, [0, -1, 0, 0],
      [[-3317617389, 4249903, 2338, 0], [636720000, 3740565, 3564, 0], [135278972, -674518, 3564, -37], [-88899520, -76013, -2187, -6]], -8114⟩

private def c_13_4_4_5 : Cert :=
  ⟨10000000000, [0, 0, 1, 0],
      [[3594754691, -1149961, 10452, -224], [492518307, 3916013, 9793, 0], [-232436634, 334056, -2597, -21], [-82895356, -125979, -1466, -9]], 8827⟩

private def c_13_4_4_6 : Cert :=
  ⟨10000000000, [0, 0, -1, 0],
      [[-3594736042, 1151918, -11310, 5], [-492514032, -3915201, -10147, -90], [232437764, -333844, 2502, -3], [82895534, 126012, 1451, 5]], -8824⟩

private def c_13_4_4_7 : Cert :=
  ⟨1000000000, [0, 0, 0, 1],
      [[174966715, 198884, -398, 0], [74078708, -107912, 216, 0], [19541595, -48063, 216, -1], [3012518, -8807, 24, 0]], 4278⟩

private def c_13_4_4_8 : Cert :=
  ⟨1000000000, [0, 0, 0, -1],
      [[-174964296, -198851, 700, -9], [-74079163, 107950, -371, -1], [-19541394, 48065, -177, 0], [-3012549, 8809, -33, 0]], -4276⟩

private def c_13_4_4_9 : Cert :=
  ⟨10000000000, [22, -15, 50, -50],
      [[71924072352, -18176203, 380861, -6519], [-15987044472, 325759014, 380861, 0], [-15573006355, 18999820, -133107, -911], [-7779336385, 1778, -131527, -464]], 177950⟩

private def c_13_4_4_10 : Cert :=
  ⟨10000000000, [1, -1, 0, 1],
      [[-230069503, 9650357, -28626, 0], [780964172, 3565581, 6802, 0], [502984114, -1682932, 6802, -65], [-94901173, -26037, -2329, -4]], -554⟩

theorem no_defE_13_4_4 : ¬ DefE G 13 4 4 := by
  intro h
  have hm : moore 13 4 = 24506 := by decide +kernel
  have n : Fintype.card V = 24502 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 100000000)
    (win := [(-578342848, -575452532), (-255718994, -248606958), (177079999, 183711798), (547459728, 549869807)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_13_4_4_1, c_13_4_4_2, c_13_4_4_3, c_13_4_4_4, c_13_4_4_5, c_13_4_4_6, c_13_4_4_7, c_13_4_4_8, c_13_4_4_9, c_13_4_4_10],
      ∑ s ∈ Finset.range 4, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_13_4_4_1 (by decide +kernel),
      H c_13_4_4_2 (by decide +kernel),
      H c_13_4_4_3 (by decide +kernel),
      H c_13_4_4_4 (by decide +kernel),
      H c_13_4_4_5 (by decide +kernel),
      H c_13_4_4_6 (by decide +kernel),
      H c_13_4_4_7 (by decide +kernel),
      H c_13_4_4_8 (by decide +kernel),
      H c_13_4_4_9 (by decide +kernel),
      H c_13_4_4_10 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(13, 4) ≤ M(13, 4) - 6 = 24500`. -/
theorem upper_13_4 : DegreeDiameter.UpperBound 13 4 24500 := by
  have ht : 6 ≤ ∑ j ∈ Finset.range 4, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 4 6 24500 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_13_4_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_4_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_13_4_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
