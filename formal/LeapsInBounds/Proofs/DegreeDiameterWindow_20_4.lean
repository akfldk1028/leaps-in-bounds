module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(20, 4) ≤ M(20, 4) - 5 = 144796`

Every order from `M(20, 4)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_20_4_0 : ¬ DefE G 20 4 0 :=
  no_defE_of_cert 1000000000
    [(-7211022949, -7211022944), (-3071491986, -3071491981), (2351656697, 2351656702), (6930858229, 6930858234)]
    ⟨100000000, [1, 0, 0, 0],
      [[13247209, 13641, 0], [-4785194, 2844, 0], [1109495, -1333, 0], [-178633, 266, 0]], 19192⟩
    ⟨100000000, [-1, 0, 0, 0],
      [[-13247036, -13641, 0], [4785194, -2844, 0], [-1109495, 1333, 0], [178633, -266, 0]], -19191⟩
    (by decide +kernel)

theorem no_defE_20_4_1 : ¬ DefE G 20 4 1 :=
  no_defE_of_cert 1000000000
    [(-7212807951, -7209235283), (-3075944577, -3067037693), (2347444502, 2355866393), (6929313467, 6932401141)]
    ⟨1000000000, [1, 0, 0, 0],
      [[132470977, 136407, -251], [-47851991, 28436, -46], [11094971, -13333, 24], [-1786337, 2660, -5]], 19192⟩
    ⟨1000000000, [-1, 0, 0, 0],
      [[-132470839, -136407, 249], [47851991, -28436, 47], [-11094971, 13333, -25], [1786337, -2660, 5]], -19191⟩
    (by decide +kernel)

theorem no_defE_20_4_2 : ¬ DefE G 20 4 2 :=
  no_defE_of_cert 1000000000
    [(-7214590303, -7207444949), (-3080395500, -3062581676), (2343229778, 2360073606), (6927766843, 6933942201)]
    ⟨10000000000, [1, 0, 0, 0],
      [[1324707069, 1364081, -2502], [-478520379, 284365, -464], [110949954, -133328, 245], [-17863418, 26604, -51]], 19192⟩
    ⟨10000000000, [-1, 0, 0, 0],
      [[-1324706061, -1364087, 2477], [478520368, -284365, 468], [-110949953, 133329, -245], [17863418, -26604, 51]], -19191⟩
    (by decide +kernel)

theorem no_defE_20_4_3 : ¬ DefE G 20 4 3 :=
  no_defE_of_cert 100000000
    [(-721637004, -720565191), (-308484481, -305812388), (233901248, 236427839), (692621833, 693548144)]
    ⟨1000000000, [2, 1, 3, 0],
      [[1696294502, -78374, 193], [-19710375, 314507, 193], [-29376387, 17676, -41], [-11752139, -492, -33]], 245715⟩
    ⟨1000000000, [-2, -1, -3, 0],
      [[-1696291610, 78368, -267], [19710320, -314503, -183], [29376377, -17676, 43], [11752144, 492, 32]], -245714⟩
    (by decide +kernel)

theorem no_defE_20_4_4 : ¬ DefE G 20 4 4 :=
  no_defE_of_cert 100000000
    [(-721814712, -720385620), (-308929248, -305366432), (233479263, 236848072), (692466797, 693701882)]
    ⟨1000000000, [1, 0, 1, 0],
      [[496616795, 74399, 53], [-5245210, 154900, 53], [-3018646, -3991, 9], [-5997347, 157, -19]], 71953⟩
    ⟨1000000000, [-1, 0, -1, 0],
      [[-496613171, -74399, 18], [5245103, -154906, -95], [3018666, 3992, 1], [5997336, -157, 18]], -71952⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(20, 4) ≤ M(20, 4) - 5 = 144796`. -/
theorem upper_20_4 : DegreeDiameter.UpperBound 20 4 144796 := by
  have ht : 5 ≤ ∑ j ∈ Finset.range 4, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 4 5 144796 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_20_4_0 (h.toDefE (by omega))
  · exact no_defE_20_4_1 (h.toDefE (by omega))
  · exact no_defE_20_4_2 (h.toDefE (by omega))
  · exact no_defE_20_4_3 (h.toDefE (by omega))
  · exact no_defE_20_4_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
