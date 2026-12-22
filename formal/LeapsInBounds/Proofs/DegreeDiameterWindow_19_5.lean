module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(19, 5) ≤ M(19, 5) - 10 = 2111860`

Every order from `M(19, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_19_5_0 : ¬ DefE G 19 5 0 :=
  no_defE_of_cert 1000000000
    [(-7446487112, -7446487107), (-4514382004, -4514381999), (-329954079, -329954074), (4014465384, 4014465389), (7276357799, 7276357804)]
    ⟨10000000000, [0, 0, 0, 0, 1],
      [[1009249784, 204814, 0], [386630518, -31463, 0], [100351923, -19146, 0], [19215987, -4732, 0], [2321793, -637, 0]], 213099⟩
    ⟨10000000000, [0, 0, 0, 0, -1],
      [[-1009248600, -204814, 0], [-386630518, 31463, 0], [-100351923, 19146, 0], [-19215987, 4732, 0], [-2321793, 637, 0]], -213098⟩
    (by decide +kernel)

theorem no_defE_19_5_2 : ¬ DefE G 19 5 2 :=
  no_defE_of_cert 10000000000
    [(-74470549319, -74459188760), (-45160027388, -45127607381), (-3319865994, -3279217010), (40130212836, 40159089543), (72758933150, 72768220323)]
    ⟨1000000000000, [1, 0, 0, 0, 0],
      [[82528851469, -29112172, -12466], [-32329799621, -2299397, -730], [8805477707, 2064178, 869], [-1830892254, -581549, -259], [284013962, 102725, 47]], 174268⟩
    ⟨100000000000, [-1, 0, 0, 0, 0],
      [[-8252884193, 2911218, 1244], [3232979961, 229940, 73], [-880547771, -206418, -87], [183089225, 58155, 26], [-28401396, -10272, -5]], -174267⟩
    (by decide +kernel)

theorem no_defE_19_5_4 : ¬ DefE G 19 5 4 :=
  no_defE_of_cert 1000000000
    [(-7447622345, -7445350231), (-4517622954, -4511138946), (-334019274, -325889469), (4011576645, 4017351991), (7275428573, 7277286010)]
    ⟨100000000000, [1, 0, 1, 0, 0],
      [[40035733273, -4047904, 427], [-3779572254, -3859038, 1], [-869501624, 305028, -212], [-114997545, 42646, -16], [130023925, 6586, 28]], 845368⟩
    ⟨100000000000, [-1, 0, -1, 0, 0],
      [[-40035732046, 4047893, -436], [3779572252, 3859030, -1], [869501628, -305027, 212], [114997545, -42646, 16], [-130023925, -6586, -28]], -845367⟩
    (by decide +kernel)

theorem no_defE_19_5_6 : ¬ DefE G 19 5 6 :=
  no_defE_of_cert 1000000000
    [(-7448189347, -7444781173), (-4519242649, -4509516624), (-336052103, -323857377), (4010131468, 4018794497), (7274963577, 7277749732)]
    ⟨1000000000000, [0, 1, 0, 1, 0],
      [[498717815560, 19997719, 1492], [-867337969, 41736919, -773], [-1340175303, -1135726, 1492], [-771623772, 46781, -6], [-1532419269, -2164, -300]], 1053399⟩
    ⟨1000000000000, [0, -1, 0, -1, 0],
      [[-498717773833, -19997823, -610], [867331187, -41736633, 307], [1340176446, 1135696, -1341], [771623731, -46783, -31], [1532419243, 2165, 307]], -1053398⟩
    (by decide +kernel)

theorem no_defE_19_5_8 : ¬ DefE G 19 5 8 :=
  no_defE_of_cert 1000000000
    [(-7448755942, -7444211703), (-4520861828, -4507893767), (-338085091, -321825422), (4008685752, 4020236474), (7274498324, 7278213201)]
    ⟨10000000000000, [0, 1, 0, 1, 0],
      [[4987178392857, 199979346, 14906], [-8673415202, 417372154, -7937], [-13401720725, -11357442, 14906], [-7716237113, 467781, -50], [-15324199058, -21640, -3004]], 1053398⟩
    ⟨10000000000000, [0, -1, 0, -1, 0],
      [[-4987177742090, -199979743, -5215], [8673318305, -417366692, 3067], [13401737776, 11356923, -13399], [7716236673, -467820, -314], [15324198563, 21646, 3067]], -1053397⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(19, 5) ≤ M(19, 5) - 10 = 2111860`. -/
theorem upper_19_5 : DegreeDiameter.UpperBound 19 5 2111860 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 5, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 5 10 2111860 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_19_5_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_5_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_5_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_5_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_5_8 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWindow
