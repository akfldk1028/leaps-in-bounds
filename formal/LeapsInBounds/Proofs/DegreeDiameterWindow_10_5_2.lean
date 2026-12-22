module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (10, 5)`, part 2
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_10_5_8 : ¬ DefE G 10 5 8 :=
  no_defE_of_cert 100000000
    [(-531093481, -529205690), (-330640611, -325380729), (-35883701, -29457858), (275803792, 280282609), (512075302, 513500367)]
    ⟨10000000000000, [0, 1, 0, 1, 0],
      [[4949056224762, 1493954954, 0], [-34659392693, 3258255846, -1623774], [-53189222227, -173600528, -256781], [-30867035747, 14107005, -492020], [-60861771038, -1297944, -375544], [0, 0, -55000], [0, 0, 0], [0, 0, -6741], [0, 0, -684], [0, 0, 0], [0, 0, 0]], 36573⟩
    ⟨100000000000, [0, -1, 0, -1, 0],
      [[-49490359171, -14926159, -10431], [346629917, -32573747, 1542], [531910248, 1737650, -9191], [308672016, -140791, -2364], [608617896, 13026, 1542], [0, 0, -688], [0, 0, -178], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]], -36572⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
