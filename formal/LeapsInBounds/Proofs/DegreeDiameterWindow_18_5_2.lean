module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (18, 5)`, part 2
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_18_5_8 : ¬ DefE G 18 5 8 :=
  no_defE_of_cert 1000000000
    [(-7242486555, -7237378037), (-4402726295, -4388171656), (-338867795, -320652075), (3889081239, 3902003351), (7067522655, 7071675169)]
    ⟨1000000000000, [0, 1, 0, 1, 0],
      [[498563072355, 23642217, 2561, 0], [-972327591, 49469943, -1242, 0], [-1501800421, -1423656, 2074, 0], [-865075858, 62033, -1, 0], [-1717290787, -3038, -450, 0]], 796527⟩
    ⟨10000000000000, [0, -1, 0, -1, 0],
      [[-4985630129209, -236417977, -11554, -202], [9723210650, -494690630, 4577, -138], [15018027395, 14235847, -18627, 3], [8650754128, -620384, -455, 3], [17172908232, 30386, 4577, 0]], -796526⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
