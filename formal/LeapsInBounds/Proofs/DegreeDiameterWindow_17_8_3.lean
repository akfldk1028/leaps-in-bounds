module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (17, 8)`, part 3
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_17_8_32 : ¬ Reg G 17 8 32 := by
  intro h
  have hm : moore 17 8 = 4867629602 := by decide +kernel
  have n : Fintype.card V = 4867629570 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 100000000000)
    (win := [(-754983309371, -754971344202), (-623690201359, -623649576134), (-418395939133, -418326134862), (-160994797429, -160909752347), (118344671782, 118425097288), (385009541877, 385068893616), (604937611050, 604969190573), (749578648113, 749587400538)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨10000000000000000000, [0, 2, 0, 2, 0, 2, 0, 2],
      [[10000368756863765577, -8821014851532, 214638], [493664699543146, -18511301919702, -396230], [359497825826349, 565229990479, 214638], [505966624867078, -26218710159, -325424], [343034403676702, 1357268224, 135792], [529546799562990, -73931847, -225244], [305185395845457, 4133959, 213], [605545191524682, -237205, 52450]], 4867791190⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000000000, [0, -2, 0, -2, 0, -2, 0, -2],
      [[-10000368756690021558, 8821013857591, 308667], [-493664706413186, 18511300322106, 228171], [-359497819768027, -565229866639, -157846], [-505966625785968, 26218722252, 308667], [-343034403613696, -1357268338, -131923], [-529546799574689, 73932054, 224382], [-305185395840556, -4133994, -41], [-605545191526099, 237208, -52477]], -4867791189⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
