module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (9, 8)`, part 2
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_9_8_16 : ¬ Reg G 9 8 16 := by
  intro h
  have hm : moore 9 8 = 21570706 := by decide +kernel
  have n : Fintype.card V = 21570690 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-53517700266, -53510430922), (-44509226589, -44485124186), (-30204146315, -30163906789), (-12051458749, -12003696891), (7800626576, 7844883358), (26839092967, 26871282829), (42582496118, 42599461684), (52951585039, 52956262135)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨1000000000000000, [1, 0, 1, 0, 1, 0, 1, 0],
      [[499792002907054, 9229020566, 16529], [-276955190599, 20377127393, 12043], [-203078472860, -1216535865, -9089], [-283767524673, 111663268, 16529], [-193898343584, -11486268, -8692], [-296957127138, 1246272, 11959], [-172655978573, -137692, 1], [-339784527051, 15823, -7486]], 10781723⟩
    (by decide +kernel)
  have b2 := H ⟨1000000000000000, [-1, 0, -1, 0, -1, 0, -1, 0],
      [[-499791998369539, -9229052393, 13753], [276954864675, -20377212474, -23218], [203078842092, 1216549836, 13753], [283767456577, -111663615, -18947], [193898356304, 11486828, 9406], [296957124911, -1246241, -12179], [172655979220, 137656, 64], [339784526760, -15820, 7470]], -10781722⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
