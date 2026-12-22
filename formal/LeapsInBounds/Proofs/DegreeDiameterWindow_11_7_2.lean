module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (11, 7)`, part 2
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_11_7_16 : ¬ Reg G 11 7 16 := by
  intro h
  have hm : moore 11 7 = 12222222 := by decide +kernel
  have n : Fintype.card V = 12222206 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-58915606011, -58901455845), (-46247454535, -46201959742), (-26553496322, -26481681329), (-2486040420, -2408221974), (22258804796, 22320962203), (43654664257, 43689325702), (58131153551, 58141005670)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨1000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[499597001356075, 11032679690, 61256], [-294204280913, 23860853321, -45788], [-412369994186, -1149931396, 61256], [-280880265872, 84794304, -28930], [-431553969608, -6997379, 41960], [-250020561972, 603539, -122], [-493669613904, -54417, -18271]], 6106753⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-49959699162033, -1103257063, 2411], [29420353249, -2386065287, 1384], [41237065532, 114990481, -4900], [28088014092, -8479528, 2411], [43155398830, 699696, -4068], [25002055876, -60359, -19], [49366961455, 5445, 1834]], -6106752⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
