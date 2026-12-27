module

public import Diameter.SmallSixTight
import Diameter.BuildGroup0398

@[expose] public section

noncomputable section

namespace Erdos1045.Small
namespace SixFrame

private def N (x : ℂ) : ℝ := x.re^2 + x.im^2

private def dot (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im

private theorem N_nonneg (a : ℂ) : 0 ≤ N a := by
  unfold N
  positivity

private theorem N_d (a b : ℂ) : N (a-b) = 4*d a b := by
  rw [d_coord]
  simp only [N,Complex.sub_re,Complex.sub_im]
  ring

private theorem N_add (a b : ℂ) : N (a+b) = N a + N b + 2*dot a b := by
  simp only [N,dot,Complex.add_re,Complex.add_im]
  ring

private theorem dot_comm (a b : ℂ) : dot a b = dot b a := by
  unfold dot
  ring

private theorem diam_side {u v w : ℂ} (hu : N u = 4) (hv : N v = 4) (hw : N w = 4)
    (he : u+v+w = 0) : N (u-v) = 12 := by
  have h : N (u+v) = N w := by
    rw [show u+v = -w by linear_combination he]
    simp only [N,Complex.neg_re,Complex.neg_im,neg_sq]
  simp only [N,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] at h hu hv hw ⊢
  linarith only [h,hu,hv,hw]

private theorem frame {a b : ℂ} (hab : N a = N b) (hd : N a = N (a-b)) :
    N (a+b) = 3*N (a-b) ∧ dot (a-b) (a+b) = 0 := by
  simp only [N,dot,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at hab hd ⊢
  constructor <;> linarith only [hab,hd]

/-- Decomposition in a perpendicular pair whose squared lengths have ratio three. -/
private theorem decompose {p q : ℂ} (hp : 0 < N p) (hq : N q = 3*N p)
    (ho : dot p q = 0) (v : ℂ) :
    3*(dot p v)^2 + (dot q v)^2 = 3*N p*N v := by
  have hg : N p*(dot q v)^2 + N q*(dot p v)^2 + (dot p q)^2*N v =
      N p*N q*N v + 2*dot p q*dot p v*dot q v := by
    unfold N dot
    ring
  rw [hq,ho] at hg
  apply mul_left_cancel₀ hp.ne'
  linarith only [hg]

/-- The short resulting pair excludes the opposite orientation of the two frames. -/
private theorem aligned {p q r s : ℂ}
    (hp : 0 < N p) (hq : N q = 3*N p) (ho : dot p q = 0)
    (hr : N r = 12) (hs : N s = 3*N r) (ht : dot r s = 0)
    (hd : N (q+s) + N (p+r) = 16) : N (p+r) = 4 := by
  have h₁ := decompose hp hq ho s
  have h₂ := decompose (by linarith only [hr] : 0 < N r) hs ht p
  rw [hs] at h₁
  rw [dot_comm r p,dot_comm s p] at h₂
  have he : (dot q s - 3*dot p r)*(dot q s + 3*dot p r) = 0 := by
    linarith only [h₁,h₂]
  have h₃ := N_add q s
  have h₄ := N_add p r
  rcases mul_eq_zero.mp he with h | h
  · linarith only [h,h₃,h₄,hq,hs,hd]
  · linarith only [h,h₃,h₄,hq,hs,hd,hr,hp,N_nonneg (q+s)]

private theorem add_triangles {a b u v : ℂ}
    (hab : N a = N b) (hd : N a = N (a-b)) (hp : 0 < N (a-b))
    (hu : N u = 12) (hv : N v = 12) (hr : N (u-v) = 12)
    (ha : N (a+u) = 4) (hb : N (b+v) = 4) :
    N ((a+u)-(b+v)) = 4 := by
  obtain ⟨hq,ho⟩ := frame hab hd
  obtain ⟨hs,ht⟩ := frame (hu.trans hv.symm) (hu.trans hr.symm)
  rw [show (a+u)-(b+v) = (a-b)+(u-v) by ring]
  apply aligned hp hq ho hr hs ht
  simp only [N,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at ha hb ⊢
  linarith only [ha,hb]

/-- Three balanced opposite diameters give the second equilateral triangle. -/
private theorem triangle {z : Sites} (hz : Optimal z) (hh : Hub z)
    (h14 : contact z 1 4) (h25 : contact z 2 5)
    (hc : z 0 + z 2 + z 4 = z 1 + z 3 + z 5)
    (hg : d (z 1) (z 3) = d (z 1) (z 5)) (hw : d (z 1) (z 5) = d (z 3) (z 5)) :
    contact z 2 4 := by
  obtain ⟨h02,h03,h04⟩ := hh
  let r := z 0 - z 3
  let s := z 2 - z 5
  let t := z 4 - z 1
  have hr : N r = 4 := by unfold r; rw [N_d,h03.d_eq]; norm_num
  have hs : N s = 4 := by unfold s; rw [N_d,h25.d_eq]; norm_num
  have ht : N t = 4 := by unfold t; rw [N_d,(contact_symm h14).d_eq]; norm_num
  have hsum : r+s+t = 0 := by unfold r s t; linear_combination hc
  have hrs := diam_side hr hs ht hsum
  have hrt := diam_side hr ht hs (by linear_combination hsum)
  have hst : N ((r-s)-(r-t)) = 12 := by
    rw [show (r-s)-(r-t) = t-s by ring]
    exact diam_side ht hs hr (by linear_combination hsum)
  let a := z 3 - z 5
  let b := z 3 - z 1
  have hab : N a = N b := by
    unfold a b
    rw [N_d,N_d,d_comm (z 3) (z 1),hg,hw]
  have hd : N a = N (a-b) := by
    rw [show a-b = z 1 - z 5 by unfold a b; ring]
    unfold a
    rw [N_d,N_d,hw]
  have hp : 0 < N (a-b) := by
    rw [show a-b = z 1 - z 5 by unfold a b; ring,N_d]
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.injective.ne (by decide : (1:Fin 6) ≠ 5)))
    unfold d
    positivity
  have ea : a+(r-s) = z 0 - z 2 := by unfold a r s; ring
  have eb : b+(r-t) = z 0 - z 4 := by unfold b r t; ring
  have ha : N (a+(r-s)) = 4 := by rw [ea,N_d,h02.d_eq]; norm_num
  have hb : N (b+(r-t)) = 4 := by rw [eb,N_d,h04.d_eq]; norm_num
  have h := add_triangles hab hd hp hrs hrt hst ha hb
  rw [ea,eb,show (z 0 - z 2) - (z 0 - z 4) = z 4 - z 2 by ring,
    N_d,d_comm (z 4) (z 2)] at h
  exact (d_one_iff _ _).mp (by linarith only [h])

end SixFrame

/-- In cyclic order an optimal hexagon has a diameter triangle at alternating sites
and a diameter through each opposite pair. -/
theorem six_contacts {z : Sites} (hz : Optimal z) (ho : BoundaryOrder z) :
    ∃ i : Fin 6, Hub (turn z i) ∧ contact (turn z i) 2 4 ∧
      contact (turn z i) 1 4 ∧ contact (turn z i) 2 5 := by
  obtain ⟨i,h2,h3,h4⟩ := hz.six_hub ho (side_strict hz ho)
  have hh : Hub (turn z i) := by
    unfold Hub contact turn
    simpa using And.intro h2 (And.intro h3 h4)
  have hi := turn_opt hz i
  obtain ⟨h14,h25,hc,hg,hw⟩ := hub_tight hi (turn_order ho i) hh
  exact ⟨i,hh,SixFrame.triangle hi hh h14 h25 hc hg hw,h14,h25⟩

end Erdos1045.Small

