module

public import Diameter.SmallFrame
import Diameter.BuildAfterStationaryRemainder

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset

variable {n d k : ℕ} [NeZero n] {z w : Fin n → ℂ} {c : List ℕ}

namespace Chart

variable (p : Chart z)

theorem corner_diff (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.h) :
    p.t (p.J j) - p.t (p.J i) ≤ π * ((j-i : ℕ) : ℝ) / 3 := by
  have hs := sum_le_sum (s := Ico i j) (fun r hr =>
    p.block_angle_le r ((mem_Ico.mp hr).2.trans_le hj))
  rw [sum_Ico_sub (fun r => p.t (p.J r)) hij,sum_const,Nat.card_Ico,nsmul_eq_mul] at hs
  linarith

/-- The upper bound uses the intervening blocks, and the lower bound uses
the remaining blocks in the half turn. -/
theorem corner_limits (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.h) :
    π * ((3-(p.h-(j-i)) : ℕ) : ℝ)/3 ≤ p.t (p.J j) - p.t (p.J i) ∧
    p.t (p.J j) - p.t (p.J i) ≤ π * ((min 3 (j-i) : ℕ) : ℝ)/3 := by
  constructor
  · by_cases hg : 3 ≤ p.h-(j-i)
    · rw [Nat.sub_eq_zero_of_le hg,Nat.cast_zero,mul_zero,zero_div]
      exact sub_nonneg.mpr (p.t_mono (p.J_le hij hj) (p.J_le_n hj))
    have hl := p.corner_diff 0 i (Nat.zero_le _) (hij.trans hj)
    have hu := p.corner_diff j p.h hj le_rfl
    rw [p.J_zero,p.t_zero,Nat.sub_zero] at hl
    rw [p.J_end,p.t_end,Nat.cast_sub hj] at hu
    rw [Nat.cast_sub (by omega : p.h-(j-i) ≤ 3),Nat.cast_sub (by omega : j-i ≤ p.h),
      Nat.cast_sub hij,Nat.cast_ofNat]
    linarith
  · rcases le_total 3 (j-i) with hl|hl
    · rw [min_eq_left hl,Nat.cast_ofNat]
      linarith [(p.t_bounds (p.J_le_n (hij.trans hj))).1,(p.t_bounds (p.J_le_n hj)).2]
    · rw [min_eq_right hl]
      exact p.corner_diff i j hij hj

end Chart

namespace Frame

variable (f : Frame d k) (p : Chart z)

/-- Radius when i and j are already in increasing order. The reference
difference is oriented, so the estimate also holds for an unordered frame. -/
def orderedRadius (c : List ℕ) (i j : ℕ) : Box :=
  let a := f.t (c.take j).sum - f.t (c.take i).sum
  let lo := Box.pi * Box.exactRat (↑(3-(c.length-(j-i)) : ℕ)) / Box.exactRat 3
  let hi := Box.pi * Box.exactRat (↑(min 3 (j-i) : ℕ)) / Box.exactRat 3
  Box.max (a-lo) (hi-a)

def cornerRadius (c : List ℕ) (i j : ℕ) : Box :=
  if i ≤ j then f.orderedRadius c i j else f.orderedRadius c j i

def delta (i : ℕ) := p.t (p.J i) - (f.t (p.J i)).x

theorem orderedRadius_bound (hc : List.ofFn p.c = c) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.h) :
    |f.delta p i - f.delta p j| ≤ (f.orderedRadius c i j).x := by
  obtain ⟨hlo,hhi⟩ := p.corner_limits i j hij hj
  simp only [delta,orderedRadius,Box.max_x,Box.sub_x,Box.div_x,Box.mul_x,
    Box.pi_x,Box.rat_x,Rat.cast_natCast,Rat.cast_ofNat,p.word_length hc,
    ← p.J_eq_take_of_word hc i (hij.trans hj),← p.J_eq_take_of_word hc j hj]
  rw [abs_le]
  constructor
  · exact (neg_le_neg (le_max_right _ _)).trans (by linarith)
  · exact le_trans (by linarith) (le_max_left _ _)

theorem cornerRadius_bound (hc : List.ofFn p.c = c) (i j : ℕ) (hi : i ≤ p.h) (hj : j ≤ p.h) :
    |f.delta p i - f.delta p j| ≤ (f.cornerRadius c i j).x := by
  by_cases h : i ≤ j
  · rw [cornerRadius,ite_eq_left h]
    exact f.orderedRadius_bound p hc i j h hj
  rw [cornerRadius,ite_eq_right h,abs_sub_comm]
  exact f.orderedRadius_bound p hc j i (by omega) hi

/-- Select a corner or, at the final index, the mean over all corners. -/
def cornerSelect (c : List ℕ) (j : ℕ) (b : ℕ → Box) : Box :=
  if j = c.length then Box.sum (fun r : Fin c.length => b r.val) / Box.exactRat c.length
  else b j

def pivotDelta (c : List ℕ) (j : ℕ) : ℝ :=
  if j = c.length then (∑ r : Fin c.length, f.delta p r.val) / c.length
  else f.delta p j

def pivotRadius (c : List ℕ) (j i : ℕ) := cornerSelect c j (f.cornerRadius c i)

theorem pivotRadius_bound (hc : List.ofFn p.c = c) (j : ℕ) (hj : j ≤ c.length)
    (i : ℕ) (hi : i ∈ range p.h) :
    |f.delta p i - f.pivotDelta p c j| ≤ (f.pivotRadius c j i).x := by
  have hh := p.word_length hc
  have hi' := (mem_range.mp hi).le
  by_cases he : j = c.length
  · have hp : (0 : ℝ) < c.length := Nat.cast_pos.mpr (by have := p.h_min; omega)
    simp only [pivotDelta,pivotRadius,cornerSelect,ite_eq_left he,Box.div_x,Box.sum_x,
      Box.rat_x,Rat.cast_natCast]
    have hmean : f.delta p i - (∑ r : Fin c.length, f.delta p r.val) / c.length =
        (∑ r : Fin c.length, (f.delta p i - f.delta p r.val)) / c.length := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [hmean,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun r _ => f.cornerRadius_bound p hc i r.val hi'
        (r.isLt.le.trans hh.le))) hp.le
  rw [pivotDelta,pivotRadius,cornerSelect,ite_eq_right he,ite_eq_right he]
  exact f.cornerRadius_bound p hc i j hi' (hj.trans hh.le)

def cornerRow (c : List ℕ) (i : ℕ) := f.row (c.take i).sum

def pivotRow (c : List ℕ) (j i : ℕ) (r : Fin d) : Box :=
  f.cornerRow c i r - cornerSelect c j (fun l => f.cornerRow c l r)

theorem cornerRow_eq (hc : List.ofFn p.c = c) (hf : f.Fits p.t n) (i : ℕ) (hi : i ≤ p.h) :
    dot (fun r => (f.cornerRow c i r).x) (f.shift p.t) = f.delta p i := by
  simp only [cornerRow,← p.J_eq_take_of_word hc i hi,delta,hf _ (p.J_le_n hi),
    add_sub_cancel_left]

theorem select_eq (hc : List.ofFn p.c = c) (hf : f.Fits p.t n) (j : ℕ) (hj : j ≤ c.length) :
    dot (fun r => (cornerSelect c j (fun l => f.cornerRow c l r)).x) (f.shift p.t) =
      f.pivotDelta p c j := by
  have hh := p.word_length hc
  by_cases he : j = c.length
  · simp only [cornerSelect,pivotDelta,ite_eq_left he,Box.div_x,Box.sum_x,Box.rat_x,
      Rat.cast_natCast,dot,div_mul_eq_mul_div,sum_mul,← sum_div]
    rw [sum_comm]
    exact congrArg (· / (c.length:ℝ)) (sum_congr rfl fun i _ =>
      f.cornerRow_eq p hc hf i.val (i.isLt.le.trans hh.le))
  simp only [cornerSelect,pivotDelta,ite_eq_right he]
  exact f.cornerRow_eq p hc hf j (hj.trans hh.le)

theorem pivotRow_eq (hc : List.ofFn p.c = c) (hf : f.Fits p.t n) (j : ℕ) (hj : j ≤ c.length)
    (i : ℕ) (hi : i ≤ p.h) :
    dot (fun r => (f.pivotRow c j i r).x) (f.shift p.t) = f.delta p i - f.pivotDelta p c j := by
  rw [← f.cornerRow_eq p hc hf i hi,← f.select_eq p hc hf j hj]
  simp only [pivotRow,Box.sub_x,dot,sub_mul,sum_sub_distrib]

def pivotArg (c : List ℕ) (a i : ℕ) : Box :=
  f.t (c.take i).sum + Box.exactRat a * Box.pi / Box.exactRat 6

def pivotReal (c : List ℕ) (a i : ℕ) : Box :=
  Box.exactRat ((-1)^i) * (f.pivotArg c a i).cos

def pivotImag (c : List ℕ) (a i : ℕ) : Box :=
  Box.exactRat ((-1)^i) * (f.pivotArg c a i).sin

def pivotE (x y b : Box) :=
  Box.min (Box.exactRat (1/2)) (-x / Box.exactRat 2 + y.abs*b / Box.exactRat 6 +
    (Box.max x 0)*b.square / Box.exactRat 24)

def pivotTerm (c : List ℕ) (j a i : ℕ) : BForm d k :=
  let x := f.pivotReal c a i
  let y := f.pivotImag c a i
  let v := f.pivotRow c j i
  BForm.const x - BForm.scale y (BForm.lin v) +
    BForm.scale (pivotE x y (f.pivotRadius c j i)) (BForm.sq v)

/-- Closure majorant about a specified corner or the mean of all corners. -/
def pivotForm (c : List ℕ) (j a : ℕ) : BForm d k :=
  BForm.total (fun i : Fin c.length => f.pivotTerm c j a i.val)

def pivotVec (c : List ℕ) (a i : ℕ) : ℂ :=
  (-1:ℂ)^i * ray ((f.t (c.take i).sum).x + a*π/6)

theorem pivotVec_re (c : List ℕ) (a i : ℕ) :
    (f.pivotReal c a i).x = (f.pivotVec c a i).re := by
  rw [pivotVec,show (-1:ℂ)^i = ((-1:ℝ)^i:ℝ) by norm_cast]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  simp [pivotReal,pivotArg,ray_re]

theorem pivotVec_im (c : List ℕ) (a i : ℕ) :
    (f.pivotImag c a i).x = (f.pivotVec c a i).im := by
  rw [pivotVec,show (-1:ℂ)^i = ((-1:ℝ)^i:ℝ) by norm_cast]
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  simp [pivotImag,pivotArg,ray_im]

theorem pivotVec_eq (hc : List.ofFn p.c = c) (a i : ℕ) (hi : i ≤ p.h) :
    f.pivotVec c a i = p.v (fun t => (f.t t).x) (a*π/6) i := by
  rw [pivotVec,← p.J_eq_take_of_word hc i hi]
  rfl

theorem pivotE_eq (c : List ℕ) (a i : ℕ) (b : Box) :
    (pivotE (f.pivotReal c a i) (f.pivotImag c a i) b).x =
      E (f.pivotVec c a i) b.x := by
  simp [pivotE,E,f.pivotVec_re,f.pivotVec_im]

theorem pivotTerm_val (hc : List.ofFn p.c = c) (hf : f.Fits p.t n) (j a : ℕ)
    (hj : j ≤ c.length) (u : Fin k → ℝ) (i : ℕ) (hi : i ≤ p.h) :
    let v := p.v (fun t => (f.t t).x) (a*π/6) i
    let y := f.delta p i - f.pivotDelta p c j
    Form.val (f.shift p.t) u (f.pivotTerm c j a i).real =
      v.re - v.im * y + E v (f.pivotRadius c j i).x * y^2 := by
  simp only [pivotTerm,BForm.real_add,BForm.real_sub,BForm.real_const,BForm.real_scale,
    BForm.real_lin,BForm.real_sq,Form.val_add,Form.val_sub,Form.val_scale,Form.val_const,
    Form.val_lin,Form.val_sq,f.pivotRow_eq p hc hf j hj i hi]
  rw [f.pivotE_eq,f.pivotVec_re,f.pivotVec_im,f.pivotVec_eq p hc a i hi]

theorem pivot_nonneg (hc : List.ofFn p.c = c) (hf : f.Fits p.t n) (j a : ℕ)
    (hj : j ≤ c.length) (u : Fin k → ℝ) :
    0 ≤ Form.val (f.shift p.t) u (f.pivotForm c j a).real := by
  rw [pivotForm,BForm.real_total,Form.val_total,Fin.sum_univ_eq_sum_range
    (fun i => Form.val (f.shift p.t) u (f.pivotTerm c j a i).real),p.word_length hc]
  have hh := p.pivot_bound (fun t => (f.t t).x) (a*π/6) (f.pivotDelta p c j)
    (fun i => (f.pivotRadius c j i).x) (f.pivotRadius_bound p hc j hj)
  exact hh.trans_eq (sum_congr rfl fun i hi =>
    (f.pivotTerm_val p hc hf j a hj u i (mem_range.mp hi).le).symm)

theorem pivotTerm_c (c : List ℕ) (j a i : ℕ) :
    (f.pivotTerm c j a i).real.c = (f.pivotVec c a i).re := by
  simp only [pivotTerm,BForm.real_add,BForm.real_sub,BForm.real_const,BForm.real_scale,
    BForm.real_lin,BForm.real_sq]
  change (f.pivotReal c a i).x - (f.pivotImag c a i).x * 0 + _ * 0 = _
  rw [mul_zero,mul_zero,sub_zero,add_zero,f.pivotVec_re]

theorem pivot_zero (s : Seed w c) (ht : ∀ i ≤ n, (f.t i).x = s.t i) (hsum : c.sum = n)
    (j a : ℕ) : (f.pivotForm c j a).real.c = 0 := by
  have hv (i : ℕ) : f.pivotVec c a i =
      (-1:ℂ)^i * ray (s.t (c.take i).sum) * ray (a*π/6) := by
    have hi : (c.take i).sum ≤ n := by
      have he := congrArg List.sum (List.take_append_drop i c)
      rw [List.sum_append,hsum] at he
      omega
    rw [pivotVec,ht _ hi,ray_add,mul_assoc]
  rw [pivotForm,BForm.real_total]
  change ∑ i : Fin c.length, (f.pivotTerm c j a i.val).real.c = 0
  simp_rw [f.pivotTerm_c,hv]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ((-1:ℂ)^i * ray (s.t (c.take i).sum) * ray (a*π/6)).re),
    ← Complex.re_sum,← sum_mul,s.closure,zero_mul,Complex.zero_re]

end Frame

end Erdos1045.Sine
