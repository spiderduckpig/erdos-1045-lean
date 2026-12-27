module

public import Diameter.SmallSixCert

@[expose] public section

namespace Erdos1045.Small.Price

open Bi

def axis (lo hi : ℤ) : Bi := C lo + C hi * X
def axisD : Bi := C 100000 * (C 1 + X)

/-- The internal cut at the exact extremal squared distance is encoded by -1. -/
def cutNum (i : ℤ) : Bi := if i = -1 then C 100000*T else C i
def cutY (lo hi : ℤ) : Bi := cutNum lo + cutNum hi * Y
def cutD : Bi := C 100000 * (C 1 + Y)

def allY (r : Row) (lo : ℤ) : List ℤ → Bool
  | [] => wingTest r (cutY lo 100001) cutD
  | i :: is => wingTest r (cutY lo i) cutD && allY r i is

def lowRow (lo hi A H K E : ℤ) : Row :=
  let p := axis lo hi
  let q := axisD
  let z := C A*q-C H*p
  let j := C 2000000000000
  let q2 := sqB q
  let p2 := sqB p
  ⟨j*(C 4*q2-p2)*p2, j*p2*q2, C 3*sqB z*q2, j*p*q*q2,
    C 2000000*z*q*q2, j*sqB q2, K,E⟩

def highRow (lo hi : ℤ) : Row :=
  let p := axis lo hi
  let q := axisD
  let z := T*q-p
  ⟨(C 4*q-z)*z, z*q, C 6*T*sqB q + C 2*p*q + C 10*sqB p,
    C 0,C 0,sqB q,0,0⟩

noncomputable section

def mark (i : ℤ) : ℝ := if i = -1 then t else (i:ℝ)/100000

theorem mark_val (a b : ℝ) (i : ℤ) :
    value a b (cutNum i) = mark i * 100000 := by
  by_cases h : i = -1 <;> simp [cutNum,mark,h]
  ring

theorem segment {z lo hi : ℝ} (hl : lo ≤ z) (hh : z < hi) :
    ∃ w : ℝ, 0 ≤ w ∧ lo + hi*w = z*(1+w) := by
  have hp := sub_pos.mpr hh
  refine ⟨(z-lo)/(hi-z),div_nonneg (sub_nonneg.mpr hl) hp.le,?_⟩
  have he := div_mul_cancel₀ (z-lo) hp.ne'
  linarith only [he]

theorem axis_exists {z : ℝ} {lo hi : ℤ}
    (hl : (lo:ℝ)/100000 ≤ z) (hh : z < (hi:ℝ)/100000) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ b : ℝ, value a b (axis lo hi) = z * value a b axisD := by
  obtain ⟨a,ha,he⟩ := segment hl hh
  refine ⟨a,ha,fun b => ?_⟩
  simp only [axis,axisD,val_add,val_mul,val_const,val_X]
  push_cast
  linarith only [he]

theorem axis_pos {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : 0 < value a b axisD := by
  simp only [axisD,val_mul,val_const,val_add,val_X]
  push_cast
  positivity

variable {r : Row} {a x m R s l : ℝ}

theorem Values.segmentY (h : Values r a x m R s l) (ha : 0 ≤ a)
    {u : ℝ} {lo hi : ℤ} (hl : mark lo ≤ u) (hh : u < mark hi)
    (ht : wingTest r (cutY lo hi) cutD = true) : Gate x R (1-k r*e r) u := by
  obtain ⟨b,hb,he⟩ := segment hl hh
  apply h.wing ha hb _ _ ht
  · simp only [cutD,val_mul,val_add,val_Y,val_const]
    push_cast
    positivity
  · simp only [cutY,cutD,val_add,val_mul,val_Y,val_const,mark_val]
    push_cast
    linarith only [he]

theorem Values.grid (h : Values r a x m R s l) (ha : 0 ≤ a)
    {u : ℝ} (hu : u ≤ 1) {lo : ℤ} (hl : mark lo ≤ u)
    {cuts : List ℤ} (ht : allY r lo cuts = true) : Gate x R (1-k r*e r) u := by
  induction cuts generalizing lo with
  | nil =>
    exact h.segmentY ha hl (lt_of_le_of_lt hu (by norm_num [mark] : 1 < mark 100001)) ht
  | cons i is ih =>
    rw [allY,Bool.and_eq_true] at ht
    rcases lt_or_ge u (mark i) with hh | hh
    · exact h.segmentY ha hl hh ht.1
    · exact ih hh ht.2

theorem of_row (hm : 0 < m) (hm' : m ≤ t) (hx : x = 4*m-m^2)
    (hs : s ≤ Real.sqrt m) (ha : 0 ≤ a) (h : Values r a x m R s l)
    (hk : 0 ≤ k r) (hk' : k r ≤ 3) (he : 0 ≤ e r) (he' : k r*e r ≤ 1)
    (ht : totalTest r = true) {cuts : List ℤ} (hw : allY r 0 cuts = true) :
    ∃ k f B, HubCost x m k f B := by
  refine ⟨_,_,_,(h.total ha ht).cost_bound hm hm' hx hs hk hk' he he' ?_⟩
  intro u hu hu'
  exact h.grid ha hu' (by simpa [mark] using hu : mark 0 ≤ u) hw

theorem low_values {lo hi A H K E : ℤ} {p : ℝ} (ha : 0 ≤ a)
    (heq : ∀ b, value a b (axis lo hi) = p * value a b axisD) :
    Values (lowRow lo hi A H K E) a (4*p^2-(p^2)^2) (p^2)
      (3/2 * (((A:ℝ) - H*p)/1000000)^2) p (((A:ℝ) - H*p)/1000000) := by
  constructor
  all_goals
    intro b
    simp only [lowRow,val_mul,val_sub,val_sqB,val_const,heq]
    push_cast
  all_goals first | (have := axis_pos ha b; positivity) | ring

theorem high_values {lo hi : ℤ} {p : ℝ} (ha : 0 ≤ a)
    (heq : ∀ b, value a b (axis lo hi) = p * value a b axisD) :
    Values (highRow lo hi) a (4*(t-p)-(t-p)^2) (t-p)
      (6*t+2*p+10*p^2) 0 0 := by
  constructor
  all_goals
    intro b
    simp only [highRow,val_mul,val_add,val_sub,val_sqB,val_const,val_T,heq]
    push_cast
  all_goals first | (have := axis_pos ha b; positivity) | ring

def At (m : ℝ) : Prop := ∃ k f B, HubCost (4*m-m^2) m k f B

theorem low_band (lo hi A H K E : ℤ) (cuts : List ℤ)
    (hK : 0 ≤ K) (hK' : K ≤ 3000) (hE : 0 ≤ E) (hE' : K*E ≤ 1000000)
    (ht : totalTest (lowRow lo hi A H K E) = true)
    (hw : allY (lowRow lo hi A H K E) 0 cuts = true)
    {m : ℝ} (hm : 0 < m) (hm' : m ≤ t) (hl : (lo:ℝ)/100000 ≤ Real.sqrt m)
    (hh : Real.sqrt m < (hi:ℝ)/100000) : At m := by
  obtain ⟨a,ha,heq⟩ := axis_exists hl hh
  have h := low_values (A:=A) (H:=H) (K:=K) (E:=E) ha heq
  rw [Real.sq_sqrt hm.le] at h
  refine of_row hm hm' rfl le_rfl ha h ?_ ?_ ?_ ?_ ht hw
  · change 0 ≤ (K:ℝ)/1000
    positivity
  · change (K:ℝ)/1000 ≤ 3
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 1000)).mpr (by norm_num; exact_mod_cast hK')
  · change 0 ≤ (E:ℝ)/1000
    positivity
  · change (K:ℝ)/1000 * ((E:ℝ)/1000) ≤ 1
    have : (K:ℝ)*E ≤ 1000000 := by exact_mod_cast hE'
    linarith

theorem high_band (lo hi : ℤ) (cuts : List ℤ)
    (ht : totalTest (highRow lo hi) = true)
    (hw : allY (highRow lo hi) 0 cuts = true)
    {m : ℝ} (hm : 0 < m) (hm' : m ≤ t) (hl : (lo:ℝ)/100000 ≤ t-m)
    (hh : t-m < (hi:ℝ)/100000) : At m := by
  obtain ⟨a,ha,heq⟩ := axis_exists hl hh
  have h := high_values ha heq
  rw [sub_sub_cancel] at h
  refine of_row hm hm' rfl (Real.sqrt_nonneg _) ha h ?_ ?_ ?_ ?_ ht hw <;>
    norm_num [k,e,highRow]

end
end Erdos1045.Small.Price
