module

public import Diameter.SmallBoxMatrix
public import Diameter.SaturationSineKeys
public import Diameter.GraphPrefix

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set Finset

theorem list_sum {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → β) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  conv_lhs => rw [← L.ofFn_get,List.map_ofFn,List.sum_ofFn]
  rfl

structure Key where
  slots : List ℕ
  single : Bool
  fixed : Bool

/-- Reference angles and free angular coordinates. -/
structure Frame (d k : ℕ) where
  t : ℕ → Box
  free : Fin d → ℕ
  coord : ℕ → Option (Fin d)
  keys : Fin k → Key

namespace Frame

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} (f : Frame d k) (p : Chart z)

def shift (t : ℕ → ℝ) (j : Fin d) := t (f.free j)-(f.t (f.free j)).x

def row (i : ℕ) (j : Fin d) : Box := if f.coord i = some j then 1 else 0

def q (i : ℕ) := f.t (i+1)-f.t i

def v (i : ℕ) (j : Fin d) := f.row (i+1) j - f.row i j

def scalar (K : List ℕ) : Box :=
  (Box.sum fun i : Fin K.length => f.q (K.get i)) / Box.exactRat 2

def basis (K : List ℕ) (j : Fin d) : Box :=
  (Box.sum fun i : Fin K.length => f.v (K.get i) j) / Box.exactRat 2

def angle (i : Fin k) : BSpan d :=
  let a := f.keys i
  ⟨f.scalar a.slots, Box.pi / Box.exactRat (if a.single then 6 else 3),
   f.basis a.slots,a.fixed⟩

def Fits (t : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i, i ≤ n → t i = (f.t i).x + dot (fun j => (f.row i j).x) (f.shift t)

theorem fits_of {t : ℕ → ℝ} {n : ℕ}
    (h : ∀ i, i ≤ n → match f.coord i with
      | none => t i = (f.t i).x
      | some j => f.free j = i) :
    f.Fits t n := by
  intro i hi
  have hm := h i hi
  cases hc : f.coord i with
  | none =>
    rw [hc] at hm
    simpa [dot,row,hc] using hm
  | some j =>
    rw [hc] at hm
    change f.free j = i at hm
    have he (l : Fin d) : (f.row i l).x = if l = j then 1 else 0 := by
      by_cases hlj : l=j <;> simp [row,hc,hlj,Ne.symm]
    simp only [dot,he,ite_mul,one_mul,zero_mul,sum_ite_eq',Finset.mem_univ,ite_true,shift,hm]
    ring

theorem q_eq (h : f.Fits p.t n) {i : ℕ} (hi : i < n) :
    p.q i = (f.q i).x + dot (fun j => (f.v i j).x) (f.shift p.t) := by
  rw [Chart.q,h (i+1) hi,h i hi.le]
  simp only [q,v,dot,Box.sub_x,sub_mul,sum_sub_distrib]
  ring

theorem key_eq (h : f.Fits p.t n) {K : List ℕ} (hK : K.Nodup) (hb : ∀ i ∈ K, i < n) :
    p.keyS K = (f.scalar K).x + dot (fun j => (f.basis K j).x) (f.shift p.t) := by
  rw [Chart.keyS,Chart.S,List.sum_toFinset p.q hK,list_sum]
  have he (i : Fin K.length) := f.q_eq p h (hb _ (K.get_mem i))
  simp only [scalar,basis,Box.div_x,Box.rat_x,Rat.cast_ofNat,Box.sum_x,he,
    sum_add_distrib,dot,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset (Fin K.length)))]
  ring

theorem angle_eq (h : f.Fits p.t n) (i : Fin k) (hK : (f.keys i).slots.Nodup)
    (hb : ∀ j ∈ (f.keys i).slots, j < n) :
    (BSpan.tab f.angle i).atX (f.shift p.t) = p.keyS (f.keys i).slots :=
  (f.key_eq p h hK hb).symm

def smallKey (i : Fin k) := Box.lt 0 (f.angle i).a &&
  Box.lt (f.angle i).a (Box.pi / Box.exactRat 2) &&
  (!(f.keys i).fixed || decide (∀ j, Box.le 0 ((f.angle i).v j) = true ∧
    Box.le ((f.angle i).v j) 0 = true))

theorem smallKey_sound (i : Fin k) (h : f.smallKey i = true)
    (x : Fin d → ℝ) (hz : 0 < (BSpan.tab f.angle i).atX x)
    (hb : (BSpan.tab f.angle i).atX x ≤ (if (f.keys i).single then π/6 else π/3)) :
    (BSpan.tab f.angle i).Valid x := by
  simp only [smallKey,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at h
  have h₁ := Box.lt_sound h.1.1
  have h₂ := Box.lt_sound h.1.2
  simp only [Box.div_x,Box.rat_x,Rat.cast_ofNat,Box.pi_x] at h₂
  have hp : (BSpan.tab f.angle i).b = if (f.keys i).single then π/6 else π/3 := by
    cases hs : (f.keys i).single <;> simp [BSpan.tab,BSpan.real,angle,hs]
  have hq : (BSpan.tab f.angle i).b ∈ Ioo 0 (π/2) := by
    rw [hp]
    split <;> constructor <;> linarith [pi_pos]
  rw [← hp] at hb
  refine ⟨⟨h₁,h₂⟩,⟨hz,hb.trans_lt hq.2⟩,hq,hb,?_⟩
  intro hf
  change (f.keys i).fixed = true at hf
  have hh := h.2.resolve_left (by simp [hf])
  have he (j : Fin d) : (BSpan.tab f.angle i).v j = 0 :=
    le_antisymm (Box.le_sound (hh j).2) (Box.le_sound (hh j).1)
  simp [Span.atX,dot,he]

end Frame

end Erdos1045.Sine
