module

public import Diameter.SaturationPackScalar
import Diameter.BuildAfterStationaryChunks

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Radix

open SecantMatrix.Fixed Finset

variable {d k n : ℕ}

theorem Triple.ext' {a b : Triple} (hc : a.c = b.c) (hr : a.r = b.r) (hm : a.m = b.m) :
    a = b := by cases a; cases b; simp_all

def pack (v : Cell d k → Triple) : Triple :=
  ⟨write (fun i => (v i).c),write (fun i => (v i).r),write (fun i => (v i).m)⟩

theorem pack_add (a b : Cell d k → Triple) :
    pack (fun i => a i + b i) = pack a + pack b :=
  Triple.ext' (write_add (fun i => (a i).c) (fun i => (b i).c))
    (write_add (fun i => (a i).r) (fun i => (b i).r))
    (write_add (fun i => (a i).m) (fun i => (b i).m))

theorem pack_sub (a b : Cell d k → Triple) :
    pack (fun i => a i - b i) = pack a - pack b :=
  Triple.ext' (write_sub (fun i => (a i).c) (fun i => (b i).c))
    (write_add (fun i => (a i).r) (fun i => (b i).r))
    (write_add (fun i => (a i).m) (fun i => (b i).m))

theorem pack_shift (a : Cell d k → Triple) (l : ℕ) :
    pack (fun i => (a i).shift l) = (pack a).shift l :=
  Triple.ext' (write_scale ((scale:ℤ)^l) (fun i => (a i).c))
    (write_scale ((scale:ℤ)^l) (fun i => (a i).r))
    (write_scale ((scale:ℤ)^l) (fun i => (a i).m))

theorem pack_mul (t : Triple) (a : Cell d k → Triple) :
    pack (fun i => t * a i) = t * pack a := by
  refine Triple.ext' (write_scale t.c (fun i => (a i).c)) ?_
    (write_scale t.m (fun i => (a i).m))
  change write (fun i => t.m*(a i).r + t.r*(a i).m + t.r*(a i).r) =
    t.m*write (fun i => (a i).r) + t.r*write (fun i => (a i).m) +
      t.r*write (fun i => (a i).r)
  rw [write_add,write_add,write_scale,write_scale,write_scale]

/-- Degree refers to the common denominator `scale ^ deg`. The bound on
every component is checked before extracting digits from the aggregate. -/
structure Code where
  data : Triple
  deg : ℕ
  cap : ℤ
  ok : Bool

namespace Code

def Represents (p : Code) (x : Cell d k → ℝ) : Prop :=
  p.ok = true → ∃ f : Cell d k → Triple, pack f = p.data ∧
    ∀ i, (f i).Valid ((scale:ℝ)^p.deg) (x i) ∧ (f i).size ≤ p.cap

instance : Zero Code := ⟨⟨0,0,0,true⟩⟩

def align (p : Code) (n : ℕ) : Code :=
  ⟨p.data.shift (n-p.deg),n,(scale:ℤ)^(n-p.deg)*p.cap,p.ok⟩

def join (u v : Code) (sub : Bool) : Code :=
  let n := max u.deg v.deg
  let a := u.align n
  let b := v.align n
  ⟨if sub then a.data - b.data else a.data + b.data,n,a.cap + b.cap,u.ok && v.ok⟩

instance : Add Code := ⟨fun a b => join a b false⟩
instance : Sub Code := ⟨fun a b => join a b true⟩

def times (w : Box) (a : Code) : Code :=
  let t := Triple.box w
  ⟨t*a.data,a.deg+1,t.size*a.cap,w.ok && a.ok⟩

variable {p q : Code} {x y : Cell d k → ℝ}

theorem represents_zero : (0 : Code).Represents (fun _ : Cell d k => 0) := by
  intro _
  refine ⟨fun _ => 0,?_,fun _ => ⟨Triple.valid_zero _,le_rfl⟩⟩
  change pack (fun _ : Cell d k => ⟨0,0,0⟩) = ⟨0,0,0⟩
  simp [pack,write]

theorem Represents.align (h : p.Represents x) (hn : p.deg ≤ n) : (p.align n).Represents x := by
  intro hp
  obtain ⟨a,ha,hb⟩ := h hp
  refine ⟨fun i => (a i).shift (n-p.deg),?_,fun i => ⟨(hb i).1.shift hn,?_⟩⟩
  · rw [pack_shift,ha]
    rfl
  rw [Triple.shift_size]
  exact mul_le_mul_of_nonneg_left (hb i).2 (by positivity)

theorem Represents.add (h : p.Represents x) (h' : q.Represents y) :
    (p+q).Represents (fun i => x i + y i) := by
  intro hp
  obtain ⟨hp,hq⟩ := (Bool.and_eq_true p.ok q.ok).mp hp
  obtain ⟨a,ha,hb⟩ := h.align (le_max_left _ q.deg) hp
  obtain ⟨b,hc,hd⟩ := h'.align (le_max_right p.deg _) hq
  refine ⟨fun i => a i + b i,?_,fun i => ⟨(hb i).1.add (hd i).1,?_⟩⟩
  · rw [pack_add,ha,hc]
    rfl
  rw [Triple.size_add]
  exact add_le_add (hb i).2 (hd i).2

theorem Represents.sub (h : p.Represents x) (h' : q.Represents y) :
    (p-q).Represents (fun i => x i - y i) := by
  intro hp
  obtain ⟨hp,hq⟩ := (Bool.and_eq_true p.ok q.ok).mp hp
  obtain ⟨a,ha,hb⟩ := h.align (le_max_left _ q.deg) hp
  obtain ⟨b,hc,hd⟩ := h'.align (le_max_right p.deg _) hq
  refine ⟨fun i => a i - b i,?_,fun i => ⟨(hb i).1.sub (hd i).1,?_⟩⟩
  · rw [pack_sub,ha,hc]
    rfl
  rw [Triple.size_sub]
  exact add_le_add (hb i).2 (hd i).2

theorem Represents.times (h : p.Represents x) (w : Box) :
    (p.times w).Represents (fun i => w.x * x i) := by
  intro hp
  obtain ⟨hw,ha⟩ := (Bool.and_eq_true w.ok p.ok).mp hp
  obtain ⟨a,he,hb⟩ := h ha
  have ht := Triple.valid_box hw
  refine ⟨fun i => Triple.box w * a i,?_,fun i => ⟨?_,?_⟩⟩
  · rw [pack_mul,he]
    rfl
  · change (Triple.box w * a i).Valid ((scale:ℝ)^(p.deg+1)) _
    rw [pow_succ']
    exact ht.mul (hb i).1
  · rw [Triple.size_mul]
    exact mul_le_mul_of_nonneg_left (hb i).2 ht.size_nonneg

def sum (f : ℕ → Code) : ℕ → Code
  | 0 => 0
  | n+1 => sum f n + f n

theorem represents_sum (f : ℕ → Code) (v : ℕ → Cell d k → ℝ)
    (h : ∀ i < n, (f i).Represents (v i)) :
    (sum f n).Represents (fun j => ∑ i ∈ range n, v i j) := by
  induction n with
  | zero => simpa only [sum,sum_range_zero] using (represents_zero (d:=d) (k:=k))
  | succ n ih =>
    simp only [sum,sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

def total (f : Fin n → Code) := sum (fun i => if hi : i < n then f ⟨i,hi⟩ else 0) n

theorem represents_total (f : Fin n → Code) (v : Fin n → Cell d k → ℝ)
    (h : ∀ i, (f i).Represents (v i)) :
    (total f).Represents (fun j => ∑ i, v i j) := by
  have hh := represents_sum (n:=n) (fun i => if hi : i < n then f ⟨i,hi⟩ else 0)
    (fun i => if hi : i < n then v ⟨i,hi⟩ else 0)
    (fun i hi => by simp only [dite_eq_left hi]; exact h _)
  simpa only [← Fin.sum_univ_eq_sum_range,dite_eq_left (Fin.isLt _),total] using hh

end Code

end Erdos1045.Sine.Radix
