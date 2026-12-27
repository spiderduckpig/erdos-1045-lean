module

public import Diameter.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterMatrixRoot58

@[expose] public section

namespace Erdos1045.Small.Pack

open Finset

/-- Check that each signed digit of a polynomial at an integer radix
is nonnegative, under the separate strict half-radix coefficient bound. -/
def bits (b : ℤ) (n : ℤ) : ℕ → Bool
  | 0 => true
  | d+1 => decide (2*(n % b) < b) && bits b (n / b) d

theorem bit_step {b n c k : ℤ} (hb : 0 < b) (hc : 2*|c| < b)
    (hn : n = c + b*k) (he : 2*(n%b) < b) :
    0 ≤ c ∧ n/b = k := by
  have hn' : n % b = c % b := by rw [hn,Int.add_mul_emod_self_left]
  have h1 : 0 ≤ c := by
    by_contra h
    have hc' : 0 ≤ c+b := by linarith [neg_le_abs c]
    have he' : (c+b) % b = c+b := Int.emod_eq_of_lt hc' (by linarith)
    rw [Int.add_emod_right] at he'
    linarith [neg_le_abs c]
  have h2 : n % b = c := hn'.trans (Int.emod_eq_of_lt h1 (by linarith [le_abs_self c]))
  refine ⟨h1,mul_left_cancel₀ hb.ne' ?_⟩
  linarith [Int.emod_add_mul_ediv n b]

theorem bits_nonneg {b : ℤ} (hb : 0 < b) {d : ℕ} (f : ℕ → ℤ)
    (hf : ∀ i < d, 2*|f i| < b)
    (hc : bits b (∑ i ∈ range d, f i*b^i) d = true) :
    ∀ i < d, 0 ≤ f i := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    let q := ∑ i ∈ range d, f (i+1)*b^i
    have hsum : (∑ i ∈ range (d+1), f i*b^i) = f 0 + b*q := by
      rw [sum_range_succ']
      simp only [pow_zero, mul_one, q, Finset.mul_sum, pow_succ]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [bits, Bool.and_eq_true] at hc
    have hs := bit_step hb (hf 0 (by omega)) hsum (of_decide_eq_true hc.1)
    have hq : bits b q d = true := hs.2 ▸ hc.2
    intro i hi
    cases i with
    | zero => exact hs.1
    | succ i =>
      exact ih (fun j => f (j+1)) (fun j hj => hf _ (by omega)) hq i (by omega)

def radix : ℤ := 2 ^ 1536
def stride : ℕ := 48

structure Code where
  xdeg : ℕ
  ydeg : ℕ
  bound : ℤ
  num : ℤ

namespace Code

def const (c : ℤ) : Code := ⟨0, 0, |c|, c⟩
def X : Code := ⟨1, 0, 1, radix⟩
def Y : Code := ⟨0, 1, 1, radix ^ stride⟩

instance : Add Code := ⟨fun p q =>
  ⟨max p.xdeg q.xdeg, max p.ydeg q.ydeg, p.bound + q.bound, p.num + q.num⟩⟩
instance : Neg Code := ⟨fun p => ⟨p.xdeg,p.ydeg,p.bound,-p.num⟩⟩
instance : Sub Code := ⟨fun p q => p + -q⟩
instance : Mul Code := ⟨fun p q =>
  ⟨p.xdeg+q.xdeg,p.ydeg+q.ydeg,p.bound*q.bound,p.num*q.num⟩⟩

def good (p : Code) : Bool :=
  decide (p.xdeg < stride) && decide (2*p.bound < radix) &&
    bits radix p.num (p.xdeg + stride*p.ydeg + 1)

/-- A finite monomial expansion with bounded total coefficient mass. -/
def Rep (x y : ℝ) (p : Code) (z : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (i j : ι → ℕ) (c : ι → ℤ),
    (∀ a, i a ≤ p.xdeg) ∧ (∀ a, j a ≤ p.ydeg) ∧
    (∑ a, |c a|) ≤ p.bound ∧
    (∑ a, c a * radix ^ (i a + stride * j a)) = p.num ∧
    (∑ a, (c a:ℝ) * x ^ i a * y ^ j a) = z

variable {x y a b : ℝ} {p q : Code}

theorem rep_const (x y : ℝ) (c : ℤ) : Rep x y (const c) c := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ => c,?_⟩
  simp [const]

theorem rep_X (x y : ℝ) : Rep x y X x := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 1,?_⟩
  simp [X]

theorem rep_Y (x y : ℝ) : Rep x y Y y := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun _ => 1,?_⟩
  simp [Y]

theorem Rep.add (hp : Rep x y p a) (hq : Rep x y q b) : Rep x y (p+q) (a+b) := by
  obtain ⟨I,hI,i,j,c,hi,hj,hc,hr,he⟩ := hp
  obtain ⟨K,hK,u,v,d,hu,hv,hd,hs,hf⟩ := hq
  let _ : Fintype I := hI
  let _ : Fintype K := hK
  refine ⟨I ⊕ K, inferInstance, Sum.elim i u, Sum.elim j v, Sum.elim c d,?_,?_,?_,?_,?_⟩
  · rintro (r|r)
    · exact le_max_of_le_left (hi r)
    · exact le_max_of_le_right (hu r)
  · rintro (r|r)
    · exact le_max_of_le_left (hj r)
    · exact le_max_of_le_right (hv r)
  · rw [Fintype.sum_sum_type]
    exact add_le_add hc hd
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) hr hs
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) he hf

theorem Rep.neg (hp : Rep x y p a) : Rep x y (-p) (-a) := by
  obtain ⟨I,hI,i,j,c,hi,hj,hc,hr,he⟩ := hp
  let _ : Fintype I := hI
  refine ⟨I,hI,i,j,fun r => -c r,hi,hj,?_,?_,?_⟩
  · simp only [abs_neg]
    exact hc
  · simp only [neg_mul, Finset.sum_neg_distrib, hr]
    rfl
  · simp only [Int.cast_neg,neg_mul,Finset.sum_neg_distrib,he]

theorem Rep.mul (hp : Rep x y p a) (hq : Rep x y q b) : Rep x y (p*q) (a*b) := by
  obtain ⟨I,hI,i,j,c,hi,hj,hc,hr,he⟩ := hp
  obtain ⟨K,hK,u,v,d,hu,hv,hd,hs,hf⟩ := hq
  let _ : Fintype I := hI
  let _ : Fintype K := hK
  refine ⟨I × K,inferInstance,fun r => i r.1+u r.2,fun r => j r.1+v r.2,
    fun r => c r.1*d r.2,fun r => Nat.add_le_add (hi _) (hu _),
    fun r => Nat.add_le_add (hj _) (hv _),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul hc hd (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hc)
  · change _ = p.num*q.num
    rw [Fintype.sum_prod_type, ← hr, ← hs, Finset.sum_mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [show i r+u s+stride*(j r+v s) = (i r+stride*j r)+(u s+stride*v s) by ring,pow_add]
    ring
  · rw [Fintype.sum_prod_type, ← he, ← hf, Finset.sum_mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [Int.cast_mul,pow_add,pow_add]
    ring

theorem Rep.nonneg (h : Rep x y p a) (hp : p.good = true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ a := by
  obtain ⟨I,hI,i,j,c,hi,hj,hc,hr,he⟩ := h
  let _ : Fintype I := hI
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hp
  let d := p.xdeg + stride*p.ydeg + 1
  let e := fun r => i r + stride*j r
  let f := fun k => ∑ r, if e r = k then c r else 0
  have hd : ∀ r, e r < d := by
    intro r
    exact Nat.lt_succ_of_le (Nat.add_le_add (hi r) (Nat.mul_le_mul_left _ (hj r)))
  have hf : ∀ k < d, 2*|f k| < radix := by
    intro k _
    have hle : |f k| ≤ ∑ r, |c r| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      split <;> simp
    linarith only [hle,hc,hp.1.2]
  have hn : (∑ k ∈ range d, f k*radix^k) = p.num := by
    unfold f
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm,← hr]
    refine sum_congr rfl fun r _ => ?_
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq, mem_range, ite_eq_left (hd r)]
    rfl
  have hf0 := bits_nonneg (show 0 < radix by unfold radix; positivity) f hf
    (by rw [hn]; exact hp.2)
  let w := fun k : ℕ => x^(k%stride) * y^(k/stride)
  have hva : ∑ k ∈ range d, (f k:ℝ)*w k = a := by
    unfold f
    simp only [Int.cast_sum,Finset.sum_mul]
    rw [Finset.sum_comm,← he]
    refine sum_congr rfl fun r _ => ?_
    have hil := (hi r).trans_lt hp.1.1
    have hm : e r % stride = i r := by unfold e stride at *; omega
    have hq : e r / stride = j r := by unfold e stride at *; omega
    simp [apply_ite (Int.cast : ℤ → ℝ),ite_mul,hd,w,hm,hq,mul_assoc]
  rw [← hva]
  refine sum_nonneg fun k hk => mul_nonneg ?_ (by unfold w; positivity)
  exact_mod_cast hf0 k (mem_range.mp hk)

end Code
end Erdos1045.Small.Pack
