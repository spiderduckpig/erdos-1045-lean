module

public import Diameter.GraphSmooth
public import Diameter.SmallFrameCap

/-!
# Enclosures for the smooth comparison
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.SmoothBox

open Finset Real

variable {d k : ℕ}

def E (c : List ℕ) (i j : ℕ) (r : ℚ) (l : ℕ) : ℚ :=
  (Coeff.slot c i l : ℚ) - (Coeff.slot c j l : ℚ) + r * (Coeff.prefix c c.length l : ℚ)

theorem E_cast (c : List ℕ) (i j : ℕ) (r : ℚ) (l : ℕ) :
    (E c i j r l : ℝ) = Smooth.E c i j r l := by
  simp [E,Smooth.E]

def sumRange (n : ℕ) (f : ℕ → Box) : Box := Box.sum fun i : Fin n => f i.val

theorem sumRange_x (n : ℕ) (f : ℕ → Box) :
    (sumRange n f).x = ∑ i ∈ range n, (f i).x :=
  Fin.sum_univ_eq_sum_range (fun i => (f i).x) n

def totalRange (n : ℕ) (f : ℕ → BForm d k) : BForm d k :=
  BForm.total fun i : Fin n => f i.val

theorem totalRange_val (x : Fin d → ℝ) (u : Fin k → ℝ) (n : ℕ) (f : ℕ → BForm d k) :
    Form.val x u (totalRange n f).real = ∑ i ∈ range n, Form.val x u (f i).real := by
  rw [totalRange,BForm.real_total,Form.val_total]
  exact Fin.sum_univ_eq_sum_range (fun i => Form.val x u (f i).real) n

def prodCos (q : ℚ) (a : Box) : Box :=
  if q = 0 then 0 else Box.exactRat q * a.cos

theorem prodCos_x (q : ℚ) (a : Box) : (prodCos q a).x = (q:ℝ) * cos a.x := by
  by_cases h : q = 0 <;> simp [prodCos,h]

def dist (n : ℕ) (e : ℕ → ℚ) (t : ℕ → Box) : Box :=
  sumRange n (fun j => Box.exactRat (e j ^ 2)) +
    Box.exactRat 2 * sumRange n fun l => sumRange l fun j => prodCos (e j * e l) (t l - t j)

theorem dist_x (n : ℕ) (e : ℕ → ℚ) (t : ℕ → Box) :
    (dist n e t).x = Smooth.dist n (fun j => (e j : ℝ)) (fun j => (t j).x) := by
  simp [dist,Smooth.dist,sumRange_x,prodCos_x]

def near (a b : Box) : Bool := !(Box.lt (Box.exactRat (1/10^6)) (b-a).abs)

def curve (upper : Bool) (a b : Box) : Box :=
  if near a b then
    -(if upper then a.max b else a.min b).cos / Box.exactRat 2
  else (b.cos - a.cos + (b-a) * a.sin) / (b-a).square

theorem curve_x (upper : Bool) (a b : Box) :
    (curve upper a b).x = Smooth.curve upper a.x b.x (near a b) := by
  by_cases h : near a b = true
  · cases upper <;> simp [curve,Smooth.curve,h]
  have hb : Box.lt (Box.exactRat (1/10^6)) (b-a).abs = true := by
    simpa [near] using h
  have ha := Box.lt_sound hb
  have he : b.x ≠ a.x := by
    intro he
    rw [Box.abs_x,Box.sub_x,he,sub_self,abs_zero,Box.rat_x] at ha
    norm_num at ha
  simp [curve,Smooth.curve,h,he]

def endpoint (c : List ℕ) (j l : ℕ) (q : ℚ) : Box :=
  let m := if 0 ≤ q then Smooth.hi c j l else Smooth.lo c j l
  Box.exactRat m * Box.pi / Box.exactRat 3

def term (c : List ℕ) (j l : ℕ) (q : ℚ) (a D : Box) (v : Fin d → Box) : BForm d k :=
  if q = 0 then 0 else
    BForm.scale (Box.exactRat q / D)
      (BForm.scale (-a.sin) (BForm.lin v) +
       BForm.scale (curve (decide (0 ≤ q)) a (endpoint c j l q)) (BForm.sq v))

theorem term_real (c : List ℕ) (j l : ℕ) (q : ℚ) (a D : Box) (v : Fin d → Box)
    (hD : 0 < D.x) :
    (term c j l q a D v : BForm d k).real =
      Smooth.term c j l ((q:ℝ)/D.x) a.x (fun i => (v i).x) (near a (endpoint c j l q)) := by
  by_cases hq : q = 0
  · subst q
    rw [term,ite_eq_left rfl,BForm.real_zero,Smooth.term,Rat.cast_zero,zero_div]
    change Form.mk 0 (fun _ => 0) (fun _ _ => 0) (fun _ => 0) = _
    simp only [Form.scale,zero_mul]
  rw [term,ite_eq_right hq,BForm.real_scale,BForm.real_add,BForm.real_scale,
    BForm.real_scale,BForm.real_lin,BForm.real_sq,Box.div_x,Box.rat_x,Box.neg_x,Box.sin_x,
    curve_x,Smooth.term]
  by_cases hp : 0 ≤ q
  · have he : 0 ≤ (q:ℝ) / D.x := div_nonneg (by exact_mod_cast hp) hD.le
    simp [Smooth.factor,he,hp,endpoint]
  have hn : ¬ 0 ≤ (q:ℝ) / D.x :=
    not_le.mpr (div_neg_of_neg_of_pos (by exact_mod_cast (lt_of_not_ge hp)) hD)
  simp [Smooth.factor,hn,hp,endpoint]

end Erdos1045.Sine.SmoothBox
