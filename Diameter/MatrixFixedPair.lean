module

public import Diameter.MatrixFixed
import Diameter.BuildAfterSecantComparison

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

open Enclosure

abbrev FTable (ι : Type*) := ι → ι → Ball

def cube : ℕ := scale * scale * scale

noncomputable def degreeThree : ℝ := (scale : ℝ) * scale * scale

theorem degreeThree_eq : degreeThree = (cube : ℝ) := by simp [degreeThree, cube]

variable {ι κ : Type*} {n : ℕ}

def Valid (F : FTable ι) (A : Mat ι) : Prop := ∀ i j, Holds (F i j) degreeThree (A i j)

def tableSum (s : Finset κ) (F : κ → FTable ι) : FTable ι :=
  fun i j => sum s (fun k => F k i j)

theorem valid_sum {s : Finset κ} {F : κ → FTable ι} {A : κ → Mat ι}
    (h : ∀ k ∈ s, Valid (F k) (A k)) : Valid (tableSum s F) (∑ k ∈ s, A k) := by
  intro i j
  rw [Finset.sum_apply, Finset.sum_apply]
  exact holds_sum fun k hk => h k hk i j

theorem Valid.add {F G : FTable ι} {A B : Mat ι} (hF : Valid F A) (hG : Valid G B) :
    Valid (F + G) (A + B) := fun i j => (hF i j).add (hG i j)

theorem Valid.sub {F G : FTable ι} {A B : Mat ι} (hF : Valid F A) (hG : Valid G B) :
    Valid (F - G) (A - B) := fun i j => (hF i j).sub (hG i j)

def select {α : Type*} (b c : Bool) (r q t : α) : α :=
  if b then (if c then t else q) else (if c then q else r)

def delta (i j p : Fin n) : Ball :=
  (if p = i then one else 0) - (if p = j then one else 0)

noncomputable def sign (i j p : Fin n) : ℝ :=
  (if p = i then 1 else 0) - (if p = j then 1 else 0)

theorem delta_holds (i j p : Fin n) : Holds (delta i j p) scale (sign i j p) := by
  apply Holds.sub
  · split <;> first | exact one_holds | exact zero _
  · split <;> first | exact one_holds | exact zero _

theorem pair_apply (i j : Fin n) (r q t : ℝ) (p a : Fin n) (b c : Bool) :
    pair i j r q t (p,b) (a,c) =
      sign i j p * sign i j a * select b c r q t := by
  cases b <;> cases c <;>
    simp [pair, block, square, outer, diff, axis, sign, select] <;> ring

/-- The incidence product is evaluated first, so disjoint pairs need no
interval division or coefficient calculation. -/
def pairFixed (i j : Fin n) (r q t : QI) : FTable (Coord n) :=
  fun p a => delta i j p.1 * delta i j a.1 * quantize (select p.2 a.2 r q t)

theorem valid_pair (i j : Fin n) {r q t : QI} {R Q T : ℝ}
    (hr : r.Holds R) (hq : q.Holds Q) (ht : t.Holds T) :
    Valid (pairFixed i j r q t) (pair i j R Q T) := by
  rintro ⟨p,b⟩ ⟨a,c⟩
  rw [pair_apply]
  have h : (select b c r q t).Holds (select b c R Q T) := by
    cases b <;> cases c <;> first | exact hr | exact hq | exact ht
  exact ((delta_holds i j p).mul (delta_holds i j a)).mul (quantize_holds h)

def logFixed (B : PairData n ι) (i j : Fin n) : FTable (Coord n) :=
  let a := (B.inv i j).re
  let b := (B.inv i j).im
  pairFixed i j (-B.L i j * a * a + B.K i j * b * b)
    ((B.L i j + B.K i j) * a * b) (B.K i j * a * a - B.L i j * b * b)

def edgeFixed (B : PairData n ι) (e : ι → Fin n × Fin n) (a : ι) : FTable (Coord n) :=
  pairFixed (e a).1 (e a).2 ((B.lam a).scale (1/4)) (QI.point 0) ((B.lam a).scale (1/4))

variable {B : PairData n ι} {z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ} {lam : ι → ℝ}

theorem valid_log (h : B.Holds z L K lam) {i j : Fin n} (hij : j < i) :
    Valid (logFixed B i j) (logBlock z L K i j) := by
  obtain ⟨ha, hb⟩ := h.inv hij
  have hl := h.L_mem i j hij
  have hk := h.K_mem i j hij
  exact valid_pair i j (((hl.neg.mul ha).mul ha).add ((hk.mul hb).mul hb))
    (((hl.add hk).mul ha).mul hb) (((hk.mul ha).mul ha).sub ((hl.mul hb).mul hb))

theorem valid_edge (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) (a : ι) :
    Valid (edgeFixed B e a) (contactBlock e lam a) :=
  valid_pair _ _ (holds_quarter (h.lam_mem a)) point_zero (holds_quarter (h.lam_mem a))

variable [Fintype ι]

def homFixed (B : PairData n ι) (e : ι → Fin n × Fin n) : FTable (Coord n) :=
  tableSum Finset.univ (fun i => tableSum (Finset.Iio i) (logFixed B i)) -
    tableSum Finset.univ (edgeFixed B e)

theorem valid_hom (h : B.Holds z L K lam) (e : ι → Fin n × Fin n) :
    Valid (homFixed B e) (homMatrix z L K e lam) := by
  apply Valid.sub
  · exact valid_sum fun i _ => valid_sum fun j hj => valid_log h (Finset.mem_Iio.mp hj)
  · exact valid_sum fun a _ => valid_edge h e a

end Erdos1045.SecantMatrix.Fixed
