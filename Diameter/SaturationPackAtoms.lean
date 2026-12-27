module

public import Diameter.SaturationPackCode

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Radix.Code

open SecantMatrix SecantMatrix.Fixed Finset

variable {d k : ℕ}

def scalar (b : Box) : Code :=
  ⟨Triple.box b,1,(Triple.box b).size,b.ok⟩

theorem represents_scalar (b : Box) : (scalar b).Represents
    (channel b.x (fun _ : Fin d => 0) (fun _ _ => 0) (fun _ : Fin k => 0)) := by
  intro h
  have hb := Triple.valid_box (b:=b) h
  refine ⟨channel (Triple.box b) (fun _ => 0) (fun _ _ => 0) (fun _ => 0),?_,?_⟩
  · change pack (channel (Triple.box b) (fun _ : Fin d => ⟨0,0,0⟩)
      (fun _ _ => ⟨0,0,0⟩) (fun _ : Fin k => ⟨0,0,0⟩)) = Triple.box b
    simp [pack,map_channel,write_channel]
  intro i
  rcases i with i | i | ⟨i,j⟩ | i
  · simpa only [scalar,channel,pow_one] using And.intro hb (le_refl (Triple.box b).size)
  all_goals exact ⟨Triple.valid_zero _,hb.size_nonneg⟩

def res (d : ℕ) (j : Fin k) : Code :=
  let t := base ^ (1+(d+(d*d+j.val)))
  ⟨⟨t,0,t⟩,0,1,true⟩

theorem represents_res (j : Fin k) : (res d j).Represents
    (channel (0 : ℝ) (fun _ => 0) (fun _ _ => 0) (fun i => if i = j then 1 else 0)) (d:=d) := by
  intro _
  let u : Triple := ⟨1,0,1⟩
  refine ⟨channel 0 (fun _ => 0) (fun _ _ => 0) (fun i => if i = j then u else 0),?_,?_⟩
  · change pack (channel (⟨0,0,0⟩ : Triple) (fun _ : Fin d => ⟨0,0,0⟩)
      (fun _ _ => ⟨0,0,0⟩) (fun i : Fin k => if i = j then u else ⟨0,0,0⟩)) = _
    simp [pack,map_channel,write_channel,u,res,apply_ite,ite_mul]
  intro i
  rcases i with i | i | ⟨i,j⟩ | i
  · exact ⟨Triple.valid_zero _,show (0:ℤ) ≤ 1 by decide⟩
  · exact ⟨Triple.valid_zero _,show (0:ℤ) ≤ 1 by decide⟩
  · exact ⟨Triple.valid_zero _,show (0:ℤ) ≤ 1 by decide⟩
  simp only [channel,res,pow_zero]
  split
  · exact ⟨⟨by simp [u,Holds],show |(1:ℤ)| ≤ 1 by decide⟩,show (1:ℤ)+0 ≤ 1 by decide⟩
  · exact ⟨Triple.valid_zero _,show (0:ℤ) ≤ 1 by decide⟩

def vsum (v : Fin d → Box) (w : ℕ → ℤ) (g : Triple → ℤ) : ℤ :=
  sumZ (fun i => if hi : i < d then g (Triple.box (v ⟨i,hi⟩)) * w i else 0) d

theorem vsum_eq (v : Fin d → Box) (w : ℕ → ℤ) (g : Triple → ℤ) :
    vsum v w g = ∑ i, g (Triple.box (v i)) * w i.val := by
  rw [vsum,sumZ_eq]
  simp only [dite_eq_left (Fin.isLt _), Fin.eta]

def vpack (v : Fin d → Box) (w : ℕ → ℤ) : Triple :=
  ⟨vsum v w Triple.c,vsum v w Triple.r,vsum v w Triple.m⟩

def vsize (v : Fin d → Box) := vsum v (fun _ => 1) Triple.size

theorem vsize_le {v : Fin d → Box} (h : ∀ i, (v i).ok = true) (i : Fin d) :
    (Triple.box (v i)).size ≤ vsize v := by
  simp only [vsize,vsum_eq,mul_one]
  exact single_le_sum (fun j _ => (Triple.valid_box (h j)).size_nonneg) (mem_univ i)

theorem vsize_nonneg {v : Fin d → Box} (h : ∀ i, (v i).ok = true) : 0 ≤ vsize v := by
  simp only [vsize,vsum_eq,mul_one]
  exact sum_nonneg fun j _ => (Triple.valid_box (h j)).size_nonneg

def lin (v : Fin d → Box) : Code :=
  ⟨vpack v (fun i => base^(1+i)),1,vsize v,decide (∀ i, (v i).ok = true)⟩

theorem represents_lin (v : Fin d → Box) : (lin v).Represents
    (channel (0:ℝ) (fun i => (v i).x) (fun _ _ => 0) (fun _ : Fin k => 0)) := by
  intro h
  have hb : ∀ i, (v i).ok = true := of_decide_eq_true h
  refine ⟨channel 0 (fun i => Triple.box (v i)) (fun _ _ => 0) (fun _ => 0),?_,?_⟩
  · change pack (channel (⟨0,0,0⟩ : Triple) (fun i => Triple.box (v i))
      (fun _ _ => ⟨0,0,0⟩) (fun _ : Fin k => ⟨0,0,0⟩)) = _
    simp [pack,map_channel,write_channel,lin,vpack,vsum_eq]
  intro i
  rcases i with i | i | ⟨i,j⟩ | i
  · exact ⟨Triple.valid_zero _,vsize_nonneg hb⟩
  · simp only [lin,channel,pow_one]
    exact ⟨Triple.valid_box (hb i),vsize_le hb i⟩
  all_goals exact ⟨Triple.valid_zero _,vsize_nonneg hb⟩

theorem outer (a b : Fin d → ℤ) :
    (∑ i, ∑ j, a i * b j * base ^ (1+(d+(j.val+d*i.val)))) =
      (∑ i, a i * base^(1+(d+d*i.val))) * (∑ j, b j * base^j.val) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show 1+(d+(j.val+d*i.val)) = 1+(d+d*i.val)+j.val by omega,pow_add]
  ring

def sq (v : Fin d → Box) : Code :=
  ⟨vpack v (fun i => base^(1+(d+d*i))) * vpack v (fun j => base^j),
    2,vsize v * vsize v,decide (∀ i, (v i).ok = true)⟩

theorem represents_sq (v : Fin d → Box) : (sq v).Represents
    (channel (0:ℝ) (fun _ => 0) (fun i j => (v i).x * (v j).x) (fun _ : Fin k => 0)) := by
  intro h
  have hb : ∀ i, (v i).ok = true := of_decide_eq_true h
  have hv := vsize_nonneg hb
  refine ⟨channel 0 (fun _ => 0) (fun i j => Triple.box (v i) * Triple.box (v j))
    (fun _ => 0),?_,?_⟩
  · change pack (channel (⟨0,0,0⟩ : Triple) (fun _ => ⟨0,0,0⟩)
      (fun i j => Triple.box (v i) * Triple.box (v j)) (fun _ : Fin k => ⟨0,0,0⟩)) = _
    have hc (a b : Triple) : (a*b).c = a.c*b.c := rfl
    have hr (a b : Triple) : (a*b).r = a.m*b.r + a.r*b.m + a.r*b.r := rfl
    have hm (a b : Triple) : (a*b).m = a.m*b.m := rfl
    refine Triple.ext' ?_ ?_ ?_ <;>
      simp only [pack,map_channel,write_channel,sq,vpack,vsum_eq,hc,hr,hm,
        zero_mul,sum_const_zero,zero_add,add_zero,add_mul,sum_add_distrib,outer]
  intro i
  rcases i with i | i | ⟨i,j⟩ | i
  · exact ⟨Triple.valid_zero _,mul_nonneg hv hv⟩
  · exact ⟨Triple.valid_zero _,mul_nonneg hv hv⟩
  · simp only [sq,channel,pow_two,Triple.size_mul]
    exact ⟨(Triple.valid_box (hb i)).mul (Triple.valid_box (hb j)),
      mul_le_mul (vsize_le hb i) (vsize_le hb j) (Triple.valid_box (hb j)).size_nonneg hv⟩
  exact ⟨Triple.valid_zero _,mul_nonneg hv hv⟩

end Erdos1045.Sine.Radix.Code
