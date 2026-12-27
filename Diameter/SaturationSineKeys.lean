module

public import Diameter.SaturationSinePieces
public import Diameter.SaturationSineSkip

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Fin.NatCast

theorem mem_partList {A : Finset ℕ} {a b : ℕ} {r : ℕ × ℕ} :
    r ∈ partList A a b ↔ r ∈ parts A a b := by
  obtain ⟨i,j⟩ := r
  simp only [partList,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => by
    obtain ⟨_,h₁,h₂,_⟩ := mem_parts.mp h
    exact List.mem_product.mpr ⟨List.mem_range.mpr (h₁.trans_le h₂),
      List.mem_range.mpr (Nat.lt_succ_of_le h₂)⟩

theorem partList_sum (A : Finset ℕ) (a b : ℕ) (f : ℕ × ℕ → ℝ) :
    ((partList A a b).map f).sum = ∑ r ∈ parts A a b, f r := by
  have hn : (partList A a b).Nodup :=
    ((List.nodup_range).product (List.nodup_range)).filter _
  have he : (partList A a b).toFinset = parts A a b := by
    ext r
    rw [List.mem_toFinset,mem_partList]
  rw [← List.sum_toFinset _ hn,he]

theorem earlier_sum (A : Finset ℕ) (a b : ℕ) (f : ℕ → ℝ) :
    ((earlier A a b).map f).sum = ∑ i ∈ A with a < i ∧ i < b, f i := by
  have hn : (earlier A a b).Nodup := List.nodup_range.filter _
  have he : (earlier A a b).toFinset = A.filter fun i => a < i ∧ i < b := by
    ext k
    simp only [earlier,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,mem_filter]
    tauto
  rw [← List.sum_toFinset _ hn,he]

theorem slotKey_toFinset (n : ℕ) [NeZero n] (K : Finset ℕ) :
    (slotKey n K).toFinset = K.image (· % n) := by
  ext i
  simp only [slotKey,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
  apply and_iff_right_of_imp
  intro h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z)

def keyS (K : List ℕ) : ℝ := d.S K.toFinset

theorem q_mod (k : ℕ) : d.q (k%n) = d.q k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · rw [Nat.mod_eq_of_lt hk]
    have hn := NeZero.ne n
    have he := d.q_period (k-n)
    rw [Nat.sub_add_cancel (le_of_not_gt hk)] at he
    rw [Nat.mod_eq_sub_mod (le_of_not_gt hk),ih (k-n) (by omega),he]

theorem keyS_slotKey {K : Finset ℕ} {a : ℕ} (hk : K ⊆ Ico a (a+n)) :
    d.keyS (slotKey n K) = d.S K := by
  have hin : Set.InjOn (fun k => k%n) (↑K : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hk hx)
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp (hk hy)
    have hv : (x : Fin n) = (y : Fin n) := Fin.ext (by rw [Fin.val_natCast,Fin.val_natCast]; exact he)
    have hu : ((x-a : ℕ) : Fin n) = ((y-a : ℕ) : Fin n) := by
      apply add_left_cancel (a := (a : Fin n))
      rw [← Nat.cast_add,← Nat.cast_add,Nat.add_sub_of_le h₁,Nat.add_sub_of_le h₃,hv]
    have hf := congrArg Fin.val hu
    rw [Fin.val_cast_of_lt (by omega : x-a<n),Fin.val_cast_of_lt (by omega : y-a<n)] at hf
    omega
  rw [keyS,slotKey_toFinset,S,S,sum_image hin]
  simp_rw [d.q_mod]

namespace Path

variable {d} {l : List ℕ} (p : d.Path l.length) (hp : ∀ k (hk : k < l.length), p.l k = l[k])
  {a b i : ℕ}

include hp

theorem l_eq_slot (hi : i < l.length) : p.l i = slot l i := (hp i hi).trans (slot_eq hi).symm

theorem key_U (a : ℕ) (hb : b ≤ l.length) : d.keyS (arcKey n l a b) = d.S (p.U a b) := by
  have he : (Ico a b).image (slot l) = p.U a b :=
    image_congr fun _ hi => (p.l_eq_slot hp ((mem_Ico.mp hi).2.trans_le hb)).symm
  rw [arcKey,he,d.keyS_slotKey (p.subset a hb)]

theorem key_gap (hi : 0 < i) (hl : i < l.length) :
    d.keyS (gapKey n l i) = d.S (p.gap i) := by
  have he : p.gap i ⊆ Ico (p.l 0) (p.l 0+n) := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    have hh := p.mono (Nat.zero_le _) (by omega : i-1 < l.length)
    exact mem_Ico.mpr ⟨by omega, hb.trans (p.span _ hl)⟩
  rw [gapKey,← p.l_eq_slot hp hl,← p.l_eq_slot hp (by omega : i-1 < l.length)]
  exact d.keyS_slotKey he

theorem missing_eq : missingCuts l = p.missing := by
  ext i
  rw [missingCuts,mem_filter,mem_Ioo,p.mem_missing]
  by_cases h : 0 < i ∧ i < l.length
  · rw [p.l_eq_slot hp h.2,p.l_eq_slot hp (by omega : i-1 < l.length)]
  · simp [h]

theorem order_sound {order : List ℕ} (h : GapOrder l order = true) :
    order.Nodup ∧ order.toFinset = p.missing := by
  rw [← p.missing_eq hp]
  exact of_decide_eq_true h

end Path

end Chart

end Erdos1045.Sine
