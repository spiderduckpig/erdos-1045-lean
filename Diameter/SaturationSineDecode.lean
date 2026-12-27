module

public import Diameter.SaturationSineKeys
import Diameter.BuildAfterStationaryKKT

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real

theorem eval_flatMap {α β : Type*} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun i => ((g i).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

namespace Chart.Path

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {d : Chart z} {l : List ℕ}
  (p : d.Path l.length) (hp : ∀ k (hk : k < l.length), p.l k = l[k])
  {A : Finset ℕ} {r s : ℕ × ℕ} {j : ℕ}

include hp

theorem angle_sound (hA : A ⊆ p.missing) (hj : j ∈ p.missing)
    (hr : r ∈ parts A 0 j) (hs : s ∈ parts A j l.length) :
    (arcPiece n l A j r s).angle d.keyS = p.H A j r s := by
  obtain ⟨hj₀,hjm⟩ := (p.mem_missing.mp hj).1
  have hb := (mem_parts.mp hr).2.2.1
  have he := (mem_parts.mp hs).1
  have hf := (mem_parts.mp hs).2.2.1
  have hse := (mem_parts.mp hs).2.1.le.trans hf
  have hm : ((if r.2 < s.1 then [(arcKey n l r.2 s.1, 2)] else [] :
      List (List ℕ × ℕ)).map fun t => (t.2 : ℝ) * d.keyS t.1).sum = 2 * d.S (p.U r.2 s.1) := by
    split
    · simp [p.key_U hp r.2 hse]
    next h =>
      have hv : r.2 = s.1 := le_antisymm (hb.trans he) (le_of_not_gt h)
      simp [hv,U,S]
  have hh : (((earlier A r.1 s.2).map fun k => (gapKey n l k, (2 : ℕ))).map
      fun t => (t.2 : ℝ) * d.keyS t.1).sum =
      2 * ∑ i ∈ A with r.1 < i ∧ i < s.2, d.S (p.gap i) := by
    rw [List.map_map,earlier_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := (p.mem_missing.mp (hA (mem_filter.mp hi).1)).1
    simp only [Function.comp_apply,Nat.cast_ofNat,p.key_gap hp h₁ h₂]
  simp only [ArcPiece.angle,arcPiece,List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_one,one_mul,add_zero,hm,hh,
    p.key_U hp r.1 (hb.trans hjm.le),p.key_U hp s.1 hf,p.key_gap hp hj₀ hjm,H,X]
  ring

theorem value_sound (hA : A ⊆ p.missing) (hj : j ∈ p.missing)
    (hr : r ∈ parts A 0 j) (hs : s ∈ parts A j l.length) :
    (arcPiece n l A j r s).value d.keyS (arcKey n l 0 l.length) = p.term A j r s := by
  obtain ⟨hj₀,hjm⟩ := (p.mem_missing.mp hj).1
  rw [ArcPiece.value,p.angle_sound hp hA hj hr hs,p.key_U hp 0 le_rfl]
  simp only [arcPiece,p.key_U hp r.1 ((mem_parts.mp hr).2.2.1.trans hjm.le),
    p.key_U hp s.1 (mem_parts.mp hs).2.2.1,p.key_gap hp hj₀ hjm,term,X]

theorem piecesAt_sound (hA : A ⊆ p.missing) (hj : j ∈ p.missing) :
    ((piecesAt n l A j).map fun x => x.value d.keyS (arcKey n l 0 l.length)).sum =
      p.changeLoss A j := by
  rw [piecesAt,eval_flatMap,partList_sum,changeLoss]
  refine sum_congr rfl fun r hr => ?_
  rw [List.map_map,partList_sum]
  exact sum_congr rfl fun s hs => p.value_sound hp hA hj hr hs

theorem piecesFrom_sound (order : List ℕ) (hA : A ⊆ p.missing)
    (hc : ∀ j ∈ order, j ∈ p.missing) :
    ((piecesFrom n l A order).map fun x => x.value d.keyS (arcKey n l 0 l.length)).sum =
      p.totalLoss A order := by
  induction order generalizing A with
  | nil => simp [piecesFrom,totalLoss]
  | cons j js ih =>
    have hj := hc j List.mem_cons_self
    rw [piecesFrom,List.map_append,List.sum_append,p.piecesAt_sound hp hA hj,totalLoss]
    rw [ih (insert_subset hj hA) (fun i hi => hc i (List.mem_cons_of_mem j hi))]

theorem pieces_sound {order : List ℕ} (h : GapOrder l order = true) :
    p.T order = ((Pieces n l order).map fun x => x.value d.keyS (arcKey n l 0 l.length)).sum := by
  have hc := (p.order_sound hp h).2
  exact (p.piecesFrom_sound hp order (empty_subset _) (fun i hi => by
    rwa [← hc,List.mem_toFinset])).symm

end Chart.Path

end Erdos1045.Sine
