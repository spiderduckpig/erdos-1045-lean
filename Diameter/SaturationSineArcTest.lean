module

public import Diameter.SmallScore
public import Diameter.GraphPrefix
public import Diameter.SaturationSinePath
import Diameter.BuildAfterSaturationSineSkip

@[expose] public section

namespace Erdos1045.Sine

/-- Default value is used only outside the slot list. -/
def slot (l : List ℕ) (k : ℕ) : ℕ := l[k]?.getD 0

theorem slot_eq {l : List ℕ} {k : ℕ} (hk : k < l.length) : slot l k = l[k] := by
  simp [slot,hk]

/-- Test a boundary successor in gap labels by searching for the
containing block and applying its within-block or end-of-block rule. -/
def arcStep (c : List ℕ) (a b : ℕ) : Bool :=
  (List.range c.length).any fun j =>
    let k := a % c.sum
    let high := (c.take (j+1)).sum
    decide ((c.take j).sum ≤ k ∧ k < high ∧
      b % c.sum = if k+1 < high then k+1 else (c.take ((j+2) % c.length)).sum)

def arcEnds (c : List ℕ) (i j : ℕ) (l : List ℕ) : Bool :=
  decide (slot l 0 % c.sum = i) && arcStep c (slot l (l.length-1)) j

def arcSteps (c l : List ℕ) : Bool :=
    ((List.range l.length).all fun k =>
      decide (slot l k < slot l 0 + c.sum) &&
        (if k+1 < l.length then
          decide (slot l k < slot l (k+1)) && arcStep c (slot l k) (slot l (k+1))
         else true))

/-- Check lifted gap labels in boundary order for the unordered pair i,j.
Both ends use slot labels, and the lift may cross the antipode. -/
def Arc (c : List ℕ) (i j : ℕ) (l : List ℕ) : Bool :=
  decide (0 < l.length ∧ l.length < c.sum) &&
    arcSteps c l &&
    (arcEnds c i j l || arcEnds c j i l)

theorem Arc_length {c l : List ℕ} {i j : ℕ} (h : Arc c i j l = true) :
    0 < l.length ∧ l.length < c.sum := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1

noncomputable section

namespace Chart

open Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ} (d : Chart z)

theorem index_mod (k : ℕ) : d.index (k%n) = d.index k := by
  have he : ((k%n : ℕ) : Fin n) = k := by apply Fin.ext; simp [Fin.val_natCast]
  rw [index,index,he]

theorem arcStep_sound (hc : List.ofFn d.c = c) {a b : ℕ} (h : arcStep c a b = true) :
    d.index a + 1 = d.index b := by
  simp only [arcStep,List.any_eq_true,List.mem_range,decide_eq_true_eq,
    d.word_sum hc,d.word_length hc] at h
  obtain ⟨j,hj,hl,hu,he⟩ := h
  rw [← d.J_eq_take_of_word hc j hj.le] at hl
  rw [← d.J_eq_take_of_word hc (j+1) hj] at hu he
  rw [← d.J_eq_take_of_word hc _ (Nat.mod_lt (j+2) (show 0 < d.h by omega)).le] at he
  rw [← d.index_mod a,← d.index_mod b,he]
  have hn := d.next j (a%n) hj hl hu
  split <;> split at hn <;> first | exact hn | contradiction

theorem path_of_steps (hc : List.ofFn d.c = c) {l : List ℕ} (ha : arcSteps c l = true) :
    ∃ p : d.Path l.length, p.l = slot l := by
  simp only [arcSteps,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    d.word_sum hc] at ha
  have hstep (k : ℕ) (hk : k+1 < l.length) :
      slot l k < slot l (k+1) ∧ arcStep c (slot l k) (slot l (k+1)) = true := by
    simpa only [ite_eq_left hk,Bool.and_eq_true,decide_eq_true_eq] using
      (ha k (by omega)).2
  have hs : ∀ {x y : ℕ}, x < y → y < l.length → slot l x < slot l y := by
    intro x y hxy hy
    induction y with
    | zero => omega
    | succ y ih =>
      rcases (Nat.le_of_lt_succ hxy).eq_or_lt with h'|h'
      · subst x; exact (hstep y hy).1
      · exact (ih h' (by omega)).trans (hstep y hy).1
  exact ⟨⟨slot l,hs,fun k hk => (ha k hk).1,fun k hk =>
    d.arcStep_sound hc (hstep k hk).2⟩,rfl⟩

theorem path_of_arc (hc : List.ofFn d.c = c) {i j : ℕ} {l : List ℕ} (h : Arc c i j l = true) :
    ∃ p : d.Path l.length, p.l = slot l :=
  d.path_of_steps hc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem ends_sound (hc : List.ofFn d.c = c) (i j : Fin n) {l : List ℕ}
    (hm : 0 < l.length) (p : d.Path l.length) (hp : p.l = slot l)
    (he : arcEnds c i.val j.val l = true) :
    d.slotsFn i = d.point (p.B 0) ∧ d.slotsFn j = d.point (p.B l.length) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
  have h₀ := of_decide_eq_true ha
  rw [d.word_sum hc] at h₀
  have hlast := d.arcStep_sound hc hb
  rw [← hp,p.label _ (by omega : l.length-1 < l.length)] at hlast
  have hB : p.B (l.length-1) + 1 = p.B l.length := by
    rw [Path.B,Path.B,add_assoc,← Nat.cast_succ,show (l.length-1).succ = l.length by omega]
  rw [hB] at hlast
  constructor
  · rw [Path.B,Nat.cast_zero,add_zero,hp,← d.index_mod (slot l 0),h₀,d.point_index,slotsFn]
  · rw [hlast,d.point_index,slotsFn]

theorem arc_sound (hc : List.ofFn d.c = c) (i j : Fin n) (l : List ℕ)
    (h : Arc c i.val j.val l = true) :
    ∃ p : d.Path l.length, (∀ k (hk : k < l.length), p.l k = l[k]) ∧
      ‖d.slotsFn i - d.slotsFn j‖ = ‖d.point (p.B l.length) - d.point (p.B 0)‖ := by
  obtain ⟨p,hp⟩ := d.path_of_arc hc h
  refine ⟨p,fun k hk => by rw [hp,slot_eq hk],?_⟩
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with he|he
  · obtain ⟨h₁,h₂⟩ := d.ends_sound hc i j (Arc_length h).1 p hp he
    rw [h₁,h₂,norm_sub_rev]
  · obtain ⟨h₁,h₂⟩ := d.ends_sound hc j i (Arc_length h).1 p hp he
    rw [h₁,h₂]

end Chart

end

end Erdos1045.Sine
