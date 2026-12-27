module

public import Diameter.SaturationSineKeys

@[expose] public section

namespace Erdos1045.Sine

open Finset Real

def wordBlock (c : List ℕ) (j : ℕ) : Finset ℕ :=
  Ico (c.take j).sum (c.take (j+1)).sum

def keyBlock (c K : List ℕ) (fixed : Bool) : Bool :=
  (List.range c.length).any fun j =>
    decide (K.toFinset ⊆ wordBlock c j ∧
      (fixed = true → c.length = 3 ∧ K.toFinset = wordBlock c j))

/-- Try a cyclic start for the sorted key K. -/
def liftKey (n : ℕ) (K : List ℕ) (a : ℕ) : List ℕ :=
  ((List.range n).map (a + ·)).filter fun i => decide (i % n ∈ K)

def keyArc (c K : List ℕ) : Bool :=
  K.any fun a =>
    let l := liftKey c.sum K a
    arcSteps c l && decide (arcKey c.sum l 0 l.length = K)

/-- Validate the cap claimed for a key. For a fixed term, the key must
be a full block on a triangular core. -/
def legal (c K : List ℕ) (isSingle fixed : Bool) : Bool :=
  decide (K.Nodup ∧ K ≠ []) && K.all (fun k => decide (k < c.sum)) &&
    (keyBlock c K fixed || (!isSingle && !fixed && keyArc c K))

noncomputable section

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ} (d : Chart z)

theorem wordBlock_eq (hc : List.ofFn d.c = c) (j : ℕ) (hj : j < d.h) :
    wordBlock c j = Ico (d.J j) (d.J (j+1)) := by
  rw [wordBlock,d.J_eq_take_of_word hc j hj.le,d.J_eq_take_of_word hc _ hj]

theorem keyBlock_sound (hc : List.ofFn d.c = c) {K : List ℕ} {fixed : Bool}
    (h : keyBlock c K fixed = true) :
    d.keyS K ≤ π/6 ∧ (fixed = true → d.keyS K = π/6) := by
  simp only [keyBlock,List.any_eq_true,List.mem_range,decide_eq_true_eq,d.word_length hc] at h
  obtain ⟨j,hj,hsub,hfixed⟩ := h
  rw [d.wordBlock_eq hc j hj] at hsub hfixed
  constructor
  · apply (d.S_mono hsub).trans
    rw [S]
    linarith [d.block_sum_le j hj]
  · intro hf
    obtain ⟨hh,he⟩ := hfixed hf
    rw [keyS,he,S,d.block_sum_three hh j hj]
    ring

theorem keyArc_sound (hc : List.ofFn d.c = c) {K : List ℕ} (h : keyArc c K = true) :
    d.keyS K ≤ π/3 := by
  simp only [keyArc,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,_,hs,he⟩ := h
  obtain ⟨p,hp⟩ := d.path_of_steps hc hs
  have hl : ∀ k (hk : k < (liftKey c.sum K a).length), p.l k = (liftKey c.sum K a)[k] := by
    intro k hk
    rw [hp,slot_eq hk]
  have ht := p.key_U hl 0 le_rfl
  have hu : ∀ l, arcKey c.sum l 0 l.length = arcKey n l 0 l.length := by
    intro l
    rw [d.word_sum hc]
  rw [hu] at he
  rw [he] at ht
  rw [ht]
  exact p.S_le (Nat.zero_le _) le_rfl

theorem legal_sound (hc : List.ofFn d.c = c) (K : List ℕ) (isSingle fixed : Bool)
    (h : legal c K isSingle fixed = true) :
    K.Nodup ∧ K ≠ [] ∧ (∀ k ∈ K, k < n) ∧ 0 < d.keyS K ∧
    d.keyS K ≤ (if isSingle then π/6 else π/3) ∧ (fixed = true → d.keyS K = π/6) := by
  simp only [legal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    d.word_sum hc,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hn,hne⟩,hbound⟩,hcap⟩ := h
  have hpos : 0 < d.keyS K := by
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hne
    exact d.S_pos ⟨k,List.mem_toFinset.mpr hk⟩
  refine ⟨hn,hne,hbound,hpos,?_⟩
  rcases hcap with h₁|⟨⟨h₁,h₂⟩,h₃⟩
  · obtain ⟨hb,hf⟩ := d.keyBlock_sound hc h₁
    refine ⟨?_,hf⟩
    split
    · exact hb
    · linarith [pi_pos]
  · rw [h₁,h₂]
    simp only [Bool.false_eq_true,ite_false,false_implies,and_true]
    exact d.keyArc_sound hc h₃

end Chart

end

end Erdos1045.Sine
