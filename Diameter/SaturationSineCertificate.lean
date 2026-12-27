module

public import Diameter.SaturationSineDecode
public import Diameter.SaturationSineCap

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real

/-- The total relative loss obtained from the finite list of terms. -/
def arcLoss (n : ℕ) (l order : List ℕ) (S : List ℕ → ℝ) : ℝ :=
  ((Pieces n l order).map fun x => x.value S (arcKey n l 0 l.length)).sum

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {d : Chart z} {c l order : List ℕ}

namespace Path

variable (p : d.Path l.length) (hp : ∀ k (hk : k < l.length), p.l k = l[k])

include hp

theorem piece_origin {x : ArcPiece} (h : GapOrder l order = true) (hx : x ∈ Pieces n l order) :
    ∃ A j r s, A ⊆ p.missing ∧ j ∈ p.missing ∧ j ∉ A ∧
      r ∈ parts A 0 j ∧ s ∈ parts A j l.length ∧ x = arcPiece n l A j r s := by
  have aux (A : Finset ℕ) (js : List ℕ) (hA : A ⊆ p.missing)
      (hn : js.Nodup) (hc : ∀ j ∈ js, j ∈ p.missing ∧ j ∉ A)
      (he : x ∈ piecesFrom n l A js) :
      ∃ A j r s, A ⊆ p.missing ∧ j ∈ p.missing ∧ j ∉ A ∧
        r ∈ parts A 0 j ∧ s ∈ parts A j l.length ∧ x = arcPiece n l A j r s := by
    induction js generalizing A with
    | nil => simp [piecesFrom] at he
    | cons j js ih =>
      obtain ⟨hj,hnew⟩ := hc j List.mem_cons_self
      obtain ⟨hj',hn'⟩ := List.nodup_cons.mp hn
      rw [piecesFrom,List.mem_append] at he
      rcases he with he|he
      · obtain ⟨r,hr,hh⟩ := List.mem_flatMap.mp he
        obtain ⟨s,hs,hs'⟩ := List.mem_map.mp hh
        exact ⟨A,j,r,s,hA,hj,hnew,mem_partList.mp hr,mem_partList.mp hs,hs'.symm⟩
      · refine ih _ (insert_subset hj hA) hn' ?_ he
        intro k hk
        obtain ⟨h₁,h₂⟩ := hc k (List.mem_cons_of_mem j hk)
        exact ⟨h₁,fun e => (mem_insert.mp e).elim (fun h => hj' (h ▸ hk)) h₂⟩
  obtain ⟨hn,hc⟩ := p.order_sound hp h
  exact aux ∅ order (empty_subset _) hn
    (fun i hi => ⟨by rwa [← hc,List.mem_toFinset],notMem_empty _⟩) hx

theorem piece_bounds {x : ArcPiece} (h : GapOrder l order = true) (hx : x ∈ Pieces n l order) :
    d.keyS x.X ∈ Set.Ioc 0 (π/3) ∧ d.keyS x.Y ∈ Set.Ioc 0 (π/3) ∧
    d.keyS x.G ∈ Set.Ioc 0 (π/6) ∧ x.angle d.keyS ∈ Set.Ioo 0 π ∧
    0 < x.value d.keyS (arcKey n l 0 l.length) := by
  obtain ⟨A,j,r,s,hA,hj,hnew,hr,hs,rfl⟩ := p.piece_origin hp h hx
  obtain ⟨hj₀,hjm⟩ := (p.mem_missing.mp hj).1
  rw [p.angle_sound hp hA hj hr hs,p.value_sound hp hA hj hr hs]
  simp only [arcPiece,p.key_U hp r.1 ((mem_parts.mp hr).2.2.1.trans hjm.le),
    p.key_U hp s.1 (mem_parts.mp hs).2.2.1,p.key_gap hp hj₀ hjm]
  exact ⟨p.X_bounds hr hjm.le,p.X_bounds hs le_rfl,⟨p.gap_pos hj,p.gap_le hj₀ hjm⟩,
    p.H_mem hA hj hnew hr hs,p.term_pos hA hj hnew hr hs⟩

end Path

variable (d)

/-- Chord bound requiring no ordering of the skipped gaps. -/
theorem arc_le_sound (hc : List.ofFn d.c = c) (i j : Fin n) (l : List ℕ)
    (h : Arc c i.val j.val l = true) :
    let K := arcKey n l 0 l.length
    d.keyS K ∈ Set.Ioc 0 (π/3) ∧ ‖d.slotsFn i - d.slotsFn j‖ ≤ 2 * sin (d.keyS K) := by
  obtain ⟨p,hp,he⟩ := d.arc_sound hc i j l h
  dsimp only
  rw [he,p.key_U hp 0 le_rfl,← p.arc_norm (Nat.zero_le _) le_rfl]
  exact ⟨⟨p.S_pos (Arc_length h).1,p.S_le (Nat.zero_le _) le_rfl⟩,d.arc_le (p.subset _ le_rfl)⟩

/-- The checked arc and insertion lists give the exact squared distance,
the strict loss bound and the domains of every generated sine factor. -/
theorem skipped_sound (hc : List.ofFn d.c = c) (i j : Fin n) (l order : List ℕ)
    (h : Arc c i.val j.val l = true) (ho : GapOrder l order = true) :
    let K := arcKey n l 0 l.length
    let T := arcLoss n l order d.keyS
    d.keyS K ∈ Set.Ioc 0 (π/3) ∧
    ‖d.slotsFn i - d.slotsFn j‖^2 = (2*sin (d.keyS K))^2 * (1-T) ∧
    0 ≤ T ∧ T < 1 ∧ (order ≠ [] → 0 < T) ∧
    ∀ x ∈ Pieces n l order, d.keyS x.X ∈ Set.Ioc 0 (π/3) ∧ d.keyS x.Y ∈ Set.Ioc 0 (π/3) ∧
      d.keyS x.G ∈ Set.Ioc 0 (π/6) ∧ x.angle d.keyS ∈ Set.Ioo 0 π ∧ 0 < x.value d.keyS K := by
  obtain ⟨p,hp,he⟩ := d.arc_sound hc i j l h
  obtain ⟨hn,horder⟩ := p.order_sound hp ho
  obtain ⟨hm,hmn⟩ := Arc_length h
  rw [d.word_sum hc] at hmn
  have hsk := p.skipped hm hmn order hn horder
  rw [p.pieces_sound hp ho,← p.key_U hp 0 le_rfl,← he] at hsk
  exact ⟨(d.arc_le_sound hc i j l h).1,hsk.1,hsk.2.1,hsk.2.2.1,hsk.2.2.2,
    fun _ hx => p.piece_bounds hp ho hx⟩

end Chart

end Erdos1045.Sine
