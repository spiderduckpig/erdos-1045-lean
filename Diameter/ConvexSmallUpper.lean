module

public import Diameter.ConvexSmallBounds
public import Diameter.ConvexSmallTrig
import Diameter.BuildAfterTailGreen

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps.Band

open Perimeter Real

variable {P Q F A J l h d s t cp cn sg : Band}
  {P' Q' F' A' J' l' h' d' s' t' cp' cn' sg' : ℝ}

theorem variance_sound (hP : P.Holds P') (hQ : Q.Holds Q') (hF : F.Holds F')
    (hA : A.Holds A') (hJ : J.Holds J') (hl : l.Holds l') (hh : h.Holds h') (hd : d.Holds d') :
    (variance P Q F A J l h d).Holds (max (spread P' Q' F' A' J' l' h' d') 0) := by
  have h₂ : (nat 2).Holds 2 := by simpa using holds_nat 2
  have hf : (frac 1 2).Holds (1/2) := by simpa using holds_frac 1 2 (by decide)
  exact ((((((hP.mul hP).add (hQ.mul hQ)).mul hA).add ((hQ.mul hQ).mul hJ)).mul hf).add
    ((hF.mul hF).mul hA)).clip (((((hP.mul hP).mul hJ).mul hf).add
      ((((h₂.mul hQ).mul hF).mul hl).mul hh)).add (((hQ.mul hQ).mul hh).mul hd))

private theorem ext_sound (hP : P.Holds P') (hQ : Q.Holds Q') (hF : F.Holds F')
    (hs : s.Holds s') (hd : d.Holds d') (hg : sg.Holds sg')
    (hp : cp.Holds cp') (hn : cn.Holds cn') :
    ∃ m, (ext P Q F s d sg cp cn).Holds m ∧
      (s'*√(P'*P'+Q'*Q') + Q'*d' - s'*F' ≤ m ∨
       P'*(cp'-cn') ≤ Q'*sg' ∧ s'*(P'*sg'+Q'*(cp'-cn')) + Q'*d' - s'*F' ≤ m) := by
  unfold ext
  split
  next hc =>
    have h₀ := (hP.mul hp).cmp ((hQ.mul hg).add (hP.mul hn)) hc
    have he := ((hs.mul ((hP.mul hg).add (hQ.mul hp))).add (hQ.mul hd)).clip
      (hs.mul ((hQ.mul hn).add hF))
    refine ⟨_, he, Or.inr ⟨by linarith only [h₀], ?_⟩⟩
    exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
  next =>
    exact ⟨_, ((hs.mul ((hP.mul hP).add (hQ.mul hQ)).root).add (hQ.mul hd)).clip
      (hs.mul hF), Or.inl (le_max_left _ _)⟩

theorem upper_sound {n k : ℕ} [NeZero n] (hn : 16 ≤ n) (hk : k ∈ layers n)
    (hP : P.Holds P') (hQ : Q.Holds Q') (hF : F.Holds F')
    (hs : s.Holds s') (ht : t.Holds t') (hd : d.Holds d') :
    ∃ M, (upper n k P Q F s t d).Holds M ∧
      Ceiling P' Q' F' s' t' d' (sin (angle n (k-1))) (cos (angle n (k-1)))
        (sin (angle n (k+1))) (cos (angle n (k+1))) M := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have h₁ := holds_trig (by omega : k-1 ≤ n)
  have h₂ := holds_cos (by omega : 2*(k-1) ≤ n)
  have h₃ := holds_trig (by omega : k+1 ≤ n)
  have h₄ := (holds_cos (by omega : 2*k ≤ n)).mul (holds_cos (by omega : 2*1 ≤ n))
  have h₅ := (holds_trig (by omega : k ≤ n)).mul (holds_trig (by omega : 1 ≤ n))
  obtain ⟨m,hm,hou⟩ := ext_sound hP hQ hF hs hd h₃ h₄ h₅
  have hcos : cos (angle n (k+1)) =
      cos (angle n k)*cos (angle n 1) - sin (angle n k)*sin (angle n 1) := by
    rw [angle_add, cos_add]
  rw [← hcos] at hou
  have hin := ((ht.mul ((hP.mul h₁).add hF)).add (hQ.mul hd)).clip ((ht.mul hQ).mul h₂)
  refine ⟨_, hin.join hm, (hin.join hm).nonneg,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  rcases hou with he | ⟨hc,he⟩
  · exact Or.inl (he.trans (le_max_right _ _))
  · exact Or.inr ⟨hc, he.trans (le_max_right _ _)⟩

end Erdos1045.Cone.SmallCaps.Band

