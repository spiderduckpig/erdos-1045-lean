module

public import Diameter.Defs
public import Diameter.EvenContactSmooth
public import Diameter.TailParity
import Diameter.BuildGroup0353

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Filter
open scoped Topology Fin.CommRing

theorem p_anti {n m : ℕ} [NeZero n] {v : ZMod n → ℂ} (hm : n = 2*m)
    (hv : Tail.Free v m) (q : Fin n → ℝ) : Tail.AntiField (p v q) m := by
  intro i
  change Tail.grid (Tail.J n q) (i + m) + Tail.grid (Tail.transverse v) (i + m) =
    -(Tail.grid (Tail.J n q) i + Tail.grid (Tail.transverse v) i)
  rw [Tail.J_shift hm, Tail.grid_transverse, Tail.edgeReal_shift hm hv.1, neg_add]

variable {m : ℕ} [NeZero m]

theorem sigma_shift {s : Fin (2*m) → Bool} (hs : Word.Anti s) (i : Fin (2*m)) :
    σ s (i + (m : Fin (2*m))) = -σ s i := by
  have he : (m : Fin (2*m)) = Word.half m := by
    apply (ZMod.finEquiv (2*m)).injective
    rw [map_natCast, ← Tail.finEquiv_cast (Word.half m), Word.val_half]
  unfold σ
  rw [he, hs i]
  cases s i <;> simp

theorem rhs_anti {s : Fin (2*m) → Bool} {θ : Fin (2*m) → ℝ} {v : ZMod (2*m) → ℂ}
    (hs : Word.Anti s) (hθ : Tail.Half θ m) (hv : Tail.Free v m) (q : Fin (2*m) → ℝ) :
    Tail.AntiField (rhs s θ v q) m := by
  have hp (i : Fin (2*m)) : p v q (i + (m : Fin (2*m))) = -p v q i := by
    simpa only [← map_natCast (ZMod.finEquiv (2*m)) m, ← map_add, Tail.grid_apply] using
      p_anti rfl hv q (ZMod.finEquiv (2*m) i)
  have hr (i : Fin (2*m)) : r s v q (i + (m : Fin (2*m))) = r s v q i := by
    rw [r, r, hp, sigma_shift hs, neg_mul, neg_mul_neg]
  have hd (i : Fin (2*m)) : D θ (i + (m : Fin (2*m))) = D θ i := by
    unfold D Tail.omegaField
    rw [add_right_comm i (m : Fin (2*m)), hθ i, hθ (i+1)]
  have hh (i : Fin (2*m)) : h θ (i + (m : Fin (2*m))) = h θ i := by
    unfold h
    rw [add_right_comm i (m : Fin (2*m)), hθ i, hθ (i+1)]
  intro i
  rw [Tail.grid, Tail.grid, map_add, map_natCast, rhs, rhs, sigma_shift hs, hd, hh, hr,
    neg_mul, neg_div]

namespace Data

theorem anti {θ : Fin (2*m) → ℝ} {v : ZMod (2*m) → ℂ} (hd : Data m θ v)
    (s : Fin (2*m) → Bool) (hanti : Word.Anti s) (hθhalf : Tail.Half θ m) :
    Tail.AntiField (solve s θ v) m := by
  rw [hd.eq s]
  exact rhs_anti hanti hθhalf hd.free _

theorem eventually_anti {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {θ : X → Fin (2*m) → ℝ} {v : X → ZMod (2*m) → ℂ} {t : X}
    (hd : Data m (θ t) (v t)) (s : Fin (2*m) → Bool) (hanti : Word.Anti s)
    (hθ : ContDiffAt ℝ 2 θ t) (hv : ContDiffAt ℝ 2 v t)
    (hθhalf : ∀ u, Tail.Half (θ u) m) (hvfree : ∀ u, Tail.Free (v u) m) :
    ∀ᶠ u in 𝓝 t, Tail.AntiField (solve s (θ u) (v u)) m := by
  filter_upwards [hd.eventually_eq s hθ hv] with u hu
  rw [hu]
  exact rhs_anti hanti (hθhalf u) (hvfree u) _

end Data

end Erdos1045.EvenContact
