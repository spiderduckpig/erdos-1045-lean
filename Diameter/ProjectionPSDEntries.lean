module

public import Diameter.ProjectionPSDBox

/-!
# Enclosing the three entries of each matrix in the cone inequality
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

open RegularGrid Perimeter Spectral Finset

variable {n h : ℕ} {w : DualInput}

/-- Common input bounds for a single matrix row. -/
structure Row (n h : ℕ) (w : DualInput) : Prop where
  size : n ≤ 126
  pos : 2 ≤ n
  x : ∀ k ∈ layers n, Price (w.real.xiX k) (w.xiX k)
  i : ∀ k ∈ layers n, Price (w.real.xiI k) (w.xiI k)
  r : Price (w.real.radial h) (w.radial h)
  s : Price (w.real.sWeight n h (constants2 n)) (sTotal n h w)
  v : Price w.real.vCoef (vTotal w)
  a : ∀ k ∈ layers n, Factor (layerA n h k) (A n h k)
  b : ∀ k ∈ layers n, Factor (layerB n h k) (B n h k)
  g : Factor (if Odd h then Spectral.g n h else 0) (gammaTick n h)

theorem head_exact (h : ℕ) (w : DualInput) :
    Near 0 (if h = 2 then w.real.proj / 2 else 0) (headTick h w) := by
  unfold Near headTick
  split
  · simp only [DualInput.real, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    ring_nf
    norm_num
  · norm_num

theorem middle_head (h : ℕ) (w : DualInput) :
    Near 0 (if h = 2 then -w.real.proj else 0) (-2 * headTick h w) := by
  unfold Near headTick
  split
  · simp only [DualInput.real, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_neg]
    ring_nf
    norm_num
  · norm_num

theorem term_add {x y a b : ℝ} {X Y M N : ℤ} (hx : Price x X) (hy : Price y Y)
    (ha : Factor a M) (hb : Factor b N) :
    Near (4*10^50) (2*(x+y)*a*b) (2*(X+Y)*M*N) := by
  have h := ((term hx ha hb).add (term hy ha hb)).twice
  simp only [add_mul,mul_add,mul_assoc] at h ⊢
  exact h.enlarge (by norm_num)

theorem term_sub {x y a b : ℝ} {X Y M N : ℤ} (hx : Price x X) (hy : Price y Y)
    (ha : Factor a M) (hb : Factor b N) :
    Near (4*10^50) (2*(x-y)*a*b) (2*(X-Y)*M*N) := by
  have h := ((term hx ha hb).sub (term hy ha hb)).twice
  simp only [sub_mul,mul_sub,mul_assoc] at h ⊢
  exact h.enlarge (by norm_num)

namespace Row

theorem diag (u : Row n h w) {a b : ℕ → ℝ} {X Y : ℕ → ℤ}
    (ha : ∀ k ∈ layers n, Factor (a k) (X k))
    (hb : ∀ k ∈ layers n, Factor (b k) (Y k)) :
    Near (10^52 + 5*10^51)
      ((if h = 2 then w.real.proj / 2 else 0) + w.real.radial h * a (n/2)^2 -
        w.real.sWeight n h (constants2 n) * b (n/2)^2 -
        ∑ k ∈ layers n, (w.real.xiX k * a k ^ 2 + w.real.xiI k * b k ^ 2))
      (diagTick n h X Y w) := by
  have hm : n/2 ∈ layers n := mem_layers.mpr ⟨by have := u.pos; omega,le_rfl⟩
  have hs := Near.sum (n := n) (g := fun k => w.real.xiX k * a k ^ 2 + w.real.xiI k * b k ^ 2)
    (G := fun k => w.xiX k * (X k)^2 + w.xiI k * (Y k)^2)
    u.size (by positivity : (0:ℝ) ≤ 10^50 + 10^50)
    (fun k hk => (term_sq (u.x k hk) (ha k hk)).add (term_sq (u.i k hk) (hb k hk)))
  have he := ((head_exact h w).add (term_sq u.r (ha _ hm))).sub (term_sq u.s (hb _ hm))
  exact (he.sub hs).enlarge (by norm_num)

theorem left (u : Row n h w) :
    Near (10^53) (w.real.P n h (constants2 n)) (diagTick n h (A n h) (B n h) w) :=
  (u.diag u.a u.b).enlarge (by norm_num)

theorem right (u : Row n h w) :
    Near (10^53) (w.real.R n h (constants2 n))
      (diagTick n h (B n h) (A n h) w + vTotal w * gammaTick n h * 10^24) := by
  have hv := term u.v u.g Factor.one
  rw [mul_one, show w.real.vCoef * (if Odd h then Spectral.g n h else 0) =
    w.real.vWeight n h by rw [Dual.vWeight]; split <;> simp] at hv
  rw [Dual.R, add_sub_right_comm]
  exact ((u.diag u.b u.a).add hv).enlarge (by norm_num)

theorem middle (u : Row n h w) :
    Near (10^53) (w.real.Q n h (constants2 n)) (middleTick n h w) := by
  have hm : n/2 ∈ layers n := mem_layers.mpr ⟨by have := u.pos; omega,le_rfl⟩
  have hs := Near.sum (n := n)
    (g := fun k => 2 * (w.real.xiX k + w.real.xiI k) * layerA n h k * layerB n h k)
    (G := fun k => 2 * (w.xiX k + w.xiI k) * A n h k * B n h k)
    u.size (by positivity : (0:ℝ) ≤ 4*10^50)
    (fun k hk => term_add (u.x k hk) (u.i k hk) (u.a k hk) (u.b k hk))
  have ht := term_sub u.r u.s (u.a _ hm) (u.b _ hm)
  exact (((middle_head h w).add ht).sub hs).enlarge (by norm_num)

end Row

end Erdos1045.Cone.Plain.PSD
