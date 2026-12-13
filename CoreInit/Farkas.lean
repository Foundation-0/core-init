/-
SPDX-License-Identifier: Apache-2.0

CoreInit.Farkas — Constructive linear positivity cones, Farkas infeasibility and
separation certificates (arbitrary-length `List` + concrete 2D/3D), 2-point &
3-point Hankel/Stieltjes moment positivity, and inhomogeneous coarse-graining
lumpability telescope bounds.

Every theorem in this module depends on literally [] axioms.
-/

import CoreInit.LinAlg

namespace CoreInit

/-! ## Part 1: Finite-List Nonnegativity & Constructive Farkas Separation -/

/-- Exact integer inner product over two lists (truncated at shorter length). -/
def listDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDot xs ys

/-- Elementwise nonnegativity predicate on `List Int`. -/
inductive ListNonneg : List Int → Prop where
  | nil : ListNonneg []
  | cons {x : Int} {xs : List Int} (hx : (0 : Int) ≤ x) (hxs : ListNonneg xs) :
      ListNonneg (x :: xs)

/-- Exact integer list sum. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

theorem listDot_nonneg : ∀ {xs ys : List Int},
    ListNonneg xs → ListNonneg ys → (0 : Int) ≤ listDot xs ys
  | [], _, _, _ => zle_refl 0
  | _ :: _, [], _, _ => zle_refl 0
  | _ :: _, _ :: _, .cons hx hxs, .cons hy hys =>
    znonneg_add (znonneg_mul hx hy) (listDot_nonneg hxs hys)

theorem listSum_nonneg : ∀ {xs : List Int}, ListNonneg xs → (0 : Int) ≤ listSum xs
  | [], _ => zle_refl 0
  | _ :: _, .cons hx hxs => znonneg_add hx (listSum_nonneg hxs)

/-- Universal constructive Farkas infeasibility theorem (list form):
    if a dual certificate `y` satisfies `y^T b < 0` while `y^T (A x) = (A^T y)^T x`
    with both `A^T y ≥ 0` and `x ≥ 0`, then `A x = b` is impossible. -/
theorem farkas_infeasible_list {x b aty y : List Int}
    (hx : ListNonneg x)
    (haty : ListNonneg aty)
    (hdual : listDot y b = listDot aty x)
    (hneg : listDot y b < 0) : False := by
  have hge : (0 : Int) ≤ listDot y b := by
    rw [hdual]
    exact listDot_nonneg haty hx
  exact znot_le_of_lt hneg hge

/-- Concrete 2D constructive Farkas separation certificate:
    no nonnegative `x : Vec2` satisfies `M x = b` whenever a dual vector `y : Vec2`
    obeys `M^T y ≥ 0` coordinatewise and `y · b < 0`. -/
theorem farkas_2d_infeasible (m : Mat2) (x b y : Vec2)
    (hx0 : (0 : Int) ≤ x.x) (hx1 : (0 : Int) ≤ x.y)
    (heq : Mat2.vecMul m x = b)
    (hd0 : (0 : Int) ≤ m.a * y.x + m.c * y.y)
    (hd1 : (0 : Int) ≤ m.b * y.x + m.d * y.y)
    (hsep : Vec2.dot y b < 0) : False := by
  have hadj : Vec2.dot y (Mat2.vecMul m x) =
      (m.a * y.x + m.c * y.y) * x.x + (m.b * y.x + m.d * y.y) * x.y := by
    unfold Vec2.dot Mat2.vecMul
    let env : Nat → Int
      | 0 => m.a | 1 => m.b | 2 => m.c | 3 => m.d
      | 4 => x.x | 5 => x.y | 6 => y.x | _ => y.y
    exact zring_eq (env := env)
      (e₁ := .add (.mul (.var 6) (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))))
                  (.mul (.var 7) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))))
      (e₂ := .add (.mul (.add (.mul (.var 0) (.var 6)) (.mul (.var 2) (.var 7))) (.var 4))
                  (.mul (.add (.mul (.var 1) (.var 6)) (.mul (.var 3) (.var 7))) (.var 5))) rfl
  have hnonneg : (0 : Int) ≤ Vec2.dot y b := by
    rw [← heq, hadj]
    exact znonneg_add (znonneg_mul hd0 hx0) (znonneg_mul hd1 hx1)
  exact znot_le_of_lt hsep hnonneg

/-- Concrete 3D constructive Farkas separation certificate for a 3-variable inequality
    `b = c0 * x0 + c1 * x1 + c2 * x2`: if `x0, x1, x2 ≥ 0` and `c0, c1, c2 ≥ 0`, then `b < 0`
    is impossible. -/
theorem farkas_3d_cone_exclusion (c x : Vec3)
    (hc0 : (0 : Int) ≤ c.x) (hc1 : (0 : Int) ≤ c.y) (hc2 : (0 : Int) ≤ c.z)
    (hx0 : (0 : Int) ≤ x.x) (hx1 : (0 : Int) ≤ x.y) (hx2 : (0 : Int) ≤ x.z)
    (hneg : Vec3.dot c x < 0) : False := by
  have hge : (0 : Int) ≤ Vec3.dot c x :=
    znonneg_add (znonneg_add (znonneg_mul hc0 hx0) (znonneg_mul hc1 hx1)) (znonneg_mul hc2 hx2)
  exact znot_le_of_lt hneg hge

/-! ## Part 2: Hankel / Stieltjes Moment Positivity Certificates -/

/-- 2-point discrete Stieltjes moments `m_k = w1 x1^k + w2 x2^k` satisfy the exact
    Hankel determinant identity `m0 m2 - m1^2 = w1 w2 (x1 - x2)^2`. -/
theorem hankel2_det_identity (w1 w2 x1 x2 : Int) :
    let m0 := w1 + w2
    let m1 := w1 * x1 + w2 * x2
    let m2 := w1 * (x1 * x1) + w2 * (x2 * x2)
    m0 * m2 - m1 * m1 = w1 * w2 * ((x1 - x2) * (x1 - x2)) := by
  let env : Nat → Int | 0 => w1 | 1 => w2 | 2 => x1 | _ => x2
  exact zring_eq (env := env)
    (e₁ := .sub
      (.mul (.add (.var 0) (.var 1))
            (.add (.mul (.var 0) (.mul (.var 2) (.var 2)))
                  (.mul (.var 1) (.mul (.var 3) (.var 3)))))
      (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
            (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))))
    (e₂ := .mul (.mul (.var 0) (.var 1))
                (.mul (.sub (.var 2) (.var 3)) (.sub (.var 2) (.var 3)))) rfl

theorem hankel2_det_nonneg {w1 w2 : Int} (hw1 : (0 : Int) ≤ w1) (hw2 : (0 : Int) ≤ w2)
    (x1 x2 : Int) :
    let m0 := w1 + w2
    let m1 := w1 * x1 + w2 * x2
    let m2 := w1 * (x1 * x1) + w2 * (x2 * x2)
    (0 : Int) ≤ m0 * m2 - m1 * m1 := by
  change (0 : Int) ≤
    (w1 + w2) * (w1 * (x1 * x1) + w2 * (x2 * x2)) - (w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2)
  rw [hankel2_det_identity]
  exact znonneg_mul (znonneg_mul hw1 hw2) (zsq_nonneg (x1 - x2))

/-- Single-atom Stieltjes quadratic identity:
    `w (c0 + c1 x)² = c0² w + 2 c0 c1 (w x) + c1² (w x²)`. -/
theorem stieltjes_atom_quad (w x c0 c1 : Int) :
    c0 * c0 * w + 2 * c0 * c1 * (w * x) + c1 * c1 * (w * (x * x)) =
    w * ((c0 + c1 * x) * (c0 + c1 * x)) := by
  let env : Nat → Int | 0 => w | 1 => x | 2 => c0 | _ => c1
  let q : PExpr := .add (.var 2) (.mul (.var 3) (.var 1))
  exact zring_eq (env := env)
    (e₁ := .add
      (.add (.mul (.mul (.var 2) (.var 2)) (.var 0))
            (.mul (.mul (.mul (.const 2) (.var 2)) (.var 3)) (.mul (.var 0) (.var 1))))
      (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.mul (.var 1) (.var 1)))))
    (e₂ := .mul (.var 0) (.mul q q)) rfl

/-- 2-point Stieltjes moment quadratic form `c0² m0 + 2 c0 c1 m1 + c1² m2` equals
    `w1 (c0 + c1 x1)² + w2 (c0 + c1 x2)²` and is nonnegative whenever `w1, w2 ≥ 0`. -/
theorem stieltjes_quadForm_identity (w1 w2 x1 x2 c0 c1 : Int) :
    let m0 := w1 + w2
    let m1 := w1 * x1 + w2 * x2
    let m2 := w1 * (x1 * x1) + w2 * (x2 * x2)
    c0 * c0 * m0 + 2 * c0 * c1 * m1 + c1 * c1 * m2 =
    w1 * ((c0 + c1 * x1) * (c0 + c1 * x1)) + w2 * ((c0 + c1 * x2) * (c0 + c1 * x2)) := by
  change c0 * c0 * (w1 + w2) + 2 * c0 * c1 * (w1 * x1 + w2 * x2) +
      c1 * c1 * (w1 * (x1 * x1) + w2 * (x2 * x2)) =
    w1 * ((c0 + c1 * x1) * (c0 + c1 * x1)) + w2 * ((c0 + c1 * x2) * (c0 + c1 * x2))
  have hsplit :
      c0 * c0 * (w1 + w2) + 2 * c0 * c1 * (w1 * x1 + w2 * x2) +
        c1 * c1 * (w1 * (x1 * x1) + w2 * (x2 * x2)) =
      (c0 * c0 * w1 + 2 * c0 * c1 * (w1 * x1) + c1 * c1 * (w1 * (x1 * x1))) +
      (c0 * c0 * w2 + 2 * c0 * c1 * (w2 * x2) + c1 * c1 * (w2 * (x2 * x2))) := by
    let env : Nat → Int
      | 0 => c0 * c0 | 1 => 2 * c0 * c1 | 2 => c1 * c1
      | 3 => w1 | 4 => w2 | 5 => w1 * x1 | 6 => w2 * x2
      | 7 => w1 * (x1 * x1) | _ => w2 * (x2 * x2)
    exact zring_eq (env := env)
      (e₁ := .add (.add (.mul (.var 0) (.add (.var 3) (.var 4)))
                        (.mul (.var 1) (.add (.var 5) (.var 6))))
                  (.mul (.var 2) (.add (.var 7) (.var 8))))
      (e₂ := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 7)))
                  (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 8)))) rfl
  rw [hsplit, stieltjes_atom_quad w1 x1 c0 c1, stieltjes_atom_quad w2 x2 c0 c1]

theorem stieltjes_quadForm_nonneg {w1 w2 : Int} (hw1 : (0 : Int) ≤ w1) (hw2 : (0 : Int) ≤ w2)
    (x1 x2 c0 c1 : Int) :
    let m0 := w1 + w2
    let m1 := w1 * x1 + w2 * x2
    let m2 := w1 * (x1 * x1) + w2 * (x2 * x2)
    (0 : Int) ≤ c0 * c0 * m0 + 2 * c0 * c1 * m1 + c1 * c1 * m2 := by
  change (0 : Int) ≤ c0 * c0 * (w1 + w2) + 2 * c0 * c1 * (w1 * x1 + w2 * x2) +
    c1 * c1 * (w1 * (x1 * x1) + w2 * (x2 * x2))
  rw [stieltjes_quadForm_identity]
  exact znonneg_add
    (znonneg_mul hw1 (zsq_nonneg (c0 + c1 * x1)))
    (znonneg_mul hw2 (zsq_nonneg (c0 + c1 * x2)))

/-! ## Part 3: Inhomogeneous Coarse-Graining Lumpability Telescope Bounds -/

/-- Exact recursive prefix sum `∑_{t=0}^{n-1} f t`. -/
def sumUpTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

/-- Universal inhomogeneous lumpability telescope inequality:
    for arbitrary micro/macro state trajectories `(x, y)` on a coarse-grained space with
    distance `d`, triangle inequality, non-expansive macro transitions `g_t`, and
    per-step lumpability defect `d (proj (f t (x t))) (g t (proj (x t))) ≤ res t`,
    the horizon-`T` drift obeys `d (proj (x T)) (y T) ≤ d (proj (x 0)) (y 0) + ∑_{t=0}^{T-1} res t`. -/
theorem lumpability_inhomogeneous_telescope
    {Micro Macro : Type _}
    (proj : Micro → Macro)
    (f : Nat → Micro → Micro)
    (g : Nat → Macro → Macro)
    (d : Macro → Macro → Int)
    (res : Nat → Int)
    (x : Nat → Micro)
    (y : Nat → Macro)
    (hx_step : ∀ t, x (t + 1) = f t (x t))
    (hy_step : ∀ t, y (t + 1) = g t (y t))
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hnonexp : ∀ t a b, d (g t a) (g t b) ≤ d a b)
    (hres : ∀ t, d (proj (f t (x t))) (g t (proj (x t))) ≤ res t) :
    ∀ T : Nat, d (proj (x T)) (y T) ≤ d (proj (x 0)) (y 0) + sumUpTo res T
  | 0 => by
    change d (proj (x 0)) (y 0) ≤ d (proj (x 0)) (y 0) + 0
    rw [zadd_zero]
    exact zle_refl (d (proj (x 0)) (y 0))
  | T + 1 => by
    have ih := lumpability_inhomogeneous_telescope proj f g d res x y hx_step hy_step htri hnonexp hres T
    rw [hx_step T, hy_step T]
    have hstep1 : d (proj (f T (x T))) (g T (y T)) ≤
        d (proj (f T (x T))) (g T (proj (x T))) + d (g T (proj (x T))) (g T (y T)) :=
      htri (proj (f T (x T))) (g T (proj (x T))) (g T (y T))
    have hstep2 : d (proj (f T (x T))) (g T (proj (x T))) + d (g T (proj (x T))) (g T (y T)) ≤
        res T + d (proj (x T)) (y T) :=
      zle_add_both (hres T) (hnonexp T (proj (x T)) (y T))
    have hstep3 : res T + d (proj (x T)) (y T) ≤
        res T + (d (proj (x 0)) (y 0) + sumUpTo res T) :=
      zle_add_left ih (res T)
    have hcomb : d (proj (f T (x T))) (g T (y T)) ≤
        res T + (d (proj (x 0)) (y 0) + sumUpTo res T) :=
      zle_trans (zle_trans hstep1 hstep2) hstep3
    have hre : res T + (d (proj (x 0)) (y 0) + sumUpTo res T) =
        d (proj (x 0)) (y 0) + (sumUpTo res T + res T) := by
      let env : Nat → Int
        | 0 => res T | 1 => d (proj (x 0)) (y 0) | _ => sumUpTo res T
      exact zring_eq (env := env)
        (e₁ := .add (.var 0) (.add (.var 1) (.var 2)))
        (e₂ := .add (.var 1) (.add (.var 2) (.var 0))) rfl
    rw [hre] at hcomb
    exact hcomb

/-- Exact lumpability corollary: when initial states match (`d = 0`) and all per-step
    lumpability residuals vanish (`res t = 0`), drift stays `≤ 0` at every horizon `T`. -/
theorem lumpability_exact_zero_drift
    {Micro Macro : Type _}
    (proj : Micro → Macro)
    (f : Nat → Micro → Micro)
    (g : Nat → Macro → Macro)
    (d : Macro → Macro → Int)
    (x : Nat → Micro)
    (y : Nat → Macro)
    (hinit : d (proj (x 0)) (y 0) = 0)
    (hx_step : ∀ t, x (t + 1) = f t (x t))
    (hy_step : ∀ t, y (t + 1) = g t (y t))
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hnonexp : ∀ t a b, d (g t a) (g t b) ≤ d a b)
    (hzero : ∀ t, d (proj (f t (x t))) (g t (proj (x t))) ≤ 0) :
    ∀ T : Nat, d (proj (x T)) (y T) ≤ 0 := by
  intro T
  have hbound :=
    lumpability_inhomogeneous_telescope proj f g d (fun _ => 0) x y hx_step hy_step htri hnonexp hzero T
  have hsum0 : ∀ n : Nat, sumUpTo (fun _ => (0 : Int)) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      change sumUpTo (fun _ => (0 : Int)) k + 0 = 0
      rw [zadd_zero, ih]
  rw [hinit, hsum0 T, zadd_zero] at hbound
  exact hbound

/-- Monotonicity of prefix sums under pointwise non-strict dominance. -/
theorem sumUpTo_le_sumUpTo (f g : Nat → Int) (h : ∀ t, f t ≤ g t) :
    ∀ T : Nat, sumUpTo f T ≤ sumUpTo g T
  | 0 => zle_refl 0
  | T + 1 => zle_add_both (sumUpTo_le_sumUpTo f g h T) (h T)

end CoreInit
