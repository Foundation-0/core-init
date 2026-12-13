/-
SPDX-License-Identifier: Apache-2.0

CoreInit.LinAlg — Exact small-dimensional integer vector/matrix algebra (`Vec2`,
`Vec3`, `Mat2`, `Mat3`), dot products, Lagrange & Cauchy-Schwarz inequalities,
multiplicative determinants, 2x2/3x3 Gram & Schur complement PSD certificates,
and Wishart SPD determinant lower bounds.

Every theorem in this module depends on literally [] axioms.
-/

import CoreInit.IntDiffRing

namespace CoreInit

/-! ## Part 1: 2D & 3D Integer Vectors, Dot Products & Cauchy-Schwarz -/

structure Vec2 where
  x : Int
  y : Int
  deriving Repr

namespace Vec2

def add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩
def neg (u : Vec2) : Vec2 := ⟨-u.x, -u.y⟩
def sub (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩
def smul (c : Int) (u : Vec2) : Vec2 := ⟨c * u.x, c * u.y⟩
def dot (u v : Vec2) : Int := u.x * v.x + u.y * v.y
def normSq (u : Vec2) : Int := dot u u
def cross (u v : Vec2) : Int := u.x * v.y - u.y * v.x

theorem dot_comm (u v : Vec2) : dot u v = dot v u := by
  unfold dot
  rw [zmul_comm u.x v.x, zmul_comm u.y v.y]

theorem dot_add_left (u v w : Vec2) : dot (add u v) w = dot u w + dot v w := by
  unfold dot add
  let env : Nat → Int | 0 => u.x | 1 => u.y | 2 => v.x | 3 => v.y | 4 => w.x | _ => w.y
  exact zring_eq (env := env)
    (e₁ := .add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.mul (.add (.var 1) (.var 3)) (.var 5)))
    (e₂ := .add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
                (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) rfl

theorem dot_smul_left (c : Int) (u v : Vec2) : dot (smul c u) v = c * dot u v := by
  unfold dot smul
  let env : Nat → Int | 0 => c | 1 => u.x | 2 => u.y | 3 => v.x | _ => v.y
  exact zring_eq (env := env)
    (e₁ := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 4)))
    (e₂ := .mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4)))) rfl

theorem normSq_nonneg (u : Vec2) : (0 : Int) ≤ normSq u :=
  zsum_sq_nonneg u.x u.y

theorem normSq_eq_zero_iff (u : Vec2) : normSq u = 0 ↔ u.x = 0 ∧ u.y = 0 := by
  constructor
  · intro h
    unfold normSq dot at h
    have hx_le : u.x * u.x ≤ 0 := by
      have h1 := zle_add_left (zsq_nonneg u.y) (u.x * u.x)
      rw [zadd_zero, h] at h1
      exact h1
    have hx0 : u.x * u.x = 0 := zle_antisymm hx_le (zsq_nonneg u.x)
    have hux : u.x = 0 := (zsq_eq_zero_iff u.x).mp hx0
    rw [hx0, zzero_add] at h
    exact ⟨hux, (zsq_eq_zero_iff u.y).mp h⟩
  · intro h
    rcases h with ⟨hx, hy⟩
    unfold normSq dot
    rw [hx, hy, zmul_zero, zadd_zero]

/-- Exact 2D Lagrange identity: `‖u‖²‖v‖² - (u·v)² = (u×v)²`. -/
theorem lagrange_identity (u v : Vec2) :
    normSq u * normSq v - dot u v * dot u v = cross u v * cross u v := by
  unfold normSq dot cross
  let env : Nat → Int | 0 => u.x | 1 => u.y | 2 => v.x | _ => v.y
  exact zring_eq (env := env)
    (e₁ := .sub
      (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
      (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
            (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))))
    (e₂ := .mul
      (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) rfl

/-- Exact 2D Cauchy-Schwarz inequality: `(u·v)² ≤ ‖u‖²‖v‖²`. -/
theorem cauchy_schwarz (u v : Vec2) : dot u v * dot u v ≤ normSq u * normSq v := by
  apply zle_of_nonneg_diff
  rw [lagrange_identity]
  exact zsq_nonneg (cross u v)

end Vec2

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving Repr

namespace Vec3

def add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def neg (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.z⟩
def sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def smul (c : Int) (u : Vec3) : Vec3 := ⟨c * u.x, c * u.y, c * u.z⟩
def dot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def normSq (u : Vec3) : Int := dot u u
def cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

theorem dot_comm (u v : Vec3) : dot u v = dot v u := by
  unfold dot
  rw [zmul_comm u.x v.x, zmul_comm u.y v.y, zmul_comm u.z v.z]

theorem dot_add_left (u v w : Vec3) : dot (add u v) w = dot u w + dot v w := by
  unfold dot add
  let env : Nat → Int
    | 0 => u.x | 1 => u.y | 2 => u.z | 3 => v.x | 4 => v.y | 5 => v.z
    | 6 => w.x | 7 => w.y | _ => w.z
  exact zring_eq (env := env)
    (e₁ := .add (.add (.mul (.add (.var 0) (.var 3)) (.var 6))
                      (.mul (.add (.var 1) (.var 4)) (.var 7)))
                (.mul (.add (.var 2) (.var 5)) (.var 8)))
    (e₂ := .add (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))
                (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8)))) rfl

theorem dot_smul_left (c : Int) (u v : Vec3) : dot (smul c u) v = c * dot u v := by
  unfold dot smul
  let env : Nat → Int
    | 0 => c | 1 => u.x | 2 => u.y | 3 => u.z | 4 => v.x | 5 => v.y | _ => v.z
  exact zring_eq (env := env)
    (e₁ := .add (.add (.mul (.mul (.var 0) (.var 1)) (.var 4))
                      (.mul (.mul (.var 0) (.var 2)) (.var 5)))
                (.mul (.mul (.var 0) (.var 3)) (.var 6)))
    (e₂ := .mul (.var 0)
      (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 6)))) rfl

theorem normSq_nonneg (u : Vec3) : (0 : Int) ≤ normSq u :=
  znonneg_add (zsum_sq_nonneg u.x u.y) (zsq_nonneg u.z)

/-- Exact 3D Lagrange identity: `‖u‖²‖v‖² - (u·v)² = ‖u × v‖²`. -/
theorem lagrange_identity (u v : Vec3) :
    normSq u * normSq v - dot u v * dot u v = normSq (cross u v) := by
  unfold normSq dot cross
  let env : Nat → Int
    | 0 => u.x | 1 => u.y | 2 => u.z | 3 => v.x | 4 => v.y | _ => v.z
  exact zring_eq (env := env)
    (e₁ := .sub
      (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))
            (.add (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))) (.mul (.var 5) (.var 5))))
      (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
            (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))))
    (e₂ := .add
      (.add
        (.mul (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4)))
              (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))))
        (.mul (.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5)))
              (.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5)))))
      (.mul (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3)))
            (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))))) rfl

/-- Exact 3D Cauchy-Schwarz inequality: `(u·v)² ≤ ‖u‖²‖v‖²`. -/
theorem cauchy_schwarz (u v : Vec3) : dot u v * dot u v ≤ normSq u * normSq v := by
  apply zle_of_nonneg_diff
  rw [lagrange_identity]
  exact normSq_nonneg (cross u v)

end Vec3

/-! ## Part 2: 2x2 Matrix Algebra, Schur Complements & Wishart SPD Bounds -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr

namespace Mat2

def id : Mat2 := ⟨1, 0, 0, 1⟩
def transpose (m : Mat2) : Mat2 := ⟨m.a, m.c, m.b, m.d⟩
def add (m n : Mat2) : Mat2 := ⟨m.a + n.a, m.b + n.b, m.c + n.c, m.d + n.d⟩
def mul (m n : Mat2) : Mat2 :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d,
   m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d⟩
def det (m : Mat2) : Int := m.a * m.d - m.b * m.c
def trace (m : Mat2) : Int := m.a + m.d
def vecMul (m : Mat2) (v : Vec2) : Vec2 := ⟨m.a * v.x + m.b * v.y, m.c * v.x + m.d * v.y⟩

/-- Symmetric quadratic form `v^T [[p, q], [q, s]] v = p x² + 2 q x y + s y²`. -/
def symQuadForm (p q s : Int) (v : Vec2) : Int :=
  p * (v.x * v.x) + 2 * q * v.x * v.y + s * (v.y * v.y)

theorem det_id : det id = 1 := rfl

theorem det_transpose (m : Mat2) : det (transpose m) = det m := by
  unfold det transpose
  rw [zmul_comm m.c m.b]

theorem det_mul (m n : Mat2) : det (mul m n) = det m * det n := by
  unfold det mul
  let env : Nat → Int
    | 0 => m.a | 1 => m.b | 2 => m.c | 3 => m.d
    | 4 => n.a | 5 => n.b | 6 => n.c | _ => n.d
  exact zring_eq (env := env)
    (e₁ := .sub
      (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 6)))
            (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 7))))
      (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 7)))
            (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 6)))))
    (e₂ := .mul
      (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.sub (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) rfl

theorem det_unimodular_mul {m n : Mat2} (hm : det m = 1) (hn : det n = 1) :
    det (mul m n) = 1 := by
  rw [det_mul, hm, hn]
  rfl

theorem trace_mul_comm (m n : Mat2) : trace (mul m n) = trace (mul n m) := by
  unfold trace mul
  let env : Nat → Int
    | 0 => m.a | 1 => m.b | 2 => m.c | 3 => m.d
    | 4 => n.a | 5 => n.b | 6 => n.c | _ => n.d
  exact zring_eq (env := env)
    (e₁ := .add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 6)))
                (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 7))))
    (e₂ := .add (.add (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 2)))
                (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 3)))) rfl

/-- Determinant under congruence `P^T M P`: `det(P^T M P) = (det P)^2 * det M`. -/
theorem det_congruence (p m : Mat2) :
    det (mul (transpose p) (mul m p)) = (det p * det p) * det m := by
  rw [det_mul, det_transpose, det_mul]
  let env : Nat → Int | 0 => det p | _ => det m
  exact zring_eq (env := env)
    (e₁ := .mul (.var 0) (.mul (.var 1) (.var 0)))
    (e₂ := .mul (.mul (.var 0) (.var 0)) (.var 1)) rfl

/-- Exact cleared-denominator Schur complement identity for a 2x2 symmetric quadratic form:
    `p * (p x² + 2 q x y + s y²) = (p x + q y)² + (p s - q²) y²`. -/
theorem schur_complement_identity (p q s : Int) (v : Vec2) :
    p * symQuadForm p q s v = (p * v.x + q * v.y) * (p * v.x + q * v.y) + (p * s - q * q) * (v.y * v.y) := by
  unfold symQuadForm
  let env : Nat → Int | 0 => p | 1 => q | 2 => s | 3 => v.x | _ => v.y
  exact zring_eq (env := env)
    (e₁ := .mul (.var 0)
      (.add (.add (.mul (.var 0) (.mul (.var 3) (.var 3)))
                  (.mul (.mul (.mul (.const 2) (.var 1)) (.var 3)) (.var 4)))
            (.mul (.var 2) (.mul (.var 4) (.var 4)))))
    (e₂ := .add
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4)))
            (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))))
      (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))
            (.mul (.var 4) (.var 4)))) rfl

/-- Sylvester/Schur 2x2 PSD criterion: if `p > 0` and `p s - q² ≥ 0`, then
    the quadratic form `p x² + 2 q x y + s y²` is nonnegative for every `v : Vec2`. -/
theorem symQuadForm_nonneg_of_schur {p q s : Int} (hp : (0 : Int) < p)
    (hschur : (0 : Int) ≤ p * s - q * q) (v : Vec2) :
    (0 : Int) ≤ symQuadForm p q s v := by
  apply znonneg_of_pos_mul_nonneg hp
  rw [schur_complement_identity]
  exact znonneg_add (zsq_nonneg (p * v.x + q * v.y)) (znonneg_mul hschur (zsq_nonneg v.y))

/-- Gram matrix `J^T J` of any 2x2 Jacobian `J` has determinant `(det J)^2 ≥ 0`. -/
theorem gram_det_eq_sq (j : Mat2) :
    det (mul (transpose j) j) = det j * det j := by
  rw [det_mul, det_transpose]

theorem gram_det_nonneg (j : Mat2) : (0 : Int) ≤ det (mul (transpose j) j) := by
  rw [gram_det_eq_sq]
  exact zsq_nonneg (det j)

/-- Determinant of a 2x2 symmetric matrix `[[p, q], [q, s]]` regularized by `a I`. -/
def det2Reg (p q s a : Int) : Int := (p + a) * (s + a) - q * q

theorem wishart_det2_identity (p q s a : Int) :
    det2Reg p q s a = (p * s - q * q) + a * (p + s) + a * a := by
  unfold det2Reg
  let env : Nat → Int | 0 => p | 1 => q | 2 => s | _ => a
  exact zring_eq (env := env)
    (e₁ := .sub (.mul (.add (.var 0) (.var 3)) (.add (.var 2) (.var 3)))
                (.mul (.var 1) (.var 1)))
    (e₂ := .add (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))
                      (.mul (.var 3) (.add (.var 0) (.var 2))))
                (.mul (.var 3) (.var 3))) rfl

/-- Universal Wishart PSD determinant lower bound: `a² ≤ det(G + a I)`. -/
theorem wishart_det2_ge_sq {p q s a : Int}
    (hp : (0 : Int) ≤ p) (hs : (0 : Int) ≤ s) (hdet : (0 : Int) ≤ p * s - q * q)
    (ha : (0 : Int) < a) :
    a * a ≤ det2Reg p q s a := by
  rw [wishart_det2_identity]
  have h1 : (0 : Int) ≤ a * (p + s) := znonneg_mul (zle_of_lt ha) (znonneg_add hp hs)
  have h2 : (0 : Int) ≤ (p * s - q * q) + a * (p + s) := znonneg_add hdet h1
  have h3 := zle_add_both h2 (zle_refl (a * a))
  rw [zzero_add] at h3
  exact h3

/-- Universal Wishart invertibility rescue: `0 < det(G + a I)` for every PSD `G` and `a > 0`. -/
theorem wishart_det2_pos {p q s a : Int}
    (hp : (0 : Int) ≤ p) (hs : (0 : Int) ≤ s) (hdet : (0 : Int) ≤ p * s - q * q)
    (ha : (0 : Int) < a) :
    (0 : Int) < det2Reg p q s a :=
  zlt_of_lt_of_le (zpos_mul ha ha) (wishart_det2_ge_sq hp hs hdet ha)

end Mat2

/-! ## Part 3: 3x3 Determinants, Diagonal Wishart Rescue & Cayley-Menger Area -/

structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving Repr

namespace Mat3

def id : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def diag (d1 d2 d3 : Int) : Mat3 := ⟨d1, 0, 0, 0, d2, 0, 0, 0, d3⟩

def trace (m : Mat3) : Int := m.a11 + m.a22 + m.a33

def det (m : Mat3) : Int :=
  m.a11 * (m.a22 * m.a33 - m.a23 * m.a32) -
  m.a12 * (m.a21 * m.a33 - m.a23 * m.a31) +
  m.a13 * (m.a21 * m.a32 - m.a22 * m.a31)

theorem det_id : det id = 1 := rfl

theorem det_diag (d1 d2 d3 : Int) : det (diag d1 d2 d3) = d1 * d2 * d3 := by
  unfold det diag
  let env : Nat → Int | 0 => d1 | 1 => d2 | _ => d3
  exact zring_eq (env := env)
    (e₁ := .add
      (.sub (.mul (.var 0) (.sub (.mul (.var 1) (.var 2)) (.mul (.const 0) (.const 0))))
            (.mul (.const 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 0) (.const 0)))))
      (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.var 1) (.const 0)))))
    (e₂ := .mul (.mul (.var 0) (.var 1)) (.var 2)) rfl

/-- Universal 3x3 diagonal Wishart determinant lower bound: `a³ ≤ det(diag(d1,d2,d3) + a I)`. -/
theorem wishart_diag3_det_ge_cube {d1 d2 d3 a : Int}
    (h1 : (0 : Int) ≤ d1) (h2 : (0 : Int) ≤ d2) (h3 : (0 : Int) ≤ d3)
    (ha : (0 : Int) < a) :
    a * a * a ≤ det (diag (d1 + a) (d2 + a) (d3 + a)) := by
  rw [det_diag]
  have ha0 : (0 : Int) ≤ a := zle_of_lt ha
  have g1 : a ≤ d1 + a := by
    have h := zle_add_right h1 a
    rw [zzero_add] at h
    exact h
  have g2 : a ≤ d2 + a := by
    have h := zle_add_right h2 a
    rw [zzero_add] at h
    exact h
  have g3 : a ≤ d3 + a := by
    have h := zle_add_right h3 a
    rw [zzero_add] at h
    exact h
  have p1 : (0 : Int) ≤ d1 + a := zle_trans ha0 g1
  have p2 : (0 : Int) ≤ d2 + a := zle_trans ha0 g2
  have m12 : a * a ≤ (d1 + a) * (d2 + a) :=
    zle_trans (zle_mul_nonneg_right ha0 g1) (zle_mul_nonneg_left p1 g2)
  have p12 : (0 : Int) ≤ (d1 + a) * (d2 + a) := znonneg_mul p1 p2
  exact zle_trans (zle_mul_nonneg_right ha0 m12) (zle_mul_nonneg_left p12 g3)

theorem wishart_diag3_det_pos {d1 d2 d3 a : Int}
    (h1 : (0 : Int) ≤ d1) (h2 : (0 : Int) ≤ d2) (h3 : (0 : Int) ≤ d3)
    (ha : (0 : Int) < a) :
    (0 : Int) < det (diag (d1 + a) (d2 + a) (d3 + a)) :=
  zlt_of_lt_of_le (zpos_mul (zpos_mul ha ha) ha) (wishart_diag3_det_ge_cube h1 h2 h3 ha)

/-- 3x3 bordered Cayley-Menger determinant for three squared edge lengths `d12, d13, d23`:
    for a planar triangle with edges `u = p2 - p1`, `v = p3 - p1`, `4 * (u × v)²` equals
    the Heron / Cayley-Menger polynomial `2(d12 d13 + d12 d23 + d13 d23) - (d12² + d13² + d23²)`. -/
def cayleyMenger3 (d12 d13 d23 : Int) : Int :=
  2 * (d12 * d13 + d12 * d23 + d13 * d23) - (d12 * d12 + d13 * d13 + d23 * d23)

theorem cayleyMenger3_law_of_cosines (a b t : Int) :
    cayleyMenger3 a b (a + b - 2 * t) = 4 * (a * b - t * t) := by
  unfold cayleyMenger3
  have h1 : a * (a + b - 2 * t) + b * (a + b - 2 * t) =
      a * a + 2 * (a * b) + b * b - 2 * (a * t) - 2 * (b * t) := by
    let env : Nat → Int | 0 => a | 1 => b | _ => t
    exact zring_eq (env := env)
      (e₁ := .add (.mul (.var 0) (.sub (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 2))))
                  (.mul (.var 1) (.sub (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 2)))))
      (e₂ := .sub (.sub (.add (.add (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 1))))
                              (.mul (.var 1) (.var 1)))
                        (.mul (.const 2) (.mul (.var 0) (.var 2))))
                  (.mul (.const 2) (.mul (.var 1) (.var 2)))) rfl
  have h2 : (a + b - 2 * t) * (a + b - 2 * t) =
      a * a + 2 * (a * b) + b * b - 4 * (a * t) - 4 * (b * t) + 4 * (t * t) := by
    let env : Nat → Int | 0 => a | 1 => b | _ => t
    exact zring_eq (env := env)
      (e₁ := .mul (.sub (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 2)))
                  (.sub (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 2))))
      (e₂ := .add
        (.sub (.sub (.add (.add (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 1))))
                          (.mul (.var 1) (.var 1)))
                    (.mul (.const 4) (.mul (.var 0) (.var 2))))
              (.mul (.const 4) (.mul (.var 1) (.var 2))))
        (.mul (.const 4) (.mul (.var 2) (.var 2)))) rfl
  rw [zadd_assoc (a * b), h1, h2]
  let env : Nat → Int
    | 0 => a * a | 1 => a * b | 2 => b * b | 3 => a * t | 4 => b * t | _ => t * t
  exact zring_eq (env := env)
    (e₁ := .sub
      (.mul (.const 2)
        (.add (.var 1)
          (.sub (.sub (.add (.add (.var 0) (.mul (.const 2) (.var 1))) (.var 2))
                      (.mul (.const 2) (.var 3)))
                (.mul (.const 2) (.var 4)))))
      (.add (.add (.var 0) (.var 2))
        (.add (.sub (.sub (.add (.add (.var 0) (.mul (.const 2) (.var 1))) (.var 2))
                          (.mul (.const 4) (.var 3)))
                    (.mul (.const 4) (.var 4)))
              (.mul (.const 4) (.var 5)))))
    (e₂ := .mul (.const 4) (.sub (.var 1) (.var 5))) rfl

theorem cayleyMenger3_planar_eq (u v : Vec2) :
    cayleyMenger3 (Vec2.normSq u) (Vec2.normSq v) (Vec2.normSq (Vec2.sub u v)) =
    4 * (Vec2.cross u v * Vec2.cross u v) := by
  have hsub : Vec2.normSq (Vec2.sub u v) = Vec2.normSq u + Vec2.normSq v - 2 * Vec2.dot u v := by
    unfold Vec2.normSq Vec2.dot Vec2.sub
    let env : Nat → Int | 0 => u.x | 1 => u.y | 2 => v.x | _ => v.y
    exact zring_eq (env := env)
      (e₁ := .add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
                  (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3))))
      (e₂ := .sub
        (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
              (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
        (.mul (.const 2) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))) rfl
  rw [hsub, cayleyMenger3_law_of_cosines, Vec2.lagrange_identity]

theorem cayleyMenger3_planar_nonneg (u v : Vec2) :
    (0 : Int) ≤ cayleyMenger3 (Vec2.normSq u) (Vec2.normSq v) (Vec2.normSq (Vec2.sub u v)) := by
  rw [cayleyMenger3_planar_eq]
  exact znonneg_mul (znonneg_ofNat 4) (zsq_nonneg (Vec2.cross u v))

end Mat3

end CoreInit
