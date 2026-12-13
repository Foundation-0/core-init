/-
SPDX-License-Identifier: Apache-2.0

CoreInit.RatExact — Constructive unquotiented exact rationals (`RatQ`) with
structurally positive denominators, cross-multiplied equivalence/order, field
ring operations, positivity lemmas, and Stern-Brocot mediant interpolation.

Every theorem in this module depends on literally [] axioms.
-/

import CoreInit.IntDiffRing

namespace CoreInit

/-- Constructive exact rational `num / den` with explicit proof `0 < den`. -/
structure RatQ where
  num : Int
  den : Int
  den_pos : (0 : Int) < den

namespace RatQ

def ofInt (n : Int) : RatQ := ⟨n, 1, zpos_of_nat_succ 0⟩

def zero : RatQ := ofInt 0

def one : RatQ := ofInt 1

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, zpos_mul a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, zpos_mul a.den_pos b.den_pos⟩

def sq (a : RatQ) : RatQ := mul a a

def scalePos (k : Int) (hk : (0 : Int) < k) (a : RatQ) : RatQ :=
  ⟨k * a.num, k * a.den, zpos_mul hk a.den_pos⟩

/-- Stern-Brocot / Farey mediant `(a.num + b.num) / (a.den + b.den)`. -/
def mediant (a b : RatQ) : RatQ :=
  ⟨a.num + b.num, a.den + b.den, zpos_add_pos a.den_pos b.den_pos⟩

/-- Cross-multiplied rational equality `a.num * b.den = b.num * a.den`. -/
def eq (a b : RatQ) : Prop := a.num * b.den = b.num * a.den

/-- Cross-multiplied rational non-strict order `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : RatQ) : Prop := a.num * b.den ≤ b.num * a.den

/-- Cross-multiplied rational strict order `a.num * b.den < b.num * a.den`. -/
def lt (a b : RatQ) : Prop := a.num * b.den < b.num * a.den

/-! ## Equivalence & Order Laws -/

theorem eq_refl (a : RatQ) : eq a a := rfl

theorem eq_symm {a b : RatQ} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : RatQ} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  apply zeq_of_pos_mul_eq b.den_pos
  have hL : b.den * (a.num * c.den) = (a.num * b.den) * c.den := by
    let env : Nat → Int | 0 => b.den | 1 => a.num | _ => c.den
    exact zring_eq (env := env)
      (e₁ := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e₂ := .mul (.mul (.var 1) (.var 0)) (.var 2)) rfl
  have hM : (b.num * a.den) * c.den = a.den * (b.num * c.den) := by
    let env : Nat → Int | 0 => b.num | 1 => a.den | _ => c.den
    exact zring_eq (env := env)
      (e₁ := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e₂ := .mul (.var 1) (.mul (.var 0) (.var 2))) rfl
  have hR : a.den * (c.num * b.den) = b.den * (c.num * a.den) := by
    let env : Nat → Int | 0 => a.den | 1 => c.num | _ => b.den
    exact zring_eq (env := env)
      (e₁ := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e₂ := .mul (.var 2) (.mul (.var 1) (.var 0))) rfl
  rw [hL, h1, hM, h2, hR]

theorem scalePos_eq (k : Int) (hk : (0 : Int) < k) (a : RatQ) :
    eq (scalePos k hk a) a := by
  unfold eq scalePos
  let env : Nat → Int | 0 => k | 1 => a.num | _ => a.den
  exact zring_eq (env := env)
    (e₁ := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e₂ := .mul (.var 1) (.mul (.var 0) (.var 2))) rfl

theorem le_refl (a : RatQ) : le a a := zle_refl (a.num * a.den)

theorem le_of_eq {a b : RatQ} (h : eq a b) : le a b := by
  unfold le
  rw [h]
  exact zle_refl (b.num * a.den)

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b := zle_of_lt h

theorem lt_irrefl (a : RatQ) : ¬ lt a a := zlt_irrefl (a.num * a.den)

theorem not_le_of_lt {a b : RatQ} (hlt : lt a b) (hle : le b a) : False :=
  znot_le_of_lt hlt hle

theorem le_trans {a b c : RatQ} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  apply zle_of_nonneg_diff
  apply znonneg_of_pos_mul_nonneg b.den_pos
  have hdiff : b.den * (c.num * a.den - a.num * c.den) =
      a.den * (c.num * b.den - b.num * c.den) + c.den * (b.num * a.den - a.num * b.den) := by
    let env : Nat → Int
      | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
    exact zring_eq (env := env)
      (e₁ := .mul (.var 3) (.sub (.mul (.var 4) (.var 1)) (.mul (.var 0) (.var 5))))
      (e₂ := .add (.mul (.var 1) (.sub (.mul (.var 4) (.var 3)) (.mul (.var 2) (.var 5))))
                  (.mul (.var 5) (.sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))))) rfl
  rw [hdiff]
  exact znonneg_add
    (znonneg_mul (zle_of_lt a.den_pos) (znonneg_diff_of_le h2))
    (znonneg_mul (zle_of_lt c.den_pos) (znonneg_diff_of_le h1))

theorem lt_of_lt_of_le {a b c : RatQ} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold lt le at *
  apply zlt_of_sub_pos
  apply zpos_of_pos_mul_pos b.den_pos
  have hdiff : b.den * (c.num * a.den - a.num * c.den) =
      c.den * (b.num * a.den - a.num * b.den) + a.den * (c.num * b.den - b.num * c.den) := by
    let env : Nat → Int
      | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
    exact zring_eq (env := env)
      (e₁ := .mul (.var 3) (.sub (.mul (.var 4) (.var 1)) (.mul (.var 0) (.var 5))))
      (e₂ := .add (.mul (.var 5) (.sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))))
                  (.mul (.var 1) (.sub (.mul (.var 4) (.var 3)) (.mul (.var 2) (.var 5))))) rfl
  rw [hdiff]
  exact zpos_add_nonneg
    (zpos_mul c.den_pos (zsub_pos_of_lt h1))
    (znonneg_mul (zle_of_lt a.den_pos) (znonneg_diff_of_le h2))

theorem lt_of_le_of_lt {a b c : RatQ} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold lt le at *
  apply zlt_of_sub_pos
  apply zpos_of_pos_mul_pos b.den_pos
  have hdiff : b.den * (c.num * a.den - a.num * c.den) =
      a.den * (c.num * b.den - b.num * c.den) + c.den * (b.num * a.den - a.num * b.den) := by
    let env : Nat → Int
      | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
    exact zring_eq (env := env)
      (e₁ := .mul (.var 3) (.sub (.mul (.var 4) (.var 1)) (.mul (.var 0) (.var 5))))
      (e₂ := .add (.mul (.var 1) (.sub (.mul (.var 4) (.var 3)) (.mul (.var 2) (.var 5))))
                  (.mul (.var 5) (.sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))))) rfl
  rw [hdiff]
  exact zpos_add_nonneg
    (zpos_mul a.den_pos (zsub_pos_of_lt h2))
    (znonneg_mul (zle_of_lt c.den_pos) (znonneg_diff_of_le h1))

theorem lt_trans {a b c : RatQ} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_of_eq_left {a b c : RatQ} (heq : eq a b) (hle : le b c) : le a c :=
  le_trans (le_of_eq heq) hle

theorem le_of_eq_right {a b c : RatQ} (hle : le a b) (heq : eq b c) : le a c :=
  le_trans hle (le_of_eq heq)

theorem lt_of_eq_left {a b c : RatQ} (heq : eq a b) (hlt : lt b c) : lt a c :=
  lt_of_le_of_lt (le_of_eq heq) hlt

theorem lt_of_eq_right {a b c : RatQ} (hlt : lt a b) (heq : eq b c) : lt a c :=
  lt_of_lt_of_le hlt (le_of_eq heq)

/-! ## Ring & Congruence Laws -/

theorem add_comm (a b : RatQ) : eq (add a b) (add b a) := by
  unfold eq add
  let env : Nat → Int | 0 => a.num | 1 => a.den | 2 => b.num | _ => b.den
  exact zring_eq (env := env)
    (e₁ := .mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 1)))
    (e₂ := .mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))) (.mul (.var 1) (.var 3))) rfl

theorem add_assoc (a b c : RatQ) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  let env : Nat → Int
    | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
  exact zring_eq (env := env)
    (e₁ := .mul (.add (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) (.var 5))
                      (.mul (.var 4) (.mul (.var 1) (.var 3))))
                (.mul (.var 1) (.mul (.var 3) (.var 5))))
    (e₂ := .mul (.add (.mul (.var 0) (.mul (.var 3) (.var 5)))
                      (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))) (.var 1)))
                (.mul (.mul (.var 1) (.var 3)) (.var 5))) rfl

theorem add_zero (a : RatQ) : eq (add a zero) a := by
  unfold eq add zero ofInt
  let env : Nat → Int | 0 => a.num | _ => a.den
  exact zring_eq (env := env)
    (e₁ := .mul (.add (.mul (.var 0) (.const 1)) (.mul (.const 0) (.var 1))) (.var 1))
    (e₂ := .mul (.var 0) (.mul (.var 1) (.const 1))) rfl

theorem zero_add (a : RatQ) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_self (a : RatQ) : eq (add a (neg a)) zero := by
  unfold eq add neg zero ofInt
  let env : Nat → Int | 0 => a.num | _ => a.den
  exact zring_eq (env := env)
    (e₁ := .mul (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.var 1))) (.const 1))
    (e₂ := .mul (.const 0) (.mul (.var 1) (.var 1))) rfl

theorem mul_comm (a b : RatQ) : eq (mul a b) (mul b a) := by
  unfold eq mul
  let env : Nat → Int | 0 => a.num | 1 => a.den | 2 => b.num | _ => b.den
  exact zring_eq (env := env)
    (e₁ := .mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 1)))
    (e₂ := .mul (.mul (.var 2) (.var 0)) (.mul (.var 1) (.var 3))) rfl

theorem mul_assoc (a b c : RatQ) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul
  let env : Nat → Int
    | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
  exact zring_eq (env := env)
    (e₁ := .mul (.mul (.mul (.var 0) (.var 2)) (.var 4)) (.mul (.var 1) (.mul (.var 3) (.var 5))))
    (e₂ := .mul (.mul (.var 0) (.mul (.var 2) (.var 4))) (.mul (.mul (.var 1) (.var 3)) (.var 5))) rfl

theorem mul_one (a : RatQ) : eq (mul a one) a := by
  unfold eq mul one ofInt
  let env : Nat → Int | 0 => a.num | _ => a.den
  exact zring_eq (env := env)
    (e₁ := .mul (.mul (.var 0) (.const 1)) (.var 1))
    (e₂ := .mul (.var 0) (.mul (.var 1) (.const 1))) rfl

theorem one_mul (a : RatQ) : eq (mul one a) a :=
  eq_trans (mul_comm one a) (mul_one a)

theorem mul_add (a b c : RatQ) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  let env : Nat → Int
    | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
  exact zring_eq (env := env)
    (e₁ := .mul (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))
                (.mul (.mul (.var 1) (.var 3)) (.mul (.var 1) (.var 5))))
    (e₂ := .mul (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 5)))
                      (.mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))))
                (.mul (.var 1) (.mul (.var 3) (.var 5)))) rfl

theorem add_mul (a b c : RatQ) : eq (mul (add a b) c) (add (mul a c) (mul b c)) := by
  unfold eq mul add
  let env : Nat → Int
    | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
  exact zring_eq (env := env)
    (e₁ := .mul (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) (.var 4))
                (.mul (.mul (.var 1) (.var 5)) (.mul (.var 3) (.var 5))))
    (e₂ := .mul (.add (.mul (.mul (.var 0) (.var 4)) (.mul (.var 3) (.var 5)))
                      (.mul (.mul (.var 2) (.var 4)) (.mul (.var 1) (.var 5))))
                (.mul (.mul (.var 1) (.var 3)) (.var 5))) rfl

/-! ## Positivity, Monotonicity & Stern-Brocot Mediant Interpolation -/

theorem nonneg_iff_num_nonneg (a : RatQ) : le zero a ↔ (0 : Int) ≤ a.num := by
  unfold le zero ofInt
  rw [zzero_mul, zmul_one]

theorem pos_iff_num_pos (a : RatQ) : lt zero a ↔ (0 : Int) < a.num := by
  unfold lt zero ofInt
  rw [zzero_mul, zmul_one]

theorem sq_nonneg (a : RatQ) : le zero (sq a) :=
  (nonneg_iff_num_nonneg (sq a)).mpr (zsq_nonneg a.num)

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) :=
  (nonneg_iff_num_nonneg (mul a b)).mpr
    (znonneg_mul ((nonneg_iff_num_nonneg a).mp ha) ((nonneg_iff_num_nonneg b).mp hb))

theorem mul_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) :=
  (pos_iff_num_pos (mul a b)).mpr
    (zpos_mul ((pos_iff_num_pos a).mp ha) ((pos_iff_num_pos b).mp hb))

theorem add_le_add {a b c d : RatQ} (h1 : le a b) (h2 : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  apply zle_of_nonneg_diff
  have hdiff :
      (b.num * d.den + d.num * b.den) * (a.den * c.den) -
      (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (c.den * d.den) * (b.num * a.den - a.num * b.den) +
      (a.den * b.den) * (d.num * c.den - c.num * d.den) := by
    let env : Nat → Int
      | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den
      | 4 => c.num | 5 => c.den | 6 => d.num | _ => d.den
    exact zring_eq (env := env)
      (e₁ := .sub
        (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 6) (.var 3))) (.mul (.var 1) (.var 5)))
        (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 4) (.var 1))) (.mul (.var 3) (.var 7))))
      (e₂ := .add
        (.mul (.mul (.var 5) (.var 7)) (.sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))))
        (.mul (.mul (.var 1) (.var 3)) (.sub (.mul (.var 6) (.var 5)) (.mul (.var 4) (.var 7))))) rfl
  rw [hdiff]
  exact znonneg_add
    (znonneg_mul (zle_of_lt (zpos_mul c.den_pos d.den_pos)) (znonneg_diff_of_le h1))
    (znonneg_mul (zle_of_lt (zpos_mul a.den_pos b.den_pos)) (znonneg_diff_of_le h2))

/-- Stern-Brocot left mediant strict inequality: `a < b → a < mediant a b`. -/
theorem lt_mediant {a b : RatQ} (h : lt a b) : lt a (mediant a b) := by
  unfold lt mediant at *
  apply zlt_of_sub_pos
  have hd : (a.num + b.num) * a.den - a.num * (a.den + b.den) = b.num * a.den - a.num * b.den := by
    let env : Nat → Int | 0 => a.num | 1 => a.den | 2 => b.num | _ => b.den
    exact zring_eq (env := env)
      (e₁ := .sub (.mul (.add (.var 0) (.var 2)) (.var 1)) (.mul (.var 0) (.add (.var 1) (.var 3))))
      (e₂ := .sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))) rfl
  rw [hd]
  exact zsub_pos_of_lt h

/-- Stern-Brocot right mediant strict inequality: `a < b → mediant a b < b`. -/
theorem mediant_lt {a b : RatQ} (h : lt a b) : lt (mediant a b) b := by
  unfold lt mediant at *
  apply zlt_of_sub_pos
  have hd : b.num * (a.den + b.den) - (a.num + b.num) * b.den = b.num * a.den - a.num * b.den := by
    let env : Nat → Int | 0 => a.num | 1 => a.den | 2 => b.num | _ => b.den
    exact zring_eq (env := env)
      (e₁ := .sub (.mul (.var 2) (.add (.var 1) (.var 3))) (.mul (.add (.var 0) (.var 2)) (.var 3)))
      (e₂ := .sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))) rfl
  rw [hd]
  exact zsub_pos_of_lt h

end RatQ

end CoreInit
