/-
SPDX-License-Identifier: Apache-2.0

CoreInit.NatArith — Constructive zero-axiom `Nat` ring, subtraction, cancellation,
and order primitives for Pure-Init Lean 4.36.0.

Every theorem in this module depends on literally [] axioms (zero propext,
zero Classical.choice, zero Quot.sound, zero sorryAx).
-/

namespace CoreInit

/-- Two-argument congruence helper (zero axioms). -/
theorem congrArg2 {α β γ : Sort _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  cases ha
  cases hb
  rfl

/-! ## Constructive `Nat` Addition & Multiplication -/

theorem nat_add_zero (n : Nat) : n + 0 = n := rfl

theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

theorem nat_add_succ (a b : Nat) : a + (b + 1) = (a + b) + 1 := rfl

theorem nat_succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (nat_zero_add a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (nat_add_comm a b)) (nat_succ_add b a).symm

theorem nat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← nat_add_assoc k b l, nat_add_comm k b, nat_add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [nat_add_assoc a k (b + l), nat_add_mid_swap k b l, ← nat_add_assoc a b (k + l)]

theorem nat_mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem nat_zero_mul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => nat_zero_mul n

theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem nat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [nat_succ_mul a b]
    change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    apply congrArg Nat.succ
    rw [nat_add_assoc, nat_add_comm b a, ← nat_add_assoc]

theorem nat_mul_comm (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (nat_zero_mul a).symm
  | b + 1 => by
    change a * b + a = (b + 1) * a
    rw [nat_mul_comm a b, nat_succ_mul]

theorem nat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_mul_add a b c, nat_add_assoc]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm (a + b) c, nat_mul_add c a b, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc_af (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc_af a b c, nat_mul_add]

theorem nat_mul_one (a : Nat) : a * 1 = a := nat_zero_add a

theorem nat_one_mul (a : Nat) : 1 * a = a := by
  rw [nat_mul_comm 1 a]
  exact nat_mul_one a

theorem nat_two_mul_af (n : Nat) : 2 * n = n + n := by
  rw [nat_succ_mul 1 n, nat_one_mul]

theorem nat_pow_zero_af (n : Nat) : n ^ 0 = 1 := rfl

theorem nat_pow_succ_af (n k : Nat) : n ^ (k + 1) = n ^ k * n := rfl

/-! ## Constructive `Nat` Subtraction & Cancellation -/

theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by
    change Nat.pred (0 - n) = 0
    rw [nat_zero_sub n]
    rfl

theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => by
    change Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b)
    rw [nat_succ_sub_succ a b]

theorem nat_add_sub_cancel_af (a : Nat) : ∀ b : Nat, a + b - b = a
  | 0 => rfl
  | b + 1 => by
    change ((a + b) + 1) - (b + 1) = a
    rw [nat_succ_sub_succ]
    exact nat_add_sub_cancel_af a b

theorem nat_sub_self (a : Nat) : a - a = 0 := by
  have h := nat_add_sub_cancel_af 0 a
  rw [nat_zero_add] at h
  exact h

theorem nat_add_left_cancel_af : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => by
    rw [nat_zero_add b, nat_zero_add c] at h
    exact h
  | a + 1, b, c, h => by
    rw [nat_succ_add a b, nat_succ_add a c] at h
    exact nat_add_left_cancel_af (Nat.succ.inj h)

theorem nat_add_right_cancel_af {a b k : Nat} (h : a + k = b + k) : a = b := by
  rw [nat_add_comm a k, nat_add_comm b k] at h
  exact nat_add_left_cancel_af h

theorem nat_add_sub_of_le_af : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => nat_zero_add b
  | a + 1, 0, h => False.elim (Nat.not_lt_zero a h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ, nat_succ_add]
    exact congrArg Nat.succ (nat_add_sub_of_le_af (Nat.le_of_succ_le_succ h))

theorem nat_sub_add_cancel_af {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  rw [nat_add_comm, nat_add_sub_of_le_af h]

theorem nat_sub_le_af : ∀ (a b : Nat), a - b ≤ a
  | a, 0 => Nat.le_refl a
  | 0, b + 1 => by
    rw [nat_zero_sub]
    exact Nat.le_refl 0
  | a + 1, b + 1 => by
    rw [nat_succ_sub_succ]
    exact Nat.le_trans (nat_sub_le_af a b) (Nat.le_succ a)

/-! ## Constructive `Nat` Order & Monotonicity -/

theorem nat_lt_or_ge_af : ∀ (a b : Nat), a < b ∨ b ≤ a
  | 0, 0 => Or.inr (Nat.le_refl 0)
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
    match nat_lt_or_ge_af a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem nat_le_of_add_le_add_left_af : ∀ {k a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, a, b, h => by
    rw [nat_zero_add a, nat_zero_add b] at h
    exact h
  | k + 1, a, b, h => by
    rw [nat_succ_add k a, nat_succ_add k b] at h
    exact nat_le_of_add_le_add_left_af (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_right_af {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  rw [nat_add_comm a k, nat_add_comm b k] at h
  exact nat_le_of_add_le_add_left_af h

theorem nat_add_le_add_af {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_mul_le_mul_left_af : ∀ (k : Nat) {a b : Nat}, a ≤ b → k * a ≤ k * b
  | 0, a, b, _ => by
    rw [nat_zero_mul a, nat_zero_mul b]
    exact Nat.le_refl 0
  | k + 1, a, b, h => by
    rw [nat_succ_mul k a, nat_succ_mul k b]
    exact nat_add_le_add_af (nat_mul_le_mul_left_af k h) h

theorem nat_mul_le_mul_right_af (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [nat_mul_comm a k, nat_mul_comm b k]
  exact nat_mul_le_mul_left_af k h

theorem nat_mul_lt_mul_right_af {p q d : Nat} (hpq : p < q) (hd : 0 < d) : p * d < q * d := by
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl 0 hd)
  | succ k =>
    have h1 : p * k ≤ q * k := nat_mul_le_mul_right_af k (Nat.le_of_lt hpq)
    rw [nat_mul_succ, nat_mul_succ]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 p) (Nat.add_lt_add_left hpq (q * k))

theorem nat_mul_lt_mul_left_af {d p q : Nat} (hd : 0 < d) (hpq : p < q) : d * p < d * q := by
  rw [nat_mul_comm d p, nat_mul_comm d q]
  exact nat_mul_lt_mul_right_af hpq hd

theorem nat_lt_of_mul_lt_mul_left_af {q a b : Nat} (h : q * a < q * b) : a < b := by
  cases nat_lt_or_ge_af a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : q * b ≤ q * a := nat_mul_le_mul_left_af q hge
    exact False.elim (Nat.lt_irrefl (q * a) (Nat.lt_of_lt_of_le h hle))

theorem nat_le_of_mul_le_mul_right_pos_af {c a b : Nat} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  cases nat_lt_or_ge_af b a with
  | inl hlt =>
    have hstrict : b * c < a * c := nat_mul_lt_mul_right_af hlt hc
    exact False.elim (Nat.lt_irrefl (b * c) (Nat.lt_of_lt_of_le hstrict h))
  | inr hle => exact hle

theorem nat_mul_right_cancel_pos_af {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  Nat.le_antisymm
    (nat_le_of_mul_le_mul_right_pos_af hc (Nat.le_of_eq h))
    (nat_le_of_mul_le_mul_right_pos_af hc (Nat.le_of_eq h.symm))

theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d : Nat, b = a + d :=
  ⟨b - a, (nat_add_sub_of_le_af h).symm⟩

end CoreInit
