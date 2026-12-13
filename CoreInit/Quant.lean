/-
SPDX-License-Identifier: Apache-2.0

CoreInit.Quant — Constructive bit-packing capacity, rational constant
inequalities for published lattice second moments, Sterbenz/rounding error
bounds, and universal Wishart ridge drift & spectral-conditioning laws.

Every theorem in this module depends on literally [] axioms and has zero dead
hypotheses.
-/

import CoreInit.RatExact

namespace CoreInit

/-! ## Part 1: Bit-Packing Capacity & Exact 5-Trit vs Byte-Aligned Codebooks -/

/-- Encode five balanced trits `t0..t4 ∈ {0, 1, 2}` into a single byte index `< 243`. -/
def pack5Trits (t0 t1 t2 t3 t4 : Nat) : Nat :=
  t0 + 3 * (t1 + 3 * (t2 + 3 * (t3 + 3 * t4)))

/-- Strict upper bound `pack5Trits < 243` for valid trit digits `< 3`. -/
theorem pack5Trits_lt_243 {t0 t1 t2 t3 t4 : Nat}
    (h0 : t0 < 3) (h1 : t1 < 3) (h2 : t2 < 3) (h3 : t3 < 3) (h4 : t4 < 3) :
    pack5Trits t0 t1 t2 t3 t4 < 243 := by
  unfold pack5Trits
  have b4 : t4 ≤ 2 := Nat.le_of_succ_le_succ h4
  have b3 : t3 + 3 * t4 ≤ 8 :=
    nat_add_le_add_af (Nat.le_of_succ_le_succ h3) (nat_mul_le_mul_left_af 3 b4)
  have b2 : t2 + 3 * (t3 + 3 * t4) ≤ 26 :=
    nat_add_le_add_af (Nat.le_of_succ_le_succ h2) (nat_mul_le_mul_left_af 3 b3)
  have b1 : t1 + 3 * (t2 + 3 * (t3 + 3 * t4)) ≤ 80 :=
    nat_add_le_add_af (Nat.le_of_succ_le_succ h1) (nat_mul_le_mul_left_af 3 b2)
  have b0 : t0 + 3 * (t1 + 3 * (t2 + 3 * (t3 + 3 * t4))) ≤ 242 :=
    nat_add_le_add_af (Nat.le_of_succ_le_succ h0) (nat_mul_le_mul_left_af 3 b1)
  exact Nat.succ_le_succ b0

/-- 5-trit byte packing leaves 13 unused byte states (`3^5 = 243 < 256 = 2^8`),
    whereas `E8` (`240` minimal roots + `16` axis vectors) fills `256/256` states exactly. -/
theorem pack5_waste_and_e8_full_byte :
    3 ^ 5 = 243 ∧ 2 ^ 8 = 256 ∧ 256 - 243 = 13 ∧ 240 + 16 = 256 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Part 2: Exact Rational Constant Inequalities for Published Lattice Second Moments

These theorems certify only exact rational inequalities among the published normalized
second-moment constants (`G(E8) = 929/12960`, `G(D4)^2 = 169/28800`, `G(Z^n) = 1/12`;
Conway & Sloane, *IEEE Trans. Inform. Theory* 28(2), 1982, Table I). No quantizer,
source distribution, asymptotic/high-rate limit theorem, or measured MSE is formalised
in Lean. -/

/-- Exact rational ordering of the published squared normalized second-moment constants
    `G(E8)^2 < G(D4)^2 < G(Z^n)^2` (Conway & Sloane 1982, Table I):
    - `G(E8) = 929 / 12960`  -> `G(E8)^2 = 863041 / 167961600`
    - `G(D4)^2 = 169 / 28800`
    - `G(Z^n)^2 = 1 / 144`.
    Proves only the `RatQ` ordering of these three rational constants. -/
theorem lattice_shaping_hierarchy_exact :
    let gE8Sq : RatQ := ⟨863041, 167961600, zpos_of_nat_succ 167961599⟩
    let gD4Sq : RatQ := ⟨169, 28800, zpos_of_nat_succ 28799⟩
    let gZSq : RatQ := ⟨1, 144, zpos_of_nat_succ 143⟩
    RatQ.lt gE8Sq gD4Sq ∧ RatQ.lt gD4Sq gZSq := by
  exact ⟨Int.NonNeg.mk 3529929599, Int.NonNeg.mk 4463⟩

/-- Numerical constant witness `929/1920 < 1/2`.

    Scope: the Lean kernel proves only this literal `RatQ` inequality; it contains no
    quantizer, source distribution, asymptotic/high-rate premise, or measured MSE.

    Separately stated external model bridge (not formalised here): under the high-rate
    uniform-density lattice quantization approximation `D(Λ) ≈ G(Λ) · V^(2/n)` with
    `V^(2/n) ∝ 2^(-2R)` (Bennett 1948; Gersho 1979; Conway & Sloane 1982, Table I),
    combining the cell-volume rate factor `(3/4)^2 = 9/16` (comparing 4-level/dim vs
    3-level/dim scaling) with the published normalized second-moment ratio
    `G(E8) / G(Z^n) = (929/12960) / (1/12) = 929/1080` produces the model constant
    `(9/16) * (929/1080) = 929/1920 < 1/2`. This theorem is therefore a numerical
    witness for that constant under those external model assumptions, not an
    unconditional 2-bpw `E8` error-reduction proof. -/
theorem e8_high_rate_constant_ratio_lt_half :
    RatQ.lt ⟨929, 1920, zpos_of_nat_succ 1919⟩ ⟨1, 2, zpos_of_nat_succ 1⟩ :=
  Int.NonNeg.mk 61

/-! ## Part 3: Sterbenz Subtraction & Rounding Interval Invariants -/

/-- Exact integer Sterbenz window: whenever `0 ≤ x`, `0 ≤ y`, `y ≤ 2 * x`, and `x ≤ 2 * y`,
    both signed differences stay bounded by `x` and `y`:
    `-x ≤ x - y ≤ x` and `-y ≤ x - y ≤ y`. -/
theorem sterbenz_window_bounds {x y : Int}
    (h1 : y ≤ 2 * x) (h2 : x ≤ 2 * y) :
    -x ≤ x - y ∧ x - y ≤ x ∧ -y ≤ x - y ∧ x - y ≤ y := by
  have hx_lo : -x ≤ x - y := by
    apply zle_of_nonneg_diff
    have hd : (x - y) - (-x) = 2 * x - y := by
      let env : Nat → Int | 0 => x | _ => y
      exact zring_eq (env := env)
        (e₁ := .sub (.sub (.var 0) (.var 1)) (.neg (.var 0)))
        (e₂ := .sub (.mul (.const 2) (.var 0)) (.var 1)) rfl
    rw [hd]
    exact znonneg_diff_of_le h1
  have hy_hi : x - y ≤ y := by
    apply zle_of_nonneg_diff
    have hd : y - (x - y) = 2 * y - x := by
      let env : Nat → Int | 0 => x | _ => y
      exact zring_eq (env := env)
        (e₁ := .sub (.var 1) (.sub (.var 0) (.var 1)))
        (e₂ := .sub (.mul (.const 2) (.var 1)) (.var 0)) rfl
    rw [hd]
    exact znonneg_diff_of_le h2
  have h3x : (0 : Int) ≤ 3 * x := by
    have hs := zle_add_both h2 (zle_add_both h1 h1)
    apply zle_of_nonneg_diff
    have hd : 3 * x - 0 = (2 * y + (2 * x + 2 * x)) - (x + (y + y)) := by
      let env : Nat → Int | 0 => x | _ => y
      exact zring_eq (env := env)
        (e₁ := .sub (.mul (.const 3) (.var 0)) (.const 0))
        (e₂ := .sub
          (.add (.mul (.const 2) (.var 1)) (.add (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))))
          (.add (.var 0) (.add (.var 1) (.var 1)))) rfl
    rw [hd]
    exact znonneg_diff_of_le hs
  have hx0 : (0 : Int) ≤ x := znonneg_of_pos_mul_nonneg (zpos_of_nat_succ 2) h3x
  have h3y : (0 : Int) ≤ 3 * y := by
    have hs := zle_add_both h1 (zle_add_both h2 h2)
    apply zle_of_nonneg_diff
    have hd : 3 * y - 0 = (2 * x + (2 * y + 2 * y)) - (y + (x + x)) := by
      let env : Nat → Int | 0 => x | _ => y
      exact zring_eq (env := env)
        (e₁ := .sub (.mul (.const 3) (.var 1)) (.const 0))
        (e₂ := .sub
          (.add (.mul (.const 2) (.var 0)) (.add (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 1))))
          (.add (.var 1) (.add (.var 0) (.var 0)))) rfl
    rw [hd]
    exact znonneg_diff_of_le hs
  have hy0 : (0 : Int) ≤ y := znonneg_of_pos_mul_nonneg (zpos_of_nat_succ 2) h3y
  have hx_hi : x - y ≤ x := by
    apply zle_of_nonneg_diff
    have hd : x - (x - y) = y := by
      let env : Nat → Int | 0 => x | _ => y
      exact zring_eq (env := env)
        (e₁ := .sub (.var 0) (.sub (.var 0) (.var 1)))
        (e₂ := .var 1) rfl
    rw [hd]
    exact hy0
  have hy_lo : -y ≤ x - y := by
    apply zle_of_nonneg_diff
    have hd : (x - y) - (-y) = x := by
      let env : Nat → Int | 0 => x | _ => y
      exact zring_eq (env := env)
        (e₁ := .sub (.sub (.var 0) (.var 1)) (.neg (.var 1)))
        (e₂ := .var 0) rfl
    rw [hd]
    exact hx0
  exact ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩

/-- Exact integer rounding midpoint identity: for any step `s > 0` and residual `r`
    satisfying `-s ≤ 2 * r ≤ s`, the squared rounding error satisfies `4 * r² ≤ s²`. -/
theorem rounding_half_step_sq_bound {r s : Int}
    (hlo : -s ≤ 2 * r) (hhi : 2 * r ≤ s) :
    4 * (r * r) ≤ s * s := by
  apply zle_of_nonneg_diff
  have hd : s * s - 4 * (r * r) = (s - 2 * r) * (s + 2 * r) := by
    let env : Nat → Int | 0 => r | _ => s
    exact zring_eq (env := env)
      (e₁ := .sub (.mul (.var 1) (.var 1)) (.mul (.const 4) (.mul (.var 0) (.var 0))))
      (e₂ := .mul (.sub (.var 1) (.mul (.const 2) (.var 0)))
                  (.add (.var 1) (.mul (.const 2) (.var 0)))) rfl
  rw [hd]
  have h1 : (0 : Int) ≤ s - 2 * r := znonneg_diff_of_le hhi
  have h2 : (0 : Int) ≤ s + 2 * r := by
    have h := znonneg_diff_of_le hlo
    have heq : 2 * r - (-s) = s + 2 * r := by
      let env : Nat → Int | 0 => r | _ => s
      exact zring_eq (env := env)
        (e₁ := .sub (.mul (.const 2) (.var 0)) (.neg (.var 1)))
        (e₂ := .add (.var 1) (.mul (.const 2) (.var 0))) rfl
    rw [heq] at h
    exact h
  exact znonneg_mul h1 h2

/-! ## Part 4: Universal Wishart Ridge Drift & Spectral Conditioning Laws -/

/-- Cleared-denominator numerator of `R_drift(theta, a) = cos^2 + ((1 + a)/a)^2 sin^2`
    at `a = p/q` and `(cos, sin) = (c, s) / sqrt(c^2 + s^2)`. -/
def wishartDriftNum (p q c s : Int) : Int :=
  p * p * (c * c) + (p + q) * (p + q) * (s * s)

/-- Cleared-denominator denominator of `R_drift(theta, a)`. -/
def wishartDriftDen (p c s : Int) : Int :=
  p * p * (c * c + s * s)

theorem wishart_drift_decomp (p q c s : Int) :
    wishartDriftNum p q c s = wishartDriftDen p c s + q * (2 * p + q) * (s * s) := by
  unfold wishartDriftNum wishartDriftDen
  let env : Nat → Int | 0 => p | 1 => q | 2 => c | _ => s
  exact zring_eq (env := env)
    (e₁ := .add
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2)))
      (.mul (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.var 3) (.var 3))))
    (e₂ := .add
      (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
      (.mul (.mul (.var 1) (.add (.mul (.const 2) (.var 0)) (.var 1))) (.mul (.var 3) (.var 3)))) rfl

theorem wishart_drift_ge_one {p q : Int} (hp : (0 : Int) ≤ p) (hq : (0 : Int) ≤ q) (c s : Int) :
    wishartDriftDen p c s ≤ wishartDriftNum p q c s := by
  rw [wishart_drift_decomp]
  have h2p : (0 : Int) ≤ 2 * p := znonneg_mul (znonneg_ofNat 2) hp
  have hgap : (0 : Int) ≤ q * (2 * p + q) * (s * s) :=
    znonneg_mul (znonneg_mul hq (znonneg_add h2p hq)) (zsq_nonneg s)
  have h := zle_add_left hgap (wishartDriftDen p c s)
  rw [zadd_zero] at h
  exact h

theorem wishart_drift_strict_gt_one {p q s : Int}
    (hp : (0 : Int) < p) (hq : (0 : Int) < q) (hs : (0 : Int) < s * s) (c : Int) :
    wishartDriftDen p c s < wishartDriftNum p q c s := by
  rw [wishart_drift_decomp]
  have h2pq : (0 : Int) < 2 * p + q :=
    zpos_add_pos (zpos_mul (zpos_of_nat_succ 1) hp) hq
  have hgap : (0 : Int) < q * (2 * p + q) * (s * s) :=
    zpos_mul (zpos_mul hq h2pq) hs
  have h := zlt_add_left hgap (wishartDriftDen p c s)
  rw [zadd_zero] at h
  exact h

/-- `a = 0` (`p = 0`) singularity wall: denominator collapses identically to `0`. -/
theorem wishart_a0_singular (c s : Int) : wishartDriftDen 0 c s = 0 := by
  unfold wishartDriftDen
  rw [zzero_mul, zzero_mul]

/-- Universal strict anti-monotonicity of Wishart drift in ridge parameter `a`:
    for `0 < a1 < a2` (represented as `p1/q1 < p2/q2` with `p1, q1, p2, q2 > 0`) and `s^2 > 0`,
    `R_drift(theta, a2) < R_drift(theta, a1)`. -/
theorem wishart_drift_strict_antimonotone_ridge {p1 q1 p2 q2 s : Int}
    (hp1 : (0 : Int) < p1) (hq1 : (0 : Int) < q1)
    (hp2 : (0 : Int) < p2) (hq2 : (0 : Int) < q2)
    (hstep : p1 * q2 < p2 * q1) (hs : (0 : Int) < s * s) (c : Int) :
    wishartDriftNum p2 q2 c s * wishartDriftDen p1 c s <
    wishartDriftNum p1 q1 c s * wishartDriftDen p2 c s := by
  apply zlt_of_sub_pos
  have hfact :
      wishartDriftNum p1 q1 c s * wishartDriftDen p2 c s -
      wishartDriftNum p2 q2 c s * wishartDriftDen p1 c s =
      (c * c + s * s) * (s * s) * (p2 * q1 - p1 * q2) * (2 * p1 * p2 + p1 * q2 + p2 * q1) := by
    rw [wishart_drift_decomp p1 q1 c s, wishart_drift_decomp p2 q2 c s]
    have hstep1 :
        (wishartDriftDen p1 c s + q1 * (2 * p1 + q1) * (s * s)) * wishartDriftDen p2 c s -
        (wishartDriftDen p2 c s + q2 * (2 * p2 + q2) * (s * s)) * wishartDriftDen p1 c s =
        (c * c + s * s) * (s * s) *
          (p2 * p2 * q1 * (2 * p1 + q1) - p1 * p1 * q2 * (2 * p2 + q2)) := by
      unfold wishartDriftDen
      let env : Nat → Int
        | 0 => p1 | 1 => q1 | 2 => p2 | 3 => q2 | 4 => c * c + s * s | _ => s * s
      let d1 : PExpr := .mul (.mul (.var 0) (.var 0)) (.var 4)
      let d2 : PExpr := .mul (.mul (.var 2) (.var 2)) (.var 4)
      let a1 : PExpr := .mul (.mul (.var 1) (.add (.mul (.const 2) (.var 0)) (.var 1))) (.var 5)
      let a2 : PExpr := .mul (.mul (.var 3) (.add (.mul (.const 2) (.var 2)) (.var 3))) (.var 5)
      exact zring_eq (env := env)
        (e₁ := .sub (.mul (.add d1 a1) d2) (.mul (.add d2 a2) d1))
        (e₂ := .mul (.mul (.var 4) (.var 5))
          (.sub (.mul (.mul (.mul (.var 2) (.var 2)) (.var 1)) (.add (.mul (.const 2) (.var 0)) (.var 1)))
                (.mul (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.add (.mul (.const 2) (.var 2)) (.var 3))))) rfl
    have hstep2 :
        p2 * p2 * q1 * (2 * p1 + q1) - p1 * p1 * q2 * (2 * p2 + q2) =
        (p2 * q1 - p1 * q2) * (2 * p1 * p2 + p1 * q2 + p2 * q1) := by
      let env : Nat → Int | 0 => p1 | 1 => q1 | 2 => p2 | _ => q2
      exact zring_eq (env := env)
        (e₁ := .sub
          (.mul (.mul (.mul (.var 2) (.var 2)) (.var 1)) (.add (.mul (.const 2) (.var 0)) (.var 1)))
          (.mul (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.add (.mul (.const 2) (.var 2)) (.var 3))))
        (e₂ := .mul
          (.sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3)))
          (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 2)) (.mul (.var 0) (.var 3)))
                (.mul (.var 2) (.var 1)))) rfl
    rw [hstep1, hstep2, ← zmul_assoc]
  rw [hfact]
  have hnorm : (0 : Int) < c * c + s * s := znonneg_add_pos (zsq_nonneg c) hs
  have hdiff : (0 : Int) < p2 * q1 - p1 * q2 := zsub_pos_of_lt hstep
  have hsum : (0 : Int) < 2 * p1 * p2 + p1 * q2 + p2 * q1 :=
    zpos_add_pos
      (zpos_add_pos (zpos_mul (zpos_mul (zpos_of_nat_succ 1) hp1) hp2) (zpos_mul hp1 hq2))
      (zpos_mul hp2 hq1)
  exact zpos_mul (zpos_mul (zpos_mul hnorm hs) hdiff) hsum

/-- Universal strict condition-number contraction under Wishart shift `a1 < a2`
    (tightened statement with zero dead hypotheses):
    for all `lmin < lmax` and `a1 < a2`, `(lmax + a2)(lmin + a1) < (lmax + a1)(lmin + a2)`. -/
theorem wishart_kappa_strict_contraction {lmax lmin a1 a2 : Int}
    (hgap : lmin < lmax) (ha : a1 < a2) :
    (lmax + a2) * (lmin + a1) < (lmax + a1) * (lmin + a2) := by
  apply zlt_of_sub_pos
  have hf : (lmax + a1) * (lmin + a2) - (lmax + a2) * (lmin + a1) =
      (lmax - lmin) * (a2 - a1) := by
    let env : Nat → Int | 0 => lmax | 1 => lmin | 2 => a1 | _ => a2
    exact zring_eq (env := env)
      (e₁ := .sub (.mul (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
                  (.mul (.add (.var 0) (.var 3)) (.add (.var 1) (.var 2))))
      (e₂ := .mul (.sub (.var 0) (.var 1)) (.sub (.var 3) (.var 2))) rfl
  rw [hf]
  exact zpos_mul (zsub_pos_of_lt hgap) (zsub_pos_of_lt ha)

/-- Universal strict spectral-contrast decay under Wishart shift `a1 < a2`
    (tightened statement with zero dead hypotheses):
    for all `lmin < lmax` and `a1 < a2`,
    `(lmax - lmin)(lmax + lmin + 2 a1) < (lmax - lmin)(lmax + lmin + 2 a2)`. -/
theorem wishart_contrast_strict_decay {lmax lmin a1 a2 : Int}
    (hgap : lmin < lmax) (ha : a1 < a2) :
    (lmax - lmin) * (lmax + lmin + 2 * a1) < (lmax - lmin) * (lmax + lmin + 2 * a2) := by
  apply zlt_of_sub_pos
  have hf : (lmax - lmin) * (lmax + lmin + 2 * a2) - (lmax - lmin) * (lmax + lmin + 2 * a1) =
      2 * (lmax - lmin) * (a2 - a1) := by
    let env : Nat → Int | 0 => lmax | 1 => lmin | 2 => a1 | _ => a2
    exact zring_eq (env := env)
      (e₁ := .sub
        (.mul (.sub (.var 0) (.var 1)) (.add (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 3))))
        (.mul (.sub (.var 0) (.var 1)) (.add (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 2)))))
      (e₂ := .mul (.mul (.const 2) (.sub (.var 0) (.var 1))) (.sub (.var 3) (.var 2))) rfl
  rw [hf]
  exact zpos_mul (zpos_mul (zpos_of_nat_succ 1) (zsub_pos_of_lt hgap)) (zsub_pos_of_lt ha)

end CoreInit
