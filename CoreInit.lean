/-
SPDX-License-Identifier: Apache-2.0

CoreInit — Shared Zero-Axiom Pure-Init Lean 4.36.0 Foundation Library.

Consolidates constructive `Nat`, Grothendieck difference-pair `Int` ring/order
and reflective polynomial normalization (`zring_eq`), unquotiented exact
rationals (`RatQ`), exact small-dimensional linear algebra & Schur/Wishart PSD
bounds (`Vec2`, `Vec3`, `Mat2`, `Mat3`), Farkas separation & lumpability
telescopes, and quantization/Wishart drift inequalities.

Zero Mathlib. Zero `propext`. Zero `Classical.choice`. Zero `Quot.sound`.
-/

import CoreInit.NatArith
import CoreInit.IntDiffRing
import CoreInit.RatExact
import CoreInit.LinAlg
import CoreInit.Farkas
import CoreInit.Quant
