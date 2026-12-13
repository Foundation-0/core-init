# core-init

Every time a Lean 4 repository avoids Mathlib to stay fast, self-contained, and axiom-free, it faces the same quiet trap: standard `Init` arithmetic, `omega`, `simp`, and `decide` routinely pull in `propext` and `Quot.sound`, so keeping theorems at literally `[]` axioms forces every project to rebuild the same constructive `Nat` cancellation lemmas, Grothendieck difference-pair `Int` ring, and exact-rational inequalities from scratch. Auditing sixteen Pure-`Init` Lean `4.36.0` cores across thirteen repositories surfaced `328` duplicated theorem stems (`178` shared across multiple repositories), while `427` of `2,652` public theorems in older cores silently carried `propext` and `Quot.sound`.

`core-init` factors that constructive kernel layer into one standalone, zero-Mathlib Lean `4.36.0` library (`CoreInit`) that downstream packages can depend on directly via Lake without duplicating arithmetic boilerplate or inflating their axiom footprint.

```mermaid
flowchart LR
    N["CoreInit.NatArith<br/>Constructive Nat ring, sub & order"] --> I["CoreInit.IntDiffRing<br/>Grothendieck D(p,n), Int order & zring_eq"]
    I --> R["CoreInit.RatExact<br/>Unquotiented RatQ & mediants"]
    I --> L["CoreInit.LinAlg<br/>Vec2/Vec3, Mat2/Mat3, Schur & Wishart"]
    L --> F["CoreInit.Farkas<br/>Farkas cones, Hankel & lumpability"]
    R --> Q["CoreInit.Quant<br/>Bit-packing, constant bounds & R_drift"]
    N --> P["CoreInit.PrintAxioms<br/>234/234 literal [] axioms"]
    F --> P
    Q --> P
```

## Verification Summary

All six library modules compile under `-DwarningAsError=true` with zero Mathlib dependencies, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, independent fresh kernel checking (`leanchecker --fresh CoreInit`), and live kernel proof-DAG auditing via [`Foundation-0/verge`](https://github.com/Foundation-0/verge).

| Module | Primary Responsibility | Deduplicated Families | Axioms |
| :--- | :--- | :--- | :---: |
| `CoreInit.NatArith` | Constructive `Nat` ring, subtraction, cancellation, and monotonicity (`nat_add_mul_af`, `nat_add_sub_of_le_af`, `nat_lt_or_ge_af`, `nat_mul_assoc_af`) | Verbatim 5-repository `nat_*_af` bootstrap | `[]` |
| `CoreInit.IntDiffRing` | Grothendieck difference-pair `D p n := Int.subNatNat p n` (`int_eq_D`, `d_add`, `d_neg`, `d_mul`, `d_decomp`), full `Int` ring/order/squares/AM-GM, and reflective multivariate polynomial normaliser `zring_eq` | 4-repository `d_*` cluster + `zring_eq` normaliser | `[]` |
| `CoreInit.RatExact` | Unquotiented exact rationals (`RatQ` with `0 < den`), cross-multiplied `eq`/`le`/`lt`, ring laws, scaling invariance, and Stern–Brocot mediant interpolation | Cross-multiplied exact-$\mathbb{Q}$ & Farey/Brocot bounds | `[]` |
| `CoreInit.LinAlg` | `Vec2`/`Vec3`/`Mat2`/`Mat3`, exact dot products, 2D/3D Lagrange & Cauchy–Schwarz, multiplicative `det`, unimodular closure, 2×2 Schur PSD criterion, 2×2/3×3 Wishart SPD bounds, planar Cayley–Menger | Small-dim Gram, Schur, unimodular & Cayley–Menger cores | `[]` |
| `CoreInit.Farkas` | Constructive Farkas infeasibility certificates (`List`, 2D, 3D), 2-point Hankel/Stieltjes moment positivity, and inhomogeneous coarse-graining lumpability telescope inequality | Positivity-cone, Hankel & RG/Markov telescope bounds | `[]` |
| `CoreInit.Quant` | 5-trit vs 256-state byte packing, exact rational constant inequalities for published lattice second moments ($G(E_8)^2 < G(D_4)^2 < G(\mathbb{Z}^n)^2$ and the numerical witness `929/1920 < 1/2`, with the high-rate model bridge stated separately outside Lean), Sterbenz window & rounding bounds, universal Wishart drift $R_{\mathrm{drift}}(\theta, a)$ & tightened $\kappa$/contrast inequalities | Bit-packing, Sterbenz, rational constant & Wishart drift laws | `[]` |

Live `Verge` kernel audit over compiled `CoreInit` (`.olean` environment, `LEAN_NUM_THREADS=1`):

- **User theorems:** `253` total (`234` public + `19` private), **`253/253` (`100%`) literally `[]` axioms** (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`).
- **Hypothesis tightness:** **`0/199` dead `Prop` hypotheses** and **`0/751` unused value binders**.
- **Proof-DAG compression:** `16.061x` intra-proof DAG sharing (`632,161 / 39,360` nodes) and **`1,132.443x` Extended-Frege inter-theorem lemma reuse** (`23,255,857 / 20,536`, led by `CoreInit.zring_eq` across `41` theorems and peaking at `CoreInit.RatQ.lt_trans` at `1,413,209 / 24`).
- **Compiler-synthesised auxiliaries:** As in Lean `4.36.0` generally, `structure`/`inductive` elaboration emits `11` unused `*.injEq` lemmas that depend on `propext`; none are referenced by any user theorem in `CoreInit`.

## Consuming via Lake

Add `core-init` to a downstream `lakefile.toml` targeting `leanprover/lean4:v4.36.0`:

```toml
[[require]]
name = "CoreInit"
git = "https://github.com/Foundation-0/core-init"
rev = "main"
```

Then import either the umbrella `import CoreInit` or individual modules such as `import CoreInit.IntDiffRing` and `import CoreInit.LinAlg`.

## Reproducing Locally

```bash
# 1. Build sequentially with warnings treated as errors
LEAN_NUM_THREADS=1 lake build

# 2. Verify 234/234 literal [] axioms across every public theorem
LEAN_NUM_THREADS=1 lake env lean CoreInit/PrintAxioms.lean

# 3. Run independent fresh kernel checking
LEAN_NUM_THREADS=1 lake env leanchecker --fresh CoreInit

# 4. Run 3x bit-exact exact-Q witness parity & Lean hygiene verifier
python3 -I -B verifications/verify_core_init.py > /tmp/ci_1.json
python3 -I -O -B verifications/verify_core_init.py > /tmp/ci_2.json
python3 -I -B -W error verifications/verify_core_init.py > /tmp/ci_3.json
cmp /tmp/ci_1.json /tmp/ci_2.json && cmp /tmp/ci_1.json /tmp/ci_3.json
```

## Boundaries

`core-init` is deliberately narrow: it targets exact discrete, algebraic, rational, and small-dimensional linear/convex certificates over Lean `Init` without Quotient types or classical choice. Real analysis, measure theory, and general-dimension spectral decomposition belong in Mathlib or specialised formalisations rather than here.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
