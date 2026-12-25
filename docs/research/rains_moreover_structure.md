# Rains' "Moreover", structural part: what complementary slackness gives

Status: **an answer to the question, not a proof for every `t`.** Paper only, about one hour.

**Source.** Rains, quant-ph/9611001 (v2), Theorem 15: "Moreover, any ((6m − 1, K, 2m + 1)) is the
even subcode of a ((6m − 1, 1, 2m + 1)) (in particular, K = 2)."

The count (`K ≤ 2`) is proved for every `t` (`rains_moreover_every_t.md`; Lean:
`QCode.not_distGE_of_card_eq_six_mul_sub_one`). This note asks whether the shadow linear program
also gives the structure.

## 1. What complementary slackness can give: purity and evenness

Fix `n = 6t − 1`, `d = 2t + 1` and `K = 2`. A dual vector `(wB, wS)` with the following properties
forces every feasible enumerator to vanish on `Z = {i ≥ 1 : i odd or i ≤ 2t}`:
- (L1) `wB_j ≤ 0` for `j ≥ d`;
- (L2) `wS ≥ 0`;
- `w_0 = 0`, `w ≥ 0`, and `w_i > 0` on `Z`.

The reason is that `∑_{i ≥ 1} A_i w_i = 2^r(∑ wB (B − A) − ∑ wS S) ≤ 0` (`rains_thm15_proof.md`
§10.2). So the code is **pure** (`A_1 = … = A_{2t} = 0`) and **even** (`A_odd = 0`).

The equations `B_j = A_j` for `j ≤ 2t` then determine the remaining `A_i` (even `i ≥ 2t + 2`)
uniquely, and `S = B`. This is the most an LP argument can give: **enumerators, not operators.**

## 2. From purity and evenness to the structure, for additive codes

Let the `K = 2` code be a stabilizer code with stabilizer `S` (`n − 1` generators) and normalizer
`S^⊥ ⊃ S`, where `S^⊥/S` has 3 nontrivial classes. Suppose `S` is pure (no nonzero element of
weight `≤ 2t`) and even (every element has even weight). Then:

- **The weight parity is a homomorphism on any self-orthogonal set.** For Pauli vectors (`GF(4)`
  vectors) `x`, `y`, the identity `wt(x + y) ≡ wt(x) + wt(y) + ⟨x, y⟩ (mod 2)` holds, where
  `⟨·,·⟩` is the symplectic (trace) form: a position contributes `1` exactly when `x_i` and `y_i`
  are nonzero and different, i.e. anticommute.
- **There is an odd class.** Take representatives `x`, `y` of two classes of `S^⊥/S`, with
  `⟨x, y⟩ = 1`. If `x` and `y` both have even weight, then `x + y` has odd weight by the
  identity. So some class contains an odd-weight `x`. Since `⟨S, x⟩ = 0` and `S` is even, every
  element of `x + S` is odd.
- **The self-dual code.** `C = S ∪ (x + S)` is self-orthogonal of size `2ⁿ`, i.e. a
  `((n, 1))` stabilizer state. Its even subcode is exactly `S`.
- **Its distance.** The nonzero elements of `S` have weight `≥ 2t + 2`: they are pure and even.
  The elements of `x + S ⊆ S^⊥ \ S` have weight `≥ d = 2t + 1`. So `C` is a
  `((6t − 1, 1, 2t + 1))` code.

So **for stabilizer codes, the structural statement is equivalent to purity plus evenness**, which
is exactly what the dual of §1 forces. For **nonadditive** codes, "even subcode of a
((6m − 1, 1, 2m + 1))" has no meaning until one defines it (the index-2 subgroup construction is
additive). The LP gives only the enumerator statement, `A` even, pure, and equal to the extremal
`A*`, with `S = B`.

## 3. Does the dual of §1 exist for every `t`?

- **`t ≤ 4`: yes**, by exact LP (`rains_thm15_proof.md` §10.2, `qhb/rains_unique_dual.py`). So for
  `t ≤ 4`, every `((6t − 1, 2, 2t + 1))` code is pure and even with the unique enumerator, and
  every *stabilizer* such code is the even subcode of a `((6t − 1, 1, 2t + 1))` code.
- **Every `t`: not found.** The ansatz that gives the `K = 2` and `K = 3` certificates in closed
  form is
  `g − h = (2i − a) ∏_{k=t+1}^{3t−1}(i − 2k)`, `g + h = (2i − b) ∏_{k=t+1}^{3t−1}(i − 2k − 1)`.
  With `K = 2` at `n = 6t − 1` and `w_0 = 0`, a scan over the line `w_0 = 0` in `(a, b)`
  (step `1/6` in `a`) finds valid duals only for `t = 1`; there are none for `t = 2, …, 5`
  (scratch scan; the scan of `rains_K3_scan.py` with `K = 2`). This agrees with §10.3: a dual with
  these supports needs a wider `g + h` than a single linear factor times a product.

## 4. Answer

- Complementary slackness, with a suitable zero-objective dual, gives **purity and evenness** of
  every `((6t − 1, 2, 2t + 1))` code, hence its weight, dual and shadow enumerators (`S = B`).
- For **stabilizer** codes, purity and evenness **imply** the structural statement, by the parity
  argument of §2. So the LP route would give a full proof for additive codes.
- For **nonadditive** codes it gives only the enumerators. The structural statement itself needs a
  definition there.
- The required dual is known only for `t ≤ 4` (exact LP), and no closed-form family for every `t`
  is known. **So this is not a proof for every `t`, even for stabilizer codes.**
