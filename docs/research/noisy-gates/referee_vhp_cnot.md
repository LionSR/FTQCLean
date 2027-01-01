# Referee report: the bi-entangling threshold of the noisy CNOT

Date: 2026-12-25. Reviewed:
- `docs/research/noisy-gates/vhp_cnot_numerics.md`
- `docs/research/noisy-gates/threshold_simulability_survey.md` (§1 and the side result)
- the scripts in `docs/research/scripts/vhp_cnot/`

All three are on `claude/eager-pasteur-1slsni`. The source is Virmani–Huelga–Plenio (VHP), arXiv:quant-ph/0408076v2. I quote it from the arXiv PDF, read with pdftotext.

The checks were run with my own scripts, written independently of the author's (numpy, scipy, sympy). They are in this session's scratchpad and are not committed. Everything they compute that matters is reproduced below.

**Verdict.** The claim is correct, and it is now **proved, not only numerical**: the noisy CNOT is bi-entangling exactly for `p ≥ p_B = (8 − 2√6)/5 ≈ 0.620204`.
- The lower bound follows from the witness, with the pen-and-paper argument checked cut by cut.
- The upper bound follows from an exact decomposition with weights in `ℚ(√6)`, verified by exact arithmetic.
- Monotonicity extends the result to all `p ≥ p_B`.

The note's "Not established" paragraph can therefore be narrowed to "not in Lean".

## 1. VHP's definition and noise convention

* **Choi state and cuts.** VHP §II, eq. (1): "ρ(E) := I_A ⊗ E_B(|+⟩⟨+|)". The three properties:
  - "(a) an operation is separable iff the Jamiolkowski state is separable across the (A1A2)-(B1B2) split";
  - "(b) an operation is equivalent to the swap operation, preceded by and followed by separable operations, iff the Jamiolkowski state is separable across the (A1B2)-(A2B1) split";
  - "(c) an operation is entanglement breaking iff the Jamiolkowski state is separable across the (A1B1)-(A2B2) split".
* **Bi-entangling.** "A set of operations is bi-entangling if every operation lies within the convex hull of these three classes (a),(b) and (c). An operation is hence bi-entangling iff the Jamiolkowski state that represents it can be written as" eq. (2), a convex combination `p Σ p_i ρ^i_{A1A2}⊗ρ^i_{B1B2} + q Σ q_j ρ^j_{A1B2}⊗ρ^j_{A2B1} + r Σ r_k ρ^k_{A1B1}⊗ρ^k_{A2B2}`.
* **Noise.** §III(c): "If we adopt the model in equation (56) of [3], with an error parameter p the noisy operation is in fact: (1−p)² U + p(1−p)(D⊗I)U + p(1−p)(I⊗D)U + p² D⊗D" (eq. (17)), with "D: ρ → I/2" (eq. (18)). The depolarization "is assumed to act independently upon the two qubits".
  So each output qubit is replaced by `I/2` with probability `p`, after the CNOT. That is the author's `dep` in `common.py`, `(1−p)ρ + (p/4)Σ_P PρP`. The noise is applied after the CNOT ("(D⊗I)U").
* **VHP's result.** Eq. (23): "p ≥ 2/3 ≃ 67%". The open sentence, verbatim: "This hence only provides an upper bound to the minimal p required to make the CNOT bi-entangling, and hence there is a possibility that this calculation may be improved. However, as such full optimization is likely to be difficult, we leave it to another occasion." The survey quotes this correctly.

**A labelling slip in VHP, harmless here.**
- Eq. (1), written out for two qubits, is `I_{A1}⊗I_{A2}⊗E_{B1B2}(|+⟩⟨+|_{A1B1}⊗|+⟩⟨+|_{A2B2})`. That makes `A_i` the reference and `B_i` the output of qubit `i`.
- Items (a)–(c) and eq. (22), by contrast, need `A1, B1` to be the inputs and `A2, B2` the outputs. Eq. (22) requires the CNOT to be maximally entangled across `(A1B1)|(A2B2)`.
- Under the first labelling, the names (a) and (c) are swapped, but **the set of the three cuts is the same**. So the bi-entangling set does not depend on the reading.
- The note uses the second labelling (A1, B1 inputs; A2, B2 outputs; A = control). That is consistent with eq. (22).

## 2. The witness and the lower bound

Let `ψ` be the Choi vector of the CNOT, and `J_p` the noisy Choi state.
- Its stabilizer group has 16 elements, with signs `ε_g`.
- `J_0 = (1/16) Σ_g ε_g g`.
- Depolarizing the outputs multiplies `g` by `(1−p)^{w(g)}`, where `w` is the weight of `g` on the outputs.
- Hence `J_p = (1/16) Σ_g ε_g (1−p)^{w(g)} g`, as the note says.

The witness:
- `g* = Z_{A1} X_{B1} Z_{A2} X_{B2}` is in the group with sign `+1`. It is the product of `Z_{A1}Z_{A2}` and `X_{B1}X_{B2}`.
- `Π = (1+g*)/2` and `W = ½Π − |ψ⟩⟨ψ|`.

Exact computation:
- `tr(Π J_p) = (1 + (1−p)²)/2`.
- `⟨ψ|J_p|ψ⟩ = (1/16)Σ_g (1−p)^{w(g)} = (1 + 6(1−p) + 9(1−p)²)/16`. The weights `w = 0, 1, 2` occur 1, 6 and 9 times.
- So **`tr(W J_p) = −(5p² − 16p + 8)/16`**. This is negative exactly for `p < (8 − 2√6)/5` on `[0,1]`.

The closed form agrees with direct numerical evaluation of `tr(W J_p)` at five values of `p`, to 1e-15. The note's "proportional to `p² − (16/5)p + 8/5`" is correct, with a negative factor `−5/16`.

**Nonnegativity on the three separable cones.** It suffices to check pure product states `a⊗b` across each cut.

On each cut, `g* = g_L ⊗ g_R` with both factors nontrivial:

| cut | `g_L` | `g_R` | `s₊` | `s₋` | `s₊² + s₋²` |
|---|---|---|---|---|---|
| separable `A1A2 \| B1B2` | `Z_{A1}Z_{A2}` | `X_{B1}X_{B2}` | `1/√2` | `0` | `½` |
| swap `A1B2 \| B1A2` | `Z_{A1}X_{B2}` | `X_{B1}Z_{A2}` | `½` | `½` | `½` |
| EB `A1B1 \| A2B2` | `Z_{A1}X_{B1}` | `Z_{A2}X_{B2}` | `½` | `½` | `½` |

Here `s_±` is the largest singular value of the block of `ψ` between the `±1` eigenspaces of `g_L` and `g_R`. The mixed blocks (`+−` and `−+`) vanish on every cut, as `g*ψ = ψ` requires.

The argument of the note then goes through:
- `tr(Π a⊗b) = |a₊|²|b₊|² + |a₋|²|b₋|²`.
- `|⟨ψ|a⊗b⟩| ≤ s₊|a₊||b₊| + s₋|a₋||b₋|`.
- By Cauchy–Schwarz, `|⟨ψ|a⊗b⟩|² ≤ (s₊² + s₋²)(|a₊|²|b₊|² + |a₋|²|b₋|²) = ½ tr(Π a⊗b)`.

So `tr(W σ) ≥ 0` on all three cones, and hence on their convex hull.

The table's values are read off from numerics to 1e-9. They are evidently exact: every entry of `ψ` is `0` or `½`. A minimization over random product states (200 starts per cut) gives a minimum of `tr(W·a⊗b)` of `0`, to 1e-11.

*A minor point in the note.* It says the EB cut gives `s₊ = s₋ = ½`. That is right, and so does the swap cut. The separable cut instead has `s₋ = 0`, because `ψ` lies entirely in the `++` block there. The inequality is the same.
*Not checked.* The claim "indeed PPT" (that `W` is nonnegative on PPT states across each cut) rests on the SDP dual. It is not needed for the theorem.

## 3. The decomposition and the upper bound

`J_p` is invariant under twirling with the stabilizer group of `ψ`. The group elements are product Paulis across every cut, so the twirl maps each cone into itself. Twirled atoms are therefore enough.

My LP:
- 60 two-qubit stabilizer states, giving 179 distinct twirled product atoms over the three cuts.
- Feasible at `p_B + 10⁻⁹` and at `2/3`; infeasible at `p_B − 10⁻⁶`.
- At `p_B` it returns a basic solution with **9 atoms**: 5 separable, 2 swap, 2 EB.
- I solved the 9×9 system exactly at `p = (8 − 2√6)/5`. It has rank 9 and a unique solution, which I checked in sympy.

| cut | twirled atom: `(tr gσ)` over the group, in the order of the list below | weight |
|---|---|---|
| sep | `(1,1,−1,1,0,0,0,0,0,0,0,0,1,1,−1,1)` | `(7√6 − 13)/25 ≈ 0.16586` |
| sep | `(1,0,0,0,0,1,0,0,0,−1,0,0,1,0,0,0)` | `(22√6 − 48)/25 ≈ 0.23555` |
| sep | `(1,1,0,0,1,1,0,0,−1,−1,0,0,1,1,0,0)` | `(11 − 4√6)/25 ≈ 0.04808` |
| sep | `(1,1,0,0,0,0,−1,−1,0,0,−1,−1,1,1,0,0)` | `(11 − 4√6)/25` |
| sep | `(1,1,1,−1,0,0,0,0,0,0,0,0,−1,−1,−1,1)` | `(11√6 − 24)/25 ≈ 0.11778` |
| swap | `(1,0,0,1,0,0,0,0,0,−1,−1,0,0,0,0,0)` | `(22 − 8√6)/25 ≈ 0.09616` |
| swap | `(1,0,0,0,0,0,0,−1,−1,0,0,0,0,0,0,1)` | `(22 − 8√6)/25` |
| EB | `(1,0,−1,0,1,0,−1,0,0,0,0,0,0,0,0,0)` | `(22 − 8√6)/25` |
| EB | `(1,0,0,0,0,1,0,0,0,0,0,−1,0,0,−1,0)` | `(22 − 8√6)/25` |

The group, in the order used (qubits `A1 B1 A2 B2`):

IIII, IXIX, IYZY(−), IZZZ, XIXX, XXXI, XYYZ(−), XZYY(−), YIYX(−), YXYI(−), YYXZ(−), YZXY(−), ZIZI, ZXZX, ZYIY(−), ZZIZ.

The minus signs are the `ε_g`.

Exact checks:
- The residual is exactly 0.
- The weights sum to 1.
- All weights are positive: `7√6 > 13`, `22√6 > 48`, `11 > 4√6`, `11√6 > 24`.

The author reports 12 atoms (8/1/3). The decomposition at `p_B` is not unique, so the two counts do not conflict. Either certificate suffices. The 9-atom one is smaller, which may help the Lean work.

*Each part is a channel of its class, as eq. (2) needs.* The only group element that is the identity on the outputs is IIII. So every twirled atom has input marginal `I/4`, the Choi condition of a trace-preserving map. Each part is therefore a TP separable operation, a TP separable-plus-swap operation, or an EB channel, and not merely a CP map. The note does not say this, and it should.

## 4. Monotonicity

`A2` and `B2` each lie on one side of every cut:
- separable: `A2` with `A1`, `B2` with `B1`;
- swap: `B2` with `A1`, `A2` with `B1`;
- EB: both with the outputs.

So `D_r ⊗ D_r` on `A2, B2` maps each cone into itself. Also `D_r ∘ D_p = D_{p'}` with `1 − p' = (1−p)(1−r)`. Hence bi-entangling at `p_B` implies bi-entangling at every `p' ≥ p_B`, and the witness excludes every `p < p_B`. **`p_B` is the exact threshold.** The note's argument is correct.

## 5. The survey

- §1 is correct, and its quote is verbatim.
- The side result is confirmed numerically:
  - The PPT threshold of `J_p` across `A1A2|B1B2` is `0.73879612504`, against `(8−√8)/7 = 0.73879612504`, a difference below 1e-13.
  - An LP over separable-cut stabilizer products alone is infeasible at `(8−√8)/7 − 10⁻⁶` and feasible at `+10⁻⁹`.

  So "the noisy CNOT is a separable operation exactly for `p ≥ (8−√8)/7`" holds numerically. An exact certificate (the PPT witness and an exact decomposition) has not been written. I checked only §1 and the side result; the other sections were not refereed.

## 6. Requested changes

1. **Change the status of the result.** "Numerical" should become "proved on paper; exact certificates checked in exact arithmetic". Cite this report.
2. **Add the remark on trace preservation of each part** (§3 above).
3. **Correct the swap-cut statement.** "The EB cut gives `s₊ = s₋ = ½`" should say that the swap cut does too, and that the separable cut has `s₊ = 1/√2`, `s₋ = 0`.
4. **Note VHP's labelling slip** (§1 above), so that a reader comparing with eq. (1) is not confused.
5. **For Lean:**
   - The witness inequality is a finite statement, provable with block Cauchy–Schwarz on 4×4 matrices.
   - The decomposition is an identity between 16-vectors with entries in `ℚ(√6)`, plus nine positivity facts, plus the fact that each twirled atom is a convex combination of Pauli conjugates of a product state.

   Lean already exists for the qubit Clifford group and for `ℚ(√2)` (BCLLSU). `ℚ(√6)` can be handled the same way.
