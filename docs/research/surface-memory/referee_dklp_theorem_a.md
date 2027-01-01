# Referee report: logical gates with Toom's rule — Part 1 (Hadamard by duality) and Theorem A (CNOT)

Date: 2026-12-25. Reviewed: `docs/research/surface-memory/dklp_logical_gates_theorem_a.md` and
`scripts/hadamard_orientation_check.py`, on `claude/eager-pasteur-1slsni`, against the Lean
definitions they cite in `FT/LocalDecoder/SweepRule/HigherDimension/`:
- `Trivial`, `part`, `EndsIn`, `Spread` and `Trivial.step` (`LogicalClass.lean`);
- `exists_excuses`, `Touched` and `noisy` (`Excuses.lean`);
- `corners_mem` (`Threshold.lean`).

I also checked the comparison against Ponarovsky, arXiv:2610.38847: Def. 4.9, 4.31, 4.32,
Claim 4.33, Cor. 4.38, Def. 5.14, 5.17, Claim 5.9 and Cor. 5.11, read in the PDF. My checks are
in `scripts/referee_dklp/theorem_a_checks.py`.

**Verdict: correct.**
- Theorem A holds as stated, for CNOT and for `H_π` layers.
- The points the author flagged (Lemma 5, Lemma 6, Lemma 8, step 3 of Proposition 9 and Part 1)
  are right.
- The two remarks that need a change concern how Part 1 and the locality claim are phrased.
  Neither affects the theorem.

## Part 1: correct, with one precision

- **Lemma 1.** A `Z` error on `c` becomes `X` on `π(c)`, which is stored at `π²(c) = c`. An `X`
  error stored at `c` is on `π(c)`; it becomes `Z` on `c`, stored at `c`. Correct, and the
  script confirms it for all faces at `L = 5`.
- **Lemma 2.** `π(φ(v,S)) = (−v − e_S, S)`, so on centres the map is `y ↦ −y`, a point
  reflection of the stored chain. A fixed rule applied to the reflected chain acts on the original
  chain as the reversed rule. Correct.
- **Both dualities** map the faces of an edge to the faces of a 3-cell (script). Ponarovsky's
  Def. 4.31 is indeed `ϕ(θ_{v,S′}) = θ_{S′v, S/S′}`, a shift by `e_{S′}` and the complement.
  The note's `φ` is this map.
- **The composed rule is not an eroder.** I checked all 27 zero-forcing sets of "rule, then
  reversed rule" (neighbours `N, W`, then `−N, −W`). Every one contains the origin in its convex
  hull, so the hulls intersect, and by Toom's criterion the composed rule is not an eroder. As a
  control, the single rule's sets `{0,N}`, `{0,W}`, `{N,W}` have hulls with empty intersection.
  The listed family is complete, because the composition of monotone rules forces 0 exactly
  through such pairs.
- **The precision.** The criterion and the simulation (`toom()` in the script) concern the
  *planar majority automaton*. Toom's rule on 2-chains of the 4D code is a different system.
  "It breaks the rule itself" is therefore an analogy for the 4D chain rule, not a proof.
  - What is proved, and what matters, is that the progress condition of `explains` fails when the
    direction is reversed. That is Lemma 4's progress line, as §2.5 says.
  - Suggest: "The planar analogue is not an eroder (Toom's criterion), and the proof of Lemma 4
    fails."
- **Locality of `π`.** The claim is right: `π` is an isometry of the torus but moves a face by up
  to about `L`. It is local only if the storage factors through `c ~ π(c)`. One point should be
  added: **the standard folded layout of a torus already does this.**
  - On centres `π` is `y ↦ u/2 − y` coordinatewise. Fold each coordinate circle at the fixed
    points of `y ↦ 1/2 − y`, that is `1/4` and `L/2 + 1/4`. Then every face and its image land on
    the same site; my script checks this for all faces at `L = 6, 8`.
  - The fold is 1-Lipschitz, so checks, Toom's rule and transversal CNOT stay local.
  - A 4D torus embedded locally in `ℝ⁴` needs such a fold anyway, so `H_π` costs no extra
    geometry: it becomes a swap of qubits within each site. The "price" in the Conclusion
    paragraph is smaller than the note suggests.
- **Logical action.** `Z̄_S` (a plane in directions `S`) maps to `X` on faces of type `Sᶜ`
  along a sheet in directions `S`, which is `X̄_{Sᶜ}`. So the action is a Hadamard with the
  permutation `S ↔ Sᶜ`, as stated.

## Theorem A

**The model.** CNOT `a → b` gives `E(b,X) += E(a,X)` and `E(a,Z) += E(b,Z)`. In the stored form
an `X` error on face `f` sits at `π(f)` in both blocks, so `A_t = 1 + P_t` acts with the same
positions. Each label has at most one partner, and `~_t` has classes of size at most 2. Correct.

**Lemma 3: correct.** `E_{t+1}(j) = next(G_t(j), N_t(j), M_t(j))`, and `exists_excuses` holds for
any chain before the round. An edge of `∂G_t(j) = Σ_k A_t(j,k) ∂E_t(k)` with odd total occurs in
some `∂E_t(k)`, so its ends are marked there.

**Lemma 4: correct.**
- Arrow: an excuse has label `~_t`, at distance at most 1.
- Fork: two excuses have labels in one class of size at most 2, hence `~_t`.
- Heights and progress do not see labels.

**Lemma 5: correct, including the time-`t+1` case.**
- The representatives are:
  - `(t, x, k)` if `x ∈ S_t(k)`;
  - `(t+1, x, k)` if `x` is a noise point of `S_{t+1}(k)`;
  - otherwise the excuses `(t, x − e_I, k′)` of Lemma 3, one for each height. They are not
    lower: `I ∌ i` for `ℓ_i`, and `ℓ_none(x − e_I) = ℓ_none(x) + #I`.
- All labels lie in the `~_t`-class of `j`, and the coordinates of neighbouring representatives
  differ by at most 2.
- The pairs are linked as follows:
  - `t`–`t`: same-time link with `~_t`;
  - `t`–`(t+1)`: the forward link with `~_t`;
  - `(t+1)`–`(t+1)`: two noise points with labels `k ~_t k′`. This needs the **added** same-time
    link with `~_{τ−1}` at `τ = t+1`. The addition is right, and it is needed.
- Adding links does not harm Lemma 4, since Arrow and Fork only require links to exist, and a
  same-time link changes heights by the same bounded amount as before. It does enter the count.
- **The count.** I checked `7 · 5⁴` by hand and by enumeration over random pairings.
  - Forward (`~_τ`) and backward (`~_{τ−1}`) each give at most 2 labels.
  - At the same time the union of two classes of size 2 that share `j` gives at most 3.
  - Times `5⁴` space steps, times 2 for marking the noise points, this is `14 · 5⁴`.
  - So `p₀ = ((352 (14·5⁴)^164)^352)^(−1) ≈ 10^(−228 459)`, as stated ("about `10^(−228 000)`").

**Lemma 6: correct.** Take two labelled points of one piece of `m` steps. Their lifts differ by at
most `2m ≤ L/2 < L` in each coordinate, and the label is part of the point. If they agree on the
torus with the same time and label, they are equal. The probability bound:
- there are `#Λ T L⁴` starts and `(14 · 5⁴)^m` encodings, which are deterministic given the start,
  because the classes at each time are known in advance;
- `sum_noisy_le` with the label as part of the place works, because the faults are local
  stochastic jointly over labels and a fault serves at most `K = 352` noise points of its label.

**Lemma 7: correct.** `Trivial.step` with `X = 0` and `A′ = U`. All hypotheses hold, including
`hX`, which is vacuous.

**Lemma 8: correct.**
- `part A σ r c = [root A c.1 = r] σ c` is linear in `σ` for a fixed `A`.
- `IsChain 2`, the support near `r`, and the boundary of `D_r + D′_r` add up.
- `E + E′ + Σ(D_r + D′_r)` is a sum of two boundaries.
- The point that one must move to a common `U` before adding is right: the parts for
  `S_t(k) ≠ S_t(k′)` do not add.

**Proposition 9: correct, step 3 included.**
- Step 1: Lemma 7 for each `k ~_t j`, with `EndsIn (∂E_t(k)) S_t(k)` by the definition of
  `S_t(k)`, and `Spread U s` from Lemma 6, since `2|x_i − y_i| < m` gives `≤ s = ⌊m/2⌋`.
- Step 2: Lemma 8.
- Step 3: `Trivial.step` with `E = G_t(j)`, `A = U` and `A′ = S_{t+1}(j) ⊆ U`.
  - `EndsIn (∂G) U` holds by the odd-total argument above.
  - For a face of `X` there are two cases:
    - If `v` is `Touched` (which includes `N(v,S) ≠ 0`, with `I = ∅`), then `v` and `v + e_i` are
      `noisy`, with `I = ∅` and `{i}`, so they lie in `F_{t+1}(j)`.
    - Otherwise `record_eq` gives the record `∂G`, and the eroding rule flips only if both forward
      edges are marked. Then `v` and `v + e_i` are marked for `∂G`, hence in some `S_t(k)`.
  - This is the proof of `corners_mem` with `G_t(j)` as the chain before the round. The Lean
    statement is for `errors φ N M t`, so it has to be restated for an arbitrary chain, which its
    proof allows.
- The constraint `4s + 3 ≤ 2m + 3 < L` holds for `L ≥ 8`.

**End of the proof: correct.** Lemma 6 applies to `U_{T+R}(j)`, which contains `S_{T+R}(j)`. It
gives a noise point at a time `> T + R − m ≥ T`, but noise points have times `≤ T`. Note that
Lemma 6 must be applied at `t = T + R`, not `T + R − 1`, or the inequality is off by one. The text
does it right. Then `∂E = 0`, and `Trivial.isBoundary` applies since `2s + 1 < L`.

**`H_π` layers (§2.5).** The label map is an involution, so `G_t(j) = E_t(τ j)`, the classes are
`{j, τ j}`, and every lemma holds. Correct.

## The comparison with Ponarovsky (§2.6): accurate

- **Def. 5.14.** The base graph `G_o` links vertices at times `t`, `t+1` that support qubits on
  which the circuit acts at time `t`. Def. 5.17 adds the contour graph. The same idea as §2.3.
- **Cor. 5.11** (with Claim 5.9) is the barrier argument. Layers are refined into elementary
  steps, "only a proof device". Each step changes a chain by Hamming distance 1, and the class
  cannot change while the syndrome components stay below `cn`. The note's description is
  accurate.
- **Gates.** By §1 and Cor. 4.38: Paulis and CX are transversal, and `S`, `T`, `H` use encoded
  gate teleportation, with a fold-transversal Hadamard (Claim 4.33) for X-basis measurement on a
  discarded register. `H_ϕ` appears inside the sweep cycle (Def. 4.9: `ϕ` then `ϕ⁻¹`). Accurate.
- **The assessment** that Theorem A for CNOT alone is "not new in substance" is fair. The new
  points are `H_π` as a gate in any round and the label and sum treatment of homology.

## Requested changes
1. Part 1: say that the non-eroder argument and the simulation concern the planar majority
   automaton, and that for the 4D chain rule the proved failure is that of Lemma 4's progress
   condition.
2. Part 1, Conclusion: add that the standard folded torus layout already puts `c` and `π(c)` on
   one site, so `H_π` becomes a swap within each site.
3. Proposition 9, step 3: note that `corners_mem` must be restated for an arbitrary chain before
   the round. Its proof allows this.
