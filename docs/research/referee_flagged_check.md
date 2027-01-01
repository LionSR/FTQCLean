# Referee report: the `Z`-flagged `d = 3` check (Chan–Strikis–Sun–Cai, arXiv:2609.17706 v3, §6, Fig. 8)

Date: 2026-12-25. Reviewed, on `claude/eager-pasteur-1slsni`:
- `FT/Postselection/MagicCheck/FlaggedCertificate.lean`, `FlaggedPairs*.lean`, `FT/Postselection/MagicCheck/Fine.lean`,
  `FT/Postselection/MagicCheck/Flagged.lean`, `FT/Postselection/MagicCheck/FlaggedBound.lean` (`flagged_bound`) and `FT/Postselection/MagicCheck/FlaggedWitness.lean`
  (`wrong_triple`, `out_empty`);
- the shared-lemma commit `56f81279`.

The source is the HTML of v3: the caption of Fig. 8 and its Crumble link, which is the fifth on
the page. I decoded the link by script. My scripts are in
`postselection-scripts/referee_flagged/`.

**Verdict: correct.**
- The gate list is an exact transcription of Fig. 8.
- The fault model is what `flagged_bound` quantifies over.
- `wrong_triple` is a legitimate fault set that attains `q³`.
- The GSJ statements are unchanged.

**One undocumented difference:** Lean's `T` layers are uniform (`tN = T^{⊗7}`), while the paper
uses `T` on `{3, 10, 12}` and `T†` on `{0, 6, 8, 13}`. I show below that this changes neither the
certificate nor the witness, but the docstring should say so.

## (1) The transcription of Fig. 8

The Crumble string, split at `TICK`, gives:
- `RX` on `{14, 11, 5, 2, 7, 1}`;
- `S` on `{3, 10, 12}` and `S_DAG` on `{0, 6, 8, 13}`;
- six `CX` layers:
  - `1→0, 11→10, 7→8, 5→6, 2→3, 14→13`, with `R 4 9` in the same tick;
  - `3→4, 6→9`;
  - `6→4, 11→9`;
  - `3→1, 6→7, 11→14`;
  - `6→3, 11→12`;
  - `6→11`;
- `MX 6`, then `RX 6`;
- the mirror layers, with `M 4 9` in the tick of the last layer;
- `MX` on the partners, then `S` on `{6, 13, 8, 0}` and `S_DAG` on `{3, 10, 12}`.

Lean's `cnots` lists exactly these 16 forward gates, in the same layer order. `gB = gA.reverse`
is the backward half. Within a layer the gates are disjoint, so their order is irrelevant. The
roles are:
- root `6`;
- partners `pq = [1, 2, 5, 7, 11, 14]`, which start in `|+⟩`, are measured in `X` and
  postselected on `+`;
- flags `fq = [4, 9]`, which start in `|0⟩`, are measured in `Z` and postselected on `0`;
- data `dq = [6, 3, 10, 0, 12, 8, 13]`.

The plaquettes `{0,3,6,10}`, `{3,6,8,12}` and `{6,10,12,13}` map to the faces of `tri7`. Reading
`S`/`S†` as `T`/`T†` follows the paper's §2.3. The input measurements (a–c) and the final ones
(x–dd) are not modelled; the input is the exact `m̄`.

**The `T` convention.** The paper puts `T†` on `B = {0,6,8,13}` and `T` on `A = {3,10,12}`
before the check, and the inverse after. Lean uses `T^{⊗7}` (`tN` from `CheckCircuit`, shared
with the GSJ circuit, where `S_DAG` is uniform). The two choices differ by `S_A` on the data at
both ends.
- **The ideal check is the same on the code.** For both conventions, `V X^{⊗7} V†` preserves the
  code space and acts there as the *same* logical operator (`t_convention_logical.py`: equal
  logical matrices, no leakage). So `m̄` is the same state.
- **The certificate is unchanged.** A final data frame `X^a Z^b` becomes the superposition of
  `X^a Z^{b⊕c}`, `c ⊆ a`, under either convention. Only the phases of the coefficients differ,
  since the paper's convention replaces `b` by `b ⊕ (a ∩ A)`, a subset of `a`. The set of
  components is therefore the same. `accept` and `fineM` depend only on that set, and so does
  `wrong_eq_zero_accept`: a component either is a stabilizer or leaves the code. So `out_le_two`,
  and with it `flagged_bound`, hold for the paper's convention by the same proof. The Lean proof
  itself is for the uniform convention.
- **The witness is unchanged.** I computed the wrong component of `F0 = X_{4,5,6} Z_5` for both
  conventions (`t_convention_witness.py`). In both it is `‖m̄‖/2`, which is Lean's 8 against
  `‖m̄‖ = 16`. So `q³` is attained for the paper's circuit too.

## (2) The fault model and the limits

`faults` has 912 terms (`faults_length`, kernel):
- single `X`, `Y`, `Z` on every live qubit at 14 positions: 7 in each half. These are after 0, 6,
  8, 10, 13, 15 and 16 gates of the forward half (flags excluded at 0, because they are reset with
  the first layer), and after 0 (the reset), 1, 3, 6, 8, 10 and 16 gates of the backward half.
  That gives `13 · 3 + 13 · 15 · 3 = 624`;
- the 9 two-qubit Paulis on each of the 32 CNOTs, after its layer: 288.

The layer boundaries match the Crumble ticks. `frame_eq` checks by kernel that the mask
propagation agrees with `CliffordCircuit.apply` on all 912 terms.

`flagged_bound` quantifies over all coefficient families `c : Finset (Fin 912) → ℂ` with
`‖c S‖ ≤ q^{#S}` and `912 q ≤ 1`. It bounds the overlap of `Σ_S c S • out S` with every code vector
orthogonal to `m̄`. That is the coherent expansion of local faults, so it is what the docstring
claims.

The listed limits are the restrictions:
- one round;
- exact `m̄` input, ideal `T` layers, and faults on the `T` gates and measurements only as Paulis
  next to them;
- normalization against `‖m̄‖`, not against the accepted norm;
- 6 extra flag locations, 2 flags × 3 Paulis at backward position 16, before `M`.

The 6 extra locations only enlarge the model, as stated. Preparation faults are covered by the
positions after preparation: partners at forward 0, the root at backward 0, the flags after the
first layer. Two further restrictions are implicit:
- the surrounding stabilizer measurements and the final `Y` observable are not modelled;
- the `T` convention above.

Neither weakens the statement as written.

## (3) `wrong_triple`: legitimate, and `q³` is attained

- The terms 22, 235 and 532 are elements of `faults`. `fm_S3` decodes, by kernel, their
  precomputed *frames* `fm k = (root syndrome bit, final X mask, final Z mask)`. These are not
  the raw faults:
  - 22: `(true, x = {8}, z = {5,6,8})`;
  - 235: `(true, x = {9,10,11}, z = {5,6,11})`;
  - 532: `(false, x = {9,…,14}, z = {11})`.

  The first two each trigger the root alone; together the syndrome bits cancel. `frame_eq`
  guarantees that these masks are the frames of the listed faults: by the docstring, `Y₈` before
  the first layer, Y₁₁ after the fourth layer, Y₁₁ after the root reset. The positions
  follow from the term indices in `faults`, and I did not decode them independently.
- They are three distinct fault terms of the same model, so they form a set `S` with `c S` of
  order `q³`.
- `fin_S3`: the frames add up (`symp_fin`) to root syndrome `true ⊕ true ⊕ false = 0`,
  `z = vec 256` (only qubit 8, a
  data qubit, so no `Z` on a partner) and `x = vec 28928` (qubits 8, 12, 13, 14: data 8, 12, 13
  and partner 14, which is measured in `X`; no `X` on the
  flags 4, 9). So no postselection rejects them. The data frame is `F0`.
- `wrong_triple`: `‖⟨m⊥, out S3⟩‖ = 8`, with `m⊥` a code vector orthogonal to `m̄`
  (`CheckGSJWitness.mperp_mem`, `mperp_orth`), reused from the GSJ witness.
- `out_empty`: `out ∅ = mag`, so `‖out ∅‖ = ‖m̄‖ = 16`, which the normalization uses.

So a single `q³` term has a wrong component of half the norm of the ideal output. The exponent 3
in `flagged_bound` cannot be improved, consistent with the paper's claim of fault distance 3.

## (4) The shared-lemma edit `56f81279`

The commit only generalizes types:
- `conjTranspose_cnot` (then named cnot_conjTranspose), `toMatrix_append`, `run`, `run_mem` and
  `run_single` go from `Fin 13` to any `ι`;
- `tail_sum` goes from fixed `606`, `k = 2` to general `M`, `k`;
- it adds `reverse_mul_self` and `sq_proj_le`.

The body of `run` is unchanged. I compared declaration headers before and after. `gsj_bound`
(with `606 q ≤ 1`, `e (606 q)²`), `CheckGSJWitness.wrong_pair` (`⟨mperp, out S2⟩ = 8`) and
`CheckGSJAccepted.accepted_close` keep their statements word for word.

I did not rebuild these modules.

## Requested changes
1. `flagged_bound` and the `FlaggedCertificate` docstrings: state that the `T` layers are uniform
   (`T^{⊗7}`) while Fig. 8 has `T` on `{3,10,12}` and `T†` on `{0,6,8,13}`. Add the argument
   above: the same logical check on the code, and the same component sets, so the certificate
   and the witness transfer.
2. Optional: mention that the input and final stabilizer measurements (a–c, x–dd) are not part of
   the model.
