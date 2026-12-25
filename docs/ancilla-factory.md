# A concrete ancilla factory for the constant-overhead theorem

`ConstantOverheadProtocol.constant_overhead_circuit_output` proves Gottesman's constant-overhead
theorem (`arXiv:1310.2984v3`) with the factories as a hypothesis (see
[assumptions.md](assumptions.md)). This page states what a factory must satisfy and how it is to be
built. A step is done only if a Lean name stands next to it.

## What the theorem asks of the factories

1. **Quality.** The law `w` of the faulty locations of the register (`RegLoc`) satisfies
   `IsNearLS w (fun _ => p) δ`, with `δ ≤ 2 D ε₀` and `ε₀ = ancTarget ε (2 (D + 1)²)`. The errors of
   the two ancilla blocks sit at the locations `inr (inl (b, t, q))` and `inr (inr (b, t, q))`,
   together with the faults of the gates and measurements of the teleportation.
2. **State.** The ancilla of step `t` is `vecState (U Π)` with a Pauli error (`teleBranch`), `U` the
   gate and `Π` the projector on the code of the at most two active blocks.
3. **Size.** Two factories have at most `2 facQubits Cf b a n ε₀ = 2 Cf n ^ b (log (n / ε₀)) ^ a`
   qubits, for any `b` with `α b < 1`.

The power `b` is needed. The programs of the tower act one location after another on fresh ancillas.
An encoding circuit of a block of `n` qubits has about `n²` locations, so the size is about
`n² polylog`, not `n polylog`. The theorem allows every `0 < α < 1`, so the block size
`n ≤ γ W ^ α` can be chosen with `α b < 1`, and the factories are still a vanishing fraction of `W`.

The time to run a factory is not a hypothesis. Steps without an active block are allowed, and such
steps count in the depth `D ≤ A W ^ β`.

## The target theorem

Let `B` be a Clifford circuit whose last location on every output qubit is a wait. Define
`T₀ = B` and `T_{k+1} = FT(T_k)` followed by a decoding circuit of the Steane code on the block of
every output of `T_k`, and again a wait. The decoding circuit is eleven `CNOT`s and measures nothing:
the correction comes from the syndromes that `FT(T_k)` has measured. The outputs of every `T_k` are those of `B`. For local
stochastic Pauli noise of rate `p` on `T_L`, with `2 A p ≤ 1`:

* on every record, the state of the outputs, after a Pauli correction computed from the record, is
  the ideal output of `B` on the decoded record, with a Pauli error;
* the law of the qubits with an error is `IsNearLS` with the rate `2 m p` and
  `δ = |B| (A p) ^ (2 ^ L) / A`. Here `A` bounds the number of malignant pairs of an extended
  rectangle, and `m` the number of locations of the last rectangle and decoding circuit of one
  output. Neither depends on `L`.

This is for Clifford gates `U`, and the theorem names must say so. Universality needs a further
construction with magic states (`FTQCLean.FT.Tower.DistillTower`).

## Steps

| Step | Content | State |
|---|---|---|
| Noise | Union over the levels: rate `2 m p`, independent of `L` | `DecodingNoise.isLocalStochastic_decoded` |
| Noise | A common failure of small probability gives `IsNearLS`, with no assumption on the conditional law | `DecodingNoise.isNearLS_of_region` |
| Output state | Faults act on the output state as a Pauli error that does not depend on the outcomes | `STower.Circuit.outVal_shift` |
| Output state | The ideal output of `FT(C)` decodes to the output of `C` | `STower.sum_chiR_outVal_sft` |
| Output state | If the last wait of an output is good and its rectangle has no fault, the error of its block, corrected by the tracked frame, is the codeword of the error of `C` | `STower.frame_simS_out` |
| Decoding | The Steane decoding circuit of one block | `STower.dec_back`, `STower.decPost_frame` |
| Decoding | One level: `FT(C)` with decoded and corrected outputs gives the outputs of `C`, with no error on an output whose last wait is good and whose rectangle and decoder have no fault | `STower.level_out` |
| Decoding | The recursion `T_k`, and the hypotheses of the noise theorem on witnesses and regions | open |
| Preparation | Information sets: `KX` in `\|0⟩`, `KZ` in `\|+⟩`, the logical state on the other qubits | `CSSCode.exists_infoSets` |
| Preparation | The encoding circuit prepares `vecState (U Π)` | open |
| Main theorem | The space bound for factories of polynomial size | `ConstantOverheadTeleport.space_le` |
| Main theorem | One noise on the factories and the code blocks gives `IsNearLS` on `RegLoc`; substitution | open |

The noise is one law on all locations. The regions of two different outputs must be disjoint, which
is why every output ends with a wait: the leading error correction of a wait acts on one block only.
