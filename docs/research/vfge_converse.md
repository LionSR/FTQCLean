# Verifying Luo's counterexample to the Veitch–Ferrie–Gross–Emerson conjecture in Lean

Status: proved in Lean, in `FTQCLean/Quantum/BoundMagicQudit/` (no `sorry`; axioms are
`propext`, `Classical.choice` and `Quot.sound` only).

## The question

Veitch, Ferrie, Gross and Emerson (New J. Phys. 14, 113011 (2012), arXiv:1201.1256v4) proved that
a qudit state with a nonnegative discrete Wigner function cannot be distilled by stabilizer
operations. In Section V they write that "it is not yet known whether every negatively
represented state is distillable" and "we conjecture this to be the case."
Luo (arXiv:2611.41046, unrefereed) claims a counterexample for every odd `d ≥ 5`. Its
construction follows the qubit bound-magic construction of Kitzinger, Eisert and Kunjwal
(arXiv:2611.34872). The Lean files verify Luo's claim for odd `d ≥ 5`. The `d = 3` case is out
of scope. Differences from the paper's route are listed in
`docs/paper-gaps/luo_vfge_converse.md`.

## What is proved

`Gap.wigner_negative_fidelity_gap`: for every odd `d ≥ 5` there is a one-qudit state `σ` with
`W_σ(0) = -1/(4d)` and the following property. Fix a nonempty register `κ` and a unit vector `ψ`
on it that is not an eigenvector of any Weyl operator `W_u` with `u ≠ 0`. Then there is `ε > 0`
such that every operator `X` produced from copies of `σ` by stabilizer operations satisfies
`Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X`.

The stabilizer operations are those of `Reach`:
- any number of copies of `σ`;
- `|0⟩` ancillas and tensor products;
- Clifford unitaries;
- computational-basis measurement, with postselection on any outcome;
- relabelling of qudits;
- classical mixing.

`Gap.wigner_negative_fidelity_gap_plus01` gives the same with the explicit target
`(|0⟩ + |1⟩)/√2`. For prime `d`, this target is a non-stabilizer state.

## Proof

1. `Example`:
   - The Weyl channel λ (from Luo) acts on matrix entries as
     `λ(M)_{xy} = P(x-y) M_{xy} + [x = y](M_{x-1,x-1} + M_{x+1,x+1})/4`,
     with `P(0) = 1/2` and `P(±1) = 1/4`.
   - `T∘λ` has the Kraus operators `½|z⟩⟨z|` (taken twice) and `½(|z⟩⟨z+1| + |z+1⟩⟨z|)`, so λ is
     PPT.
   - `σ = λ(|g⟩⟨g|)` with `g = (|r⟩ - |r+1⟩)/√2` and `r = (d-1)/2` has `W_σ(0) = -1/(4d)`.
   - The paper's twirl of `σ` is not needed.
2. `Clifford`, `Tensor`, `Register`, `Relabel`, `Reach`: the set `B_n` (the convex hull of
   outputs of PPT Weyl channels) is closed under stabilizer operations, up to a nonnegative
   factor. These files port the qubit files in `FTQCLean/Quantum/BoundMagic/`.
3. `Gap`: an explicit fidelity bound on `B_n`. Let `μ = max_{u ≠ 0} |⟨ψ|W_u|ψ⟩|`. Then
   `μ < 1` when `ψ` is not a Weyl eigenvector.
   - Each weight of a PPT Weyl channel is at most `1/2`. The proof uses the Choi functional on a
     two-entry test matrix.
   - For unit vectors `a, b`: `|⟨a,x⟩|² + |⟨b,x⟩|² ≤ (1 + |⟨a,b⟩|) ‖x‖²`.
   - Together these give `⟨ψ|ρ|ψ⟩ ≤ (1 + μ)/2` for every `ρ ∈ B_n`.

   This route needs no compactness argument.
4. `Pure` and `Main` give an exact version separately: a pure state in `B_n` is a Weyl
   eigenvector.

## Not proved

- **Weyl-eigenvector targets.** Targets that are Weyl eigenvectors but not stabilizer states
  are not covered. Such targets exist only for composite `d` or for several qudits.
  arXiv:2611.41046 reduces general targets to one qudit; that reduction is not formalized.
- **Sharp weight bound.** For a PPT Weyl channel the sharp bound on each weight is `1/d^n`.
  Only `1/2` is proved, which is enough for the gap.
- **Catalysis.** Protocols that use catalysts or other resources outside `Reach` are not
  covered.
