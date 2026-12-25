# Campbell's conjecture: T-states are not catalysts

## Source

Campbell, "Catalysis and activation of magic states in fault tolerant architectures",
arXiv:1010.0104 (Phys. Rev. A 83, 032317 (2011)). Quotes are verbatim from the arXiv PDF.

Definitions (§I):

> Definition 1 A Clifford computer is a device capable of performing ideal Clifford unitary
> operators, preparation of stabilizer states, classical feedforward, classical randomness, Pauli
> measurements.

> Definition 2 If a Clifford computer can take an input state ρ and deterministically output a
> state ρ′, then we denote this as ρ →D ρ′, and say that ρ can be deterministically Clifford
> transformed to ρ′. Conversely, if there exists no such Clifford transform, we denote this as
> ρ ↛D ρ′.

Catalysis (Theorem 1) means `|ϕ⟩ ↛D |ψ⟩` but `|ϕ⟩|c⟩ →D |ψ⟩|c⟩`. It is deterministic: postselection
is not allowed. Campbell's `T` is the order-3 Clifford with `TXT† = Y`, `TYT† = Z`. Its eigenstates
`|T0⟩`, `|T1⟩` have Bloch vectors `±(1,1,1)/√3`.

The conjecture (§IV):

> This prompts the question of whether other nonstabilizer states can serve as catalysts. For
> example, can eigenstates of the T-gate also act as catalysts? We conjecture that — in light of
> deep underlying differences between H and T-states — the answer will be no. [...] Beyond this
> anecdotal evidence, we have no firm proof that T-states cannot function as catalysts. However,
> settling the conjecture either way should prove illuminating.

Status: no later work found that settles it. Beverland–Campbell–Howard–Kliuchnikov,
arXiv:1904.01124, use catalysts `T|+⟩`, which in Campbell's terms are H-type states.

## Why Campbell's protocol needs an H-state

The `H0` protocol rests on a deterministic projection. Measure `Y_C Y_D` (`D` the catalyst) and,
on outcome `+1`, apply `H_D`. Since `H|H0⟩ = |H0⟩` and `HYH† = −Y`,

`H_D (1 + Y_C Y_D)|ϕ⟩|H0⟩ = (1 − Y_C Y_D)|ϕ⟩|H0⟩`.

Both outcomes give the projection onto `Y_C Y_D = −1`.

**Lemma.** Let `|c⟩` be a state, `K` a unitary with `K|c⟩ ∝ |c⟩`, and `Q` an operator with
`KQK† = −Q`. Then `⟨c|Q|c⟩ = 0`.

*Proof.* `⟨c|Q|c⟩ = ⟨c|K†QK|c⟩ = −⟨c|Q|c⟩`, using `K†QK = −Q`, which is equivalent to
`KQK† = −Q`. ∎

**Corollary.** No Clifford that fixes a product of T-eigenstates `|T_v⟩ = ⊗_j |T_{v_j}⟩` maps a
Pauli `Q ≠ I` to `−Q`. Indeed `⟨T_v|Q|T_v⟩ = ∏_j (±1/√3) = ±3^{−wt(Q)/2} ≠ 0`. For `|H0⟩`,
`⟨Y⟩ = 0`, which is why the mechanism works there.

So the sign-flip mechanism of Theorem 1 is unavailable for T-state catalysts of any size. This
does not settle the conjecture: a protocol may use other mechanisms.

## Searches (numerical, no hit)

Scripts are in `docs/research/scripts/t_catalysis/`.

1. `stabilizer_symmetries.py`. The Clifford stabilizers of `|T_v⟩` have 3 elements on one qubit
   and 18 on two qubits (up to phase). None maps a Pauli to its negative, as the corollary
   predicts.
2. `unitary_1plus1.py`. Over all 11520 two-qubit Cliffords `C`, there is no `C(|a⟩|T0⟩) ∝
   |b⟩|T0⟩` with `|b⟩` outside the single-qubit Clifford orbit of `|a⟩`.
3. `one_measurement.py`. System states `ϕ`: T-basis GHZ states on 2 and 3 qubits with phases
   `±1, ±i, e^{±2πi/3}`; `|T0T1⟩ − |T1T0⟩`; and an H-basis GHZ as control. The catalyst is
   `|T0⟩` or `|H0⟩`. The protocol measures one Pauli on (last system qubit, catalyst) and tries
   every two-qubit Clifford correction on that pair, asking that both outcomes give the same
   state.
   - With `|T0⟩`, the only such measurements are `I⊗X`, `I⊗Y`, `I⊗Z` on the catalyst alone,
     which destroy it.
   - With `|H0⟩`, the measurements `X⊗Y`, `Y⊗Y`, `Z⊗Y` also work: Campbell's family.

Not searched: adaptive protocols with several rounds of measurement, corrections acting on more
than two qubits, and system states outside these families. A complete search is not finite in
any obvious way. `ϕ` is continuous, and a proof of the conjecture would need an invariant of all
deterministic Clifford-computer protocols.

## Status

Open. The lemma explains Campbell's "anecdotal evidence" for one mechanism only. Not in Lean;
the lemma would take about 150–250 lines, but it is a small supporting fact, not a resolution.
