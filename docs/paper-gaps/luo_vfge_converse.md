# Luo, arXiv:2611.41046: how the Lean proof differs from the paper

The Lean files are in `FTQCLean/Quantum/BoundMagicQudit/`. They verify the paper's claim for
odd `d ≥ 5`: there is a Wigner-negative qudit state that stabilizer operations cannot distill.
No step of the argument we formalized failed or needed an extra hypothesis. The proof differs
from the paper's route in the following places.

1. **The twirl is skipped.** The paper twirls `σ = λ(|g⟩⟨g|)` to obtain its final state. The
   negativity `W_σ(0) = -1/(4d)` already holds for `σ`, and `σ ∈ B_1`. The Lean proof uses `σ`
   directly (`Example.wigner_sigma`), so the twirl is not needed.
2. **The undistillability argument is quantitative.** The paper shows that pure states in `B_n`
   are stabilizer states and concludes undistillability from the closure of `B_n`. The Lean proof
   instead proves an explicit bound, `⟨ψ|ρ|ψ⟩ ≤ (1 + μ)/2` on `B_n`, where
   `μ = max_{u≠0} |⟨ψ|W_u|ψ⟩|` (`Gap.re_fidelity_le_of_mem_boundSet`). The bound uses the fact
   that a PPT Weyl channel puts weight at most `1/2` on each label. Closedness and compactness
   of `B_n` are not needed.
3. **Scope of targets.** `Gap.lean` and `StabPrime.lean` cover targets that are not eigenvectors of
   any nontrivial Weyl operator (which, for one qudit of prime dimension, are all non-stabilizer
   pure states). `MultiQudit.lean` (`BoundMagicQudit.exists_fidelity_gap_mem_boundSet`,
   `BoundMagicQudit.pureProj_mem_boundSet_iff_pureStab`,
   `BoundMagicQudit.wigner_negative_not_distillable_prime_all`,
   `BoundMagicQudit.wigner_negative_exact_not_distillable_prime_all`) closes the multi-qudit
   reduction for every odd prime `d ≥ 5` (and `pureProj_mem_boundSet_iff_pureStab` /
   `exists_fidelity_gap_mem_boundSet` for every odd prime `d ≥ 3`) and every finite register `κ` by
   explicit Clifford peeling of single-site `Z` eigenvectors. What remains outside scope:
   - for composite odd `d`, the step from "Weyl eigenvector" to "stabilizer state".
4. **The `d = 3` case is out of scope.** The paper's treatment of `d = 3` rests on Faisal,
   arXiv:2611.34921.
