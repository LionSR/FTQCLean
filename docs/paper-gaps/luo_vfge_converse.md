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
   explicit Clifford peeling of single-site `Z` eigenvectors. `CompositeOdd.lean` settles composite
   odd dimensions sharply:
   - `BoundMagicQudit.wigner_nonneg_of_pureProj_mem_boundSet` proves every pure state in `boundSet d ι`
     is Wigner-positive for every odd `d ≥ 1`;
   - `BoundMagicQudit.pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree`,
     `BoundMagicQudit.pureProj_mem_boundSet_iff_pureStab_of_squarefree`, and
     `BoundMagicQudit.Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg_of_squarefree`
     extend Gross's discrete Hudson theorem, exact pure-state equality on `B_n^{(d)}`, and forward
     VFGE Theorem 2 to **every squarefree odd `d`** via CRT tensor decomposition;
   - `BoundMagicQudit.exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree`,
     `BoundMagicQudit.discrete_hudson_pureStab_iff_squarefree`, and
     `BoundMagicQudit.pureProj_mem_boundSet_iff_pureStab_iff_squarefree` prove that both statements
     fail for every non-squarefree odd `d` (`p² ∣ d`, e.g. `d = 9`), characterizing their exact
     scope as `Squarefree d`;
   - via Choi's theorem (`ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef`),
     `BoundMagicQudit.isCompact_pptOutputs`,
     `BoundMagicQudit.exists_fidelity_gap_of_pureProj_not_mem_boundSet`,
     `BoundMagicQudit.exists_fidelity_gap_mem_boundSet_of_squarefree`,
     `BoundMagicQudit.Reach.exists_fidelity_gap_of_not_pureStab_of_squarefree`,
     `BoundMagicQudit.wigner_negative_not_distillable_squarefree_all`, and
     `BoundMagicQudit.wigner_negative_exact_not_distillable_squarefree_all` upgrade Luo's full
     multi-qudit VFGE converse from odd primes to **every squarefree odd dimension `d ≥ 5`** and
     every pure non-stabilizer target `ψ` on every finite register `κ`;
   - across **all odd dimensions `d ≥ 1`** (prime, squarefree, or non-squarefree),
     `BoundMagicQudit.wigner_nonneg_iff_exists_lagrangian_stabilizers` and
     `BoundMagicQudit.pureProj_mem_boundSet_iff_wigner_nonneg` prove that pure states in `boundSet d κ`
     are precisely the Wigner-positive pure states (equivalently, Lagrangian Weyl stabilizer states
     of size `d^{|κ|}`), and `BoundMagicQudit.wigner_negative_not_distillable_of_wigner_neg_all` /
     `BoundMagicQudit.wigner_negative_exact_not_distillable_of_wigner_neg_all` prove for **every
     odd `d ≥ 5`** (with no primeness or squarefreeness hypothesis) that Luo's `σ` cannot distill
     any Wigner-negative pure target `ψ` on any finite register `κ`.
   What remains outside scope: non-squarefree odd `d` counterexamples excluding Wigner-positive
   non-Clifford subgroup states outside `B_n^{(d)}` (which all lie in `B_n^{(d)}` by
   `pureProj_mem_boundSet_iff_wigner_nonneg`).
4. **The `d = 3` case and structural barrier.** `DiscreteWigner.lean` proves that every
   `ρ ∈ B_n^{(3)}` (and every state reachable from it by stabilizer operations) has nonnegative
   discrete Wigner function on every finite register (`BoundMagicQudit.wigner_nonneg_of_mem_boundSet_three`,
   `BoundMagicQudit.exists_wigner_neg_mem_boundSet_iff`), while `STAB_n^{(3)} ⊊ B_n^{(3)}` already
   holds for every `n ≥ 1` (`BoundMagicQudit.stabSet_ssubset_boundSet_qutrit`,
   `BoundMagicQudit.qutrit_bound_magic_every_n`). Wigner-negative `d = 3` bound magic outside
   `B_n^{(3)}` (Faisal, arXiv:2611.34921) remains outside scope. `DiscreteWigner.lean` also proves
   the sharp `1 / d^n` PPT Weyl weight bound (`BoundMagicQudit.IsPPTWeyl.le_inv_pow`), Gross's
   discrete Hudson theorem (`BoundMagicQudit.pureProj_mem_pureStab_iff_wigner_nonneg`), and forward
   VFGE Theorem 2 (`BoundMagicQudit.Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg`).
