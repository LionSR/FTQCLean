# Coverage of the binomial codes (Michael et al.)

**Source.** M. H. Michael, M. Silveri, R. T. Brierley, V. V. Albert, J. Salmilehto, L. Jiang and
S. M. Girvin, *New class of quantum error-correcting codes for a bosonic mode*, arXiv:1602.00008v3,
Phys. Rev. X 6, 031006 (2016). Read in full from the TeX source, December 2026. Equation numbers
are the printed ones.

**Statuses.** *proved*: a Lean theorem states the assertion. *narrower*: a Lean theorem states a
part of it; the part is named. *missing*: a mathematical assertion with no Lean theorem. *source*:
the assertion is wrong or imprecise as printed; the correction is given. Several sentences that
make one assertion have one row. Descriptions of experiments, motivations and definitions have no
row. "By hand" means that the assertion was checked on paper or numerically, not in Lean.

**Setting.** The library works in a truncated Fock space, `Fock.lossOp`, with room for every photon
number that occurs. The names below are in `Fock`, `Fock.Binomial` or `Fock.SpacedCode`.

## Sections I to II.A: the codes

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| The binomial words (7) are orthonormal | proved | `Fock.Binomial.word_orthonormal` |
| Code (2) corrects `{1, a}` | proved | `Fock.Binomial.kitten_corrects`, `kitten_word_zero`, `kitten_word_one` |
| Code (2) has mean photon number 2 and error words `3`, `1` | proved | `Fock.Binomial.mean_photon`, `Fock.Binomial.annihilation_mulVec_kitten_zero`, `Fock.Binomial.annihilation_mulVec_kitten_one` |
| Code (3) corrects `{1, a, a², n}` and, alternatively, `{1, a, a†, n}` | proved | `Fock.Binomial.corrects_two_two_loss`, `Fock.Binomial.corrects_two_two_loss_gain`; the words are `Fock.Binomial.word_two_two_zero`, `Fock.Binomial.word_two_two_one` |
| Error words of code (3) and the dephased state (4) | proved | `Fock.Binomial.annihilation_mulVec_word_two_two_zero`, `Fock.Binomial.annihilation_mulVec_word_two_two_one`, `Fock.Binomial.numOp_mulVec_word_two_two` |
| Code (5) corrects `{1, a, n}` | proved | `Fock.Binomial.corrects_two_one`; the words are `Fock.Binomial.word_two_one_zero`, `Fock.Binomial.word_two_one_one` |
| The codes (7) with `S = L + G`, `N = max(L, G, 2D)` correct the set (6) | proved | `Fock.Binomial.corrects_loss_gain_dephasing`, for `S ≥ L + G` and `N ≥ max(L, G, 2D)` |
| The moments of `n` up to order `N` agree, (8) and Appendix B | proved | `Fock.sum_even_choose_eval_eq_sum_odd`, `Fock.SpacedCode.spacedCode_powMoment_eq` |
| Conditions on moments are equivalent to correction of losses | proved | `Fock.SpacedCode.corrects_loss_iff` |
| Generalized parity: `ℓ ≤ S` losses move the code to different classes mod `S + 1` | proved | `Fock.SpacedCode.detects_loss`, `Fock.rotOp_mulVec_lossOp_word` |
| The codes with `S > 2N` herald `S - 2N` further errors (Fig. 1) | proved | `Fock.SpacedCode.heralds_loss`, `Fock.Binomial.card_heralded_shifts`, `Fock.Binomial.heralds_loss_of_two_mul_lt` (`BinomialQudit.lean`) |
| Dephasing up to order `⌊max(L, G)/2⌋` comes for free | proved | The choice of `D` in `Fock.Binomial.corrects_loss_gain_dephasing` |
| Superpositions of correctable errors are correctable | proved | `QCode.corrects_span_iff` |
| Condition (11) on `(a†)^j a^k` | narrower | `Fock.Binomial.corrects_shift_dephasing` has the errors `n^d a^ℓ`, `n^d (a†)^g` |
| Correction of `A = Σ ξ_jk (a†)^j a^k`, (12) | source | The printed range `0 ≤ j - k ≤ G`, `0 ≤ k - j ≤ L` forces `j = k`. Corrected, with `-L ≤ j - k ≤ G`: `Fock.Binomial.corrects_creation_annihilation`. The example `a† + n²` needs `N ≥ 4`, not `N ≥ 2`: `Fock.Binomial.not_corrects_creation_add_numOp_sq` |
| Qudit words (9) with extended binomial coefficients: equal moments, correction | proved | `Fock.BinomialQudit.spacedCode`, `Fock.BinomialQudit.word_orthonormal`, `Fock.BinomialQudit.powMoment_eq`, `Fock.BinomialQudit.corrects_loss`, `Fock.BinomialQudit.corrects_lossDeph`, `Fock.BinomialQudit.detects_loss` (`BinomialQudit.lean`) |

## Section III: approximate correction

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| The channel has the Kraus operators (15) and they are complete (Appendix D) | narrower | The operators (15) are complete: `Fock.sum_lossKraus`, on the truncated space. That they solve the master equation is missing |
| The master equation (13) has the solution (14) | missing | Needs the differential equation for the semigroup |
| Without a jump, code (2) changes by (16) | proved | `Fock.Binomial.kitten_noJump_exact`, `Fock.Binomial.kittenOrth` (`BinomialApproxRecovery.lean`) |
| `U₀` of (17) is unitary and restores the state to first order | proved | `Fock.Binomial.kittenNoJumpUnitary_unitary`, `Fock.Binomial.kittenNoJumpUnitary_mulVec_noJump`, `Fock.Binomial.kitten_noJump_exact_unitary_recovery` (`BinomialApproxRecovery.lean`, restoring the no-jump state to all orders in `x`) |
| Recovery of code (2) up to `O((κδt)²)`, (18) | proved | `Fock.Binomial.exists_lossRecovery_exp` at `N = S = L = 1` (`BinomialApproxRecovery.lean`, with explicit CPTP recovery `Fock.SpacedCode.lossRecovery`) |
| Splitting (19) of `E_ℓ` with remainder `O((κδt)^{L+1/2})` | source | The order holds for `ℓ = 1`. For `ℓ ≥ 2` the first dropped term is of order `L + 1 - ℓ/2`; the final result (25) is not affected (`Fock.Binomial.exists_lossRecovery_exp`). The expansion also drops the factor `e^{ℓκδt/2}` that comes from moving `a^ℓ` to the left (`Fock.lossKraus_eq`) |
| `⟨W_σ\|B_ℓ† B_ℓ\|W_σ'⟩ = β_ℓ δ_σσ'`, (22a) | source | Exact when `ℓ + 2k ≤ L` (`Fock.SpacedCode.eq22a_poly_exact`). For `ℓ = 0`, `B₀† B₀` has degree `2L` in `n`: for code (2) the two values are `1 - 2x + 2x²` and `1 - 2x + x²` (`Fock.Binomial.kitten_B0_word_zero`, `Fock.Binomial.kitten_B0_word_one`, `Fock.Binomial.kitten_eq22a_ne_at_zero`). The exact weights agree up to `O((κδt)^{L+1})` (`Fock.SpacedCode.abs_lossWeight_sub_le`) |
| Recovery up to `O((κδt)^{L+1})`, (25) | proved | `Fock.SpacedCode.entFidelity_lossRecovery_ge`, `Fock.SpacedCode.exists_lossRecovery_exp`, `Fock.Binomial.exists_lossRecovery_exp`, and qudit extension `Fock.BinomialQudit.exists_lossRecovery_exp` (`BinomialApproxRecovery.lean`, explicit CPTP recovery with non-asymptotic infidelity bound `≤ x^(L+1) (2^L + 1/2) (M / (L+1)!)` for all `x ≥ 0`) |

## Section IV: performance

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| `n̄ = (L + 1)²/2` for `S = N = L` | proved | `Fock.Binomial.mean_photon` |
| `P_{L+1}/δt ~ κ (κδt)^L L^{L+1}`, (26) | source | The factor `⟨(a†)^{L+1} a^{L+1}⟩/(L+1)!` also grows by an exponential in `L`: proved in `Fock.Binomial.lossTailCoeff_two` (`= (147/64) · 2³ ≈ 2.30 · 2³` at `L = 2`) and `Fock.Binomial.lossTailCoeff_ge_exp` (`≥ ((e/2)^(L+1) / (2e(L+1))) · L^(L+1)` for every `L ≥ 1`) |
| For fixed `δt` a finite `L` is optimal | missing | Follows from the growth of the factor above |
| `L = 1` beats the naive code for `δt ≲ 0.4/κ`, larger codes win below `0.2/κ` (Fig. 2) | missing | Recomputed numerically: the curves cross between `0.35` and `0.4` and between `0.15` and `0.2` |

## Section V and Appendices G, H: other codes

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| The two-mode code (28) corrects one loss, with the error words (29) | missing | 150 lines; the library has no two-mode Fock space |
| Its rate of uncorrectable errors is three times that of code (2) | missing | Checked by hand: 6 against 2 |
| Difference of the mean photon numbers of the cat words, (32), and `n̄ ≈ 2.32` at its zero | missing | Checked by hand |
| Without a jump a cat state stays a cat state | source | The relation holds up to the norm, and with the exponent `κδt/2` |
| For `N → ∞` the binomial codes tend to cat codes | missing | A limit of distributions |
| The permutation-invariant codes (33) tend to the binomial codes, (34) | missing | A limit `M → ∞` |
| The GKP code corrects shifts `\|u\|, \|v\| ≤ √π/2` | source | The inequality has to be strict: the shifts by `±√π/2` differ by a logical operator. The strict statement is `GKP.sub_mem_of_distGE` with `GKP.squareCode_distGE` |
| Commutators and group commutator in Appendix G (two-mode control) | source | The group commutator gives `e^{-[A,B]δt²}`; two commutators with `σ` have slips of sign and of a factor 2; the dephasing phase misses an `i` |
| The `√17` code is orthogonal and has mean 1.56; it corrects `{1, a}` | proved | `Fock.Sqrt17.word_orthonormal`, `Fock.Sqrt17.mean_photon`, `Fock.Sqrt17.mean_photon_bounds`, `Fock.Sqrt17.corrects_one_loss` (`Sqrt17Code.lean`) |
| The matrix element `⟨W\|E₀† E₁\|W'⟩` of the `√17` code | source | Corrected and proved (`Sqrt17Code.lean`): `Fock.Sqrt17.star_word0_lossKraus_dotProduct_word1` gives `√(1 - e^(-x)) · (2/3) √(5 - √17) · (1 - e^(-3x))` with leading term `+2 (κδt)^{3/2} √(5 - √17)` (`Fock.Sqrt17.leading_E0_E1_overlap`), positive for `x > 0` |
| Coefficient of `v \|E¹_↓⟩` in the state after a jump | source | Corrected and proved (`Sqrt17Code.lean`): `1 + \|u\|² γ₁ κδt` with a plus sign (`Fock.Sqrt17.gamma1_eq`, `Fock.Sqrt17.jumpErr_dotProduct_lossKraus`, `Fock.Sqrt17.jump_state_firstOrder_coeffs`) |
| The `√21` code has mean 1.79 and second-order rate 2.33, against 3 and 5.25 for the binomial code with `N = 1`, `S = 2` | missing | Checked by hand (100 lines) |

## Sections VI, VII and Appendices A to F

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| Logical `Z` and `X`, (37) to (39) | narrower | `Fock.rotOp_mulVec_word_logical` (and `Fock.BinomialQudit.rotOp_mulVec_word_logical`) gives `Z` as a rotation; `Fock.Binomial.logicalX`, `Fock.Binomial.logicalX_unitary`, `Fock.Binomial.logicalX_mulVec_word` (`BinomialQudit.lean`) give the unitary reflection `X = I - 2\|W_-⟩⟨W_-\|` of (38); residual unitaries are missing |
| The conditional unitaries (A1), (A2) are unitary and correct | missing | 60 lines |
| The words in the dual basis, (B5) | proved | `Fock.Binomial.dualWord`, `Fock.Binomial.dualWord_apply`, `Fock.Binomial.dualWord_orthonormal`, `Fock.Binomial.dualWord_mem_code` (`BinomialQudit.lean`) |
| The extended binomial coefficients are the coefficients of `(1 + x + … + x^{d-1})^n`, (C2) | source | With `binom(n, m)_1 = 1` for every `m`, as printed, the recursion (C1) fails for `d = 2`; it needs `binom(n, m)_1 = δ_{m0}`. Corrected and proved: `Fock.extBinom`, `Fock.extBinom_two`, `Fock.extBinom_generating` (`BinomialQudit.lean`) |
| The sum (C3) vanishes for every nonzero power of `w` | source | For powers that are not multiples of `d`. Corrected and proved: `Fock.sum_extBinom_root_pow_eq_zero` (`BinomialQudit.lean`) |
| The extended words have equal moments up to order `N`, (C5) to (C7) | proved | `Fock.BinomialQudit.powMoment_eq_avg`, `Fock.BinomialQudit.powMoment_eq`, `Fock.BinomialQudit.moment_eq`, `Fock.BinomialQudit.corrects_loss`, `Fock.BinomialQudit.corrects_lossDeph` (`BinomialQudit.lean`). The text says "`μ = 0, …, d`" for `d` words, and "for all `\|ℓ - ℓ'\| < S + 1`" where `ℓ ≠ ℓ'` is needed |
| `α₁` and `α₂` for the extended words, (C8) | proved | `Fock.BinomialQudit.mean_photon`, `Fock.BinomialQudit.second_powMoment`, `Fock.BinomialQudit.second_moment` (`BinomialQudit.lean`); `α₁` for `d = 2` is also `Fock.Binomial.mean_photon` |
| Which Lindblad operators the codes correct to a given order, (E1) to (E5) | missing | The general statement of Appendix E; the examples `(L, G, N) = (2, 1, 3)` and `(4, 1, 4)` were checked by hand |
| Optimal time step with an unfaithful recovery (Appendix F) | missing | Checked by hand |

## Results of others, quoted

The Knill–Laflamme conditions (`QCode.corrects_iff_forall_exists`), the
two-mode code of Chuang, Leung and Yamamoto, the cat codes, the permutation-invariant codes, the GKP
code, universal control of a cavity, the relation of entanglement and process fidelity, and the
identities for polynomial coefficients. They are not counted.
