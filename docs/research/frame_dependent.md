# Frames whose noise depends on the frame (paper, one page)

Setting: `FrameSquaringCircuit` / `FrameSquaringThreshold`. Here the noise unitary after location `x`
also depends on the frame `F`: `N_{x,F} = N_x + Δ_{x,F}`, with `‖Δ_{x,F}‖ ≤ δ` in operator norm on
system ⊗ bath, for every `F`. Randomized compiling (Wallman–Emerson, arXiv:1512.01098) treats this
approximately, for Markovian noise.

## 1. Per location, `δ` counts at first order, like a rate

The frame-averaged map of location `x` is `T_x(Y) = avg_F U_F Y U_F*` with
`U_F = (P_F ⊗ 1)* N_{x,F} (P_F ⊗ 1) K_x`. Write `V_F` for the same expression with `N_x` in place of
`N_{x,F}`. Then

* `T_x = Tw_x + R_x`, where `Tw_x` is the twirled map of `FrameSquaringCircuit`: a sum over Pauli
  labels `e` of `(P_e K_x ⊗ K_{x,e}) Y (…)*`.
* `R_x = avg_F (U_F Y U_F* − V_F Y V_F*)`. Each term has diamond norm at most
  `‖U_F − V_F‖ (‖U_F‖ + ‖V_F‖) ≤ 2δ`, so `‖R_x‖_⋄ ≤ 2δ`, on system ⊗ bath, whatever the bath.

`R_x` is not completely positive. Its off-diagonal terms, `e ≠ e'`, are coherent; this is the
observation of the earlier message. In the L1 (quasi-probability) accounting a threshold proof
uses, `R_x` still has weight `2δ`, which is first order. This is the same order as a coherent error
of amplitude `δ`, whose diamond norm is also `O(δ)`. So `δ` is not squared. It enters as a rate
next to `p = (9/2)ε²`.

## 2. The expected statements

* **(a1) Robustness, any circuit.** Composing the `T_x` and expanding the product of `Tw_x + R_x`,
  every term with at least one `R` has trace norm at most `∏ ‖R‖_⋄`. The deviation from the
  frame-independent law is therefore at most
  `(1 + 2δ)^T − 1 ≤ 2δT e^{2δT}`, or by a plain hybrid argument at most `2δT` (statistical distance
  at most `δT`). This holds with the bath and with measurements: instruments are completely
  positive and trace non-increasing. **Limit:** this is not a threshold. It needs `δ ≲ 1/T`, and
  `T` grows like `450^l`.
* **(a2) Threshold, expected.** The level-reduction counting of the tower, run on the expansion
  `∏_x (Tw_x + R_x)` with `R`-locations as bad locations of weight `2δ` and the Pauli histories of
  the `Tw` part with weights from `sum_weight_superset_le`, should give a threshold of the form
  `(9/2) ε² + c δ < p_th`, with `c` a small constant.

## 3. What is missing for (a2), and why `FaultWeights` does not suffice

* `FaultWeights` and `wrongProbQ_tower_le_weights` (branch `cultivation-limits-lean`,
  `FT/Tower/Coherent/Clifford/Exact.lean`) bound `‖∑_{Φ bad} W_Φ‖` in operator norm, for a single evolution. With
  the frames purified into the bath, the evolution is block diagonal in `F`. Its operator norm is
  the maximum over `F`, so the twirled part keeps amplitude `ε`, not `ε²`. The gain of the frames
  appears only after averaging over `F`: in a mean square, or in the quasi-probability L1
  accounting. So that theorem gives `ε, δ ≲ 1/cohX`, a threshold of the coherent type without the
  frame gain.
* The tower theorems that do give `p = (9/2) ε²` (`towerS_born_statDist_le`, `inj_statDist_le`)
  take `AdvNoise`: nonnegative weights and Pauli realizations. `R_x` is neither.
* What is needed is one of:
  * (i) Level reduction for quasi-probability fault expansions. Each location gets a signed
    superoperator supported on its qubits, with an L1 weight. Lemma 14.5 is needed in superoperator
    form: an expansion confined to a non-malignant set decodes correctly.
  * (ii) The operator-norm tower counting (`norm_sum_cbadS_ne_le_exact`) redone for mean-square
    norms over random frames.

  Either is a new tower theorem. My estimate is well over 300 lines, so it is not proposed as the
  next step.

## 4. Candidate: the Markovian case under the Aharonov–Ben-Or theorem (not done)

Without a bath, the framed location is `T_x ∘ gate`, with
`‖T_x − id‖_⋄ ≤ 2 (1 − p₀) + 2δ`. Here `1 − p₀ = ∑_{e ≠ 0} |c_e|² ≤ 4^{-n} ‖N_x − 1‖_F² ≤ ‖N_x − 1‖²`.
So framed Markovian noise satisfies the hypothesis of the library's general-local-noise thresholds
(`theorem14_onWires` and the location-specific diamond variant in
`AharonovBenOr/Threshold/Backend`), with distance `2 ‖N_x − 1‖² + 2δ` in place of `2 ‖N_x − 1‖`.

* That twirling turns a diamond distance `2η` into about `2η²` is known from randomized compiling
  (Wallman–Emerson, arXiv:1512.01098; Kueng et al., arXiv:1510.05653).
* Those thresholds cover only the Aharonov–Ben-Or construction, not the Steane/STower tower.
* The bridge, casting the framed location as an Aharonov–Ben-Or replacement channel through the
  channel types of `QICLean` and `NearIdentity`, is estimated at 250–400 lines.
