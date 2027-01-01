# Lake's decoder at finite speed: a pattern with slow decoding (paper proof, draft)

Status: **draft; first review by cubic-barrier received (gaps A–F below, §6). v₀ = 43 is WITHDRAWN:
v₀ is to be determined (review estimate ≈ 75–80). Nothing here is in Lean.** Parts (1) and (2) are proofs up to the
routine checks named. Part (3) is a proof sketch with explicit inequalities. Its constant v₀ is
crude (of order 50); numerically the statement holds already at v = 3.
Scripts: `docs/research/lake/lake_window/` (`recur.py`, `deep.py`, `late_win.py`, `margins.py`,
`runs_win.py`). Background: `lake_finite_v_turn.md` (route (a)) and `lake_finite_v_collapse.md`
(cubic-barrier's criterion and time induction).

Source: E. Lake, arXiv:2506.03266, Definition 3.1 (finite speed v) and the proposition
"Gerrymandering" (speed ∞). The pattern below is **not** Lake's. It is a two-copy variant chosen
so that the finite-v argument closes.

## 0. Conventions (speed ∞)

The error set is a finite set of edges of ℤ, i.e. a union of maximal *runs* [a, b) separated by
*gaps*. The anyons are the run ends. One step of `LakeInf.step`: each anyon moves one site toward
its strictly nearer neighbouring anyon, flipping the edge it crosses. It does not move on a tie,
and moves toward its only neighbour if it has one. In run language, an end of a run of span s
that faces a gap d *approaches* (moves into the gap) if d < s, *recedes* if d > s, and stays if
d = s. If both ends facing a gap approach, the gap shrinks by 2 per step and closes after
⌈d/2⌉ steps; the two runs merge. A gap of 1 closes in one step because the flip set is a set.
These are the facts behind `LakeInf.Runs.step_eq` (`InfRuns.lean`).

## 1. The family and the speed-∞ schedule

**Definition.**
- L₀ = 3, O₀ = 1³ (three error edges).
- For j ≥ 0: G_j = max(1, round(α_{j mod 2} L_j)) with (α₀, α₁) = (0.26, 0.08).
- O_{j+1} = O_j 0^{G_j} O_j, so L_{j+1} = 2L_j + G_j.

The weight of O_l is 3·2^l, and O_l is a palindrome.

Inside O_l, two consecutive copies of O_i are separated by G_j, where j ≥ i is the level of their
lowest common ancestor. Hence O_{2k+2} = A g B h C g D, with A, B, C, D copies of O_{2k},
g-gaps G_{2k} and middle gap G_{2k+1}.

**Recurrence.**
- a₂ = t₂ = 4.
- For k ≥ 2: S_k = L_{2k} − 2a_k, g_k = G_{2k} + 2a_k, h_k = G_{2k+1} + 2a_k, and
  a_{k+1} = t_{k+1} = a_k + ⌈g_k/2⌉.

**Lemma 1.1 (inequalities).** For every k ≥ 2:
- (I1) g_k < S_k and h_k < S_k;
- (I2) G_j + 2a_k > S_k for every j ≥ 2k+2;
- (I3) ⌈h_k/2⌉ ≤ ⌈g_k/2⌉.

The relative margins (S_k − max(g_k, h_k))/S_k and (min_{j≥2k+2} G_j + 2a_k − S_k)/S_k are
≥ 0.587 and ≥ 0.047 respectively (`recur.py`: exact integer check for k = 2..39).

*Proof.* Put λ_j = L_{j+1}/L_j = 2 + α_{j mod 2} + ε_j with |ε_j| ≤ 1/(2L_j), and
r_k = a_k/L_{2k}. Then
- r_{k+1} = (2r_k + α₀/2 + O(1/L_{2k})) / (λ_{2k} λ_{2k+1});
- this contracts with factor 2/(λ₀λ₁) ≈ 0.43 to r* = (α₀/2)/((2+α₀)(2+α₁) − 2) = 0.04813.

Every quantity in (I1)–(I3), divided by L_{2k}, is an explicit continuous function of
(r_k, λ_{2k}, …, λ_{2k+3}) with the limits I1 → 0.6058, I2 → 0.0470, and h/g → 0.778 < 1.
The deviation from the limit is ≤ C(0.43^k + 1/L_{2k}), and the exact check covers k ≤ 39,
where that bound is below 10⁻¹⁰. For j ≥ 2k+4, G_j ≥ G_{2k+5} ≈ 0.85·L_{2k+2} ≈ 4.0·L_{2k} > S_k (the odd j are the smaller ones;
the binding case is j = 2k+3: 0.946 L_{2k} against S_k = 0.904 L_{2k}). ∎
*(To do for the final text: write the explicit C. It is routine.)*

**Theorem 1 (speed-∞ schedule).** Let l ≥ 4 and 2 ≤ k ≤ ⌊l/2⌋. At time t_k the error set of
`LakeInf.step^[t_k] (O_l)` is the union over all copies of O_{2k} in O_l (at offset p) of the
runs [p + a_k, p + L_{2k} − a_k). Consequently the decoding time is exactly
T_∞(O_l) = ⌈L_l/2⌉.

*Proof.* By induction on k.

*Base, k = 2.* A direct computation of O₄ (71 edges) alone gives the run [4, 67) at t = 4
(`runs_win.py`, the line t = 4). *(Corrected after review: copies of O₄ next to a G₅ = 13 gap exist,
so "G_j ≥ 18" was wrong.)* The base case is checked on O₆ (333 edges), which contains every
adjacency type up to G₅: at t = 4 its error set is the union of the eight runs [p + 4, p + 67)
(`runs_win.py`, the line t = 4 for l = 9). For l > 6, the outer ends of the copies of O₆ face gaps
G_j ≥ G₆ = 87 with their own spans ≤ 63 up to t = 4, so they move as in O₆. (The ties at distance 3 at t = 0, which are G₃ = 3 against span 3, are internal to O₄ and
covered by the computation.)

*Step, k → k+1.* At t_k take a group A g B h C g D. During the phase, each run end does the
following.
- A: the outer end faces G_j with j ≥ 2k+2. By (I2) G_j + 2a_k > S_k, and the gap grows while A's
  span stays S_k (one end recedes, one approaches), so it recedes throughout. The inner end faces
  g < S_k (I1) and approaches. D is the mirror image.
- B, C: both ends face g or h < S_k (I1). Both approach, and their spans grow.

By (I3) the h-gap closes at t_k + ⌈h_k/2⌉ ≤ t_k + ⌈g_k/2⌉. Then the merged run BC has span
> S_k, and its ends still face the shrinking g-gaps, so they keep approaching. Both g-gaps close
at t_k + ⌈g_k/2⌉ = t_{k+1}, simultaneously by symmetry. At that time the group is the single run
[p + a_k + ⌈g_k/2⌉, p + L_{2k+2} − a_k − ⌈g_k/2⌉) = [p + a_{k+1}, p + L_{2k+2} − a_{k+1}). Groups do
not interact, since every gap between groups recedes.

*Top level.* If l = 2K, the last phase leaves one run [a_K, L_l − a_K). Its two ends approach
each other, so it disappears ⌈(L_l − 2a_K)/2⌉ steps later, giving T = a_K + ⌈(L_l − 2a_K)/2⌉ =
⌈L_l/2⌉. If l is odd, the top level is O_{2K} G_{2K} O_{2K}: a phase with a single g-gap, which
again ends in one run. ∎ (Checked against simulation: T = 1770, 3681, 8318 for l = 9, 10, 11.)

**Corollary 1.2 (growth).**
- L_{2k+2}/L_{2k} → (2+α₀)(2+α₁) = 4.7008.
- Hence T_∞(O_l) ≥ c·4.7008^{l/2} = c·w^{κ} with w = 3·2^l the weight and
  κ = log 4.7008 / log 4 = 1.1165.
- In the probabilistic argument (as in `InfAsymp`), this gives E[min(τ, N)] ≥ (log N)^{κ − o(1)}
  at speed ∞.

**The turns.** An end facing G_j recedes in every phase k with 2k+2 ≤ j. It turns at
t_{⌊j/2⌋}: it then faces g_{k'} (j = 2k') or h_{k'} (j = 2k'+1) of phase k' = ⌊j/2⌋, and by (I1)
it approaches. Just before t_{k'}, the turning end x belongs to an outer unit (span S_{k'−1}) of
the group that is merging into its new run.

The sources x reads in order on its far side (the "rungs") are:
- the other end of its own unit, at distance R_i = S_{k'−1};
- after the merge, the in-flight signals of the far end of the middle run, at distance
  R_{i+1} = S_{k'} − S_{k'−1}.

All other merge points are shielded until the merge, then dark. With D = g_{k'} or h_{k'},

  μ_g = (S_{k'} − 2S_{k'−1} − g_{k'})/g_{k'} → 0.457,  μ_h → 0.874

(`recur.py`; the minimum over k' ≥ 3 is μ_g = 0.430 at k' = 3).

## 2. Finite v: start-up

The run is `LakeFin.run v (O_l)` with trivial initial messages. Anyons move by at most one site
per step and are never created. Each anyon of `run v E t` comes from an anyon of `run v E (t−1)`
within distance 1 (the `LocalRule` property, `FiniteVGerry`). At step t, a reading of a
neighbour at distance d is either 0 (no signal yet) or the retarded distance to that neighbour's
world-line (`Mp/Mm_pos_le_of_track`, `Mp/Mm_eq_zero_or_lt_of_ray`, `FiniteVRetard`). A
neighbour that has been static and within distance v for one step is read exactly.

**Lemma 2.1.** If v ≥ 71, the finite-v run agrees with the speed-∞ run up to t₂ = 4. More
precisely, at time 4 the error set is that of Theorem 1 with k = 2, and every message field
inside a copy of O₄ is the field of an exact read of its current neighbours.

*Proof.* Up to time 4, every internal distance of a copy of O₄ is < 71 ≤ v, so each step reads
the current internal neighbours exactly. The outer ends read their own run (distance < 71)
exactly and the far gap (≥ 18) either exactly or as 0. In both cases they recede, as at speed ∞.
Ghost signals of internal merges travel < 71 sites and are overwritten within the step. ∎

**For 40 ≤ v < 71** (or any v₀ ≤ v < 71) the base case is a finite computation: one simulation
of O₄ with a far right and left neighbour per v. In Lean this is a `decide` over a 71-site
window, as for `step_eq_lift`. It gives a configuration at time t₂(v) ≤ 4 + ⌈71/v⌉ within
offset w₂ ≤ 71/v of the speed-∞ one.

## 3. Finite v: the phase induction with the criterion

**Classification of ends in phase k.**
- *Turning ends:* the ends facing g_k or h_k. They turn at the start of the phase.
- *Certified recessors:* the outer ends facing G_j with j = 2k+2 or j ≥ 2k+4.
- *Free ends:* the outer ends facing G_{2k+3}, the h-gap of the next phase. Their margin I2 is
  only 4.7%, so they are allowed to do anything.

**Invariant P_k** at time τ_k (the last coalescence time over the copies):
- every copy of O_{2k} is one run whose ends are within w_k of the ideal p + a_k, p + L_{2k} − a_k;
- the outer ends adjacent to an h-gap of phase k are within w_k + 2⌈g_{k−1}/2⌉ (free slack);
- no anyon is inside a copy.

**Bounds used.** Q(d) = ⌈(d+1)/(v−1)⌉ + 1 is the lookback of a reading at distance d.

**(B1) Far readings of a receding step.** Let x recede at a step in phase k−1 or at the start of
phase k. Its far reading is either:
- the retarded distance to its own unit's far side (≤ S_{k−1} + 2w + Q), or
- a far-side leak through its unit's other end z. Here z moves away from x whenever it approaches
  its own gap, and the leaked value is ≤ distance to z's old position + z's near reading
  ≤ S_{k−1} + g_{k−1} + 2Q + 2w.

So F_max ≤ S_{k−1} + g_{k−1} + 2Q + 2w ≈ 0.268·L_{2k}. This uses `Mm_continue`,
`Mm_le_of_lip`, and `Mm_le_of_leak_bound` with F = the near reading of z.

**(B2) Clear far side after the transient.** Let x be a turning end at phase k, and let τ' be the
time at which x's own sub-unit end (rung R_i) has merged. After τ' + (R_i + Q)/(v−1) + 2, x's far
reading is 0 or ≥ R_{i+1} − 2w − Q, with R_{i+1} ≥ S_k − S_{k−1} − 2w. This uses
`Mp_eq_zero_or_lt_of_ray` along the merged run, and the fact that the middle run's far end is the
nearest live source or its in-flight signals.

**Theorem 3 (turn, phase k).** Suppose

  (C_k)  D_k + F_max + 4Q + 2δ_k < S_k − 2S_{k−1} − 4w_k,

where D_k = g_k + 2w_k is the gap at the turn and δ_k = (S_{k−1} + Q)/(v−1) + 3 is the length of
the transient. Then both ends of every g- or h-gap of phase k approach from
t₁ = τ_k + δ_k until the gap closes.

*Proof (cubic-barrier's time induction).* Let t ≥ t₁ be the first step at which some turning end
x does not approach.
- Its far reading is ≥ R_{i+1} − 2w − Q by (B2).
- Its near reading is either genuine, hence ≤ D + Q (`Mm_le_of_lip`), or leaked from a receding
  step e ≥ t − Q of its partner y.
- By minimality of t, e lies before t₁, where y's receding steps have far readings ≤ F_max (B1).
- So the leaked value is ≤ D + 2Q + F_max (`Mm_le_of_leak_bound`).
- (C_k) makes both bounds smaller than the far reading, so x approaches
  (`moveRF_of_leak_bound`), a contradiction.

This is exactly `LakeFin.Turn.merge_turn` with hF discharged on [t₁, T₁]. ∎

For the h-gaps (μ_h = 0.874), the same proof applies with D = h_k. The free slack only makes
h_k smaller, which helps.

**Theorem 3' (certified recessors).** For j = 2k+2 the margin (I2 for j = 2k+2) is 0.46·S_k. A
certified recessor's near reading is ≥ D(t) − 2Q, because its partner recedes and leaks only
increase the reading. Its far reading is ≤ S_k + 2w + Q + (transient leaks of its own unit's
inner end). Hence after the inner end's turn transient (≤ δ_k steps) it recedes at every step,
provided 3Q + 4w < 0.46 S_k. During the ≤ δ_k transient steps it may move either way.

**Free ends.** A free end does anything for at most the phase length Δ_k = ⌈g_k/2⌉ (+ δ_k).
- Its gap stays positive: h_{k+1} ≥ G_{2k+3} + 2a_k − 2(Δ_k + δ_k) ≈ (0.95 − 0.36)·L_{2k} > 0.
- Its receding steps still satisfy (B1).

So at phase k+1 it is a turning end with D ≤ h_{k+1} + 2w. Its own unit's span can be larger by
≤ 2(Δ_k + δ_k), and this enters (C_{k+1}) only through R_i and S_k of phase k+2. On the scale
L_{2k+4} that is ≤ 0.016.

**Offsets.**
- Each phase adds at most the transient δ_k plus the delay it causes to the closing of g_k: the
  outer ends recede ≤ δ_k extra steps.
- Hence w_{k+1} ≤ w_k + 2δ_k + 2Q, so w_k ≤ 0.17·L_{2k}/(v−1) + O(k) (geometric sum, ratio
  1/4.70).
- Asynchrony between copies (different τ's) is included in w_k: an end moves ≤ 1 per step.

**Explicit v₀.** Divide (C_k) by L_{2k} and use the limits:
- D/L = 0.356, F_max/L = 0.268 (including the 0.016 slack of R_i), (S_k − 2S_{k−1})/L ≥ 0.696 − 0.016.
- The margin is 0.712 − 0.016 − 0.268 − 0.356 = 0.072.
- The losses are 4Q + 2δ + 6w ≈ (1.42 + 0.54 + 1.02)·L/(v−1) ≈ 2.98·L/(v−1).

So (C_k) holds for v − 1 > 41, i.e. **v ≥ 43** for all large k. Theorem 3' needs only v ≳ 12. With
the base case (Lemma 2.1 for v ≥ 71, a finite computation for 43 ≤ v < 71), this gives:

**Theorem (finite v, isolated pattern).** For v ≥ 43 and every l ≥ 4, the run `LakeFin.run v O_l`
has at some time t* a single run containing an error edge at distance
≥ L_l/2 − a_{⌊l/2⌋} − w ≥ 0.40·L_l from every anyon. Hence, by
`LocalRule.anyons_ne_empty_of_far`, its anyons are non-empty until time ≥ 0.40·L_l ≥ c·w^{1.116}.

**Not covered here:**
- **The probabilistic statement at fixed v:** random background noise near the pattern. This is
  the finite-v analogue of `InfProb`/`InfAsymp` with `FiniteVBackground`/`FiniteVDecoupleMin`,
  and it is a separate step.
- **Smaller v:** v < 43 is not covered by this proof. Numerically, no late wrong move occurs and
  the decoding time equals T_∞ at every v ∈ {3, 6, 11, 12, 20} for l ≤ 11
  (`lake_finite_v_turn.md`).

**Weak points for the review:**
1. (B1)'s far-side leak bound uses z's *near* reading ≤ g_{k−1} + Q. This is genuine only if z's
   partner did not recede in z's lookback, which holds after z's own turn transient. Before it, a
   chain on the far side could add more. The bound needs an inner induction over phases, which
   P_{k−1} supplies.
2. (B2) assumes that only the middle run's far end lies between R_i and the far end of x's new
   run. If the h-merge and a g-merge are asynchronous by more than the margin, the order can
   differ. Both orders give R_{i+1} ≥ S_k − S_{k−1} − 2w (checked by hand for the g-first
   order: R_{i+1} = 2S_{k−1} + g_{k−1} ≥ that).
3. Free ends: the claim that their slack enters the criterion only at scale 0.016 needs a careful
   index check.
4. The tail bound C(0.43^k + 1/L) in Lemma 1.1 is not written out.

## 4. Plan: the probabilistic layer at finite v (paper plan, nothing proved)

Model: `LakeInf.exists_log_rpow_le_mean_time` (`InfAsymp`, `InfProb`, `InfHBG`, `InfWindow`,
`InfSlow`).
- **At v = ∞:** a window holds the *coarsened* pattern, i.e. the state at phase K, with an
  error-free zone of width D around every pattern edge. The background of level K′ is cleared by
  T = 2·16^{K′}, and the decoder is not finished before ≈ 6^l/4.
- **What changes at finite v:**
  - the pattern (§1–3, restarted at phase K);
  - the decoupling (light cones and domination instead of `FarApart` locality);
  - the background clearing;
  - the parameters.

**(i) Coarsened window pattern.**
- **Definition.** P_K = ⋃ over the copies p of O_{2K} in O_l of [p + a_K, p + L_{2K} − a_K): the
  speed-∞ state at t_K by Theorem 1.
- **Size.** It has 2^{l−2K} runs of span S_K, and its gaps are G_j + 2a_K (j ≥ 2K).
- **Zone.** With D ≥ S_K + 2T + O(Q), the zone around P_K contains every g- and h-gap of phase K.
  The forced region (runs plus zone) has size ≤ 2^{l−2K}·(S_K + 2D) = 2^l·(4.70/4)^K·O(1).
  With K = O(log l) this is 2^l·poly(l).
- **Start-up becomes simpler.** Started from P_K with trivial messages, nothing has merged yet,
  so there are no ghosts and no transients at phase K:
  - an end facing g/h reads its gap before its own span (g, h < S_K, distances read in order of
    arrival), so it approaches;
  - an end facing G_j (j ≥ 2K+2) reads its span first, so it recedes;
  - the only effect is a start-up delay ≤ S_K/v.

  So §2 (the O₄ computation and v ≥ 71) is replaced by a three-line argument. §3 runs from
  phase K with w_K ≤ S_K/v.
- **Slowness.** It persists until ≥ 0.40·L_l (Theorem of §3).

**(ii) Decoupling from the background.** At v = ∞ this is `slow_with_background` (`InfSlow`,
`InfThreeParts`: pattern P, near background G at distance ≥ D, outer background O at distance ≥ R).
At finite v use `LakeFin.decoupleMin` (`FiniteVDecoupleMin`) with `DomOKMin`:
- A pattern anyon's smaller nonzero reading is ≤ S_K + Q (its own run or its facing gap), at every
  phase, since spans only grow.
- The background lies at distance ≥ D − T − (light-cone drift).
- A background message, live or stale, therefore arrives with value ≥ D − T > own reading and never
  changes a move.
- "Some message": the own neighbour is nearer than any background, so its signal arrives first.
- The conditions become distance and timing inequalities, as in `FiniteVZone`/`FiniteVIsland`.
- The pattern's outer ends face the zone D > S_K, so they recede inward as at v = ∞.
- After T the background is empty. Its stale signals cross the zone with values ≥ D, so they are
  dominated.

**(iii) Background clearing at finite v: the real gap.**
- **What the library has:**
  - `LakeFin.background_decodedV` (`FiniteVBackgroundIndep`): every Gács island of level ≤ K′ is
    cleared by T = 2·B·Q^{K′}, with the same failure bound card·((2μ+3)Q p)^{2^{K′+1}}.
  - It takes `LakeFin.ErosionV v C C₀` as a hypothesis: erosion from **arbitrary** messages, the
    1D form of Lake's Cor. 4.6. That is not proved in the library.
  - What is proved unconditionally is `LakeFin.island_clear` (`FiniteVIsland`): one isolated
    island clears from **trivial** messages.
- **Why the multi-scale argument needs arbitrary messages.** It restarts each level from the
  messages the lower levels left behind.
- **Two ways to close it:**
  - (a) **Prove `ErosionV`.** Lake proves it for v > 2 with C ≈ (3v+5)/(2(v−1)). From arbitrary
    messages, stale signals arriving after k steps carry values ≥ kv, so they lose every comparison
    after width/v steps. The lock of `lake_finite_v_turn.md` (gap v+1, sustained by stale
    messages) died in every trial, which is consistent.
  - (b) **Avoid it.** Do a trivial-message multi-scale argument: decouple each level-k island from
    the lower-level debris by `decoupleMin`, as in (ii). The debris is at distance ≥ μQ^{k−1} and
    its signals are dominated. Then clear the island by `island_clear`. This is new: debris inside
    the island's own range is the hard case.
- **Recommendation:** (a). It is a statement of Lake's paper, it is needed by every finite-v
  background argument, and the docstring of `FiniteVBackground` says its formalization is "in progress elsewhere":
  check that first.

**(iv) Probability and asymptotics.**
- **v-independent pieces.** `InfProb` (windows, forced rates, second-order Bonferroni) and
  `InfHBG` (marginalization) do not use the dynamics beyond one implication, "event ⇒ not
  decoded at t". They carry over with the window width |O_l| + 2(R + B) and the deterministic
  input (i)+(ii)+(iii).
- **Parameters.** K′ = O(log l) and T = 2B·Q^{K′} = poly(l) (Q depends on v through μV).
  K = smallest with S_K ≥ c·(v+2)·T, so K = O(log l). D = S_K + O((v+2)T). R = O(L_l).
- **Exponent.** The forced region has 2^l·poly(l) edges, so log G(l+1) ≤ 2^{l+1}·poly(l)·log(1/p),
  while the mean time is ≥ 0.40·L_l/2 ≥ c·4.70^{l/2}.
  - Any exponent κ < log √4.70 / log 2 = 1.1165 is reachable: for κ = 21/20, 2^{21/20} = 2.07 <
    √4.69 = 2.166, i.e. 2^{21} < 4.69^{10}, and the poly(l) factors are absorbed for large l.
  - Take **κ = 21/20 as in `InfAsymp`**: (log N)^{21/20} ≤ E[min(τ, N)] for large N, at every
    fixed v ≥ v₀ = 43, and 0 < p ≤ p₀(v).
  - **The final exponent stays > 1.**

**Lean estimate for this layer** (×1.5 included; on top of the ≈ 4000 lines of §1–3; §2's
500-line base case becomes ≈ 150):

| Item | Content | Lines |
|---|---|---|
| (i) | Coarsened window pattern, start-up from P_K | 300 |
| (ii) | Finite-v three-part decoupling (pattern, near background, outer background) via decoupleMin and light cones | 900 |
| (iv) | Windows and Bonferroni: InfProb/InfHBG/InfWindow analogues (≈ 720 lines at v = ∞, mostly reusable) | 900 |
| (iv) | Asymptotics: InfAsymp analogue with the new parameters | 900 |
| (iii-a) | `ErosionV` (Lake Cor. 4.6, 1D, arbitrary messages) | ≈ 2500–3500, uncertain; not counted if done elsewhere |

Total without `ErosionV` ≈ 3000; with it ≈ 6000. Without (iii), the final theorem would carry
`ErosionV v C C₀` as a hypothesis, as `background_decodedV` does now.

## 5. Erosion from history-consistent fields (paper analysis; replaces (iii-a))

`LakeFin.ErosionV` is false (`LakeFin.not_erosionV`, coordinator's branch,
`docs/research/lake/lake_erosion_stale.md`). The counterexample uses stale values ≈ 2N that no history
from trivial messages can produce. This section restricts erosion to fields that do arise.

**Definition (HC, history-consistent at time τ).** A state s = ⟨E, m⁺, m⁻⟩ is HC of age τ if it is
`run v E₀ τ` for some finite E₀, i.e. it is reached from trivial messages at time 0.

**(1) Every run from trivial messages is HC at all times.** This holds by definition. The usable
consequence is `msgPi_of_hit`/`msgPi_of_no_hit` with m₀ = 0 (`FiniteVRetard`):
- every nonzero m⁺ at site r after step t equals the distance k ≤ (t+1)v along its backward ray to
  the first site holding an anyon k substeps earlier;
- in particular 1 ≤ m ≤ (t+1)v.

Nothing new is needed. ∎

**(3) The multi-scale clearing only applies erosion to HC states.** In `Covered.phaseV`
(`FiniteVBackground`), phase k restarts from `runFrom v s τ_{k−1}`, where s is the global state at
τ_{k−1}. So it is HC of age τ_{k−1}.

Restate the erosion hypothesis as **ErosionHC v C C₀ λ**: for every finite E₀, every τ, and every
interval [c, d) such that, at time τ,
- `run v E₀ τ` has its errors in [c, d) within a window [c − M, d + M], and
- M ≥ (v+2)·(C(d − c) + C₀ + λτ),

the window has no error at time τ + C(d − c) + C₀ + λτ.

The phase argument goes through with this in place of ErosionV.
- The light cone (`Agree.iterate`) is applied to the *global* run, not to a restarted one, so no
  arbitrary state ever appears.
- The recursion becomes τ_k ≤ (1 + λ)τ_{k−1} + C·2Q^k + C₀. For (1 + λ) < Q it gives
  τ_k ≤ 2CQ^k/(1 − (1+λ)/Q) + O(1), the same form as now.
- The isolation μQ^k must absorb (v + 2)·(that time), which changes μV by a constant factor.

So (3) holds with any λ < Q − 1, and λ = 0 is the natural target. This is a restatement of
`FiniteVBackground`/`FiniteVBackgroundIndep` with a stronger hypothesis on the history, not a new
argument. ∎ (sketch)

**(2) Erosion for HC fields: reduction to one lemma.** Take the stale note's proof (fronts
Lemma 2 and the theorem) with "stale" redefined relative to the restart. At time t ≥ τ, call a
reading **old** if it is 0 or ≥ (t − τ + 1)v. By (1), an old nonzero reading is a hit of a
world-line *before* τ (debris, or the island's own pre-τ positions). Call it **fresh** otherwise:
a hit of an anyon since τ, which, inside the isolated window, is an island anyon.
- (G′) Fresh readings are ≤ W + 2(t − τ) + 1 by (M). For v ≥ 3 and t − τ ≥ W/(v − 2), they are
  smaller than every old nonzero reading.
- (D′) An anyon with one fresh reading moves exactly as in a trivial run with the same fresh
  readings.
- Lemma 2 (fronts) and the theorem go through verbatim once **Lemma 1′** holds: from
  t₀′ = τ + ⌈W/(v−2)⌉ on, every island anyon with an island anyon on a side has a fresh reading on
  that side.
- In the hole argument for Lemma 1′, the only failure is the stale note's gap: an island anyon
  y = r + v that moves with **both readings old**. Its rays must have leaked past both its island
  neighbours (`LakeFin.Leak`), or past one neighbour while y is extreme on the other side.

**Lemma NL (needed, not proved).** In a run from trivial messages, no anyon with neighbours on
both sides moves while both readings are non-own. Here *own* means a hit of the current
neighbour's world-line, i.e. within the retardation band d(v+1)/(v−1) + 2. In words: there is no
double leak.
- With NL for interior anyons, the hole argument of Lemma 1′ closes as in `hole_mm`, giving
  ErosionHC with λ = 0, C = 3, C₀ = 3 + O(1).
- The extreme-anyon case (y extreme, one leaked side, one old side) needs a separate bound. A
  lock of the stale-note type would need old readings to alternate as in the counterexample. HC
  old readings are true retarded distances, at least (t−τ)v, to pre-τ world-lines. Such a lock can
  last at most as long as the rays still reach the history's support. That bounds its length by
  ≤ λ·τ for some λ = O(1/v), which (3) tolerates. **Not proved.**

**Numerics** (`lake_window/foreign.py`, `foreign_pat.py`, `dleak.py`; proxy for "own": nonzero
and ≤ d(v+1)/(v−1) + 2):

| Runs, all from trivial messages | Single-side non-own moves | Double (no own reading) moves |
|---|---|---|
| i.i.d. noise p ∈ {0.1, 0.3, 0.45}, L = 300–400, v ∈ {3, 6, 11}, 20 trials each | — | **0** |
| Window pattern, l = 8, v = 3 / 6 / 11 | 460 / 154 / 88 | **0** |
| Lake n = 6, l = 4, v = 3 / 6 / 11 | 472 / 104 / 32 | **0** |
| Random structured sets (runs with gaps ≤ 3v + 4, and dense blocks), v ∈ {2, 3, 4, 6}, 1500 each | — | **0** |

Single leaks are common; a double leak was never seen. The numerics support NL. A structural
reason is not known: both neighbours must recede at step boundaries satisfying the leak identity
on both sides at once.

**Status.**
- (1) is free.
- (3) is a restatement of the existing phase argument with the hypothesis ErosionHC, ≈ 400 lines
  (×1.5) of changes to new copies of `FiniteVBackground`/`FiniteVBackgroundIndep`.
- (2) reduces to Lemma NL, plus the extreme-anyon bound. **NL is open.**
- If NL holds, the fronts argument of `lake_erosion_stale.md` (estimated 700–1000 lines there)
  gives ErosionHC with explicit constants.

## 6. Revision of §3 after the first review (cubic-barrier, gaps A–F)

Units: L = L_{2k}, L′ = L_{2k−2} = L/4.70; S′ = S_{k−1} = 0.192L, g′ = 0.0758L, h′ = 0.059L,
g = g_k = 0.356L, h = h_k = 0.277L, S = S_k = 0.904L. The turning end x is the outer end of A′ in
the unit O_{2k} = A′ g′ B′ h′ C′ g′ D′. At the merge, the sources on x's far side lie at:
- A′'s inner end z: R_i = S′;
- B′'s right end (the h′ point): 2S′ + g′ ≈ 0.46L;
- C′'s right end: S − S′ ≈ 0.712L.

*(Review item A, last paragraph: the earlier "R_{i+1} = 2S_{k−1} + g_{k−1}" is the distance to
B′'s right end, 0.46L, not to C′'s, and it does not satisfy the inequality claimed. The correct
R⁺ in the dark case is S − S′ = 0.712L.)*

**(A) Dark h′-window: a real condition.** After z merges at τ′, x's far ray passes z's
annihilation point. It reads B′'s right end (0.46L) unless that world-line ended (at the h′ merge
τ_h) early enough:

  (A_k)  τ′ − τ_h ≥ (S′ + g′ + Q + 2w)/(v − 1).

At v = ∞, τ′ − τ_h = (g′ − h′)/2 = 0.0084L, and asynchrony between the four units costs 2w. If
(A_k) fails, R⁺ = 0.46L, while D + F_max ≈ 0.62L, so the criterion fails outright. (A_k) needs
v − 1 ≥ (S′ + g′ + 2ω)/((g′ − h′)/2), where w = ωL/(v−1).

**Other α do not help** (`vscan.py`). The free-end margin I2 > 0 at j = 2k+3 needs α₁ ≳ 0.075,
which keeps h′ close to g′. Smaller α₁ would widen (A) but breaks the speed-∞ schedule of
Theorem 1, because the ends facing G_{2k+3} would then approach in phase k. Over the admissible
grid (α₀ ∈ [0.2, 0.5], α₁ ∈ [0, 0.12], exponent > 1.02) the best v₀ by the crude constants below is
≈ 95, at (0.28, 0.08). The present (0.26, 0.08) gives ≈ 113. **Decision: keep (0.26, 0.08) and
raise v₀.** Option (iii) of the review (handle the visible h′-window directly) is not attempted.

**(B) Certified recessors: corrected margin.** The recessor's far ray skips its unit's inner end
whenever that end approaches g_k, which is the whole phase. So its far reading is
≤ S + g + Q + 2w ≈ 1.26L. Its near reading is ≥ G_{2k+2} + 2a_k − 2Q ≈ 1.32L. The margin is
(G_{2k+2} + 2a_k) − (S + g) ≈ 0.06L, not 0.46·S_k. Condition:

  (B_k)  (G_{2k+2} + 2a_k) − (S + g) ≥ 3Q + 4w.

Free ends (j = 2k+3) may therefore approach; the free-end clause already allows that.

**(C) Joint time induction from τ_k.** Fix a g- or h-gap of phase k with facing ends x < y, and
let τ_k be the later of the two coalescence times. Only y lies between x and its gap, so x's near
ray can skip only y (review item F). Define

  F_max = S′ + g′ + 2Q + 2w.

This bounds a far reading of x (or y) that has not yet passed its own z's merge: the z-ghost, or
a far-side leak through z, whose value is ≤ dist(z) + z's near reading ≤ S′ + g′ + 2Q.

*Claim J(t), for t ≥ τ_k.*
- (a) Every receding step of x or y in [τ_k, t] has far reading ≤ F_max.
- (b) From t₁ on, both x and y approach, where t₁ is the first time both far rays have passed
  their z-merges, t₁ ≤ τ_k + (S′ + g′ + Q + 2w)/(v − 1) + 2.

*Step.* Let x recede at time t, with J holding before t.
1. If x's far ray has not passed z's merge, its far reading is ≤ F_max, which is (a).
2. If it has passed, then by (A_k) the h′-window is dark, so the far reading is 0 or
   ≥ R⁺ − Q − 2w with R⁺ = S − S′ (`Mp_eq_zero_or_lt_of_ray`). A receding step needs the near
   reading to exceed this. The near reading is:
   - genuine, ≤ D + Q (`Mm_le_of_lip`); or
   - a leak from a receding step e ≥ t − Q of y. By J before t, e satisfies (a), so the leak is
     ≤ D + 2Q + F_max (`Mm_le_of_leak_bound`).
3. Under

     (C_k)  D + F_max + 4Q + 2(t₁ − τ_k) + 4w < S − S′,

   neither bound exceeds R⁺ − Q − 2w, so case 2 is impossible. Here D is the gap at τ_k, plus
   2(t₁ − τ_k) for the transient.

So every receding step falls under case 1, which gives (a). After t₁ both rays have passed, so
case 2 is the only one left and neither end recedes, which gives (b). The same argument applies
symmetrically to y. ∎

This is the restructured B1: it is an inductive hypothesis of a joint induction over both ends
from τ_k, as the review asks. (The original version started at t₁ and assumed (a) for the
partner's whole past; review item C.)

**Constants.** ω is the offset accumulated over earlier phases in units of L_{2k}. Each phase
adds ≤ 2(transient + Q) ≈ (2(S′ + g′) + 2g)·L_{2j}/(v−1), and summing over j < k gives
ω = (2(S′ + g′) + 2g)/(Λ − 1) ≈ 0.34 for Λ = 4.70. With Q ≈ g/(v−1):

| Condition | Margin (units L) | Losses × (v−1) | Needs v ≳ |
|---|---|---|---|
| (A_k) | (g′ − h′)/2 = 0.0084 | S′ + g′ + 2ω ≈ 0.95 | 113 |
| (B_k) | 0.06 | 3·1.32 + 4ω ≈ 5.3 | 92 |
| (C_k) | (S − S′) − (S′ + g′) − g = 0.087 | 4g + 2(S′ + g′) + 6ω ≈ 3.95 | 47 |

So **v₀ ≈ 115** with these crude constants. The review estimated ≈ 75 with ω ≈ 0.17. The
difference is the offset bookkeeping. A sharper ω (offsets only from certified transients, not
from 2Q per phase) would bring v₀ to ≈ 75. Either way v₀ is an explicit constant, not a function of
l. Numerically, nothing fails at v = 3.

**(D), (E), (F)** are fixed in the text above:
- (D): the G_j sentence in Lemma 1.1;
- (E): the base case on O₆;
- (F): only y lies between x and its gap.

On the review's lag question: in `LakeFin.stepF` the v message substeps run with the anyons fixed,
and then the feedback uses those fields. So a neighbour at distance ≤ v is read at its current
position in the same step. There is no lag relative to `LakeInf.step`, and the +j term of
`Mp_pos_le_of_track` concerns tracks that moved during the lookback.

**Open after this revision:**
- a second review pass on §6;
- the sharper ω;
- the probabilistic layer's background gate (§5, Lemma NL).

## 7. The extreme-anyon half of gate 2 (paper analysis and numerics; nothing proved)

Task: bound the stale-type lock of an extreme island anyon, built from history-consistent (HC)
values, by λτ, or find an example from trivial messages that lasts longer.

**The λτ formulation is the wrong measure.** Old readings, i.e. hits of pre-restart world-lines,
do not run out after ≈ τ steps. A backward ray from time t that crosses an anyon-free stretch
eventually hits the initial noise at time ≥ 0, which is present everywhere at density p, at a
distance ≈ (t − s)v. So old readings exist at all times, with values growing ≈ v per step. A
bound "the lock lasts ≤ λτ" can therefore not come from the *exhaustion* of old values, as it
does in the counterexample (stale values ≈ 2N run out after ≈ 2N steps). It has to come from the
*structure* of the comparisons.

**What sustains the counterexample (corrected).** An earlier version of this section said that
live far readings do not sustain the lock. That test seeded the stale fields only within 2v of the
pair, so the far readings were 0 until the far signals arrived, and the lock broke at once. With
the seed out to radius s, the distance of the far error runs (`sustain.py`, v = 3 and 6), the lock
**is** sustained by the live far anyons:

| v | s | Pair alive with far runs | Pair alive, same seed, no far runs |
|---|---|---|---|
| 3 | 16 | 32 | 6 |
| 3 | 32 | 64 | 11 |
| 3 | 80 | 160 | 27 |

So a seeded lock lasts about 2s steps, where s is the distance to the environment, not the age of
the history. In the multi-scale argument s ~ μQ^k, far above the island width. A lock, once
entered, would break the erosion budget. **Everything therefore hinges on seeding.**

**What the leak identities give (paper).** Let X read a leak through its nearer neighbour Y at
steps t₁ < t₂. With s_i = t_i − q_i, `leak_identity` gives
(Y(s₂) − Y(s₁)) − (X(t₂) − X(t₁)) = (q₂ − q₁)v, and |Y(s₂) − Y(s₁)| ≤ |s₂ − s₁|.
- *Consecutive away-moves are impossible (Lemma E₁).* Take t₂ = t₁ + 1 with X(t₂) = X(t₁) − 1,
  i.e. X moved away. Put u = q₁ − q₂. Then |uv + 1| ≤ |u + 1| forces u = 0 for v ≥ 2. In that
  case Y(s₂) = Y(s₁) − 1, so Y moved toward X between the two leak points, while the second leak
  needs Y to have moved away there. This is a contradiction, so two consecutive leak-caused
  away-moves through the same partner are impossible.
- *The period-2 lock is not excluded.* For t₂ = t₁ + 2 and X(t₂) = X(t₁) (away, then back),
  u = 0 is consistent when Y moves away, back, away. That is exactly the alternation of the
  counterexample. The identities alone cannot exclude it.
- *Speed ∞.* The suggested route "prove it at v = ∞, then perturb" does not apply: at v = ∞ the
  readings are exact and there are no leaks, so the statement is vacuous there. Leaks exist only
  at finite v.

**Seeding from trivial messages, numerics.** All runs start from trivial messages.
- `lockseed.py`: a random or palindromic centre island between two symmetric far error runs,
  v ∈ {2, 3, 4, 6}, 1350 trials. The centre region always empties within
  0.91·(4w + 2M/v + 10) steps. No lock.
- `osc.py`: i.i.d. noise p ∈ {0.3, 0.45}, v ∈ {2, 3, 6}. The longest back-and-forth streak of any
  anyon is 3–5 steps.
- `awayleak.py`: i.i.d. noise p ∈ {0.3, 0.4, 0.45}, v ∈ {2, 3, 6, 11}. A move *away* from the
  nearer neighbour caused by a nonzero leaked reading on that side occurs 0–6 times in
  ≈ 3600–8900 moves.
  - It never occurs on two consecutive steps of one anyon, as Lemma E₁ requires.
  - One period-2 recurrence was found (v = 6, p = 0.45). It is an interior anyon of a 5-anyon
    cluster, with a genuine reading on the other side, which decodes within 4 steps. It is not a
    lock.
  - A first version counted zero readings as leaks and reported spurious streaks; that is fixed.

**The needed statement (Lemma S, "no seeding", not proved).** In a run from trivial messages, no
pair X < Y enters the period-2 lock: gap v + 1, X reading a leak through Y in phase with Y's
recession, and the leaked value exceeding X's other reading.

E₁ (proved above, on paper) handles consecutive steps. S is about the period-2 pattern, which
the identities allow. The numerics have no lock and no extreme-anyon period-2 recurrence, but no
proof is known.

**Status.**
- The λτ form is the wrong measure: old values never run out, and seeded locks last ≈ 2s, not ≈ τ.
- Lemma E₁ is proved on paper from `leak_identity` and Lip.
- Lemma S (no seeding of the period-2 lock) is the real target for the extreme anyon. It is open.
- NL (cubic-barrier) and S are both seeding statements about leak configurations reachable from
  trivial messages.

## 8. Exhaustive reachability test for Lemma S (`lake_window/reach.py`)

**Setup.** Every error set inside a window of width w (2^w sets) is decoded from trivial messages,
batched. It is run either alone or between two fixed error runs of length R at distance s on each
side (far anyons that give genuine far readings and later vanish). Two things are detected:
- **P2:** an anyon makes a move away from its nearer neighbour (either side may be empty), with
  both readings nonzero, and repeats it from the same site in the same direction two steps later.
- **LOCK:** anyon positions are periodic with period 2 for ≥ 6 consecutive steps while anyons
  remain in the central window.

**Validation.** On the stale counterexample (v = 2, N = 20) the detector reports a P2 at every
step and positions of period 2.

**Results** (T = 40–60 steps):

| v | Far runs | w | Sets | P2 | LOCK | Max decoding time (worst set) |
|---|---|---|---|---|---|---|
| 2 | none | ≤ 14 | 16384 | 0 | 0 | 13 (the full run) |
| 3 | none | ≤ 14 | 16384 | 0 | 0 | 11 (the full run) |
| 2 | s = 6, R = 4 | 12 | 4096 | 37 | 0 | 16 (the full run) |
| 2 | s = 10, R = 8 | 12 | 4096 | 0 | 0 | 24 (the full run) |
| 3 | s = 8, R = 6 | 12 | 4096 | 0 | 0 | 16 (101111111110) |
| 3 | s = 16, R = 12 | 12 | 4096 | 0 | 0 | 9 (the far runs alone; no centre set is slower) |

**The 37 P2 events are ghost transients, not lock seeds.** Example 111001111010 (v = 2, s = 6,
R = 4):
- the far runs vanish at t = 3;
- the remaining pair (1, 9) then steps away from its partner at t = 3, 5 and 6, reading the
  vanished far run's last signals;
- it decodes at t = 10, which is 2–3 steps late.

Every such event dies with the ghost's visibility, about s/v steps.

**Conclusion.** For v ∈ {2, 3}, from trivial messages, no lock is reachable at these sizes, and
no set decodes slower than the full run. This is evidence for Lemma S.

A candidate invariant, **not proved**:
- Every P2 away-move seen from trivial messages is driven by a ghost, i.e. a reading of a
  vanished anyon, and ghosts expire after their distance divided by v.
- Once a lock is in phase, live far anyons can sustain it (§7: about 2s steps). So the invariant
  must be about *entering* the phase.
- Candidate: "the first period-2 away-move of a pair needs a ghost reading on the outer side whose
  age is < its value / v, and the next one would need a ghost at least v + 1 farther, which does
  not exist once the ghost has expired".
- This is the target for a proof of S.

## 9. Reconciliation with `lake_nl.md` (cubic-barrier) and the single remaining gate

`lake_nl.md` (claude/cubic-barrier-lean, merged by the coordinator) supersedes parts of §5 and §7:
- **Lemma NL (§5) is false.** There are explicit strict double leaks (v = 4: `1110000111100110`,
  t = 1, x = 7) and exhaustive counts on 22 edges, all early (t ≤ 4). My `dleak.py` missed them
  because of its t·v ≥ max(d) filter and its distance proxy for "own".
- **Lemma 1′ (§5) with t₀′ = τ + W/(v−2) is false** (v = 6, W = 29, τ = 3, t = 11).
- **Lemma R** reduces every late missing fresh reading to an *X-event*: the frontier anyon moving
  outward with both readings old. X-events alternate sides along ping-pong chains.

**Notation map:**

| This file | `lake_nl.md` |
|---|---|
| old / fresh | old = 0 or > (t−τ+1)v |
| extreme-anyon lock, Lemma S, period-2 away-moves | X-events and ping-pong chains |
| the needed bound | **XB(κ)**: X-events only at u − τ < κW/(v−1) |
| "entering" invariant | a bound on the first link of a chain |

The single gate is **XB**. Given XB, Lemma 1″ holds from t₀″ = τ + (1 + κ(v+1)/(v−1))W/(v−1),
and erosion from history-consistent fields follows with explicit constants. λτ: along a chain the
pre-τ excess c of the old readings strictly decreases. Since c ≤ (τ+1)v, the naive bound depends
on τ. The data show no τ-dependence.

**My measurements on the same quantity** (`reach2.py`, κ as in `xev.py`, validated: κ = 1.154 on
the HC lock example, equal to `xev.py`):

| Width w | Result |
|---|---|
| ≤ 16 (exhaustive, v ∈ {3, 4, 6}) | κ = 0 (no X-event with ratio > 0 occurs); LOCK = 0, P2 = 0 |
| 18, 20 | running |

cubic-barrier's maxima κ ≈ 1.05–1.17 come from 22 edges and hill-climbing.

**Chain excess on the HC lock example** (`chain_c.py`, v = 4, τ = 2, W = 13):

| X-event | t = 2 | t = 2 | t = 4 | t = 5 | t = 7 |
|---|---|---|---|---|---|
| Side | L | R | R | L | L |
| (c_out, c_in) | (5, 10) | (10, 11) | (9, 10) | (9, 10) | (5, 9) |

The excess is of order W and decreases by as little as 1 per link, so "c strictly decreases" alone
bounds a chain only by ≈ W links.

**Window family: does a chain delay the decoder?** No. At finite v ∈ {3, 6, 11, 12, 20} and
levels l ≤ 12, the decoding time equals the speed-∞ time exactly (§1 numerics: 17302 at l = 12).
Hence no ping-pong chain in the window family delays decoding at all at these sizes.

## 10. Second review pass on §6 (cubic-barrier): fixes P1–P5

Verdict of the second pass: the joint induction closes item C, up to P2 and P3. The dark case
enters only through (A), and the constant for (A) was pessimistic. The fixes:

**P1. (A_k) uses the offsets of phase k−1, so v₀ is lower.** τ′ and τ_h are merges inside one
copy of O_{2k} during phase k−1. Their asynchrony comes from the offsets of A′, B′, C′ at τ_{k−1},
i.e. from w_{k−1} = (ω/Λ)·L/(v−1), not from w_k. Add the phase-(k−1) transients of the g′- and
h′-gaps, δ′ ≈ (S″ + Q′)/(v−1) ≈ 0.04·L/(v−1) each. Then:
- (A_k) losses × (v−1) ≈ S′ + g′ + 2ω/Λ + 2·0.04 ≈ 0.268 + 0.145 + 0.08 ≈ 0.49, against the
  margin 0.0084. So (A) needs **v ≳ 60**.
- (B_k) correctly uses w_k, because recessor and partner lie in different copies of O_{2k}.
  It needs v ≳ 92 and is now the **binding** condition.
- (C_k) uses w_k: v ≳ 47, or less with P5.

**v₀ ≈ 92–95** with the crude ω = 0.34. This replaces the ≈ 115 of §6.

**P2. Start of the joint induction.** Near readings at t ∈ [τ_k, τ_k + Q) can be leaks from
receding steps e ∈ [t − Q, τ_k) of the partner. With asynchronous coalescence, the partner's far
ray may already have passed its z-merge before τ_k. **Fix:** run J from τ_k^min − Q, where
τ_k^min is the earlier of the two coalescence times. On [τ_k^min − Q, τ_k), (a) is proved by the
same two cases: case 1 is the unpassed ray; case 2 uses (C_k) with D measured at τ_k^min − Q,
which is larger by ≤ 2Q. That is absorbed into the 4Q term of (C_k) by doubling it to 6Q, so v₀
is not changed at this precision.

**P3. F_max needs z's near reading to be genuine at the ray time** (my weak point 1). The
relevant far rays of x leave at e ≥ τ_k^min − Q and pass z at ray time ≈ e − S′/v. That is late in
phase k−1, after z's own transient at τ_{k−1} + δ_{k−1}, provided

  (P3)  (g′/2)(v − 1) ≥ S′ + S″ + 2Q,

which holds for v ≳ 8. Then z's near reading is ≤ g′ + Q, with no leak from B′'s left end, so
F_max = S′ + g′ + 2Q + 2w stands.

**P4. "Approach" is strict.** (C_k) is strict, so the far reading exceeds the near reading. The
near reading is nonzero: the partner is within D < (t+1)v, and a leak through y hits y's far run.
So MoveLF/MoveRF holds, not a tie.

**P5. Optional sharpening.** The true distance to C′'s right end at the end of phase k−1 is
L − L′ − 2a′ = (S − S′) + G_{2k−2} ≈ 0.767L, not 0.712L. With it the (C_k) margin rises from
0.088 to ≈ 0.143, and (C) no longer binds.

Confirmed by the reviewer: the (B_k) margin 0.06L, ω ≈ 0.34 for the offset recursion as defined,
the distance S′ + g′ = 0.268L, the (C_k) margin 0.088 with R⁺ = S − S′, and no lag.

## 11. Does the multi-scale argument need XB with κ = O(1)? (answer to the coordinator, corrected)

**No, but the tolerated lateness is sub-quadratic: ℓ(W) = O(W^a) with a < 2.** An earlier draft
of this section said "any fixed degree". That is wrong, because the widths in the Gács hierarchy
grow with the isolation. Exponential lateness fails, and so does a = 2.

Suppose a weak XB: X-events stop by u − τ ≤ ℓ(W). Erosion from HC fields then has clearing time
T(W) = O(ℓ(W) + W) (§5, §9: t₀″ = τ + O(ℓ(W)), then the fronts).

**The hierarchy.** A level-k island of width w_k needs isolation r_k ≥ (v + 2)·T(w_k). A
level-(k+1) island groups level-k islands that lie within r_k of each other, so
w_{k+1} = Θ(r_k) = Θ(w_k^a) when T(w) = Θ(w^a). Hence w_k ≈ w₀^{a^k}.

**Counting.** A level-k tree has 2^{k−j} nodes of level j, each placed within r_j of its sibling.
The failure bound is card·Π_j (c r_j)^{2^{k−j}}·p^{2^k}, whose logarithm is

  2^k·[log p + log w₀·Σ_{j≤k} (a/2)^j + O(1)].

- **a < 2:** the sum converges, and the bound is (C(a, w₀)·p)^{2^k}, doubly exponentially small
  for p < p₀(a, v).
- **a = 2:** the sum is k·log w₀, so the bound is (C p w₀^k)^{2^k}. At the needed level
  K′ = Θ(log l) this requires p ≤ l^{−c}, which is not a fixed rate. **This fails.**
- **a > 2:** worse still.

**Times for a < 2.** The needed level is K′ = log₂(Θ(l)), where 2^{K′} beats the window size
4.70^{l/2}·poly. Then w_{K′} = w₀^{a^{K′}} = exp(O(l^{log₂ a})), which is sub-exponential in l
since log₂ a < 1. So the background clearing time exp(O(l^{log₂ a})) is ≪ 4.70^{l/2} for large l.
The zone and coarsening adapt, and **the exponent is unchanged:** any κ < 1.1165, e.g. 21/20.

**Exponential lateness** ℓ(W) = exp(cW/v) is not tolerated: the hierarchy collapses already at the
second level.

**What (E1) alone gives.** Chains have ≤ W + v links. By the link inequality the lateness can grow
by (v+1)/(v−1) per link, so ℓ(W) = exp(O(W/v)). **Not enough.**

**What would suffice:**
- **(E1) + (LD)**, where (LD) is "u − u′ ≤ C·W/(v−1) for consecutive links", gives
  ℓ(W) = O(W²/v): a = 2, **borderline, not enough**.
- **(E1′) + (LD)**, where (E1′) bounds the first-link excess by c₁ ≤ C·W^{1−ε} (or by O(v)), gives
  a = 2 − ε (or a = 1). **Enough.**
- On the HC lock example, c₁ ≈ 10 with W = 13 and v = 4, so the data cannot distinguish
  O(v) from O(W). A scaling test of c₁ against W at fixed v would settle which bound to aim for.
- **XB(κ = O(1))** gives a = 1 and is of course enough.

## 12. Lemma C3 is false; XB holds numerically with κ ≈ 2.2, not growing with W

**Tools.**
- cubic-barrier's `docs/research/lake/lake_nl/nl.c` (claude/cubic-barrier-lean, `docs/research/lake/lake_nl/`), which counts
  `lateX` and chain3.
- `docs/research/lake/lake_window/nl_hc2.c`: the same file with a hill-climb mode `hc2` whose score is
  100·chain3 + lateX + Xratio, so a score ≥ 100 means a length-3 chain.
- Scripts `c3search.sh`, `c3hill.sh`, `kscale.sh` (here, in `lake_window/`).
- Independent check with cubic-barrier's `xev.py`.

**Exhaustive:** lateX = chain3 = 0 on 22 edges at v = 3 and v = 4. The 24- and 26-edge runs are
in progress.

**Adversarial hill-climb, length-3 chains found:**

| v | N | Best score | Length-3 chains |
|---|---|---|---|
| 3 | 120 | 206 | 2 |
| 3 | 200 | 205 | 2 |
| 3 | 250 | 305 | 3 |
| 4 | 200 | 104.95 | 1 |
| 4 | 120 | 3.6 | 0 |

Independent check (`xev.py`):
- v = 3, the 120-edge set `1111000011100110010010000000010111001111010100010000101110001000010010110010101010101010000101000001000010010000100111`: late X-events at t = 11, 13, 15 with
  ratio (t−τ)(v−1)/span = 1.40, 1.80, **2.20** (τ = 4, span = 10).
- v = 4, the 200-edge set above: ratios 1.05 and **1.95** (τ = 3, span = 20).

**So Lemma C3 ("no late X-event has a late partner") is false.** The previously reported
κ ≈ 1.2 was not the maximum.

**Scaling of κ** (hill-climb on Xratio, `kscale.sh`):

| v | N | κ | span at τ |
|---|---|---|---|
| 3 | 60 | 1.50 | 8 |
| 3 | 120 | 2.14 | 14 |
| 3 | 200 | 2.17 | 24 |
| 3 | 250 | 2.08 | — |
| 4 | 60 | 1.50 | 8 |
| 4 | 120 | 1.57 | 23 |
| 4 | 200 | 1.95 | 20 |

No growth of κ with W is visible across spans 8–24 (v = 3). So XB(κ) with κ ≈ 2.2–2.5 remains
plausible. Linear erosion survives numerically, but a proof cannot go through "no length-3
chains". The chains are short (≤ 3 links) and the lateness stays O(W/(v−1)).

**Answer to the coordinator's question (2).** Erosion is applied, at level k of the multi-scale
clearing, to the neighbourhood of each level-k island: width w_k, within a window of radius
r_k ≥ (v+2)·T(w_k). Then (§11):
- with **T = O(W²/v)** (ℓ = O(W)), a = 2: the counting gives (C p w₀^k)^{2^k}, which **does not
  close** at fixed p;
- with **T = O(W log W)** (ℓ = O(log W)), the widths grow as w_{k+1} ≈ w_k log w_k, which is
  a = 1 + o(1) < 2: it **closes**, with the usual widths w_k ≈ Q^k·poly(k) and the exponent
  unchanged;
- linear T, as XB(κ) with constant κ would give, closes with the standard w_k = 2Q^k.

## 13. c₁ against W, v and the history (requested by cubic-barrier); updated chain and κ data

**Tool.** `docs/research/lake/lake_window/nl_cmeasure.c`, cubic-barrier's `docs/research/lake/lake_nl/nl.c` with two additions. It records the pre-τ excess
c = m_out − (u−τ+1)v of the outer reading at every X-event, for every admissible τ. It tabulates
the maximum c by W = span(τ) and by τ (env `CTAB=1`; 300 random sets of 200 edges, density 0.4).

**c is not controlled by W:**

| v | W ≤ 10 | 11–20 | 21–40 | 41–80 | 81–160 |
|---|---|---|---|---|---|
| 3 | 50 | 48 | 69 | 58 | 38 |
| 4 | 2 | 24 | 52 | 68 | 37 |
| 6 | 1 | 14 | 32 | 66 | 40 |

These are max c. At v = 3 an island of span ≤ 10 already has c = 50.

**c grows linearly with τ:**

| v | c ≈ … per step of τ | holds up to τ ≈ | then |
|---|---|---|---|
| 3 | 3τ (= vτ) | 27 | saturates near 58 as W shrinks |
| 4 | 4τ | 19 | saturates |
| 6 | 5τ | 14 | saturates |

This is the trivial bound c ≤ (τ+1)v, essentially attained. The excess measures how far back in
the pre-τ history the old reading reaches, not the island.

**Consequence for cubic-barrier's Step 5.** Its bound is
lateness ≤ W/(v−1) + c₁·S_max/(v−1) with S_max ≈ W + 4c₁W/(v−1), so lateness is O(c₁²W/v²).
With c₁ ≈ vτ this gives O(τ²W). In the multi-scale argument τ ≈ τ_{k−1} ≈ C·w_{k−1}, which makes
the lateness super-linear in w_k: a ≥ 2, which **does not close** (§11). So **c₁ is the wrong
parameter.** The measured lateness is linear: κ ≤ 2.2 in every search. A proof has to bound the
*chain length* directly, not through c₁. Since chains have ≤ 3 links while c₁ is up to ≈ 70, the
per-link drop of c is in practice large, not 1.

**Updated searches:**
- *Exhaustive:* lateX = chain3 = 0 at N = 22 for v = 3, 4, 6, and at N = 24 for v = 3. Larger
  sizes are running.
- *Hill-climb on chain3 (100·chain3 + lateX + Xratio):*

| v | N = 120 | N = 200 | N = 250 |
|---|---|---|---|
| 3 | 206 | 206 | 306 |
| 4 | 3.6 | 105 | 206 |
| 6 | 2.6 | 3.3 | 3.7 |

  So length-3 chains exist at v = 3 and 4 and were not found at v = 6.
- *Hill-climb on κ:*

| v | N = 60 | N = 120 | N = 200 | N = 250 |
|---|---|---|---|---|
| 3 | 1.50 | 2.14 | 2.17 | 2.08 |
| 4 | 1.50 | 1.57 | 1.76 | 2.08 |
| 6 | 1.43 | 1.59 | 1.85 | — |

  The values sit around 2.1 at v = 3 from 120 edges on. At v = 4 and 6 they are still rising
  slowly over 60–250 edges, so a bound for v ≥ 4 is not yet visible at these sizes.

**Suggested target (replacing C3 and the c₁ route): Lemma Lk.** Chains of late X-events have
length ≤ L₀ for an absolute constant L₀. The data say L₀ = 3. With Step 2 this gives
#X ≤ 2L₀⌈W/(v−1)⌉ and, by Step 1, linear erosion.

## 14. The probabilistic route around XB (coordinator's suggestion): weights, and whether the recursion absorbs the defect

**Question.** Do longer chains need more errors near the island? If each extra link costs Δ
errors, can "an island with a chain of length ≥ ℓ" be treated as one more kind of level-k defect
in the Gács recursion?

**(1) Weights, numerics.** `minw.py` greedily minimizes the weight subject to a predicate:
removals, and shift-then-remove moves. Evaluation is exact with `docs/research/lake/lake_window/nl_eval.c` (cubic-barrier's
`docs/research/lake/lake_nl/nl.c` with a single-set mode, env SET). The starting points are the hill-climbed sets of §12.
These are greedy minima, **not certified minimal**.

| v | start | late X-event (chain ≥ 2) | length-3 chain | κ ≥ 2 |
|---|---|---|---|---|
| 3 | 120-edge set | **24** | **29** | 33 |
| 3 | 200-edge set | 39 | 50 | — |
| 3 | 250-edge set | 28 | 58 | — |
| 4 | 200-edge set | **20** | **40** | — |
| 4 | 250-edge set | 44 | 51 | — |

Over the best starts, the third link costs **Δ ≈ 5 errors at v = 3 and ≈ 20 at v = 4**. Many of
the minimized length-3 sets keep a few errors far out (for example `1101010000…` at the left end,
≈ 25 empty edges from the island). That matches the mechanism "an extra pre-τ world-line at a
specific offset".

**(2) Does the recursion absorb it? Only if Δ grows like the island's weight.**
- In the Gács recursion, the failure probability of level k is f_{k+1} ≲ C·f_k², doubly
  exponential: f_k ≈ (Cp)^{2^k}.
- A level-k island whose chain has length > L₀ erodes in time ≈ L₀·κ·w_k/(v−1). It violates the
  isolation budget of level k, so it must be promoted to a level-(k+1) defect.
- Its probability is ≈ f_k·(C μ_k p)^{Δ}, so f_{k+1} ≲ C f_k² + f_k·(C μ_k p)^{Δ}.
- To keep f_k doubly exponential, the second term must be ≲ f_k², i.e. (C μ_k p)^{Δ} ≲ (Cp)^{2^k}.
  This needs **Δ ≳ 2^k·log(1/p)/log(1/(C μ_k p))**: extra weight proportional to the island's
  weight 2^k.
- With **Δ = O(1) per link**, which is what the small examples suggest, f_{k+1} ≈ ε·f_k with ε
  constant. The decay degrades to f_k ≈ ε^k. At the needed level K′ = Θ(log l) this gives only
  l^{−c}, while the window count is ≈ 4.70^{l/2}·poly. **This fails.**
- Raising L₀ changes only constants. Raising K′ to Θ(l) makes the background time Q^{Θ(l)}, which
  exceeds the pattern's lifetime.

**Verdict.** The probabilistic route works only if lengthening a chain at level k requires debris
of weight ∝ 2^k, i.e. structure at the island's own scale. Constant extra weight per link, as at
the sizes we can test, is not enough. Testing Δ against W needs minimal weights for islands of
growing width. The present greedy minima (W ≈ 10–25) cannot resolve a scaling. **Status: open.**
The deterministic target remains a chain-length bound (§13, Lemma Lk). A probabilistic version
would need "Δ ≥ c·(weight of the island)".

## 15. Chains lengthen but their links shrink: Lemma LS, and XB with a λτ term

**Chain length grows with the history** (`docs/research/lake/lake_window/nl_chainlen.c`, hill-climb on 10·maxlen + Xratio; the
chain length counts events, the terminal early one included):

| v | N = 80 | N = 160 | N = 250 | W |
|---|---|---|---|---|
| 3 | 3 (c = 34) | 4 (c = 63) | **5** (c = 105) | 6–10 |
| 4 | 2 | 3 | 3 | — |
| 6 | 2 | 2 | — | — |

So **Lemma Lk (chain length ≤ an absolute L₀) looks false at v = 3**: the length grows with the
available pre-τ excess c, not with W. Yet κ stays ≈ 1.9 on these sets.

**The mechanism: geometric link shrinkage.** The length-5 chain at v = 3
(`docs/research/lake/lake_window/long_chain_v3.txt`, τ = 10) has X-events L(25) → R(34) → L(39) → R(42) → L(44). The excesses
chain as (c_out → next c_in) = 24 → 21 → 15 → 7 → 6, decreasing as Step 3 says, and the link
durations are 9, 5, 3, 2.

**Lemma LS (link shrinkage; paper proof from Step 1 and Lemma R).** Let u″ < u′ < u be
consecutive events of one chain, all ≥ t₀ = τ + ⌈W/(v−2)⌉, with u″, u on the right and u′ on the
left (or mirrored). Let A = u − u′ and B = u′ − u″, and let n be the number of X-events of the
right frontier strictly between u″ and u. Then

  A(v + 1) ≤ B(v − 1) + 2 + 2n.

*Proof.*
- Lemma R gives F_R(u) = F_L(u′) + Av and F_R(u″) = F_L(u′) + Bv, so F_R(u) − F_R(u″) = v(A − B).
- Frontier drift (Step 1) gives F_R(u) ≤ F_R(u″) + 1 − (u − u″ − 1) + 2n, i.e.
  F_R(u) − F_R(u″) ≤ 2 + 2n − (A + B).
- Combining: v(A − B) ≤ 2 + 2n − A − B. ∎

On the length-5 chain the lemma holds **with equality at every link**:
- 5·4 = 9·2 + 2;
- 3·4 = 5·2 + 2;
- 2·4 = 3·2 + 2.

Here n = 0: the frontier moves inward at every step between the chain's own X-events.

**Consequence (chains without interleaving, n = 0).** The links shrink like
A_{i+1} ≤ ((v−1)A_i + 2)/(v+1), towards the fixed point A* = 1. The geometric part sums to
≤ (v+1)/2·A₀ + O(log A₀). After that only unit links remain. A unit link has span ≈ v, which is
the lock at gap v + 1, and it can repeat only while c keeps decreasing (Step 3), i.e. at most
c ≤ (τ+1)v times. Hence

  lateness ≤ W/(v−1) + (v+1)/2·S_max/(v−1) + O(log W) + (τ + 1)v,

which is **XB(κ = O(v), λ = v)**.

**This form is enough.** By §5(3), a λτ term is tolerated in the multi-scale recursion
(τ_k ≤ (1+λ)τ_{k−1} + 2CQ^k + C₀) whenever 1 + λ < Q. Q is free, so take Q > v + 1. The widths
stay linear (a = 1 in §11), because the λτ term enters the time recursion, not the width
recursion. So the gate becomes **XB(κ, λ)** with constant κ and λ < Q − 1, not XB(κ) alone.

**Remaining open: interleaving.** Lemma LS carries +2n, where n counts the frontier's X-events
between the chain's own events (other chains, by the order-preserving partner map, Step 4).
- The numerics have n = 0 on the longest chains found.
- A proof must bound Σn over a chain, e.g. by ≤ the number of chains crossing the window, which
  the early window bounds by ≤ 2⌈W/(v−1)⌉ (Step 2). That gives an additive O(W) per link, which
  breaks the geometric shrinkage unless it is shared out.
- This is the last gap: **bound the interleaving in Lemma LS** (paper; open).

Status: XB(κ, λ) for non-interleaved chains is proved on paper from Steps 1–4 plus Lemma LS.
Interleaved chains are open.

## 16. Interleaving in Lemma LS: the lag lemma, and the remaining obstacle (paper)

Let x₁ < x₂ < … be the right frontier's X-events after t₀. Put Ψ = π∘π (two Lemma R steps). By
Step 2 and Step 4, Ψ is injective and order-preserving, so Ψ(x_j) = x_{σ(j)} with σ strictly
increasing and σ(j) < j.

**Lemma (lag).** The lag d_j = j − σ(j) is non-increasing in j.

*Proof.* d_{j+1} = j + 1 − σ(j+1) ≤ j + 1 − (σ(j) + 1) = d_j. ∎

The interleaving count of Lemma LS at u = x_j is n = d_j − 1. So **n ≤ D₀ − 1** along the whole
evolution, where D₀ is the lag at the first late event: D₀ ≤ the number of right X-events in the
early window plus earlier late ones, which is O(W/(v−1)). Lemma LS becomes

  A(v + 1) ≤ B(v − 1) + 2D₀,

so the links shrink geometrically down to A* = D₀.

**c along the lag.** By Step 3, c(x_{σ(j)}) ≥ c(x_j) + 2. So c drops by ≥ 2 every d events.
Hence the number of late right X-events is ≤ D₀·c_max/2 ≤ D₀(τ+1)v/2, and the lateness is
≤ S/2 + #X = O(W + D₀·τv) = O(τW).

**The obstacle: a steady multi-lock.** With lag D held constant, the fixed point of Lemma LS has
A ≈ D + 1. Since A·v ≈ span, the span is ≈ v(D + 1). Each frontier X-events at rate ≈ ½, so the
span stays constant. Such a configuration of D parallel chains would last until c is used up,
≈ τv/2 links of length D + 1, i.e. ≈ τ·span/2 steps. This is exactly where the τW product comes
from. With D = 1 it is the single lock at gap v + 1, already covered by λτ.

**What remains.** Show that a steady multi-lock with D ≥ 2 cannot be sustained from trivial
messages: D parallel chains would each need their own pre-τ world-line feeding c in lockstep.
Equivalently, show that the lag drops to 1 after O(W/(v−1)) steps. The numerics are consistent
with this: on the longest chains found, n = 0, i.e. D = 1. **Open.**

Status of gate XB, summarized:
- **proved on paper:** Steps 1–4, Lemma LS, and the lag lemma; they give XB(κ = O(v), λ = v)
  when the lag is 1;
- **open:** the decay of the lag (no sustained multi-lock).

## 17. The complete XB argument (for referee), with the two requested checks

**Setting.**
- A run from trivial messages.
- At time τ the anyons of an island lie in a window of span W, and everything else within the
  light-cone isolation radius has cleared.
- A reading at time s is *old* if it is 0 or > (s−τ+1)v, i.e. a hit before τ.
- t₀ = τ + ⌈W/(v−2)⌉.
- F_L, F_R are the frontier anyons.
- An *X-event* X_R(u) means F_R moves outward at u with both readings old (mirror for X_L).

**The chain of lemmas** (paper; Steps 1–4 are cubic-barrier's, in `lake_nl.md` §§3, 5):
1. **Step 1 (frontier drift).** For s ≥ t₀, F_R(s+1) ≤ F_R(s) − 1 + 2·[X_R(s)], and mirror. A
   frontier with a fresh inner reading moves inward.
2. **Lemma R.** Let x have a late old reading on a side holding island anyons (s − τ ≥ W/(v−1)).
   Then there is an X-event of the extreme anyon on that side, at u < s, whose outer ray coincides
   with x's ray. Readings are exact: m_x(s) = (s−u)v + m_Z(u).
3. **Step 2 (injective partner map).** Late X-events map to earlier X-events of the opposite side;
   the map is injective.
4. **Step 3 (c-monotonicity).** Write the old outer reading as (u−τ+1)v + c(u). Along a chain
   u₀ > u₁ > u₂ > …, the c-values strictly increase backwards (c_R(u₀) < c_L(u₁) < …). Since
   every nonzero message is ≤ (u+1)v (§5(1)), c ≤ (τ+1)v.
5. **Step 4 (order).** The partner map is order-preserving.
6. **Lemma LS (§15).** For consecutive chain events u″ < u′ < u with A = u − u′ and B = u′ − u″:
   A(v+1) ≤ B(v−1) + 2 + 2n, where n counts the same-side X-events strictly between u″ and u.
   It holds with equality on the longest chain found.
7. **Lag lemma (§16).** With Ψ = π∘π, the lag d_j = j − σ(j) is non-increasing, and n = d − 1.
8. **Open: lag decay.** The lag reaches 1 within O(W/(v−1)) steps; no sustained multi-lock.

**XB given 8.**
- While the lag is ≥ 2, the time spent is O(W/(v−1)) by 8.
- After that, n = 0 and Lemma LS gives A_{i+1} ≤ ((v−1)A_i + 2)/(v+1). The geometric phase
  lasts ≤ (v+1)/2·A₀ + O(log A₀), with A₀ ≤ S_max/(v−1).
- Then come the unit links.
- **Check (ii), unit links.** The phase of unit links repeats at most (τ+1)v times. Each unit link
  is one chain event, the c-values along a chain are distinct integers in [1, (τ+1)v] (Step 3 with
  the bound from §5(1)), and with lag 1 only one chain is active at a time.
- So X-events stop by τ + κW/(v−1) + λ(τ+1), with κ = O(v) and λ = v. By Step 1 the island is
  gone S_max/2 steps after that, with S_max = O(W).
- This gives **ErosionHC with time C·W + C₀ + λτ, λ = v**.

**Check (i): the λτ term in the recursion.** The multi-scale clearing (§5(3)) gives

  τ_k ≤ (1 + λ)·τ_{k−1} + 2CQ^k + C₀.

For **Q > v + 1 = 1 + λ** this gives τ_k ≤ C′Q^k with C′ = 2C/(1 − (v+1)/Q) + O(1).
- The isolation at level k must exceed (v+2)·(CW + λτ_{k−1}) ≤ (v+2)(2C + λC′/Q)·Q^k, a constant
  multiple of Q^k, so μ stays constant. The width recursion is unchanged (a = 1 in §11).
- As in `InfAsymp`, the needed level is K′ = log₂(Θ(l)), so the background is cleared by
  T = C′Q^{K′} = Θ(l)^{log₂ Q}: **polynomial in l** for every fixed Q.
- The pattern lives ≥ c·4.70^{l/2}, exponential in l. So no relation between Q, v and 4.70 is
  needed beyond Q > v + 1 (and the existing Q ≥ 2μ + 3, Q ≥ 2C + 2).
- The coarsening level K (with S_K ≥ c(v+2)T) is then O(log l) with a Q-dependent constant. The
  forced region is 2^l·poly(l) and the lifetime c·4.70^{l/2}.
- **The exponent is unchanged:** any κ < log √4.70 / log 2 = 1.1165, in particular
  (log N)^{21/20} ≤ E[min(τ, N)], at fixed v ≥ v₀ ≈ 92–95 and p ≤ p₀(v, Q).

**Long-chain search** (requested by cubic-barrier):

| v | N = 80 | N = 160 | N = 250 |
|---|---|---|---|
| 3 | 3 | 4 | 5 |
| 4 | 2 | 3 | 3 |
| 6 | 2 | 2 | — |

So chains grow beyond 3–4 at v = 3, and Lk is not the target. Lemma C (geometric c-decay) is
replaced by Lemma LS: geometric decay of the *link durations*, which the data show is tight. κ at
v = 6 keeps creeping slowly (1.43 → 1.85 over 60–200 edges).

**Not done:**
- lemma 8 (lag decay);
- the coordinator's request (a): minimum-weight scaling for W ≈ 10–80, with the death times of the
  supporting debris.

## 18. Searching for a sustained multi-lock; steady-state analysis of lag D

**Search** (`docs/research/lake/lake_window/nl_lag.c`, hill-climb on 10·lagdur + max n + Xratio). For each late X-event u with
late partner p₁ and late second partner p₂ = Ψ(u), n is the number of same-side X-events in
(p₂, u). lagdur is the longest time span of consecutive late events with n ≥ 1.

| v | N = 120 | N = 250 |
|---|---|---|
| 3 | lagdur 0 (max n = 7) | **lagdur 12, max n 12, κ = 1.88** (W = 34 at τ = 17) |
| 4 | lagdur 0 (max n = 5) | lagdur 2 (max n 4) |
| 6 | lagdur 0 | — |

The v = 3, N = 250 case (`docs/research/lake/lake_window/lag_burst_v3.txt`, τ = 17, W = 34) is **not a steady multi-lock**:
- In the early window (t = 17–27, before the lateness threshold u ≥ 34), the right frontier makes
  an outward X-event at every step. Its c falls by exactly v = 3 per step (41, 38, …, 11).
- This burst seeds several late events (t = 35, 37, 38, 42, 44, 44, 47, 49) whose double
  partners have intervening X-events, so n is large.
- The activity ends by t = 49, with lateness κ = 1.88.

**Hand-seeded multi-lock** (`multilock.py`). The Lean counterexample's stale fields are placed
everywhere around an island [0, w). The single lock (w = v + 1) lives ≈ 2N, as known. Wider
islands, which would need D ≥ 2 parallel chains, die in ≈ w steps independently of N:

| v | w = v + 1, N = 10 / 40 | wider w: lifetime |
|---|---|---|
| 3 | 22 / 72 | w = 7, 8, 11, 12 → 8, 12, 14, 18 |
| 4 | 23 / 55 | w = 9, 10, 14, 16 → 9, 9, 16, 16 |
| 6 | 20 / 40 | w = 13, 14, 20, 24 → 11, 11, 16, 20 |

So with this field design a multi-lock does not persist even when seeded by hand. This is not
exhaustive over field designs. Together with the search, it gives **no evidence of a sustained
multi-lock, reachable or seeded**.

**Steady-state analysis.** Suppose the lag were held at D for a long time.
- Lemma LS on both sides gives the fixed point A = B = D: links of length D.
- Each frontier then makes an X-event every ≈ 2 steps, and the span is ≈ Dv.
- By Step 3, c drops by ≥ 2 per D events, so the state can last ≤ D·(τ+1)v steps: a λτ term
  with **λ = vD**.
- The recursion check of §17 tolerates this if Q > vD + 1. So:
  - if the sustained lag is bounded by an absolute D_max, XB(κ, λ = v·D_max) holds and the
    recursion closes with Q > v·D_max + 1;
  - only a lag growing with W (up to D₀ = O(W/(v−1))) would break it, giving λτ ∝ τW.

**The remaining lemma, weakened accordingly.** A *sustained* lag (held for more than
C·W/(v−1) steps) is bounded by an absolute D_max. Numerically, sustained lag ≥ 2 does not occur,
so D_max = 1. Early bursts produce a transient lag that ends within ≈ 1.5W/(v−1). **Open on
paper.**

## 19. Referee pass on §15–17 (cubic-barrier): fixes F1–F5

**F1. Step 1 misses stalls and ghost-driven outward moves.**
- (a) *Stalls.* A frontier with both readings old can tie, or read 0 and 0, and then stays put.
- (b) *Ghost moves.* The outer reading can be fresh: a hit of an island world-line that died
  beyond the frontier after τ. It can be below the inner reading, and then the frontier moves
  outward.

Corrected statement and bookkeeping:
- **Step 1′.** For s ≥ t₀: F_R(s+1) ≤ F_R(s) − 1 + 2·[X_R(s)] + 1·[stall_R(s)] + 2·[ghost_R(s)].
- **Ghost budget (cubic-barrier).** A fresh outer hit at s of a world-line Y with Y(s′) > F_R(s)
  forces a frontier drop between s′ and s, with s − s′ ≤ (F_R(s′) − F_R(s))/v + 1. So
  #ghost ≤ (S_max + 2#X + 2#ghost)/v + O(W). For v ≥ 3 this gives **#ghost = O(W + #X/v)**.
- **Stalls** have an old inner reading, so Lemma R gives them an injective partner as well. They
  end chains, since a stall is no leak point, but they count in n. #stall ≤ #X on the other side.
- **Lemma LS, restated:**

    A(v + 1) ≤ B(v − 1) + 2 + 2(n_X + n_stall + n_ghost),

  with each n counting events of that kind on the chain's side strictly between u″ and u. The
  proof is unchanged, with Step 1′ in place of Step 1.
- Summed along a chain: ΣA_i ≤ (v+1)A₀/2 + ℓ + Σ(n_X + n_stall + n_ghost). Over all chains,
  Σn_ghost = O(W + #X/v) and Σn_stall ≤ #X.
- The lag lemma bounds **only n_X** (n_X = d − 1). n_stall and n_ghost are bounded globally, not
  per link, as above. On the length-5 chain of §15 all three are 0, and LS holds with equality.

**F2 (the lag lemma): correct, with two points.**
- Index all right X-events after τ, not only those after t₀, so that σ(j) stays in range.
- Ψ is defined only while π(x_j) is late; an early partner ends the chain.

**F3 (the unit-link count): correct, with one added sentence.** Lag 1 means σ(j) = j − 1, so all
late right X-events lie on **one** chain. Along it c is strictly monotone with c ≤ τv, so there
are ≤ τv unit links. Without "lag 1 ⇒ one chain" the count would be per chain and give O(τW).

**F4 (the recursion): fine.** μ depends on Q through C′ = 2C/(1 − (v+1)/Q). Since C′ → 2C as
Q → ∞, the condition Q ≥ 2μ + 3 can be met by taking Q large.

**F5 (the first link may start before t₀).** Lemma LS needs every step of [u″, u] to be ≥ t₀.
The first link of each chain may start earlier. It is handled separately: its duration is
≤ S_max/(v−1) by the link bound (u − u′)(v − 1) ≤ S_max (cubic-barrier's Step 5).

## 20. Paper attempt at "sustained lag ≤ D_max", via cubic-barrier's world-line switches

**Lemma W1 (single-world-line drop; proved).** Let two right X-events u₁ < u₂, two links apart
in one chain (u₁ = Ψ(u₂)), have outer rays that both hit the same pre-τ world-line Y. Let A be
the duration of the later link. Then

  c(u₁) − c(u₂) ≥ ΔP·v/(v + 1), with ΔP = 2Av.

*Proof.*
- The outer ray from (F_R(u), u) crosses time τ at P_τ(u) = F_R(u) + (u − τ)v. Since
  F_R(u₂) − F_R(u₁) = v(A − B) (§15) and u₂ − u₁ = A + B, we get ΔP = P_τ(u₂) − P_τ(u₁) = 2Av.
- Before τ the ray is the line x = P_τ + vs at time τ − s, and it hits Y where
  Y(τ − s) = P_τ + vs, with c = vs.
- Y moves ≤ 1 per step, so shifting P_τ by ΔP shortens s by ≥ ΔP/(v+1). ∎

**Consequence (no switches).** While the chain's outer rays stay on one world-line, c drops by
≥ 2Av²/(v+1) per two links, which take time A + B ≈ 2A near the fixed point. So the rate is
≥ v²/(v+1) per step. With c ≤ (τ+1)v, the time spent is ≤ (τ+1)(v+1)/v = **O(τ), independent of
the lag D.** So a multi-lock fed by single world-lines is absorbed by the λτ term (λ ≈ 1 + 1/v),
and lag decay is not needed. This is cubic-barrier's observation, now with the exact constant.

**Switches.**
- A switch is a link at which the outer ray stops hitting Y, because Y's world-line ended
  (annihilated) before the hit time, and hits a farther world-line Y₂. c then jumps up by the
  distance between Y and Y₂ along the ray. It must still satisfy c-monotonicity (Step 3).
- Total time ≤ (c_max + Σ jumps)·(v+1)/v².
- **What I can bound.** The hit points move monotonically outward, since P_τ increases. So each
  pre-τ dead interval is crossed at most once per chain, and Σ jumps ≤ the spatial range of the
  hit positions, ≤ W + (v+1)·T_chain.
- **Why it does not close.** Inserted above this gives
  T_chain ≤ (c_max + W + (v+1)T_chain)(v+1)/v², and the coefficient (v+1)²/v² of T_chain on the
  right exceeds 1. The jump budget can in principle keep pace with the drop.
- **What would close it.** Switches cost more than one step each, e.g. a switch needs a pre-τ
  annihilation point inside the ray's cone, and these are ≤ (pre-τ anyons in the window)/2, which
  are debris of weight ≤ the lower-level structure. Then
  T_chain ≤ (τ+1)(v+1)/v + (#debris annihilations)·O(D), and the second term is controlled by
  the debris weight, i.e. by the Gács counting. Making this precise is open.

**Verdict for (2).**
- Neither lag decay nor the switch bound is proved.
- Proved: the single-world-line part (W1) gives O(τ) independent of D.
- Open: the switches. The cleanest open statement is **"the number of switches along a chain is
  ≤ the number of pre-τ annihilation points in its ray cone"**, together with a bound on those
  points by the debris weight.
- The HC example of §9 (c: 10 → 9 over 3 steps) is a switch.

## 21. XB: status (self-contained summary)

**Goal (gate XB, form needed by the multi-scale argument).** In a run from trivial messages, after
the island's restart time τ (span W), X-events stop by τ + κW/(v−1) + λ(τ+1), with constants κ
and λ, where λ < Q − 1. This gives ErosionHC and closes the recursion for Q > λ + 1, with the
exponent unchanged (any value < 1.1165, e.g. 21/20).

**Proved on paper (status: proved):**

| Item | Content | Where |
|---|---|---|
| Lemma R | a late old reading forces an X-event of the extreme anyon on that side, with exact ray coincidence | lake_nl.md §3 |
| Step 1′ | frontier drift with X, stall and ghost terms | F1, §19 |
| Ghost budget | #ghost = O(W + #X/v) | §19 |
| Steps 2, 4 | the partner map is injective and order-preserving | lake_nl.md §5 |
| Step 3 | c-monotonicity along chains; c ≤ (τ+1)v | lake_nl.md §5, §5(1) here |
| Lemma LS | A(v+1) ≤ B(v−1) + 2 + 2(n_X + n_stall + n_ghost); first link separately (F5) | §15, §19 |
| Lag lemma | d non-increasing; n_X = d − 1 | §16, F2 |
| Unit-link count with lag 1 | one chain, ≤ τv unit links | F3 |
| Lemma W1 | single-world-line drop; time on one world-line O(τ), independent of the lag | §20 |
| Recursion check | λτ tolerated for Q > λ + 1; background poly(l); exponent unchanged | §17, F4 |

**Also proved (§22–23):**
- Lemma S1: switches pass distinct death points; ≤ 1 switch per death point per chain-side.
- The hierarchy's debris bound: ≤ 4kR/μ + O(Q^k) death points in the cone (§23, corrected in §27;
  islands have ≤ 2Q^j − 1 points, not 2^j).
- Hence, with a bounded lag, ErosionHC holds with λ = (v+1)/v + 2D_max·v/Q (§26, §27).
- Switches do not restart the c budget (Step 3 holds across switches). Switches at level ≤ k−2
  debris need c ≥ (1 − 1/Q)τv, so they are ≤ τv/Q per chain, and level-(k−1) debris gives
  ≤ O(2^k) (§26). Hence lateness ≤ κW/(v−1) + (τ+1)(v+1)/v + 2D(τv/Q + O(2^k)).

**Open (status: open):** **the sustained lag is ≤ an absolute D_max** (§18), or alternatively
O(1) switches per chain. Without one of these the switch term is ≈ τW/μ, a product, and fails
(§23(2)).

**Numerics only (status: numerics):**
- κ ≈ 2.2 at v = 3, flat in size; κ creeps up to ≈ 2 at v = 4, 6 over 60–250 edges.
- Chains have length 3, 4, 5 at v = 3 for N = 80, 160, 250. Length-3 chains exist at v = 3, 4;
  none were found at v = 6.
- No sustained multi-lock: in the hill-climb the only long lag is an early burst, and hand-seeded
  multi-locks die in ≈ w steps.
- LS holds with equality on the longest chain.
- Exhaustively (N ≤ 22–24) there are no late X-events at all.

**Refuted along the way:** Lemma NL, Lemma 1′ (as first stated), C3, the c₁ route, Lk with
constant L₀ at v = 3, and E2.

**Not covered:** v below v₀ (≈ 92–95 for the pattern part, §6, §10).

## 22. The switch bound: numerics, a deterministic count, and what it buys

**Numerics** (`docs/research/lake/lake_window/nl_switch.c`).
- Every X-event records the world-line id of its outer ray: `docs/research/lake/lake_nl/nl.c` messages carry the hit
  world-line's id set. A *switch* is a pair of same-side chain events two links apart whose outer
  ids are disjoint.
- Pre-τ deaths (annihilations) are logged. The *cone* of a frontier at τ is the region within
  (τ+1)v beyond it.
- Hill-climb on 10·switches + chain events (`swsearch.sh`):

| v | N | max switches per chain | chain events | pre-τ deaths in the cones |
|---|---|---|---|---|
| 3 | 120 | 1 | 4 | 7 |
| 3 | 250 | 2 | 5 | 28 |
| 4 | 120 | 1 | 3 | 8 |
| 4 | 250 | 1 | 4 | 8 |
| 6 | 120 | 0 | 2 | 12 |
| 6 | 250 | 1 | 3 | 60 |

- The earlier examples: the length-5 chain has 1 switch (26 deaths); the early burst has 2
  switches (51 deaths); the 120-edge C3 example has 1 switch (8 deaths).
- **Switches are far fewer than the cone deaths, and at most 2 in every case found.**

**Lemma S1 (switch ⇒ a distinct dead world-line; paper).** Let u₁ = Ψ(u₂) be same-side chain
events whose outer rays hit pre-τ world-lines Y and Y₂ ≠ Y.
- By W1's geometry the u₂-ray is outward of the u₁-ray at every pre-τ time, since ΔP = 2Av > 0.
- Going back in time it moves outward at speed v > 1 ≥ |Ẏ|. So it meets Y only between τ − s₁
  and Y's death time t_Y.
- It misses Y exactly when Y died before the crossing. So **a switch passes Y's death point**, and
  that death lies in the cone.
- A passed world-line lies inward of every later ray, so it is never hit again. Hence the world-
  lines Y involved in switches along one chain are distinct, and
  **#switches ≤ #pre-τ world-lines ending in the cone ≤ #initial anyons within
  [F(τ) − τ, F(τ) + (τ+1)v + τ] ≤ (τ+1)(v+2) + 1**, deterministically.

**Time accounting along a chain** (W1, LS and Step 3 together).
- *Pairs on one world-line:* c drops ≥ 2Av²/(v+1) over time ≈ 2A. Total time ≤ (τ+1)(v+1)/v.
- *Switch pairs:* c drops ≥ 1 (Step 3) over time 2A, with A ≈ D after the geometric phase of LS.
  Total time ≤ 2D·#switches ≤ 2D·(τ+1)(v+2).
- *Geometric phase:* ≤ (v+1)A₀/2 + O(log A₀) with A₀ ≤ S_max/(v−1), plus the ghost and stall
  budgets of §19, which are O(W).

Therefore

  lateness ≤ O(v)·W/(v−1) + (τ+1)·[(v+1)/v + 2D(v+2)].

**What this buys:**
- **Lag D bounded by D_max:** XB(κ = O(v), λ = O(v·D_max)) holds, with no assumption on the
  debris. Lemma S1's deterministic count suffices. The recursion closes for Q > λ + 1.
- **Switch count O(1) per chain**, as in all data: the switch time is 2D·O(1) ≤ O(W/(v−1)), so XB
  holds with any lag.
- **The coordinator's question.** O(w_k) switches per chain (the debris-weight bound) is enough
  iff the lag is bounded: the term is 2D·O(w_k), linear when D = O(1). With D up to
  D₀ = O(W/(v−1)) it would be O(w_k²), i.e. a = 2, which fails (§11).

**The gate, final form.** XB holds as soon as **either**
- (a) the sustained lag is bounded by an absolute D_max, **or**
- (b) the number of switches per chain is O(1), or more generally the product
  (sustained lag)·(switches) is O(W + τ).

The data give lag 1 and switches ≤ 2. Neither (a) nor (b) is proved; everything else in the chain
is proved on paper (§21 plus S1 here).

## 23. The debris hypothesis is supplied by the hierarchy; D must still be bounded (answers to the coordinator)

cubic-barrier's referee notes on §18–20:
- W1's ΔP = 2Av is correct, with the caveat that Y must be alive at ray₂'s crossing; otherwise
  it is a switch by definition.
- Lockstep spacing contracts: δ(v+1) ≤ δ′(v−1) + 4.
- "A death point serves one switch per chain-side" is airtight, since the strips between
  consecutive parallel rays are disjoint.

**(1) Does the hierarchy supply sparse pre-τ debris in the ray cone? Yes, deterministically.**
- The ray cone of a level-k island restarted at τ ≈ τ_{k−1} ≤ C′Q^{k−1} reaches
  R = W + (τ+1)v ≤ 2Q^k + vC′Q^{k−1} beyond the island.
- For μQ > vC′ + 2, which holds for Q large (F4), the cone lies inside the isolation radius μQ^k.
  So every pre-τ world-line in it belongs to a lower-level island (level j < k) or to the island's
  own history.
- In the Gács hierarchy a level-j island has ≤ 2^j errors, hence ≤ 2^{j+1} anyons, and is ≥ μQ^j
  away from every other structure of level ≥ j. A region of size R therefore meets
  ≤ R/(μQ^j) + 1 level-j islands.
- The number of pre-τ death points in the cone is at most
  Σ_{j<k} (R/(μQ^j) + 1)·2^{j+1} + 2^{k+1} ≤ (2R/μ)·Σ_j (2/Q)^j + 2^{k+2} ≤ **4R/μ + 2^{k+2}**
  for Q ≥ 4.
- This bound comes from the deterministic island structure, which the multi-scale layer already
  provides. The raw density p enters only through the Gács counting that makes the structure
  likely. Anyons that drift in from outside the cone during [0, τ] move ≤ τ ≪ μQ^k, so the margin
  covers them.

**(2) Does λ need D bounded separately? Yes.**
- The time cost of a switch is ≈ 2A ≈ 2D. Each death point serves ≤ 1 switch per chain-side
  (cubic-barrier), and the lateness is a maximum over chains, so the switch time is
  ≤ 2D·(4R/μ + 2^{k+2}).
- Hence lateness ≤ O(v)W/(v−1) + (τ+1)[(v+1)/v + 8Dv/μ] + 2D·(2^{k+2} + 8W/μ).
- With D ≤ D_max: λ = (v+1)/v + 8D_max·v/μ, and the additive term 2D_max·2^{k+2} ≤ O(w_k).
  **Linear: closes.**
- With D up to D₀ = O(W/(v−1)): the term 8Dvτ/μ ≈ τW/μ is a product, so a = 2, which **fails**,
  even with the sparse debris.
- The debris hypothesis improves λ from O(vD) (adversarial E₀, §22) to O(1 + vD/μ). It does not
  remove the need for a bounded lag.

**(3) §21 updated below:**
- Lemma S1, the per-chain-side death-point uniqueness, and the hierarchy's debris bound are
  proved on paper.
- The open gate is **the sustained lag is ≤ D_max**, or alternatively O(1) switches per chain.
- ErosionHC is to be stated with the debris hypothesis "pre-τ death points within distance R of
  the island ≤ 4R/μ + 2^{k+2}", supplied by the hierarchy as isolation is.

## 24. Last attempt at a bounded sustained lag: what the multilock traces show (no potential found)

**Traces of hand-seeded islands** (`multilock.py` fields, v = 3, N = 40):
- **w = v + 1 (the single lock).** Period 2. At every step one anyon has both readings stale
  (≈ 83, 84, rising by v per step) and moves outward. The other reads its partner at distance
  v + 2 (a leak in phase) and follows. The span stays v + 1. This lasts ≈ 2N.
- **w = 7 and w = 12.** While both frontiers read only stale values, both move outward and the
  span grows by 2 per step (7 → 11, 12 → 20). As soon as the partner's genuine signal arrives,
  after ≈ span/(v−1) steps, it beats the stale values (9 or 17 against ≈ 90). Both frontiers
  then move inward and the island collapses by ≈ w + 2·(expansion) steps. A short local
  oscillation appears near the end (12 → 10 → 8 → 8 → 6), but no in-phase alternation forms.

**What this indicates.** Keeping the frontier's inner reading non-fresh at a late time requires
(Lemma R) an exact leak through the opposite frontier, with link length s/v for span s. At
s = v + 1 a single pair of rays keeps this phase. At s ≈ Dv the phase must be kept by D
interleaved pairs at once, and in the traces it never forms. Cubic-barrier's lockstep contraction
δ(v+1) ≤ δ′(v−1) + 4 says that such a state would have to become dense (X every ≤ 2 steps per
frontier). W1 says that each chain on one world-line then dies in O(τ). So only switches could
sustain it.

**Candidate potentials tried, none proved monotone:**
- (i) the span: not monotone, since it grows during stale expansion;
- (ii) Σ c over the live chains: decreases on single world-lines (W1), but a switch can raise
  one chain's hit distance;
- (iii) the outward position of the hit points: monotone (proved, §22) but bounded only by the
  cone. Combined with c it gives no contraction, because the rate comparison of §20 fails.

**Outcome.** No monotone potential is found within the time box. Bounded sustained lag remains
open, and so does the alternative, O(1) switches per chain.

## 25. The conditional theorem (end of this phase)

**Theorem (conditional; paper).**
- **Assumption H.** Either (a) every sustained lag of X-event chains in runs from trivial
  messages is bounded by an absolute constant D_max, or (b) every chain has O(1) world-line
  switches.
- **Conclusion.** For the window family O_l (§1; two copies per level, gap ratios
  (α₀, α₁) = (0.26, 0.08), weight 3·2^l), Lake's decoder of Definition 3.1 at fixed message
  speed v ≥ v₀ (crude v₀ ≈ 92–95), under independent noise of rate 0 < p ≤ p₀(v), on a chain of
  N edges, satisfies

    (log N)^{21/20} ≤ E[min(τ_dec, N)]  for all large N.

  So the decoding time is not O(log N), and **Lake's Conjecture 1 fails** for this decoder at
  every fixed v ≥ v₀ (the conjecture asserts decoding time O(log L), eq. (104) of
  arXiv:2506.03266 v4).

**What the proof uses** (all on paper; none in Lean):

| Part | Content | Sections |
|---|---|---|
| 1 | The pattern at speed ∞: exact schedule, T = ⌈L_l/2⌉, exponent log √4.70 / log 2 ≈ 1.1165 > 21/20 | §1, Lemma 1.1, Theorem 1 |
| 2 | The pattern at finite v: the phase induction with criterion (C_k), the dark-window condition (A_k), certified recessors (B_k), the joint induction from τ_k^min − Q, giving v₀ ≈ 92–95 | §3, §6, §10 |
| 3 | The coarsened pattern P_K with a trivial-message start | §4(i) |
| 4 | Decoupling from the background via `decoupleMin` and light cones | §4(ii) |
| 5 | Background clearing via ErosionHC instead of the false ErosionV, applied only to history-consistent states (§5(1), (3)). ErosionHC holds with time C·W + C₀ + λτ by Steps 1′–4, Lemmas R, LS, lag, S1 and W1, the ghost and stall budgets, and the hierarchy's debris bound, **given Assumption H** | §5, §15–23 |
| 6 | The multi-scale recursion with the λτ term, for Q > λ + 1; the background time is poly(l) | §17, F4, §23 |
| 7 | Windows, Bonferroni and asymptotics as in InfProb/InfAsymp | §4(iv) |

**Not covered:**
- v < v₀ (numerically everything works down to v = 3);
- Assumption H itself;
- the Lean formalization (estimated ≈ 4000 + 3000 lines plus ErosionHC, §4);
- correlated (p-bounded but non-i.i.d.) noise.

**Numerical support for Assumption H:**
- the sustained lag is 1 in every search;
- at most 2 switches per chain;
- κ ≤ 2.2;
- no late X-events in exhaustive searches on 22 and 24 edges (v = 3, 4, 6) and 26 edges (v = 3).

**Late switches (coordinator's question).** Rays launched after τ_{k−1} do switch at lower-level
death points; every switch is at a pre-τ death by construction. See §26 for the time-depth bound
(≤ τv/Q switches at level ≤ k−2 debris, O(2^k) at level k−1). The gate is unchanged.

**This line is paused here.**

## 26. Reconciliation with cubic-barrier's switch accounting (coordinator's request)

**cubic-barrier's form.** Lateness is a max over chains, and a switch "at worst restarts a W1
period", so lateness ≤ κW/(v−1) + (τ+1)(v+1)/v·(1 + s_max), which needs s_max = O(1).

**Correction: switches do not restart the c budget.** Step 3 holds along the whole chain, so c
strictly decreases across switches too: c_R(u₀) < c_L(u₁) < c_R(u₂) < …. A switch can only slow
the decrease, with drop ≥ 1 instead of ≥ 2Av²/(v+1); it cannot raise c. So the single budget
c ≤ (τ+1)v covers all segments, and

  lateness ≤ κW/(v−1) + (τ+1)(v+1)/v + 2D·s,

with s the number of switches of the chain and D the lag (A ≈ D after LS's geometric phase).
This is §23's form. The "restart" form is weaker, because it multiplies (τ+1) by s.

**Can a ray launched after τ_{k−1} switch at lower-level death points? Yes.** By definition an
old reading is a hit before τ, and every switch passes a pre-τ death point (S1). So the split
"late switches = O(1)" does not exclude anything; all switches are pre-τ by construction.

**What the time-depth ordering gives.**
- Along a chain the hit time τ − c/v increases monotonically, since c decreases. So switches
  occur at death points in increasing order of death time.
- A death point of a level-j island (j ≤ k−2) lies at a time ≤ τ_j ≤ τ_{k−2} ≈ τ/Q. A switch
  there needs c ≥ (τ − τ_j)v ≥ (1 − 1/Q)τv. That is the top c-window, of size ≈ τv/Q, so
  **s_low ≤ τv/Q**.
- Level-(k−1) islands are ≥ μQ^{k−1} apart, so the cone (R ≈ W + (τ+1)v) meets
  ≤ R/(μQ^{k−1}) + 1 = O(1 + (2Q + vC′)/μ) = O(1) of them. Each has ≤ 2^k anyons, so
  **s_{k−1} ≤ O(2^k)**.
- Total: lateness ≤ κW/(v−1) + (τ+1)(v+1)/v + 2D·(τv/Q + O(2^k)).

**Does it close?**
- With D = O(1): the extra term is 2D·τv/Q + O(2^k), i.e. λ gains 2Dv/Q, which is small. Linear.
  **Closes.**
- With D up to D₀ = O(W/(v−1)): the term 2D·τv/Q ≈ 2τW/Q·v/(v−1). With τ ≈ C′Q^{k−1} and
  W ≈ 2Q^k this is ≈ 4C′Q^{2k−2}, against a budget of order Q^k. **Fails** for large k.
- So the second form ("late switches O(1)") does not hold in a useful sense. The early, deep
  switches are limited to ≈ τv/Q, but each can cost 2D.

**Outcome.** The gate is unchanged: **bounded sustained lag** (then everything closes, with
λ = (v+1)/v + 2D_max·v/Q + 8D_max·v/μ), or **O(1) switches per chain**. §21 and §25 stand, with
this sharpened switch count added as proved.

## 27. Referee notes on §22–23 and §26 (cubic-barrier), and an erratum

**S1, "never revisited" (cubic-barrier's proof, accepted).**
- Same-side rays of a chain are parallel, and later ones lie strictly further out at every
  common time: F(u′) + (u′−s)v > F(u) + (u−s)v, because (u′−u)(v−1) > 0.
- If ray k hits Y at back-time t₁, then going further back Y stays strictly inside ray k (the ray
  outruns it at speed v > 1), hence inside every later ray.
- Between t₁ and Y's death t_d, Y stays strictly inside ray k+1. Otherwise ray k+1 would meet the
  living Y (or something nearer) and would not pass it.
- So Y is never hit again, and a switch happens exactly when Y dies in the strip between rays k
  and k+1. Hence #switches per chain-side ≤ #world-lines dying in the cone.

**§26 confirmed.** cubic-barrier retracts "a switch restarts a W1 period". Step 3 uses only Lemma
R's exact equality and MoveRF, so c strictly decreases across switches. A switch to a farther
world-line with larger c would violate MoveRF and end the chain. The depth-ordering count
s ≤ τv/Q + (level-(k−1) term) is accepted, with the premise stated explicitly:
- **(Premise D)** all structures of level ≤ k−2 in the cone's domain of dependence have died by
  time τ_{k−2} ≤ C′Q^{k−2} ≤ τ/Q, since τ ≥ τ_{k−1}.
- The earlier O(τ²v/μ) objection is withdrawn.

**Erratum to §23(1) (debris count).** `GacsM`
(`FTQCLean/FT/LocalDecoder/Lake/GacsM.lean`):
- **Definitions:**
  - `Good S k x`: x ∈ S and every y ∈ S with |y − x| ≤ LL k = (μ+1)Q^k satisfies
    |y − x| ≤ hh k = Q^k − 1.
  - The island P(k, x) is the set of points of R k within hh k of a good x.
  - R k is the set of errors not assigned to an island of level < k.
- **Separation (the packing step is correct).** A level-j island is separated by > LL_j − hh_j
  ≥ μQ^j from every other point of R_j, which contains every structure of level ≥ j. So
  pairwise separation ≥ μQ^j among structures of level ≥ j holds, and the count
  "≤ R/(μQ^j) + 1 islands of level j in a region of size R" stands.
- **Weight (wrong in §23).** A level-j island has at most 2hh_j + 1 = 2Q^j − 1 points, **not 2^j**:
  2^j is the size of the witness trees in the probability bound, not of an island.
- **Corrected count.** The pre-τ death points in a region of size R number at most
  Σ_{j<k} (R/(μQ^j) + 1)·2(2Q^j − 1) ≤ **4kR/μ + O(Q^k)**. The k factor returns.
- **Region (cubic-barrier).** The region is the cone's domain of dependence at time 0, of width
  R + 2τ, not R. This changes only constants.

**Consequences.**
- §26's depth-ordering bound does not use island weights. The level-≤(k−2) switches are
  ≤ τv/Q by the c-range argument, and the level-(k−1) term becomes O(1)·O(Q^{k−1}) = O(Q^k)
  (O(1) islands, each with ≤ 2Q^{k−1} points). So s ≤ τv/Q + O(Q^k).
- With D = O(1) the switch cost 2D·s is λτ with λ ∋ 2Dv/Q, plus O(Q^k), both tolerated. The
  §23 form with μ (λ ∋ 8D_max·v/μ) is replaced by §26's 2D_max·v/Q.
- **The gate is unchanged: a bounded sustained lag. §25 stays conditional.**
