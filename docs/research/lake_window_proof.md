# Lake's decoder at finite speed: a pattern with slow decoding (paper proof, draft)

Status: **draft; first review by cubic-barrier received (gaps A–F below, §6). v₀ = 43 is WITHDRAWN:
v₀ is to be determined (review estimate ≈ 75–80). Nothing here is in Lean.** Parts (1) and (2) are proofs up to the
routine checks named. Part (3) is a proof sketch with explicit inequalities. Its constant v₀ is
crude (of order 50); numerically the statement holds already at v = 3.
Scripts: `docs/research/lake_window/` (`recur.py`, `deep.py`, `late_win.py`, `margins.py`,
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
where that bound is below 10⁻¹⁰. For j ≥ 2k+4, G_j ≥ 1.2·L_{2k+2} > 5·S_k. ∎
*(To do for the final text: write the explicit C. It is routine.)*

**Theorem 1 (speed-∞ schedule).** Let l ≥ 4 and 2 ≤ k ≤ ⌊l/2⌋. At time t_k the error set of
`LakeInf.step^[t_k] (O_l)` is the union over all copies of O_{2k} in O_l (at offset p) of the
runs [p + a_k, p + L_{2k} − a_k). Consequently the decoding time is exactly
T_∞(O_l) = ⌈L_l/2⌉.

*Proof.* By induction on k.

*Base, k = 2.* A direct computation of O₄ (71 edges) alone gives the run [4, 67) at t = 4
(`runs_win.py`, the line t = 4). Within O_l the copies of O₄ evolve as if alone up to t = 4. The
only anyons of a copy that see outside it are its two outer ends. Each faces a gap G_j ≥ G₄ = 18
with its own run of span ≤ 14 on the other side, so it moves inward exactly as an isolated end
does. (The ties at distance 3 at t = 0, which are G₃ = 3 against span 3, are internal to O₄ and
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
`docs/research/lake_erosion_stale.md`). The counterexample uses stale values ≈ 2N that no history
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
