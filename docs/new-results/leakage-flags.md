# What does one leakage flag buy?

**One bit per group of four wires and lifetime window suffices to
divide the optimal leading wire cost by four.** This applies to the
four-layer toric extraction circuit, including its perfect closing
syndrome. The advantage can be certified at finite sizes too.
[Missed reports](leakage-misses.md) give an explicit tradeoff between
detector reliability and wire savings.

This note extends [the lifetime bound](leakage-scaling.md) and
[the independent-start converse](independent-leakage.md). The new
theorems are in `Toric.Extraction.Leakage`.

## Finite evidence with a guarantee against all record-only decoders

Take ten million rounds, lifetime ten, and target failure $2^{-40}$.
The starts on each wire and round are independent with probability
$p_L$. Ordinary faults are absent. Conditioned on the starts, the Pauli
labels on their footprints can have any joint law, including unused
footprints. Reliability must hold for every such law.

| $p_L$ | Necessary side, record only | Sufficient side, record only | Necessary side, all starts given | Sufficient side, one bit per block |
| ---: | ---: | ---: | ---: | ---: |
| $10^{-7}$ | 13 | 405 | 7 | 11 |
| $10^{-10}$ | 9 | 21 | 5 | 5 |
| $10^{-16}$ | 5 | 5 | 3 | 3 |

Each side $L$ costs $4L^2$ wires including ancillas. At $10^{-7}$, the
coarse decoder uses 484 wires while every record-only decoder needs
at least 676. At $10^{-10}$ exactly 100 wires suffice with flags,
compared to at least 324 without. At $10^{-16}$ the optima are 36 and
100. See [the checked comparisons](../../tests/Leakage/Optimum.lean).

The large difference between 405 and 11 is a difference in sufficient
sizes. A lower bound of 13 leaves room for much better record-only
schemes. The 11-site decoder receives 121 million classical flag bits
over the run. The extra information has a bandwidth cost.

## The upper bound also allows correlated noise and ordinary faults

Let $m=\min(\ell,T)\ge1$ and $W=\lceil T/m\rceil$. Use the original
joint local-stochastic law with rates $p$ on ordinary mechanisms and
$p_L$ on leakage starts. For each spatial group and each start window
report whether at least one leak started. A full window covers $4m$
wire-rounds and there are $L^2W$ bits. The decoder chooses a compatible
explanation of the record with the fewest additional unflagged blocks.

A failed correction has a connected witness in the block graph with
at least $\lceil L/2\rceil$ blocks. At least half of its unflagged
blocks must be true faults. A flagged block therefore contributes
linearly in its probability, an unflagged one through the square root.
For

$$
z = 74e\left(4mp_L + 2\sqrt{(16m+2)p}\right)<1
$$

the failure bound is

$$
\frac{LW}{100}\frac{z^{\lceil L/2\rceil}}{1-z}.
$$

The sufficient ratio can be rounded up to
$805mp_L+403\sqrt{(16m+2)p}$. For pure leakage the record-only
test uses $647400mp_L$ to power $\lceil L/4\rceil$. At $p_L=10^{-7}$
and $p=10^{-11}$ the two sufficient sizes are 405 and 19, or 656,100
and 1,444 wires. The latter uses 361 million flag bits. At $p_L=10^{-6}$
and $p=0$ the flag test still succeeds with 1,156 wires.
[Lean checks these integer tests](../../tests/Leakage/Flags.lean).

## Converse for independent starts with arbitrary labels

Assume $m\ge2$. Choose $1\le a<m$ possible start times per window.
There are $B=L\lfloor(T-1)/a\rfloor$ disjoint row and window choices.
Each row uses $d=\lceil L/2\rceil$ star wires. The probability one
wire is hit in the window is $q=1-(1-p_L)^a$.

* For a record-only decoder, simultaneously activate the two-column
  histories allowed by all hits. The final group on an odd row is a
  singleton. Multiplying labels at the same site preserves the addition
  law for detector columns and output sectors. Complementing the hit
  pattern in any one row-window changes the logical Z class and keeps
  the full record fixed, including the terminal syndrome. The remaining
  signed success advantage is at most $(1-C_d(q))^B$, where
  $C_d(q)=\sum_{j=0}^d\binom dj\min(q^j(1-q)^{d-j},q^{d-j}(1-q)^j)$.
* Even with all starts given, when a row is fully hit one can compare
  an empty assignment to a whole logical loop on that row. Both report
  the identical starts. One of the two labellings incurs failure on at
  least half the probability of a full hit.

For either case write $s=4$ without flags or $s=2$ with full information.
If the target $\varepsilon<15/32$ is attainable, the independent
erasure bound gives $q<1/2$. Then
$C_d(q)\ge q^{\lceil d/2\rceil}$ and in either case

$$
\frac{1-(1-q^{\lceil L/s\rceil})^B}{2} \le \varepsilon.
$$

`IndependentAt.necessary` uses $a=m-1$ and
$q\ge ap_L/(1+ap_L)$ to turn this into an integer test. It retains
the prefactor $B$ without raising anything to the power $B$.

## Optimal scaling

Set $N=k+\lceil\log_2 W\rceil$ and $r=\log_2(1/(mp_L))$.
The target is $2^{-k}$ for $k\ge2$. Along **any** family with
$mp_L\to0$ through positive values, $m\ge2$ and $r=o(N)$,

$$
L_{\rm opt}\sim s N/r,\qquad
\text{wires}_{\rm opt}\sim 4s^2(N/r)^2.
$$

The constructive side `recommended` has the same limits. In particular
`LowNoise.quarter_wires` proves that both the coarse-flag design and
the optimal fully informed decoder have wire count divided by the
optimal record-only wire count tending to $1/4$. Lifetime, target,
number of rounds and leak rate may vary together.

| Lean file | Result |
| --- | --- |
| `FT/Counting/ToricCircuit/MechanismFlags.lean` and `LeakageFlags.lean` | Flagged minimum-explanation decoder and its circuit error bound |
| `FT/Counting/Leakage/FlagSizing.lean` | Integer minimization and finite bit budget |
| `FT/Noise/Risk/ComplementPairs.lean` and `BlockAmbiguity.lean` | Product overlap and independent hit groups |
| `FT/Counting/Leakage/Superposition.lean` | Addition of legal histories and indistinguishable records |
| `FT/Counting/Leakage/Independent.lean` and `FT/Counting/Leakage/IndependentConverse.lean` | Quantifiers over decoders and labels, threshold order and both converse exponents |
| `FT/Counting/Leakage/Budget.lean` and `FT/Counting/Leakage/Optimum.lean` | Necessary test, exact optimality certificates and explicit sufficient sizes |
| `FT/Counting/Leakage/SharpScaling.lean` | Sharp side and wire constants |

The optimality statements use independent starts with arbitrary Pauli
labels and no ordinary noise. The joint upper bound with ordinary faults
does not assert optimality. The decoder is a mathematical minimum over
compatible explanations. These theorems give neither a runtime bound
nor a physical implementation of leakage detection. A coherent leakage
process need not obey this Pauli model.
