# How much classical information does a leakage detector need to send?

The [coarse flag decoder](leakage-flags.md) uses the ordinary syndrome and
a set of reported spacetime blocks. A dense representation needs one bit
per block. In the ten-million-round example that would be **121 million
extra bits**. A single **12,416-bit** word suffices, including a charge
for transmission overflow in the original $2^{-40}$ failure budget.

The sender can process distinct reported block indices in increasing
order. It can keep the word itself as the persistent state between
updates. A variant keeps a count as well, costing ten more bits here.
Both are executable Lean definitions with proofs of correctness.

## A finite comparison

For side $L=11$, lifetime $\ell=10$, $T=10^7$ rounds, no ordinary faults
and per-wire leakage-start parameter $p_L=10^{-7}$, there are $4L^2=484$
quantum wires. Each of the $L^2\lceil T/\ell\rceil$ blocks can report
the start of a leak on any of four wires. The local-stochastic parameter
for its flag is $q=4\ell p_L=1/250000$. This permits correlations.

| Allocation of total risk | Decoder | Reports | Report cap | Bits sent | Necessary report bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Equal | $2^{-41}$ | $2^{-41}$ | 658 | 12,451 | $\ge 12,449$ |
| Tuned | $2^{-43}$ | $7/2^{43}$ | 656 | 12,416 | $\ge 12,413$ even allowing $2^{-40}$ |

[`tests/ReportSizing.lean`](../../tests/ReportSizing.lean) checks the integers
in the kernel and proves the combined memory guarantee for the actual
time-ordered encoder. The transmitted length is fixed for the full run.
The decoder receives the ordinary record separately. A union bound pays for
either logical failure with the true flags or incorrect flag reconstruction.
No independence between these events is needed. The same composition works
with missed reports via `Toric.Extraction.Leakage.Partial.compressed_le`.

The lower bounds are for **reconstructing the entire flag set**, using
a deterministic fixed-length message alone, uniformly over the stated
local-stochastic class. A decoder that uses the syndrome as side information,
or only needs the correct logical answer, has a different task. The lower
bounds do not apply to those tasks or to arbitrary smaller families of laws.

## Exact count tails and a finite converse

Let $S$ be the random set of reports in $n$ slots. Local stochasticity means
$\Pr(A\subseteq S)\le q^{|A|}$ for every fixed subset $A$. For
$1\le t\le n$ and $0\le q\le 1$, the **greatest** probability of $|S|\ge t$ is

$$
\alpha_t=\min_{0\le j\le t}\frac{\binom nj q^j}{\binom tj}.
$$

Count the $j$-sets in $S$ to obtain each upper bound. For equality, choose
the empty set with probability $1-\alpha_t$ and a uniform $t$-set otherwise.
All subset constraints hold simultaneously. For $q<1$ the minimum occurs at
$j=\max(0,\lceil(t-nq)/(1-q)\rceil)$, by the ratio of consecutive terms.
For $q=1$ take $j=0$. See `IsLocalStochastic.Count.greatest_tail`.

A code covering all masks of size at most $t$ exists precisely when its
length is at least $\lceil\log_2\sum_{i=0}^t\binom ni\rceil$. Its worst
error is at most $\alpha_{t+1}$ if $t<n$. Conversely, for **any** code of
$b$ bits and worst error at most $\varepsilon$, the distribution above gives

$$
(\alpha_t-\varepsilon)\binom nt \le \alpha_t 2^b.
$$

There can be at most one correctly reconstructed mask per message.
A second converse forces exact recovery of every mask with
$q^{|S|}>\varepsilon$ by concentrating the allowed product noise on that mask.

## Sharp leading cost

Write $m=nq>0$, $x=k\ln 2$, and $F(m,y)=y\ln(y/m)-y+m$. Let $y\ge m$
be the unique solution of $F(m,y)=x$, and let $b_*$ be the least length
for error at most $2^{-k}$. For $k\ge1$, $q\le1$ and $y<n$, put
$r=\log_2(n/y)$. The finite bounds are

$$
((1-y/n)y-\sqrt{2y}-2)r-1
\ \le b_* \le \left\lceil\log_2\sum_{i=0}^{\lceil y\rceil}\binom ni\right\rceil
\ \le (y+1)r+y/\ln 2+1.
$$

The upper bound follows by exponential tilting, valid for this whole
correlation class. For the lower bound, telescope increments of $F$
against consecutive factorial moments. In particular, for $nq\le t<n$,

$$
e^{-F((n-t)q,t+1)}\le\alpha_t\le e^{-F(nq,t)}.
$$

For every positive integer $t\le(1-y/n)y-\sqrt{2y}-1$, the lower estimate
with mean $(1-y/n)nq$ or the uniform shell law gives
$\alpha_t\ge 2\cdot 2^{-k}$. The code has to recover at least half the shell.
These estimates use no Poisson assumption.

**As $y\to\infty$ and $y/n\to0$, the optimum and the rounded cap cost are
both asymptotic to $y\log_2(n/y)$**. In particular their fraction of the
raw mask tends to zero. This holds across the transition between two regimes.

* If $m\to\infty$, $q\to0$ and $k/m\to0$, the leading cost is
  $m\log_2(1/q)$.
* If $x/m\to\infty$, put $a=x/\ln(x/m)$. Whenever $a\to\infty$ and
  $a/n\to0$, the leading cost is $a\log_2(n/a)$.

These results are in `FT/Noise/TailBounds/CountDeviation`, `CountRadius`,
`FT/Noise/Reports/Radius.lean`, `FT/Noise/Reports/Scaling.lean` and `FT/Noise/Reports/Limits.lean`. The central theorems
are `SparseReports.size_sandwich`, `optimal_and_cap`, `optimal_mean` and
`optimal_rare`.

## Executable code

The implementation in `FT/Noise/Reports/Ranking` and `FT/Noise/Reports/Codec.lean` uses the
combinatorial number system. For increasing indices $i_1<\cdots<i_s$ the
word before overflow is

$$
\sum_{j=0}^{s-1}\binom n j+\sum_{j=1}^s\binom{i_j}j.
$$

Adding the next index $i$ increases the word by $\binom ns+\binom i{s+1}$.
The count $s$ can be read back by binary search on the prefix sums of the
binomial row. The receiver uses bisection to recover each index, largest
first. `Enumerative.streaming_word` proves the rolling recurrence and
`Enumerative.stream_covers` proves correctness through the cap. The block
numbering orders all blocks of one time window before the next.

Run `lake env lean --run tools/report_bench.lean` to check both streaming
variants on the full-size examples. These tests supplement the universal
proofs. The stated persistent-state bound excludes temporary arithmetic
workspace, collecting and ordering the flags within the current window,
the receiver's storage, and the syndrome data. There is no claim about
real-time operation or the computational cost of quantum recovery.
