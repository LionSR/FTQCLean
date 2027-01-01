# Quantum Tanner codes at any fixed rate below one

Given $0<R<1$, `QuantumTanner.RatioFamily.constant_overhead` in [FT/ConstantOverhead/QuantumTanner/Unconditional.lean](../../FTQCLean/FT/ConstantOverhead/QuantumTanner/Unconditional.lean) produces a family with a positive two-sector circuit threshold. It takes **no graph or local-code assumption**. For any fixed slack $\eta>0$ the physical space for sufficiently wide polynomial-depth computations with fixed target error obeys

$$N_{\mathrm{phys}}\le(1+\eta)\frac{\kappa}{R}W.$$

Here $W$ is the logical width and $\kappa$ is the architecture's multiplier for data and ancillary blocks. The theorem bounds `totalFail` in the Gottesman architecture, including propagation of circuit faults to both sectors. Using this as an output-law bound for an application still requires the protocol to be correct off the bad events, as in `CSSLDPCFamily.css_constant_overhead_threshold`. No assumption about a decoder's running time enters this bound.

The previous Tanner specialization gave $8\kappa W$ conditional on the graphs. For instance $R=0.95$ and $\eta=0.01$ give $N_{\mathrm{phys}}\le(101/95)\kappa W$. The noise threshold can change drastically with $R$. This is an **asymptotic existence theorem**. The verified degree and starting block size are extremely large. The new bound does not promise the same reduction for a fixed device and error rate.

## The estimates behind the construction

Write $N=|G|$, $n=N\Delta^2$. In [Stabilizer/Expander/QuantumTanner/Good.lean](../../FTQCLean/Stabilizer/Expander/QuantumTanner/Good.lean) the dimensions of the binary local codes are $k=\lceil\Delta/E\rceil$ and $\Delta-k$. Choose an integer $E\ge6$ with $5/E\le1-R$. Take the simultaneous product expansion $\rho$ from [the local code proof](local-robustness.md). Choose fixed degree $\Delta\ge64 E$ and growing groups with singular value ratio $c=\rho/12$ from [the Cayley construction](cayley-gap.md). The same generator set can be used on both sides. The block lengths grow by a factor of at most 512.

| Quantity | Lean guarantee |
| --- | --- |
| Logical qubits | At least $N(\Delta-2k)^2\ge Rn$ |
| Distance | At least $\lceil 7\rho^2 n/(8\Delta)\rceil$ |
| Check rows per sector | $2Nk(\Delta-k)$ |
| Check weight | At most $(k+1)(\Delta-k+1)$ |
| Checks touching a qubit per sector | At most $2k(\Delta-k)$ |

The two sectors together need at most $(1-R)n$ check rows. The check matrices can have redundant rows. [SystematicProduct.lean](../../FTQCLean/Classical/TensorCodes/SystematicProduct.lean) chooses pivot coordinates for any linear code and tensors the two systematic bases. This replaces the generic check weight $\Delta^2$ and incidence $2\Delta^2$ by bounds of order $\Delta^2/E$ when the target rate increases. These are savings **at the same degree**. The construction also increases $\Delta$ as the rate approaches one.

## A weighted distance argument

Use the four types of vertices and line decompositions of Leverrier and Zémor. The argument below gives a different sufficient condition from the near-Ramanujan one in the original [expander note](../paper-gaps/lz22_expander_hypothesis.tex). Let $W=C_0+C_1+R_0+R_1$ be a word decomposed into column and row families, $m$ the total number of nonzero lines. At type $\tau=(i,j)$ let $C_\tau(x),R_\tau(x)$ count the nonzero columns of $C_i$ and rows of $R_j$ at $x$. Put $L_\tau=C_\tau+R_\tau$, $Q_\tau=\sum_x L_\tau(x)^2$, $t_\tau=\sum_x L_\tau(x)$. For the opposite type $\bar\tau$, $t_\tau+t_{\bar\tau}=m$, and $Q_\tau\ge t_\tau$ by integrality.

In a locally minimal splitting the weight of the view of $C_i+R_j$ is at least $\rho\Delta L_\tau(x)$. When $W=0$ the other two families give exactly that view. Every row of the opposite column word has weight at most the number of active columns at its row neighbour. Similarly for the opposite row word. This gives

$$\rho\Delta L_\tau(x)\le (A_\tau C_{\mathrm{flip}_1\tau})(x)+(B_\tau R_{\mathrm{flip}_2\tau})(x)$$

where $A_\tau,B_\tau$ are the two adjacency sums. Multiply by $L_\tau(x)$ and sum. [CayleyBilinear.lean](../../FTQCLean/ForMathlib/GroupTheory/CayleyBilinear.lean) gives

$$\langle f,A_\tau g\rangle\le\frac{\Delta}{N}\sum f\sum g+
\frac{c\Delta}2(\|f\|_2^2+\|g\|_2^2).$$

The mean terms at type $\tau$ sum to $\Delta t_\tau t_{\bar\tau}/N$. Across all four types their sum is at most $\Delta m^2/N$. The spectral terms sum to at most $(3c\Delta/2)\sum_\tau Q_\tau$ since $C_\tau^2+R_\tau^2\le L_\tau^2$. With $\sum_\tau Q_\tau\ge2m$, a nonzero locally minimal relation has

$$m\ge (2\rho-3c)N.$$

[Stabilizer/Expander/QuantumTanner/Weighted.lean](../../FTQCLean/Stabilizer/Expander/QuantumTanner/Weighted.lean) also treats a stalled decoder with perturbation $P$. For a locally minimal decomposition of $W$ and a stall on $W+P$ with tolerance $\epsilon$, it proves

$$(\epsilon\rho-3c-m/N)m\le 8|P|.$$

Finally, a commuting word $x$ splits at both check types into a relation with $\rho\Delta m\le 2|x|$. Minimize $m$ within its logical class. A change of splitting at one vertex changes the selected part by zero or a placed tensor product stabilizer. Thus this minimizer is locally minimal. A nontrivial class gives $m>0$, hence $2|x|\ge\rho\Delta(2\rho-3c)N$. Apply this on both sides of the CSS code. See [Stabilizer/Expander/QuantumTanner/RatioDistance.lean](../../FTQCLean/Stabilizer/Expander/QuantumTanner/RatioDistance.lean).

The stronger spectral assertion $\lambda^2\le4\Delta$ for the old structure `QuantumTannerExpanders` remains open in Lean. Weighted mixing bypasses it for the overhead theorem.
