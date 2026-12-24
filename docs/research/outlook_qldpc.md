# Open problems on quantum LDPC codes, single-shot correction, logical gates and decoders

Survey of the open statements in the outlook and discussion sections of recent papers (2023–2026),
made to choose a problem to settle in Lean. Quotes are from the arXiv sources (LaTeX stripped).
"Impact" and "provability" are my own judgement: high (H), medium (M), low (L).
"Lean": whether the statement could be settled completely with the library as it stands.

| # | Paper, place | Open statement (quoted) | Best known | Impact | Provable / Lean |
|---|---|---|---|---|---|
| 1 | Zhao, arXiv:2506.19219 (PRA), Sec. III, Conjecture 1 | "Given two classical codes δ_a and δ_b with parameters [n_a,k_a,d_a,E_a] and [n_b,k_b,d_b,E_b], the energy barrier of the tensor product code δ_c is Δ(δ_c) ≥ min[d_a E_b, E_a d_b]." | Lemma: Δ ≥ min(d_a,d_b); numerics "strongly support" the conjecture | M (used for the conditional HHGP bounds of Sec. IV–V) | **Refuted here**, see below |
| 2 | Wei et al., arXiv:2601.19848, Sec. "Bounds" | "we conjecture that every [[n,k,d;4]] code satisfies the square-root barrier d=O(√n)" | toric/HGP reach Θ(√n) | H | Hard (needs a structure theorem for weight-4 codes); a counterexample would need large n |
| 3 | Campbell, arXiv:1805.09271, Sec. "Energy barrier" | "the converse statement would be that any LDPC check family with a macroscopic energy barrier has good soundness. We have neither proof nor counterexample" | open | L–M | Easy counterexample by direct sum with a k=0 block of bad soundness (a trivial observation; not pursued) |
| 4 | Midha–Gopalakrishnan–Abanin, arXiv:2612.17305, Discussion | "A natural question is whether every linearly confined quantum code admits a sparse mapping to a code satisfying bounded local descent." | open | M | Too vague to formalize |
| 5 | Wills–Lin–Zhang–Hsieh, arXiv:2603.04543, Open Problem 1–3 | "Can we construct explicit and asymptotically good quantum error-correcting codes with low-depth parallel classical decoding algorithms?" | randomized constructions | H | Construction-heavy |
| 6 | same | "it is not known whether there exist LDPC codes with low-depth or complexity encoders, even on the classical side." | — | H | Hard |
| 7 | Golowich–Tamo–Zhu, arXiv:2609.27801, Sec. Future work | "Improve the distance bound d ≥ n^{(1−ε)/r} to (even close to) linear in n" for high-yield transversal C^{r−1}Z | d ≥ n^{(1−ε)/r} | H | Hard |
| 8 | same | "It in particular remains an open question to construct a magic state distillation procedure with constant space-time overhead." | polylog time overhead | H | Hard |
| 9 | Wills–Hsieh–Yamasaki, arXiv:2408.07764, Open Questions 1–3 | "What are the optimal parameters of a quantum LDPC code supporting a transversally implementable non-Clifford gate?" | good codes over F_1024; qubit CCZ later | H | Hard |
| 10 | He–Vaikuntanathan–Wills–Zhang, arXiv:2502.01864, Open Problem 1 | "Does there exist an asymptotically good qubit code supporting a transversal, addressable CCZ gate?" | partial (2611.23762 almost good, conditional) | H | Hard |
| 11 | Meiburg, arXiv:2609.38996, Sec. Future work | "an asymptotically good Pauli-LDPC family with fully addressable transversal non-Clifford one-qubit gates" | open | H | Hard |
| 12 | Zhang–Liu, arXiv:2612.29978, Sec. VI | "Can a stabilizer family attain S+O(log k) at fixed phase order and distance three for every partition?"; optimal rate for individual control "lies between 4/11 and 2/3" | 4/11 ≤ rate ≤ 2/3 | M | Finite searches possible, gap closing hard |
| 13 | Baspin, arXiv:2610.11097, Thm 1 | lower bound Ω̃(k²) ancillas for all measurements by sparse surgery; tightness open | Ω(k²/(ω log n)) | M | Upper bound construction needed |
| 14 | Yuan–Cowtan–He–Lin–Williamson, arXiv:2603.05082, Conclusion | "Is it possible to improve the overhead of quantum code surgery to O(W) by incorporating more of the structure of the underlying code?" | O(W log W) | M | Construction |
| 15 | same | "Is it possible to prove that the asymptotic overhead of our quantum code surgery procedure is the lowest achievable for any general purpose quantum code surgery procedure based on an auxiliary graph?" | — | M | Lower bound, plausible but needs a model |
| 16 | Cowtan–He–Williamson–Yoder, arXiv:2503.05003, Discussion | "How to attain a reasonable degree of parallelism in a fixed-connectivity regime … without increasing space cost substantially remains an open question" | — | M | Vague |
| 17 | Cowtan–He–Williamson–Yoder, arXiv:2510.14895, Discussion | "when is it possible to efficiently devise a sparse auxiliary hypergraph H with high modular expansion even if the original subcodes have low soundness?" | — | M | Vague |
| 18 | Golowich–Chang–Zhu, arXiv:2510.06760, Sec. 1 | "it remains an open question to construct an asymptotically efficient decoder for qLDPC-code lattice surgery" | — | H | Hard |
| 19 | Tan–Hong–Lin–Gullans–Hsieh, arXiv:2510.08552, Open Problem 1 | "Can we achieve constant spatial overhead for universal fault-tolerant quantum computation with single-shot universality for HGP codes under the local-stochastic noise model?" | adversarial noise only | H | Large; library has HGP single-shot pieces |
| 20 | Golowich–Guruswami, arXiv:2609.39345, Sec. 1 | "we leave the development of a full universal fault-tolerance scheme based on these ideas for future work" | injection/ejection only | M | Large |
| 21 | Chang–He–Yoder–Zhu–Jochym-O'Connor, arXiv:2603.02157 | "We leave the proof of distance preservation of the toric fast surgery gadgets with intermittent transversal gates for future work." | — | M | Possible, needs the gadget formalized |
| 22 | Sahay–Long–Khemani, arXiv:2609.02999 | "We conjecture that Bravyi–König continues to hold for all finite depth circuits of few-body but possibly non-local gates" | proved for 2D toric code | H | Hard |
| 23 | Zhu, arXiv:2507.15056, Sec. 1 | "it remains an open question whether there exists a 'good quantum processor' that achieves constant space-time overhead for universal fault-tolerant computation along with a linear distance" | — | H | Hard |
| 24 | Li–Li–Liu–Nguyen, arXiv:2512.21922, Conjecture | cup products α⌣β⌣γ ≠ 0 on sheaf codes (nontrivial k_CCZ) | evidence only | H | Hard |
| 25 | Hasegawa–Yamasaki, arXiv:2609.16125, Sec. Outlook | "a polynomial-time decoder for hyperbolic color codes that simultaneously admits a provable finite threshold and a polynomially growing decoding radius" | — | M | Hard |
| 26 | Breuckmann–Golowich–Vazirani, arXiv:2608.16857 | "We leave it as an open question to reduce this alphabet size." | large alphabet | M | Hard |
| 27 | Prakash, arXiv:2612.00419 | efficient decoder for good qutrit codes with transversal non-Clifford; "how many copies of Ū can be extracted … a question about the subrank of the cubic form" | — | M | Subrank: finite cases searchable |
| 28 | Krishna–Navon–Wootters, arXiv:2310.07868, Sec. Open problems | improve the quantum Viderman decoder radius beyond small-set-flip | slight improvement | M | Hard |
| 29 | Zhao–Doherty–Kim, arXiv:2407.20526, Outlook | energy barrier of homological, balanced and lifted product codes | HGP: Δ = Θ(min E) | M | Open-ended |
| 30 | Roberts et al., arXiv:2510.05479 / Lin–Wang–Hsieh, arXiv:2411.03115 | self-correction in 3D: "can we construct a family of codes of increasing size with T_mem → ∞ for fixed β?" | partial (layer codes) | H | Hard |
| 31 | Baspin, arXiv:2509.17356, Open question 1 | relation of free-energy barrier to the n^{1/3} Bravyi–Terhal bound in 3D | — | M | Hard |
| 32 | Li–Gan–Wu–Zhang–Zhang, arXiv:2509.26494 | parity obstruction: "even order suffices" for degree-optimal BB schedules; holds for j ≤ 9 | j ≤ 9 checked | L–M | Finite cases by `decide` possible |
| 33 | Jochym-O'Connor–Kubica–Yoder, arXiv:1710.07256 | "a challenging open problem to find efficient methods to compute (or approximate) the disjointness" | NP-complete (2108.04738) | L | settled in part |
| 34 | Hsieh–Li–Lin, arXiv:2510.09601 | "We conjecture that to obtain a weight reduction scheme with a good soundness parameter, one should design a weight reduction scheme for five-term chain complexes" | — | M | Vague |
| 35 | Yuan–Baspin–Williamson, arXiv:2603.04883 | "Is it possible to reduce the weight and total degree to 5 …?" | weight 6 | M | Construction |
| 36 | Wang–Irani, arXiv:2511.10961 | conjecture that random expanders admit a cycle basis with expected maximum edge participation O(log n) | — | M | Probabilistic, hard in Lean |
| 37 | Matsuura et al., arXiv:2609.37699 | "whether an asymptotic constant rate is compatible with a linear gate depth in the number of logical qubits to implement an arbitrary logical Clifford gate" | — | M | Counting argument plausible |
| 38 | Wu–Lin–Cheng, arXiv:2611.04964 | rate and distance of addressable transversal phase-gate codes "to practically meaningful values, such as a few percent" | — | M | Construction |
| 39 | Golowich–Guruswami, arXiv:2408.09254 / San-José, arXiv:2609.08203 | asymptotically good CSS codes with strongly transversal T | open | H | Hard |
| 40 | Khodaiemehr–Feng, arXiv:2612.27233, Conjecture 1 | low-noise hashing: Q(D_q) = h(q) for small q | reduced to one inequality | H | Hard |
| 41 | Lu–Fu–Liu, arXiv:2605.31441 | "whether there exists an efficient algorithm for finding a set of stabilizer generators that realizes the minimal intrinsic dimension" | — | L | — |
| 42 | Zhao–Yan, arXiv:2608.18420 | at what first weight does degeneracy strictly override every most probable error | — | L | finite searches |

## Choice

Item 1 met all three criteria: named as open (a formal conjecture, with an appendix asking for a
proof), settled by a short structural argument, and decidable on small cases. Exhaustive search
over random parity-check matrices on 4 × 5 grids found violations, and the mechanism behind them
gives a family on which the conjecture fails by an unbounded factor:

* **Mechanism.** In the tensor product code a state whose rows and columns are prefixes of
  fixed orders (a Young diagram) has energy equal to the sum of the energies of its columns in
  the first code and of its rows in the second. The rectangular path of the conjecture keeps all
  `d_b` columns at the same height, so all pay `E_a` at once; a staircase path staggers them, so
  only a few pay the peak at any time.
* **Family.** For even `L ≥ 4`, the repetition code of length `L` with the chain checks
  `{i, i+1}`, the all-ones check and the checks `[L] \ {i, i+1}` gives every odd-weight state
  energy exactly `L`, so `d = E = L`. The tensor product with itself has energy barrier at most
  `4L`, while the conjecture asserts `L²`; Zhao's proved lower bound `min(d_a, d_b) = L` is
  therefore tight up to a factor 4.

* **LDPC family.** The Ising model on a path of `s³` vertices joined to an `s × s` grid
  (weight-2 checks, every bit in at most 4 checks, `N = s³ + s²`) has `d = N` and `E ≥ s`; its
  tensor square has energy barrier at most `2N + s(s² + 3) ≤ 4N`, against `dE ≥ sN = Ω(N^{4/3})`.
  So the conjecture fails also for LDPC codes, by a factor `Ω(N^{1/3})`.

* **3D hypergraph products.** Zhao's conditional bound `Δ(L_Z) ≥ min_{ℓ≠m} d_ℓ E_m` for 3D
  hypergraph product codes (stated after Theorem 16) also fails: for three copies of the comb code,
  `Δ(L_Z) ≤ 4N < dE`. A Z error on one slice of the first block has the energy of a state of the
  tensor product code, and is a nontrivial logical when the slice index lies in a cycle of `δ_a`.

Lean files: `FTQCLean/Classical/EnergyBarrier/` (see the module docstrings). Status of each claim
is in the message to the coordinator and in the module docstrings.
