# ABIN, quant-ph/9611028: the input convention under wire noise

The paper is Aharonov–Ben-Or–Impagliazzo–Nisan, "Limitations of Noisy Reversible Computation".

Definition 2 says that a reversible circuit `F` implements `f` "if for every x ∈ {0,1}^n, the
first output bit of F(x0) is f(x)". Each input bit therefore sits on a single wire. In the noisy
model each wire "flips its value … with probability p, each time unit", and the inputs are
present at time 0.

Read literally, the model cannot compute parity, although parity is in NC¹. Under ABIN's timing
the first gate layer acts before the first noise step. Each first-layer gate of arity `k` touches
at most `k` input wires. After that layer, the information about those inputs is spread over at
most `k` wires, each damaged independently with probability `p`. Each group of at most `k` input
bits is then lost entirely with probability at least `(2p)^k`, up to the constant convention for
flips. The advantage on parity is therefore at most `(1 − (2p)^k)^{n/k} → 0`.

This contradicts Theorem 1 and Corollary 1 ("Polynomial size noisy reversible circuits have
exactly the power of (non-uniform) NC^1"). It also breaks the quantum Theorem 4 and Corollary 2
(QNC¹ ∋ parity): their simulation delays only the |0⟩ initializations, not the input bits.

The proof of Theorem 1 (§2) does "replace each bit in R by 3^d bits", so it supplies `3^d`
copies of each input bit. With the convention that each input bit is given in `r(n) = poly(n)`
copies at time 0, Theorem 1 and Corollary 1 hold. The same convention is needed in the quantum
model; it is used in `docs/research/limits/abin_qnc1.md`, §3.

**A second gap: the Thm 4 formula.** The printed bound is size `O(s·polylog s)·2^{O(d·polylog d)}`
and depth `O(d·polylog d)`. The proof uses Aharonov–Ben-Or concatenation, whose number of levels
grows with the number of locations `v` (quant-ph/9906129, Lemma 11, per the referee of
`abin_qnc1.md`). The proof therefore gives depth `d·polylog(v)` and size `2^{O(d·polylog v)}`,
which is quasi-polynomial at `d = O(log n)`, matching ABIN's own word in Corollary 2.
