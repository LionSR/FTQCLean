# ABIN, quant-ph/9611028: the input convention under wire noise

The paper is Aharonov–Ben-Or–Impagliazzo–Nisan, "Limitations of Noisy Reversible Computation".

Definition 2 says that a reversible circuit `F` implements `f` "if for every x ∈ {0,1}^n, the
first output bit of F(x0) is f(x)". Each input bit therefore sits on a single wire. In the noisy
model each wire "flips its value … with probability p, each time unit", and the inputs are
present at time 0.

Read literally, the model cannot compute parity, although parity is in NC¹. Every input bit
suffers at least one noise step before it can be copied. The `n` corruptions are independent,
each with probability `p`, so the advantage of any circuit on parity is at most `(1−2p)^n`. This
contradicts Theorem 1 and Corollary 1 ("Polynomial size noisy reversible circuits have exactly
the power of (non-uniform) NC^1").

The proof of Theorem 1 (§2) does "replace each bit in R by 3^d bits", so it supplies `3^d`
copies of each input bit. With the convention that each input bit is given in `r(n) = poly(n)`
copies at time 0, Theorem 1 and Corollary 1 hold. The same convention is needed in the quantum
model; it is used in `docs/research/abin_qnc1.md`, §3.
