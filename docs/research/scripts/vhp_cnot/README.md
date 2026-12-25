Numerics for the bi-entangling threshold of the noisy CNOT (VHP, arXiv:quant-ph/0408076, §III).
Run from this directory with numpy, scipy, cvxpy (solver SCS).

- common.py: the Choi state J_p (qubit order A2, B2, A1, B1), the three cuts, the 60 two-qubit stabilizer states.
- lp.py: inner bound. LP over products of stabilizer states across the three cuts; bisection in p.
- witness.py: outer bound. Decomposable (PPT-mixture) witness W = P_m + Q_m^{T_m}, minimizing tr(W J_p).
- closed.py: the witness polynomial in p; its root.
- pauliW.py: the witness in the Pauli basis, and the stabilizer group of the CNOT Choi state.
- decomp.py, reduced.py: explicit decompositions at p* = (8 - 2√6)/5. reduced.py twirls over the stabilizer group (12 atoms).

Exact certificates for the Lean proof (`FTQCLean/Clifford/NoisyGates/BiEntanglingCNOT.lean`). Run them in this order:

- exact.py: the witness certificates `4W = u u† + Γ_c(Σ v v†)` for each splitting, with integer vectors (sympy).
- ub3.py, tw.py: the LP over the 60 stabilizer states. tw.py twirls over the stabilizer group G and solves the 10-atom vertex exactly in ℚ(√6).
- gen.py: checks the exact identity for J_{p*} with sympy.
- gen_lean.py: re-checks all the integer identities in the Lean conventions and writes the Lean data.
- gen3.py: base-5 codes for the 160 product vectors.
- central2.py: the product decomposition of the central term (I ⊗ D)U.
