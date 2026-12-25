Numerics for the bi-entangling threshold of the noisy CNOT (VHP, arXiv:quant-ph/0408076, §III).
Run from this directory with numpy, scipy, cvxpy (solver SCS).

- common.py: the Choi state J_p (qubit order A2, B2, A1, B1), the three cuts, the 60 two-qubit stabilizer states.
- lp.py: inner bound. LP over products of stabilizer states across the three cuts; bisection in p.
- witness.py: outer bound. Decomposable (PPT-mixture) witness W = P_m + Q_m^{T_m}, minimizing tr(W J_p).
- closed.py: the witness polynomial in p; its root.
- pauliW.py: the witness in the Pauli basis, and the stabilizer group of the CNOT Choi state.
- decomp.py, reduced.py: explicit decompositions at p* = (8 - 2√6)/5. reduced.py twirls over the stabilizer group (12 atoms).
