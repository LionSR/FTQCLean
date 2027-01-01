# Design scripts for the `[[15, 7, 3]]` quantum Hamming code

Python scripts that design and check the gadgets of the quantum Hamming code `Q_4`, the first
code of the Yamasaki–Koashi tower (arXiv:2207.08826v3) when it starts at `r = 4`. Their results
are not part of any Lean proof. The Lean files re-check the data they use with `decide`.

- `design.py` checks the logical basis
  `L = [428, 689, 794, 2198, 2339, 2573, 3008]`. The masks lie in the Hamming code, are
  orthonormal, have weight `1 mod 4`, and every word `c + sum x_a L_a` has weight
  `sum x_a mod 4`.

  It also builds the instruction lists of the verified preparations of `|0...0>` and `|+...+>`
  (189 instructions each) and of Steane error correction with verified ancillas
  (438 instructions on 105 qubits).

  It then checks every single fault by frame simulation:
  - each preparation passes the 1-filter and decodes with one error to its stabilizer space;
  - error correction satisfies ECRP and ECCP for `t = 1`.

  Run it with `python3 tools/hamming_design/design.py`. The error-correction sweep takes about
  four minutes.
- `dualbasis.py` computes a dual basis `h_i`, `phi_k` of the code with
  `1 = H^T Phi + Hh H + L^T L` over `F_2`. This is the data used in
  `FTQCLean/FT/Tower/Codes/Hamming/Q15Code.lean` to describe the stabilizer cosets.

The instruction lists of `design.py` agree with `prepZero 4`, `prepPlus 4` and `ecList 4` of
`FTQCLean/FT/Tower/Codes/Hamming/Gadgets.lean`, which defines them for every `r`. The rules of
`design.py` are `Q15.ruleZero`, `Q15.rulePlus` and `Q15.ruleEC` of
`FTQCLean/FT/Tower/Codes/Hamming/Q15Rules.lean`, and the fault-free checks are evaluated by the kernel
(`Q15Checks.lean`, `Q15ECRun.lean`, `Q15ECInput.lean`, `Q15ECCheck.lean`). The single-fault
checks are proved in the kernel as well: `Q15.singleFault` of
`FTQCLean/FT/Tower/Codes/Hamming/Q15Register.lean`, from the signature sweeps of
`Q15ECSingle.lean`, `Q15PrepZero.lean` and `Q15PrepPlus.lean`; see
`docs/paper-gaps/yk22_registers.tex`.
