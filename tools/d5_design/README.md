# Distance-5 gadget design for the [[17,1,5]] color code

These scripts are the evidence behind the design reported for unit 15 in
`docs/coverage/agp.md`. Nothing in the Lean library depends on them.

| File | What it does |
|---|---|
| `sim.py` | Pauli-frame simulator for non-adaptive CSS fragments. It uses the same fault model as `FTQCLean/FT/Tower`: a fault is a nonzero Pauli on the qubits of one location, applied after the operation (for a measurement, before the readout). `detectors` finds a basis of the deterministic parities of the record by propagating measured operators backward. `single_faults` lists, for every location and every nonzero Pauli on it, the detector bits and the residual on the output block. It also contains the encoders `enc_fanout`/`enc_dual` and the code constants (faces, reductions modulo `C` and `C^⊥ = C + 1̄`). |
| `check2.cpp` | Exhaustive checker for every set of at most two faults. Faults are grouped by their detector bits; within a group it searches for a correction modulo `C^⊥` of weight at most the number of faults (the filter, PPP or ECRP). Within each subgroup sharing the input-syndrome coordinate, it searches for one logical class that decodes to the target within 2 errors (PCP or ECCP). A group with no valid choice is reported as bad. |
| `run2.py` | Driver: `prep_singles` and `ec_singles` (for EC, a change of detector basis into the input-syndrome coordinates and the rest), and `run_dec2`, which calls `check2`. |
| `design.py` | The designs: random and deterministic encoders, the recursive verified ancilla `anc`, the preparations `ZERO` and `PLUS`, Steane EC, the deterministic encoder mixes, and the negative designs. |
| `kernel_bench.py` | Writes a Lean file that checks, by `decide +kernel`, a coset-table test on every sum of two of the first `K` single-fault signatures of the `|0̄⟩` preparation. It measures the cost of the pair check (`K = 150`, 11,325 sums: about 70 s, about 160 sums per second). |
| `post_design.py` | Postselected designs (rejection on any nontrivial detector, Gottesman §13.1): for a verified `\|0̄⟩`, tests the postselected PPP and PCP at `t = 2` (`PauliFrame.PrepGadget.IsPPPPost`, `IsPCPPost` in `FTQCLean/FT/Tower/Post/Prep.lean`) on every set of at most two faults whose detector bits vanish. Pairs are grouped by detector bits, so only accepted sets are enumerated. |
| `post_lean.py` | Writes the Lean data of `FTQCLean/FT/Tower/Codes/D5/PostData.lean`: the instructions of the `XZ_X` preparation of `\|0̄⟩` (seed 0) and of its Hadamard dual for `\|+̄⟩`, the detectors of both verifications, and the tables `repD`, `repC` of all corrections of weight at most two by syndrome; it reruns the exhaustive postselected check on the written data (`bad zero 0 bad plus 0`). The kernel checks are in `D5/PostPrep.lean` and `D5/PostCheck.lean`. |
| `lead_table.py` | Builds the coset-leader table `leadTbl` of `FTQCLean/FT/Tower/Codes/D5/Code.lean`. |
| `wide_lean.lean` | Writes `FTQCLean/FT/Tower/Codes/D5/WData.lean`: the final tableau `ecRun` of the mirrored run of error correction and the certificate `ecCert` found by `Reflect.searchW`, computed by compiled evaluation from `D5.wNum`. Run from the repository root as `lake env lean tools/d5_design/wide_lean.lean > FTQCLean/FT/Tower/Codes/D5/WData.lean` (a few seconds). The literals are checked by the kernel in `D5/WRun.lean` and `D5/WCheckE.lean`. |

A verified ancilla `(enc, [(typ, child), ...])` encodes a block and then checks it with
checker blocks, each prepared recursively by `child`:

- an `X` check is `CNOT A→B` followed by `measZ B`;
- a `Z` check is `CNOT B→A` followed by `measX B`.

`ZERO` is `A, X, X, Z(X, X), Z(X, X)`. `PLUS` is its Hadamard dual.

## Reproducing

```bash
cd tools/d5_design
g++ -O2 -o check2 check2.cpp
python3 design.py zero 0      # |0bar>: q 153, ops 737, 1,796,906 groups, bad 0   (~3 min)
python3 design.py plus 0      # |+bar>: q 153, ops 733, 1,748,235 groups, bad 0   (~3 min)
python3 design.py fixed mix1  # deterministic mix: q 153, ops 789, bad 0
python3 design.py fixed mix2  # deterministic mix: q 153, ops 781, bad 0
python3 design.py fixed allF  # all fan-out encoders: bad 300
python3 design.py ec 0        # Steane EC: q 323, ops 1554, 8,074,363 groups, bad 0 (~40 min)
python3 design.py neg XZ 0    # one X and one Z check: bad 5436
python3 lead_table.py        # writes tbl.txt
python3 post_lean.py OUT.lean   # Lean data of D5/PostData.lean; prints bad zero 0 bad plus 0
python3 post_design.py XZ_X 0   # postselected A, X, Z(X): q 68, ops 306, 62,171 accepted sets, bad 0
python3 post_design.py ZERO 0   # postselected ZERO: q 153, ops 737, 247,999 accepted sets, bad 0
```

The other entries of `NEG` (`unverified`, `XXZZ`, `ZZXX`, `X2Z2pre1`, `X3Z3pre1`) reproduce
the remaining negative counts in `docs/coverage/agp.md`. Counts vary with the seed of the
random encoders, and the doc gives ranges over seeds.

### Postselected designs (`post_design.py`)

With rejection the verification tree can be much smaller. Results at `t = 2`, seed 0 (bad =
accepted fault sets of size at most two violating postselected PPP or PCP):

| design | blocks | qubits | ops | detectors | accepted sets | bad |
|---|---|---|---|---|---|---|
| `unverified` | 1 | 17 | 53 | 0 | 171,105 | 111,401 |
| `X` (one `X` check) | 2 | 34 | 136 | 9 | 84,384 | 8,114 |
| `XZ` | 3 | 51 | 223 | 17 | 72,085 | 9,177 |
| `XXZZ` | 5 | 85 | 389 | 34 | 186,007 | 20,373 |
| `XZ_X` = `A, X, Z(X)` | 4 | 68 | 306 | 26 | 62,171 | 0 |
| `ZERO` | 9 | 153 | 737 | 70 | 247,999 | 0 |

`XZ_X` also has 0 bad sets for seeds 1–7 (60,615 to 63,197 accepted sets). The `Z` checker must
itself be `X`-checked: its `X` errors are copied onto the ancilla after the ancilla's `X` check
(`XXZZ` fails for that reason). With one verifier of each kind the pigeonhole bound of
`Post.inCosetBall_of_accept` (`k ≥ t` verifiers) does not apply; the design relies on the
coincidence condition of `Post.inCosetBall_of_accept_coincidence`, which this script tests
exhaustively for the given encoders. No Lean fragment of these designs exists.
