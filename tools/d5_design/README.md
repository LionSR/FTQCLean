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
| `lead_table.py` | Builds the coset-leader table `leadTbl` of `FTQCLean/FT/Tower/D5/Code.lean`. |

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
```

The other entries of `NEG` (`unverified`, `XXZZ`, `ZZXX`, `X2Z2pre1`, `X3Z3pre1`) reproduce
the remaining negative counts in `docs/coverage/agp.md`. Counts vary with the seed of the
random encoders, and the doc gives ranges over seeds.
