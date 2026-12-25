# Figures of surface-code circuits

`ftqc-circuits.sty` draws the circuits, the patch and the matching graph used in the notes of `docs/`.
It needs TikZ and the TikZ library `quantikz2` (package `quantikz`). The comment above each macro in
the file lists all its options.

## Loading the package

In a note in `docs/paper-gaps/`, or in any other directory next to `docs/tex/`:

```latex
\makeatletter
\def\input@path{{../tex/}}
\makeatother
\usepackage{ftqc-circuits}
```

LaTeX then warns that it was asked for `../tex/ftqc-circuits`. This is harmless.

Without the change of `\input@path`, set the search path when you compile. The colon at the end keeps
the standard path. From the root of the repository:

```bash
TEXINPUTS=docs/tex: pdflatex -output-directory /tmp docs/paper-gaps/dn17_cluster_diameter.tex
```

The package loads `quantikz2`, which defines `\ket` and `\bra`. Do not define them again.

## Check circuits

One round of the measurement of a `Z`-check or an `X`-check with the data qubits N, W, E, S:

```latex
\ZCheckCircuit
\XCheckCircuit[waits]                         % boxes I for the waiting steps
\XCheckCircuit[six step, order={N,E,W,S}]     % no Hadamard gates, another order
% an X-check at the west side: no data qubit W, the ancilla waits in step 3
\XCheckCircuit[data={N,E,S}, order={N,-,E,S}, labels={{$h(0,Y)$},{$v(0,Y)$},{$h(0,Y{+}1)$}}]
```

## The patch

`\SurfacePatch{m}` is the planar unrotated surface code of distance `m + 1`, for `m ≥ 1`:

```latex
\SurfacePatch[data={h-1-1}, checks={x-1-0,z-3-2}, lines={1-1/2-1}, coordinates, boundaries]{3}
\SurfacePatch[logical Z, letters=false, unit=4mm]{4}
```

The data qubits are `h-X-Y` and `v-i-Y`, the checks are `z-X-Y` and `x-X-Y`. The coordinates are those
of `FTQCLean/FT/FowlerCircuit/Circuit.lean`.

## The matching graph

One cell, with a line for each direction `(t, X, Y)`:

```latex
\MatchingCell                                              % the six directions of the circuit
% two directions with labels; a label with a comma or a slash needs braces
\MatchingCell[lines={{0,1,0}/{$24p/5$}, {1,-1,1}/{$8p/15$}}]
```
