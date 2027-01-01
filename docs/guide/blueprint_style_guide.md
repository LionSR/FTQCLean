# Blueprint style guide

FTQCLean has no blueprint yet. This file records the conventions it will follow; the shared
conventions of the sibling libraries (TNLean, QICLean `docs/guide/blueprint_style_guide.md`) apply
unless stated otherwise here.

## Circuit diagrams: quantikz

Circuits are drawn, not described. Every blueprint statement about a circuit, a gadget or a
circuit identity carries a `quantikz` diagram next to its statement:

- gadgets: error correction (Shor, Steane, Knill), cat-state and ancilla preparation and
  verification, transversal gates, measurement gadgets, magic-state injection and distillation;
- rectangles and extended rectangles, with the leading and trailing error corrections drawn as
  boxes on each block and the extended rectangle marked by a `\gategroup`;
- circuit identities (commutation of Paulis through Cliffords, gate teleportation, the
  decompositions of the universality chapter), as an equation between two `quantikz` pictures;
- syndrome-extraction schedules of the toric, planar and rotated codes: the order of the
  `CNOT`s on one plaquette and one vertex.

Conventions:

- one `quantikz` environment per diagram, inside a `figure` or a displayed equation; time runs
  left to right; encoded blocks are bundled wires (`\qwbundle{n}`), classical wires are double
  (`\cw` or `\setwiretype{c}`);
- label the wires on the left with the state or register (`\lstick`), measurement outcomes on
  the right (`\rstick`); fault locations discussed in the text are marked in the picture;
- a diagram shows the object of the formal statement itself: the gates, their order and their
  supports agree with the Lean definition it sits next to. A simplified picture is labelled as
  a schematic in its caption;
- lattice pictures (toric and surface codes, hypergraph products, Tanner graphs) use plain
  tikz; `quantikz` is for circuits.

The preamble loads `\usepackage{tikz}` and `\usetikzlibrary{quantikz2}`. The web build renders
the diagrams through the plasTeX TikZ pipeline, so each `quantikz` environment must compile on
its own with that preamble.
