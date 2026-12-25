# Paper-Gap Notes

This directory records every place where FTQCLean's formal statement or proof is
not literally the statement or argument of the source it cites: a hypothesis the
source does not carry, a printed constant or sign that is wrong, a theorem proved
only in a special case, a source step that does not follow, or a different proof
route. Each deviation gets one standalone mathematical note. The note identifies
the source passage (paper, version, section, printed label or line range), states
the printed assertion and the formalized one in the source's notation, compares
their hypotheses and conclusions, and names the formal declarations only as
supporting data.

The rules are stated in [`policy.tex`](policy.tex); [`template.tex`](template.tex)
is a model note; [`command.tex`](command.tex) holds the shared commands. The notes
are compiled and indexed by the shared tool
[texra-blueprint](https://github.com/LionSR/texra-blueprint), configured in
[`texra-blueprint.toml`](../../texra-blueprint.toml) at the repository root, and
published at <https://sirui-lu.com/FTQCLean/paper-gaps/>.

## When a note is needed

A theorem is *formalized* only when its Lean signature has no hypothesis absent
from the cited statement. Adding a hypothesis, even a natural one, produces a
different theorem. Whenever the formal development departs from the source in
this way, or the printed statement is wrong, or the printed argument has a step
the formal proof cannot follow, write a note. In particular:

- the formal theorem keeps a hypothesis the source proves or assumes silently
  (a range of the noise rate, a normalization, a fault model narrower than the
  source's), or is proved only for a sub-case (CSS codes, non-adaptive circuits,
  one fault location, $t = 1$);
- a printed constant, sign, coefficient, exponent or count is wrong and the
  formal statement carries the corrected one;
- a printed claim fails on nondegenerate data and is formalized together with
  its counterexample;
- the formal proof replaces a step of the source by a different argument, or a
  step of the source proof is not justified and the formal development cannot
  yet supply it.

A degenerate reading is not a gap. When a definition read literally admits a
case its authors plainly do not intend (an unnormalized codeword, a zero-rate
code, an empty block), adopt the intended reading as the library's convention,
put it into the definition, and record it once in a short note of kind
`local-correction`. Do not build parallel definitions, counterexamples or side
hypotheses around the degenerate reading.

The design documents (`docs/references.md`) state the library's conventions;
a convention the cited source does not share is recorded here.

## Writing a note

FTQCLean notes are short self-contained LaTeX documents, usually one to four
pages. The established shape is:

1. A self-contained preamble (`\documentclass{article}`, `amsmath`, `amssymb`,
   `hyperref`, and a local `\leanid` definition), then `\input{command}` on the
   line directly before `\begin{document}`.
2. `\maketitle`, and on the next line the verdict marker
   `\gapnote{<kind>}{<status>}` (below).
3. Sections in the order the comparison needs, typically *The printed
   statement* (or *The source*), *The correct statement* or *The statement
   formalized*, then the deviation named in its heading (*Local fix: ...*,
   *Scope restriction: ...*, *Corrected (false-source): ...*), *Not formalized*
   and *Elimination* where something remains.
4. A `thebibliography` at the end giving each source with its authors, title,
   journal reference where one exists, and the pinned arXiv identifier and
   version, plus the location of the local mirror under `References/` when the
   note works from it.

Formal identifiers are written with `\leanid{...}` and module paths in
`\texttt{...}`; they support the mathematics and never replace it. Displays that
the prose discusses again are labelled `\label{eq:<note-slug>_<content>}` inside
`align` and referenced with `\eqref`; short unreferenced displays may use
`\[ ... \]`. Shared notation belongs in `command.tex`, which defines everything
with `\providecommand`, so a note's own preamble definitions stay authoritative.

A note is revised in place and kept as a coherent account of the present
understanding, not a log. A file name is permanent once another document cites
it; there are no version suffixes.

## Naming and the source registry

A note's file name is `<key>_<topic>.tex`. The key names the source the note
examines; the topic states the mathematical subject. The key is the authors'
initials (up to four authors) or the first author's surname (larger
collaborations and single authors), followed by the two-digit year of the
version the notes follow: the journal year when the notes follow the published
article (`abo08`, `dklp02`), otherwise the year of the arXiv identifier
(`yk22`, `zhou24`). Course notes and books keep an established short name
(`trivedi`). A note auditing the formal development itself, with no single
external source, takes the key `ftqclean`.

The registry of keys is `[paper_gaps.sources]` in `texra-blueprint.toml`;
`texra-blueprint paper-gaps check` rejects a note whose name does not start with
a registered key followed by `_` and a nonempty topic.

| Key | Source |
|---|---|
| `abo08` | Aharonov and Ben-Or, *Fault-tolerant quantum computation with constant error rate*, SIAM J. Comput. 38 (2008), arXiv:quant-ph/9906129 |
| `agp05` | Aliferis, Gottesman and Preskill, *Quantum accuracy threshold for concatenated distance-3 codes*, arXiv:quant-ph/0504218v3 |
| `be21` | Breuckmann and Eberhardt, *Quantum low-density parity-check codes*, PRX Quantum 2 (2021), arXiv:2103.06309v2 |
| `bh12` | Bravyi and Haah, *Magic state distillation with low overhead*, Phys. Rev. A 86 (2012), arXiv:1209.2426 |
| `bk05` | Bravyi and Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*, Phys. Rev. A 71 (2005), arXiv:quant-ph/0403025v2 |
| `bk13` | Bravyi and König, *Classification of topologically protected gates for local stabilizer codes*, Phys. Rev. Lett. 110 (2013), arXiv:1206.1609v1 |
| `bluvstein24` | Bluvstein et al., *Logical quantum processor based on reconfigurable atom arrays*, Nature 626 (2024), arXiv:2312.03982v1 |
| `cain24` | Cain et al., *Correlated decoding of logical algorithms with transversal gates*, arXiv:2403.03272v2 |
| `cain25` | Cain et al., *Fast correlated decoding of transversal logical algorithms*, arXiv:2505.13587v2 |
| `dklp02` | Dennis, Kitaev, Landahl and Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002), arXiv:quant-ph/0110143 |
| `dn17` | Delfosse and Nickerson, *Almost-linear time decoding algorithm for topological codes*, arXiv:1709.06218v3 |
| `fgl17` | Fawzi, Grospellier and Leverrier, *Efficient decoding of random errors for quantum expander codes*, arXiv:1711.08351v2 |
| `fgl18` | Fawzi, Grospellier and Leverrier, *Constant overhead quantum fault-tolerance with quantum expander codes*, arXiv:1808.03821 |
| `gsj24` | Gidney, Shutty and Jones, *Magic state cultivation*, arXiv:2409.17595 |
| `hfdv12` | Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*, New J. Phys. 14 (2012), arXiv:1111.4022 |
| `koh26` | Koh et al., *Entangling logical qubits without physical operations* (phantom codes), arXiv:2601.20927v1 |
| `litinski19` | Litinski, *A Game of Surface Codes*, Quantum 3 (2019), arXiv:1808.02892v3 |
| `menon25` | Menon et al., *Magic tricycles*, arXiv:2508.10714v2 |
| `np24` | Nguyen and Pattison, *Quantum fault tolerance with constant-space and logarithmic-time overheads*, arXiv:2411.03632v2 |
| `pattison24` | Pattison et al., *Fast quantum interconnects via constant-rate entanglement distillation*, arXiv:2408.15936 |
| `trivedi` | Trivedi, course notes NAT3045 and NAT7038 (2025–2026) |
| `xu24` | Xu et al., *Fast and parallelizable logical computation with homological product codes*, arXiv:2407.18490v1, with its companion arXiv:2308.08648v1 |
| `yk22` | Yamasaki and Koashi, *Time-efficient constant-space-overhead fault-tolerant quantum computation*, arXiv:2207.08826v3 |
| `zhou24` | Zhou et al., *Low-overhead transversal fault tolerance for universal quantum computation*, arXiv:2406.17653v2 |
| `gottesman` | Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft); reserved |
| `ftqclean` | internal audit of the formal development; reserved |

To add a source, register its key in `texra-blueprint.toml` in the same change
as its first note.

**Transition.** Notes written before the registry used author surnames or
subjects as prefixes (`dklp_`, `zhou_aft_`, `bravyi_haah_`, ...). They keep those
names until `tools/rename_gap_notes.py` is run; that script holds the explicit
old-to-new mapping, renames the files and rewrites every reference in the Lean
sources and the documents (`--dry-run` prints the changes first). Until then
`paper-gaps check` reports those names as unregistered.

## Verdict

Each note declares its classification and status with
`\gapnote{<kind>}{<status>}` on the line directly after `\maketitle`. The marker
is machine-read by the index and by `paper-gaps check`, which requires it.

| Kind | Meaning | Severity | Lean marker |
|---|---|---|---|
| `clarification` | the notation or reading of the source is made precise; nothing changes | low | none |
| `local-correction` | a typo, a sign, a constant, an off-by-one count or a degenerate-reading convention; the corrected statement is what the source's argument proves | medium | `**Local fix (...):**` |
| `scope-restriction` | the formal theorem is a special case of the source theorem, or keeps a hypothesis the source proves; correct as stated, narrower than the source | medium | `**Scope restriction (...):**` |
| `false-source` | a printed claim fails on nondegenerate data that satisfy its hypotheses; recorded with a counterexample and a corrected statement | high | `**Corrected (false-source, ...):**` |
| `unfaithful` | a formal proof relies on a hypothesis or intermediate result the source does not provide, and the result would be wrong or unproved without further work | high | `**Unfaithful:**` |
| `open-gap` | a step of the source argument is not justified and neither the source nor the formal development yet supplies it | high | the marker of the affected theorem |

| Status | Meaning |
|---|---|
| `open` | the deviation is live |
| `wip` | its elimination is actively underway; still live |
| `resolved` | the corrected or source-faithful statement is formalized, or the deviation is permanent and fully stated (a corrected false source) |
| `historical` | kept for reference; the formal development no longer depends on it |

Severity follows from the kind and is never stated separately. A resolved note
keeps its kind and changes only its status. When one note records several
deviations, the marker records the most severe one that is still live; when none
is live, the most severe resolved one. The sections of the note describe the
others, each under a heading naming its own classification.

Both spellings name the same thing: `local-correction` in a verdict marker is
a **Local fix** in prose and in Lean docstrings.

## Markers in the Lean sources

A declaration whose statement or proof carries a deviation names it in its
docstring, or once in the module docstring when it applies to the whole module,
and cites the note by its repository path:

```lean
/-- ... **Scope restriction (one fault location):** the theorem allows one
replacement with every other location ideal; the source's factory theorem
allows any fault set of bounded weight. Documented in
`docs/paper-gaps/abo08_weighted_coupling_cell.tex`. -/
```

- `**Scope restriction (<topic>):**` and `**Local fix (<topic>):**` for the
  medium-severity kinds;
- `**Corrected (false-source, <topic>):**` for a refuted printed claim replaced
  by a permanent corrected statement, naming the counterexample declaration;
- `**Unfaithful:**` with the load-bearing deviation, the note, and the
  elimination plan; the marker propagates to every theorem whose proof uses an
  unfaithful one, and is removed only when every dependency is faithful.

One marker per restriction and module suffices; a declaration repeats it only
when its own restriction differs from the module's. A blueprint, once FTQCLean
has one, marks a source-labelled entry `\leanok` only against a Lean statement
with the source's hypothesis set, and cites the notes with
`\cite{gap:<slug>}` from the bibliography the site generates.

## Tooling

```bash
# Install the pinned tool (TeX and latexmk are needed only for `build`).
pip install 'git+https://github.com/LionSR/texra-blueprint@v0.3.8'

# Every reference resolves, every note is named <key>_<topic> with a
# registered key, and every note carries a valid verdict marker.
texra-blueprint paper-gaps check

# Compile the notes and this policy to PDF with latexmk (in this directory).
texra-blueprint --root . paper-gaps build

# Write the index page, copy the PDFs and generate paper-gaps.bib.
texra-blueprint --root . paper-gaps site _site/paper-gaps
```

`paper-gaps build` leaves the PDFs next to the sources; they are build output
and are not committed. The workflow `.github/workflows/site.yml` runs the three
commands on every push to `main` that touches the notes or the site and
publishes the result with the homepage.
