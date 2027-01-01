# Open questions in early fault-tolerance papers, second wave

Date: 2026-12-25. Paper only. This follows `old_ftqc_open_questions.md`, which covered:
- Aharonov–Ben-Or and ABIN;
- Kitaev 1997 (quant-ph/9707021);
- Knill–Laflamme–Zurek;
- Preskill;
- Gottesman's thesis;
- Aliferis–Gottesman–Preskill 2005 (quant-ph/0504218);
- Aliferis–Preskill;
- Terhal–Burkard;
- Aharonov–Kitaev–Preskill;
- Knill (quant-ph/0410199).

## Method

Each paper's arXiv PDF was converted to text (pdftotext) and searched for: open, question,
conjecture, unknown, remains, "would be interesting", "not known", "we do not know", unclear and
problem. Each hit was read in context.

Three research agents did the extraction; I spot-checked the quotes that matter, namely Steane's
conjecture against the PDF text. Status searches are short and not exhaustive.

"Q:" marks a verbatim quote. arXiv numbers were verified on the abstract pages unless marked.

## Papers with no stated open question

- **Aharonov–Kitaev–Nisan**, quant-ph/9806029: only motivational sentences.
- **Zalka**, quant-ph/9612028: "it is expected that more space and time efficient methods exist
  than concatenation" (§10).
- **Steane**, quant-ph/9611027 and quant-ph/9708021: future-work remarks only.
- **Gottesman**, quant-ph/9702029: "more efficient protocols for specific codes are desirable"
  (§IX).
- **Kitaev 1997** (Russian Math. Surveys) and Kitaev–Shen–Vyalyi: not on arXiv, not read.

## Ranked list

Ranked by: (precise statement) × (still open, or newly settled here) × (tractable for us).

### 1. Steane's BCH conjecture — **proved here** (elementary; Lean-ready)

**Q** (Steane, *Efficient fault-tolerant quantum computing*, quant-ph/9809054, §4): "It can be
shown that the dual of double- and triple-error correcting BCH codes of length 2^m − 1 is doubly
even when m > 3 [31], and I conjecture that the dual of a BCH code of length 2^m −1 is doubly even
whenever the code contains its dual. I have checked that this conjecture is satisfied for
n ≤ 127 by examining the parity check matrices."

Steane uses it at once: "by conjecture", `[[255,143,15]]` gets the transversal gates of his
Lemma 4. Doubly even duals give transversal `S`-type gates on the CSS code.

**Status.** No proof or refutation was found in a short search. It follows from McEliece's
divisibility theorem for cyclic codes (1972), with which nobody seems to have connected it. Here
is a five-line direct proof of a stronger statement.

**Proposition.** Let `n` be odd and `x ∈ F₂ⁿ`. Suppose `x` is orthogonal to each of its
non-trivial cyclic shifts. Then `wt(x) ≡ 0` or `1 (mod 4)`; in particular `wt(x) ≡ 0 (mod 4)` if
`wt(x)` is even. Hence every binary self-orthogonal cyclic code of odd length is doubly even. So
if a cyclic code `C` of odd length (BCH or not) contains `C^⊥`, then `C^⊥` is doubly even.

*Proof.*
- Let `c_k = #{i : x_i = x_{i+k} = 1}` (indices mod `n`). Counting pairs gives
  `Σ_{k ∈ Z_n} c_k = wt(x)²`, and `c_0 = wt(x)`.
- For `k ≠ 0`, `c_k ≡ ⟨x, σ^k x⟩ ≡ 0 (mod 2)` by hypothesis. Also `c_k = c_{−k}`, and since
  `n` is odd, `k ≠ −k` for `k ≠ 0`. So `Σ_{k ≠ 0} c_k = 2 Σ_{pairs} c_k ≡ 0 (mod 4)`.
- Hence `wt² ≡ wt (mod 4)`, i.e. `wt (wt − 1) ≡ 0 (mod 4)`. Since one of `wt` and `wt − 1` is
  odd, `wt ≡ 0` or `1 (mod 4)`. In a self-orthogonal code `wt(x) = ⟨x, x⟩ ≡ 0 (mod 2)`, so
  `wt ≡ 0 (mod 4)`. ∎

**Checks.**
- An exhaustive computer search over all binary self-orthogonal cyclic codes of odd length
  `n ≤ 27` (dimension ≤ 16) found no counterexample (script `/tmp`, not committed). This is
  consistent with the proof.
- McEliece's theorem gives the same conclusion. With `Z` the zeros of `C` and `0 ∉ Z`,
  `C^⊥ ⊆ C` holds iff `Z ∩ (−Z) = ∅`. That is exactly the condition that no one or two nonzeros
  of `C^⊥` multiply to 1. So the weights of `C^⊥` are divisible by `2^{3−1} = 4`.

**Library.** The library already has:
- cyclic codes (`FTQCLean/Classical/Cyclic/`);
- the dual-containment criterion `CyclicCode.dual_le_of_roots` (`Cyclic/Quantum.lean`), with
  narrow-sense BCH generators;
- doubly-even and CSS infrastructure (`Stabilizer/CSS.lean`);
- McEliece's theorem for Reed–Muller codes only (`Classical/ReedMuller/McEliece.lean`).

**Tractability.** Very high. The Proposition is about 100–200 lines. A corollary in the
library's `CyclicCode` language would be: for odd `n`, a dual-containing binary cyclic code has a
doubly-even dual, hence transversal `S` on its CSS code via existing lemmas, if they apply. The
result is also probably folklore; I did not find it stated.

### 2. The `T`-direction distillation threshold (Bravyi–Kitaev 2004; Reichardt 2005, 2006) — open

**Q** (Bravyi–Kitaev, quant-ph/0403025, §VII): "The most exciting open problem is to understand
the computational power of the model in the region of parameters
1 < |ρx|+|ρy|+|ρz| ≤ 3/√7 … One possibility is that a transition from classical to universal
quantum behavior occurs on the octahedron boundary, |ρx|+|ρy|+|ρz| = 1."

Also §I: "is it true that UQC can be efficiently simulated whenever ρ lies in the exterior of the
octahedron O?"

**Q** (Reichardt, quant-ph/0411036, abstract): "It remains open whether there is also a tight
separation in the so-called T direction."

**Q** (Reichardt, quant-ph/0608085, §1): "the question of fully characterizing those single-qubit
states ρ for which U(ρ) holds remains open."

**Status.** Open for one qubit.
- `H` direction: tight (Reichardt, quant-ph/0411036).
- Bound states for every fixed number of copies: Campbell–Browne, arXiv:0908.0836 (the agent
  corrected our earlier citation 0908.0838, which is the companion paper on protocol
  structure).
- Searches over codes without success: Rall arXiv:1702.06990; Kalra–Prakash arXiv:2501.10163;
  quadratic-residue codes arXiv:2603.18560.
- Bound magic exists for `n ≥ 3` qubits (Kitzinger–Eisert–Kunjwal, arXiv:2611.34872). Their
  criterion reduces to the stabilizer polytope for one and two qubits, and they write "the
  question whether bound magic exists in single- and two-qubit systems remains open."

**Library.**
- `FTQCLean/Quantum/RepetitionMagic.lean`: repetition codes do not distil below `√3(√2 − 1)`.
- `FTQCLean/Quantum/BoundMagic*`: KEK's multi-qubit result and the qudit analogue.
- `docs/research/limits/bk_tdirection.md`: numerics, nothing found below `√(3/7)`.

**Tractability.** Low for the full question; it is the most important item here. A new angle
would have to be either a single-qubit monotone strictly finer than the octahedron, or a
protocol reaching the face. Neither is in sight.

### 3. Two-qubit bound states and noisy non-Clifford gates (Reichardt 2006) — open

**Q** (quant-ph/0608085, §8): "Are there two-qubit nonstabilizer states that cannot be distilled
to a single-qubit nonstabilizer state?"

**Q** (§7.2, item 1): "Does E together with stabilizer operations suffice for achieving
universality?" Here `E` is a depolarized single-qubit unitary that is not a mixture of Cliffords.
Reichardt reduces it to `U((1⊗E)(|Ψ⟩⟨Ψ|))`, a two-qubit Choi state.

**Status.**
- Reichardt's Theorem 5 handles only one copy (two-to-one-qubit reductions).
- KEK (2611.34872) say two qubits remain open.
- Item 1 is a special case of the two-qubit question.

**Tractability.** Low to medium. One possible angle is a *negative* result for the Choi states of
item 1: show that some depolarized non-Clifford `E` has a Choi state that lies in KEK's set `B₂`.
But KEK's criterion reduces to the stabilizer polytope on two qubits, so it cannot certify two-qubit bound magic; a new monotone would be needed.
Not recommended.

### 4. Structure of the Clifford hierarchy (Gottesman–Chuang 1999) — largely settled

**Q** (quant-ph/9908010, §III): "While the precise set of gates which form C_k is still under
investigation, it is known that every C_k contains interesting gates, such as the π/2^k
rotations…"

**Status.**
- Zeng–Chen–Chuang (0712.2084) conjectured semi-Cliffordness.
- Beigi–Shor (0810.5108) proved it for `C_3`.
- The general conjecture was refuted: arXiv:2609.11903, recorded in
  `docs/research/limits/conjectures.md` #5. The library has `Clifford/SemiClifford/Refutation.lean`.
- Remaining sub-conjectures (`n = 4`, two-qubit levels 4–5) are listed in `conjectures.md`
  #16–17.

**Nothing new to add.**

### 5. Postselected versus standard thresholds (Knill 2004; AGP 2007) — informal, open

**Q** (Knill, quant-ph/0404104, §XV): "Is it true that if postselected quantum computation is
scalable for an error model, then so is standard quantum computation? … scalability of CSS gates
seems to imply that universal quantum computation is scalable. Is this always the case?"

**Q** (Knill, quant-ph/0410199): "Are thresholds for postselected computing strictly higher than
thresholds for scalable standard quantum computing?"

**Q** (AGP, quant-ph/0703264, §14): "it would be interesting to perform a rigorous analysis … of
the reliability of postselected quantum computation in the presence of (sufficiently local)
coherent noise."

**Status.**
- Rigorous postselected thresholds: 1.04×10⁻³ (AGP), and 0.67×10⁻³ adversarial / 1.25×10⁻³
  depolarizing (Aliferis–Preskill, arXiv:0809.5063, which settles AGP §13's Fibonacci
  question).
- Knill's percent-level estimates remain unproven.
- The "strictly higher" and "postselected ⇒ standard" questions have no formal statement: the
  error model class and "scalable" are undefined.
- Already listed as item 3 of `old_ftqc_open_questions.md`; the library has
  `knill_postselection.md` and `coherent_postselection.md`.

**Tractability.** Low as stated. It needs a definition first.

### 6. Informal questions (recorded, not ranked)

- **Shor**, quant-ph/9605011, §7:
  - how much time and space are needed, and how much noise can be tolerated (answered by the
    threshold theorems; constant space: Gottesman, 1310.2984);
  - "better binary self-dual error correcting codes which are also efficiently decodable";
  - fault-tolerant arbitrary-angle ancillas (magic states and synthesis).
- **Steane**, quant-ph/0207119, §I.A: whether noise correlated with the recovery dynamics
  "defeats fault-tolerant QEC". Addressed by the non-Markovian threshold line: Terhal–Burkard,
  AKP, Ng–Preskill; in the library, the bath modules.
- **Bravyi–Kitaev**, §I:
  - "What universality classes of anyons allow one to implement all Clifford group gates (but do
    not allow one to simulate UQC)";
  - §VII: "it may well be the case that the 5-qubit code is the best GF(4)-linear code as far as
    the distillation is concerned". Not precise; partly probed by Rall's searches.
- **Reichardt**, quant-ph/0509203: "a major open problem remains to prove the existence of a
  threshold for a distance-two code". **Resolved** by AGP quant-ph/0703264 and by Reichardt's
  thesis quant-ph/0612004.
- **Knill**, quant-ph/0402171, §XI: efficiency of state preparation; qutrit error-detecting
  codes "worth investigating".

## Proposal

1. **Formalize item 1** in `FTQCLean/Classical/Cyclic/`. About 1–2 sessions.
   - `CyclicCode`: for odd `n`, a binary word orthogonal to its non-trivial cyclic shifts has
     weight `≡ 0, 1 (mod 4)`.
   - Hence a self-orthogonal binary cyclic code of odd length is doubly even, and Steane's
     conjecture follows: for a dual-containing cyclic code of length `2^m − 1`, the dual is doubly
     even.
   - A paper-gap note in `docs/paper-gaps/` would record that Steane's "conjecture" holds, and
     that his `[[255,143,15]]` claim is therefore justified.
   - This is a complete answer to a stated conjecture, with a short proof that the library can
     state exactly.
2. **Keep item 2 as the flagship open question**, but do not start new work without a new idea.
   The only cheap, honest extension in reach is a Lean version of the "one-copy" obstructions,
   such as extending `RepetitionMagic` to all `[[n, 1]]` codes with small `n`. Campbell–Browne
   already show that obstructions for every fixed `n` exist, so this would add little.

Nothing else on the list is both precise and open in a form we can attack.
