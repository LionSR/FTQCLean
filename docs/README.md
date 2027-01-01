# Documents

One line for each file and directory under `docs/`. [README.md](../README.md) says how the source is organized.

## Reference
- [architecture.md](architecture.md): how the library is laid out and the design decisions still in force (Chinese).
- [definitions.md](definitions.md): core definitions and the files that hold them (Chinese).
- [references.md](references.md): primary literature, conventions and the source of each definition (Chinese).
- [roadmap.md](roadmap.md): state of the original targets and what comes next (Chinese).
- [strengthenings.md](strengthenings.md): theorems that prove more than the cited statement.
- [assumptions.md](assumptions.md): theorems that take an unproved fact as a hypothesis.
- [open-gaps.md](open-gaps.md): open paper gaps, written by `tools/gaps.py --write`.

## Directories
- [coverage/](coverage/): ledgers that compare sources with the library, item by item.
- [paper-gaps/](paper-gaps/): notes on places where a source is wrong or unclear; their status feeds `open-gaps.md`.
- [guide/](guide/): how to write code for the library (listed below).
- [new-results/](new-results/README.md): notes on results that go beyond the sources.
- [research/](research/): working notes, proof drafts, referee reports and check scripts.
- [eczoo/](eczoo/): links between the library and the Error Correction Zoo.
- [tex/](tex/README.md): TeX macros for the figures of surface-code circuits.
- [audits/](audits/): dated reviews; they describe the library as it was then.

## Guides
- [guide/shared_definitions.md](guide/shared_definitions.md): the definitions that all developments share.
- [guide/tower_layers.md](guide/tower_layers.md): the layers of the threshold tower.
- [guide/ancilla-factory.md](guide/ancilla-factory.md): an ancilla factory for the constant-overhead theorem.
- [guide/blueprint_style_guide.md](guide/blueprint_style_guide.md): conventions for a future blueprint.

## Ledgers
- [coverage/agp.md](coverage/agp.md): Aliferis, Gottesman and Preskill, threshold for distance-3 codes.
- [coverage/agp_threshold.md](coverage/agp_threshold.md): the threshold theorem for concatenated codes.
- [coverage/binomial_codes.md](coverage/binomial_codes.md): binomial codes of Michael et al..
- [coverage/breuckmann_eberhardt.md](coverage/breuckmann_eberhardt.md): Breuckmann and Eberhardt, quantum LDPC codes.
- [coverage/cgs_multiparty.md](coverage/cgs_multiparty.md): Crépeau, Gottesman and Smith, multiparty computation.
- [coverage/constant_overhead.md](coverage/constant_overhead.md): fault tolerance with constant space overhead.
- [coverage/dklp.md](coverage/dklp.md): Dennis, Kitaev, Landahl and Preskill, topological quantum memory.
- [coverage/erasure_unionfind.md](coverage/erasure_unionfind.md): peeling and union-find decoders.
- [coverage/fidelity_audit.md](coverage/fidelity_audit.md): Lean statements checked against the sources they cite.
- [coverage/fowler_matching_threshold.md](coverage/fowler_matching_threshold.md): Fowler's threshold proof for matching.
- [coverage/gkp_codes.md](coverage/gkp_codes.md): GKP codes.
- [coverage/gottesman.md](coverage/gottesman.md): Gottesman's book on error correction and fault tolerance.
- [coverage/hgp_constant_overhead.md](coverage/hgp_constant_overhead.md): constant overhead from hypergraph-product codes.
- [coverage/lukin.md](coverage/lukin.md): transversal fault tolerance papers of the Lukin group.
- [coverage/magic_surgery.md](coverage/magic_surgery.md): transversal gates, magic states and lattice surgery.
- [coverage/quantum_expander_codes.md](coverage/quantum_expander_codes.md): quantum expander code papers.
- [coverage/trivedi.md](coverage/trivedi.md): Trivedi's course notes.

## Research notes
- [research/results_by_importance.md](research/results_by_importance.md): new results of the December 2026 research, ordered by importance.
- [research/baths/](research/baths/): noise from baths and environments, random frames and biased noise.
- [research/coherent-noise/](research/coherent-noise/): coherent noise.
- [research/lake/](research/lake/): local decoders and cellular automata.
- [research/limits/](research/limits/): limits and no-go results.
- [research/noisy-gates/](research/noisy-gates/): noisy gates and worst-case noise.
- [research/postselection/](research/postselection/): postselection and magic-state cultivation.
- [research/qldpc/](research/qldpc/): quantum LDPC codes.
- [research/quantum-hamming/](research/quantum-hamming/): the quantum Hamming bound.
- [research/rains/](research/rains/): Rains's distance bounds and shadow bounds.
- [research/rydberg/](research/rydberg/): Rydberg atom arrays.
- [research/selfdual/](research/selfdual/): self-dual codes.
- [research/surface-memory/](research/surface-memory/): surface-code memory.
- [research/surveys/](research/surveys/): surveys of open problems.
- [research/scripts/](research/scripts/): numerical and check scripts used by the notes.

## Audits
- [audits/audit_vacuity_2026-12-25.md](audits/audit_vacuity_2026-12-25.md): vacuity and faithfulness of five theorems.
- [audits/long-proofs.md](audits/long-proofs.md): long proofs that were read and left as they are.
- [audits/shared_core_audit.md](audits/shared_core_audit.md): snapshot of 2026-12-23 on merging the shared core.
