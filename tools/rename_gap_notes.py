#!/usr/bin/env python3
"""Rename the paper-gap notes to the <key>_<topic>.tex scheme and rewrite references.

Usage:
    python3 tools/rename_gap_notes.py --dry-run   # print what would change, change nothing
    python3 tools/rename_gap_notes.py             # rename the notes and rewrite references
    python3 tools/rename_gap_notes.py --git       # the same, renaming with `git mv`

Every note in docs/paper-gaps/ is named <key>_<topic>.tex, where <key> is registered in
[paper_gaps.sources] of texra-blueprint.toml (see docs/paper-gaps/README.md, "Naming").
The notes written before the registry used author surnames or subjects as prefixes; RENAMES
below maps each of them to its registered name. Notes already named by a registered key
(abo08_*, trivedi_*) are not listed.

For each pair the script
  * renames docs/paper-gaps/<old>.tex to docs/paper-gaps/<new>.tex (and a stray <old>.pdf);
  * rewrites every occurrence of <old> as a whole token (not preceded or followed by a letter,
    digit or underscore), and of its TeX-escaped spelling with `\\_`, in the text files under
    REWRITE_ROOTS: Lean docstrings and comments, the design documents and coverage ledgers,
    the notes themselves, tests, tools and the site sources.

A reference split across two lines (a path broken inside a docstring) is not found; the
script lists the remaining references to notes that do not exist after the rename, which is
where such a split reference would show up. Run `texra-blueprint paper-gaps check` afterwards.
The script is idempotent: a second run finds nothing to rename and nothing to rewrite.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GAPS = ROOT / "docs" / "paper-gaps"
REWRITE_ROOTS = ["FTQCLean", "docs", "tests", "tools", "skeleton", "home_page", "README.md",
                 ".github"]
TEXT_SUFFIXES = {".lean", ".md", ".tex", ".bib", ".yml", ".yaml", ".toml", ".py", ".sh",
                 ".txt", ".json", ".html", ".tsv"}
SELF = Path(__file__).resolve()

# old stem -> new stem
RENAMES: dict[str, str] = {
    # Aharonov--Ben-Or, SIAM J. Comput. 38 (2008): the note follows the journal article.
    "abo13_global_fault_record_reduction": "abo08_global_fault_record_reduction",
    # Aharonov--Ben-Or, SIAM J. Comput. 38 (2008): notes on the journal article whose prefixes
    # carry a section or sequence number in place of the year.
    "abo_active_forward_fourier": "abo08_active_forward_fourier",
    "abo_active_fourier": "abo08_active_fourier",
    "abo7_native_recovery_ledger": "abo08_native_recovery_ledger",
    "abo7_occurrence_mask_probability": "abo08_occurrence_mask_probability",
    "abo7_owned_recovery_output": "abo08_owned_recovery_output",
    "abo7_owned_recovery_reduction": "abo08_owned_recovery_reduction",
    "abo7_paired_draw_budget": "abo08_paired_draw_budget",
    "abo7_paired_noisy_handoff": "abo08_paired_noisy_handoff",
    "abo7_paired_occurrence_bound": "abo08_paired_occurrence_bound",
    "abo7_paired_output": "abo08_paired_output",
    "abo7_paired_owned_clock": "abo08_paired_owned_clock",
    "abo7_paired_recovery_boundary": "abo08_paired_recovery_boundary",
    "abo7_paired_sum_instrument": "abo08_paired_sum_instrument",
    "abo7_paired_terminal_recovery": "abo08_paired_terminal_recovery",
    "abo7_physical_outcome_normalization": "abo08_physical_outcome_normalization",
    "abo7_recovery_output_error": "abo08_recovery_output_error",
    "abo7_shared_paired_handoff": "abo08_shared_paired_handoff",
    "abo7_stochastic_pattern_mass": "abo08_stochastic_pattern_mass",
    "abo7_two_block_sum_boundary": "abo08_two_block_sum_boundary",
    "abo7_weighted_good_recovery": "abo08_weighted_good_recovery",
    "abo13_witness_overlap": "abo08_witness_overlap",
    "abo15_complementary_allocations": "abo08_complementary_allocations",
    "abo16_complementary_held_waits": "abo08_complementary_held_waits",
    "abo17_recorded_factory_instrument": "abo08_recorded_factory_instrument",
    "abo18_native_terminal_normalization": "abo08_native_terminal_normalization",
    "abo19_native_decoded_effect": "abo08_native_decoded_effect",
    "abo20_active_selection_effect": "abo08_active_selection_effect",
    "abo21_scratch_initializer_effect": "abo08_scratch_initializer_effect",
    "abo22_private_workspace_initializer": "abo08_private_workspace_initializer",
    "abo23_copy_initializer_effect": "abo08_copy_initializer_effect",
    "abo24_preliminary_initializers": "abo08_preliminary_initializers",
    "abo25_resource_initializers": "abo08_resource_initializers",
    "abo26_coherent_marked_transport": "abo08_coherent_marked_transport",
    "abo26_compiled_initializer_correction": "abo08_compiled_initializer_correction",
    "abo26_initializer_handoff": "abo08_initializer_handoff",
    "abo26_marked_factory_target": "abo08_marked_factory_target",
    "abo27_exact_marked_target": "abo08_exact_marked_target",
    "abo28_multicopy_coherence": "abo08_multicopy_coherence",
    "abo29_native_target_pair": "abo08_native_target_pair",
    "abo30_radius_and_reserve": "abo08_radius_and_reserve",
    "abo31_native_pair_budget": "abo08_native_pair_budget",
    "abo32_recorded_continuation": "abo08_recorded_continuation",
    "abo33_terminal_data_budget": "abo08_terminal_data_budget",
    "abo34_internal_tail_wait": "abo08_internal_tail_wait",
    "abo35_recorded_rectangle_reduction": "abo08_recorded_rectangle_reduction",
    "abo36_factory_pair_selector": "abo08_factory_pair_selector",
    "abo37_stored_control": "abo08_stored_control",
    "abo38_final_extraction_sum_guard": "abo08_final_extraction_sum_guard",
    "abo39_phase_sum_complete_instrument": "abo08_phase_sum_complete_instrument",
    "abo40_dit_sum_complete_instrument": "abo08_dit_sum_complete_instrument",
    "abo41_compiled_final_dit": "abo08_compiled_final_dit",
    "abo42_total_syndrome_reset": "abo08_total_syndrome_reset",
    "abo43_joint_syndrome_frame": "abo08_joint_syndrome_frame",
    "abo44_fourier_syndrome_frame": "abo08_fourier_syndrome_frame",
    "abo45_clean_raw_syndrome_instrument": "abo08_clean_raw_syndrome_instrument",
    "abo46_clean_native_report_trace": "abo08_clean_native_report_trace",
    "abo46_clean_native_reserve": "abo08_clean_native_reserve",
    "abo410_clean_ket_recovery": "abo08_clean_ket_recovery",
    "abo410_clean_recovery_isometry": "abo08_clean_recovery_isometry",
    "abo410_coherent_record_fiber": "abo08_coherent_record_fiber",
    "abo410_coherent_two_half_records": "abo08_coherent_two_half_records",
    "abo410_extraction_record_coefficients": "abo08_extraction_record_coefficients",
    "abo412_clean_logical_preservation": "abo08_clean_logical_preservation",
    "abo412_clean_phase_range": "abo08_clean_phase_range",
    "abo412_clean_weyl_preservation": "abo08_clean_weyl_preservation",
    "abo412_shifted_extraction_banks": "abo08_shifted_extraction_banks",
    # Aliferis--Gottesman--Preskill, quant-ph/0504218.
    "agp_postselected_preparation": "agp05_postselected_preparation",
    # Nguyen--Pattison, arXiv:2411.03632.
    "nguyen_pattison_concat_threshold": "np24_concat_threshold",
    # Pattison et al., arXiv:2408.15936.
    "bell_distillation_scope": "pattison24_bell_distillation_scope",
    # Bravyi--Kitaev, Phys. Rev. A 71 (2005).
    "bk_thresholds_assembly": "bk05_thresholds_assembly",
    "bravyi_kitaev_t_gadget_phase": "bk05_t_gadget_phase",
    "bravyi_kitaev_simultaneous_clifford": "bk05_simultaneous_clifford",
    # Bluvstein et al., Nature 626 (2024).
    "bluvstein_ccz_coefficient": "bluvstein24_ccz_coefficient",
    "bluvstein_iqp_scope": "bluvstein24_iqp_scope",
    # Bravyi--Haah, Phys. Rev. A 86 (2012).
    "bravyi_haah_cost_lower_bound": "bh12_cost_lower_bound",
    "bravyi_haah_subroutine_noise": "bh12_subroutine_noise",
    # Bravyi--Koenig, Phys. Rev. Lett. 110 (2013).
    "bravyi_koenig_hierarchy_count": "bk13_hierarchy_count",
    "bravyi_koenig_topological_gates": "bk13_topological_gates",
    # Breuckmann--Eberhardt, PRX Quantum 2 (2021).
    "breuckmann_eberhardt_errata": "be21_errata",
    # Cain et al., arXiv:2403.03272.
    "cain_mle_constraint_sign": "cain24_mle_constraint_sign",
    # Dennis--Kitaev--Landahl--Preskill, J. Math. Phys. 43 (2002).
    "dklp_hashing_rate": "dklp02_hashing_rate",
    "dklp_hook_mechanisms": "dklp02_hook_mechanisms",
    "dklp_matching_time": "dklp02_matching_time",
    "dklp_path_counting": "dklp02_path_counting",
    "dklp_polygon_witness": "dklp02_polygon_witness",
    "dklp_surgery_seams": "dklp02_surgery_seams",
    "dklp_time_boundary": "dklp02_time_boundary",
    "dklp_window_recovery": "dklp02_window_recovery",
    # Delfosse--Nickerson, arXiv:1709.06218.
    "dn_cluster_diameter": "dn17_cluster_diameter",
    # Gidney--Shutty--Jones, arXiv:2409.17595.
    "gsj_transversal_hxy": "gsj24_transversal_hxy",
    # Horsman--Fowler--Devitt--Van Meter, New J. Phys. 14 (2012).
    "horsman_merge_logical_level": "hfdv12_merge_logical_level",
    # Litinski, Quantum 3 (2019).
    "litinski_multicontrolled_count": "litinski19_multicontrolled_count",
    "litinski_multicorner_patch": "litinski19_multicorner_patch",
    "litinski_twenty_to_four_output_error": "litinski19_twenty_to_four_output_error",
    # Koh et al., arXiv:2601.20927.
    "phantom_codes_scope": "koh26_phantom_codes_scope",
    # Menon et al., arXiv:2508.10714.
    "tricycle_codes_scope": "menon25_tricycle_codes_scope",
    # Xu et al., arXiv:2407.18490.
    "xu_hgp_clifford_generation": "xu24_hgp_clifford_generation",
    "xu_hgp_homomorphic_gadgets": "xu24_hgp_homomorphic_gadgets",
    # Yamasaki--Koashi, arXiv:2207.08826.
    "yamasaki_koashi_general_overhead": "yk22_general_overhead",
    "yamasaki_koashi_general_rate": "yk22_general_rate",
    "yamasaki_koashi_general_threshold": "yk22_general_threshold",
    "yamasaki_koashi_registers": "yk22_registers",
    "yamasaki_koashi_windowed_noise": "yk22_windowed_noise",
    # Zhou et al., arXiv:2406.17653.
    "zhou_aft_adaptivity": "zhou24_aft_adaptivity",
    "zhou_aft_boundary_cluster": "zhou24_aft_boundary_cluster",
    "zhou_aft_frame_model": "zhou24_aft_frame_model",
    # Notes added on main before the merge with the source-key registry.
    "abo7_coherent_readout_support": "abo08_coherent_readout_support",
    "abo7_logical_choi_certificate": "abo08_logical_choi_certificate",
    "abo7_native_pipeline_readout": "abo08_native_pipeline_readout",
    "abo7_native_terminal_readout": "abo08_native_terminal_readout",
    "abo7_noisy_successor_terminal": "abo08_noisy_successor_terminal",
    "abo7_owned_pipeline_output": "abo08_owned_pipeline_output",
    "abo7_owned_recovery_chain_readout": "abo08_owned_recovery_chain_readout",
    "abo7_paired_decoder_movement": "abo08_paired_decoder_movement",
    "abo7_paired_faulty_readout": "abo08_paired_faulty_readout",
    "abo7_paired_physical_choi": "abo08_paired_physical_choi",
    "abo7_paired_readout_instrument": "abo08_paired_readout_instrument",
    "abo7_recursive_polynomial_readout": "abo08_recursive_polynomial_readout",
    "abo7_shared_readout_occurrences": "abo08_shared_readout_occurrences",
    "abo7_unconditional_readout_cq": "abo08_unconditional_readout_cq",
    "agp_cnot_exrec_order": "agp05_cnot_exrec_order",
    "dhlv_decoder_robust": "dhlv22_decoder_robust",
    "dhlv_systolic_step1": "dhlv22_systolic_step1",
    "fgl_parallel_rounds": "fgl18_parallel_rounds",
    "fowler_line_rates": "fowler12_line_rates",
}

REF_RE = re.compile(r"paper-gaps/([A-Za-z0-9_\-]+)\.tex")


def registered_key(stem: str, sources: dict[str, str]) -> str | None:
    """The longest registered key that the stem continues with `_` or `-`."""
    keys = [k for k in sources if stem.startswith((k + "_", k + "-"))]
    return max(keys, key=len, default=None)


def patterns(old: str, new: str) -> list[tuple[re.Pattern[str], str]]:
    """Whole-token patterns for the plain and the TeX-escaped spelling of `old`."""
    out = []
    for o, n in ((old, new), (old.replace("_", r"\_"), new.replace("_", r"\_"))):
        out.append((re.compile(r"(?<![A-Za-z0-9_])" + re.escape(o) + r"(?![A-Za-z0-9_])"), n))
    return out


def text_files() -> list[Path]:
    files: list[Path] = []
    for r in REWRITE_ROOTS:
        p = ROOT / r
        if p.is_file():
            files.append(p)
        elif p.is_dir():
            files.extend(f for f in sorted(p.rglob("*"))
                         if f.is_file() and f.suffix in TEXT_SUFFIXES
                         and ".lake" not in f.parts and "__pycache__" not in f.parts
                         and f.resolve() != SELF)
    return files


def validate(sources: dict[str, str]) -> list[str]:
    problems = []
    news = list(RENAMES.values())
    if len(set(news)) != len(news):
        problems.append("two old names map to the same new name")
    for old, new in RENAMES.items():
        key = registered_key(new, sources)
        if key is None:
            problems.append(f"{new}: no registered source key in texra-blueprint.toml")
        if new in RENAMES:
            problems.append(f"{new}: is itself an old name (chained rename)")
        src, dst = GAPS / f"{old}.tex", GAPS / f"{new}.tex"
        if src.exists() and dst.exists():
            problems.append(f"{old} -> {new}: both files exist")
    return problems


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--dry-run", action="store_true", help="print the changes, write nothing")
    ap.add_argument("--git", action="store_true", help="rename with `git mv`")
    args = ap.parse_args()

    config = tomllib.loads((ROOT / "texra-blueprint.toml").read_text(encoding="utf-8"))
    sources = config["paper_gaps"]["sources"]
    problems = validate(sources)
    if problems:
        for p in problems:
            print(f"error: {p}")
        return 1

    renames = [(o, n) for o, n in RENAMES.items() if (GAPS / f"{o}.tex").exists()]
    done = [(o, n) for o, n in RENAMES.items()
            if not (GAPS / f"{o}.tex").exists() and (GAPS / f"{n}.tex").exists()]
    absent = [o for o, n in RENAMES.items()
              if not (GAPS / f"{o}.tex").exists() and not (GAPS / f"{n}.tex").exists()]
    verb = "would rename" if args.dry_run else "renamed"
    for old, new in renames:
        print(f"{verb}: docs/paper-gaps/{old}.tex -> {new}.tex")
    if done:
        print(f"already renamed: {len(done)}")
    for old in absent:
        print(f"warning: neither {old}.tex nor its new name exists")

    pats = [(old, p, n) for old, new in RENAMES.items() for p, n in patterns(old, new)]
    per_old: dict[str, int] = {}
    changed_files = 0
    total = 0
    for f in text_files():
        try:
            text = f.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        new_text, count = text, 0
        for old, pat, repl in pats:
            new_text, k = pat.subn(repl, new_text)
            if k:
                per_old[old] = per_old.get(old, 0) + k
                count += k
        if count:
            changed_files += 1
            total += count
            rel = f.relative_to(ROOT)
            print(f"{'would rewrite' if args.dry_run else 'rewrote'}: {rel} ({count})")
            if not args.dry_run:
                f.write_text(new_text, encoding="utf-8")

    if not args.dry_run:
        for old, new in renames:
            for suffix in (".tex", ".pdf"):
                src, dst = GAPS / f"{old}{suffix}", GAPS / f"{new}{suffix}"
                if not src.exists():
                    continue
                if args.git and suffix == ".tex":
                    subprocess.run(["git", "mv", str(src), str(dst)], cwd=ROOT, check=True)
                else:
                    src.rename(dst)

    # References that resolve to no note once the renames are applied.
    existing = {p.stem for p in GAPS.glob("*.tex")}
    if args.dry_run:
        existing = (existing - {o for o, _ in renames}) | {n for _, n in renames}
    dangling: dict[str, set[str]] = {}
    for f in text_files():
        try:
            text = f.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        if args.dry_run:
            for old, pat, repl in pats:
                text = pat.sub(repl, text)
        for slug in REF_RE.findall(text.replace(r"\_", "_")):
            if slug not in existing:
                dangling.setdefault(slug, set()).add(str(f.relative_to(ROOT)))

    print()
    print(f"summary: {len(renames)} notes {'to rename' if args.dry_run else 'renamed'}, "
          f"{total} references "
          f"{'to rewrite' if args.dry_run else 'rewritten'} in {changed_files} files")
    for old in sorted(per_old):
        print(f"  {old} -> {RENAMES[old]}: {per_old[old]}")
    for slug, where in sorted(dangling.items()):
        print(f"warning: reference to missing note {slug}.tex in {', '.join(sorted(where))}")
    unnamed = sorted(s for s in existing - {"command", "policy", "template"}
                     if registered_key(s, sources) is None)
    for s in unnamed:
        print(f"warning: {s}.tex has no registered source key and no entry in RENAMES")
    return 0


if __name__ == "__main__":
    sys.exit(main())
