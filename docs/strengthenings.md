# Results stronger than their source

Theorems of the library that prove more than the cited statement. "Stronger" compares statements,
not constants: the thresholds here are explicit but far below the values found by simulation.

| Source | Source statement | Here | Not proved |
|---|---|---|---|
| Delfosse–Nickerson, arXiv:1709.06218v3, Theorem 1 | The union-find decoder corrects `t` erasures and `s` errors if `t + 2s < d`, for the toric code. The printed proof has a gap (`docs/paper-gaps/dn_cluster_diameter.tex`). | `UnionFind.uf_corrects`: a complete proof, for every finite graph with open vertices. `UnionFind.exists_tight_witness_of_fail`: the condition holds locally, a failure needs `d ≤ t + 2s` inside one connected set of at most `10 (t + s)` edges. | The almost-linear running time. |
| Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 1 | Union-find decoder, rotated surface code, circuit-level local stochastic noise: `p_L ≤ (p/p_th)^Ω(d^(η/log log d))`. | `UnionFind.prob_uf_fail_errors_le`: exponent `d/2`, the same as for minimum-weight decoding, for every detector graph of bounded degree. `UnionFind.prob_uf_fail_optimal_le`: with erasures at rate `y` and errors at rate `y²`, exponent `d` in `y`. | The detector graph of a syndrome-extraction circuit is not constructed in these files. Exponential suppression for union-find has also been claimed by others in unrefereed work. |
| Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 2 | Mean parallel runtime `exp O(log log n · log log log n)`. | `UnionFind.expected_rounds_le_log`, `UnionFind.prob_uf_rounds_le`: `O(log n)` rounds of growth, in expectation and with high probability. | A parallel machine model; only the rounds of growth are counted. |
