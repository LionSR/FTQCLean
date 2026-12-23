/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Brouwer2D
import Mathlib.Topology.Instances.Discrete

/-!
# Envy-free cake division for three players (Simmons–Su)

Cut a cake into three pieces; a partition is a point `p` of the triangle `T`, piece `k` having
size `b p k`. Each player `o` has, for each piece `k`, the closed set `A o k` of partitions at
which `o` weakly prefers piece `k` to the others. Players are **hungry**: at every partition
each player prefers some nonempty piece. Then there is a partition at which the three players
prefer three different pieces: an **envy-free** division.

*Proof* (Su 1999). Own the grid vertex `(i, j)` by player `(i + 2 j) mod 3`; every small cell
then has one vertex of each owner. Colour a vertex by a nonempty piece its owner prefers there.
This is a Sperner colouring, so some cell is rainbow: its three owners prefer three different
pieces. Pass to a subsequence along which the cells converge and the assignment of pieces to
owners is constant; closedness of the preference sets gives the result at the limit.

* `EnvyFreeCake.exists_rainbow_cell`: a rainbow cell with an owner-to-colour bijection.
* `EnvyFreeCake.envy_free`: the existence theorem.
* `EnvyFreeCake.envy_free_utility`: the version for continuous utilities.

## References

* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999).
* W. Stromquist, *How to cut a cake fairly*, Amer. Math. Monthly 87 (1980).
-/

open Set Filter Topology SpernerLemma Brouwer2D

namespace EnvyFreeCake

/-- Owner of the grid vertex `(i, j)`. -/
def owner (v : ℕ × ℕ) : Fin 3 := ⟨(v.1 + 2 * v.2) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- From a cell with vertex list `vert` whose owners are distinct and whose colours are
distinct, build the owner-to-colour bijection. -/
theorem of_cell {n i j : ℕ} {c : ℕ × ℕ → Fin 3} (vert : Fin 3 → ℕ × ℕ)
    (hb : ∀ m, (vert m).1 + (vert m).2 ≤ n ∧ i ≤ (vert m).1 ∧ (vert m).1 ≤ i + 1 ∧
      j ≤ (vert m).2 ∧ (vert m).2 ≤ j + 1)
    (hown : Function.Injective fun m => owner (vert m))
    (hcol : Function.Injective fun m => c (vert m)) :
    ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ o, ∃ a e, a + e ≤ n ∧
      i ≤ a ∧ a ≤ i + 1 ∧ j ≤ e ∧ e ≤ j + 1 ∧ owner (a, e) = o ∧ c (a, e) = π o := by
  set E := Equiv.ofBijective _ ⟨hown, Finite.injective_iff_surjective.1 hown⟩
  refine ⟨fun o => c (vert (E.symm o)), hcol.comp E.symm.injective, fun o => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb (E.symm o)
  refine ⟨(vert (E.symm o)).1, (vert (E.symm o)).2, b1, b2, b3, b4, b5, ?_, rfl⟩
  exact E.apply_symm_apply o

/-- A rainbow cell, with an injective assignment of colours to owners. -/
theorem exists_rainbow_cell {n : ℕ} {c : ℕ × ℕ → Fin 3} (h : 0 < rainbowCount n c) :
    ∃ i j, i + j ≤ n ∧ ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ o, ∃ a e, a + e ≤ n ∧
      i ≤ a ∧ a ≤ i + 1 ∧ j ≤ e ∧ e ≤ j + 1 ∧ owner (a, e) = o ∧ c (a, e) = π o := by
  unfold rainbowCount at h
  rcases Nat.eq_zero_or_pos (((P n).filter fun p =>
      Rainbow (c p) (c (p.1 + 1, p.2)) (c (p.1, p.2 + 1))).card) with h0 | h0
  · rw [h0, zero_add] at h
    obtain ⟨⟨i, j⟩, hp⟩ := Finset.card_pos.1 h
    rw [Finset.mem_filter, mem_Q] at hp
    obtain ⟨hij, h1, h2, h3⟩ := hp
    simp only at hij h1 h2 h3
    refine ⟨i, j, by omega, of_cell ![(i + 1, j), (i, j + 1), (i + 1, j + 1)] ?_ ?_ ?_⟩
    · intro m; fin_cases m <;> simp <;> omega
    · intro m m' hm
      fin_cases m <;> fin_cases m' <;> simp [owner, Fin.ext_iff] at hm ⊢ <;> omega
    · intro m m' hm
      fin_cases m <;> fin_cases m' <;> simp_all
  · obtain ⟨⟨i, j⟩, hp⟩ := Finset.card_pos.1 h0
    rw [Finset.mem_filter, mem_P] at hp
    obtain ⟨hij, h1, h2, h3⟩ := hp
    simp only at hij h1 h2 h3
    refine ⟨i, j, by omega, of_cell ![(i, j), (i + 1, j), (i, j + 1)] ?_ ?_ ?_⟩
    · intro m; fin_cases m <;> simp <;> omega
    · intro m m' hm
      fin_cases m <;> fin_cases m' <;> simp [owner, Fin.ext_iff] at hm ⊢ <;> omega
    · intro m m' hm
      fin_cases m <;> fin_cases m' <;> simp_all

/-- A grid colouring by positive barycentric coordinates is Sperner. -/
theorem isSperner_of_grid {N : ℕ} (hN : 0 < N) {c : ℕ × ℕ → Fin 3}
    (hc : ∀ a e, a + e ≤ N → 0 < b ((a : ℝ) / N, (e : ℝ) / N) (c (a, e))) : IsSperner N c := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨fun i hi h2 => ?_, fun j hj h1 => ?_, fun i j hij h0 => ?_, ?_, ?_⟩
  · have := hc i 0 (by omega)
    rw [h2] at this; simp [b] at this
  · have := hc 0 j (by omega)
    rw [h1] at this; simp [b] at this
  · have := hc i j hij.le
    rw [h0] at this
    simp only [b, Matrix.cons_val_zero] at this
    have e : (i : ℝ) / N + (j : ℝ) / N = 1 := by
      rw [← add_div, div_eq_one_iff_eq hN']; exact_mod_cast hij
    linarith
  · have := hc 0 0 (by omega)
    generalize c (0, 0) = k at this ⊢
    fin_cases k <;> simp_all [b]
  · have := hc N 0 (by omega)
    generalize c (N, 0) = k at this ⊢
    fin_cases k <;> simp_all [b]

/-- **Envy-free division for three hungry players.** -/
theorem envy_free {A : Fin 3 → Fin 3 → Set (ℝ × ℝ)} (hA : ∀ o k, IsClosed (A o k))
    (hungry : ∀ p ∈ T, ∀ o, ∃ k, 0 < b p k ∧ p ∈ A o k) :
    ∃ p ∈ T, ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ o, p ∈ A o (π o) := by
  classical
  set ch : Fin 3 → ℝ × ℝ → Fin 3 := fun o p =>
    if h : ∃ k, 0 < b p k ∧ p ∈ A o k then h.choose else 0
  have hch : ∀ o, ∀ p ∈ T, 0 < b p (ch o p) ∧ p ∈ A o (ch o p) := fun o p hp => by
    have h := hungry p hp o
    simp only [ch, h, ↓reduceDIte]
    exact h.choose_spec
  have H : ∀ n : ℕ, ∃ q ∈ T, ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ o, ∃ v ∈ T,
      |v.1 - q.1| ≤ 1 / (n + 1) ∧ |v.2 - q.2| ≤ 1 / (n + 1) ∧ v ∈ A o (π o) := by
    intro n
    set N := n + 1
    have hN : 0 < N := n.succ_pos
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set c : ℕ × ℕ → Fin 3 := fun v => ch (owner v) ((v.1 : ℝ) / N, (v.2 : ℝ) / N)
    have hS : IsSperner N c := isSperner_of_grid hN fun a e hae => (hch _ _ (grid_mem hN hae)).1
    obtain ⟨i, j, hij, π, hπ, hv⟩ := exists_rainbow_cell (exists_rainbow N c hS)
    have hcast : ((N : ℕ) : ℝ) = (n : ℝ) + 1 := by simp [N]
    refine ⟨((i : ℝ) / N, (j : ℝ) / N), grid_mem hN hij, π, hπ, fun o => ?_⟩
    obtain ⟨a, e, hae, h1, h2, h3, h4, ho, hc⟩ := hv o
    refine ⟨((a : ℝ) / N, (e : ℝ) / N), grid_mem hN hae, ?_, ?_, ?_⟩
    · rw [← sub_div, abs_div, abs_of_pos hN', hcast, div_le_div_iff_of_pos_right (by positivity),
        abs_le]
      constructor
      · have := (Nat.cast_le (α := ℝ)).2 h1; linarith
      · have := (Nat.cast_le (α := ℝ)).2 h2; push_cast at this ⊢; linarith
    · rw [← sub_div, abs_div, abs_of_pos hN', hcast, div_le_div_iff_of_pos_right (by positivity),
        abs_le]
      constructor
      · have := (Nat.cast_le (α := ℝ)).2 h3; linarith
      · have := (Nat.cast_le (α := ℝ)).2 h4; push_cast at this ⊢; linarith
    · subst ho
      have := (hch (owner (a, e)) _ (grid_mem hN hae)).2
      have hc' : ch (owner (a, e)) ((a : ℝ) / N, (e : ℝ) / N) = π (owner (a, e)) := hc
      rw [hc'] at this
      exact this
  choose q hqT π hπ v hvT hv1 hv2 hvA using H
  obtain ⟨⟨a, π₀⟩, ⟨haT, -⟩, φ, hφ, hlim⟩ :=
    (isCompact_T.prod (isCompact_univ (X := Fin 3 → Fin 3))).tendsto_subseq
      (x := fun n => (q n, π n)) fun n => ⟨hqT n, mem_univ _⟩
  have hq : Tendsto (fun n => q (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hπ' : Tendsto (fun n => π (φ n)) atTop (𝓝 π₀) := (continuous_snd.tendsto _).comp hlim
  have hev : ∀ᶠ n in atTop, π (φ n) = π₀ :=
    hπ' ((isOpen_discrete {π₀}).mem_nhds (mem_singleton π₀))
  have hε : Tendsto (fun n => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n₀, hn₀⟩ := hev.exists
  refine ⟨a, haT, π₀, hn₀ ▸ hπ (φ n₀), fun o => ?_⟩
  have hvlim : Tendsto (fun n => v (φ n) o) atTop (𝓝 a) := by
    rw [Prod.tendsto_iff] at hq ⊢
    obtain ⟨l1, l2⟩ := hq
    constructor
    · have hd : Tendsto (fun n => (v (φ n) o).1 - (q (φ n)).1) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hv1 (φ n) o) hε
      simpa using hd.add l1
    · have hd : Tendsto (fun n => (v (φ n) o).2 - (q (φ n)).2) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hv2 (φ n) o) hε
      simpa using hd.add l2
  exact (hA o (π₀ o)).mem_of_tendsto hvlim (hev.mono fun n hn => hn ▸ hvA (φ n) o)

/-- **Envy-free division with continuous utilities.** If `u o p k` is player `o`'s value for
piece `k` of partition `p`, continuous in `p`, and no player ever most prefers an empty piece,
then some partition gives the players three different pieces, each a favourite of its owner. -/
theorem envy_free_utility {u : Fin 3 → ℝ × ℝ → Fin 3 → ℝ}
    (hu : ∀ o k, Continuous fun p => u o p k)
    (hungry : ∀ p ∈ T, ∀ o k, b p k = 0 → ∃ k', u o p k < u o p k') :
    ∃ p ∈ T, ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ o k, u o p k ≤ u o p (π o) := by
  have hA : ∀ o k, IsClosed {p : ℝ × ℝ | ∀ k', u o p k' ≤ u o p k} := fun o k => by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k' => isClosed_le (hu o k') (hu o k)
  obtain ⟨p, hp, π, hπ, h⟩ := envy_free hA fun p hp o => by
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (u o p) Finset.univ_nonempty
    refine ⟨k, ?_, fun k' => hk k' (Finset.mem_univ _)⟩
    rcases (b_nonneg hp k).eq_or_lt with h0 | h0
    · obtain ⟨k', hk'⟩ := hungry p hp o k h0.symm
      exact absurd (hk k' (Finset.mem_univ _)) (not_le.2 hk')
    · exact h0
  exact ⟨p, hp, π, hπ, fun o k => h o k⟩

end EnvyFreeCake
