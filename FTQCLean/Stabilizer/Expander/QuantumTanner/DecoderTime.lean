/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Computability.Worklist
import FTQCLean.Stabilizer.Expander.QuantumTanner.Decoder

/-!
# The quantum Tanner decoder makes a linear number of local tests

Every step of the decoder of Leverrier–Zémor (`QuantumTanner.Step`) lowers the weight of the
running mismatch `Z + L.sum` by at least one (`QuantumTanner.Step.lt`). So a run of `n` steps from
a state `L₀` has `n ≤ |Z + L₀.sum|` (`QuantumTanner.run_length_le`). From the empty state the
number of steps is at most the weight of the mismatch, hence at most the block length `|G| Δ²`
(`QuantumTanner.run_length_le_blockLength`). On a noiseless syndrome it is at most `4 |e|`
(`QuantumTanner.run_length_le_four_mul`).

The next step is found with a list of pending vertices (`LocalSearch.run`). Whether a step exists
at a vertex depends only on its local view of the running mismatch (`QuantumTanner.Improves`), and
a step changes only the views of the vertices that share a square with it. The program
`QuantumTanner.search` tests at most `4 |G| + (4 Δ² + 1) |Z|` vertices and stops in a final state
(`QuantumTanner.search_linear`), to which the correctness theorems `QuantumTanner.decoder_correct`
and `QuantumTanner.decoder_correct_regime` apply. A test looks at the `Δ²` bits of one view, so for
constant `Δ` the number of these local operations is linear in the block length. The count is of
tests; a machine model, with the cost of memory access, is not formalized.

The statements hold for any `Z`, so they apply to both sectors (the phase-flip decoder runs `Step`
on the dual local codes) and to noisy syndromes.

## Main results

* `QuantumTanner.run_length_le`.
* `QuantumTanner.run_length_le_blockLength`, `QuantumTanner.run_length_le_four_mul`.
* `QuantumTanner.search`, `QuantumTanner.search_linear`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {Z : Sq A B → F2} {ε ρ : ℝ}

/-- **A run of `n` steps from `L₀` has `n ≤ |Z + L₀.sum|`.** -/
theorem run_length_le (hε : ε < 1) {n : ℕ} (f : ℕ → Lines CA CB)
    (hf : ∀ i < n, Step CA CB Z ε ρ (f i) (f (i + 1))) :
    n ≤ hammingNorm (Z + (f 0).sum) := by
  have key : ∀ i ≤ n, hammingNorm (Z + (f i).sum) + i ≤ hammingNorm (Z + (f 0).sum) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := (hf i (by omega)).lt hε
      omega
  have := key n le_rfl
  omega

omit [Group G] [DecidableEq G] in
/-- A word on the qubits has weight at most the block length `|G| |A| |B|`. -/
theorem hammingNorm_le_card_sq (x : Sq A B → F2) :
    hammingNorm x ≤ Fintype.card G * A.card * B.card := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  simp only [Sq, Fintype.card_prod, Fintype.card_coe, mul_assoc]

/-- **From the empty state, a run has at most `|G| |A| |B|` steps**: linear in the block
length. -/
theorem run_length_le_blockLength (hε : ε < 1) {n : ℕ} (f : ℕ → Lines CA CB)
    (h0 : f 0 = Lines.zero CA CB) (hf : ∀ i < n, Step CA CB Z ε ρ (f i) (f (i + 1))) :
    n ≤ Fintype.card G * A.card * B.card := by
  have := run_length_le hε f hf
  rw [h0, Lines.sum_zero, add_zero] at this
  exact this.trans (hammingNorm_le_card_sq Z)

/-- **On a noiseless syndrome, a run from the empty state has at most `4 |e|` steps.** -/
theorem run_length_le_four_mul (hε : ε < 1) (e : Sq A B → F2) {n : ℕ} (f : ℕ → Lines CA CB)
    (h0 : f 0 = Lines.zero CA CB)
    (hf : ∀ i < n, Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ (f i) (f (i + 1))) :
    n ≤ 4 * hammingNorm e := by
  have := run_length_le hε f hf
  rw [h0, Lines.sum_zero, add_zero] at this
  exact this.trans (hammingNorm_mismatch_le CA CB e)

/-! ### Finding the next step -/

variable (CA CB) in
/-- **The test at one vertex**: a nonzero local dual-tensor word `c + r`, split with few lines,
lowers the weight of the local view `x` by at least `(1 - ε) |c + r|`. -/
def Improves (ε ρ : ℝ) (x : A × B → F2) (p : (A × B → F2) × (A × B → F2)) : Prop :=
  p.1 ∈ productCode CA ⊤ ∧ p.2 ∈ productCode ⊤ CB ∧ p.1 + p.2 ≠ 0 ∧
    ρ * (A.card * #(colSupp p.1) + B.card * #(rowSupp p.2)) ≤ hammingNorm (p.1 + p.2) ∧
    (1 - ε) * hammingNorm (p.1 + p.2) ≤ (hammingNorm x : ℝ) - hammingNorm (x + (p.1 + p.2))

/-- A step of the decoder is a word that improves one local view. -/
theorem step_iff {L L' : Lines CA CB} : Step CA CB Z ε ρ L L' ↔
    ∃ (v : (Bool × Bool) × G) (p : (A × B → F2) × (A × B → F2))
      (hp : Improves CA CB ε ρ (vw v.1 v.2 (Z + L.sum)) p),
      L' = L.flip v.1.1 v.1.2 v.2 hp.1 hp.2.1 := by
  have key : ∀ (τ : Bool × Bool) (h : G) (y : A × B → F2),
      (hammingNorm (Z + L.sum) : ℝ) - hammingNorm (Z + L.sum + plc τ h y) =
        hammingNorm (vw τ h (Z + L.sum)) - hammingNorm (vw τ h (Z + L.sum) + y) := fun τ h y => by
    have := hammingNorm_add_plc τ h (Z + L.sum) y
    rw [sub_eq_sub_iff_add_eq_add, add_comm (hammingNorm (vw τ h _) : ℝ)]
    exact_mod_cast this.symm
  constructor
  · rintro ⟨i, j, h, c, r, hc, hr, h0, h1, h2, rfl⟩
    exact ⟨((i, j), h), (c, r), ⟨hc, hr, h0, h1, by rwa [← key]⟩, rfl⟩
  · rintro ⟨⟨⟨i, j⟩, h⟩, ⟨c, r⟩, ⟨hc, hr, h0, h1, h2⟩, rfl⟩
    exact ⟨i, j, h, c, r, hc, hr, h0, h1, by rwa [key], rfl⟩

/-- The vertices that share a square with the vertex `h` of type `τ`. -/
def sharing (v : (Bool × Bool) × G) : Finset ((Bool × Bool) × G) :=
  univ.image fun q : (Bool × Bool) × (A × B) => (q.1, lab A B q.1 (chart v.1 v.2 q.2))

omit [Fintype G] in
theorem card_sharing_le (v : (Bool × Bool) × G) :
    #(sharing (A := A) (B := B) v) ≤ 4 * (A.card * B.card) :=
  card_image_le.trans (by simp)

omit [Fintype G] in
/-- A word placed at `v` is not seen by a vertex that shares no square with `v`. -/
theorem vw_plc_of_notMem {v w : (Bool × Bool) × G} (hw : w ∉ sharing (A := A) (B := B) v)
    (y : A × B → F2) : vw w.1 w.2 (plc v.1 v.2 y) = 0 := by
  funext p
  rw [vw_apply, plc, place_apply, ite_eq_right]
  · rfl
  · intro hl
    refine hw (mem_image.2 ⟨(w.1, p), mem_univ _, Prod.ext rfl ?_⟩)
    have h1 := (isChart_chart (A := A) (B := B) v.1).eq (chart w.1 w.2 p)
    rw [hl, (isChart_chart w.1).coords] at h1
    exact (congrArg _ h1).trans ((isChart_chart w.1).label _ _)

open Classical in
variable (CA CB) in
/-- **The decoder as a local search**: the sites are the vertices of the four types, a move adds a
word that improves the local view, the potential is the weight of the running mismatch, and a move
wakes only vertices that share a square with its vertex. The word is a function of the local
view. -/
noncomputable def search (Z : Sq A B → F2) (ρ : ℝ) (hε : ε < 1) :
    LocalSearch (Lines CA CB) ((Bool × Bool) × G) where
  move v L := if h : ∃ p, Improves CA CB ε ρ (vw v.1 v.2 (Z + L.sum)) p then
    some (L.flip v.1.1 v.1.2 v.2 h.choose_spec.1 h.choose_spec.2.1) else none
  near v := v :: (sharing (A := A) (B := B) v).toList
  pot L := hammingNorm (Z + L.sum)
  pot_lt {v L L'} h := by
    split_ifs at h with hp
    exact (step_iff.2 ⟨v, _, hp.choose_spec, (Option.some_injective _ h).symm⟩).lt hε
  self_mem v := List.mem_cons_self
  stuck {v w L L'} h hw hs := by
    split_ifs at h with hp
    obtain rfl := Option.some_injective _ h
    have : vw w.1 w.2 (Z + (L.flip v.1.1 v.1.2 v.2 hp.choose_spec.1 hp.choose_spec.2.1).sum) =
        vw w.1 w.2 (Z + L.sum) := by
      rw [Lines.sum_flip, ← add_assoc, vw_add, vw_plc_of_notMem, add_zero]
      exact fun h => hw (List.mem_cons_of_mem _ (mem_toList.2 h))
    simpa only [this, dite_eq_right_iff, reduceCtorEq, imp_false] using hs

/-- **The decoder makes a linear number of tests.** Started in the empty state with every vertex
pending, the program reaches by steps of the decoder a state with no further step, and it tests at
most `4 |G| + (4 |A| |B| + 1) |Z|` vertices. -/
theorem search_linear (Z : Sq A B → F2) (ρ : ℝ) (hε : ε < 1) :
    Relation.ReflTransGen (Step CA CB Z ε ρ) (Lines.zero CA CB)
        ((search CA CB Z ρ hε).run (Lines.zero CA CB) univ.toList).1 ∧
      (∀ L', ¬ Step CA CB Z ε ρ
        ((search CA CB Z ρ hε).run (Lines.zero CA CB) univ.toList).1 L') ∧
      ((search CA CB Z ρ hε).run (Lines.zero CA CB) univ.toList).2.length ≤
        4 * Fintype.card G + (4 * (A.card * B.card) + 1) * hammingNorm Z := by
  obtain ⟨hreach, hstop, hlen⟩ := (search CA CB Z ρ hε).run_univ
    (C := 4 * (A.card * B.card) + 1) (fun v => by simpa [search] using card_sharing_le v)
    (Lines.zero CA CB)
  refine ⟨Relation.ReflTransGen.mono ?_ _ _ hreach, fun L' h => ?_,
    hlen.trans (by simp [search, Lines.sum_zero])⟩
  · rintro L L' ⟨v, h⟩
    simp only [search] at h
    split_ifs at h with hp
    exact step_iff.2 ⟨v, _, hp.choose_spec, (Option.some_injective _ h).symm⟩
  · obtain ⟨v, p, hp, -⟩ := step_iff.1 h
    have := hstop v
    simp only [search, dite_eq_right_iff, reduceCtorEq, imp_false] at this
    exact this ⟨p, hp⟩

end QuantumTanner
