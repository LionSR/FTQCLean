/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Simulation
import FTQCLean.FT.AharonovBenOr.Lattice.TransportLattice

/-!
# Gate libraries and books on the lattice

`CellRouting W d n M μ` says that every circuit with few wires runs in the cell of `n` segments of
`M` sites, with SWAP gates, and that a fault there costs a fixed number of faults of the circuit.
From it, any implementation of a gate set becomes one that is laid out on tiles, and procedures
that tolerate several faults become a book that is laid out on tiles and tolerates one fault.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

namespace Lattice

open Target

variable {Q X A B E S : Ports} {W : SetUp Q} {d M n b w s t k m : ℕ}

/-- The wires on which a fault of a routed circuit can act. -/
def spread (W : SetUp Q) : ℕ := max (Fintype.card W.arity) 2

/-- The circuit `z` is the circuit `u`, run in the cell of `n` segments at the origin, with inputs
at `p` and outputs at `q`. -/
structure Routed (d n M : ℕ) (μ : Fin (d + 1)) (u : Script (alphabet W).clocked A B)
    (p : A → Cell n M) (q : B → Cell n M) (T : ℕ) (z : Script (latticeAlphabet W d) A B) :
    Prop where
  timed : z.Timed
  ticks : z.ticks = T
  space : z.space ≤ n * M
  size : z.events.length ≤ T * (n * M)
  laid : LaidOut (lines W d).shape z (Set.range (cellSite 0 μ : Cell n M → Lattice d))
    (cellSite 0 μ ∘ p) (cellSite 0 μ ∘ q)
  ideal : z.ideal.map = u.ideal.map
  faults : ∀ k M, Branch z k M →
    M ∈ Submodule.span ℂ {N | ∃ j ≤ spread W * k, Branch u j N}
  tail : Nonempty B → WaitsLast z

/-- Every circuit that fits in the cell can be routed in it, in time linear in its size. -/
def CellRouting (W : SetUp Q) (d n M : ℕ) (μ : Fin (d + 1)) : Prop :=
  ∃ C : ℕ, ∀ {A B : Ports} (u : Script (alphabet W).clocked A B), u.space ≤ n * M →
    ∀ (p : A ↪ Cell n M) (q : B ↪ Cell n M) (T : ℕ), C * (u.events.length + 1) ≤ T →
      ∃ z, Routed d n M μ u p q T z

/-- One constant for all cells with at most `b` segments. -/
theorem uniform_routing (h : ∀ n, 0 < n → ∀ μ, CellRouting W d n M μ) (b : ℕ) :
    ∃ C : ℕ, ∀ n, 0 < n → n ≤ b → ∀ μ, ∀ {A B : Ports} (u : Script (alphabet W).clocked A B),
      u.space ≤ n * M → ∀ (p : A ↪ Cell n M) (q : B ↪ Cell n M) (T : ℕ),
      C * (u.events.length + 1) ≤ T → ∃ z, Routed d n M μ u p q T z := by
  choose C hC using h
  refine ⟨∑ i : Fin b, ∑ μ, C (i.val + 1) i.val.succ_pos μ, ?_⟩
  intro n hn hb μ A B u hu p q T hT
  refine hC n hn μ u hu p q T (le_trans (Nat.mul_le_mul_right _ ?_) hT)
  let i : Fin b := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by simp only [i]; omega
  have h₁ : C n hn μ = C (i.val + 1) i.val.succ_pos μ := by congr 1; exact hi.symm
  rw [h₁]
  exact (single_le_sum (f := fun μ => C (i.val + 1) i.val.succ_pos μ)
    (fun _ _ => Nat.zero_le _) (mem_univ μ)).trans
    (single_le_sum (f := fun i : Fin b => ∑ μ, C (i.val + 1) i.val.succ_pos μ)
      (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem card_le_len {K : Alphabet X} (ℓ : Lines K d) (g : K.Symbol) :
    max (Fintype.card (K.input g)) (Fintype.card (K.output g)) ≤ ℓ.len g := by
  refine max_le ?_ ?_
  · simpa using Fintype.card_le_of_embedding (ℓ.source g)
  · simpa using Fintype.card_le_of_embedding (ℓ.target g)

theorem card_pos {K : Alphabet X} (ℓ : Lines K d) {g : K.Symbol} (h : 0 < ℓ.len g) :
    0 < max (Fintype.card (K.input g)) (Fintype.card (K.output g)) := by
  rcases ℓ.cover g ⟨0, h⟩ with ⟨a, _⟩ | ⟨a, _⟩
  · exact lt_max_of_lt_left (Fintype.card_pos_iff.mpr ⟨a⟩)
  · exact lt_max_of_lt_right (Fintype.card_pos_iff.mpr ⟨a⟩)

def inputCell {K : Alphabet X} (ℓ : Lines K d) (e : E ↪ Fin M) (g : K.Symbol) :
    grid (K.input g) E ↪ Cell (ℓ.len g) M := (ℓ.source g).prodMap e

def outputCell {K : Alphabet X} (ℓ : Lines K d) (e : E ↪ Fin M) (g : K.Symbol) :
    grid (K.output g) E ↪ Cell (ℓ.len g) M := (ℓ.target g).prodMap e

/-- Every implementation of a gate set with gates on lines can be laid out on tiles. The ideal
operations do not change. -/
theorem exists_implementation (hR : ∀ n, 0 < n → ∀ μ, CellRouting W d n M μ) (b : ℕ)
    (hM : 0 < M) :
    ∃ C : ℕ, ∀ {X E : Ports} [Nonempty E] {K : Alphabet X} {ℓ : Lines K d},
      (∀ g, 0 < ℓ.len g ∧ ℓ.len g ≤ b) → ∀ (a : Adapter X (words E Q)) {w : ℕ},
      Fintype.card E * w ≤ M → ∀ (e : E ↪ Fin M) {s t : ℕ}
      (L : Implementation (a.gates K) (alphabet W).clocked s), L.Fits t w →
      ∀ T, C * (s + 1) ≤ T → ∀ r, T * (b * M) ≤ r →
      ∃ N : Implementation (a.gates K) (latticeAlphabet W d) r,
        N.Fits T (b * M) ∧ (∀ g, (N.body g).events.length ≤ T * (b * M)) ∧
        (∀ g, (N.body g).ideal.map = (L.body g).ideal.map) ∧
        N.LaidOn (tiles M hM e) ℓ.shape (lines W d).shape := by
  obtain ⟨C, hC⟩ := uniform_routing hR b
  refine ⟨C, fun {X E} _ {K ℓ} hb a {w} hE e {s t} L hL T hT r hr => ?_⟩
  have key (g : K.Symbol) : ∃ z : Script (latticeAlphabet W d) (grid (K.input g) E)
      (grid (K.output g) E), Routed d (ℓ.len g) M (ℓ.dir g) (L.body g).forget (inputCell ℓ e g)
        (outputCell ℓ e g) T z := by
    refine hC _ (hb g).1 (hb g).2 (ℓ.dir g) (L.body g).forget ?_ _ _ T
      (le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_)) hT)
    · rw [Net.forget_space]
      refine (hL.space g).trans ?_
      change max (Fintype.card (grid (K.input g) E)) (Fintype.card (grid (K.output g) E)) * w ≤ _
      rw [grid_card, grid_card, Nat.mul_max_mul_right, Nat.mul_assoc]
      exact Nat.mul_le_mul (card_le_len ℓ g) hE
    · rw [Net.forget, Net.events_index, List.length_map]
      have := (hL.once g).length_le_card
      simpa using this
  choose z hz using key
  have hs (g) : (z g).events.length ≤ T * (b * M) :=
    (hz g).size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hb g).2))
  refine ⟨⟨fun g => Script.place (z g) ((hs g).trans hr)⟩,
    ⟨fun g => Script.place_once _ _, fun g => (Script.place_timed _ _).mpr (hz g).timed,
      fun g => (Script.place_ticks _ _).trans (hz g).ticks, fun g => ?_⟩,
    fun g => ?_, fun g => ?_, ?_⟩
  · refine (Script.place_space _ _).trans_le ((hz g).space.trans ?_)
    refine (Nat.mul_le_mul_right _ (hb g).2).trans (Nat.le_mul_of_pos_left _ ?_)
    change 0 < max (Fintype.card (grid (K.input g) E)) (Fintype.card (grid (K.output g) E))
    rw [grid_card, grid_card, Nat.mul_max_mul_right]
    exact Nat.mul_pos (card_pos ℓ (hb g).1) Fintype.card_pos
  · refine le_of_eq_of_le ?_ (hs g)
    have h := congrArg (fun u => u.events.length) (Script.place_forget (z g) ((hs g).trans hr))
    simp only [Net.forget, Net.events_index, List.length_map] at h
    exact h
  · have h := congrArg KrausFamily.map (Script.place_ideal (z g) ((hs g).trans hr))
    exact (h.trans (hz g).ideal).trans
      (congrArg KrausFamily.map (Net.ideal_index (L.body g) fun _ => ()))
  · refine Implementation.laidOn_of_cell hM e fun g x => ?_
    exact laidOut_place _ |>.mpr ((hz g).laid.cell_of_origin x)

end Lattice

end

end FTQCLean.AharonovBenOr.LevelReduction
