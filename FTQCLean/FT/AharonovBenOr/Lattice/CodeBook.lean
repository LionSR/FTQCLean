/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ManyFaultsLibrary
import FTQCLean.FT.AharonovBenOr.Lattice.Library

/-!
# The rectangles of a code on the lattice

A code with procedures that tolerate `k` faults, for gates between any qudits, gives rectangles that
tolerate one fault and use gates on neighbouring sites. The procedures run in the cells of the gates
with SWAP gates; one fault of a SWAP gate counts as at most `k` faults of the procedure.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

namespace Lattice

open Target Reader

variable {Q X A B E S : Ports} {W : SetUp Q} {d M n b w s t k m : ℕ}

/-- The operators of a routed circuit lie in every space that contains the operators of the
circuit with `k` faults. -/
theorem Routed.operators {μ : Fin (d + 1)} {u : Script (alphabet W).clocked A B} {p : A → Cell n M}
    {q : B → Cell n M} {z : Script (latticeAlphabet W d) A B} (h : Routed d n M μ u p q t z)
    {V : Space Q B A} (hV : ∀ j ≤ spread W, ∀ N, Branch u j N → N ∈ V) {j : ℕ} (hj : j ≤ 1)
    {N : Act Q B A} (hN : Branch z j N) : N ∈ V := by
  refine Submodule.span_le.mpr ?_ (h.faults j N hN)
  rintro N ⟨i, hi, hN⟩
  exact hV i (hi.trans ((Nat.mul_le_mul_left _ hj).trans_eq (mul_one _))) N hN

theorem Routed.votes {μ : Fin (d + 1)} {u : Script (alphabet W).clocked S S} {p : S → Cell n M}
    {q : S → Cell n M} {z : Script (latticeAlphabet W d) S S} (h : Routed d n M μ u p q t z)
    {c : Coding Q S} {vote : Wire S Q → Q} (hv : Reader.Votes c (spread W) u vote) :
    Reader.Votes c 1 z vote := by
  intro j s hs T hT F hF x a hx y hy
  let g : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M * F) x a
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨N, ⟨i, hi, hN⟩, hn⟩ := contributing (h.faults j T hT) g hx
  refine hv i s ?_ N hN F hF x a hn y hy
  have : 0 < spread W := lt_max_of_lt_right two_pos
  nlinarith

theorem emits_span {c : Coding Q S} (hc : LinearWrites c) {x : Wire S Q} {a : Q}
    {Y : Set (Act Q S S)} (h : ∀ T ∈ Y, Emits c x a T) {T : Act Q S S}
    (hT : T ∈ Submodule.span ℂ Y) : Emits c x a T := by
  refine Submodule.span_induction (p := fun M _ => Emits c x a M) h ⟨0, hc.1, fun _ => rfl⟩
    ?_ ?_ hT
  · rintro _ _ _ _ ⟨F, hf, e⟩ ⟨G, hg, e'⟩
    exact ⟨F + G, hc.2.1 F G hf hg, fun y => congrArg₂ (· + ·) (e y) (e' y)⟩
  · rintro z _ _ ⟨F, hf, e⟩
    exact ⟨z • F, hc.2.2 z F hf, fun y => congrArg (z * ·) (e y)⟩

theorem Routed.supplies {μ : Fin (d + 1)} {u : Script (alphabet W).clocked S S}
    {p : S → Cell n M} {q : S → Cell n M} {z : Script (latticeAlphabet W d) S S}
    (h : Routed d n M μ u p q t z) {c : Coding Q S} (hc : LinearWrites c)
    (hv : Supplies c (spread W) u) : Supplies c 1 z := by
  intro j s hs T hT x a hx
  refine emits_span hc ?_ (h.faults j T hT)
  rintro N ⟨i, hi, hN⟩
  refine hv i s ?_ N hN x a hx
  have : 0 < spread W := lt_max_of_lt_right two_pos
  nlinarith

theorem lines_len (h : 0 < Fintype.card W.arity) (g) :
    0 < (lines W d).len g ∧ (lines W d).len g ≤ spread W := by
  have h₂ : 2 ≤ spread W := le_max_right _ _
  rcases g with ⟨(_ | (u | _ | _ | _)) | _, μ⟩
  · exact ⟨one_pos, (by decide : 1 ≤ 2).trans h₂⟩
  · exact ⟨h, le_max_left _ _⟩
  · exact ⟨one_pos, (by decide : 1 ≤ 2).trans h₂⟩
  · exact ⟨one_pos, (by decide : 1 ≤ 2).trans h₂⟩
  · exact ⟨one_pos, (by decide : 1 ≤ 2).trans h₂⟩
  · exact ⟨two_pos, h₂⟩

/-- Grouping the qudits of an operator into blocks, as a linear map. -/
def blocksMap (Q A B S : Ports) : Act Q (grid B S) (grid A S) →ₗ[ℂ] Act (words S Q) B A where
  toFun := blocks
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rectangles, the encoder and the decoder of a code on the tiles of side `M`. -/
structure LatticeCode (W : SetUp Q) (d : ℕ) (c : Coding Q S) where
  side : ℕ
  positive : 0 < side
  place : S ↪ Fin side
  slots : ℕ
  slots_pos : 1 ≤ slots
  time : ℕ
  time_pos : 1 ≤ time
  space : ℕ
  space_pos : 1 ≤ space
  book : Book (latticeAlphabet W d) S slots
  encoder : Reader (latticeAlphabet W d) S slots
  decoder : Reader (latticeAlphabet W d) S slots
  rule : book.LocalRule c.cut 1
  writes : encoder.Writes c 1
  correct : decoder.Correct c 1
  aligned : book.Aligned (retained W (Fin (d + 1)))
  schedule : book.Schedule time space
  book_laid : book.LaidOn (tiles side positive place) (lines W d).shape (lines W d).shape
  encoder_laid : encoder.LaidOn (tiles side positive place) (lines W d).shape
  decoder_laid : decoder.LaidOn (tiles side positive place) (lines W d).shape

/-- A reader laid out in the first segment is laid out on all tiles. -/
theorem reader_laid (hM : 0 < M) (e : S ↪ Fin M) {G : Alphabet Q} {ℓ : Lines G d}
    {u : Script G S S} (ht : u.Timed) (vote : Wire S Q → Q)
    (h : LaidOut ℓ.shape u (Set.range (cellSite 0 0 : Cell 1 M → Lattice d))
      (cellSite 0 0 ∘ fun i => (⟨0, one_pos⟩, e i)) (cellSite 0 0 ∘ fun i => (⟨0, one_pos⟩, e i))) :
    (Reader.ofVote u ht vote).LaidOn (tiles M hM e) ℓ.shape := by
  refine Reader.laidOn_of_origin hM e ?_
  rw [range_cellSite_one] at h
  refine laidOut_forget.mp ?_
  rw [Reader.ofVote_forget]
  refine h.congr ?_ ?_ <;>
  · funext i
    exact congrArg (fun y => stretch M y _) (shift_zero 0 0)

/-- Routed procedures for the gates form a book on the lattice. -/
theorem exists_book [Nonempty Q] [Nonempty S] (ha : 0 < Fintype.card W.arity) (hM : 0 < M)
    (e : S ↪ Fin M) {c : Coding Q S}
    {u : ∀ g : (Moves W (Fin (d + 1))).Symbol, (∀ μ, g ≠ drop W μ) →
      Script (alphabet W).clocked (grid ((Moves W (Fin (d + 1))).input g) S)
        (grid ((Moves W (Fin (d + 1))).output g) S)}
    (hu : ∀ g hg, ∀ n ≤ spread W, ∀ M, Branch (u g hg) n M →
      blocks M ∈ c.cut.through (Clean _) (Clean _) (alphabetSpace _ g))
    (z : ∀ g hg, ∃ z, Routed d ((lines W d).len g) M ((lines W d).dir g) (u g hg)
      (inputCell (lines W d) e g) (outputCell (lines W d) e g) t z) :
    ∃ P : Book (latticeAlphabet W d) S (t * (spread W * M)),
      P.LocalRule c.cut 1 ∧ P.Aligned (retained W (Fin (d + 1))) ∧ P.Schedule t (spread W * M) ∧
      P.LaidOn (tiles M hM e) (lines W d).shape (lines W d).shape := by
  choose z hz using z
  have hm (g hg) : (z g hg).events.length ≤ t * (spread W * M) :=
    (hz g hg).size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lines_len ha g).2))
  let P : Kept W (Fin (d + 1)) S (t * (spread W * M)) := fun g hg => Script.place (z g hg) (hm g hg)
  have hd (μ : Fin (d + 1)) :
      Nonempty (Dropped (lines W d).shape (P (wait W μ) (wait_ne μ))) := by
    refine exists_dropped ?_ ((waitsLast_place _).mpr ((hz _ _).tail ?_))
    · rintro μ p q o ⟨x, hp, _⟩
      exact ⟨x, hp, fun i => Empty.elim i⟩
    · exact ⟨((), Classical.arbitrary S)⟩
  let δ μ := (hd μ).some
  refine ⟨dropBook δ, ?_, dropBook_aligned δ, ?_, ?_⟩
  · refine dropBook_rule δ fun g hg a ha O hO => ?_
    let V := c.cut.through (Clean _) (Clean _) (alphabetSpace (Moves W (Fin (d + 1))) g)
    refine Script.path_place (z g hg) (hm g hg) (V := V.comap (blocksMap Q _ _ S)) ?_ a ha hO
    intro j hj O hO
    exact (hz g hg).operators (V := V.comap (blocksMap Q _ _ S))
      (fun j hj O hO => hu g hg j hj O hO) hj hO
  · refine dropBook_schedule δ fun g hg => ⟨Script.place_once _ _,
      (Script.place_timed _ _).mpr (hz g hg).timed, (Script.place_ticks _ _).trans (hz g hg).ticks,
      (Script.place_space _ _).trans_le ((hz g hg).space.trans ?_)⟩
    exact (Nat.mul_le_mul_right _ (lines_len ha g).2).trans
      (Nat.le_mul_of_pos_left _ (card_pos (lines W d) (lines_len ha g).1))
  · refine Book.laidOn_of_cell hM e fun g x => ?_
    exact dropBook_laid δ
      (R := fun g => Set.range (cellSite x ((lines W d).dir g) :
        Cell ((lines W d).len g) M → Lattice d))
      (p := fun g => cellSite x ((lines W d).dir g) ∘ (lines W d).cellInputs e g)
      (q := fun g => cellSite x ((lines W d).dir g) ∘ (lines W d).cellOutputs e g)
      (fun g hg => (laidOut_place _).mpr ((hz g hg).laid.cell_of_origin x))
      (fun _ => rfl) (fun _ => rfl) g

/-- Procedures that tolerate enough faults have a version on the lattice. -/
theorem exists_latticeCode [Nonempty Q] (hW : W.letters.Finite)
    (ha : 0 < Fintype.card W.arity)
    (hR : ∀ M, spread W ≤ M → ∀ n, 0 < n → ∀ μ, CellRouting W d n M μ)
    {c : Coding Q S} (h : ComputationCode.Tolerates W (spread W) S c) :
    Nonempty (LatticeCode W d c) := by
  classical
  obtain ⟨_, -, linear, recipe, ⟨v, vote, hv, hvote⟩, l, hl, hload⟩ := h
  let _ := ComputationCode.clockedFinite hW
  let _ : Finite (alphabet W).clocked.withSwap.Symbol :=
    inferInstanceAs (Finite ((alphabet W).clocked.Symbol ⊕ Unit))
  let _ : Fintype (Moves W (Fin (d + 1))).Symbol :=
    @Fintype.ofFinite _ (inferInstanceAs (Finite ((alphabet W).clocked.withSwap.Symbol × _)))
  let ok (g : (Moves W (Fin (d + 1))).Symbol) := ∀ μ, g ≠ drop W μ
  have hk (g : (Moves W (Fin (d + 1))).Symbol) (hg : ok g) :
      g.1 ≠ .inl (some Instruction.discard) := fun h => hg g.2 (Prod.ext h rfl)
  choose u ht hu using recipe
  let U (g : (Moves W (Fin (d + 1))).Symbol) (hg : ok g) := u g.1 (hk g hg)
  let σ (g : (Moves W (Fin (d + 1))).Symbol) : ℕ := if hg : ok g then (U g hg).space else 0
  let τ (g : (Moves W (Fin (d + 1))).Symbol) : ℕ :=
    if hg : ok g then (U g hg).events.length else 0
  obtain ⟨M, hM₁, hM₂, hM₃, hM₄, hM₅⟩ : ∃ M, spread W ≤ M ∧ Fintype.card S ≤ M ∧ v.space ≤ M ∧
      l.space ≤ M ∧ ∑ g, σ g ≤ M :=
    ⟨spread W + Fintype.card S + v.space + l.space + ∑ g, σ g, by omega, by omega, by omega,
      by omega, by omega⟩
  have hb : 1 ≤ spread W := (by decide : 1 ≤ 2).trans (le_max_right _ _)
  have hM : 0 < M := hb.trans hM₁
  let e : S ↪ Fin M := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hM₂)
  obtain ⟨C, hC⟩ := uniform_routing (hR M hM₁) (spread W)
  obtain ⟨T, hT, hT₁, hT₂, hT₃⟩ : ∃ T, 1 ≤ T ∧ C * (v.events.length + 1) ≤ T ∧
      C * (l.events.length + 1) ≤ T ∧ C * (∑ g, τ g + 1) ≤ T :=
    ⟨C * (v.events.length + 1) + C * (l.events.length + 1) + C * (∑ g, τ g + 1) + 1,
      by omega, by omega, by omega, by omega⟩
  obtain ⟨P, rule, aligned, sched, laid⟩ := exists_book ha hM e (u := U) (t := T)
    (fun g hg => hu g.1 (hk g hg)) (fun g hg => by
      refine hC _ (lines_len ha g).1 (lines_len ha g).2 _ _ ?_ _ _ _ ?_
      · have h₁ : (U g hg).space ≤ ∑ g, σ g := by
          have := single_le_sum (f := σ) (fun _ _ => Nat.zero_le _) (mem_univ g)
          rwa [show σ g = _ from dite_eq_left hg] at this
        exact (h₁.trans hM₅).trans (Nat.le_mul_of_pos_left _ (lines_len ha g).1)
      · have h₁ : (U g hg).events.length ≤ ∑ g, τ g := by
          have := single_le_sum (f := τ) (fun _ _ => Nat.zero_le _) (mem_univ g)
          rwa [show τ g = _ from dite_eq_left hg] at this
        exact (Nat.mul_le_mul_left C (Nat.succ_le_succ h₁)).trans hT₃)
  let f : S ↪ Cell 1 M :=
    ⟨fun i => (⟨0, one_pos⟩, e i), fun i j h => e.injective (congrArg Prod.snd h)⟩
  obtain ⟨y, hy⟩ := hC 1 one_pos hb 0 v (by rwa [one_mul]) f f T hT₁
  obtain ⟨x, hx⟩ := hC 1 one_pos hb 0 l (by rwa [one_mul]) f f T hT₂
  let m := T * (spread W * M)
  let N := m + (Reader.slots y 0 + Reader.slots x 0) + 1
  let i₀ : Fin m ↪ Fin N := widen (by omega)
  let i₁ : Fin (Reader.slots y 0) ↪ Fin N := widen (by omega)
  let i₂ : Fin (Reader.slots x 0) ↪ Fin N := widen (by omega)
  exact ⟨{
    side := M
    positive := hM
    place := e
    slots := N
    slots_pos := Nat.succ_pos _
    time := T
    time_pos := hT
    space := spread W * M
    space_pos := Nat.mul_pos hb hM
    book := P.widen i₀
    encoder := (Reader.ofVote x hx.timed fun _ => Classical.arbitrary Q).widen i₂
    decoder := (Reader.ofVote y hy.timed vote).widen i₁
    rule := Book.LocalRule.widen i₀ rule
    writes := Reader.Writes.widen i₂ (Reader.ofVote_writes linear (hx.supplies linear hload))
    correct := Reader.Correct.widen i₁ (Reader.ofVote_correct (hy.votes hvote))
    aligned := Book.Aligned.widen i₀ aligned
    schedule := Book.Schedule.widen i₀ sched
    book_laid := fun g p q hg hp hq => (laidOut_index _).mpr (laid g p q hg hp hq)
    encoder_laid := fun j => (laidOut_index _).mpr (reader_laid hM e hx.timed _ hx.laid j)
    decoder_laid := fun j => (laidOut_index _).mpr (reader_laid hM e hy.timed _ hy.laid j) }⟩

end Lattice

end

end FTQCLean.AharonovBenOr.LevelReduction
