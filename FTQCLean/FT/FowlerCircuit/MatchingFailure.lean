/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two

/-!
# Failure of minimum-weight matching produces a half-faulty crossing path

In the matching graph of a surface code (Fowler `1206.0800`, p. 2) the vertices are the possible
detection events together with boundary vertices, and the *lines* join the detection events that a
single error can trigger. A set `E` of errors on lines has a *syndrome*, the parity of the number of
lines of `E` at every detection vertex, and it flips the logical readout according to the parity of
the number of its line ends on the left boundary. A minimum-weight matching decoder returns a set of
lines of least cardinality with the observed syndrome.

If the decoder flips the logical readout the wrong way, then `E` and the correction together contain
a simple path of lines from the left boundary to the right boundary, and at least half of the lines
of this path belong to `E`. This is the first step of the counting argument of Fowler.

## Main definitions

* `Fowler.lineInc ends e v`: the parity of the ends of the line `e` at the vertex `v`.
* `Fowler.lineSyndrome`, `Fowler.leftParity`: the syndrome and the logical flip of a set of lines.
* `Fowler.IsMinWeightMatching`: decoders returning a least set of lines with the given syndrome.
* `Fowler.IsCrossing`: simple paths of lines from the left to the right boundary.

## Main results

* `Fowler.exists_isMinWeightMatching`: such decoders exist.
* `Fowler.exists_isCrossing_of_leftParity_ne_zero`: a set of lines without syndrome and with odd
  left parity contains a crossing.
* `Fowler.IsMinWeightMatching.exists_halfFaulty_crossing`: a decoding failure forces a crossing of
  which at least half of the lines carry an error.
-/

open Finset

namespace Fowler

variable {W Line D : Type*} [Fintype W] [DecidableEq W]

/-- The parity of the number of ends of the line `e` at the vertex `v`. -/
def lineInc (ends : Line → W × W) (e : Line) (v : W) : F2 :=
  (if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0)

/-- The syndrome of a set of lines: the parity of the number of line ends at every detection
vertex `vtx d`. -/
def lineSyndrome (ends : Line → W × W) (vtx : D → W) (E : Finset Line) : D → F2 :=
  fun d => ∑ e ∈ E, lineInc ends e (vtx d)

/-- The parity of the number of line ends on the left boundary. -/
def leftParity (ends : Line → W × W) (left : W → Prop) [DecidablePred left] (E : Finset Line) :
    F2 :=
  ∑ e ∈ E, ∑ v with left v, lineInc ends e v

/-- `dec` is a **minimum-weight matching decoder**: on the syndrome of any set `E` of lines it
returns a set of lines with the same syndrome and with at most as many lines as `E`. (Joining the
matched detection events by shortest paths of lines gives such a set.) -/
def IsMinWeightMatching (ends : Line → W × W) (vtx : D → W) (dec : (D → F2) → Finset Line) :
    Prop :=
  ∀ E : Finset Line, lineSyndrome ends vtx (dec (lineSyndrome ends vtx E)) =
      lineSyndrome ends vtx E ∧ (dec (lineSyndrome ends vtx E)).card ≤ E.card

omit [Fintype W] in
/-- Minimum-weight matching decoders exist. -/
theorem exists_isMinWeightMatching (ends : Line → W × W) (vtx : D → W) :
    ∃ dec : (D → F2) → Finset Line, IsMinWeightMatching ends vtx dec := by
  classical
  have key : ∀ σ : D → F2, ∃ M : Finset Line, ∀ E, lineSyndrome ends vtx E = σ →
      lineSyndrome ends vtx M = σ ∧ M.card ≤ E.card := by
    intro σ
    by_cases h : ∃ E, lineSyndrome ends vtx E = σ
    · obtain ⟨E₀, h₀⟩ := h
      let S : Set ℕ := {n | ∃ E : Finset Line, lineSyndrome ends vtx E = σ ∧ E.card = n}
      have hS : S.Nonempty := ⟨_, E₀, h₀, rfl⟩
      obtain ⟨M, hM, hc⟩ := Nat.sInf_mem hS
      exact ⟨M, fun E hE => ⟨hM, hc ▸ Nat.sInf_le ⟨E, hE, rfl⟩⟩⟩
    · exact ⟨∅, fun E hE => absurd ⟨E, hE⟩ h⟩
  choose dec hdec using key
  exact ⟨dec, fun E => hdec _ E rfl⟩

/-- A **crossing** of length `m`: a simple path `v 0, …, v m` from a left to a right boundary vertex
whose steps are the lines `e 0, …, e (m - 1)`. -/
structure IsCrossing (ends : Line → W × W) (left right : W → Prop) {m : ℕ} (v : Fin (m + 1) → W)
    (e : Fin m → Line) : Prop where
  /-- The path starts on the left boundary. -/
  left_first : left (v 0)
  /-- The path ends on the right boundary. -/
  right_last : right (v (Fin.last m))
  /-- The path is simple. -/
  injective : Function.Injective v
  /-- Every step is along a line. -/
  step : ∀ i, s((ends (e i)).1, (ends (e i)).2) = s(v i.castSucc, v i.succ)

section Lines

omit [Fintype W]

variable {ends : Line → W × W} {left right : W → Prop} {m : ℕ} {v : Fin (m + 1) → W}
  {e : Fin m → Line}

omit [DecidableEq W] in
/-- The lines of a crossing are distinct. -/
theorem IsCrossing.injective_line (h : IsCrossing ends left right v e) : Function.Injective e := by
  intro i j hij
  have h1 := (h.step i).symm.trans ((congrArg (fun l => s((ends l).1, (ends l).2)) hij).trans
    (h.step j))
  rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨h2, h3⟩
  · have h4 := h.injective h2
    simpa using h4
  · have hi := congrArg Fin.val (h.injective h2)
    have hj := congrArg Fin.val (h.injective h3)
    simp only [Fin.val_castSucc, Fin.val_succ] at hi hj
    omega

theorem lineInc_eq_of_sym2 {l : Line} {a b : W} (h : s((ends l).1, (ends l).2) = s(a, b)) (x : W) :
    lineInc ends l x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lineInc, h1, h2]
  · rw [lineInc, h1, h2, add_comm]

/-- The ends of the lines of a crossing cancel except at the two ends of the path. -/
theorem IsCrossing.sum_lineInc [DecidableEq Line] (h : IsCrossing ends left right v e) (x : W) :
    ∑ l ∈ univ.image e, lineInc ends l x =
      (if v 0 = x then 1 else 0) + (if v (Fin.last m) = x then 1 else 0) := by
  rw [sum_image fun i _ j _ hij => h.injective_line hij]
  simp only [lineInc_eq_of_sym2 (h.step _), sum_add_distrib]
  have h1 := Fin.sum_univ_succ (fun i : Fin (m + 1) => if v i = x then (1 : F2) else 0)
  have h2 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) => if v i = x then (1 : F2) else 0)
  have h3 := h1.symm.trans h2
  generalize (∑ i : Fin m, if v i.castSucc = x then (1 : F2) else 0) = A at *
  generalize (∑ i : Fin m, if v i.succ = x then (1 : F2) else 0) = B at *
  generalize (if v 0 = x then (1 : F2) else 0) = a at *
  generalize (if v (Fin.last m) = x then (1 : F2) else 0) = b at *
  have h4 : A = a + B + b := by rw [h3, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h4, add_right_comm a B b, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Lines

/-- **A set of lines without syndrome and with odd left parity contains a crossing.** Otherwise the
vertices connected to the left boundary contain no right boundary vertex; counting line ends in this
set of vertices, each line has none or both of its ends there, while the detection vertices
contribute nothing, so the left parity would vanish. -/
theorem exists_isCrossing_of_leftParity_ne_zero {ends : Line → W × W} {vtx : D → W}
    {left right : W → Prop} [DecidablePred left]
    (hcov : ∀ v, left v ∨ right v ∨ ∃ d, vtx d = v) {E : Finset Line}
    (hsyn : lineSyndrome ends vtx E = 0) (hodd : leftParity ends left E ≠ 0) :
    ∃ (m : ℕ) (v : Fin (m + 1) → W) (e : Fin m → Line),
      IsCrossing ends left right v e ∧ ∀ i, e i ∈ E := by
  classical
  let G : SimpleGraph W := SimpleGraph.fromRel fun u v => ∃ l ∈ E, ends l = (u, v)
  by_cases hreach : ∃ a b, left a ∧ right b ∧ G.Reachable a b
  · obtain ⟨a, b, ha, hb, ⟨p⟩⟩ := hreach
    obtain ⟨q, hq⟩ : ∃ q : G.Walk a b, q.IsPath := ⟨p.toPath, p.toPath.property⟩
    have hadj : ∀ i : Fin q.length, ∃ l ∈ E, s((ends l).1, (ends l).2) =
        s(q.getVert i, q.getVert (i + 1)) := by
      intro i
      have h := q.adj_getVert_succ i.isLt
      rw [SimpleGraph.fromRel_adj] at h
      rcases h.2 with ⟨l, hl, hls⟩ | ⟨l, hl, hls⟩
      · exact ⟨l, hl, by rw [hls]⟩
      · exact ⟨l, hl, by rw [hls, Sym2.eq_swap]⟩
    choose e he hes using hadj
    refine ⟨q.length, fun i => q.getVert i, e, ⟨?_, ?_, ?_, ?_⟩, he⟩
    · simpa using ha
    · simpa using hb
    · intro i j hij
      exact Fin.ext (hq.getVert_injOn (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 j.isLt) hij)
    · intro i
      simpa using hes i
  · exfalso
    apply hodd
    let K : Finset W := univ.filter fun v => ∃ a, left a ∧ G.Reachable a v
    have h1 : ∑ v ∈ K, ∑ l ∈ E, lineInc ends l v = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun l hl => ?_
      have hiff : (ends l).1 ∈ K ↔ (ends l).2 ∈ K := by
        by_cases heq : (ends l).1 = (ends l).2
        · rw [heq]
        · have hG : G.Adj (ends l).1 (ends l).2 :=
            (SimpleGraph.fromRel_adj _ _ _).2 ⟨heq, Or.inl ⟨l, hl, rfl⟩⟩
          simp only [K, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.trans hG.reachable⟩,
            fun ⟨a, ha, h⟩ => ⟨a, ha, h.trans hG.symm.reachable⟩⟩
      simp only [lineInc, sum_add_distrib, sum_ite_eq]
      by_cases hK : (ends l).1 ∈ K
      · rw [ite_eq_left hK, ite_eq_left (hiff.1 hK), CharTwo.add_self_eq_zero]
      · rw [ite_eq_right hK, ite_eq_right (fun h => hK (hiff.2 h)), add_zero]
    have h2 : ∑ v ∈ K, ∑ l ∈ E, lineInc ends l v =
        ∑ v with left v, ∑ l ∈ E, lineInc ends l v := by
      symm
      refine sum_subset (fun v hv => ?_) fun v hv hnl => ?_
      · simp only [K, mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨v, hv, SimpleGraph.Reachable.refl v⟩
      · simp only [K, mem_filter, mem_univ, true_and] at hv hnl
        obtain ⟨a, ha, hav⟩ := hv
        rcases hcov v with h | h | ⟨d, rfl⟩
        · exact absurd h hnl
        · exact absurd ⟨a, v, ha, h, hav⟩ hreach
        · exact congrFun hsyn d
    rw [leftParity, sum_comm, ← h2, h1]

section Decoding

omit [Fintype W]

variable [DecidableEq Line]

/-- Sums over a symmetric difference in characteristic two. -/
theorem sum_symmDiff_F2 (f : Line → F2) (A B : Finset Line) :
    ∑ l ∈ symmDiff A B, f l = ∑ l ∈ A, f l + ∑ l ∈ B, f l := by
  have h1 := sum_sdiff (f := f) (inter_subset_left : A ∩ B ⊆ A)
  have h2 := sum_sdiff (f := f) (inter_subset_right : A ∩ B ⊆ B)
  rw [symmDiff_def, sum_union disjoint_sdiff_sdiff, ← h1, ← h2,
    sdiff_inter_self_left, sdiff_inter_self_right]
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

theorem lineSyndrome_symmDiff (ends : Line → W × W) (vtx : D → W) (A B : Finset Line) :
    lineSyndrome ends vtx (symmDiff A B) = lineSyndrome ends vtx A + lineSyndrome ends vtx B := by
  funext d
  exact sum_symmDiff_F2 _ A B

end Decoding

theorem leftParity_symmDiff [DecidableEq Line] (ends : Line → W × W) (left : W → Prop)
    [DecidablePred left] (A B : Finset Line) :
    leftParity ends left (symmDiff A B) = leftParity ends left A + leftParity ends left B :=
  sum_symmDiff_F2 _ A B

/-- **A failure of minimum-weight matching forces a half-faulty crossing** (Fowler `1206.0800`,
p. 3): if the errors sit on the lines `E` and the correction has a different left parity, then some
crossing of length `m` satisfies `m ≤ 2 |P ∩ E|`, where `P` is its set of lines. -/
theorem IsMinWeightMatching.exists_halfFaulty_crossing [DecidableEq Line] {ends : Line → W × W}
    {vtx : D → W} {left right : W → Prop} [DecidablePred left]
    {dec : (D → F2) → Finset Line} (hdec : IsMinWeightMatching ends vtx dec)
    (hcov : ∀ v, left v ∨ right v ∨ ∃ d, vtx d = v) (hl : ∀ d, ¬ left (vtx d))
    (hr : ∀ d, ¬ right (vtx d)) (E : Finset Line)
    (hfail : leftParity ends left (dec (lineSyndrome ends vtx E)) ≠ leftParity ends left E) :
    ∃ (m : ℕ) (v : Fin (m + 1) → W) (e : Fin m → Line),
      IsCrossing ends left right v e ∧ m ≤ 2 * (univ.image e ∩ E).card := by
  obtain ⟨hs, hc⟩ := hdec E
  set M := dec (lineSyndrome ends vtx E)
  obtain ⟨m, v, e, hcr, hsub⟩ := exists_isCrossing_of_leftParity_ne_zero (left := left)
    (right := right) hcov (E := symmDiff M E) (ends := ends) (vtx := vtx)
    (by rw [lineSyndrome_symmDiff, hs]; funext d; exact CharTwo.add_self_eq_zero _)
    (by
      rw [leftParity_symmDiff]
      intro h
      exact hfail (CharTwo.add_eq_zero.1 h))
  refine ⟨m, v, e, hcr, ?_⟩
  set P := univ.image e
  have hPcard : P.card = m := by
    rw [card_image_of_injective _ hcr.injective_line, card_univ, Fintype.card_fin]
  have hPsyn : lineSyndrome ends vtx P = 0 := by
    funext d
    change ∑ l ∈ univ.image e, lineInc ends l (vtx d) = 0
    rw [hcr.sum_lineInc, ite_eq_right fun h : v 0 = vtx d => hl d (h ▸ hcr.left_first),
      ite_eq_right fun h : v (Fin.last m) = vtx d => hr d (h ▸ hcr.right_last), add_zero]
  have hPsub : P ⊆ symmDiff M E := by
    intro l hl
    obtain ⟨i, -, rfl⟩ := mem_image.1 hl
    exact hsub i
  have hle : M.card ≤ (symmDiff M P).card := by
    have h := (hdec (symmDiff M P)).2
    rwa [lineSyndrome_symmDiff, hPsyn, add_zero, hs] at h
  have h1 : (symmDiff M P).card = (M \ P).card + (P \ M).card := by
    rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := card_sdiff_add_card_inter M P
  have h3 := card_sdiff_add_card_inter P M
  have h4 : (P \ M).card ≤ (P ∩ E).card := by
    refine card_le_card fun l hl' => ?_
    obtain ⟨hlP, hlM⟩ := mem_sdiff.1 hl'
    rcases mem_symmDiff.1 (hPsub hlP) with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hlM
    · exact mem_inter.2 ⟨hlP, h⟩
  rw [inter_comm P M] at h3
  omega

end Fowler
