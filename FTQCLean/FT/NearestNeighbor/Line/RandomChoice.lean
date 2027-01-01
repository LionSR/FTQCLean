/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Line.RandomGadget
/-!
# A free column, row and round in every good extended rectangle

Gottesman, Section 15.8.3 (Lemma 15.7) with Definitions 14.2 and 14.3, for the distance-5
Bacon–Shor code. The Gram form of Lemma 14.5 compares two fault paths. If both leave the
extended rectangle of a location good (at most two faults each, after the truncation of
Procedure 14.1), the rectangle contains at most four faulty locations of the two paths
together. Each acts on at most one data qubit of a block, so one of the five columns and one
of the five rows of the block contain no such qubit, and one of the nine rounds of an EC
gadget between two good rectangles contains no faulty location. The lift of a spacetime
stabilizer uses the bare logical operators on these columns and rows and changes them in
these rounds.

## Main definitions

* `BS5Line.LineOK C Ψ S cl sw`: the columns and rows `cl` of the locations and the rounds `sw`
  of the links are free of the locations of `S`, outside the locations of `Ψ`.

## Main statements

* `BS5Line.exists_off_of_card_le`, `BS5Line.exists_round_of_card_le`: the two countings.
* `BS5Line.exists_lineOK`: free columns, rows and rounds exist for two fault paths whose bad
  locations lie in `Ψ`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 14.1 (Definitions 14.2, 14.3, Procedure 14.1),
Section 15.2.2 (p. 284).
-/

open Finset BS5Tower
open CSSTower (Op Lnk Circuit wir)

namespace BS5Line

/-- **Four positions leave a column and a row free**: at most four positions of the `5 × 5`
block all lie off some column and row. -/
theorem exists_off_of_card_le (T : Finset Pos) (hT : T.card ≤ 4) :
    ∃ cr : Fin 5 × Fin 5, ∀ p ∈ T, Off p cr := by
  have h5 : ∀ f : Pos → Fin 5, (T.image f).card < (univ : Finset (Fin 5)).card := fun f => by
    simpa using card_image_le.trans_lt (hT.trans_lt (by norm_num))
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (h5 Prod.snd)
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card (h5 Prod.fst)
  exact ⟨(c, r), fun p hp => ⟨fun h => hc (mem_image.mpr ⟨p, hp, h⟩),
    fun h => hr (mem_image.mpr ⟨p, hp, h⟩)⟩⟩

/-- **Four locations leave a round free**: at most four locations of an EC gadget all lie
outside some round. -/
theorem exists_round_of_card_le (T : Finset ELab) (hT : T.card ≤ 4) :
    ∃ ρ : Fin 9, ∀ e ∈ T, e.1.1 ≠ ρ := by
  have h9 : (T.image fun e : ELab => e.1.1).card < (univ : Finset (Fin 9)).card := by
    simpa using card_image_le.trans_lt (hT.trans_lt (by norm_num))
  obtain ⟨ρ, -, hρ⟩ := exists_mem_notMem_of_card_lt_card h9
  exact ⟨ρ, fun e he h => hρ (mem_image.mpr ⟨e, he, h⟩)⟩

section DataPos

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The data position of a location of `FT(C)`**: the position `p` for the location `p` of the
transversal gadget of a location, the first and the second qubit of a check for its two
`CNOT`s, and none for the preparation and the measurement of the ancilla of a check. A
location of `FT(C)` acts on the data qubits of its blocks at this position only. -/
def dataPos : Site P → Option Pos
  | Sum.inl (_, (ch, i)) => if i = 1 then some (p1 ch) else if i = 2 then some (p2 ch) else none
  | Sum.inr ⟨_, p⟩ => some p

/-- The location `p` of a transversal gadget acts at the position `p`. -/
theorem dataPos_gs (l : L) (p : Pos) : dataPos (gs P l p) = some p := rfl

/-- The first `CNOT` of a check acts at its first qubit. -/
theorem dataPos_es_one (k : Lnk P) (ch : Chk) : dataPos (es P k (ch, 1)) = some (p1 ch) := rfl

/-- The second `CNOT` of a check acts at its second qubit. -/
theorem dataPos_es_two (k : Lnk P) (ch : Chk) : dataPos (es P k (ch, 2)) = some (p2 ch) := rfl

/-- **At most one data position per location**: a set of locations of `FT(C)` has at most as
many data positions as elements. -/
theorem card_biUnion_dataPos_le (F : Finset (Site P)) :
    (F.biUnion fun s => (dataPos s).toFinset).card ≤ F.card :=
  (card_biUnion_le_card_mul F _ 1 fun s _ => by cases dataPos s <;> simp).trans_eq (mul_one _)

end DataPos

variable {Out : Type}

/-- **Free columns, rows and rounds.** For a set `Ψ` of locations of `C` and a set `S` of
locations of `FT(C)`: outside `Ψ`, the locations of `S` in the gadget of `l` lie off the column
and row `cl l`; in the EC gadget of a link `k` between two locations outside `Ψ`, the round
`sw k` contains no location of `S`, the `CNOT`s of `S` in the earlier rounds act on data qubits
off the column and row of the producer of `k`, and those in the later rounds on data qubits off
the column and row of its consumer. -/
structure LineOK (C : Circuit Out) [DecidableEq (Site C.prog)] (Ψ : Finset C.L)
    (S : Finset (Site C.prog)) (cl : C.L → Fin 5 × Fin 5) (sw : Lnk C.prog → Fin 9) : Prop where
  /-- The gadget of a location outside `Ψ`. -/
  gad : ∀ l, l ∉ Ψ → ∀ p, gs C.prog l p ∈ S → Off p (cl l)
  /-- The round where the column and the row are changed. -/
  free : ∀ k, (wir C.nodup).prod k ∉ Ψ → (wir C.nodup).cons k ∉ Ψ →
    ∀ e : ELab, e.1.1 = sw k → es C.prog k e ∉ S
  /-- The earlier rounds. -/
  before : ∀ k, (wir C.nodup).prod k ∉ Ψ → (wir C.nodup).cons k ∉ Ψ → ∀ ch : Chk, ch.1 < sw k →
    (es C.prog k (ch, 1) ∈ S → Off (p1 ch) (cl ((wir C.nodup).prod k))) ∧
      (es C.prog k (ch, 2) ∈ S → Off (p2 ch) (cl ((wir C.nodup).prod k)))
  /-- The later rounds. -/
  after : ∀ k, (wir C.nodup).prod k ∉ Ψ → (wir C.nodup).cons k ∉ Ψ → ∀ ch : Chk, sw k < ch.1 →
    (es C.prog k (ch, 1) ∈ S → Off (p1 ch) (cl ((wir C.nodup).cons k))) ∧
      (es C.prog k (ch, 2) ∈ S → Off (p2 ch) (cl ((wir C.nodup).cons k)))

/-- **Free columns, rows and rounds exist** (Gottesman, Section 15.8.3, the counting of
Lemma 15.7 for two fault paths): if the bad locations of the fault paths `A` and `A'` of
`FT(C)` (Procedure 14.1 with `t = 2`) lie in `Ψ`, every location outside `Ψ` has a column and
a row, and every link between two such locations a round, free of `A ∪ A'`. -/
theorem exists_lineOK (C : Circuit Out) [DecidableEq (Site C.prog)] (Ψ : Finset C.L)
    (A A' : Finset (Site C.prog))
    (h : (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A ∪
      (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A' ⊆ Ψ) :
    ∃ (cl : C.L → Fin 5 × Fin 5) (sw : Lnk C.prog → Fin 9), LineOK C Ψ (A ∪ A') cl sw := by
  set W := wir C.nodup
  -- the faults of the two paths in the exRec of `l`, truncated as Procedure 14.1 decides
  set F : C.L → Finset (Site C.prog) := fun l =>
    W.faultsIn A l (W.cutOf 2 A l) ∪ W.faultsIn A' l (W.cutOf 2 A' l)
  have hgood : ∀ l, l ∉ Ψ → (F l).card ≤ 4 := fun l hl =>
    (card_union_le _ _).trans (add_le_add
      (W.card_faultsIn_le_of_notMem_bad fun h' => hl (h (mem_union_left _ h')))
      (W.card_faultsIn_le_of_notMem_bad fun h' => hl (h (mem_union_right _ h'))))
  have hmem : ∀ l x, x ∈ A ∪ A' → W.inExRec l (W.cutOf 2 A l) x = true →
      W.inExRec l (W.cutOf 2 A' l) x = true → x ∈ F l := fun l x hx h1 h2 => by
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩)
  have hcut : ∀ (Φ : Finset (Site C.prog)) k, W.cons k ∉ W.bad 2 Φ →
      W.cutOf 2 Φ (W.prod k) k = false := fun Φ k hk => by
    simp only [DagExRec.Wiring.cutOf]
    rw [W.cutBy_of_prod_eq rfl]
    exact Bool.eq_false_iff.mpr fun h' => hk (W.mem_badBy_iff_flagBy.mpr h')
  have hcl : ∀ l, ∃ cr, l ∉ Ψ → ∀ s ∈ F l, ∀ p, dataPos s = some p → Off p cr := fun l => by
    by_cases hl : l ∈ Ψ
    · exact ⟨(0, 0), fun h' => absurd hl h'⟩
    obtain ⟨cr, hcr⟩ :=
      exists_off_of_card_le _ ((card_biUnion_dataPos_le (F l)).trans (hgood l hl))
    exact ⟨cr, fun _ s hs p hp => hcr p (mem_biUnion.mpr ⟨s, hs, by simp [hp]⟩)⟩
  choose cl hcl using hcl
  have hcons : ∀ k e, es C.prog k e ∈ A ∪ A' → es C.prog k e ∈ F (W.cons k) :=
    fun k e hS => hmem _ _ hS ((W.inExRec_ec _ _ k e).mpr (Or.inl rfl))
      ((W.inExRec_ec _ _ k e).mpr (Or.inl rfl))
  have hsw : ∀ k, ∃ ρ : Fin 9, W.cons k ∉ Ψ → ∀ e : ELab, e.1.1 = ρ → es C.prog k e ∉ A ∪ A' :=
    fun k => by
    by_cases hk : W.cons k ∈ Ψ
    · exact ⟨0, fun h' => absurd hk h'⟩
    have hU : ((F (W.cons k)).preimage (es C.prog k) (es_injective C.prog k).injOn).card ≤ 4 :=
      (card_le_card_of_injOn (es C.prog k) (fun e he => mem_preimage.mp (mem_coe.mp he))
        (es_injective C.prog k).injOn).trans (hgood _ hk)
    obtain ⟨ρ, hρ⟩ := exists_round_of_card_le _ hU
    exact ⟨ρ, fun _ e he hS => hρ e (mem_preimage.mpr (hcons k e hS)) he⟩
  choose sw hsw using hsw
  have hprod : ∀ k e, W.cons k ∉ Ψ → es C.prog k e ∈ A ∪ A' → es C.prog k e ∈ F (W.prod k) :=
    fun k e hk hS => hmem _ _ hS
      ((W.inExRec_ec _ _ k e).mpr
        (Or.inr ⟨rfl, hcut A k fun h' => hk (h (mem_union_left _ h'))⟩))
      ((W.inExRec_ec _ _ k e).mpr
        (Or.inr ⟨rfl, hcut A' k fun h' => hk (h (mem_union_right _ h'))⟩))
  refine ⟨cl, sw, ⟨fun l hl p hp => ?_, fun k _ hk => hsw k hk, fun k hp hk ch _ => ?_,
    fun k _ hk ch _ => ?_⟩⟩
  · exact hcl l hl _ (hmem _ _ hp ((W.inExRec_gad (Lg := fun _ => Pos) _ _ l p).mpr rfl)
      ((W.inExRec_gad (Lg := fun _ => Pos) _ _ l p).mpr rfl)) p (dataPos_gs l p)
  · exact ⟨fun hS => hcl _ hp _ (hprod k _ hk hS) _ (dataPos_es_one k ch),
      fun hS => hcl _ hp _ (hprod k _ hk hS) _ (dataPos_es_two k ch)⟩
  · exact ⟨fun hS => hcl _ hk _ (hcons k _ hS) _ (dataPos_es_one k ch),
      fun hS => hcl _ hk _ (hcons k _ hS) _ (dataPos_es_two k ch)⟩

end BS5Line
