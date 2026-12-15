/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet
import FTQCSkel.FT.Universal.LinBook

/-!
# Circuits in time steps over a gate set, compiled into words in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (a circuit
is a sequence of time steps; a qubit not acted on at a step carries a wait location), Theorem
10.4 (an ideal circuit of `T` locations, wait locations included) and Section 15.1.1 (gates
outside the gate set are compiled by the Solovay–Kitaev theorem).

A circuit in time steps is the list of the instructions of every step, with the qubits
`foot a` of every instruction; the instructions of one step act on disjoint qubits. Its
number of locations `sizeT foot c` counts its instructions, a preparation and a final
measurement per qubit, and the wait locations of every qubit at the steps between two of its
locations at which it is idle; a qubit carries no location before its first instruction or
after its last one, where its preparation and its measurement can be placed.

A circuit over a finite gate set is compiled gate by gate: every gate `g` has a Clifford + `T`
word of length at most `L`, moved onto the qubits of the gate (`rmap`), and the gate `j` of the
word of a gate of the step `t` runs at the step `t L + j`. The result is a word in time steps
whose size `wsize` is `O(L T)`.

## Main definitions

* `FProg.stepsOn`, `FProg.waitsOn`, `FProg.sizeT`, `FProg.LayersDisj`: circuits in time steps.
* `FProg.gFoot`: the qubits of a gate of a circuit over a gate set.
* `FProg.rmap`, `FProg.layerWord`, `FProg.layerSched`: the compiled word in time steps.

## Main statements

* `FProg.wSched_layerSched`, `FProg.wsize_layerSched_le`: the compiled word in time steps.
* `FProg.exists_word_sched`: compilation of a circuit in time steps over a finite gate set.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open MagicRealize

/-! ### Circuits in time steps -/

section Layers

variable {α ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The steps at which the qubit `q` is used** in the circuit in time steps `c` (the
instructions of every step), the instruction `a` using the qubits `foot a`. -/
def stepsOn (foot : α → Finset ι) (c : List (List α)) (q : ι) : Finset ℕ :=
  (range c.length).filter fun t => ∃ a ∈ c.getD t [], q ∈ foot a

/-- **The wait locations of the qubit `q`** (Definition 10.1, item 3): the steps between two
steps using `q` at which `q` is not used. -/
def waitsOn (foot : α → Finset ι) (c : List (List α)) (q : ι) : ℕ :=
  ((range c.length).filter fun t => t ∉ stepsOn foot c q ∧
    (∃ t₁ ∈ stepsOn foot c q, t₁ < t) ∧ ∃ t₂ ∈ stepsOn foot c q, t < t₂).card

/-- **The number of locations of a circuit in time steps** (Definition 10.1): its
instructions, the preparation and the final measurement of every qubit, and the wait
locations. -/
def sizeT (foot : α → Finset ι) (c : List (List α)) : ℕ :=
  c.flatten.length + 2 * Fintype.card ι + ∑ q, waitsOn foot c q

/-- **The instructions of one step act on disjoint qubits** (Definition 10.1). -/
def LayersDisj (foot : α → Finset ι) (c : List (List α)) : Prop :=
  ∀ L ∈ c, L.Pairwise fun a b => Disjoint (foot a) (foot b)

omit [Fintype ι] [DecidableEq ι] in
/-- The lengths of the members of a list of lists add up to the length of its concatenation. -/
theorem sum_range_length_getD (c : List (List α)) :
    ∑ t ∈ range c.length, (c.getD t []).length = c.flatten.length := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.flatten_cons, List.length_append, ← ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    omega

omit [Fintype ι] in
/-- **The steps from one use of a qubit to another** are uses of the qubit or wait locations of
it. -/
theorem le_card_stepsOn_add_waitsOn {foot : α → Finset ι} {c : List (List α)} {q : ι}
    {t₁ t₂ : ℕ} (h₁ : t₁ ∈ stepsOn foot c q) (h₂ : t₂ ∈ stepsOn foot c q) :
    t₂ + 1 - t₁ ≤ (stepsOn foot c q).card + waitsOn foot c q := by
  rw [← Nat.card_Icc, waitsOn]
  refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
  by_cases hs : t ∈ stepsOn foot c q
  · exact Finset.mem_union_left _ hs
  · have hlt : t₂ < c.length := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have h1 : t₁ ≠ t := fun h => hs (h ▸ h₁)
    have h2 : t ≠ t₂ := fun h => hs (h ▸ h₂)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs,
      ⟨t₁, h₁, by omega⟩, t₂, h₂, by omega⟩)

/-- The qubits used by a list of instructions, each acting on at most `A` qubits, are at most
`A` times as many as the instructions. -/
theorem card_filter_exists_mem_le (foot : α → Finset ι) {A : ℕ} (hA : ∀ a, (foot a).card ≤ A)
    (l : List α) : (univ.filter fun q => ∃ a ∈ l, q ∈ foot a).card ≤ A * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    calc _ ≤ (foot a ∪ univ.filter fun q => ∃ b ∈ l, q ∈ foot b).card := by
          refine Finset.card_le_card fun q hq => ?_
          obtain ⟨b, hb, hqb⟩ := (Finset.mem_filter.mp hq).2
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Finset.mem_union_left _ hqb
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, hqb⟩)
      _ ≤ A + A * l.length := (Finset.card_union_le _ _).trans (Nat.add_le_add (hA a) ih)
      _ = A * (a :: l).length := by rw [List.length_cons]; ring

/-- **The uses of the qubits** are at most `A` times the instructions of the circuit when every
instruction acts on at most `A` qubits. -/
theorem sum_card_stepsOn_le (foot : α → Finset ι) (c : List (List α)) {A : ℕ}
    (hA : ∀ a, (foot a).card ≤ A) :
    ∑ q, (stepsOn foot c q).card ≤ A * c.flatten.length := by
  calc ∑ q, (stepsOn foot c q).card
      = ∑ t ∈ range c.length, (univ.filter fun q => ∃ a ∈ c.getD t [], q ∈ foot a).card := by
        simp only [stepsOn, Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ t ∈ range c.length, A * (c.getD t []).length :=
        Finset.sum_le_sum fun t _ => card_filter_exists_mem_le foot hA _
    _ = A * c.flatten.length := by rw [← Finset.mul_sum, sum_range_length_getD]

end Layers

/-! ### Compilation gate by gate -/

section Compile

variable {G : Type} {κ : G → Type} [∀ g, Fintype (κ g)] {ι : Type}

/-- **The qubits of a gate of a circuit over a gate set.** -/
def gFoot (x : Σ g, κ g ↪ ι) : Finset ι :=
  univ.map x.2

/-- **A gate of a word moved along an embedding of the qubits.** -/
def rmap {K : Type} (e : K ↪ ι) : RGate K → RGate ι
  | .had j => .had (e j)
  | .t j => .t (e j)
  | .tdg j => .tdg (e j)
  | .cx c u h => .cx (e c) (e u) (e.injective.ne h)

omit [∀ g, Fintype (κ g)] in
/-- The qubits of a moved gate. -/
theorem gateQs_rmap {K : Type} (e : K ↪ ι) (a : RGate K) :
    gateQs (rmap e a) = (gateQs a).map e := by
  cases a <;> rfl

omit [∀ g, Fintype (κ g)] in
/-- **The matrix of a moved gate** is the matrix of the gate on the image of the embedding. -/
theorem mat_rmap [Fintype ι] [DecidableEq ι] {K : Type} [Fintype K] [DecidableEq K] (e : K ↪ ι)
    (a : RGate K) :
    (rmap e a).mat = CompilingEmbedded.embMat e a.mat := by
  cases a with
  | had j => exact (CompilingEmbedded.embMat_onSite e.injective j _).symm
  | t j => exact (CompilingEmbedded.embMat_onSite e.injective j _).symm
  | tdg j => exact (CompilingEmbedded.embMat_onSite e.injective j _).symm
  | cx c u _ => exact (CompilingEmbedded.embMat_cnot e.injective c u).symm

/-- **The word of a circuit in time steps**: every gate replaced by the word `w g` of its gate,
moved onto its qubits, in the order of the steps. -/
def layerWord (w : ∀ g, List (RGate (κ g))) (c : List (List (Σ g, κ g ↪ ι))) :
    List (RGate ι) :=
  c.flatten.flatMap fun x => (w x.1).map (rmap x.2)

/-- **The steps of the word**: the gate `j` of the word of a gate of the step `t` at the step
`t L + j`. -/
def layerSteps (w : ∀ g, List (RGate (κ g))) (L : ℕ) (c : List (List (Σ g, κ g ↪ ι))) :
    List ℕ :=
  c.zipIdx.flatMap fun Lt => Lt.1.flatMap fun x =>
    (List.range (w x.1).length).map fun j => Lt.2 * L + j

/-- **The word of a circuit in time steps, with its steps.** -/
def layerSched (w : ∀ g, List (RGate (κ g))) (L : ℕ) (c : List (List (Σ g, κ g ↪ ι))) :
    Fin (layerWord w c).length → ℕ :=
  fun i => (layerSteps w L c).getD i.val 0

omit [∀ g, Fintype (κ g)] in
/-- The steps of the word are as many as its gates. -/
theorem length_layerSteps (w : ∀ g, List (RGate (κ g))) (L : ℕ)
    (c : List (List (Σ g, κ g ↪ ι))) :
    (layerSteps w L c).length = (layerWord w c).length := by
  simp only [layerSteps, layerWord, List.length_flatMap, List.length_map, List.length_range,
    List.map_flatten, List.sum_flatten, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 c, List.map_map]
  rfl

omit [∀ g, Fintype (κ g)] in
/-- Two lists of blocks over the same list, with blocks of equal lengths, zipped are the blocks
zipped. -/
theorem zip_flatMap_flatMap {α β γ : Type*} (l : List α) {f : α → List β} {g : α → List γ}
    (h : ∀ a ∈ l, (f a).length = (g a).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun a => (f a).zip (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.zip_append (h a List.mem_cons_self), ih fun b hb => h b (List.mem_cons_of_mem a hb)]

omit [∀ g, Fintype (κ g)] in
/-- **A word with a list of steps is a word in time steps** when, in the list of its gates
paired with their steps, two pairs whose steps are not in the order of the list act on
disjoint qubits. -/
theorem wSched_of_pairwise {gl : List (RGate ι)} {S : List ℕ} (hS : S.length = gl.length)
    (h : (gl.zip S).Pairwise fun p q => q.2 ≤ p.2 → (gateQs p.1).Disjoint (gateQs q.1)) :
    WSched gl.get fun i => S.getD i.val 0 := by
  intro i j hij hji
  have hi : i.val < (gl.zip S).length := by simp [hS]
  have hj : j.val < (gl.zip S).length := by simp [hS]
  have key := List.pairwise_iff_getElem.mp h i j hi hj hij
  dsimp only at hji
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hji
  simp only [List.getElem_zip] at key
  exact key hji

omit [∀ g, Fintype (κ g)] in
/-- The word of a circuit in time steps, step by step. -/
theorem layerWord_eq (w : ∀ g, List (RGate (κ g))) (c : List (List (Σ g, κ g ↪ ι))) :
    layerWord w c =
      c.zipIdx.flatMap fun Lt => Lt.1.flatMap fun x => (w x.1).map (rmap x.2) := by
  conv_lhs => rw [← List.zipIdx_map_fst 0 c]
  rw [layerWord, List.flatten_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  rfl

omit [∀ g, Fintype (κ g)] in
/-- **The gates of the word of a circuit in time steps with their steps**: the gate `j` of the
word of a gate of the step `t` with the step `t L + j`. -/
theorem zip_layerWord_layerSteps (w : ∀ g, List (RGate (κ g))) (L : ℕ)
    (c : List (List (Σ g, κ g ↪ ι))) :
    (layerWord w c).zip (layerSteps w L c) = c.zipIdx.flatMap fun Lt => Lt.1.flatMap fun x =>
      ((w x.1).map (rmap x.2)).zip ((List.range (w x.1).length).map fun j => Lt.2 * L + j) := by
  rw [layerWord_eq, layerSteps, zip_flatMap_flatMap]
  · exact congrArg (fun F => c.zipIdx.flatMap F)
      (funext fun Lt => zip_flatMap_flatMap Lt.1 fun x _ => by simp)
  · intro Lt _
    simp [List.length_flatMap]

/-- The qubits of a gate of the word of a gate `x` of a circuit lie in the qubits of `x`. -/
theorem mem_gFoot_of_mem_gateQs {x : Σ g, κ g ↪ ι} {a : RGate (κ x.1)} {q : ι}
    (h : q ∈ gateQs (rmap x.2 a)) : q ∈ gFoot x := by
  rw [gateQs_rmap, List.mem_map] at h
  obtain ⟨z, -, rfl⟩ := h
  exact Finset.mem_map_of_mem _ (Finset.mem_univ z)

/-- **The compiled word is a word in time steps** when the words have length at most `L`. -/
theorem wSched_layerSched {w : ∀ g, List (RGate (κ g))} {L : ℕ}
    {c : List (List (Σ g, κ g ↪ ι))} (hc : LayersDisj gFoot c) (hw : ∀ g, (w g).length ≤ L) :
    WSched (layerWord w c).get (layerSched w L c) := by
  refine wSched_of_pairwise (length_layerSteps w L c) ?_
  rw [zip_layerWord_layerSteps, List.pairwise_flatMap]
  refine ⟨fun Lt hLt => ?_, ?_⟩
  · have hLc : Lt.1 ∈ c := by
      rw [← List.zipIdx_map_fst 0 c]
      exact List.mem_map_of_mem hLt
    rw [List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, (hc _ hLc).imp ?_⟩
    · have hP : ((((w x.1).map (rmap x.2)).zip ((List.range (w x.1).length).map
          fun j => Lt.2 * L + j)).map Prod.snd).Pairwise (· < ·) := by
        rw [List.map_snd_zip (by simp)]
        exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
      exact (List.pairwise_map.mp hP).imp fun h h' => absurd h' (not_le.mpr h)
    · rintro x x' hxx' ⟨a, s⟩ hp ⟨b, s'⟩ hq - y hya hyb
      obtain ⟨a', -, rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      obtain ⟨b', -, rfl⟩ := List.mem_map.mp (List.of_mem_zip hq).1
      exact Finset.disjoint_left.mp hxx' (mem_gFoot_of_mem_gateQs hya)
        (mem_gFoot_of_mem_gateQs hyb)
  · have hP : (c.zipIdx.map Prod.snd).Pairwise (· < ·) := by
      rw [List.zipIdx_map_snd]
      exact List.pairwise_lt_range'
    refine (List.pairwise_map.mp hP).imp ?_
    rintro Lt Lt' hlt ⟨a, s⟩ hp ⟨b, s'⟩ hq hs
    exfalso
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.of_mem_zip hx).2
    obtain ⟨x', -, hx'⟩ := List.mem_flatMap.mp hq
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp (List.of_mem_zip hx').2
    have h1 := (List.mem_range.mp hj).trans_le (hw x.1)
    have h2 : (Lt.2 + 1) * L ≤ Lt'.2 * L := Nat.mul_le_mul_right L hlt
    rw [Nat.add_mul, one_mul] at h2
    omega

omit [∀ g, Fintype (κ g)] in
/-- **A gate of the word of a circuit in time steps** comes from a gate `x` of a step `t` of the
circuit: it is a gate of the word of `x` moved onto the qubits of `x`, at the step `t L + j`
with `j < |w x|`. -/
theorem exists_of_layerWord (w : ∀ g, List (RGate (κ g))) (L : ℕ)
    (c : List (List (Σ g, κ g ↪ ι))) (i : Fin (layerWord w c).length) :
    ∃ t < c.length, ∃ x ∈ c.getD t [], ∃ j < (w x.1).length, ∃ a : RGate (κ x.1),
      layerSched w L c i = t * L + j ∧ (layerWord w c).get i = rmap x.2 a := by
  have hi : i.val < ((layerWord w c).zip (layerSteps w L c)).length := by
    simp [length_layerSteps]
  have hmem : ((layerWord w c).get i, layerSched w L c i) ∈
      (layerWord w c).zip (layerSteps w L c) := by
    refine List.mem_iff_getElem.mpr ⟨i, hi, ?_⟩
    rw [List.getElem_zip, List.get_eq_getElem]
    simp only [layerSched]
    rw [List.getD_eq_getElem _ _ (by rw [length_layerSteps]; exact i.isLt)]
  rw [zip_layerWord_layerSteps] at hmem
  obtain ⟨⟨l, t⟩, hLt, hx⟩ := List.mem_flatMap.mp hmem
  obtain ⟨x, hxl, hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨ht, hl⟩ := List.mem_zipIdx' hLt
  obtain ⟨a, -, ha⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  obtain ⟨j, hj, hj'⟩ := List.mem_map.mp (List.of_mem_zip hp).2
  refine ⟨t, ht, x, ?_, j, List.mem_range.mp hj, a, hj'.symm, ha.symm⟩
  rw [List.getD_eq_getElem _ _ ht]
  exact hl ▸ hxl

omit [∀ g, Fintype (κ g)] in
/-- The word of a circuit in time steps has at most `L` gates per gate of the circuit. -/
theorem length_layerWord_le {w : ∀ g, List (RGate (κ g))} {L : ℕ}
    (c : List (List (Σ g, κ g ↪ ι))) (hw : ∀ g, (w g).length ≤ L) :
    (layerWord w c).length ≤ L * c.flatten.length := by
  have h := List.sum_le_length_nsmul (c.flatten.map fun x => (w x.1).length) L fun n hn => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
    exact hw x.1
  rw [List.length_map, smul_eq_mul] at h
  calc (layerWord w c).length = (c.flatten.map fun x => (w x.1).length).sum := by
        simp only [layerWord, List.length_flatMap, List.length_map]
    _ ≤ L * c.flatten.length := h.trans_eq (mul_comm _ _)

/-- `t₂ L + j₂ - (t₁ L + j₁) ≤ (t₂ + 1 - t₁) L` for `j₂ < L`. -/
theorem sub_le_succ_sub_mul {L t₁ t₂ j₁ j₂ : ℕ} (hj : j₂ < L) :
    t₂ * L + j₂ - (t₁ * L + j₁) ≤ (t₂ + 1 - t₁) * L := by
  rcases le_or_gt t₁ t₂ with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show t₁ + d + 1 - t₁ = d + 1 by omega, Nat.add_mul, Nat.add_mul, one_mul]
    omega
  · have h2 : (t₂ + 1) * L ≤ t₁ * L := Nat.mul_le_mul_right L h
    rw [Nat.add_mul, one_mul] at h2
    omega

/-- **The span of a qubit in the compiled word** is at most `L` times the number of its uses and
wait locations in the circuit. -/
theorem wspan_layerSched_le [DecidableEq ι] {w : ∀ g, List (RGate (κ g))} {L : ℕ}
    (c : List (List (Σ g, κ g ↪ ι))) (hw : ∀ g, (w g).length ≤ L) (q : ι) :
    wspan (layerWord w c).get (layerSched w L c) q ≤
      L * ((stepsOn gFoot c q).card + waitsOn gFoot c q) := by
  have key : ∀ i : Fin (layerWord w c).length, q ∈ gateQs ((layerWord w c).get i) →
      ∃ t ∈ stepsOn gFoot c q, ∃ j < L, layerSched w L c i = t * L + j := by
    intro i hq
    obtain ⟨t, ht, x, hx, j, hj, a, hs, ha⟩ := exists_of_layerWord w L c i
    rw [ha] at hq
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, x, hx, mem_gFoot_of_mem_gateQs hq⟩,
      j, hj.trans_le (hw x.1), hs⟩
  refine Finset.sup_le fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨t₁, ht₁, j₁, -, h₁⟩ := key p.1 (Finset.mem_filter.mp hp1).2
  obtain ⟨t₂, ht₂, j₂, hj₂, h₂⟩ := key p.2 (Finset.mem_filter.mp hp2).2
  change layerSched w L c p.2 - layerSched w L c p.1 ≤ _
  rw [h₁, h₂, mul_comm L]
  exact (sub_le_succ_sub_mul hj₂).trans
    (Nat.mul_le_mul_right L (le_card_stepsOn_add_waitsOn ht₁ ht₂))

/-- **The size of the compiled word in time steps**: `O(L A T)` for words of length at most
`L`, gates on at most `A` qubits and `T = sizeT gFoot c`. -/
theorem wsize_layerSched_le [Fintype ι] [DecidableEq ι] {w : ∀ g, List (RGate (κ g))} {L A : ℕ}
    (c : List (List (Σ g, κ g ↪ ι))) (hw : ∀ g, (w g).length ≤ L)
    (hA : ∀ g, Fintype.card (κ g) ≤ A) :
    wsize (layerWord w c) (layerSched w L c) ≤ (L + 1) * (A + 1) * sizeT gFoot c := by
  have h1 := length_layerWord_le c hw
  have h2 : ∑ q, wspan (layerWord w c).get (layerSched w L c) q ≤
      L * (A * c.flatten.length + ∑ q, waitsOn gFoot c q) := by
    calc _ ≤ ∑ q, L * ((stepsOn gFoot c q).card + waitsOn gFoot c q) :=
          Finset.sum_le_sum fun q _ => wspan_layerSched_le c hw q
      _ = L * (∑ q, (stepsOn gFoot c q).card + ∑ q, waitsOn gFoot c q) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (sum_card_stepsOn_le gFoot c fun x => by simpa [gFoot] using hA x.1) _)
  unfold wsize sizeT
  set F := c.flatten.length
  set W := ∑ q, waitsOn gFoot c q
  set m := Fintype.card ι
  have h3 : (L + 1) * (A + 1) * (F + 2 * m + W) = L * F + m + L * (A * F + W) +
      (A * F + F + m + 2 * m * (L * A + L + A) + W * (L * A + A + 1)) := by ring
  rw [h3]
  exact le_add_right (by omega)

-- SKEL unit=g10.lin_word size=L route=the proof of exists_word_approx (GateSet), gate by gate
--   in κ g instead of embedded: n = |c.flatten|, δ = min (ε / (n + 1)) (1 / 2) (degenerate
--   accuracy for n = 0); for every g (G finite) CompilingMultiQubit.exists_cliffordT_register_
--   approx on κ g and MagicRealize.exists_rgate_word give w g with |w g| ≤ K log (1 / δ) ^ 4
--   (log_rpow_skExponent_le) and ‖μ M(w g) - U g‖ < δ, |μ| = 1; mat_rmap and
--   CompilingEmbedded.embMat_mul move it onto the qubits of each gate (the product of the
--   moved word is embMat of the product, embMat_smul, embMat_sub, norm of embMat); the law
--   bound as in exists_word_approx (statDist_born_compiled_lt over c.flatten); then
--   wSched_layerSched, wsize_layerSched_le with L = max_g |w g|, A = max_g card (κ g), and
--   log (1 / δ) ≤ c log (2 + T / ε) since n ≤ T
/-- **Compilation of a circuit in time steps over a finite gate set** (Section 15.1.1): there is
a constant `K` such that every circuit in time steps `c` of gates of the family `U` and every
`ε > 0` have a Clifford + `T` word in time steps of size at most `K T log (2 + T / ε) ^ 4`,
`T = sizeT gFoot c` its number of locations, whose measurement distribution on `|0…0⟩` is
within `ε` of that of `c`. -/
theorem exists_word_sched [Finite G] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (List (Σ g, κ g ↪ ι))),
      LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (σ : Fin gl.length → ℕ),
        WSched gl.get σ ∧ (wsize gl σ : ℝ) ≤ polyBound K 4 (sizeT gFoot c) ε ∧
        statDist (wordLaw gl) (gateSetLaw U c.flatten) ≤ ε := by
  sorry

end Compile

end FProg

end MemTower

end HilbertMB
