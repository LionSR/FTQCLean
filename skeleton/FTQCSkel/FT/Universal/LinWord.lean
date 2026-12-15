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

-- SKEL unit=g10.lin_word size=M route=|layerWord| ≤ L |c.flatten|; the gates of the word on q
--   come from gates x of c with q ∈ gFoot x (gateQs_rmap), at steps in
--   [t₁ L, t₂ L + L - 1] for the first and last steps t₁ ≤ t₂ of q, so wspan q < L (t₂ - t₁ + 1)
--   and t₂ - t₁ + 1 = waitsOn q + |stepsOn q| ≤ waitsOn q + #{gates on q}; Σ_q #{gates on q}
--   = Σ_x |κ x.1| ≤ A |c.flatten|
/-- **The size of the compiled word in time steps**: `O(L A T)` for words of length at most
`L`, gates on at most `A` qubits and `T = sizeT gFoot c`. -/
theorem wsize_layerSched_le [Fintype ι] [DecidableEq ι] {w : ∀ g, List (RGate (κ g))} {L A : ℕ}
    (c : List (List (Σ g, κ g ↪ ι))) (hw : ∀ g, (w g).length ≤ L)
    (hA : ∀ g, Fintype.card (κ g) ≤ A) :
    wsize (layerWord w c) (layerSched w L c) ≤ (L + 1) * (A + 1) * sizeT gFoot c := by
  sorry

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
