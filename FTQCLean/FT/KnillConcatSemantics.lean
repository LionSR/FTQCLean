/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillHTower

/-!
# Knill's concatenated `C4/C6` decoding: the level reduction as a theorem

Knill's scheme (Gottesman, Section 16.1, titled only; book lines L8921, L13867, L15313; Knill,
Nature 434, 39 (2005)) teleports every block of a concatenated code through an encoded Bell pair.
The Bell measurement is transversal on the physical qubits, and its record is decoded **level by
level**: the level-`1` blocks are `C4` blocks of four qubits, every higher level is a `C6` block of
three *pairs*, each pair being one block of the level below. This file gives the phase-space
semantics of that decoding and derives from it the recursion that `FTQCLean.FT.KnillTower` and
`FTQCLean.FT.KnillHTower` take as the definition of the tower's outcome.

## Model (Pauli frames, `F2` phase space)

* `KnillConcat.Pos n`: the physical qubits of a level-`n` block (`Pos 0` one qubit,
  `Pos 1 = Fin 4 × Pos 0`, `Pos (n + 2) = Fin 3 × Pos (n + 1)`); `KnillConcat.res j` restricts a
  Pauli frame to the sub-block `j`.
* `KnillConcat.TopCode`: the code of one level on its blocks, with its normalizer `N`, its logical
  map `L` to a pair, and the property that it **detects every error on one block**:
  `KnillConcat.c4Top` (`Code422` on four qubit blocks, by
  `KnillC4.eq_zero_of_mem_dual_of_weight_lt`) and `KnillConcat.c6Top` (`KnillC6` on three pair
  blocks, by `KnillC6.eq_zero_of_mem_dual_of_supported_pair`).
* `KnillConcat.N n`, `KnillConcat.L n`: the normalizer and the logical map of the concatenated
  code of level `n`, built level by level.
* `KnillConcat.flagRule c corr`: the decoding of one level from the decoded values of its blocks
  (`none` for a flagged block). Without correction (`corr = false`) a flag or a nonzero syndrome
  flags the block (error detection); with correction (`corr = true`) one flagged block is
  completed by the unique error on it that clears the syndrome, Knill's rule that an
  error-detecting code corrects an error at a known location.
* `KnillConcat.dec corr n`: the hierarchical decoder of a level-`n` frame.

## Main results

* `KnillConcat.dec_add` (**the decoding is equivariant**): for every `ρ` in the normalizer `N n`
  (an ideal Bell record), `dec corr n (ρ + u) = (dec corr n u).map (L n ρ + ·)`. The decision on a
  physical record is the decision on its fault frame `u`, shifted by the ideal logical value; the
  fault frame splits over the sub-blocks, so the outcome of each sub-block depends only on the
  faults inside it.
* `KnillConcat.dec_ed_of_mem`, `KnillConcat.dec_ed_of_not_mem`: with error detection at every
  level the hierarchical decoder accepts exactly the normalizer `N n` of the concatenated code.
* `KnillConcat.semED_succ`, `KnillConcat.semED_eq_outcome` (**the level reduction is a
  theorem**): the post-selected outcome (`none` rejected, `some true` accepted and correct,
  `some false` accepted with a logical error) of a level-`(n + 1)` frame is `none` if a sub-block
  is rejected and otherwise the decision of the top code on the logical values of its sub-blocks,
  an accepted and correct sub-block entering as a fault-free location
  (`KnillConcat.lift_eq_of_good`); it equals `KnillHTower.outcome` of the tower of the
  post-selection rules of the `C4`/`C6` levels on the support of the frame.
* `KnillConcat.semED_exists_mal`, `KnillConcat.hbound_knill`: hence an accepted logical error at
  level `n + 1` contains a malignant set of the `C4/C6` tower, and the malignant sets weigh at most
  `(18 r ^ 2) ^ (2 ^ n) / 3` with rate `r` per qubit (`C(4, 2) = 6` at the `C4` level,
  `C(3, 2) = 3` at every `C6` level).
* `KnillConcat.dec_knill_wit` (**Knill's decoding with flagged correction**): with `C4` detection
  at level `1` and flagged `C6` correction above, a level-`n` decoding that is not correct
  (flagged or wrong) contains a witness of `(wit n).1`, a wrong one a witness of `(wit n).2`: a
  `C6` level is wrong only if two blocks are not correct, and not correct only if, in addition,
  one block is wrong.
* `KnillConcat.flagRule_c6_ne_none_of_card_erased`: a `C6` level with exactly one flagged block
  is never flagged (`KnillConcat.c6_exists_completion`: the syndrome map of the errors on one pair
  is onto).
* `KnillConcat.eb_odd_le`: the weights of these witnesses at level `2 k + 1` are at most
  `(468 r) ^ (2 ^ k) / 117`, which tends to `0` doubly exponentially for `r < 1 / 468`.
* `KnillConcat.prob_semED_bad_le`, `KnillConcat.prob_semED_ne_good_le`,
  `KnillConcat.prob_knill_ne_good_le`: the corresponding probability bounds when the frame is
  produced by local stochastic faults at physical locations sitting at the qubits of the block.

## Restrictions

* The frames decoded here are the Bell records of a teleportation: their link to the circuit
  (transversal Bell measurement, Bell pair, input errors) is in
  `FTQCLean.FT.KnillConcatTeleport`. The encoded Bell pair is an ideal encoded state plus Pauli
  errors on its qubits; its recursive preparation by level-`(n - 1)` gadgets is not modelled.
* The decoding is that of a single teleportation step; the residual errors of the output block are
  the input errors of the next step.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

/-! ### Frames on blocks -/

section Blocks

variable {M A : Type}

/-- The frame `v` on the blocks `M` is supported on the blocks `E`. -/
def OnBlocks (E : Finset M) (v : Symp (M × A) F2) : Prop :=
  ∀ q : M × A, q.1 ∉ E → v (Sum.inl q) = 0 ∧ v (Sum.inr q) = 0

theorem OnBlocks.add {E : Finset M} {v w : Symp (M × A) F2} (hv : OnBlocks E v)
    (hw : OnBlocks E w) : OnBlocks E (v + w) := fun q hq => by
  simp only [Pi.add_apply, (hv q hq).1, (hw q hq).1, (hv q hq).2, (hw q hq).2, add_zero,
    and_self]

theorem OnBlocks.mono {E E' : Finset M} (h : E ⊆ E') {v : Symp (M × A) F2}
    (hv : OnBlocks E v) : OnBlocks E' v :=
  fun q hq => hv q fun h' => hq (h h')

theorem onBlocks_zero (E : Finset M) : OnBlocks E (0 : Symp (M × A) F2) :=
  fun _ _ => ⟨rfl, rfl⟩

theorem eq_zero_of_onBlocks_empty {v : Symp (M × A) F2} (hv : OnBlocks (∅ : Finset M) v) :
    v = 0 := by
  funext s
  rcases s with q | q
  · exact (hv q (notMem_empty _)).1
  · exact (hv q (notMem_empty _)).2

/-- The frame on the blocks `M` whose block `j` is `vals j`. -/
def assemble (vals : M → Symp A F2) : Symp (M × A) F2 :=
  fun s => vals (Sum.elim Prod.fst Prod.fst s) (Sum.map Prod.snd Prod.snd s)

@[simp] theorem assemble_inl (vals : M → Symp A F2) (q : M × A) :
    assemble vals (Sum.inl q) = vals q.1 (Sum.inl q.2) := rfl

@[simp] theorem assemble_inr (vals : M → Symp A F2) (q : M × A) :
    assemble vals (Sum.inr q) = vals q.1 (Sum.inr q.2) := rfl

@[simp] theorem assemble_zero : assemble (fun _ : M => (0 : Symp A F2)) = 0 := by
  funext s
  rcases s with q | q <;> rfl

theorem onBlocks_assemble {E : Finset M} {vals : M → Symp A F2}
    (h : ∀ j, j ∉ E → vals j = 0) : OnBlocks E (assemble vals) :=
  fun q hq => by simp [h q.1 hq]

/-- The block `j` of a frame on the blocks `M`. -/
def blockOf (v : Symp (M × A) F2) (j : M) : Symp A F2 :=
  fun s => v (Sum.map (j, ·) (j, ·) s)

theorem assemble_blockOf (v : Symp (M × A) F2) : assemble (blockOf v) = v := by
  funext s
  rcases s with ⟨j, a⟩ | ⟨j, a⟩ <;> rfl

end Blocks

/-! ### The code of one level -/

/-- **The code of one level of the concatenation**, on the blocks `M` whose decoded values are
frames on `A`: its normalizer `N`, its logical map `L` to a pair of logical qubits, and the
property that it detects every error on one block. -/
structure TopCode (M A : Type) where
  /-- The normalizer: the frames with trivial syndrome. -/
  N : Submodule F2 (Symp (M × A) F2)
  /-- The logical value of a frame. -/
  L : Symp (M × A) F2 →ₗ[F2] Symp (Fin 2) F2
  /-- Every nonzero frame of the normalizer acts on at least two blocks. -/
  detect : ∀ v ∈ N, ∀ j : M, OnBlocks {j} v → v = 0

namespace TopCode

variable {M A : Type} (c : TopCode M A)

/-- A normalizer frame on at most one block vanishes. -/
theorem eq_zero_of_card_le_one {E : Finset M} (hE : #E ≤ 1) {v : Symp (M × A) F2}
    (hv : OnBlocks E v) (hN : v ∈ c.N) : v = 0 := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · exact eq_zero_of_onBlocks_empty hv
  · refine c.detect v hN j (hv.mono fun i hi => ?_)
    rw [mem_singleton]
    exact card_le_one.1 hE i hi j hj

/-- **An error on at most one known block is determined by its syndrome.** -/
theorem eq_of_onBlocks {E : Finset M} (hE : #E ≤ 1) {v w w' : Symp (M × A) F2}
    (hw : OnBlocks E w) (hw' : OnBlocks E w') (h : v + w ∈ c.N) (h' : v + w' ∈ c.N) :
    w = w' := by
  have hs : w + w' ∈ c.N := by
    have := c.N.add_mem h h'
    rwa [show v + w + (v + w') = w + w' by f2_abel] at this
  have h0 := c.eq_zero_of_card_le_one hE (hw.add hw') hs
  calc w = w + (w + w') := by rw [h0, add_zero]
    _ = w' := by f2_abel

end TopCode

/-! ### Decoding one level -/

section FlagRule

variable {M A : Type} [Fintype M]

/-- The flagged blocks: their decoding returned `none`. -/
def erased (vals : M → Option (Symp A F2)) : Finset M :=
  univ.filter fun j => (vals j).isNone

/-- The frame of the decoded values, a flagged block counting as `0`. -/
def flat (vals : M → Option (Symp A F2)) : Symp (M × A) F2 :=
  assemble fun j => (vals j).getD 0

/-- **The decoding of one level** from the decoded values of its blocks (`none` for a flagged
block). With `corr = false` (error detection) a flagged block or a nonzero syndrome flags the
level. With `corr = true` (Knill's flagged correction) at most one flagged block is allowed, and
it is completed by the unique error on it that clears the syndrome. The value is the logical value
of the completed frame. -/
noncomputable def flagRule (c : TopCode M A) (corr : Bool) (vals : M → Option (Symp A F2)) :
    Option (Symp (Fin 2) F2) :=
  haveI := Classical.propDecidable (∃ w, OnBlocks (erased vals) w ∧ flat vals + w ∈ c.N)
  if corr.toNat < #(erased vals) then none
  else if h : ∃ w, OnBlocks (erased vals) w ∧ flat vals + w ∈ c.N then
    some (c.L (flat vals + h.choose))
  else none

variable (c : TopCode M A) (corr : Bool) (vals : M → Option (Symp A F2))

theorem flagRule_eq_some_of {w : Symp (M × A) F2} (hE : #(erased vals) ≤ corr.toNat)
    (hw : OnBlocks (erased vals) w) (hN : flat vals + w ∈ c.N) :
    flagRule c corr vals = some (c.L (flat vals + w)) := by
  have hex : ∃ w, OnBlocks (erased vals) w ∧ flat vals + w ∈ c.N := ⟨w, hw, hN⟩
  have hle : #(erased vals) ≤ 1 := hE.trans (by cases corr <;> simp)
  unfold flagRule
  split_ifs with h1
  · exact absurd hE (not_le.2 h1)
  · rw [c.eq_of_onBlocks hle hex.choose_spec.1 hw hex.choose_spec.2 hN]

theorem flagRule_eq_some_iff {ℓ : Symp (Fin 2) F2} :
    flagRule c corr vals = some ℓ ↔ #(erased vals) ≤ corr.toNat ∧
      ∃ w, OnBlocks (erased vals) w ∧ flat vals + w ∈ c.N ∧ c.L (flat vals + w) = ℓ := by
  constructor
  · intro h
    unfold flagRule at h
    split_ifs at h with hE hex
    exact ⟨not_lt.1 hE, hex.choose, hex.choose_spec.1, hex.choose_spec.2, Option.some.inj h⟩
  · rintro ⟨hE, w, hw, hN, rfl⟩
    exact flagRule_eq_some_of c corr vals hE hw hN

theorem flagRule_eq_none_iff :
    flagRule c corr vals = none ↔ ¬ (#(erased vals) ≤ corr.toNat ∧
      ∃ w, OnBlocks (erased vals) w ∧ flat vals + w ∈ c.N) := by
  constructor
  · rintro h ⟨hE, w, hw, hN⟩
    rw [flagRule_eq_some_of c corr vals hE hw hN] at h
    exact Option.some_ne_none _ h
  · intro h
    unfold flagRule
    split_ifs with hE hex
    · rfl
    · exact absurd ⟨not_lt.1 hE, hex⟩ h
    · rfl

theorem erased_map (f : M → Symp A F2 → Symp A F2) :
    erased (fun j => (vals j).map (f j)) = erased vals := by
  simp [erased]

omit [Fintype M] in
theorem flat_map (T : Symp (M × A) F2) :
    flat (fun j => (vals j).map (blockOf T j + ·)) =
      flat vals + T + assemble fun j => if (vals j).isNone then blockOf T j else 0 := by
  funext s
  rcases s with ⟨j, a⟩ | ⟨j, a⟩ <;>
  · cases h : vals j <;>
    simp only [flat, assemble_inl, assemble_inr, h, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, Option.isNone_none, Option.isNone_some, ite_true,
      Bool.false_eq_true, ite_false, Pi.add_apply, Pi.zero_apply, blockOf, Sum.map_inl,
      Sum.map_inr] <;>
    f2_abel

/-- **The decoding of one level is equivariant**: shifting the value of every block `j` by the
block `j` of a normalizer frame `T` shifts the decoded value by the logical value of `T`. -/
theorem flagRule_map {T : Symp (M × A) F2} (hT : T ∈ c.N) :
    flagRule c corr (fun j => (vals j).map (blockOf T j + ·)) =
      (flagRule c corr vals).map (c.L T + ·) := by
  set TE := assemble fun j => if (vals j).isNone then blockOf T j else 0 with hTE
  have hTEon : OnBlocks (erased vals) TE := onBlocks_assemble fun j hj => by
    simp only [erased, mem_filter, mem_univ, true_and] at hj
    simp [hj]
  have hfl := flat_map vals T
  have hE : erased (fun j => (vals j).map (blockOf T j + ·)) = erased vals := erased_map vals _
  by_cases hP : #(erased vals) ≤ corr.toNat ∧
      ∃ w, OnBlocks (erased vals) w ∧ flat vals + w ∈ c.N
  · obtain ⟨hcard, w, hw, hN⟩ := hP
    rw [flagRule_eq_some_of c corr vals hcard hw hN, Option.map_some]
    have hN' : flat (fun j => (vals j).map (blockOf T j + ·)) + (w + TE) ∈ c.N := by
      rw [hfl, show flat vals + T + TE + (w + TE) = (flat vals + w) + T by f2_abel]
      exact c.N.add_mem hN hT
    rw [flagRule_eq_some_of c corr _ (hE ▸ hcard) (hE ▸ hw.add hTEon) hN', hfl,
      show flat vals + T + TE + (w + TE) = (flat vals + w) + T by f2_abel, map_add, add_comm]
  · rw [(flagRule_eq_none_iff c corr vals).2 hP, Option.map_none,
      flagRule_eq_none_iff, hE]
    rintro ⟨hcard, w', hw', hN'⟩
    refine hP ⟨hcard, w' + TE, hw'.add hTEon, ?_⟩
    rw [hfl] at hN'
    have := c.N.add_mem hN' hT
    rwa [show flat vals + T + TE + w' + T = flat vals + (w' + TE) by f2_abel] at this

/-- **A level whose blocks are all decoded to `0` decodes to `0`.** -/
theorem flagRule_of_forall_zero (h : ∀ j, vals j = some 0) : flagRule c corr vals = some 0 := by
  have hE : erased vals = ∅ := by
    ext j
    simp [erased, h j]
  have hfl : flat vals = 0 := by
    rw [flat, ← assemble_zero (M := M) (A := A)]
    congr 1
    funext j
    rw [h j]
    rfl
  have := flagRule_eq_some_of c corr vals (w := 0) (by rw [hE]; simp) (onBlocks_zero _)
    (by rw [hfl, add_zero]; exact c.N.zero_mem)
  rwa [hfl, add_zero, map_zero] at this

/-- A level that is not decoded to `0` has a block that is not decoded to `0`. -/
theorem exists_ne_of_flagRule_ne (h : flagRule c corr vals ≠ some 0) : ∃ j, vals j ≠ some 0 := by
  by_contra hj
  push Not at hj
  exact h (flagRule_of_forall_zero c corr vals hj)

variable [Fintype A]

/-- **Error detection: an accepted logical error needs two wrong blocks.** -/
theorem two_le_bad_of_flagRule_false {ℓ : Symp (Fin 2) F2} (h : flagRule c false vals = some ℓ)
    (hℓ : ℓ ≠ 0) : 2 ≤ #(univ.filter fun j => vals j ≠ none ∧ vals j ≠ some 0) := by
  obtain ⟨hcard, w, hw, hN, rfl⟩ := (flagRule_eq_some_iff c false vals).1 h
  have hE : erased vals = ∅ := card_eq_zero.1 (by simpa using hcard)
  rw [hE] at hw
  have hw0 := eq_zero_of_onBlocks_empty hw
  subst hw0
  by_contra hlt
  push Not at hlt
  refine hℓ ?_
  have hon : OnBlocks (univ.filter fun j => vals j ≠ none ∧ vals j ≠ some 0) (flat vals) :=
    onBlocks_assemble fun j hj => by
      simp only [mem_filter, mem_univ, true_and, not_and, not_not] at hj
      have hne : vals j ≠ none := by
        intro hn
        have : j ∈ erased vals := by simp [erased, hn]
        rw [hE] at this
        exact notMem_empty _ this
      rw [hj hne]
      rfl
  rw [add_zero] at hN ⊢
  rw [c.eq_zero_of_card_le_one (by omega) hon hN, map_zero]

/-- **Flagged correction: a logical error needs two blocks that are not correct.** -/
theorem two_le_ne_of_flagRule_true {ℓ : Symp (Fin 2) F2} (h : flagRule c true vals = some ℓ)
    (hℓ : ℓ ≠ 0) : 2 ≤ #(univ.filter fun j => vals j ≠ some 0) := by
  obtain ⟨hcard, w, hw, hN, rfl⟩ := (flagRule_eq_some_iff c true vals).1 h
  by_contra hlt
  push Not at hlt
  have hEG : erased vals ⊆ univ.filter fun j => vals j ≠ some 0 := fun j hj => by
    simp only [erased, mem_filter, mem_univ, true_and, Option.isNone_iff_eq_none] at hj
    simp [hj]
  have hon : OnBlocks (univ.filter fun j => vals j ≠ some 0) (flat vals) :=
    onBlocks_assemble fun j hj => by
      simp only [mem_filter, mem_univ, true_and, not_not] at hj
      rw [hj]
      rfl
  refine hℓ ?_
  rw [c.eq_zero_of_card_le_one (by omega) (hon.add (hw.mono hEG)) hN, map_zero]

/-- **Flagged correction: a level that is not correct has two blocks that are not correct, or one
wrong block.** -/
theorem ne_of_flagRule_true (h : flagRule c true vals ≠ some 0) :
    2 ≤ #(univ.filter fun j => vals j ≠ some 0) ∨ ∃ j, vals j ≠ none ∧ vals j ≠ some 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hlt, hbad⟩ := hcon
  have hval : ∀ j, (vals j).getD 0 = 0 := fun j => by
    by_cases hn : vals j = none
    · rw [hn]
      rfl
    · rw [hbad j hn]
      rfl
  have hfl : flat vals = 0 := by
    rw [flat, ← assemble_zero (M := M) (A := A)]
    exact congrArg assemble (funext hval)
  have hEG : erased vals ⊆ univ.filter fun j => vals j ≠ some 0 := fun j hj => by
    simp only [erased, mem_filter, mem_univ, true_and, Option.isNone_iff_eq_none] at hj
    simp [hj]
  have := flagRule_eq_some_of c true vals (w := 0)
    ((card_le_card hEG).trans (Nat.le_of_lt_succ hlt)) (onBlocks_zero _)
    (by rw [hfl, add_zero]; exact c.N.zero_mem)
  rw [hfl, add_zero, map_zero] at this
  exact h this

end FlagRule

/-! ### `C4` and `C6` as codes of one level -/

/-- The logical value of a frame in the symplectic coordinates of a logical pair with `X` vectors
`xv` and `Z` vectors `zv`: the `X` part of logical `a` is the commutation with `Z̄_a`, the `Z` part
the commutation with `X̄_a`. -/
def cssLogical {ι : Type*} [Fintype ι] (xv zv : Fin 2 → ι → F2) :
    Symp ι F2 →ₗ[F2] Symp (Fin 2) F2 where
  toFun v := Symp.mk (fun a => Symp.x v ⬝ᵥ zv a) (fun a => Symp.z v ⬝ᵥ xv a)
  map_add' v w := by
    funext s
    rcases s with a | a <;> simp [add_dotProduct]
  map_smul' r v := by
    funext s
    rcases s with a | a <;> simp [smul_dotProduct]

/-- The qubits of `C4` as four blocks of one qubit. -/
def c4re : Symp (Fin 4 × PUnit) F2 →ₗ[F2] Symp (Fin 4) F2 :=
  LinearMap.funLeft F2 F2 (Sum.map (fun i => (i, PUnit.unit)) (fun i => (i, PUnit.unit)))

theorem c4re_injective {v : Symp (Fin 4 × PUnit) F2} (h : c4re v = 0) : v = 0 := by
  funext s
  rcases s with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  · exact congrFun h (Sum.inl i)
  · exact congrFun h (Sum.inr i)

/-- **`C4` on four blocks of one qubit** (`Code422`, Knill's encoded operators
`X_L = XXII`, `Z_L = ZIZI`, `X_S = IXIX`, `Z_S = IIZZ`); it detects every single-qubit error. -/
def c4Top : TopCode (Fin 4) PUnit where
  N := (Symp.dual Code422.code.hat).comap c4re
  L := cssLogical KnillC4.logicalXVec KnillC4.logicalZVec ∘ₗ c4re
  detect v hv j hj := by
    refine c4re_injective (KnillC4.eq_zero_of_mem_dual_of_weight_lt hv ?_)
    have hsub : Symp.support (c4re v) ⊆ {j} := fun i hi => by
      rw [mem_singleton]
      by_contra hij
      have := hj (i, PUnit.unit) (by simpa using hij)
      simp only [Symp.mem_support] at hi
      exact hi.elim (fun h => h this.1) fun h => h this.2
    exact (card_le_card hsub).trans_lt (by simp)

/-- **`C6` on three pair blocks** (`KnillC6`, Knill's encoded operators `X_L = IXXIII`,
`Z_L = IIZZIZ`, `X_S = XIXXII`, `Z_S = IIIZZI`); it detects every error on one pair. -/
def c6Top : TopCode (Fin 3) (Fin 2) where
  N := Symp.dual KnillC6.code.hat
  L := cssLogical KnillC6.logicalXVec KnillC6.logicalZVec
  detect v hv j hj := KnillC6.eq_zero_of_mem_dual_of_supported_pair j hv fun q hq => by
    by_contra hqj
    have := hj q (by simpa using hqj)
    simp only [Symp.mem_support] at hq
    exact hq.elim (fun h => h this.1) fun h => h this.2

/-- The logical map of `C4` sends Knill's encoded operators to the standard basis of the pair. -/
theorem c4Top_L_logical (a : Fin 2) :
    cssLogical KnillC4.logicalXVec KnillC4.logicalZVec (Symp.mk (KnillC4.logicalXVec a) 0) =
      Symp.mk (Pi.single a 1) 0 ∧
    cssLogical KnillC4.logicalXVec KnillC4.logicalZVec (Symp.mk 0 (KnillC4.logicalZVec a)) =
      Symp.mk 0 (Pi.single a 1) := by
  revert a
  decide

/-- The logical map of `C6` sends Knill's encoded operators to the standard basis of the pair. -/
theorem c6Top_L_logical (a : Fin 2) :
    c6Top.L (Symp.mk (KnillC6.logicalXVec a) 0) = Symp.mk (Pi.single a 1) 0 ∧
    c6Top.L (Symp.mk 0 (KnillC6.logicalZVec a)) = Symp.mk 0 (Pi.single a 1) := by
  revert a
  decide

/-- **`C6` corrects any error at a known pair**: for every frame and every pair `j` there is an
error on the pair `j` that clears the syndrome (the syndrome map of the errors on one pair is
onto). -/
theorem c6_exists_completion (v : Symp (Fin 3 × Fin 2) F2) (j : Fin 3) :
    ∃ w, OnBlocks {j} w ∧ v + w ∈ c6Top.N := by
  have hsurj : ∀ (j : Fin 3) (t : Fin 2 → F2), ∃ y : Fin 2 → F2,
      Matrix.mulVec KnillC6.checkMatrix (fun q => if q.1 = j then y q.2 else 0) = t := by
    decide
  have hkey : ∀ (x : Fin 3 × Fin 2 → F2) (j : Fin 3), ∃ y : Fin 2 → F2,
      Matrix.mulVec KnillC6.checkMatrix (x + fun q => if q.1 = j then y q.2 else 0) = 0 := by
    intro x j
    obtain ⟨y, hy⟩ := hsurj j (Matrix.mulVec KnillC6.checkMatrix x)
    exact ⟨y, by rw [Matrix.mulVec_add, hy]; exact PauliFrame.f2_add_self _⟩
  obtain ⟨yx, hx⟩ := hkey (Symp.x v) j
  obtain ⟨yz, hz⟩ := hkey (Symp.z v) j
  refine ⟨Symp.mk (fun q => if q.1 = j then yx q.2 else 0) (fun q => if q.1 = j then yz q.2 else 0),
    fun q hq => ?_, ?_⟩
  · have hq' : q.1 ≠ j := by simpa using hq
    simp [hq']
  · change v + _ ∈ Symp.dual KnillC6.code.hat
    rw [KnillC6.code, CSSCode.mem_dual_hat_toStabCode]
    refine ⟨KnillC6.mem_dual_iff.2 ?_, KnillC6.mem_dual_iff.2 ?_⟩
    · simpa using hx
    · simpa using hz

/-- **Knill's flagged `C6` decoding never fails with a single flagged pair.** -/
theorem flagRule_c6_ne_none_of_card_erased (vals : Fin 3 → Option (Symp (Fin 2) F2))
    (h : #(erased vals) = 1) : flagRule c6Top true vals ≠ none := by
  obtain ⟨j, hj⟩ := card_eq_one.1 h
  obtain ⟨w, hw, hN⟩ := c6_exists_completion (flat vals) j
  rw [flagRule_eq_some_of c6Top true vals (by rw [h]; rfl) (by rw [hj]; exact hw) hN]
  exact Option.some_ne_none _

/-! ### The levels of Knill's concatenation -/

/-- The number of blocks of the code of level `n + 1`: four qubits for `C4`, three pairs for
`C6`. -/
def Km : ℕ → ℕ
  | 0 => 4
  | _ + 1 => 3

/-- The blocks of the code of level `n + 1`. -/
abbrev Lev (n : ℕ) : Type := Fin (Km n)

/-- The physical qubits of a level-`n` block: one qubit at level `0`; a block of level `n + 1` is
made of `Km n` blocks of level `n`. -/
abbrev Pos (n : ℕ) : Type := Path Lev n

/-- The decoded value of a level-`n` block is a frame on `KA n`: one qubit at level `0`, a pair of
logical qubits above. -/
def KA : ℕ → Type
  | 0 => PUnit
  | _ + 1 => Fin 2

instance instFintypeKA : ∀ n, Fintype (KA n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | _ + 1 => inferInstanceAs (Fintype (Fin 2))

/-- **Knill's `C4/C6` alternation**: the code of level `1` is `C4` on four qubits, the code of
every higher level is `C6` on three pairs. -/
def top : (n : ℕ) → TopCode (Lev n) (KA n)
  | 0 => c4Top
  | _ + 1 => c6Top

theorem card_lev_zero : Fintype.card (Lev 0) = 4 := Fintype.card_fin _

theorem card_lev_succ (n : ℕ) : Fintype.card (Lev (n + 1)) = 3 := Fintype.card_fin _

/-- The frame of the sub-block `j` of a level-`(n + 1)` block. -/
def res {n : ℕ} (j : Lev n) : Symp (Pos (n + 1)) F2 →ₗ[F2] Symp (Pos n) F2 :=
  LinearMap.funLeft F2 F2 (Sum.map (cons j) (cons j))

@[simp] theorem res_inl {n : ℕ} (j : Lev n) (u : Symp (Pos (n + 1)) F2) (π : Pos n) :
    res j u (Sum.inl π) = u (Sum.inl (cons j π)) := rfl

@[simp] theorem res_inr {n : ℕ} (j : Lev n) (u : Symp (Pos (n + 1)) F2) (π : Pos n) :
    res j u (Sum.inr π) = u (Sum.inr (cons j π)) := rfl

/-- **The faulty sub-blocks are the sub-towers of the faulty qubits**: the physical support below
the block `j` is the support of the sub-block frame. -/
theorem sub_support {n : ℕ} (j : Lev n) (u : Symp (Pos (n + 1)) F2) :
    sub j (Symp.support u) = Symp.support (res j u) := by
  ext π
  simp [KnillHTower.mem_sub, Symp.mem_support]

/-- The frame of the logical values of the sub-blocks, for the logical map `Ln` of level `n`. -/
def liftWith {n : ℕ} (Ln : Symp (Pos n) F2 →ₗ[F2] Symp (KA n) F2) :
    Symp (Pos (n + 1)) F2 →ₗ[F2] Symp (Lev n × KA n) F2 :=
  LinearMap.pi fun s => LinearMap.proj (Sum.map Prod.snd Prod.snd s) ∘ₗ Ln ∘ₗ
    res (Sum.elim Prod.fst Prod.fst s)

theorem liftWith_apply {n : ℕ} (Ln : Symp (Pos n) F2 →ₗ[F2] Symp (KA n) F2)
    (u : Symp (Pos (n + 1)) F2) : liftWith Ln u = assemble fun j => Ln (res j u) := by
  funext s
  rcases s with ⟨j, a⟩ | ⟨j, a⟩ <;> rfl

/-- The normalizer and the logical map of the concatenated code of level `n`. -/
def NL : (n : ℕ) → Submodule F2 (Symp (Pos n) F2) × (Symp (Pos n) F2 →ₗ[F2] Symp (KA n) F2)
  | 0 => (⊤, LinearMap.id)
  | n + 1 => ((⨅ j : Lev n, (NL n).1.comap (res j)) ⊓ (top n).N.comap (liftWith (NL n).2),
      (top n).L ∘ₗ liftWith (NL n).2)

/-- **The normalizer of the concatenated code of level `n`**: every sub-block is in the
normalizer of its level, and the logical values of the sub-blocks form a normalizer frame of the
top code. -/
def N (n : ℕ) : Submodule F2 (Symp (Pos n) F2) := (NL n).1

/-- **The logical map of the concatenated code of level `n`.** -/
def L (n : ℕ) : Symp (Pos n) F2 →ₗ[F2] Symp (KA n) F2 := (NL n).2

/-- The frame of the logical values of the sub-blocks of a level-`(n + 1)` block. -/
def lift (n : ℕ) : Symp (Pos (n + 1)) F2 →ₗ[F2] Symp (Lev n × KA n) F2 := liftWith (L n)

theorem lift_apply {n : ℕ} (u : Symp (Pos (n + 1)) F2) :
    lift n u = assemble fun j => L n (res j u) :=
  liftWith_apply _ u

theorem blockOf_lift {n : ℕ} (u : Symp (Pos (n + 1)) F2) (j : Lev n) :
    blockOf (lift n u) j = L n (res j u) := by
  funext s
  rcases s with a | a <;> rfl

theorem mem_N_zero (u : Symp (Pos 0) F2) : u ∈ N 0 := Submodule.mem_top

theorem L_zero (u : Symp (Pos 0) F2) : L 0 u = u := rfl

theorem mem_N_succ {n : ℕ} {u : Symp (Pos (n + 1)) F2} :
    u ∈ N (n + 1) ↔ (∀ j, res j u ∈ N n) ∧ lift n u ∈ (top n).N := by
  simp only [N, NL, lift, L, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]

theorem L_succ {n : ℕ} (u : Symp (Pos (n + 1)) F2) : L (n + 1) u = (top n).L (lift n u) := rfl

/-! ### The hierarchical decoder -/

/-- **The hierarchical decoder** of a level-`n` frame: a qubit is decoded as itself; a block of
level `n + 1` is decoded by the rule of its code (`flagRule`, with flagged correction when
`corr n`) from the decoded values of its sub-blocks. -/
noncomputable def dec (corr : ℕ → Bool) : (n : ℕ) → Symp (Pos n) F2 → Option (Symp (KA n) F2)
  | 0, u => some u
  | n + 1, u => flagRule (top n) (corr n) fun j => dec corr n (res j u)

theorem dec_zero (corr : ℕ → Bool) (u : Symp (Pos 0) F2) : dec corr 0 u = some u := rfl

theorem dec_succ (corr : ℕ → Bool) {n : ℕ} (u : Symp (Pos (n + 1)) F2) :
    dec corr (n + 1) u = flagRule (top n) (corr n) fun j => dec corr n (res j u) := rfl

/-- **The hierarchical decoder is equivariant** under the normalizer: for an ideal Bell record
`ρ ∈ N n` and a fault frame `u`, the decoding of `ρ + u` is the decoding of `u` shifted by the
logical value of `ρ`. -/
theorem dec_add (corr : ℕ → Bool) : ∀ (n : ℕ) {ρ : Symp (Pos n) F2}, ρ ∈ N n →
    ∀ u, dec corr n (ρ + u) = (dec corr n u).map (L n ρ + ·)
  | 0, _, _, _ => rfl
  | n + 1, ρ, hρ, u => by
    have hρ' := mem_N_succ.1 hρ
    have h1 : (fun j => dec corr n (res j (ρ + u))) =
        fun j => (dec corr n (res j u)).map (blockOf (lift n ρ) j + ·) := by
      funext j
      rw [map_add, dec_add corr n (hρ'.1 j), blockOf_lift]
    rw [dec_succ, dec_succ, h1, flagRule_map _ _ _ hρ'.2, L_succ]
    rfl

/-- The decoder of a fault-free frame: every level is decoded to `0`. -/
theorem dec_zero_frame (corr : ℕ → Bool) : ∀ n, dec corr n 0 = some 0
  | 0 => rfl
  | n + 1 => by
    rw [dec_succ]
    exact flagRule_of_forall_zero _ _ _ fun j => by rw [map_zero, dec_zero_frame corr n]

/-! ### Error detection at every level: the post-selected tower -/

/-- Error detection at every level (no flagged correction). -/
def edCorr : ℕ → Bool := fun _ => false

/-- **With error detection at every level, the hierarchical decoder accepts exactly the normalizer
of the concatenated code**, and decodes it by the logical map. -/
theorem dec_ed : ∀ (n : ℕ) (u : Symp (Pos n) F2),
    (u ∈ N n → dec edCorr n u = some (L n u)) ∧ (u ∉ N n → dec edCorr n u = none)
  | 0, u => ⟨fun _ => rfl, fun h => absurd (mem_N_zero u) h⟩
  | n + 1, u => by
    set vals := fun j => dec edCorr n (res j u) with hvals
    have hdec : dec edCorr (n + 1) u = flagRule (top n) false vals := rfl
    by_cases hall : ∀ j, res j u ∈ N n
    · have hv : ∀ j, vals j = some (L n (res j u)) := fun j => (dec_ed n _).1 (hall j)
      have hE : erased vals = ∅ := by
        ext j
        simp [erased, hv j]
      have hfl : flat vals = lift n u := by
        rw [lift_apply, flat]
        congr 1
        funext j
        rw [hv j]
        rfl
      refine ⟨fun hu => ?_, fun hu => ?_⟩
      · have := flagRule_eq_some_of (top n) false vals (w := 0) (by rw [hE]; simp)
          (onBlocks_zero _) (by rw [hfl, add_zero]; exact (mem_N_succ.1 hu).2)
        rw [hdec, this, hfl, add_zero, L_succ]
        rfl
      · have hl : lift n u ∉ (top n).N := fun h => hu (mem_N_succ.2 ⟨hall, h⟩)
        rw [hdec]
        refine (flagRule_eq_none_iff _ _ _).2 ?_
        rintro ⟨-, w, hw, hN⟩
        rw [hE] at hw
        rw [eq_zero_of_onBlocks_empty hw, add_zero, hfl] at hN
        exact hl hN
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hvj : vals j = none := (dec_ed n _).2 hj
      refine ⟨fun hu => absurd ((mem_N_succ.1 hu).1 j) hj, fun _ => ?_⟩
      rw [hdec]
      refine (flagRule_eq_none_iff _ _ _).2 ?_
      rintro ⟨hcard, -⟩
      have hj' : j ∈ erased vals := by simp [erased, hvj]
      have := card_pos.2 ⟨j, hj'⟩
      simp only [Bool.toNat_false] at hcard
      omega

theorem dec_ed_of_mem {n : ℕ} {u : Symp (Pos n) F2} (h : u ∈ N n) :
    dec edCorr n u = some (L n u) :=
  (dec_ed n u).1 h

theorem dec_ed_of_not_mem {n : ℕ} {u : Symp (Pos n) F2} (h : u ∉ N n) :
    dec edCorr n u = none :=
  (dec_ed n u).2 h

/-- **The post-selected outcome of a level-`n` frame**: `none` if the hierarchical error
detection fires, `some true` if it is accepted with the ideal logical value, `some false` if it
is accepted with a logical error. -/
noncomputable def semED (n : ℕ) (u : Symp (Pos n) F2) : AncillaFactory.Outcome :=
  (dec edCorr n u).map fun v => decide (v = 0)

theorem semED_zero (u : Symp (Pos 0) F2) : semED 0 u = some (decide (u = 0)) := rfl

theorem semED_eq_none_iff {n : ℕ} {u : Symp (Pos n) F2} : semED n u = none ↔ u ∉ N n := by
  by_cases h : u ∈ N n
  · simp [semED, dec_ed_of_mem h, h]
  · simp [semED, dec_ed_of_not_mem h, h]

theorem semED_eq_some_iff {n : ℕ} {u : Symp (Pos n) F2} {b : Bool} :
    semED n u = some b ↔ u ∈ N n ∧ decide (L n u = 0) = b := by
  by_cases h : u ∈ N n
  · simp [semED, dec_ed_of_mem h, h]
  · simp [semED, dec_ed_of_not_mem h, h]

/-- The decision of the top code of level `n + 1` on the logical values `vals` of its blocks,
with error detection. -/
noncomputable def semTop (n : ℕ) (vals : Lev n → Symp (KA n) F2) : AncillaFactory.Outcome :=
  (flagRule (top n) false fun j => some (vals j)).map fun v => decide (v = 0)

theorem semTop_zero (n : ℕ) : semTop n (fun _ => 0) = some true := by
  rw [semTop, flagRule_of_forall_zero _ _ _ fun _ => rfl]
  rfl

/-- **An accepted logical error of a top code needs two wrong blocks.** -/
theorem two_le_of_semTop_false {n : ℕ} {vals : Lev n → Symp (KA n) F2}
    (h : semTop n vals = some false) : 2 ≤ #(univ.filter fun j => vals j ≠ 0) := by
  obtain ⟨ℓ, hℓ, hd⟩ := Option.map_eq_some_iff.1 h
  have := two_le_bad_of_flagRule_false _ _ hℓ (by simpa using hd)
  simpa using this

/-- **The level reduction, as a theorem.** The post-selected outcome of a level-`(n + 1)` frame
is `none` when a sub-block is rejected, and otherwise the decision of the top code on the logical
values of the sub-blocks. -/
theorem semED_succ {n : ℕ} (u : Symp (Pos (n + 1)) F2) :
    semED (n + 1) u = if ∃ j, semED n (res j u) = none then none
      else semTop n fun j => L n (res j u) := by
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact semED_eq_none_iff.2 fun hu => semED_eq_none_iff.1 hj ((mem_N_succ.1 hu).1 j)
  · push Not at h
    have hv : (fun j => dec edCorr n (res j u)) = fun j => some (L n (res j u)) :=
      funext fun j => dec_ed_of_mem (not_not.1 (mt semED_eq_none_iff.2 (h j)))
    rw [semED, dec_succ, hv]
    rfl

/-- An accepted and correct frame has logical value `0`. -/
theorem L_eq_zero_of_good {n : ℕ} {v : Symp (Pos n) F2} (h : semED n v = some true) :
    L n v = 0 := by
  simpa using (semED_eq_some_iff.1 h).2

/-- **An accepted and correct sub-block is a fault-free location**: its logical value is `0`, so
the logical frame seen by the top code is supported on the sub-blocks accepted with an error. -/
theorem lift_eq_of_good {n : ℕ} (u : Symp (Pos (n + 1)) F2)
    (h : ∀ j, semED n (res j u) ≠ none) :
    lift n u = assemble fun j => if semED n (res j u) = some false then L n (res j u) else 0 := by
  rw [lift_apply]
  congr 1
  funext j
  split_ifs with hj
  · rfl
  · refine L_eq_zero_of_good ?_
    cases hs : semED n (res j u) with
    | none => exact absurd hs (h j)
    | some b => cases b <;> simp_all

/-! ### The post-selected tower of `C4/C6` rules -/

/-- The sub-blocks accepted with a logical error. -/
noncomputable def badSet (n : ℕ) (u : Symp (Pos (n + 1)) F2) : Finset (Lev n) :=
  univ.filter fun j => semED n (res j u) = some false

/-- The logical values of the sub-blocks accepted with an error, `0` for the others. -/
noncomputable def valsB (n : ℕ) (u : Symp (Pos (n + 1)) F2) (j : Lev n) : Symp (KA n) F2 :=
  if semED n (res j u) = some false then L n (res j u) else 0

/-- **The post-selection rule of the top code of a level-`(n + 1)` frame**: on the set of its
sub-blocks accepted with an error it decides as the top code on their logical values; a rejection
needs a bad sub-block, and an accepted logical error two (`C4` detects one bad qubit, `C6` one bad
pair). -/
noncomputable def nodeRule (n : ℕ) (u : Symp (Pos (n + 1)) F2) : KnillTower.Rule (Lev n) 2 where
  decide S := if S = badSet n u then semTop n (valsB n u)
    else (KnillTower.Rule.strict (Lev n) 2).decide S
  rej S h := by
    split_ifs at h with hS
    · subst hS
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have h0 : valsB n u = fun _ => 0 := funext fun j => by
        have hj : j ∉ badSet n u := by rw [hne]; exact notMem_empty j
        simp only [badSet, mem_filter, mem_univ, true_and] at hj
        simp [valsB, hj]
      rw [h0, semTop_zero] at h
      exact Option.some_ne_none _ h
    · exact (KnillTower.Rule.strict (Lev n) 2).rej S h
  bad S h := by
    split_ifs at h with hS
    · subst hS
      refine (two_le_of_semTop_false h).trans (card_le_card fun j hj => ?_)
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [badSet, mem_filter, mem_univ, true_and]
      by_contra hb
      exact hj (by simp [valsB, hb])
    · exact (KnillTower.Rule.strict (Lev n) 2).bad S h

/-- **The tower of rules of a level-`n` frame**: the rule of the top code, and the towers of the
sub-blocks. -/
noncomputable def rulesOf : (n : ℕ) → Symp (Pos n) F2 → Rules Lev 2 n
  | 0, _ => PUnit.unit
  | n + 1, u => (nodeRule n u, fun j => rulesOf n (res j u))

/-- **The hierarchical post-selected decoding is the outcome of the `C4/C6` tower**: for every
frame `u` of level `n`, its post-selected outcome is `KnillHTower.outcome` of the tower of
`C4`/`C6` rules on the faulty qubits (the support of `u`). This is the recursion of
`KnillTower.outcome`, now derived from the decoding: a sub-block accepted and correct acts on the
level above as a fault-free location, one accepted with an error as a faulty location. -/
theorem semED_eq_outcome : ∀ (n : ℕ) (u : Symp (Pos n) F2),
    semED n u = outcome n (rulesOf n u) (Symp.support u)
  | 0, u => by
    rw [outcome_zero, semED_zero]
    by_cases hu : u = 0
    · subst hu
      simp
    · have hne : (Symp.support u).Nonempty :=
        nonempty_iff_ne_empty.2 (by rwa [Ne, Symp.support_eq_empty])
      simp [hu, hne]
  | n + 1, u => by
    rw [outcome_succ]
    have hsub : ∀ j, outcome n ((rulesOf (n + 1) u).2 j) (sub j (Symp.support u)) =
        semED n (res j u) := fun j => by
      rw [sub_support]
      exact (semED_eq_outcome n (res j u)).symm
    simp only [hsub]
    rw [semED_succ]
    split_ifs with h
    · rfl
    · change _ = (nodeRule n u).decide (badSet n u)
      simp only [nodeRule, ite_true]
      congr 1
      funext j
      push Not at h
      simp only [valsB]
      split_ifs with hj
      · rfl
      · refine L_eq_zero_of_good ?_
        cases hs : semED n (res j u) with
        | none => exact absurd hs (h j)
        | some b => cases b <;> simp_all

/-- **An accepted logical error of the hierarchical decoding contains a malignant set** of the
`C4/C6` tower: two `C6` pairs (or two `C4` qubits at level `1`) each containing a malignant set
of the level below. -/
theorem semED_exists_mal {n : ℕ} {u : Symp (Pos n) F2} (h : semED n u = some false) :
    ∃ W ∈ mal Lev 2 n, W ⊆ Symp.support u :=
  exists_mal_of_bad n (rulesOf n u) _ (by rw [← semED_eq_outcome]; exact h)

/-- A frame that is not accepted and correct has a faulty qubit. -/
theorem semED_support_nonempty {n : ℕ} {u : Symp (Pos n) F2} (h : semED n u ≠ some true) :
    (Symp.support u).Nonempty :=
  nonempty_of_ne_good (by norm_num) n (rulesOf n u) _ (by rwa [← semED_eq_outcome])

/-- **The bound of the `C4/C6` tower**: `B_1 = C(4, 2) r ^ 2 = 6 r ^ 2` and
`B_{n+2} = C(3, 2) B_{n+1} ^ 2 = 3 B_{n+1} ^ 2`, so `B_{n+1} = (18 r ^ 2) ^ (2 ^ n) / 3`. -/
theorem hbound_knill (r : ℝ) : ∀ n, hbound Lev 2 r (n + 1) = (18 * r ^ 2) ^ (2 ^ n) / 3
  | 0 => by
    simp only [hbound, card_lev_zero]
    norm_num [Nat.choose]
    ring
  | n + 1 => by
    rw [hbound, hbound_knill r n, card_lev_succ, pow_succ 2 n, pow_mul]
    norm_num [Nat.choose]
    ring

/-! ### Knill's decoding: detection at the `C4` level, flagged correction at the `C6` levels -/

/-- Knill's decoding: error detection at level `1` (`C4`), flagged correction at every `C6`
level. -/
def knillCorr : ℕ → Bool
  | 0 => false
  | _ + 1 => true

/-- **The witness sets of Knill's decoding** at level `n`: `(wit n).1` for a decoding that is
not correct (flagged or wrong), `(wit n).2` for a wrong one. At level `1` (`C4` with detection)
one faulty qubit may flag, two give a wrong value. At a `C6` level with flagged correction a
wrong value needs two blocks that are not correct, and a decoding that is not correct needs that
or one wrong block. -/
def wit : (n : ℕ) → Finset (Finset (Pos n)) × Finset (Finset (Pos n))
  | 0 => ({univ}, {univ})
  | 1 => (step 0 1 (wit 0).1, step 0 2 (wit 0).2)
  | n + 2 => (step (n + 1) 2 (wit (n + 1)).1 ∪ step (n + 1) 1 (wit (n + 1)).2,
      step (n + 1) 2 (wit (n + 1)).1)

/-- **Witnesses of Knill's decoding**: a level-`n` decoding that is not correct contains a member
of `(wit n).1` among its faulty qubits, a wrong one (accepted, nonzero) a member of `(wit n).2`. -/
theorem dec_knill_wit : ∀ (n : ℕ) (u : Symp (Pos n) F2),
    (dec knillCorr n u ≠ some 0 → ∃ W ∈ (wit n).1, W ⊆ Symp.support u) ∧
    (dec knillCorr n u ≠ none → dec knillCorr n u ≠ some 0 → ∃ W ∈ (wit n).2,
      W ⊆ Symp.support u)
  | 0, u => by
    have key : dec knillCorr 0 u ≠ some 0 → (Symp.support u).Nonempty := fun h =>
      nonempty_iff_ne_empty.2 (by rw [Ne, Symp.support_eq_empty]; exact fun hu => h (by
        rw [hu]; rfl))
    exact ⟨fun h => exists_univ_of_nonempty (key h), fun _ h => exists_univ_of_nonempty (key h)⟩
  | 1, u => by
    set vals := fun j => dec knillCorr 0 (res j u) with hvals
    have hdec : dec knillCorr 1 u = flagRule (top 0) false vals := rfl
    refine ⟨fun h => ?_, fun hn h => ?_⟩
    · rw [hdec] at h
      obtain ⟨j, hj⟩ := exists_ne_of_flagRule_ne _ _ _ h
      obtain ⟨W, hW, hWs⟩ := (dec_knill_wit 0 (res j u)).1 hj
      exact exists_step (T := {j}) (by simp) fun x hx => by
        rw [mem_singleton.1 hx, sub_support]
        exact ⟨W, hW, hWs⟩
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn
      rw [hdec] at hℓ h
      have hℓ0 : ℓ ≠ 0 := fun h0 => h (by rw [hℓ, h0])
      refine exists_step (two_le_bad_of_flagRule_false _ _ hℓ hℓ0) fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [sub_support]
      exact (dec_knill_wit 0 (res x u)).2 hx.1 hx.2
  | n + 2, u => by
    set vals := fun j => dec knillCorr (n + 1) (res j u) with hvals
    have hdec : dec knillCorr (n + 2) u = flagRule (top (n + 1)) true vals := rfl
    refine ⟨fun h => ?_, fun hn h => ?_⟩
    · rw [hdec] at h
      rcases ne_of_flagRule_true _ _ h with h2 | ⟨j, hj1, hj2⟩
      · obtain ⟨W, hW, hWs⟩ := exists_step h2 fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx
          rw [sub_support]
          exact (dec_knill_wit (n + 1) (res x u)).1 hx
        exact ⟨W, mem_union_left _ hW, hWs⟩
      · obtain ⟨W, hW, hWs⟩ := exists_step (k := 1) (T := {j}) (by simp) fun x hx => by
          rw [mem_singleton.1 hx, sub_support]
          exact (dec_knill_wit (n + 1) (res j u)).2 hj1 hj2
        exact ⟨W, mem_union_right _ hW, hWs⟩
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn
      rw [hdec] at hℓ h
      have hℓ0 : ℓ ≠ 0 := fun h0 => h (by rw [hℓ, h0])
      refine exists_step (two_le_ne_of_flagRule_true _ _ hℓ hℓ0) fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [sub_support]
      exact (dec_knill_wit (n + 1) (res x u)).1 hx

/-- The weights of the witnesses of Knill's decoding with rate `r` per qubit:
`(η_0, β_0) = (r, r)`, `(η_1, β_1) = (4 r, 6 r ^ 2)` (`C4`: `C(4, 1)` and `C(4, 2)`), and at a
`C6` level `η' = 3 η ^ 2 + 3 β`, `β' = 3 η ^ 2` (`C(3, 2) = C(3, 1) = 3`). -/
def eb (r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r, r)
  | 1 => (4 * r, 6 * r ^ 2)
  | n + 2 => (3 * (eb r (n + 1)).1 ^ 2 + 3 * (eb r (n + 1)).2, 3 * (eb r (n + 1)).1 ^ 2)

/-- **The weight of the witnesses of Knill's decoding.** -/
theorem sum_wit_le {r : ℝ} (hr : 0 ≤ r) : ∀ n,
    ∑ W ∈ (wit n).1, ∏ _π ∈ W, r ≤ (eb r n).1 ∧ ∑ W ∈ (wit n).2, ∏ _π ∈ W, r ≤ (eb r n).2
  | 0 => ⟨sum_univ_le (fun _ => r) fun _ => le_rfl, sum_univ_le (fun _ => r) fun _ => le_rfl⟩
  | 1 => by
    have h0 := sum_wit_le hr 0
    refine ⟨(sum_step_le (k := 1) (fun _ => r) (fun _ => hr) fun _ => h0.1).trans ?_,
      (sum_step_le (k := 2) (fun _ => r) (fun _ => hr) fun _ => h0.2).trans ?_⟩ <;>
    · simp only [card_lev_zero, eb]
      norm_num [Nat.choose]
  | n + 2 => by
    have h1 := sum_wit_le hr (n + 1)
    have hs2 := sum_step_le (k := 2) (fun _ => r) (fun _ => hr) fun _ => h1.1
    have hs1 := sum_step_le (k := 1) (fun _ => r) (fun _ => hr) fun _ => h1.2
    rw [card_lev_succ] at hs1 hs2
    have c2 : ((Nat.choose 3 2 : ℕ) : ℝ) = 3 := by norm_num [Nat.choose]
    have c1 : ((Nat.choose 3 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [c2] at hs2
    rw [c1, pow_one] at hs1
    refine ⟨(sum_union_le_add fun _ => hr).trans ?_, hs2⟩
    change _ ≤ 3 * (eb r (n + 1)).1 ^ 2 + 3 * (eb r (n + 1)).2
    linarith

theorem eb_nonneg {r : ℝ} (hr : 0 ≤ r) : ∀ n, 0 ≤ (eb r n).1 ∧ 0 ≤ (eb r n).2
  | 0 => ⟨hr, hr⟩
  | 1 => ⟨by simp only [eb]; positivity, by simp only [eb]; positivity⟩
  | n + 2 => by
    have h := eb_nonneg hr (n + 1)
    simp only [eb]
    constructor <;> nlinarith [h.1, h.2]

/-- **Knill's decoding below threshold**: with `0 ≤ r ≤ 1 / 468`, at the level `2 k + 1` a
decoding that is not correct, and a wrong one, have witness weight at most
`(468 r) ^ (2 ^ k) / 117`: the failure probability decreases doubly exponentially in the number of
`C6` levels (a `C6` level squares the failure rate every second level, because one wrong block
makes the level above flag, and only the level after corrects it). -/
theorem eb_odd_le {r : ℝ} (hr : 0 ≤ r) (hr1 : 468 * r ≤ 1) : ∀ k : ℕ,
    (eb r (2 * k + 1)).1 ≤ (468 * r) ^ (2 ^ k) / 117 ∧
      (eb r (2 * k + 1)).2 ≤ (468 * r) ^ (2 ^ k) / 117
  | 0 => by
    simp only [eb, pow_zero, pow_one]
    constructor <;> nlinarith
  | k + 1 => by
    have ih := eb_odd_le hr hr1 k
    have hnn := eb_nonneg hr (2 * k + 1)
    set a := (468 * r) ^ (2 ^ k) / 117 with ha
    have hx0 : 0 ≤ (468 * r) ^ (2 ^ k) := pow_nonneg (by positivity) _
    have hx1 : (468 * r) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by positivity) hr1
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := by rw [ha]; linarith
    have hnext : (468 * r) ^ (2 ^ (k + 1)) / 117 = 117 * a ^ 2 := by
      rw [ha, pow_succ, pow_mul]
      ring
    rw [hnext, show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring]
    set η := (eb r (2 * k + 1)).1
    set β := (eb r (2 * k + 1)).2
    have h1 : (eb r (2 * k + 1 + 1)).1 = 3 * η ^ 2 + 3 * β := rfl
    have h2 : (eb r (2 * k + 1 + 1)).2 = 3 * η ^ 2 := rfl
    have h3 : (eb r (2 * k + 1 + 1 + 1)).1 =
        3 * (eb r (2 * k + 1 + 1)).1 ^ 2 + 3 * (eb r (2 * k + 1 + 1)).2 := rfl
    have h4 : (eb r (2 * k + 1 + 1 + 1)).2 = 3 * (eb r (2 * k + 1 + 1)).1 ^ 2 := rfl
    rw [h3, h4, h1, h2]
    have hη' : 3 * η ^ 2 + 3 * β ≤ 6 * a := by nlinarith [ih.1, ih.2, hnn.1, hnn.2]
    have hη'0 : 0 ≤ 3 * η ^ 2 + 3 * β := by nlinarith [hnn.1, hnn.2]
    have hsq : (3 * η ^ 2 + 3 * β) ^ 2 ≤ 36 * a ^ 2 := by nlinarith
    have hη2 : η ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hnn.1 ih.1 2
    constructor <;> nlinarith

/-! ### Probabilities -/

section Prob

variable {Ev : Type*} [Fintype Ev] [DecidableEq Ev] {w : Finset Ev → ℝ} {π : Ev → ℝ}

/-- **The post-selected `C4/C6` tower, accepted logical error.** Let the frame `F Ψ` of a
level-`(n + 1)` block be produced by the fault path `Ψ` of local stochastic faults at physical
locations sitting at the qubits `pos e`, with total rate at most `P` at every qubit (the support
of `F Ψ` lies in the qubits of the faulty locations). Then the hierarchical error detection
accepts it with a logical error with probability at most `(18 P ^ 2) ^ (2 ^ n) / 3`. -/
theorem prob_semED_bad_le (hw : IsLocalStochastic w π) (n : ℕ) (pos : Ev → Pos (n + 1))
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ x, ∑ e with pos e = x, π e ≤ P)
    (F : Finset Ev → Symp (Pos (n + 1)) F2) (hF : ∀ Ψ, Symp.support (F Ψ) ⊆ Ψ.image pos) :
    ∑ Ψ with semED (n + 1) (F Ψ) = some false, w Ψ ≤ (18 * P ^ 2) ^ (2 ^ n) / 3 := by
  refine (prob_le_of_witness hw pos hP0 hP (mal Lev 2 (n + 1)) _ fun Ψ hΨ => ?_).trans ?_
  · obtain ⟨W, hW, hWs⟩ := semED_exists_mal hΨ
    exact ⟨W, hW, hWs.trans (hF Ψ)⟩
  · rw [← hbound_knill]
    have := sum_mal_le (Lev := Lev) (d := 2) (n + 1) (fun _ => P) (fun _ => hP0) fun _ => le_rfl
    simpa [prod_const] using this

/-- **The post-selected tower rejects rarely enough**: the hierarchical error detection fails to
accept and decode correctly with probability at most `|Pos n| P` (a fault is needed). -/
theorem prob_semED_ne_good_le (hw : IsLocalStochastic w π) (n : ℕ) (pos : Ev → Pos n)
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ x, ∑ e with pos e = x, π e ≤ P)
    (F : Finset Ev → Symp (Pos n) F2) (hF : ∀ Ψ, Symp.support (F Ψ) ⊆ Ψ.image pos) :
    ∑ Ψ with semED n (F Ψ) ≠ some true, w Ψ ≤ Fintype.card (Pos n) * P := by
  refine (prob_le_of_witness hw pos hP0 hP (univ.map ⟨fun x => {x}, singleton_injective⟩) _
    fun Ψ hΨ => ?_).trans ?_
  · obtain ⟨x, hx⟩ := semED_support_nonempty hΨ
    exact ⟨{x}, mem_map_of_mem _ (mem_univ x), singleton_subset_iff.2 (hF Ψ hx)⟩
  · simp [sum_map]

/-- **Knill's decoding is correct with high probability, without post-selection.** With the
faults as in `prob_semED_bad_le`, the decoding of a level-`n` frame with `C4` detection and
flagged `C6` correction fails (flags or is wrong) with probability at most `(eb P n).1`. -/
theorem prob_knill_ne_good_le (hw : IsLocalStochastic w π) (n : ℕ) (pos : Ev → Pos n)
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ x, ∑ e with pos e = x, π e ≤ P)
    (F : Finset Ev → Symp (Pos n) F2) (hF : ∀ Ψ, Symp.support (F Ψ) ⊆ Ψ.image pos) :
    ∑ Ψ with dec knillCorr n (F Ψ) ≠ some 0, w Ψ ≤ (eb P n).1 := by
  refine (prob_le_of_witness hw pos hP0 hP (wit n).1 _ fun Ψ hΨ => ?_).trans ?_
  · obtain ⟨W, hW, hWs⟩ := (dec_knill_wit n (F Ψ)).1 hΨ
    exact ⟨W, hW, hWs.trans (hF Ψ)⟩
  · simpa [prod_const] using (sum_wit_le hP0 n).1

/-- **The threshold of Knill's decoding**: below `P ≤ 1 / 468` per qubit, the decoding at level
`2 k + 1` fails with probability at most `(468 P) ^ (2 ^ k) / 117`. -/
theorem prob_knill_ne_good_le_odd (hw : IsLocalStochastic w π) (k : ℕ)
    (pos : Ev → Pos (2 * k + 1)) {P : ℝ} (hP0 : 0 ≤ P) (hP1 : 468 * P ≤ 1)
    (hP : ∀ x, ∑ e with pos e = x, π e ≤ P)
    (F : Finset Ev → Symp (Pos (2 * k + 1)) F2) (hF : ∀ Ψ, Symp.support (F Ψ) ⊆ Ψ.image pos) :
    ∑ Ψ with dec knillCorr (2 * k + 1) (F Ψ) ≠ some 0, w Ψ ≤ (468 * P) ^ (2 ^ k) / 117 :=
  (prob_knill_ne_good_le hw _ pos hP0 hP F hF).trans (eb_odd_le hP0 hP1 k).1

end Prob

end KnillConcat
