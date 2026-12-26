/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.UnitaryReg
import FTQCLean.Quantum.Channel.Operations

/-!
# The encoded circuit of a chain simulates its effective circuit

This file proves the simulation hypothesis `sim` of `FT.LevelReduction.ofExRec` for the encoded
circuit of a chain of locations (`FT.Chain`): the preparation of a state, `n` gates and the
measurement of a register of encoded blocks with a unitary decoder (`FT.UnitaryReg`).

**The encoded circuit.** Every location of the chain is replaced by its gadget, and a layer of
error correction follows every location but the measurement: the physical operations are, in
time order, `P, EC 0, G 0, EC 1, …, G (n - 1), EC n, M`. The physical locations form any finite
type `Loc`, each attached to a *slot* (`FT.Slot`): the gadget of the location `ℓ` of the chain,
or the error correction `EC i` on the block `b`. The extended rectangle of `ℓ` consists of the
locations of the gadget of `ℓ` and of the error corrections before and after it
(`FT.exRec`). A realization of the encoded circuit confined to a fault path `Φ ⊆ Loc`
(`FT.EncReal`) chooses, for every gadget, a number of faults at most the number of locations
of `Φ` in it and a quantum channel realized by the gadget with that many faults
(`FT.Gadget` is the set of Kraus families realized with `s` faults). Its outcome distribution
is that of the measurement gadget (`FT.EncReal.out`).

**The simulation** (`FT.EncReal.exists_effReal_out_eq`). For the fault path `Φ`, let `bad Φ`
be the locations of the chain whose truncated extended rectangle is bad (`FT.truncBad`). The
error correction between the locations `ℓ` and `ℓ + 1` is grouped with `ℓ + 1` if `ℓ + 1` is
bad and with `ℓ` otherwise; conjugating every group by the unitary decoder gives an operation
on logical qubits and syndrome. At a good location the group is correct on inputs with the
errors left by the preceding error correction, so that it is, on the syndromes these inputs
can have, the ideal operation tensored with an operation on the syndrome
(`FT.UnitaryReg.exists_conj_mul_filt_eq_kronecker`, `FT.UnitaryReg.exists_mul_eq_replicateCol`,
`FT.UnitaryReg.trace_effect_mul_eq`); at a bad location it is an arbitrary channel. This is a
realization of the effective circuit (`FT.Chain.effCircuit`, with the syndrome as environment)
confined to `bad Φ` with the outcome distribution of the encoded circuit.

**Level reduction.** With this simulation, the hypothesis `sim` of `FT.LevelReduction.ofExRec`
is a theorem: `FT.EncodedChain.levelReduction` is the level reduction of the encoded circuit
(`FT.EncodedChain.encCircuit`) to the effective circuit, and
`FT.EncodedChain.levelReduces` the effective noise rate `A.choose (t + 1) * p ^ (t + 1)`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (moving the unitary decoder
from the output to the input, good exRecs becoming ideal locations and bad ones effective faults,
truncated exRecs); Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 14.5.

## Main definitions

* `FT.Slot`, `FT.exRec`, `FT.EncodedChain.bad`: slots of physical locations, extended
  rectangles, bad truncated extended rectangles.
* `FT.FTGadgets`: gadgets for a chain satisfying the conditions of fault tolerance.
* `FT.EncReal`: realizations of the encoded circuit confined to a fault path.
* `FT.EncodedChain.encCircuit`: the encoded circuit as a `NoisyCircuit`.
* `FT.EncodedChain.levelReduction`: its level reduction to the effective circuit.

## Main statements

* `FT.EncodedChain.add_le_of_notMem_bad`: the faults of a good truncated exRec.
* `FT.EncReal.exists_effReal_out_eq`: the simulation of the encoded circuit by the effective
  circuit confined to the bad locations.
* `FT.EncodedChain.levelReduces`: the effective noise rate.
-/

open Matrix Finset
open scoped Kronecker

namespace FT

/-! ### Truncation along a list -/

section TruncBad

variable {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀] (E : Loc₀ → Finset Loc₁)
  (t : ℕ)

/-- The bad truncated exRecs of a suffix of the time order are bad for the whole order. -/
theorem truncBad_subset_append (l₁ l₂ : List Loc₀) (Φ : Finset Loc₁) :
    truncBad E t l₂ Φ ⊆ truncBad E t (l₁ ++ l₂) Φ := by
  induction l₁ with
  | nil => exact subset_rfl
  | cons L l ih =>
    simp only [List.cons_append, truncBad]
    split_ifs
    · exact ih.trans (subset_insert _ _)
    · exact ih

/-- Whether a location is bad is decided when the truncation reaches it. -/
theorem mem_truncBad_append_iff {L : Loc₀} {l₁ : List Loc₀} (hL : L ∉ l₁) (l₂ : List Loc₀)
    (Φ : Finset Loc₁) : L ∈ truncBad E t (l₁ ++ l₂) Φ ↔ L ∈ truncBad E t l₂ Φ := by
  induction l₁ with
  | nil => rfl
  | cons L' l ih =>
    have hne : L ≠ L' := fun h ↦ hL (h ▸ List.mem_cons_self)
    have ih' := ih fun h ↦ hL (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, truncBad]
    split_ifs
    · rw [mem_insert, ih']; simp [hne]
    · exact ih'

/-- A location whose truncated exRec is good has at most `t` faults in it. -/
theorem card_le_of_notMem_truncBad_cons {L : Loc₀} {l : List Loc₀} {Φ : Finset Loc₁}
    (h : L ∉ truncBad E t (L :: l) Φ) : #(Φ ∩ (E L \ (truncBad E t l Φ).biUnion E)) ≤ t := by
  simp only [truncBad] at h
  split_ifs at h with hb
  · exact absurd (mem_insert_self _ _) h
  · omega

end TruncBad

/-! ### Slots, extended rectangles and bad locations -/

/-- The slot of a physical location of the encoded circuit of a chain: the gadget of the
location `ℓ` of the chain, or the error correction `EC i`, after the location `i`, on the
block `b` (Trivedi, NAT3045 (2026), Part 3, §1.3). -/
inductive Slot (β : Type) where
  | gadget (ℓ : ℕ)
  | ec (i : ℕ) (b : β)
  deriving DecidableEq

/-- The slots of the extended rectangle of the location `ℓ`: its gadget and the error
corrections before and after it. -/
def Slot.InExRec {β : Type} (ℓ : ℕ) : Slot β → Prop
  | gadget ℓ' => ℓ' = ℓ
  | ec i _ => i = ℓ ∨ i + 1 = ℓ

instance {β : Type} (ℓ : ℕ) : DecidablePred (Slot.InExRec (β := β) ℓ) := fun s ↦ by
  cases s <;> unfold Slot.InExRec <;> infer_instance

variable {β : Type} [Fintype β] [DecidableEq β] {Loc : Type} [Fintype Loc] [DecidableEq Loc]

/-- The extended rectangle of the location `ℓ` of the chain: the physical locations of its
gadget and of the error corrections before and after it (Trivedi, NAT3045 (2026), Part 3,
§1.3). -/
def exRec (own : Loc → Slot β) (ℓ : ℕ) : Finset Loc :=
  univ.filter fun x ↦ (own x).InExRec ℓ

/-- The number of locations of the fault path `Φ` in the slot `s`. -/
def slotCount (own : Loc → Slot β) (Φ : Finset Loc) (s : Slot β) : ℕ :=
  #(Φ.filter fun x ↦ own x = s)

namespace EncodedChain

variable (own : Loc → Slot β) (n t : ℕ)

/-- The locations of the chain with `n` gates whose truncated extended rectangle is bad for
the fault path `Φ`, the code correcting `t` errors (Trivedi, NAT3045 (2026), Part 3, §1.3). -/
def bad (Φ : Finset Loc) : Finset (Fin (n + 2)) :=
  truncBad (fun ℓ ↦ exRec own ℓ.val) t (List.finRange (n + 2)) Φ

/-- The location `k` (a natural number) is a bad location of the chain. -/
def IsBad (Φ : Finset Loc) (k : ℕ) : Prop :=
  ∃ h : k < n + 2, (⟨k, h⟩ : Fin (n + 2)) ∈ bad own n t Φ

instance (Φ : Finset Loc) (k : ℕ) : Decidable (IsBad own n t Φ k) := by
  unfold IsBad; infer_instance

omit [Fintype β] [DecidableEq β] in
theorem isBad_iff (Φ : Finset Loc) (ℓ : Fin (n + 2)) : IsBad own n t Φ ℓ.val ↔ ℓ ∈ bad own n t Φ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ℓ.isLt, h⟩⟩

omit [Fintype β] [DecidableEq β] in
theorem bad_empty : bad own n t (∅ : Finset Loc) = ∅ := truncBad_empty _ _ _

/-- **The faults of a good truncated exRec** (Trivedi, NAT3045 (2026), Part 3, §1.3). If the
location `ℓ` of the chain is not bad, the faults in its gadget, in the error correction before
it and, unless the next location is bad, in the error correction after it, are at most `t`. -/
theorem add_le_of_notMem_bad {Φ : Finset Loc} {ℓ : Fin (n + 2)} (hℓ : ℓ ∉ bad own n t Φ) :
    slotCount own Φ (.gadget ℓ.val) +
        (if 1 ≤ ℓ.val then ∑ b, slotCount own Φ (.ec (ℓ.val - 1) b) else 0) +
        (if IsBad own n t Φ (ℓ.val + 1) then 0 else ∑ b, slotCount own Φ (.ec ℓ.val b)) ≤ t := by
  classical
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange ℓ)
  have hnd := List.nodup_finRange (n + 2)
  have hpw := List.pairwise_lt_finRange (n + 2)
  rw [hl] at hnd hpw
  have hℓ₁ : ℓ ∉ l₁ := fun h ↦ (List.nodup_append.mp hnd).2.2 ℓ h ℓ List.mem_cons_self rfl
  have hlt : ∀ L ∈ l₂, ℓ < L := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1
  set E : Fin (n + 2) → Finset Loc := fun ℓ ↦ exRec own ℓ.val with hE
  have hbad : bad own n t Φ = truncBad E t (l₁ ++ ℓ :: l₂) Φ := by rw [bad, hl]
  have h1 : ℓ ∉ truncBad E t (ℓ :: l₂) Φ := by
    rwa [← mem_truncBad_append_iff E t hℓ₁, ← hbad]
  have hcard := card_le_of_notMem_truncBad_cons E t h1
  have hsub : ∀ L ∈ truncBad E t l₂ Φ, ℓ < L ∧ L ∈ bad own n t Φ := fun L hL ↦
    ⟨hlt L (by simpa using truncBad_subset E t l₂ Φ hL),
      by rw [hbad, show l₁ ++ ℓ :: l₂ = (l₁ ++ [ℓ]) ++ l₂ by simp]
         exact truncBad_subset_append E t _ _ Φ hL⟩
  -- the slots counted
  let T : Slot β → Prop := fun s ↦
    s.InExRec ℓ.val ∧ ¬ (∃ b, s = .ec ℓ.val b ∧ IsBad own n t Φ (ℓ.val + 1))
  have hT : Φ.filter (fun x ↦ T (own x)) ⊆ Φ ∩ (E ℓ \ (truncBad E t l₂ Φ).biUnion E) := by
    intro x hx
    obtain ⟨hxΦ, hxT, hxb⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨hxΦ, mem_sdiff.mpr ⟨by simp [hE, exRec, hxT], fun hx' ↦ ?_⟩⟩
    obtain ⟨L, hL, hxL⟩ := mem_biUnion.mp hx'
    obtain ⟨hlt', hLbad⟩ := hsub L hL
    have hxL' : (own x).InExRec L.val := (mem_filter.mp hxL).2
    have hlt'' : ℓ.val < L.val := hlt'
    revert hxT hxb hxL'
    cases own x with
    | gadget g => intro h1 _ h2; simp only [Slot.InExRec] at h1 h2; omega
    | ec i b =>
      intro h1 h3 h2
      simp only [Slot.InExRec] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · refine h3 ⟨b, by rw [h1], ?_⟩
        have hL1 : L.val = ℓ.val + 1 := by omega
        exact ⟨by omega, by
          have : (⟨ℓ.val + 1, by omega⟩ : Fin (n + 2)) = L := Fin.ext hL1.symm
          rw [this]; exact hLbad⟩
      · omega
      · omega
  refine le_trans ?_ (le_trans (card_le_card hT) hcard)
  -- count the slots of `T`
  simp only [slotCount, card_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := Φ)]
  rw [show (if 1 ≤ ℓ.val then ∑ x ∈ Φ, ∑ b, (if own x = Slot.ec (ℓ.val - 1) b then 1 else 0)
      else 0) = ∑ x ∈ Φ, (if 1 ≤ ℓ.val then ∑ b, (if own x = Slot.ec (ℓ.val - 1) b then 1 else 0)
      else 0) by split_ifs <;> simp,
    show (if IsBad own n t Φ (ℓ.val + 1) then 0
      else ∑ x ∈ Φ, ∑ b, (if own x = Slot.ec ℓ.val b then 1 else 0)) =
      ∑ x ∈ Φ, (if IsBad own n t Φ (ℓ.val + 1) then 0
        else ∑ b, (if own x = Slot.ec ℓ.val b then 1 else 0)) by split_ifs <;> simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  cases own x with
  | gadget g =>
    simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, ite_self, add_zero, T,
      Slot.InExRec, Slot.gadget.injEq]
    split_ifs <;> simp_all
  | ec i b₀ =>
    have hs : ∀ j, ∑ b, (if Slot.ec i b₀ = Slot.ec j b then 1 else 0 : ℕ) =
        if i = j then 1 else 0 := fun j ↦ by
      by_cases h : i = j <;> simp [h]
    simp only [hs, reduceCtorEq, ite_false, zero_add, T, Slot.InExRec]
    have hex : (∃ b, Slot.ec i b₀ = Slot.ec ℓ.val b ∧ IsBad own n t Φ (ℓ.val + 1)) ↔
        i = ℓ.val ∧ IsBad own n t Φ (ℓ.val + 1) :=
      ⟨fun ⟨_, h, h'⟩ ↦ ⟨(Slot.ec.inj h).1, h'⟩, fun ⟨h, h'⟩ ↦ ⟨b₀, by rw [h], h'⟩⟩
    simp only [hex]
    split_ifs <;> first | omega | (exfalso; tauto)

end EncodedChain

/-! ### Kraus families: optional parts, products, decoding -/

section Families

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]

/-- The Kraus family `E` if `p` holds, and the identity otherwise. -/
noncomputable def optK (p : Prop) [Decidable p] (E : KrausFamily X X) : KrausFamily X X :=
  if p then E else KrausFamily.single 1

theorem optK_map (p : Prop) [Decidable p] (E : KrausFamily X X) (ρ : Matrix X X ℂ) :
    (optK p E).map ρ = if p then E.map ρ else ρ := by
  unfold optK
  split_ifs <;> simp [KrausFamily.map_single]

theorem isTP_optK (p : Prop) [Decidable p] {E : KrausFamily X X} (hE : E.IsTP) :
    (optK p E).IsTP := by
  unfold optK
  split_ifs
  · exact hE
  · rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, conjTranspose_one,
      Matrix.one_mul]

/-- An error correction grouped either before or after a cut acts once. -/
theorem optK_map_optK_not (p : Prop) [Decidable p] (E : KrausFamily X X) (ρ : Matrix X X ℂ) :
    (optK p E).map ((optK (¬p) E).map ρ) = E.map ρ := by
  rw [optK_map, optK_map]
  by_cases hp : p <;> simp [hp]

omit [Fintype X] [DecidableEq X] in
/-- A Kraus family followed by the operator `V`. -/
def mulLeftK (V : Matrix Z Y ℂ) (K : KrausFamily X Y) : KrausFamily X Z :=
  ⟨K.Index, fun c ↦ V * K.op c⟩

omit [Fintype Z] [DecidableEq X] in
theorem mulLeftK_map (V : Matrix Z Y ℂ) (K : KrausFamily X Y) (ρ : Matrix X X ℂ) :
    (mulLeftK V K).map ρ = V * K.map ρ * Vᴴ := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change V * K.op c * ρ * (V * K.op c)ᴴ = _
  simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype X] in
theorem isTP_mulLeftK [DecidableEq Y] {V : Matrix Z Y ℂ} (hV : Vᴴ * V = 1)
    {K : KrausFamily X Y} (hK : K.IsTP) : (mulLeftK V K).IsTP := by
  have hK' : ∑ c, (K.op c)ᴴ * K.op c = 1 := hK
  change ∑ c, (V * K.op c)ᴴ * (V * K.op c) = 1
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, hK']

omit [Fintype X] [DecidableEq X] in
/-- A Kraus family preceded by the operator `V`. -/
def mulRightK (K : KrausFamily Y Z) (V : Matrix Y X ℂ) : KrausFamily X Z :=
  ⟨K.Index, fun c ↦ K.op c * V⟩

omit [Fintype Z] [DecidableEq X] in
theorem mulRightK_map (K : KrausFamily Y Z) (V : Matrix Y X ℂ) (ρ : Matrix X X ℂ) :
    (mulRightK K V).map ρ = K.map (V * ρ * Vᴴ) := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change K.op c * V * ρ * (K.op c * V)ᴴ = _
  simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype X] [DecidableEq X] in
theorem effect_mulRightK (K : KrausFamily Y Z) (V : Matrix Y X ℂ) :
    (mulRightK K V).effect = Vᴴ * K.effect * V := by
  rw [KrausFamily.effect, KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change (K.op c * V)ᴴ * (K.op c * V) = _
  simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype X] [DecidableEq X] in
theorem effect_comp (L : KrausFamily Y Z) (K : KrausFamily X Y) :
    (L.comp K).effect = ∑ j, (K.op j)ᴴ * L.effect * K.op j := by
  change ∑ p : L.Index × K.Index, (L.op p.1 * K.op p.2)ᴴ * (L.op p.1 * K.op p.2) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype Y] [DecidableEq X] in
private theorem mul_vecMulVec_mul_conjTranspose (A : Matrix Y X ℂ) (a b : X → ℂ) :
    A * vecMulVec a (star b) * Aᴴ = vecMulVec (A *ᵥ a) (star (A *ᵥ b)) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

omit [DecidableEq X] in
/-- The decoded output of a Kraus family depends only on its map. -/
theorem decodeOut_eq_map {Λ' K' : Type} [Finite Λ'] [Fintype K'] (D : K' → Matrix Λ' Y ℂ)
    (W : KrausFamily X Y) (u v : X → ℂ) :
    decodeOut D W.op u v = (⟨K', D⟩ : KrausFamily Y Λ').map (W.map (vecMulVec u (star v))) := by
  have := Fintype.ofFinite Λ'
  rw [KrausFamily.map_apply, KrausFamily.map_apply, decodeOut]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change _ = D k * (W.op c * vecMulVec u (star v) * (W.op c)ᴴ) * (D k)ᴴ
  rw [mul_vecMulVec_mul_conjTranspose, mul_vecMulVec_mul_conjTranspose]

omit [DecidableEq X] in
theorem decodeOut_congr {Λ' K' : Type} [Finite Λ'] [Fintype K'] (D : K' → Matrix Λ' Y ℂ)
    {W W' : KrausFamily X Y} (h : ∀ ρ, W.map ρ = W'.map ρ) (u v : X → ℂ) :
    decodeOut D W.op u v = decodeOut D W'.op u v := by
  rw [decodeOut_eq_map, decodeOut_eq_map, h]

/-- The measurement of the logical qubits `Λ` in the computational basis, discarding the
syndrome: the Kraus operators `⟨m, k|` for the outcome `m`. -/
def stdMeas {Λ K : Type} [Fintype K] [DecidableEq Λ] [DecidableEq K] (m : Λ) :
    KrausFamily (Λ × K) Unit :=
  ⟨K, fun k ↦ Matrix.of fun _ q ↦ if q = (m, k) then 1 else 0⟩

theorem effect_stdMeas {Λ K : Type} [Fintype K] [DecidableEq Λ] [DecidableEq K]
    (m : Λ) : (stdMeas (K := K) m).effect = Matrix.single m m 1 ⊗ₖ 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [KrausFamily.effect, stdMeas, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, kronecker_apply, Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq,
    Fintype.univ_unit, Finset.sum_singleton]
  by_cases h1 : a = m
  · subst h1
    by_cases h2 : c = a
    · subst h2
      by_cases h3 : b = d
      · subst h3
        simp only [true_and, RCLike.star_def, MonoidWithZeroHom.map_ite_one_zero, mul_ite,
          mul_one, mul_zero, sum_ite_eq, ↓reduceIte, and_self, ite_eq_left_iff, zero_ne_one,
          imp_false, Decidable.not_not]
        exact Finset.mem_univ _
      · simp [h3]
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

theorem kronecker_sum_left {m n p q ι : Type*} [Fintype ι] (A : ι → Matrix m n ℂ)
    (B : Matrix p q ℂ) : (∑ c, A c) ⊗ₖ B = ∑ c, A c ⊗ₖ B := by
  ext ⟨x, k⟩ ⟨y, k'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem sum_single_self {Λ : Type} [Fintype Λ] [DecidableEq Λ] :
    ∑ m : Λ, Matrix.single m m (1 : ℂ) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx])
    (by simp), Matrix.single_apply, Matrix.one_apply]
  by_cases h : a = b <;> simp [h]

end Families

/-! ### Gadgets for a chain and realizations of the encoded circuit -/

variable {X Λ K : Type} [Fintype X] [Fintype Λ] [Fintype K] [DecidableEq X] [DecidableEq Λ]
  [DecidableEq K]

/-- Gadgets for the locations of the chain `C` on the register `R`, satisfying the conditions of
fault tolerance for a code correcting `t` errors (Trivedi, NAT3045 (2026), Part 3, §1.2): a
preparation of `ψ`, a layer of error correction on all the blocks, the gates `U i`, and the
measurement of the logical qubits. The records of the gadgets are in `BP`, `BE`, `BG i`, `BM`. -/
structure FTGadgets (C : Chain Λ) (R : UnitaryReg X Λ K β) (t : ℕ) (BP BE BM : Type)
    (BG : ℕ → Type) [Fintype BP] [Fintype BE] [Fintype BM] [∀ i, Fintype (BG i)] where
  /-- The preparation gadget. -/
  prep : Gadget ℕ Unit X BP
  /-- The error-correction gadget, with faults counted per block. -/
  ec : Gadget (β → ℕ) X X BE
  /-- The gate gadgets. -/
  gate : ∀ i, Gadget ℕ X X (BG i)
  /-- The measurement gadget. -/
  meas : Gadget ℕ X Unit (Λ × BM)
  isFTPrep : IsFTPrep t R.toCodeReg C.ψ prep
  isFTEC : IsFTEC t R.toCodeReg ec
  isFTGate : ∀ i < C.n, IsFTGate t R.toCodeReg R.toCodeReg (C.U i) (gate i)
  isFTMeas : IsFTMeas t R.toCodeReg meas

variable {C : Chain Λ} {R : UnitaryReg X Λ K β} {t : ℕ} {BP BE BM : Type} {BG : ℕ → Type}
  [Fintype BP] [Fintype BE] [Fintype BM] [∀ i, Fintype (BG i)]

/-- A realization of the encoded circuit of the chain confined to the fault path `Φ` of physical
locations attached to slots by `own`: for every gadget a number of faults at most the number of
locations of `Φ` in it, and a quantum channel realized by the gadget with that many faults
(Trivedi, NAT3045 (2026), Part 3, §1.3: the encoded circuit `E(C)` with a fault path; the error
correction `EC i` follows the location `i`). -/
structure EncReal (𝒢 : FTGadgets C R t BP BE BM BG) (own : Loc → Slot β) (Φ : Finset Loc) where
  /-- The faults of the preparation. -/
  sP : ℕ
  le_sP : sP ≤ slotCount own Φ (.gadget 0)
  /-- The realized preparation. -/
  WP : BP → Matrix X Unit ℂ
  mem_WP : WP ∈ 𝒢.prep sP
  isTP_WP : (⟨BP, WP⟩ : KrausFamily Unit X).IsTP
  /-- The faults of the error correction `EC i` on every block. -/
  σ : ℕ → β → ℕ
  le_σ : ∀ i ≤ C.n, ∀ b, σ i b ≤ slotCount own Φ (.ec i b)
  /-- The realized error corrections. -/
  WE : ℕ → BE → Matrix X X ℂ
  mem_WE : ∀ i ≤ C.n, WE i ∈ 𝒢.ec (σ i)
  isTP_WE : ∀ i ≤ C.n, (⟨BE, WE i⟩ : KrausFamily X X).IsTP
  /-- The faults of the gate `G i`. -/
  sG : ℕ → ℕ
  le_sG : ∀ i < C.n, sG i ≤ slotCount own Φ (.gadget (i + 1))
  /-- The realized gates. -/
  WG : ∀ i, BG i → Matrix X X ℂ
  mem_WG : ∀ i < C.n, WG i ∈ 𝒢.gate i (sG i)
  isTP_WG : ∀ i < C.n, (⟨BG i, WG i⟩ : KrausFamily X X).IsTP
  /-- The faults of the measurement. -/
  sM : ℕ
  le_sM : sM ≤ slotCount own Φ (.gadget (C.n + 1))
  /-- The realized measurement. -/
  WM : Λ × BM → Matrix Unit X ℂ
  mem_WM : WM ∈ 𝒢.meas sM
  isTP_WM : (⟨Λ × BM, WM⟩ : KrausFamily X Unit).IsTP

namespace EncReal

variable {𝒢 : FTGadgets C R t BP BE BM BG} {own : Loc → Slot β} {Φ : Finset Loc}
  (r : EncReal 𝒢 own Φ)

/-- The preparation, as a Kraus family. -/
def famP : KrausFamily Unit X := ⟨BP, r.WP⟩

/-- The error correction `EC i`, as a Kraus family. -/
def famE (i : ℕ) : KrausFamily X X := ⟨BE, r.WE i⟩

/-- The gate `G i`, as a Kraus family. -/
def famG (i : ℕ) : KrausFamily X X := ⟨BG i, r.WG i⟩

/-- The measurement, for the outcome `m`, as a Kraus family. -/
def famM (m : Λ) : KrausFamily X Unit := ⟨BM, fun c ↦ r.WM (m, c)⟩

/-- The state before the error correction `EC i`. -/
noncomputable def preEC : ℕ → Matrix X X ℂ
  | 0 => r.famP.map 1
  | i + 1 => (r.famG i).map ((r.famE i).map (preEC i))

/-- The state after the error correction `EC i`. -/
noncomputable def postEC (i : ℕ) : Matrix X X ℂ := (r.famE i).map (r.preEC i)

/-- The outcome distribution of the encoded circuit: the probabilities of the outcomes of the
measurement gadget on the state after the last error correction. -/
noncomputable def out (m : Λ) : ℝ := ((r.famM m).map (r.postEC C.n)).trace.re

/-! #### The grouping of the error corrections -/

/-- The location `k` of the chain is bad. -/
abbrev B (_r : EncReal 𝒢 own Φ) (k : ℕ) : Prop := EncodedChain.IsBad own C.n t Φ k

/-- The error correction `EC i` as the leading part of the location `i + 1`: present if that
location is bad. -/
noncomputable def lead (i : ℕ) : KrausFamily X X := optK (r.B (i + 1)) (r.famE i)

/-- The error correction `EC i` as the trailing part of the location `i`: present if the next
location is not bad. -/
noncomputable def trail (i : ℕ) : KrausFamily X X := optK (¬ r.B (i + 1)) (r.famE i)

/-- The group of operations of the preparation. -/
noncomputable def prepRect : KrausFamily Unit X := (r.trail 0).comp r.famP

/-- The group of operations of the gate `i`. -/
noncomputable def gateRect (i : ℕ) : KrausFamily X X :=
  (r.trail (i + 1)).comp ((r.famG i).comp (r.lead i))

/-- The group of operations of the measurement, for the outcome `m`. -/
noncomputable def measRect (m : Λ) : KrausFamily X Unit := (r.famM m).comp (r.lead C.n)

/-- The state after the groups of the locations `0, …, k`. -/
noncomputable def bnd : ℕ → Matrix X X ℂ
  | 0 => r.prepRect.map 1
  | k + 1 => (r.gateRect k).map (bnd k)

theorem postEC_eq (i : ℕ) : r.postEC i = (r.lead i).map (r.bnd i) := by
  induction i with
  | zero =>
    rw [postEC, preEC, lead, bnd, prepRect, KrausFamily.map_comp, trail, optK_map_optK_not]
  | succ i ih =>
    rw [postEC, preEC, ← postEC, ih, bnd, gateRect, KrausFamily.map_comp,
      KrausFamily.map_comp]
    exact (optK_map_optK_not _ _ _).symm

theorem bnd_eq (i : ℕ) : r.bnd i = (r.trail i).map (r.preEC i) := by
  cases i with
  | zero => rw [bnd, prepRect, KrausFamily.map_comp, preEC]
  | succ i =>
    rw [bnd, gateRect, KrausFamily.map_comp, KrausFamily.map_comp, ← r.postEC_eq, preEC,
      postEC]

theorem bnd_eq_postEC {i : ℕ} (h : ¬ r.B (i + 1)) : r.bnd i = r.postEC i := by
  rw [r.postEC_eq, lead, optK_map, ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem postEC_eq_bnd {i : ℕ} (h : ¬ r.B (i + 1)) : r.postEC i = r.bnd i :=
  (r.bnd_eq_postEC h).symm

/-! #### Counting faults -/

omit [Fintype Loc] [DecidableEq Loc] in
theorem sum_σ_le {i : ℕ} (hi : i ≤ C.n) : ∑ b, r.σ i b ≤ ∑ b, slotCount own Φ (.ec i b) :=
  Finset.sum_le_sum fun b _ ↦ r.le_σ i hi b

omit [Fintype Loc] [DecidableEq Loc] in
theorem le_of_sum_le {i : ℕ} {u : ℕ} (h : ∑ b, r.σ i b ≤ u) (b : β) : r.σ i b ≤ u :=
  le_trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ b)) h

/-- The preparation is good: its faults and those of the error correction after it, unless the
next location is bad, are at most `t`. -/
theorem prep_good (h : (0 : Fin (C.n + 2)) ∉ EncodedChain.bad own C.n t Φ) :
    r.sP + (if r.B 1 then 0 else ∑ b, r.σ 0 b) ≤ t := by
  have h1 := EncodedChain.add_le_of_notMem_bad own C.n t h
  simp only [Fin.val_zero, zero_add, show ¬ (1 ≤ 0) by omega, ite_false, add_zero] at h1
  have := r.le_sP
  have := r.sum_σ_le (Nat.zero_le C.n)
  split_ifs at h1 ⊢ <;> simp only [B] at * <;> omega

/-- The gate `i` is good: the faults of the error correction before it, of the gate, and of the
error correction after it unless the next location is bad, are at most `t`. -/
theorem gate_good {i : ℕ} (hi : i < C.n) (h : C.gateLoc hi ∉ EncodedChain.bad own C.n t Φ) :
    ∑ b, r.σ i b + r.sG i + (if r.B (i + 2) then 0 else ∑ b, r.σ (i + 1) b) ≤ t := by
  have h1 := EncodedChain.add_le_of_notMem_bad own C.n t h
  simp only [Chain.gateLoc, show 1 ≤ i + 1 by omega, ite_true, Nat.add_sub_cancel] at h1
  have := r.le_sG i hi
  have := r.sum_σ_le (i := i) (by omega)
  have := r.sum_σ_le (i := i + 1) (by omega)
  by_cases hb : EncodedChain.IsBad own C.n t Φ (i + 2)
  · simp only [B, hb, ite_true] at h1 ⊢
    omega
  · simp only [B, hb, ite_false] at h1 ⊢
    omega

/-- The measurement is good: the faults of the error correction before it and of the
measurement are at most `t`. -/
theorem meas_good (h : Fin.last (C.n + 1) ∉ EncodedChain.bad own C.n t Φ) :
    ∑ b, r.σ C.n b + r.sM ≤ t := by
  have h1 := EncodedChain.add_le_of_notMem_bad own C.n t h
  simp only [Fin.val_last, show 1 ≤ C.n + 1 by omega, ite_true, Nat.add_sub_cancel] at h1
  have := r.le_sM
  have := r.sum_σ_le (le_refl C.n)
  split_ifs at h1 <;> omega

/-! #### Trace preservation -/

omit [Fintype Loc] [DecidableEq Loc] in
theorem isTP_famE {i : ℕ} (hi : i ≤ C.n) : (r.famE i).IsTP := r.isTP_WE i hi

theorem isTP_prepRect : r.prepRect.IsTP :=
  KrausFamily.IsTP.comp (isTP_optK _ (r.isTP_famE (Nat.zero_le _))) r.isTP_WP

theorem isTP_gateRect {i : ℕ} (hi : i < C.n) : (r.gateRect i).IsTP :=
  KrausFamily.IsTP.comp (isTP_optK _ (r.isTP_famE (by omega)))
    (KrausFamily.IsTP.comp (r.isTP_WG i hi) (isTP_optK _ (r.isTP_famE (by omega))))

theorem sum_effect_measRect : ∑ m, (r.measRect m).effect = 1 := by
  have hM : ∑ m, (r.famM m).effect = 1 := by
    have h : ∑ p : Λ × BM, (r.WM p)ᴴ * r.WM p = 1 := r.isTP_WM
    rw [Fintype.sum_prod_type] at h
    exact h
  have hL : ∑ j, ((r.lead C.n).op j)ᴴ * (r.lead C.n).op j = 1 :=
    isTP_optK _ (r.isTP_famE (le_refl C.n))
  simp only [measRect, effect_comp]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hM, Matrix.mul_one]
  exact hL

/-! #### The effective realization -/

/-- The projector on the syndromes allowed at the input of the gate `i`: all of them if the
gate is bad, those of the errors left by `EC i` otherwise. -/
noncomputable def filtAt (i : ℕ) : Matrix K K ℂ := if r.B (i + 1) then 1 else R.filt (r.σ i)

theorem conjTranspose_filtAt (i : ℕ) : (r.filtAt i)ᴴ = r.filtAt i := by
  unfold filtAt; split_ifs
  · exact conjTranspose_one
  · exact R.conjTranspose_filt _

theorem filtAt_mul_filtAt (i : ℕ) : r.filtAt i * r.filtAt i = r.filtAt i := by
  unfold filtAt; split_ifs
  · exact Matrix.one_mul 1
  · exact R.filt_mul_filt _

/-- The effective realization of the chain, with the syndrome as environment, obtained by
moving the unitary decoder through the encoded circuit (Trivedi, NAT3045 (2026), Part 3, §1.3):
each group of operations, conjugated by the unitary decoder, completed at the good gates. -/
noncomputable def effInit : KrausFamily Unit (Λ × K) := mulLeftK R.ud r.prepRect

/-- The effective gates. -/
noncomputable def effGate (i : ℕ) : KrausFamily (Λ × K) (Λ × K) :=
  extK (conjK R.ud (r.gateRect i)) (C.U i) (r.filtAt i)

/-- The effective measurement. -/
noncomputable def effMeas (m : Λ) : KrausFamily (Λ × K) Unit :=
  if r.B (C.n + 1) then mulRightK (r.measRect m) R.udᴴ else stdMeas m

/-- The correctness of the preparation group when the preparation is good. -/
theorem decodeOut_prepRect (h : (0 : Fin (C.n + 2)) ∉ EncodedChain.bad own C.n t Φ) :
    decodeOut R.dec r.prepRect.op (fun _ ↦ 1) (fun _ ↦ 1) = vecMulVec C.ψ (star C.ψ) := by
  have hg := r.prep_good h
  by_cases hb : r.B 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hg
    have hmap : ∀ ρ, r.prepRect.map ρ = r.famP.map ρ := fun ρ ↦ by
      rw [prepRect, KrausFamily.map_comp, trail, optK_map,
        ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hb))]
    rw [decodeOut_congr _ hmap]
    exact 𝒢.isFTPrep.correct r.sP (by omega) r.WP r.mem_WP
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hg
    have hmap : ∀ ρ, r.prepRect.map ρ = ((r.famE 0).comp r.famP).map ρ := fun ρ ↦ by
      rw [prepRect, KrausFamily.map_comp, KrausFamily.map_comp, trail, optK_map,
        ite_eq_left_of_eq_true _ _ (eq_true hb)]
    rw [decodeOut_congr _ hmap]
    exact 𝒢.isFTPrep.rec_correct 𝒢.isFTEC hg r.mem_WP (r.mem_WE 0 (Nat.zero_le _))

/-- The correctness of the group of a good gate on inputs with the errors left by `EC i`. -/
theorem decodeOut_gateRect {i : ℕ} (hi : i < C.n)
    (h : C.gateLoc hi ∉ EncodedChain.bad own C.n t Φ) {u v : X → ℂ}
    (hu : u ∈ R.err (r.σ i)) (hv : v ∈ R.err (r.σ i)) :
    decodeOut R.dec (r.gateRect i).op u v =
      C.U i * decodeOut R.dec (idK X) u v * (C.U i)ᴴ := by
  have hg := r.gate_good hi h
  have hnb : ¬ r.B (i + 1) := fun hb ↦ h ((EncodedChain.isBad_iff own C.n t Φ _).mp hb)
  by_cases hb : r.B (i + 2)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), add_zero] at hg
    have hmap : ∀ ρ, (r.gateRect i).map ρ = (r.famG i).map ρ := fun ρ ↦ by
      rw [gateRect, KrausFamily.map_comp, KrausFamily.map_comp, trail, lead, optK_map,
        optK_map, ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hb)),
        ite_eq_right_of_eq_false _ _ (eq_false hnb)]
    rw [decodeOut_congr _ hmap]
    exact (𝒢.isFTGate i hi).correct (r.sG i) (r.σ i) hg (r.WG i) (r.mem_WG i hi) u hu v hv
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at hg
    have hmap : ∀ ρ, (r.gateRect i).map ρ = ((r.famE (i + 1)).comp (r.famG i)).map ρ :=
      fun ρ ↦ by
        rw [gateRect, KrausFamily.map_comp, KrausFamily.map_comp, KrausFamily.map_comp, trail,
          lead, optK_map, optK_map, ite_eq_left_of_eq_true _ _ (eq_true hb),
          ite_eq_right_of_eq_false _ _ (eq_false hnb)]
    rw [decodeOut_congr _ hmap]
    exact (𝒢.isFTGate i hi).rect_correct 𝒢.isFTEC hg (r.mem_WG i hi)
      (r.mem_WE (i + 1) (by omega)) hu hv

/-- **The effective realization** of a realization of the encoded circuit: a realization of the
effective circuit of the chain, with the syndrome as environment, confined to the bad locations
(Trivedi, NAT3045 (2026), Part 3, §1.3: good exRecs become faultless locations, bad ones
effective faults). -/
noncomputable def toEff : C.EffReal K (EncodedChain.bad own C.n t Φ) where
  init := r.effInit
  gate := r.effGate
  meas := r.effMeas
  isTP_init := isTP_mulLeftK R.conjTranspose_mul_ud r.isTP_prepRect
  isTP_gate i hi := isTP_extK (isTP_conjK R.conjTranspose_mul_ud R.ud_mul_conjTranspose
    (r.isTP_gateRect hi)) (C.unitary i) (r.conjTranspose_filtAt i) (r.filtAt_mul_filtAt i)
  sum_effect_meas := by
    unfold effMeas
    split_ifs
    · calc ∑ m, (mulRightK (r.measRect m) R.udᴴ).effect
          = R.udᴴᴴ * (∑ m, (r.measRect m).effect) * R.udᴴ := by
            simp only [effect_mulRightK]
            rw [Matrix.mul_sum, Matrix.sum_mul]
        _ = 1 := by
          rw [r.sum_effect_measRect, Matrix.mul_one, conjTranspose_conjTranspose,
            R.ud_mul_conjTranspose]
    · simp_rw [effect_stdMeas, ← kronecker_sum_left, sum_single_self, one_kronecker_one]
  init_good h := by
    obtain ⟨a, ha⟩ := R.exists_mul_eq_replicateCol C.norm_ψ r.prepRect (r.decodeOut_prepRect h)
    exact ⟨a, ha⟩
  gate_good i hi h := by
    have hnb : ¬ r.B (i + 1) := fun hb ↦ h ((EncodedChain.isBad_iff own C.n t Φ _).mp hb)
    obtain ⟨A, hA⟩ := R.exists_conj_mul_filt_eq_kronecker (C.unitary i) (r.gateRect i)
      (r.σ i) fun u hu v hv ↦ r.decodeOut_gateRect hi h hu hv
    have hf : r.filtAt i = R.filt (r.σ i) := by
      rw [filtAt, ite_eq_right_of_eq_false _ _ (eq_false hnb)]
    refine ⟨fun o ↦ o.elim (1 - R.filt (r.σ i)) A, fun o ↦ ?_⟩
    cases o with
    | none =>
      change C.U i ⊗ₖ (1 - r.filtAt i) = _
      rw [hf]
      rfl
    | some c =>
      change R.ud * (r.gateRect i).op c * R.udᴴ * (1 ⊗ₖ r.filtAt i) = _
      rw [hf]
      exact hA c
  meas_good h m := by
    have hnb : ¬ r.B (C.n + 1) := fun hb ↦ h ((EncodedChain.isBad_iff own C.n t Φ _).mp hb)
    rw [effMeas, ite_eq_right_of_eq_false _ _ (eq_false hnb), effect_stdMeas]

/-- The effective state after the groups of the locations `0, …, k` is the decoded state of the
encoded circuit. -/
theorem toEff_state {k : ℕ} (hk : k ≤ C.n) : r.toEff.state k = R.ud * r.bnd k * R.udᴴ := by
  induction k with
  | zero => exact mulLeftK_map _ _ _
  | succ k ih =>
    change (r.effGate k).map (r.toEff.state k) = _
    rw [ih (by omega), effGate, map_extK _ _ (r.conjTranspose_filtAt k) (r.filtAt_mul_filtAt k),
      conjK_map R.conjTranspose_mul_ud]
    · rfl
    · unfold filtAt
      split_ifs with hb
      · rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
      · -- the gate `k` is good: `EC k` has left at most `σ k` errors
        have hgood : C.gateLoc (show k < C.n by omega) ∉ EncodedChain.bad own C.n t Φ :=
          fun h' ↦ hb ((EncodedChain.isBad_iff own C.n t Φ _).mpr h')
        have hg := r.gate_good (show k < C.n by omega) hgood
        have hσ : ∀ b, r.σ k b ≤ t := r.le_of_sum_le (by omega)
        rw [r.bnd_eq_postEC hb, postEC]
        exact R.filt_mul_conj_map_mul_filt (E := r.famE k) (fun c x ↦
          𝒢.isFTEC.prop (r.σ k) hσ (r.WE k) (r.mem_WE k (by omega)) c x) _

/-- **The simulation of the encoded circuit by the effective circuit** (Trivedi, NAT3045
(2026), Part 3, §1.3; Gottesman, Lemma 14.5): the effective realization has the outcome
distribution of the encoded circuit. -/
theorem toEff_out : r.toEff.out = r.out := by
  funext m
  change ((r.effMeas m).map (r.toEff.state C.n)).trace.re = ((r.famM m).map (r.postEC C.n)).trace.re
  rw [r.toEff_state (le_refl C.n), effMeas]
  split_ifs with hb
  · rw [mulRightK_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.conjTranspose_mul_ud,
      Matrix.one_mul, Matrix.mul_assoc, conjTranspose_conjTranspose, R.conjTranspose_mul_ud,
      Matrix.mul_one, measRect, KrausFamily.map_comp, r.postEC_eq]
  · have hgood : Fin.last (C.n + 1) ∉ EncodedChain.bad own C.n t Φ :=
      fun h' ↦ hb ((EncodedChain.isBad_iff own C.n t Φ _).mpr h')
    have hg := r.meas_good hgood
    have hσ : ∀ b, r.σ C.n b ≤ t := r.le_of_sum_le (by omega)
    have hsupp := R.filt_mul_conj_map_mul_filt (E := r.famE C.n) (fun c x ↦
      𝒢.isFTEC.prop (r.σ C.n) hσ (r.WE C.n) (r.mem_WE C.n le_rfl) c x) (r.preEC C.n)
    rw [← postEC, ← r.bnd_eq_postEC hb] at hsupp
    rw [KrausFamily.trace_map_eq_trace_effect_mul, KrausFamily.trace_map_eq_trace_effect_mul,
      effect_stdMeas, ← R.trace_effect_mul_eq 𝒢.isFTMeas hg r.mem_WM hsupp m, r.postEC_eq_bnd hb]
    congr 3
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.conjTranspose_mul_ud, Matrix.one_mul,
      Matrix.mul_assoc, R.conjTranspose_mul_ud, Matrix.mul_one]

/-- **The encoded circuit is simulated by the effective circuit confined to the bad locations**
(Trivedi, NAT3045 (2026), Part 3, §1.3): the hypothesis `sim` of `FT.LevelReduction.ofExRec`. -/
theorem exists_effReal_out_eq :
    ∃ r' : C.EffReal K (EncodedChain.bad own C.n t Φ), r'.out = r.out :=
  ⟨r.toEff, r.toEff_out⟩

end EncReal

/-! ### Level reduction -/

namespace EncodedChain

variable (𝒢 : FTGadgets C R t BP BE BM BG) (own : Loc → Slot β)

/-- **The encoded circuit** of the chain, with physical locations `Loc` attached to slots by
`own`, as a `NoisyCircuit`: its realizations, their outcome distributions, and the ideal outcome
distribution of the chain (Trivedi, NAT3045 (2026), Part 3, §1.3). Without faults it has the
ideal distribution, because it is then simulated by the effective circuit without faults. -/
noncomputable def encCircuit : NoisyCircuit Loc Λ where
  Real := EncReal 𝒢 own
  out r := EncReal.out r
  ideal := C.ideal
  isProbDist_out r := by
    rw [← r.toEff_out]
    exact r.toEff.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := by
    change r.out = C.ideal
    rw [← r.toEff_out]
    exact (C.effCircuit K).out_eq_ideal r.toEff (bad_empty own C.n t)

/-- **Level reduction of an encoded chain** (Trivedi, NAT3045 (2026), Part 3, §1.3): the encoded
circuit reduces to the effective circuit, the bad locations being those whose truncated
extended rectangle is bad, with the simulation proved from the conditions of fault tolerance of
the gadgets. -/
noncomputable def levelReduction : LevelReduction (encCircuit 𝒢 own) (C.effCircuit K) :=
  LevelReduction.ofExRec (N₁ := encCircuit 𝒢 own) (N₀ := C.effCircuit K)
    (fun ℓ ↦ exRec own ℓ.val) t (List.finRange (C.n + 2)) (List.nodup_finRange _)
    fun r ↦ EncReal.exists_effReal_out_eq r

/-- **The effective noise rate of an encoded chain** (Trivedi, NAT3045 (2026), Part 3, §1.3): if
every extended rectangle has at most `A` locations, adversarial local stochastic noise of rate
`p` on the encoded circuit is simulated by adversarial local stochastic noise of rate
`A.choose (t + 1) * p ^ (t + 1)` on the effective circuit. -/
theorem levelReduces {I : Type*} [Fintype I] {A : ℕ}
    (hA : ∀ ℓ : Fin (C.n + 2), #(exRec own ℓ.val) ≤ A) {p : ℝ} (hp : 0 ≤ p) :
    LevelReduces I (encCircuit 𝒢 own) (C.effCircuit K) p (A.choose (t + 1) * p ^ (t + 1)) :=
  levelReduces_ofExRec (N₁ := encCircuit 𝒢 own) (N₀ := C.effCircuit K)
    (fun ℓ ↦ exRec own ℓ.val) t (List.finRange (C.n + 2)) (List.nodup_finRange _)
    (fun r ↦ EncReal.exists_effReal_out_eq r) hA hp

end EncodedChain

end FT
