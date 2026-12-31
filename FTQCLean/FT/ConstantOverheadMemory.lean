/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCSS
import FTQCLean.FT.ConstantOverheadTeleportNoise

/-!
# Constant-overhead fault tolerance: decoding the blocks that wait between teleportations

In Gottesman's constant-overhead scheme (`arXiv:1310.2984v3`, Sections 3–7) a code block waits in
the memory, under repeated noisy syndrome extraction, until a gate is teleported on it. The Bell
measurement of the teleportation is a transversal measurement of the block, so the life of a block
between two teleportations (a **window**) is the spacetime decoding problem of
`FTQCLean.FT.ConstantOverheadCSS`, whatever its length. This file bounds the probability that the
decoding of some window of a computation on many blocks fails.

## The model

A computation has `D` steps on the blocks `β`; each step is one extraction round on every block,
with the circuits, faults and hooks of `ConstantOverheadCSS`, and then a teleportation on the
active blocks (`act t b`). A block that waits longer has steps without activity. The locations
(`RegLoc`) are those of the extraction circuits of every block, the qubits of the output blocks
delivered by the teleportations, and the qubits of the Bell records.

## Results

* `winVec`, `readout_winVec`: the errors of a window as a history of its own, and its readout.
* `support_window_subset`, `card_winSpread_le`, `card_filter_mem_winSpread_le`: faults spread in a
  window as in the history of a block, with at most two more locations on any bit.
* `prob_windowFail_le`: the decoding of one window fails with at most the Peierls bound of both
  sectors.
* `prob_runFail_le`: **all windows of a computation with `N` teleported blocks are decoded** except
  with probability `N (Peierls_p + Peierls_b) + δ`, for local stochastic noise up to a complete
  failure of probability `δ`.

`FTQCLean.FT.ConstantOverheadProtocol` connects these events with the states of the register.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7.
-/

open Finset Matrix ConstantOverhead ConstantOverheadCircuit ConstantOverheadCSS
  ConstantOverheadTeleport

namespace ConstantOverheadMemory

/-! ## The window of a block between two teleportations -/

section Window

variable {Q C : Type*} {S D s T : ℕ}

/-- The flips of the rounds `s, …, s + T - 1` of a history of `D` rounds, as a history of `T`
rounds: `o` is the error of the block at the beginning of the window (that of the output block of a
teleportation), and `m` that of the transversal measurement at its end. -/
def winVec (h : s + T ≤ D) (x : ExtLoc Q C S D → F2) (o m : Q → F2) : ExtLoc Q C S T → F2
  | .inl (q, k, i) => x (.inl (q, k, ⟨s + i, by omega⟩)) +
      if i.val = 0 ∧ k.val = 0 then o q else 0
  | .inr (.inl (j, i)) => x (.inr (.inl (j, ⟨s + i, by omega⟩)))
  | .inr (.inr q) => m q

theorem roundFlip_winVec (h : s + T ≤ D) (x : ExtLoc Q C S D → F2) (o m : Q → F2) (q : Q)
    (i : Fin T) : roundFlip (winVec h x o m) q i =
      roundFlip x q ⟨s + i, by omega⟩ + if i.val = 0 then o q else 0 := by
  simp only [roundFlip, winVec, sum_add_distrib]
  congr 1
  by_cases hi : i.val = 0
  · simp only [hi, true_and, ite_true]
    have h1 : ∀ k : Fin (S + 1), (k.val = 0) = (k = 0) := fun k => propext Fin.val_eq_zero_iff
    simp [h1]
  · simp [hi]

/-- **The readout of a window** is the error at its beginning, the flips of its rounds and the
error of the measurement. -/
theorem readout_winVec (h : s + T ≤ D) (hT : 0 < T) (x : ExtLoc Q C S D → F2) (o m : Q → F2)
    (q : Q) : readout (winVec h x o m) q =
      o q + ∑ r : Fin D with s ≤ r.val ∧ r.val < s + T, roundFlip x q r + m q := by
  unfold readout dataBefore
  rw [filter_true_of_mem fun t _ => t.isLt]
  simp only [roundFlip_winVec, sum_add_distrib]
  have h1 : ∑ i : Fin T, (if i.val = 0 then o q else 0) = o q := by
    rw [Fintype.sum_eq_single (⟨0, hT⟩ : Fin T) fun k hk => ite_eq_right fun h0 => hk (Fin.ext h0)]
    simp
  have h2 : ∑ i : Fin T, roundFlip x q ⟨s + i, by omega⟩ =
      ∑ r : Fin D with s ≤ r.val ∧ r.val < s + T, roundFlip x q r := by
    refine sum_bij (fun (i : Fin T) _ => (⟨s + i, by omega⟩ : Fin D)) (fun i _ => ?_)
      (fun i _ j _ hij => ?_) (fun r hr => ?_) fun _ _ => rfl
    · simp
    · have := congrArg Fin.val hij
      exact Fin.ext (by simpa using this)
    · obtain ⟨h3, h4⟩ := (mem_filter.1 hr).2
      exact ⟨⟨r.val - s, by omega⟩, mem_univ _, Fin.ext (by simp; omega)⟩
  rw [h1, h2]
  simp only [winVec]
  ring

/-- The bit of a history of `D` rounds that is the given bit of the window. -/
def shiftBit (h : s + T ≤ D) : Bit Q C T → Bit Q C D
  | .inl (q, i) => .inl (q, ⟨s + i, by omega⟩)
  | .inr (j, i) => .inr (j, ⟨s + i, by omega⟩)

theorem shiftBit_injective (h : s + T ≤ D) :
    Function.Injective (shiftBit h : Bit Q C T → Bit Q C D) := by
  rintro (⟨q, i⟩ | ⟨q, i⟩) (⟨q', i'⟩ | ⟨q', i'⟩) hb <;>
    simp only [shiftBit, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq,
      reduceCtorEq] at hb
  · rw [hb.1, Fin.ext (Nat.add_left_cancel hb.2)]
  · rw [hb.1, Fin.ext (Nat.add_left_cancel hb.2)]

/-- **A flipped bit of a window** is a flipped bit of the history, or a data bit at the beginning
where `o` acts, or a readout bit where `m` acts. -/
theorem mem_support_bitVec_winVec [Fintype Q] [Fintype C] {H : Matrix C Q F2}
    {τ : C → Q → Fin S} (h : s + T ≤ D)
    {x : ExtLoc Q C S D → F2} {o m : Q → F2} {b : Bit Q C T}
    (hb : b ∈ F2.support (bitVec H τ (winVec h x o m))) :
    shiftBit h b ∈ F2.support (bitVec H τ x) ∨ (∃ q, b = .inl (q, 0) ∧ o q ≠ 0) ∨
      ∃ q, b = .inl (q, Fin.last T) ∧ m q ≠ 0 := by
  rw [F2.mem_support] at hb ⊢
  rcases b with ⟨q, i⟩ | ⟨j, i⟩
  · by_cases hi : i.val < T
    · have hi' : s + i.val < D := by omega
      simp only [bitVec, hi, ↓reduceDIte, roundFlip_winVec] at hb
      simp only [shiftBit, bitVec, hi', ↓reduceDIte]
      by_cases h0 : i.val = 0
      · by_cases ho : o q = 0
        · left
          simpa [ho] using hb
        · exact Or.inr (Or.inl ⟨q, by rw [Fin.ext (b := (0 : Fin (T + 1))) h0], ho⟩)
      · left
        simpa [h0] using hb
    · right; right
      refine ⟨q, ?_, ?_⟩
      · rw [show i = Fin.last T from Fin.ext (by simp; omega)]
      · simpa [bitVec, hi, winVec] using hb
  · left
    convert hb using 1
    simp only [shiftBit, bitVec, winVec]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have : k.val ≠ 0 := by have := (mem_filter.1 hk).2; omega
    simp [this]

end Window

/-! ## The histories of all blocks -/

section History

variable {β Q Cp Cb : Type*} {S D : ℕ}

/-- **The locations of a computation of `D` steps on the blocks `β`**, each step one round of
extraction on every block followed by a teleportation on some blocks:

* `inl (b, l)`: the location `l` of the extraction circuits of the block `b`;
* `inr (inl (b, t, q))`: the qubit `q` of the output block delivered to `b` by the teleportation
  of step `t` (the second ancilla block and the correction);
* `inr (inr (b, t, q))`: the record of the qubit `q` in the Bell measurement of the block `b` at
  step `t` (the first ancilla block, the gates and the measurements). -/
abbrev RegLoc (β Q Cp Cb : Type*) (S D : ℕ) : Type _ :=
  (β × CSSLoc Q Cp Cb S D) ⊕ (β × Fin D × Q) ⊕ (β × Fin D × Q)

/-- Decidable equality of the locations (stated in steps, as for `SecLoc`). -/
instance [DecidableEq β] [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb] :
    DecidableEq (RegLoc β Q Cp Cb S D) :=
  have : DecidableEq (β × CSSLoc Q Cp Cb S D) := inferInstance
  have : DecidableEq (β × Fin D × Q) := inferInstance
  inferInstance

/-- The error of the output block of step `s - 1`, with which a window from round `s` begins
(none for `s = 0`). -/
def startErr (e : RegLoc β Q Cp Cb S D → Pauli2) (c : Pauli2 → F2) (b : β) (s : ℕ) (q : Q) : F2 :=
  if h : 0 < s ∧ s ≤ D then c (e (.inr (.inl (b, ⟨s - 1, by omega⟩, q)))) else 0

/-- The error of the Bell record of step `t`. -/
def measErr (e : RegLoc β Q Cp Cb S D → Pauli2) (c : Pauli2 → F2) (b : β) (t : ℕ) (q : Q) : F2 :=
  if h : t < D then c (e (.inr (.inr (b, ⟨t, h⟩, q)))) else 0

/-- The errors on the fault path `ω`: a faulty location does what the adversary chose. -/
def regRealize [DecidableEq β] [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb]
    (ω : Finset (RegLoc β Q Cp Cb S D)) (e : RegLoc β Q Cp Cb S D → Pauli2) :
    RegLoc β Q Cp Cb S D → Pauli2 :=
  fun l => if l ∈ ω then e l else 0

variable [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp]
  [Fintype Cb] [DecidableEq Cb] {C O : Type*} [Fintype C] [DecidableEq C] [Fintype O]

/-- The bits of the window of rounds `s, …, s + T - 1` of the block `b` that a fault at a location
can flip, from the spread `sp` in the history of the block. -/
def winSpread (sp : CSSLoc Q Cp Cb S D → Finset (Bit Q C D)) (b : β) (s T : ℕ) (h : s + T ≤ D) :
    RegLoc β Q Cp Cb S D → Finset (Bit Q C T)
  | .inl (b', l) => if b' = b then univ.filter fun y => shiftBit h y ∈ sp l else ∅
  | .inr (.inl (b', t, q)) => if b' = b ∧ t.val + 1 = s then {.inl (q, 0)} else ∅
  | .inr (.inr (b', t, q)) => if b' = b ∧ t.val + 1 = s + T then {.inl (q, Fin.last T)} else ∅

omit [Fintype β] [DecidableEq Cp] [DecidableEq Cb] [Fintype Cp] [Fintype Cb] in
theorem card_winSpread_le {sp : CSSLoc Q Cp Cb S D → Finset (Bit Q C D)} {M : ℕ} (hM : 0 < M)
    (hsp : ∀ l, #(sp l) ≤ M) (b : β) {s T : ℕ} (h : s + T ≤ D) (l : RegLoc β Q Cp Cb S D) :
    #(winSpread sp b s T h l) ≤ M := by
  rcases l with ⟨b', l⟩ | ⟨b', t, q⟩ | ⟨b', t, q⟩ <;> simp only [winSpread] <;> split_ifs
  · exact (card_le_card_of_injOn (shiftBit h) (fun y hy => (mem_filter.1 hy).2)
      (shiftBit_injective h).injOn).trans (hsp l)
  · simp
  · simpa using Nat.succ_le_of_lt hM
  · simp
  · simpa using Nat.succ_le_of_lt hM
  · simp

omit [DecidableEq Cp] [DecidableEq Cb] in
/-- At most two locations more than in the history of one block spread onto a bit. -/
theorem card_filter_mem_winSpread_le {sp : CSSLoc Q Cp Cb S D → Finset (Bit Q C D)} {K : ℕ}
    (hsp : ∀ y, #(univ.filter fun l => y ∈ sp l) ≤ K) (b : β) {s T : ℕ} (h : s + T ≤ D)
    (y : Bit Q C T) :
    #(univ.filter fun l : RegLoc β Q Cp Cb S D => y ∈ winSpread sp b s T h l) ≤ K + 2 := by
  classical
  have hsub : (univ.filter fun l : RegLoc β Q Cp Cb S D => y ∈ winSpread sp b s T h l) ⊆
      ((univ.filter fun l => shiftBit h y ∈ sp l).image fun l => Sum.inl (b, l)) ∪
        ((univ.filter fun z : β × Fin D × Q => z.1 = b ∧ z.2.1.val + 1 = s ∧
            y = .inl (z.2.2, 0)).image fun z => Sum.inr (Sum.inl z)) ∪
        ((univ.filter fun z : β × Fin D × Q => z.1 = b ∧ z.2.1.val + 1 = s + T ∧
            y = .inl (z.2.2, Fin.last T)).image fun z => Sum.inr (Sum.inr z)) := by
    intro l hl
    replace hl := (mem_filter.1 hl).2
    rcases l with ⟨b', l⟩ | ⟨b', t, q⟩ | ⟨b', t, q⟩ <;> simp only [winSpread] at hl <;>
      split_ifs at hl with hc
    · subst hc
      exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨l, by simpa using hl, rfl⟩))
    · simp at hl
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(b', t, q),
        mem_filter.2 ⟨mem_univ _, hc.1, hc.2, mem_singleton.1 hl⟩, rfl⟩))
    · simp at hl
    · exact mem_union_right _ (mem_image.2 ⟨(b', t, q),
        mem_filter.2 ⟨mem_univ _, hc.1, hc.2, mem_singleton.1 hl⟩, rfl⟩)
    · simp at hl
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 : ∀ (u : ℕ) (i : Fin (T + 1)), #(univ.filter fun z : β × Fin D × Q =>
      z.1 = b ∧ z.2.1.val + 1 = u ∧ y = .inl (z.2.2, i)) ≤ 1 := by
    intro u i
    refine card_le_one.2 fun z hz z' hz' => ?_
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 hz
    obtain ⟨-, c1, c2, c3⟩ := mem_filter.1 hz'
    rw [a3] at c3
    have h3 : z.2.2 = z'.2.2 := by simpa using c3
    exact Prod.ext (a1.trans c1.symm) (Prod.ext (Fin.ext (by omega)) h3)
  have e1 := (card_union_le ((univ.filter fun l => shiftBit h y ∈ sp l).image
    fun l => (Sum.inl (b, l) : RegLoc β Q Cp Cb S D)) ((univ.filter fun z : β × Fin D × Q =>
      z.1 = b ∧ z.2.1.val + 1 = s ∧ y = .inl (z.2.2, 0)).image fun z => Sum.inr (Sum.inl z)))
  have e2 := (card_image_le (s := univ.filter fun l => shiftBit h y ∈ sp l)
    (f := fun l => (Sum.inl (b, l) : RegLoc β Q Cp Cb S D))).trans (hsp _)
  have e3 := (card_image_le (s := univ.filter fun z : β × Fin D × Q =>
      z.1 = b ∧ z.2.1.val + 1 = s ∧ y = .inl (z.2.2, 0))
    (f := fun z => (Sum.inr (Sum.inl z) : RegLoc β Q Cp Cb S D))).trans (h1 _ _)
  have e4 := (card_image_le (s := univ.filter fun z : β × Fin D × Q =>
      z.1 = b ∧ z.2.1.val + 1 = s + T ∧ y = .inl (z.2.2, Fin.last T))
    (f := fun z => (Sum.inr (Sum.inr z) : RegLoc β Q Cp Cb S D))).trans (h1 _ _)
  omega

omit [Fintype β] in
/-- **The flipped bits of a window** are in the spreads of the faulty locations. -/
theorem support_window_subset {H : Matrix C Q F2} {τ : C → Q → Fin S}
    {vec : (CSSLoc Q Cp Cb S D → Pauli2) → ExtLoc Q C S D → F2}
    {sp : CSSLoc Q Cp Cb S D → Finset (Bit Q C D)}
    (hvec : ∀ g, F2.support (bitVec H τ (vec g)) ⊆
      eventFaultPath sp (univ.filter fun l => g l ≠ 0)) {c : Pauli2 → F2} (hc : c 0 = 0)
    (b : β) {s T : ℕ} (h : s + T ≤ D) (hT : 0 < T) (ω : Finset (RegLoc β Q Cp Cb S D))
    (e : RegLoc β Q Cp Cb S D → Pauli2) :
    F2.support (bitVec H τ (winVec h (vec fun l => regRealize ω e (.inl (b, l)))
        (startErr (regRealize ω e) c b s) (measErr (regRealize ω e) c b (s + T - 1)))) ⊆
      eventFaultPath (winSpread sp b s T h) ω := by
  have hω : ∀ l, regRealize ω e l ≠ 0 → l ∈ ω := fun l hl => by
    by_contra hn
    exact hl (ite_eq_right hn)
  intro y hy
  rcases mem_support_bitVec_winVec h hy with h1 | ⟨q, rfl, h1⟩ | ⟨q, rfl, h1⟩
  · obtain ⟨l, hl, hly⟩ := mem_eventFaultPath.1 (hvec _ h1)
    exact mem_eventFaultPath.2 ⟨.inl (b, l), hω _ (mem_filter.1 hl).2, by simpa [winSpread]⟩
  · unfold startErr at h1
    split_ifs at h1 with hs
    · refine mem_eventFaultPath.2 ⟨_, hω _ fun h0 => h1 (by rw [h0, hc]), ?_⟩
      simp only [winSpread]
      rw [ite_eq_left (by simp; omega)]
      exact mem_singleton_self _
    · exact absurd rfl h1
  · unfold measErr at h1
    split_ifs at h1 with hs
    · refine mem_eventFaultPath.2 ⟨_, hω _ fun h0 => h1 (by rw [h0, hc]), ?_⟩
      simp only [winSpread]
      rw [ite_eq_left (by simp; omega)]
      exact mem_singleton_self _
    · exact absurd rfl h1

/-- **The phase flips of a window** of the block `b`: the errors `e` of its extraction rounds with
their hooks, the error at the beginning and the error of the Bell record at the end. -/
def phaseWin (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (s T : ℕ) (h : s + T ≤ D) :
    ExtLoc Q Cp S T → F2 :=
  winVec h (phaseVec Hp τp Hb τb fun l => e (.inl (b, l))) (startErr e (fun P => P.1.2) b s)
    (measErr e (fun P => P.1.2) b (s + T - 1))

/-- **The bit flips of a window** of the block `b`. -/
def bitWin (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (s T : ℕ) (h : s + T ≤ D) :
    ExtLoc Q Cb S T → F2 :=
  winVec h (bitSecVec Hp τp Hb τb fun l => e (.inl (b, l))) (startErr e (fun P => P.1.1) b s)
    (measErr e (fun P => P.1.1) b (s + T - 1))

variable {Op Ob : Type*} [Fintype Op] [Fintype Ob]

/-- **The decoding of a window fails**: the decoder of the phase or of the bit sector, applied to
the syndrome history of the window and the syndrome of the Bell record, leaves a logical error. -/
def WindowFail (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
    (τb : Cb → Q → Fin S) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (s T : ℕ)
    (h : s + T ≤ D) : Prop :=
  Pp.L *ᵥ readout (phaseWin Pp.H τp Pb.H τb e b s T h) +
      stL Pp.L T *ᵥ (decP T).decode (physDet Pp.H τp (phaseWin Pp.H τp Pb.H τb e b s T h)) ≠ 0 ∨
    Pb.L *ᵥ readout (bitWin Pp.H τp Pb.H τb e b s T h) +
      stL Pb.L T *ᵥ (decB T).decode (physDet Pb.H τb (bitWin Pp.H τp Pb.H τb e b s T h)) ≠ 0

instance (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
    (τb : Cb → Q → Fin S) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (s T : ℕ)
    (h : s + T ≤ D) : Decidable (WindowFail Pp τp Pb τb decP decB e b s T h) := by
  unfold WindowFail; infer_instance

/-- **A window of a waiting block under circuit noise** (Gottesman `1310.2984v3`, Sections 3–4):
its decoding fails with at most the Peierls bound of the two spacetime problems, at the rate
`spRate (secK r c S + 2) (secM r c) p`. -/
theorem prob_windowFail_le (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S)
    (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S) {decP : ∀ T, Decoder (spacetime Pp T)}
    (hdecP : ∀ T, (decP T).IsClusterHalving) {decB : ∀ T, Decoder (spacetime Pb T)}
    (hdecB : ∀ T, (decB T).IsClusterHalving) {r c d : ℕ}
    (hrowp : ∀ j, hammingNorm (Pp.H.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Pp.H.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Pb.H.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Pb.H.col q) ≤ c)
    (hdp : Pp.DistGE d) (hdb : Pb.DistGE d) (hd1 : 1 ≤ d)
    {w : Finset (RegLoc β Q Cp Cb S D) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (RegLoc β Q Cp Cb S D) → (RegLoc β Q Cp Cb S D → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : ((secK r c S + 2 : ℕ) : ℝ) * p ≤ 1)
    (hr : peierlsRatio ((r + 1) * max c 2) (spRate (secK r c S + 2) (secM r c) p) < 1)
    (b : β) {s T : ℕ} (h : s + T ≤ D) (hT : 0 < T) :
    ∑ ω, ∑ e, (if WindowFail Pp τp Pb τb decP decB (regRealize ω e) b s T h
        then w ω * κ ω e else 0) ≤
      peierlsBlockFail (Fintype.card (Bit Q Cp T)) ((r + 1) * max c 2) d
          (spRate (secK r c S + 2) (secM r c) p) +
        peierlsBlockFail (Fintype.card (Bit Q Cb T)) ((r + 1) * max c 2) d
          (spRate (secK r c S + 2) (secM r c) p) := by
  have hreal : ∀ g : CSSLoc Q Cp Cb S D → Pauli2,
      F2.support (bitVec Pp.H τp (phaseVec Pp.H τp Pb.H τb g)) ⊆
        eventFaultPath (phaseSpread Pp.H τp Pb.H τb) (univ.filter fun l => g l ≠ 0) :=
    support_phase_subset Pp.H τp Pb.H τb
  have hreal' : ∀ g : CSSLoc Q Cp Cb S D → Pauli2,
      F2.support (bitVec Pb.H τb (bitSecVec Pp.H τp Pb.H τb g)) ⊆
        eventFaultPath (bitSpread Pp.H τp Pb.H τb) (univ.filter fun l => g l ≠ 0) :=
    support_bit_subset Pp.H τp Pb.H τb
  have h1 := prob_logicalFail_of_spread_le Pp τp (hdecP T) hrowp hcolp hdp hd1 hw hκ0 hκ1
    (fun ω e => phaseWin Pp.H τp Pb.H τb (regRealize ω e) b s T h)
    (winSpread (phaseSpread Pp.H τp Pb.H τb) b s T h)
    (fun ω e => support_window_subset hreal rfl b h hT ω e) (secM_pos r c)
    (card_winSpread_le (secM_pos r c) (card_phaseSpread_le hcolp hrowb τp τb) b h)
    (card_filter_mem_winSpread_le (card_filter_phaseSpread_le hrowp hcolp hrowb hcolb τp τb) b h)
    hp0 hp1 hr
  have h2 := prob_logicalFail_of_spread_le Pb τb (hdecB T) hrowb hcolb hdb hd1 hw hκ0 hκ1
    (fun ω e => bitWin Pp.H τp Pb.H τb (regRealize ω e) b s T h)
    (winSpread (bitSpread Pp.H τp Pb.H τb) b s T h)
    (fun ω e => support_window_subset hreal' rfl b h hT ω e) (secM_pos r c)
    (card_winSpread_le (secM_pos r c) (card_bitSpread_le hrowp hcolb τp τb) b h)
    (card_filter_mem_winSpread_le (card_filter_bitSpread_le hrowp hcolp hrowb hcolb τp τb) b h)
    hp0 hp1 hr
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun e _ => ite_or_le _ _ (mul_nonneg (hw.nonneg ω) (hκ0 ω e))

omit [DecidableEq Q] [DecidableEq C] in
theorem card_bit_mono {T T' : ℕ} (h : T ≤ T') :
    (Fintype.card (Bit Q C T) : ℝ) ≤ Fintype.card (Bit Q C T') := by
  rw [card_bit, card_bit]
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ h)

/-! ## All windows of a computation -/

/-- The first round of the window of the block `b` that is open at step `t`: the one after its last
teleportation, where `act t b` says that step `t` teleports a gate on `b`. -/
def start (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (b : β) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if act t b then t + 1 else start act b t

omit [Fintype β] [DecidableEq β] in
theorem start_le (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (b : β) (t : ℕ) :
    start act b t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [start]
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ t)

omit [Fintype β] [DecidableEq β] in
theorem start_add_le (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (b : β) {t : ℕ}
    (ht : t < D) : start act b t + (t + 1 - start act b t) ≤ D := by
  have := start_le act b t
  omega

/-- **Some teleportation decodes wrongly**: at some step `t < D` the window of an active block,
from its last teleportation to the Bell measurement of step `t`, is not decoded. -/
def RunFail (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
    (τb : Cb → Q → Fin S) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) : Prop :=
  ∃ x : Fin D × β, act x.1 x.2 ∧ WindowFail Pp τp Pb τb decP decB e x.2 (start act x.2 x.1)
    (x.1 + 1 - start act x.2 x.1) (start_add_le act x.2 x.1.isLt)

instance (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
    (τb : Cb → Q → Fin S) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) :
    Decidable (RunFail Pp τp Pb τb decP decB act e) := by
  unfold RunFail; infer_instance

/-- **All teleportations of a computation decode** except with probability
`N (Peierls_p + Peierls_b) + δ`, for at most `N` teleported blocks in all. The noise is local
stochastic of rate `p` up to a complete failure of probability `δ` (`IsNearLS`, which covers the
ancilla factories), and the faulty locations do what an adversary chooses. The volumes `V_p`, `V_b`
are those of `D` rounds, so the blocks may wait during the whole computation. -/
theorem prob_runFail_le (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S)
    (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S) {decP : ∀ T, Decoder (spacetime Pp T)}
    (hdecP : ∀ T, (decP T).IsClusterHalving) {decB : ∀ T, Decoder (spacetime Pb T)}
    (hdecB : ∀ T, (decB T).IsClusterHalving) {r c d : ℕ}
    (hrowp : ∀ j, hammingNorm (Pp.H.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Pp.H.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Pb.H.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Pb.H.col q) ≤ c)
    (hdp : Pp.DistGE d) (hdb : Pb.DistGE d) (hd1 : 1 ≤ d)
    (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] {N : ℕ}
    (hN : #(univ.filter fun x : Fin D × β => act x.1 x.2) ≤ N)
    {w : Finset (RegLoc β Q Cp Cb S D) → ℝ} {p δ : ℝ} (hw : IsNearLS w (fun _ => p) δ)
    {κ : Finset (RegLoc β Q Cp Cb S D) → (RegLoc β Q Cp Cb S D → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : ((secK r c S + 2 : ℕ) : ℝ) * p ≤ 1)
    (hr : spRate (secK r c S + 2) (secM r c) p < peierlsThreshold ((r + 1) * max c 2)) :
    ∑ ω, ∑ e, (if RunFail Pp τp Pb τb decP decB act (regRealize ω e)
        then w ω * κ ω e else 0) ≤
      N * (peierlsBlockFail (Fintype.card (Bit Q Cp D)) ((r + 1) * max c 2) d
          (spRate (secK r c S + 2) (secM r c) p) +
        peierlsBlockFail (Fintype.card (Bit Q Cb D)) ((r + 1) * max c 2) d
          (spRate (secK r c S + 2) (secM r c) p)) + δ := by
  set q := spRate (secK r c S + 2) (secM r c) p with hq
  have hq0 : 0 ≤ q := spRate_nonneg _ _ hp0
  have hΔ : 1 ≤ (r + 1) * max c 2 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hr1 := (peierlsRatio_lt_one_iff hΔ hq0).2 hr
  obtain ⟨v, δ', hv, hδ0, hδ, hwv⟩ := hw.dom
  set B := peierlsBlockFail (Fintype.card (Bit Q Cp D)) ((r + 1) * max c 2) d q +
    peierlsBlockFail (Fintype.card (Bit Q Cb D)) ((r + 1) * max c 2) d q with hB
  have hB0 : 0 ≤ B := add_nonneg (peierlsBlockFail_nonneg (Nat.cast_nonneg _) hΔ hq0 hr)
    (peierlsBlockFail_nonneg (Nat.cast_nonneg _) hΔ hq0 hr)
  have hone : ∀ x : Fin D × β, ∑ ω, ∑ e, (if WindowFail Pp τp Pb τb decP decB (regRealize ω e) x.2
      (start act x.2 x.1) (x.1 + 1 - start act x.2 x.1) (start_add_le act x.2 x.1.isLt)
      then v ω * κ ω e else 0) ≤ B := by
    intro x
    have hs := start_le act x.2 x.1
    have hx := x.1.isLt
    have hT : x.1.val + 1 - start act x.2 x.1 ≤ D := by omega
    have h := prob_windowFail_le Pp τp Pb τb hdecP hdecB hrowp hcolp hrowb hcolb hdp hdb hd1 hv
      hκ0 hκ1 hp0 hp1 hr1 x.2 (start_add_le act x.2 x.1.isLt) (by omega)
    have hp := peierlsBlockFail_mono_vol (d := d) (card_bit_mono (Q := Q) (C := Cp) hT) hΔ hq0 hr
    have hb := peierlsBlockFail_mono_vol (d := d) (card_bit_mono (Q := Q) (C := Cb) hT) hΔ hq0 hr
    exact h.trans (add_le_add hp hb)
  have hvκ : ∀ ω e, 0 ≤ v ω * κ ω e := fun ω e => mul_nonneg (hv.nonneg ω) (hκ0 ω e)
  calc ∑ ω, ∑ e, (if RunFail Pp τp Pb τb decP decB act (regRealize ω e) then w ω * κ ω e else 0)
      ≤ ∑ ω, ∑ e, ((if RunFail Pp τp Pb τb decP decB act (regRealize ω e)
          then v ω * κ ω e else 0) + δ' ω * κ ω e) := by
        refine sum_le_sum fun ω _ => sum_le_sum fun e _ => ?_
        have h1 := mul_le_mul_of_nonneg_right (hwv ω) (hκ0 ω e)
        have h2 := mul_nonneg (hδ0 ω) (hκ0 ω e)
        split_ifs <;> linarith
    _ = ∑ ω, ∑ e, (if RunFail Pp τp Pb τb decP decB act (regRealize ω e)
          then v ω * κ ω e else 0) + ∑ ω, δ' ω := by
        simp only [sum_add_distrib, ← mul_sum, hκ1, mul_one]
    _ ≤ N * B + δ := by
        refine add_le_add ?_ hδ
        calc ∑ ω, ∑ e, (if RunFail Pp τp Pb τb decP decB act (regRealize ω e)
              then v ω * κ ω e else 0)
            ≤ ∑ ω, ∑ e, ∑ x : Fin D × β with act x.1 x.2,
                (if WindowFail Pp τp Pb τb decP decB (regRealize ω e) x.2 (start act x.2 x.1)
                  (x.1 + 1 - start act x.2 x.1) (start_add_le act x.2 x.1.isLt)
                then v ω * κ ω e else 0) := by
              refine sum_le_sum fun ω _ => sum_le_sum fun e _ => ?_
              have hnn : ∀ x ∈ univ.filter fun x : Fin D × β => act x.1 x.2,
                  0 ≤ (if WindowFail Pp τp Pb τb decP decB (regRealize ω e) x.2
                    (start act x.2 x.1) (x.1 + 1 - start act x.2 x.1)
                    (start_add_le act x.2 x.1.isLt) then v ω * κ ω e else 0) :=
                fun x _ => by split_ifs; exacts [hvκ ω e, le_rfl]
              split_ifs with hf
              · obtain ⟨x, hx, hxf⟩ := hf
                refine le_trans (le_of_eq ?_)
                  (single_le_sum hnn (mem_filter.2 ⟨mem_univ x, hx⟩))
                rw [ite_eq_left hxf]
              · exact sum_nonneg hnn
          _ = ∑ x : Fin D × β with act x.1 x.2, ∑ ω, ∑ e,
                (if WindowFail Pp τp Pb τb decP decB (regRealize ω e) x.2 (start act x.2 x.1)
                  (x.1 + 1 - start act x.2 x.1) (start_add_le act x.2 x.1.isLt)
                then v ω * κ ω e else 0) := by
              rw [sum_congr rfl fun ω _ => sum_comm, sum_comm]
          _ ≤ ∑ _x : Fin D × β with act _x.1 _x.2, B := sum_le_sum fun x _ => hone x
          _ = #(univ.filter fun x : Fin D × β => act x.1 x.2) * B := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ N * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hB0

end History

end ConstantOverheadMemory
