/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.RepPair

/-!
# A stage of parity measurements

A stage of the preparation of a Bell pair of blocks consists of several attempts at its parts and of
a circuit of parity measurements at every place. The blocks of the chosen parts go to different
blocks of the circuits (`BiasedDirect.blkSlot`); the other blocks are prepared fresh.

The run of a stage is given by the values of the blocks in the two pictures and by the errors that
the blocks bring along: the decoded record and the output are the values of blocks, with the errors
of `BiasedDirect.voteX`, `BiasedDirect.failZ` and `BiasedDirect.errZ`.

## Main statements

* `BiasedDirect.stage_bits`: the run of a stage.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

section Stage

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} {Y : ι → Type} [∀ i, Fintype (Y i)]
  {A β κ : Type} [Fintype A] [DecidableEq A] [Fintype β] [DecidableEq β] [Fintype κ]
  [DecidableEq κ] {n r : ℕ}

/-- **The slots of blocks**: the qubits of the block `y` of the part `i` go to the block
`bs ⟨i, y⟩`. -/
def blkSlot (bs : (Σ i, Y i) → A × β) (p : Σ i, Y i × Fin n) : A × Qb β n :=
  ((bs ⟨p.1, p.2.1⟩).1, .data (bs ⟨p.1, p.2.1⟩).2 p.2.2)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Y i)] [Fintype A] [DecidableEq A] [Fintype β]
  [DecidableEq β] in
theorem blkSlot_injective {bs : (Σ i, Y i) → A × β} (h : Function.Injective bs) :
    Function.Injective (blkSlot (n := n) bs) := by
  rintro ⟨i, y, a⟩ ⟨i', y', a'⟩ hp
  have h1 := Prod.ext_iff.mp hp
  have h2 : (⟨i, y⟩ : Σ i, Y i) = ⟨i', y'⟩ :=
    h (Prod.ext h1.1 (Qb.data.inj h1.2).1)
  obtain rfl : a = a' := (Qb.data.inj h1.2).2
  cases h2
  rfl

variable {S : ∀ i, SelectCircuit (O i)} {M : ℕ}

/-- **The errors that the blocks of a stage bring along**: those of the chosen attempts of the
parts, and none for the other blocks. -/
noncomputable def stageE (bs : (Σ i, Y i) → A × β) {R : ι → Type} {C : Type}
    (acc : ∀ i, (R i → Fault) → Bool) (e : ∀ i, (R i → Fault) → Y i → LErr n)
    (F : (Σ i, Fin (M + 1) × R i) ⊕ C → Fault) : A × β → LErr n :=
  Function.extend bs (fun p => e p.1 (partGot acc F F p.1) p.2) 0

variable {P : κ → β → Bool} {fr mxd : β → Bool} {ord : List β} (hn : ord.Nodup)
  (ho : ∀ b, b ∈ ord) {t : ℕ} {out : ∀ i, Y i × Fin (2 * t + 1) → (S i).Q}
  {ok : ∀ i, O i → Bool} {Out : Type}
  {rd : (A × Lab β κ (2 * t + 1) r → Bool) → (∀ i, O i) → Out} {bs : (Σ i, Y i) → A × β}

/-- **The run of a stage.** The values of the blocks are `X`, and zero for a block that holds no
block of a part; `rec` is the record. -/
theorem stage_bits (hbs : Function.Injective bs) (hfr : ∀ p, fr (bs p).2 = false)
    (hne : ∀ i, (S i).prog ≠ []) (acc : ∀ i, ((S i).L → Fault) → Bool)
    (hacc : ∀ i F ω, ok i ((S i).outcome F ω) = acc i F)
    (e : ∀ i, ((S i).L → Fault) → Y i → LErr (2 * t + 1))
    (F : (Σ i, Fin (M + 1) × (S i).L) ⊕ (A × Lab β κ (2 * t + 1) r) → Fault)
    (ω : (Σ i, Fin (M + 1) × (S i).L) ⊕ (A × Lab β κ (2 * t + 1) r) → Bool)
    {w : ∀ i, Bool → Y i → Bool} (hw : ∀ i, PartBits (S i) (out i) (partGot acc F F i)
      (partGot acc F ω i) (w i) (e i (partGot acc F F i))) :
    ∃ (X : Bool → A × β → Bool) (rec : A × Lab β κ (2 * t + 1) r → Bool),
      (∀ m i y, X m (bs ⟨i, y⟩) = w i m y) ∧
      (∀ m x, x ∉ Set.range bs → fr x.2 = false → X m x = 0) ∧
      (∀ α b i, mxd b = true → rec (α, .mx b i) = X true (α, b) +
        shiftZ P ord (fun l => F (.inr (α, l))) (fun l => ω (.inr (α, l))) b +
          ((errZ P fr (fun l => F (.inr (α, l))) b (stageE bs acc e F (α, b))).2 i +
            (F (.inr (α, .mx b i))).2.2)) ∧
      (SelectCircuit.compose S out ok ((parCirc (2 * t + 1) r P fr mxd ord hn ho).transversal A rd)
        (blkSlot bs) M).outcome F ω =
          rd rec (fun i => (S i).outcome (partGot acc F F i) (partGot acc F ω i)) ∧
      (∀ α z k, rec (α, .read z k) =
        ∑ b, P z b * X false (α, b) + roundX P (fun l => F (.inr (α, l))) z k) ∧
      (∀ α b, mxd b = true → (BitTower.maj t fun i => rec (α, .mx b i)) = X true (α, b) +
        shiftZ P ord (fun l => F (.inr (α, l))) (fun l => ω (.inr (α, l))) b +
          failZ P fr (fun l => F (.inr (α, l))) b (stageE bs acc e F (α, b))) ∧
      ∀ α b, mxd b = false →
        (∑ i, ((SelectCircuit.compose S out ok
          ((parCirc (2 * t + 1) r P fr mxd ord hn ho).transversal A rd) (blkSlot bs) M).run F
            ω).1.v (.inr (α, .data b i)) =
              X false (α, b) + outX P (fun l => F (.inr (α, l))) b) ∧
        ∀ i, ((SelectCircuit.compose S out ok
          ((parCirc (2 * t + 1) r P fr mxd ord hn ho).transversal A rd) (blkSlot bs) M).run F
            ω).2.v (.inr (α, .data b i)) = X true (α, b) +
              shiftZ P ord (fun l => F (.inr (α, l))) (fun l => ω (.inr (α, l))) b +
                (errZ P fr (fun l => F (.inr (α, l))) b (stageE bs acc e F (α, b))).2 i := by
  classical
  obtain ⟨X₀, h1, h2, h3, h4⟩ := stage_spec (M := M) (ok := ok) (out := out)
    (C := parCirc (2 * t + 1) r P fr mxd ord hn ho) (rd := rd) (slot := blkSlot bs)
    (blkSlot_injective hbs) hne acc hacc F ω
  set Fl : A → Lab β κ (2 * t + 1) r → Fault := fun α l => F (.inr (α, l)) with hFl
  set ωl : A → Lab β κ (2 * t + 1) r → Bool := fun α l => ω (.inr (α, l)) with hωl
  set E := stageE bs acc e F with hE
  -- the values in the Z picture
  let u : A × β → Bool := Function.extend bs (fun p => w p.1 true p.2) 0
  have hu' : ∀ i y, u (bs ⟨i, y⟩) = w i true y := fun i y => hbs.extend_apply _ _ _
  have hu : ∀ α b, fr b = true → u (α, b) = 0 := fun α b hb =>
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => by
      have h5 := hfr p
      rw [hp, hb] at h5
      exact Bool.false_ne_true h5.symm
  have hx : ∀ α b i, X₀ true (α, .data b i) = u (α, b) + (E (α, b)).2 i := fun α b i => by
    by_cases hb : ∃ p, bs p = (α, b)
    · obtain ⟨⟨i', y⟩, hp⟩ := hb
      have h5 := h1 true i' (y, i)
      have h6 : blkSlot bs ⟨i', (y, i)⟩ = (α, .data b i) := by rw [blkSlot, hp]
      rw [h6] at h5
      refine (h5.trans ((hw i').2 y i)).trans ?_
      rw [← hp, hE, stageE, hbs.extend_apply]
      exact congrArg (· + _) (hu' i' y).symm
    · have h5 : u (α, b) = 0 := Function.extend_apply' _ _ _ hb
      have h6 : E (α, b) = 0 := Function.extend_apply' _ _ _ hb
      rw [h5, h6]
      refine h2 true _ fun p hp => hb ⟨⟨p.1, p.2.1⟩, ?_⟩
      have h7 := Prod.ext_iff.mp hp
      exact Prod.ext h7.1 (Qb.data.inj h7.2).1
  have hZ := fun α => place_z (S := P) (fr := fr) (mxd := mxd) hn ho (Fl α) (ωl α)
    (fun q => X₀ true (α, q)) (w := fun b => u (α, b)) (e := fun b => E (α, b)) (hu α)
      fun b _ i => hx α b i
  have hmx := fun α b (hb : mxd b = true) i => place_mx (S := P) (fr := fr) (mxd := mxd) hn ho
    (Fl α) (ωl α) (fun q => X₀ true (α, q)) (w := fun b => u (α, b)) (e := fun b => E (α, b))
      (hu α) (fun b _ i => hx α b i) hb i
  have hX := fun α => place_x (S := P) (fr := fr) (mxd := mxd) hn ho (Fl α) (ωl α)
    fun q => X₀ false (α, q)
  refine ⟨fun m x => bif m then u x else valX fr (Fl x.1) (ωl x.1) (fun q => X₀ false (x.1, q)) x.2,
    fun x => (picRun (parCirc (2 * t + 1) r P fr mxd ord hn ho) (parBasis x.2) (Fl x.1) (ωl x.1)
      fun q => X₀ (parBasis x.2) (x.1, q)).r x.2, fun m i y => ?_, fun m x hx' hf => ?_,
      fun α b i hb => hmx α b hb i, h4,
        fun α z k => (hX α).1 z k,
        fun α b hb => (hZ α).1 b hb, fun α b hb => ⟨?_, fun i => ?_⟩⟩
  · cases m
    · refine Eq.trans ?_ ((hw i).1 y)
      change valX fr (Fl (bs ⟨i, y⟩).1) (ωl (bs ⟨i, y⟩).1) (fun q => X₀ false ((bs ⟨i, y⟩).1, q))
        (bs ⟨i, y⟩).2 = _
      refine sum_congr rfl fun a _ => ?_
      rw [hfr]
      exact h1 false i (y, a)
    · exact hu' i y
  · cases m
    · change valX fr (Fl x.1) (ωl x.1) (fun q => X₀ false (x.1, q)) x.2 = 0
      refine sum_eq_zero fun a _ => ?_
      rw [hf]
      refine h2 false (x.1, .data x.2 a) fun p hp => hx' ⟨⟨p.1, p.2.1⟩, ?_⟩
      have h7 := Prod.ext_iff.mp hp
      exact Prod.ext h7.1 (Qb.data.inj h7.2).1
    · change u x = 0
      exact Function.extend_apply' _ _ _ hx'
  · exact (sum_congr rfl fun i _ => h3 false α (.data b i)).trans ((hX α).2 b hb)
  · exact (h3 true α (.data b i)).trans ((hZ α).2 b hb i)

end Stage

end BiasedDirect
