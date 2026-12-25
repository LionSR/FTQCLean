/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Stage

/-!
# Subblock teleportation

The second step from Bell pairs of level `j` to Bell pairs of level `j + 1`: after the block
teleportation each of the eight subblocks of the output is teleported through a fresh pair of level
`j`. This removes the errors that the block teleportation leaves on the subblocks; the logical
errors of the subblocks that remain are those of the fresh pairs and those of the decoded
measurements. The pair is rejected when a flag is raised or an input is not accepted.

## Main definitions

* `FibonacciScheme.oneTele`: one teleportation at one place.
* `FibonacciScheme.subStage`: the teleportation of the eight subblocks.
* `FibonacciScheme.subTestN`, `FibonacciScheme.subOutN`: the errors of the measured subblocks and
  of the output.

## Main statements

* `FibonacciScheme.isBell_subStage`: the output is a Bell pair of level `j + 1`.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III C (subblock teleportation); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-! ### One teleportation at one place -/

/-- **One teleportation at one place**: the data `0` is teleported through the pair `(1, 2)`: a
`CNOT` from the data to the first half, the measurement of the data in the `X` basis and of the
half in the `Z` basis. -/
abbrev oneTele : Circuit Unit where
  Q := Fin 3
  L := Fin 3
  prog := [(0, .cnot 0 1 (by decide)), (1, .meas 0), (2, .meas 1)]
  nodup := by decide
  complete := by decide
  basis l := l == 1
  readout _ := ()

/-- The label of the measurement read in the picture `m`. -/
def readT (m : Bool) : Fin 3 := bif m then 1 else 2

theorem basis_readT (m : Bool) : oneTele.basis (readT m) = m := by
  cases m <;> rfl

/-- The flip of the record of a teleportation by the fault of its `CNOT`. -/
def teleF (m : Bool) (f : PF) : Bool := bif m then f.1.1 else f.1.2

/-- **The run at one place**: the output qubit is untouched, and the record is the sum of the bits
of the data and of the first half. -/
theorem picRun_oneTele (m : Bool) (F : Fin 3 → Fault) (ω : Fin 3 → Bool) (x : Fin 3 → Bool) :
    (picRun oneTele m F ω x).v 2 = x 2 ∧
      (picRun oneTele m F ω x).r (readT m) =
        x 0 + x 1 + teleF m (pic m (F 0)) + (pic m (F (readT m))).2 := by
  constructor
  · cases m <;> rfl
  · cases m
    · exact congrArg (fun t => t + (F 0).1.1.2 + (F 2).1.2) (add_comm (x 1) (x 0))
    · rfl

/-! ### The parts -/

variable {j M : ℕ}

/-- The inputs: the pair of level `j + 1`, and the pairs for the subblocks `(h, k)`. -/
abbrev SubIn : Type := Unit ⊕ (Bool × Fin 4)

/-- The level of an input. -/
abbrev subLev (j : ℕ) : SubIn → ℕ
  | .inl _ => j + 1
  | .inr _ => j

/-- The circuits of the inputs. -/
abbrev subPart (P : SelectCircuit (Bool × Frame (j + 1))) (B : SelectCircuit (Bool × Frame j)) :
    ∀ i : SubIn, SelectCircuit (Bool × Frame (subLev j i))
  | .inl _ => P
  | .inr _ => B

/-- The output qubits of the inputs. -/
abbrev subPartOut {P : SelectCircuit (Bool × Frame (j + 1))} {B : SelectCircuit (Bool × Frame j)}
    (oP : Bool × Addr (j + 1) → P.Q) (oB : Bool × Addr j → B.Q) :
    ∀ i : SubIn, Bool × Addr (subLev j i) → (subPart P B i).Q
  | .inl _ => oP
  | .inr _ => oB

/-- **The slots**: the half `h` of the pair of level `j + 1` is the data `(h, ·)`; the pair of the
subblock `(h, k)` lies on the places of this subblock. -/
def subSlot : (Σ i : SubIn, Bool × Addr (subLev j i)) → (Bool × Addr (j + 1)) × Fin 3
  | ⟨.inl _, x⟩ => ((x.1, x.2), 0)
  | ⟨.inr i, x⟩ => ((i.1, Addr.cons i.2 x.2), bif x.1 then 2 else 1)

theorem subSlot_injective : Function.Injective (subSlot (j := j)) := by
  rintro ⟨⟨⟩ | ⟨h, k⟩, h₁, a⟩ ⟨⟨⟩ | ⟨h', k'⟩, h₁', a'⟩ hp
  · simp only [subSlot, Prod.mk.injEq, and_true] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rfl
  · exfalso
    have := congrArg Prod.snd hp
    cases h₁' <;> simp [subSlot] at this
  · exfalso
    have := congrArg Prod.snd hp
    cases h₁ <;> simp [subSlot] at this
  · simp only [subSlot, Prod.mk.injEq] at hp
    obtain ⟨⟨rfl, h1⟩, h2⟩ := hp
    obtain rfl := Addr.cons_inj h1
    obtain rfl : a = a' := congrArg Addr.snd h1
    obtain rfl : h₁ = h₁' := by
      revert h2
      cases h₁ <;> cases h₁' <;> decide
    rfl

/-! ### Errors and readout -/

/-- **The errors of the measured subblock** `(h, k)`. -/
def subTestN (n : Bool → Bool → Noise (j + 1)) (N : Bool × Fin 4 → Bool → Bool → Noise j)
    (Fl : (Bool × Addr (j + 1)) × Fin 3 → Fault) (m h : Bool) (k : Fin 4) : Noise j :=
  (n m h).sub k + N (h, k) m false +
    leafN (fun a => teleF m (pic m (Fl ((h, Addr.cons k a), 0)))) +
      leafN fun a => (pic m (Fl ((h, Addr.cons k a), readT m))).2

/-- **The errors of the output**: the logical error of the input, and on every subblock the errors
of the fresh pair with the logical error of the decoded measurement. -/
def subOutN (n : Bool → Bool → Noise (j + 1)) (N : Bool × Fin 4 → Bool → Bool → Noise j)
    (Fl : (Bool × Addr (j + 1)) × Fin 3 → Fault) (m h : Bool) : Noise (j + 1) :=
  Noise.node (n m h).top fun k =>
    N (h, k) m true + ofTop j (decN m (subTestN n N Fl m h k)).2

/-- The corrected record of the subblock `(h, k)` in the picture `m`. -/
def subWord (r : (Bool × Addr (j + 1)) × Fin 3 → Bool)
    (x : ∀ i : SubIn, Bool × Frame (subLev j i)) (m h : Bool) (k : Fin 4) (a : Addr j) : Bool :=
  r ((h, Addr.cons k a), readT m) +
    ((x (.inl ())).2 h m (Addr.cons k a) + (x (.inr (h, k))).2 false m a)

/-- **The readout**: the pair is accepted when all inputs are and no decoded subblock has a flag;
the frame of a subblock is that of the fresh pair with the decoded logical bit. -/
def subRead (r : (Bool × Addr (j + 1)) × Fin 3 → Bool)
    (x : ∀ i : SubIn, Bool × Frame (subLev j i)) : Bool × Frame (j + 1) :=
  (decide (∀ i, (x i).1 = true) && decide (∀ m h k, (dec m (subWord r x m h k)).1 = false),
    fun h m α => (x (.inr (h, α.fst))).2 true m α.snd +
      (dec m (subWord r x m h α.fst)).2 * lvec m α.snd)

/-- **Subblock teleportation**: the pair `P` of level `j + 1` with its eight subblocks teleported
through pairs `B` of level `j`, each input the first accepted one of `M + 1` attempts. -/
noncomputable abbrev subStage (M : ℕ) (P : SelectCircuit (Bool × Frame (j + 1)))
    (oP : Bool × Addr (j + 1) → P.Q) (B : SelectCircuit (Bool × Frame j))
    (oB : Bool × Addr j → B.Q) : SelectCircuit (Bool × Frame (j + 1)) :=
  SelectCircuit.compose (subPart P B) (subPartOut oP oB) (fun _ x => x.1)
    (oneTele.transversal (Bool × Addr (j + 1)) subRead) subSlot M

/-- The output qubits of a subblock teleportation. -/
def subOut {P : SelectCircuit (Bool × Frame (j + 1))} {oP : Bool × Addr (j + 1) → P.Q}
    {B : SelectCircuit (Bool × Frame j)} {oB : Bool × Addr j → B.Q} (x : Bool × Addr (j + 1)) :
    (subStage M P oP B oB).Q :=
  Sum.inr (x, 2)

/-- The locations of a subblock teleportation. -/
abbrev SubL (M : ℕ) (P : SelectCircuit (Bool × Frame (j + 1)))
    (B : SelectCircuit (Bool × Frame j)) : Type :=
  (Σ i : SubIn, Fin (M + 1) × (subPart P B i).L) ⊕ ((Bool × Addr (j + 1)) × Fin 3)

variable {P : SelectCircuit (Bool × Frame (j + 1))} {B : SelectCircuit (Bool × Frame j)}

/-- The acceptances of the inputs. -/
def subA (aP : (P.L → Fault) → Bool) (aB : (B.L → Fault) → Bool) :
    ∀ i : SubIn, ((subPart P B i).L → Fault) → Bool
  | .inl _ => aP
  | .inr _ => aB

/-- The errors of the inputs. -/
def subN (nP : (P.L → Fault) → Bool → Bool → Noise (j + 1))
    (nB : (B.L → Fault) → Bool → Bool → Noise j) :
    ∀ i : SubIn, ((subPart P B i).L → Fault) → Bool → Bool → Noise (subLev j i)
  | .inl _ => nP
  | .inr _ => nB

section Data

variable (aP : (P.L → Fault) → Bool) (aB : (B.L → Fault) → Bool)
  (nP : (P.L → Fault) → Bool → Bool → Noise (j + 1)) (nB : (B.L → Fault) → Bool → Bool → Noise j)
  (F : SubL M P B → Fault)

/-- The errors of the chosen input pair of level `j + 1`. -/
def subPre : Bool → Bool → Noise (j + 1) := nP (partGot (subA aP aB) F F (.inl ()))

/-- The errors of the chosen pairs of the subblocks. -/
def subFresh (i : Bool × Fin 4) : Bool → Bool → Noise j := nB (partGot (subA aP aB) F F (.inr i))

/-- The acceptance of a subblock teleportation. -/
def subAcc : Bool :=
  decide (∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true) &&
    decide (∀ m h k, (decN m (subTestN (subPre aP aB nP F) (subFresh aP aB nB F)
      (fun l => F (.inr l)) m h k)).1 = false)

/-- The errors of the output of a subblock teleportation. -/
def subNoise (m h : Bool) : Noise (j + 1) :=
  subOutN (subPre aP aB nP F) (subFresh aP aB nB F) (fun l => F (.inr l)) m h

/-- The value of the output is that of the input pair of level `j + 1`. -/
def subVal (cP : (P.L → Fault) → (P.L → Bool) → Bool → Bool) (ω : SubL M P B → Bool) (m : Bool) :
    Bool :=
  cP (partGot (subA aP aB) F F (.inl ())) (partGot (subA aP aB) F ω (.inl ())) m

end Data

/-! ### The output is a Bell pair -/

/-- **Subblock teleportation prepares a Bell pair of level `j + 1`**, with the errors
`FibonacciScheme.subOutN` of the chosen inputs. -/
theorem isBell_subStage (M : ℕ) {oP : Bool × Addr (j + 1) → P.Q}
    {oB : Bool × Addr j → B.Q} {aP : (P.L → Fault) → Bool} {aB : (B.L → Fault) → Bool}
    {nP : (P.L → Fault) → Bool → Bool → Noise (j + 1)}
    {nB : (B.L → Fault) → Bool → Bool → Noise j}
    {cP : (P.L → Fault) → (P.L → Bool) → Bool → Bool}
    {cB : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
    (hP : IsBell P oP aP nP cP) (hB : IsBell B oB aB nB cB) :
    IsBell (subStage M P oP B oB) subOut (subAcc aP aB nP nB) (subNoise aP aB nP nB)
      fun F ω m => subVal aP aB F cP ω m := by
  classical
  have key : ∀ (F : SubL M P B → Fault) (ω : SubL M P B → Bool),
      (((subStage M P oP B oB).outcome F ω).1 = subAcc aP aB nP nB F) ∧ ∀ m h,
        Carries m (fun α => (pic m ((subStage M P oP B oB).run F ω)).v (subOut (h, α)) +
          ((subStage M P oP B oB).outcome F ω).2 h m α) (subNoise aP aB nP nB F m h)
            (subVal aP aB F cP ω m) := by
    intro F ω
    obtain ⟨X, hX, -, hrun, hout⟩ := stage_spec (S := subPart P B) (out := subPartOut oP oB)
      (ok := fun _ x => x.1) (M := M) (C := oneTele) (rd := subRead) (slot := subSlot)
      subSlot_injective (fun i => by
        rcases i with i | i
        · exact hP.ne_nil
        · exact hB.ne_nil) (subA aP aB) (fun i => by
        rcases i with i | i
        · exact hP.accept
        · exact hB.accept) F ω
    set x : ∀ i : SubIn, Bool × Frame (subLev j i) := fun i => (subPart P B i).outcome
      (partGot (subA aP aB) F F i) (partGot (subA aP aB) F ω i) with hx
    set r : (Bool × Addr (j + 1)) × Fin 3 → Bool := fun x => (picRun oneTele (oneTele.basis x.2)
      (fun l => F (Sum.inr (x.1, l))) (fun l => ω (Sum.inr (x.1, l)))
        fun q => X (oneTele.basis x.2) (x.1, q)).r x.2 with hr
    have hpre : ∀ m h, Carries m (fun α => X m ((h, α), 0) + (x (.inl ())).2 h m α)
        (subPre aP aB nP F m h) (subVal aP aB F cP ω m) := fun m h =>
      (hP.carries (partGot (subA aP aB) F F (.inl ())) (partGot (subA aP aB) F ω (.inl ())) m
        h).congr (fun α => congrArg (· + _) (hX m (.inl ()) (h, α))) rfl rfl
    have hfresh : ∀ m h k h', Carries m (fun a => X m ((h, Addr.cons k a), bif h' then 2 else 1) +
        (x (.inr (h, k))).2 h' m a) (subFresh aP aB nB F (h, k) m h')
          (cB (partGot (subA aP aB) F F (.inr (h, k))) (partGot (subA aP aB) F ω (.inr (h, k)))
            m) := fun m h k h' =>
      (hB.carries (partGot (subA aP aB) F F (.inr (h, k)))
        (partGot (subA aP aB) F ω (.inr (h, k))) m h').congr
          (fun a => congrArg (· + _) (hX m (.inr (h, k)) (h', a))) rfl rfl
    choose y hy1 hy2 hy3 using fun m h => (hpre m h).sub
    have hrec : ∀ m h k, Carries m (subWord r x m h k)
        (subTestN (subPre aP aB nP F) (subFresh aP aB nB F) (fun l => F (.inr l)) m h k)
          (y m h k + (subPre aP aB nP F m h).top * lv m k +
            cB (partGot (subA aP aB) F F (.inr (h, k)))
              (partGot (subA aP aB) F ω (.inr (h, k))) m) := by
      intro m h k
      refine ((((hy3 m h k).add (hfresh m h k false)).add (Carries.leaf fun a =>
        teleF m (pic m (F (.inr ((h, Addr.cons k a), 0)))))).add (Carries.leaf fun a =>
          (pic m (F (.inr ((h, Addr.cons k a), readT m)))).2)).congr (fun a => ?_) rfl
            (by rw [add_zero, add_zero])
      have h1 : r ((h, Addr.cons k a), readT m) = (picRun oneTele m
          (fun l => F (Sum.inr ((h, Addr.cons k a), l)))
            (fun l => ω (Sum.inr ((h, Addr.cons k a), l)))
              fun q => X m ((h, Addr.cons k a), q)).r (readT m) := by
        change (picRun oneTele (oneTele.basis (readT m)) _ _ fun q =>
          X (oneTele.basis (readT m)) ((h, Addr.cons k a), q)).r _ = _
        rw [basis_readT]
      rw [subWord, h1.trans (picRun_oneTele m _ _ _).2]
      change _ = X m ((h, Addr.cons k a), 0) + _ + (X m ((h, Addr.cons k a), 1) + _) + _ + _
      ring
    have hdec := fun m h k => (hrec m h k).dec
    refine ⟨?_, fun m h => ?_⟩
    · rw [hout]
      change (decide (∀ i, (x i).1 = true) &&
        decide (∀ m h k, (dec m (subWord r x m h k)).1 = false)) = _
      have h1 : ∀ i, (x i).1 = subA aP aB i (partGot (subA aP aB) F F i) := fun i => by
        rcases i with i | i
        · exact hP.accept _ _
        · exact hB.accept _ _
      simp only [hdec, h1]
      rfl
    · have h1 : ∀ α, (pic m ((subStage M P oP B oB).run F ω)).v (subOut (h, α)) =
          X m ((h, α), 2) := fun α =>
        (hrun m (h, α) 2).trans (picRun_oneTele m _ _ _).1
      have h2 : ∀ α, ((subStage M P oP B oB).outcome F ω).2 h m α =
          (x (.inr (h, α.fst))).2 true m α.snd +
            (dec m (subWord r x m h α.fst)).2 * lvec m α.snd := fun α => by
        rw [hout]
        rfl
      refine (Carries.ofSub (n := subNoise aP aB nP nB F m h) (hy1 m h) fun k => ?_).congr
        (fun _ => rfl) rfl (hy2 m h).symm
      refine (((hfresh m h k true).shift (dec m (subWord r x m h k)).2).addOfTop
        (decN m (subTestN (subPre aP aB nP F) (subFresh aP aB nB F) (fun l => F (.inr l)) m h
          k)).2).congr (fun a => ?_) rfl ?_
      · rw [h1, h2]
        exact (add_assoc _ _ _).symm
      · rw [hdec]
        change y m h k + (subPre aP aB nP F m h).top * lv m k = _
        grind
  refine ⟨?_, fun F ω => (key F ω).1, fun F ω => (key F ω).2, fun F m => ?_⟩
  · intro h
    have h1 := (subStage M P oP B oB).complete (.inr ((true, Classical.arbitrary _), (0 : Fin 3)))
    rw [h] at h1
    exact List.not_mem_nil h1
  · obtain ⟨δ, hδ⟩ := hP.flip (partGot (subA aP aB) F F (.inl ())) m
    refine ⟨Sum.elim (fun x => match x with
      | ⟨.inl _, l⟩ => δ l.2
      | ⟨.inr _, _⟩ => 0) 0, fun ω => ?_⟩
    exact (congrArg (fun t => cP _ t m) (funext fun l => rfl)).trans (hδ _)

end FibonacciScheme
