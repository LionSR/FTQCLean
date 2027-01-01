/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.CausalProduct
import FTQCLean.FT.ConstantOverhead.Protocol.Word
import FTQCLean.FT.Tower.Magic.CausalWord

/-!
# The factories and the computation at the same time

The main computation uses the outputs of factories, which run at the same time on other qubits. Here
all of them have one common clock and one adversary. The Pauli error at a faulty location may depend
on the outcomes of all factories and of the main computation at earlier times.

## Main statements

* `ConstantOverheadProtocol.JointClock`: the times of the outcomes of all parts.
  `ConstantOverheadProtocol.JointClock.ofSchedule`: those of a schedule in which a step takes `σ`
  time units.
* `ConstantOverheadProtocol.JointStrategy`: the errors that the adversary chooses, for all parts.
* `ConstantOverheadProtocol.jointErr`: the errors in the main computation: its own, and those of the
  outputs of the factories that it uses.
* `ConstantOverheadProtocol.JointRun.law`: the outcome law of the joint computation.
  `ConstantOverheadProtocol.JointRun.sum_law`: it is a probability law.
* `ConstantOverheadProtocol.JointRun.law_eq`: it is the ideal law, if no factory fails and the
  output of the main computation is exact.
* `ConstantOverheadProtocol.exists_isJointLaw`: every strategy has a joint law.
* `ConstantOverheadProtocol.sum_abs_mean_joint_le`: the mean law under local stochastic noise.

## The model

The parts have disjoint qubits, and a factory gives its outputs to the main computation when it has
ended. So the probability of a joint record is **defined** as a product: for every factory the
probability of its record under its errors (`CDist.Branch.weight`), and for the main computation the
probability of its record under the errors `jointErr`. The errors are those that the adversary
chooses on the joint record. `circuitProb_eq_mul` (`FT/ConstantOverhead/CircuitLaw/BornLaw.lean`)
proves that this product is the Born probability in one circuit on all qubits.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2, 6 and 7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower

namespace ConstantOverheadProtocol

/-! ### The clock and the adversary -/

section Clock

variable {β Q Cp Cb : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] {S D a : ℕ}
  {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ)

/-- The step at whose start the outputs of a factory are used. -/
def useStep {β : Type} {D a : ℕ} (pt : β → Fin D) : (Fin D × Fin a) ⊕ β → ℕ :=
  Sum.elim (fun x => x.1.val) fun b => (pt b).val

/-- The locations of the factory `x`. -/
abbrev FacLoc (x : (Fin D × Fin a) ⊕ β) : Type := (wordTower (G x).get k k).X.C.L

/-- The outcomes of all factories. -/
abbrev FacRecord : Type := ∀ x, FacLoc G k x → Bool

/-- **The outcomes of all factories and of the main computation.** -/
abbrev JointRecord (Cp Cb : Type) : Type := FacRecord G k × Record β Q Cp Cb act D

/-- **A common clock.** The location `l` of the factory `x` acts at the time `fac x l`, in the order
of the schedule of the factory. The outcomes of the checks of the round `t` are known at the time
`check t`, and the Bell record of the step `t` at the time `bell t`. A factory ends before the
outcomes of the round in which its outputs are used. Otherwise the times are arbitrary. -/
structure JointClock (pt : β → Fin D) where
  /-- The time of a location of a factory. -/
  fac : ∀ x, FacLoc G k x → ℕ
  /-- The time of the outcomes of the checks in a round. -/
  check : ℕ → ℕ
  /-- The time of the Bell record of a step. -/
  bell : ℕ → ℕ
  mono : ∀ x l l', (wordTower (G x).get k k).tm l ≤ (wordTower (G x).get k k).tm l' →
    fac x l ≤ fac x l'
  check_lt : ∀ t, check t < bell t
  bell_lt : ∀ t, bell t < check (t + 1)
  deliver : ∀ x l, fac x l < check (useStep pt x)

variable {G k} {pt : β → Fin D}

/-- **The clock of a schedule.** A step of the main computation takes `σ` time units, and its
outcomes come in the last one. The factory `x` takes `tE + 1` time units and ends just before the
step in which its outputs are used. The clock is shifted, so that all factories start after the time
`0`, and a time unit has two times, so that the Bell record comes after the checks. -/
noncomputable def JointClock.ofSchedule {σ : ℕ} (hσ : 1 ≤ σ) : JointClock G k pt where
  fac x l := 2 * (∑ x, ((wordTower (G x).get k k).tE + 1) + σ * useStep pt x +
    (wordTower (G x).get k k).tm l - ((wordTower (G x).get k k).tE + 1))
  check t := 2 * (∑ x, ((wordTower (G x).get k k).tE + 1) + σ * t + (σ - 1))
  bell t := 2 * (∑ x, ((wordTower (G x).get k k).tE + 1) + σ * t + (σ - 1)) + 1
  mono x l l' h := by omega
  check_lt t := Nat.lt_succ_self _
  bell_lt t := by
    rw [Nat.mul_succ]
    omega
  deliver x l := by
    have h1 := inTime_wordTower (G x).get k k l
    have h2 := single_le_sum (f := fun x => (wordTower (G x).get k k).tE + 1)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    omega

variable (clk : JointClock G k pt)

namespace JointClock

theorem check_mono {s t : ℕ} (h : s ≤ t) : clk.check s ≤ clk.check t :=
  monotone_nat_of_le_succ (fun t => ((clk.check_lt t).trans (clk.bell_lt t)).le) h

theorem check_lt_check {s t : ℕ} (h : clk.check s < clk.check t) : s < t :=
  lt_of_not_ge fun h' => absurd (clk.check_mono h') (not_le.2 h)

theorem bell_lt_check {s t : ℕ} (h : clk.bell s < clk.check t) : s < t :=
  clk.check_lt_check ((clk.check_lt s).trans h)

theorem check_lt_bell {s t : ℕ} (h : clk.check s < clk.bell t) : s ≤ t :=
  Nat.le_of_lt_succ (clk.check_lt_check (h.trans (clk.bell_lt t)))

theorem bell_lt_bell {s t : ℕ} (h : clk.bell s < clk.bell t) : s < t :=
  lt_of_not_ge fun h' => by
    rcases h'.eq_or_lt with rfl | h'
    · exact lt_irrefl _ h
    · exact absurd ((clk.bell_lt t).le.trans ((clk.check_mono h').trans (clk.check_lt s).le))
        (not_le.2 h)

/-- The records of the main computation agree before the time `n`. -/
def SameRec (n : ℕ) (r r' : Record β Q Cp Cb act D) : Prop :=
  ∀ t : Fin D, (clk.check t < n → (r t).1 = (r' t).1) ∧ (clk.bell t < n → (r t).2 = (r' t).2)

/-- **The joint records agree before the time `n`.** -/
def Same (n : ℕ) (y y' : JointRecord G k Cp Cb) : Prop :=
  (∀ x l, clk.fac x l < n → y.1 x l = y'.1 x l) ∧ clk.SameRec n y.2 y'.2

variable {clk}

theorem SameRec.mono {m n : ℕ} (h : m ≤ n) {r r' : Record β Q Cp Cb act D}
    (hr : clk.SameRec n r r') : clk.SameRec m r r' :=
  fun t => ⟨fun ht => (hr t).1 (ht.trans_le h), fun ht => (hr t).2 (ht.trans_le h)⟩

theorem Same.mono {m n : ℕ} (h : m ≤ n) {y y' : JointRecord G k Cp Cb} (hy : clk.Same n y y') :
    clk.Same m y y' := ⟨fun x l hl => hy.1 x l (hl.trans_le h), hy.2.mono h⟩

theorem SameRec.eq_of_lt {t : ℕ} {r r' : Record β Q Cp Cb act D}
    (h : clk.SameRec (clk.check t) r r') (i : Fin D) (hi : i.val < t) : r i = r' i :=
  Prod.ext ((h i).1 (((clk.check_lt i).trans (clk.bell_lt i)).trans_le (clk.check_mono hi)))
    ((h i).2 ((clk.bell_lt i).trans_le (clk.check_mono hi)))

theorem sameRec_check {t : ℕ} {r r' : Record β Q Cp Cb act D}
    (h : ∀ i : Fin D, i.val < t → r i = r' i) : clk.SameRec (clk.check t) r r' :=
  fun i => ⟨fun hi => by rw [h i (clk.check_lt_check hi)],
    fun hi => by rw [h i (clk.bell_lt_check hi)]⟩

theorem sameRec_bell {t : Fin D} {r r' : Record β Q Cp Cb act D} (h : ∀ i < t, r i = r' i)
    (h' : (r t).1 = (r' t).1) : clk.SameRec (clk.bell t) r r' := fun i => ⟨fun hi => by
    rcases (clk.check_lt_bell hi).eq_or_lt with h1 | h1
    · rw [Fin.ext h1, h']
    · rw [h i h1], fun hi => by rw [h i (clk.bell_lt_bell hi)]⟩

variable (clk)

/-- The time at which a location of the main computation can see all earlier outcomes: for the
extraction round `t` that of its outcomes, for the Bell measurement of a step that of its record,
and for the output of a step that of the outcomes of the next round. -/
def sees : RegLoc β Q Cp Cb S D → ℕ
  | .inl (_, l) => clk.check (roundOf l)
  | .inr (.inl (_, t, _)) => clk.check (t + 1)
  | .inr (.inr (_, t, _)) => clk.bell t

end JointClock

/-- The errors of the main computation depend only on the earlier outcomes of all parts. -/
def JointCausal (e : JointRecord G k Cp Cb → RegLoc β Q Cp Cb S D → Pauli2) : Prop :=
  ∀ l y y', clk.Same (clk.sees l) y y' → e y l = e y' l

/-- **A strategy of the adversary** for the faulty locations `Φ`. The locations of the main
computation are `Z`, at the places `d`. The adversary chooses a Pauli error at every faulty location
of all parts, and it may depend on the outcomes of all parts at earlier times. -/
structure JointStrategy {Z : Type} (d : Z → RegLoc β Q Cp Cb S D)
    (Φ : Finset (Z ⊕ Σ x, FacLoc G k x)) where
  /-- The Pauli faults in the factories. -/
  fac : JointRecord G k Cp Cb → ∀ x, FacLoc G k x → Fault
  /-- The Pauli errors in the main computation. -/
  main : JointRecord G k Cp Cb → Z → Pauli2
  fac_causal : ∀ x l y y', clk.Same (clk.fac x l) y y' → fac y x l = fac y' x l
  main_causal : ∀ z y y', clk.Same (clk.sees (d z)) y y' → main y z = main y' z
  fac_eq : ∀ y x l, Sum.inr ⟨x, l⟩ ∉ Φ → fac y x l = 0
  main_eq : ∀ y z, Sum.inl z ∉ Φ → main y z = 0

/-- The outputs of the factory `x` are used on the record `r`: the factory is for the gate that the
controller chooses, or for the first state of a block. -/
def Used (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (r : Record β Q Cp Cb act D) :
    (Fin D × Fin a) ⊕ β → Prop
  | .inl (t, i) => ctrl r t = i
  | .inr _ => True

variable {clk} {Z : Type} [Fintype Z] [DecidableEq Z] [DecidableEq Cp] [DecidableEq Cb]
  {d : Z → RegLoc β Q Cp Cb S D} {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)}

open scoped Classical in
/-- **The errors in the main computation** on a joint record: at a place the sum of the errors of
its own locations there and of the error of the output of a factory that is used there. -/
noncomputable def jointErr (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
    (E : JointStrategy clk d Φ) (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (y : JointRecord G k Cp Cb) (l : RegLoc β Q Cp Cb S D) : Pauli2 :=
  ∑ z with d z = l, E.main y z +
    ∑ j : Σ x, FacReg act Q D a x with facPlace act pt j = l ∧ Used ctrl y.2 j.1,
      ((F2.ofBool (((B j.1).err (E.fac y j.1) (y.1 j.1)).1 j.2),
        F2.ofBool (((B j.1).err (E.fac y j.1) (y.1 j.1)).2 j.2)), 0)

omit [DecidableEq Cp] [DecidableEq Cb] in
/-- The outputs of a factory are used after it has ended. -/
theorem check_le_sees (j : Σ x, FacReg act Q D a x) :
    clk.check (useStep pt j.1) ≤ clk.sees (facPlace (Cp := Cp) (Cb := Cb) (S := S) act pt j) := by
  obtain ⟨⟨t, i⟩ | b, q⟩ := j
  · simp only [facPlace, ancPlaceC, ancPlace]
    split_ifs
    · exact ((clk.check_lt t).trans (clk.bell_lt t)).le
    · exact (clk.check_lt t).le
  · exact le_rfl

open scoped Classical in
/-- The errors in the main computation depend only on earlier outcomes. -/
theorem jointCausal_jointErr {ctrl : Record β Q Cp Cb act D → ℕ → Fin a}
    (hctrl : ∀ (t : ℕ) r r', (∀ i : Fin D, i.val < t → r i = r' i) → ctrl r t = ctrl r' t)
    (E : JointStrategy clk d Φ) (B : ∀ x, Branch (G x).get k k (inPart Φ x)) :
    JointCausal clk (jointErr ctrl E B) := by
  intro l y y' h
  have h1 : ∀ j : Σ x, FacReg act Q D a x, facPlace act pt j = l →
      clk.Same (clk.check (useStep pt j.1)) y y' := fun j hj =>
    h.mono ((check_le_sees j).trans_eq (congrArg _ hj))
  have h2 : ∀ j : Σ x, FacReg act Q D a x, facPlace act pt j = l →
      (Used ctrl y.2 j.1 ↔ Used ctrl y'.2 j.1) := fun j hj => by
    have h3 := h1 j hj
    obtain ⟨⟨t, i⟩ | b, q⟩ := j
    · have h4 := hctrl t y.2 y'.2 h3.2.eq_of_lt
      simp only [Used, h4]
    · rfl
  unfold jointErr
  refine congrArg₂ _ (sum_congr rfl fun z hz => E.main_causal z y y' ?_) (sum_congr ?_ ?_)
  · rw [(mem_filter.1 hz).2]
    exact h
  · ext j
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun hj => h2 j hj
  · intro j hj
    have h3 := h1 j (mem_filter.1 hj).2.1
    have h4 : y.1 j.1 = y'.1 j.1 := funext fun l => h3.1 _ l (clk.deliver _ l)
    have h5 : E.fac y j.1 = E.fac y' j.1 := funext fun l =>
      E.fac_causal _ l y y' (h3.mono (clk.deliver _ l).le)
    rw [h4, h5]

open scoped Classical in
/-- If no factory fails, then the errors in the main computation are at the places `errPlacesW`. -/
theorem regRealize_jointErr (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
    (E : JointStrategy clk d Φ) (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    [Fintype Cp] [Fintype Cb] (y : JointRecord G k Cp Cb) :
    regRealize (Consumer.errPlacesW (fun x => wordEnd (G x).get) (fun _ => Fac.depth k) k d
      (facPlace act pt) Φ) (jointErr ctrl E B y) = jointErr ctrl E B y := by
  funext l
  unfold regRealize
  split_ifs with hl
  · rfl
  simp only [Consumer.errPlacesW, mem_filter, mem_univ, true_and, not_or] at hl
  symm
  unfold jointErr
  rw [sum_eq_zero, sum_eq_zero, add_zero]
  · intro j hj
    have h2 := (B j.1).err_eq (E.fac y j.1) (y.1 j.1)
      (fun l' hl' => E.fac_eq y _ l' fun h => hl' (mem_filter.2 ⟨mem_univ _, h⟩)) j.2
      fun h => hl.2.2 ⟨j, (mem_filter.1 hj).2.1, h⟩
    rw [h2.1, h2.2]
    rfl
  · exact fun z hz => E.main_eq y z fun h => hl.2.1 ⟨z, (mem_filter.1 hz).2, h⟩

end Clock
/-! ### The joint computation -/

section Joint

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ} {pt : β → Fin D} (clk : JointClock G k pt)
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-- **The main computation next to the factories**, with the errors `e y` on the joint record `y`.
For all outcomes `s` of the factories it is an adaptive computation. Its faults, gates and ancillas
depend only on the earlier outcomes of all parts. -/
structure JointRun (C : CSSCode Q) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ} {pt : β → Fin D} (clk : JointClock G k pt)
    (e : JointRecord G k Cp Cb → RegLoc β Q Cp Cb S D → Pauli2) (V : Type) where
  /-- The computation for given outcomes of the factories. -/
  run : ∀ s : FacRecord G k, AdaptiveRun Pp τp Pb τb C decP decB act (fun r => e (s, r)) V
  round_causal : ∀ (t : Fin D) (y y' : JointRecord G k Cp Cb), clk.Same (clk.check t) y y' →
    (run y.1).F y.2 t = (run y'.1).F y'.2 t ∧ (run y.1).G y.2 t = (run y'.1).G y'.2 t
  step_causal : ∀ (t : Fin D) (y y' : JointRecord G k Cp Cb),
    clk.Same (clk.check (t + 1)) y y' → (run y.1).steps y.2 t = (run y'.1).steps y'.2 t
  gate_causal : ∀ (t : Fin D) (y y' : JointRecord G k Cp Cb), clk.Same (clk.bell t) y y' →
    ((run y.1).steps y.2 t).U = ((run y'.1).steps y'.2 t).U ∧
    ((run y.1).steps y.2 t).mem = ((run y'.1).steps y'.2 t).mem ∧
    ((run y.1).steps y.2 t).G = ((run y'.1).steps y'.2 t).G ∧
    ((run y.1).steps y.2 t).Mx = ((run y'.1).steps y'.2 t).Mx ∧
    ((run y.1).steps y.2 t).Mz = ((run y'.1).steps y'.2 t).Mz ∧
    ((run y.1).steps y.2 t).Cf = ((run y'.1).steps y'.2 t).Cf ∧
    ((run y.1).steps y.2 t).a₁ = ((run y'.1).steps y'.2 t).a₁ ∧
    ((run y.1).steps y.2 t).a₂ = ((run y'.1).steps y'.2 t).a₂

variable {clk Pp τp Pb τb} {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
  {decB : ∀ T, Decoder (spacetime Pb T)}
  {e : JointRecord G k Cp Cb → RegLoc β Q Cp Cb S D → Pauli2} {V : Type}

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
/-- For given outcomes of the factories the errors are causal. -/
theorem JointCausal.isCausal (he : JointCausal clk e) (s : FacRecord G k) :
    IsCausal fun r => e (s, r) where
  round b l _ _ h := he (.inl (b, l)) _ _ ⟨fun _ _ _ => rfl, JointClock.sameRec_check h⟩
  meas b t q _ _ h h' :=
    he (.inr (.inr (b, t, q))) _ _ ⟨fun _ _ _ => rfl, JointClock.sameRec_bell h h'⟩
  out b t q _ _ h := he (.inr (.inl (b, t, q))) _ _
    ⟨fun _ _ _ => rfl, JointClock.sameRec_check fun i hi => h i (Nat.le_of_lt_succ hi)⟩

/-- **The main computation next to the factories exists** for all errors that depend on earlier
outcomes. -/
theorem exists_jointRun (he : JointCausal clk e)
    (U : Record β Q Cp Cb act D → ∀ t,
      Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ)
    (hU : ∀ r t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      U r t *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace)
    (hc : ∀ (t : Fin D) r r', (∀ i < t, r i = r' i) → (r t).1 = (r' t).1 → U r t = U r' t)
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V)
    (hread : ∀ r y, ∀ c ∈ (blockCSS β C).C_X, read r (y + c) = read r y) :
    ∃ J : JointRun Pp τp Pb τb C decP decB act clk e V,
      (∀ s r t, ((J.run s).steps r t).U = U r t) ∧ ∀ s, (J.run s).read = read := by
  have hlt : ∀ {n : ℕ} {y y' : JointRecord G k Cp Cb}, clk.Same (clk.check n) y y' →
      ∀ b l, roundOf l ≤ n → e y (.inl (b, l)) = e y' (.inl (b, l)) := fun h b l hl =>
    he _ _ _ (h.mono (clk.check_mono hl))
  refine ⟨⟨fun s => .ofNoise C decP decB act (he.isCausal s) U hU hc read hread,
    fun t y y' h => ?_, fun t y y' h => ?_, fun t y y' h => ?_⟩, fun _ _ _ => rfl, fun _ => rfl⟩
  · have h1 : roundOnly (e y) t = roundOnly (e y') t :=
      roundOnly_congr fun b l hl => hlt h b l hl.le
    exact ⟨congrArg (fun e' => (noisyFaults Pp τp Pb τb e').val.1 t) h1,
      congrArg (fun e' => (noisyFaults Pp τp Pb τb e').val.2 t) h1⟩
  · have hr := h.2.eq_of_lt
    have h0 : ∀ i < t, y.2 i = y'.2 i := fun i hi => hr i (Nat.lt_succ_of_lt hi)
    have ht := hr t (Nat.lt_succ_self _)
    have h2 : recX y.2 t = recX y'.2 t := by simp only [recX, ht]
    have h3 : recZ y.2 t = recZ y'.2 t := by simp only [recZ, ht]
    change noisyStep Pp τp Pb τb decP decB act (e y) t (U y.2 t) (recX y.2 t) (recZ y.2 t) =
      noisyStep Pp τp Pb τb decP decB act (e y') t (U y'.2 t) (recX y'.2 t) (recZ y'.2 t)
    rw [hc t y.2 y'.2 h0 (congrArg (·.1) ht), h2, h3]
    exact noisyStep_congr Pp τp Pb τb decP decB act
      (fun b => ⟨fun l hl => hlt h b l (hl.trans (Nat.le_succ _)),
        fun i q hi => he _ _ _ (h.mono (clk.check_mono (Nat.succ_le_succ hi.le)))⟩)
      (fun b q => he _ _ _ (h.mono (clk.bell_lt t).le)) (fun b q => he _ _ _ h) _ _ _
  · have h0 : ∀ i < t, y.2 i = y'.2 i := (h.2.mono (clk.check_lt t).le).eq_of_lt
    refine ⟨hc t y.2 y'.2 h0 ((h.2 t).1 (clk.check_lt t)), rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    have h1 : ∀ (c : Pauli2 → F2) b, measErr (e y) c b t = measErr (e y') c b t := fun c b =>
      funext fun q => by
        simp only [measErr, t.isLt, dite_true, he (.inr (.inr (b, t, q))) y y' h]
    simp only [AdaptiveRun.ofNoise, noisyStep, h1]

namespace JointRun

variable (J : JointRun Pp τp Pb τb C decP decB act clk e V)

/-- The main computation, if the factories answer to its outcomes with the outcomes `s r`. -/
def answer (s : Record β Q Cp Cb act D → FacRecord G k)
    (hs : ∀ n r r', clk.SameRec n r r' → clk.Same n (s r, r) (s r', r')) :
    AdaptiveRun Pp τp Pb τb C decP decB act (fun r => e (s r, r)) V where
  steps r := (J.run (s r)).steps r
  F r := (J.run (s r)).F r
  G r := (J.run (s r)).G r
  read r := (J.run (s r)).read r
  follows r := (J.run (s r)).follows r
  code r := (J.run (s r)).code r
  supp r := (J.run (s r)).supp r
  round r := (J.run (s r)).round r
  logical r := (J.run (s r)).logical r
  bell r := (J.run (s r)).bell r
  round_causal t r r' h :=
    J.round_causal t (s r, r) (s r', r') (hs _ _ _ (JointClock.sameRec_check h))
  step_causal t r r' h := J.step_causal t (s r, r) (s r', r')
    (hs _ _ _ (JointClock.sameRec_check fun i hi => h i (Nat.le_of_lt_succ hi)))
  gate_causal t r r' h h' :=
    J.gate_causal t (s r, r) (s r', r') (hs _ _ _ (JointClock.sameRec_bell h h'))

/-- **The outcome law of the joint computation**: the sum over the outcomes `y` of all parts of the
probabilities of the records of all factories and of the main computation, each with the errors that
the adversary chooses on `y`. The product is the definition of the joint law, see the head of this
file. -/
noncomputable def law {Z : Type} {d : Z → RegLoc β Q Cp Cb S D}
    [DecidableEq Z] {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)} [DecidableEq V]
    (E : JointStrategy clk d Φ) (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (Ψ₀ : (β × Q → F2) → ℂ) (v : V) : ℝ :=
  ∑ y : JointRecord G k Cp Cb,
    (∏ x, (B x).weight (E.fac y x) (y.1 x)) * (J.run y.1).recLaw Ψ₀ y.2 v

end JointRun

/-! ### The total probability -/

section Total

/-- The records of one part: a factory or the main computation (`none`). -/
def PartRec (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ) (Cp Cb : Type) :
    Option ((Fin D × Fin a) ⊕ β) → Type
  | none => Record β Q Cp Cb act D
  | some x => FacLoc G k x → Bool

noncomputable instance : ∀ o, Fintype (PartRec G k Cp Cb o)
  | none => inferInstanceAs (Fintype (Record β Q Cp Cb act D))
  | some x => inferInstanceAs (Fintype (FacLoc G k x → Bool))

instance : ∀ o, Nonempty (PartRec G k Cp Cb o)
  | none => inferInstanceAs (Nonempty (Record β Q Cp Cb act D))
  | some x => inferInstanceAs (Nonempty (FacLoc G k x → Bool))

/-- The joint record is the family of the records of all parts. -/
def partEquiv : (∀ o, PartRec G k Cp Cb o) ≃ JointRecord G k Cp Cb where
  toFun z := (fun x => z (some x), z none)
  invFun y
    | none => y.2
    | some x => y.1 x
  left_inv z := funext fun o => by cases o <;> rfl
  right_inv _ := rfl

variable (clk)

/-- What is known of the records of the parts before a time. -/
def partClock : ∀ o, CausalProduct.Clock (PartRec G k Cp Cb o)
  | none =>
    { cut := fun n (r : Record β Q Cp Cb act D) t =>
        (if clk.check t < n then (r t).1 else 0, if clk.bell t < n then (r t).2 else 0)
      cut_cut := fun m n r h => funext fun t => by
        refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega
      zero := fun _ _ => rfl }
  | some x =>
    { cut := fun n (s : FacLoc G k x → Bool) l => if clk.fac x l < n then s l else false
      cut_cut := fun m n r h => funext fun l => by
        dsimp only
        split_ifs <;> first | rfl | omega
      zero := fun _ _ => rfl }

variable {clk}

omit [DecidableEq Cp] [DecidableEq Cb] in
theorem partClock_none_iff {n : ℕ} {r r' : Record β Q Cp Cb act D} :
    (partClock clk none).cut n r = (partClock clk none).cut n r' ↔ clk.SameRec n r r' := by
  refine ⟨fun h t => ?_, fun h => funext fun t => ?_⟩
  · have h1 := Prod.ext_iff.1 (congrFun h t)
    simp only [partClock] at h1
    exact ⟨fun ht => by simpa [ht] using h1.1, fun ht => by simpa [ht] using h1.2⟩
  · refine Prod.ext ?_ ?_ <;> simp only [partClock] <;> split_ifs with ht
    · exact (h t).1 ht
    · rfl
    · exact (h t).2 ht
    · rfl

omit [DecidableEq Cp] [DecidableEq Cb] in
theorem partClock_some_iff {n : ℕ} {x : (Fin D × Fin a) ⊕ β} {s s' : FacLoc G k x → Bool} :
    (partClock (Cp := Cp) (Cb := Cb) clk (some x)).cut n s =
      (partClock (Cp := Cp) (Cb := Cb) clk (some x)).cut n s' ↔
        ∀ l, clk.fac x l < n → s l = s' l := by
  refine ⟨fun h l hl => ?_, fun h => funext fun l => ?_⟩
  · have h1 := congrFun h l
    simpa [partClock, hl] using h1
  · simp only [partClock]
    split_ifs with hl
    · exact h l hl
    · rfl

omit [DecidableEq Cp] [DecidableEq Cb] in
/-- The parts agree before a time if and only if the joint records do. -/
theorem same_partEquiv_iff {n : ℕ} {z z' : ∀ o, PartRec G k Cp Cb o} :
    (∀ o, (partClock clk o).cut n (z o) = (partClock clk o).cut n (z' o)) ↔
      clk.Same n (partEquiv z) (partEquiv z') :=
  ⟨fun h => ⟨fun _ => partClock_some_iff.1 (h (some _)), partClock_none_iff.1 (h none)⟩, fun h o =>
    match o with
    | none => partClock_none_iff.2 h.2
    | some x => partClock_some_iff.2 (h.1 x)⟩

variable {Z : Type} [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)}

namespace JointRun

variable (J : JointRun Pp τp Pb τb C decP decB act clk e V)

/-- **The outcome law of the joint computation is a probability law**, if no factory fails. -/
theorem sum_law [Fintype V] [DecidableEq V] (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (E : JointStrategy clk d Φ) (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x))
    (hanc : ∀ s r (t : Fin D), vecState (((J.run s).steps r t).U *
      (blockCSS {b // act t b} C).toStabCode.projector) ≠ 0)
    {Ψ₀ : (β × Q → F2) → ℂ} (h1 : vecNormSq Ψ₀ = 1) : ∑ v, J.law E B Ψ₀ v = 1 := by
  -- the weights of the parts
  let f : ∀ o : Option ((Fin D × Fin a) ⊕ β), (∀ o, PartRec G k Cp Cb o) → ℝ
    | none => fun z => ∑ v, (J.run (partEquiv z).1).recLaw Ψ₀ (partEquiv z).2 v
    | some x => fun z => (B x).weight (E.fac (partEquiv z) x) ((partEquiv z).1 x)
  have hf : ∀ o, CausalProduct.Normalized (partClock clk) o (f o) := by
    rintro (_ | x) g hg hc
    · have h2 : ∀ r, partEquiv (g r) = ((partEquiv (g r)).1, r) := fun r =>
        Prod.ext rfl (hg r)
      have h3 := (J.answer (fun r => (partEquiv (g r)).1) fun n r r' h => by
        have h4 := same_partEquiv_iff.1 (hc n r r' (partClock_none_iff.2 h))
        rw [h2 r, h2 r'] at h4
        exact h4).sum_law hτ
          (fun r t => hanc _ r t) h1
      unfold AdaptiveRun.law at h3
      rw [sum_comm] at h3
      refine Eq.trans (sum_congr rfl fun r _ => ?_) h3
      change ∑ v, (J.run (partEquiv (g r)).1).recLaw Ψ₀ (partEquiv (g r)).2 v = _
      rw [show (partEquiv (g r)).2 = r from hg r]
      rfl
    · refine Eq.trans (sum_congr rfl fun s _ => ?_) ((B x).sum_weight (hΦ x)
        (E := fun s => E.fac (partEquiv (g s)) x) (fun s s' l h => ?_) fun s l hl =>
          E.fac_eq _ x l fun h => hl (mem_filter.2 ⟨mem_univ _, h⟩))
      · change (B x).weight _ ((partEquiv (g s)).1 x) = _
        rw [show (partEquiv (g s)).1 x = s from hg s]
      · refine E.fac_causal x l _ _ (same_partEquiv_iff.1 (hc _ s s'
          (partClock_some_iff.2 fun l' hl' => h l' ?_)))
        exact lt_of_not_ge fun h' => absurd (clk.mono x _ _ h') (not_le.2 hl')
  -- a time after all outcomes
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ∈ (univ.image fun j : Σ x, FacLoc G k x => clk.fac j.1 j.2) ∪
      {clk.check D}, n < N :=
    ⟨_, fun n hn => Nat.lt_succ_of_le (le_sup (f := id) hn)⟩
  have hD := hN _ (mem_union_right _ (mem_singleton_self _))
  have key := CausalProduct.sum_prod hf (N := N) fun o a => by
    rcases o with _ | x
    · refine funext fun t => ?_
      have h2 := (clk.bell_lt t).trans_le (clk.check_mono t.isLt)
      have h3 := clk.check_lt t
      simp only [partClock, h2.trans hD, h3.trans (h2.trans hD), ite_true]
    · refine funext fun l => ?_
      have h2 := hN _ (mem_union_left _ (mem_image_of_mem
        (fun j : Σ x, FacLoc G k x => clk.fac j.1 j.2) (mem_univ ⟨x, l⟩)))
      simp only [partClock, h2, ite_true]
  unfold law
  rw [sum_comm, ← key]
  refine (Equiv.sum_comp partEquiv _).symm.trans (sum_congr rfl fun z _ => ?_)
  rw [Fintype.prod_option, ← mul_sum, mul_comm]

open scoped Classical in
/-- **The joint computation has the ideal outcome law**, if no factory fails and the output of the
main computation is exact for all errors at the places `errPlacesW`. -/
theorem law_eq [Fintype Z] [Fintype V] [DecidableEq V] (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x))
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} {E : JointStrategy clk d Φ}
    {B : ∀ x, Branch (G x).get k k (inPart Φ x)}
    (J : JointRun Pp τp Pb τb C decP decB act clk (jointErr ctrl E B) V)
    (hU : ∀ s r (t : Fin D), ((J.run s).steps r t).U ∈ Matrix.unitaryGroup _ ℂ)
    (hex : ∀ e, CircuitExactOutput Pp τp Pb τb C decP decB act
      (regRealize (Consumer.errPlacesW (fun x => wordEnd (G x).get) (fun _ => Fac.depth k) k d
        (facPlace act pt) Φ) e))
    {Ψ₀ : (β × Q → F2) → ℂ} (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace)
    (h1 : vecNormSq Ψ₀ = 1) {l : V → ℝ} (hl : ∀ s, (J.run s).HasIdealLaw Ψ₀ l) (hl1 : ∑ v,
        l v = 1) :
    J.law E B Ψ₀ = l := by
  have h0 : Ψ₀ ≠ 0 := fun h0 => by simp [h0, vecNormSq_eq_sum_norm_sq] at h1
  choose w hw using fun y : JointRecord G k Cp Cb =>
    (J.run y.1).exists_recLaw_eq (r := y.2) hΨ₀ (hl y.1) (by
      have h2 := hex (jointErr ctrl E B y)
      rwa [regRealize_jointErr] at h2)
  have h3 : ∀ v, J.law E B Ψ₀ v =
      (∑ y : JointRecord G k Cp Cb, (∏ x, (B x).weight (E.fac y x) (y.1 x)) * w y) * l v :=
    fun v => by
      rw [law, sum_mul]
      exact sum_congr rfl fun y _ => by rw [hw y v, mul_assoc]
  have h4 := J.sum_law hτ E B hΦ (fun s r t => vecState_mul_projector_ne_zero hΨ₀ h0 (act t)
    (hU s r t)) h1
  simp only [h3, ← mul_sum, hl1, mul_one] at h4
  funext v
  rw [h3, h4, one_mul]

end JointRun

end Total

/-! ### The noise -/

section Noise

variable {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  (Pp τp Pb τb C decP decB)

/-- **`P` is an outcome law of the joint computation** for the strategy `E`: that of a main
computation with the errors `jointErr`, with the gates `U (t, ctrl r t)` and the readout `read`,
next to the factories. -/
def IsJointLaw {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)} [DecidableEq V]
    (U : ∀ x : Fin D × Fin a, Matrix (ActReg act Q x.1 → F2) (ActReg act Q x.1 → F2) ℂ)
    (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V) (Ψ₀ : (β × Q → F2) → ℂ)
    (E : JointStrategy clk d Φ) (P : V → ℝ) : Prop :=
  ∃ (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (J : JointRun Pp τp Pb τb C decP decB act clk (jointErr ctrl E B) V),
    (∀ s r (t : Fin D), ((J.run s).steps r t).U = U (t, ctrl r t)) ∧
      (∀ s, (J.run s).read = read) ∧ P = J.law E B Ψ₀

variable {Pp τp Pb τb C decP decB}

/-- **Every strategy has a joint law**, if no factory fails and there is a computation without noise
that has these gates and this readout. -/
theorem exists_isJointLaw [DecidableEq V] {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)}
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x))
    {U : ∀ x : Fin D × Fin a, Matrix (ActReg act Q x.1 → F2) (ActReg act Q x.1 → F2) ℂ}
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a}
    (hctrl : ∀ (t : ℕ) r r', (∀ i : Fin D, i.val < t → r i = r' i) → ctrl r t = ctrl r' t)
    (R : AdaptiveRun Pp τp Pb τb C decP decB act (fun _ => 0) V)
    (hR : ∀ r (t : Fin D), (R.steps r t).U = U (t, ctrl r t)) (Ψ₀ : (β × Q → F2) → ℂ)
    (E : JointStrategy clk d Φ) :
    ∃ P, IsJointLaw Pp τp Pb τb C decP decB U ctrl R.read Ψ₀ E P := by
  let B : ∀ x, Branch (G x).get k k (inPart Φ x) := fun x => (exists_branch (hΦ x)).some
  obtain ⟨J, h1, h2⟩ : ∃ J : JointRun Pp τp Pb τb C decP decB act clk (jointErr ctrl E B) V,
      (∀ s r t, ((J.run s).steps r t).U = (R.steps r t).U) ∧ ∀ s, (J.run s).read = R.read :=
    exists_jointRun (jointCausal_jointErr hctrl E B) (fun r t => (R.steps r t).U) R.code
      (fun t r r' h h' => (R.gate_causal t r r' h h').1) R.read R.logical
  exact ⟨_, B, J, fun s r t => (h1 s r t).trans (hR r t), h2, rfl⟩

open scoped Classical in
/-- **The mean outcome law of the factories and the main computation together.** The faulty
locations are `Φ` with the probability `μ Φ`, and the adversary has the strategy `E Φ ξ` with the
probability `adv Φ ξ`. If no factory fails, then `P Φ ξ` is an outcome law of the joint computation.
If some factory fails, then it can be any probability law. The mean law is within `2 ε` of the ideal
one, if with probability at least `1 - ε` no factory fails and the output of the main computation is
exact for all errors at the places `errPlacesW`. -/
theorem sum_abs_mean_joint_le [Fintype V] [DecidableEq V] (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    {U : ∀ x : Fin D × Fin a, Matrix (ActReg act Q x.1 → F2) (ActReg act Q x.1 → F2) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup _ ℂ) {ctrl : Record β Q Cp Cb act D → ℕ → Fin a}
    {read : Record β Q Cp Cb act D → (β × Q → F2) → V} {Ψ₀ : (β × Q → F2) → ℂ}
    (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace) (hn : vecNormSq Ψ₀ = 1) {l : V → ℝ}
    (hl : ∀ v, 0 ≤ l v) (hl1 : ∑ v, l v = 1)
    (hid : ∀ e (R : AdaptiveRun Pp τp Pb τb C decP decB act e V),
      (∀ r (t : Fin D), (R.steps r t).U = U (t, ctrl r t)) → R.read = read → R.HasIdealLaw Ψ₀ l)
    {μ : Finset (Z ⊕ Σ x, FacLoc G k x) → ℝ} (hμ : ∀ Φ, 0 ≤ μ Φ) (hμ1 : ∑ Φ, μ Φ = 1) {ε : ℝ}
    (hε : ∑ Φ, (if (∃ x, Fails (G x).get k k (inPart Φ x)) ∨
      ∃ e, ¬ CircuitExactOutput Pp τp Pb τb C decP decB act (regRealize
        (Consumer.errPlacesW (fun x => wordEnd (G x).get) (fun _ => Fac.depth k) k d
          (facPlace act pt) Φ) e) then μ Φ else 0) ≤ ε)
    {Ξ : Type*} [Fintype Ξ] {adv : Finset (Z ⊕ Σ x, FacLoc G k x) → Ξ → ℝ}
    (h0 : ∀ Φ ξ, 0 ≤ adv Φ ξ) (h1 : ∀ Φ, ∑ ξ, adv Φ ξ = 1) (E : ∀ Φ, Ξ → JointStrategy clk d Φ)
    {P : Finset (Z ⊕ Σ x, FacLoc G k x) → Ξ → V → ℝ} (hP : ∀ Φ ξ v, 0 ≤ P Φ ξ v)
    (hP1 : ∀ Φ ξ, ∑ v, P Φ ξ v = 1)
    (hJ : ∀ Φ ξ, (∀ x, ¬ Fails (G x).get k k (inPart Φ x)) →
      IsJointLaw Pp τp Pb τb C decP decB U ctrl read Ψ₀ (E Φ ξ) (P Φ ξ)) :
    ∑ v, |∑ Φ, ∑ ξ, μ Φ * adv Φ ξ * P Φ ξ v - l v| ≤ 2 * ε := by
  have key := sum_abs_mean_sub_le hμ hμ1 (P := fun Φ v => ∑ ξ, adv Φ ξ * P Φ ξ v)
    (fun Φ v => sum_nonneg fun ξ _ => mul_nonneg (h0 Φ ξ) (hP Φ ξ v))
    (fun Φ => by rw [sum_comm]; simp only [← mul_sum, hP1, mul_one, h1]) hl hl1
    (good := fun Φ => ¬ ((∃ x, Fails (G x).get k k (inPart Φ x)) ∨
      ∃ e, ¬ CircuitExactOutput Pp τp Pb τb C decP decB act (regRealize
        (Consumer.errPlacesW (fun x => wordEnd (G x).get) (fun _ => Fac.depth k) k d
          (facPlace act pt) Φ) e))) (fun Φ hΦ => ?_) (ε := ε) (by simpa only [not_not] using hε)
  · simpa only [mul_sum, mul_assoc] using key
  · obtain ⟨h2, h3⟩ := not_or.1 hΦ
    have h2 := not_exists.1 h2
    have h4 : ∀ ξ, P Φ ξ = l := fun ξ => by
      obtain ⟨B, J, hJ1, hJ2, hJ3⟩ := hJ Φ ξ h2
      rw [hJ3]
      exact J.law_eq hτ h2 (fun s r t => by rw [hJ1]; exact hU _)
        (fun e => not_not.1 (not_exists.1 h3 e)) hΨ₀ hn
        (fun s => hid _ _ (hJ1 s) (hJ2 s)) hl1
    funext v
    simp only [h4, ← sum_mul, h1, one_mul]

end Noise

end Joint

end ConstantOverheadProtocol
