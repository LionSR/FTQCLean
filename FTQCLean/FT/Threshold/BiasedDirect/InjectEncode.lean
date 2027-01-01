/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.InjectSlots

/-!
# The encoded circuit with injection

A CSS circuit `D` is encoded as in `FTQCLean.FT.Threshold.BiasedDirect.DirectEncode`, and bare
qubits are taken into the code at a set `J` of locations that are the first waits of their qubits.
At such a location the decoder reads the value of the measured half of the Bell pair from its first
qubit and the decoded subblocks beside the path to it (`BiasedDirect.pathV`), since the first qubit
is measured jointly with the bare qubit. For fixed faults the outcome has the law of the outcome of
`D` with the faults made by the errors of the tests, where the fault at a location of `J` contains
the fault of the bare qubit (`BiasedDirect.lawOf_directInject`). So a bare qubit in the state
`X ^ x Z ^ z |0⟩ ⟨0| Z ^ z X ^ x` gives the fault `X ^ x Z ^ z` at the first wait of its qubit.

## Main definitions

* `BiasedDirect.directInject`: the encoded circuit with injection.
* `BiasedDirect.injBit`, `BiasedDirect.injVal`: the error of the record at one place of an
  injection, and the error of the decoded value.

## Main statements

* `BiasedDirect.outcome_directInject`, `BiasedDirect.lawOf_directInject`: the outcome and its law.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V (injection by teleportation); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Sections 13.4 and 15.5.
-/

open Finset CSSTower

namespace BiasedDirect

open FibonacciScheme

section Inject

variable {Out : Type} (D : Circuit Out) (J : Finset D.L) {j t u : ℕ}

/-! ### The circuit -/

/-- **The records of an injection**: in the X picture those of the parity of the half of the Bell
pair, in the Z picture those of its blocks, with the record of the bare qubit at the first address.
-/
noncomputable def injRec (r : (Addr j × D.L) × CellL t u → Bool) (m : Bool) (l : D.L)
    (a : Addr j) : Bool :=
  bif m then recM r (a, l) (injHalf a) + if a = org then r ((a, l), .mx rawSlot 0) else 0
  else recV r (a, l) (decide (a = org))

/-- **The decoded values** of the tests: at an injection, the value read on the path to the first
qubit. -/
noncomputable def injDec (r : (Addr j × D.L) × CellL t u → Bool) (o : ∀ i : InjPart J, InjO j i)
    (m : Bool) (l : D.L) (s : Bool) : Bool :=
  if l ∈ J ∧ s = false then pathV m fun a => injRec D r m l a + (o (.inl (l, false))).2 false m a
  else decoded D (cellRec D r) (fun i => o (.inl i)) m l s

variable (B : SelectCircuit (Bool × Frame j)) (out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q)
  (M u : ℕ)

/-- **The encoded circuit with injection** at the locations `J`. -/
noncomputable abbrev directInject : SelectCircuit Out :=
  SelectCircuit.compose (injPart (I := J) t B) (injOut out) injOk
    ((cellCirc t u).transversal (Addr j × D.L) fun r o => D.outcome (trackF D (injDec D J r o)) 0)
      (blkSlot (injSlot D J)) M

/-- The locations of the encoded circuit with injection, if `T` are those of the circuit. -/
abbrev DirInjL {T : Type} (J : Finset T) (j M t u : ℕ) (B : SelectCircuit (Bool × Frame j)) :
    Type :=
  (Σ i : InjPart J, Fin (M + 1) × (injPart t B i).L) ⊕ ((Addr j × T) × CellL t u)

instance {T : Type} [DecidableEq T] {J : Finset T} : DecidableEq (DirInjL J j M t u B) :=
  instDecidableEqSum

variable {D J B out M u}

/-- **The locations of the circuit without bare qubits.** -/
def offRaw {T : Type} {J : Finset T} :
    (Σ _ : T × Bool, Fin (M + 1) × B.L) ⊕ ((Addr j × T) × CellL t u) → DirInjL J j M t u B
  | .inl ⟨i, k, b⟩ => .inl ⟨.inl i, k, b⟩
  | .inr x => .inr x

theorem offRaw_injective {T : Type} {J : Finset T} :
    Function.Injective (offRaw (J := J) (B := B) (M := M) (t := t) (u := u)) := by
  rintro (⟨i, k, b⟩ | x) (⟨i', k', b'⟩ | x') h
  · simp only [offRaw, Sum.inl.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (eq_of_heq h2)
    rfl
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Sum.inr.inj h)

open scoped Classical in
/-- **The fault of the bare qubit** that is taken into the code at `l`. -/
noncomputable def rawFault {T : Type} {J : Finset T} (F : DirInjL J j M t u B → Fault) (l : T) :
    Fault :=
  if h : l ∈ J then F (.inl ⟨.inr ⟨l, h⟩, 0, ()⟩) else 0

/-! ### The errors of the injection -/

/-- The error of the record of the bare qubit at its place. -/
noncomputable def rawErr (F : CellL t u → Fault) : Bool :=
  devZ cellPar F rawSlot 0 + (F (.mx rawSlot 0)).2.2 +
    ∑ z, cellPar z rawSlot * pre (ancZ cellPar F z) (univ : Finset Slot).toList rawSlot

/-- **The error of the record at one place of an injection**, for the faults `F` at the place and
the errors `e` of the block of the Bell pair. -/
noncomputable def injBit (F : CellL t u → Fault) (e : LErr (2 * t + 1)) (m : Bool) (a : Addr j) :
    Bool :=
  bif m then slotErr F (fun _ => e) (injHalf a) + if a = org then rawErr F else 0
  else voteX cellPar F (decide (a = org))

/-- **The error of the decoded value of an injection**: that of the bare qubit, of the blocks on the
path and the first qubit, and of the decoded subblocks beside the path. -/
noncomputable def injVal (x : Bool) (n : Noise j) (v : Addr j → Bool) (m : Bool) : Bool :=
  pathTop n + v org + x + sideN m (n + leafN v)

variable {acc : (B.L → Fault) → Bool} {N : (B.L → Fault) → Bool → Bool → Noise j}
  {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
  {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

theorem testBlk_of_wait {Q L : Type} {c : Cell Q L} {q : Q} (h : c.2.1 = .wait q) (b s : Bool) :
    testBlk c b s = [c.2.2 q, half c.1 false false] := by
  obtain ⟨l, op, H⟩ := c
  obtain rfl : op = .wait q := h
  rfl

/-- **The errors of the tests without injection.** -/
noncomputable def dirErr (acc : (B.L → Fault) → Bool)
    (N : (B.L → Fault) → Bool → Bool → Noise j)
    (e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirEncL D j M t u B.L → Fault) :
    Bool → D.L → Bool → Bool :=
  errAt D (fun i => N (partGot (fun _ => acc) F F i)) fun m l s =>
    leafN (cellBit D (fun x => F (Sum.inr x)) (encE D acc e F) m l s)

/-- **The errors of the tests of the encoded circuit with injection.** -/
noncomputable def injErr (acc : (B.L → Fault) → Bool)
    (N : (B.L → Fault) → Bool → Bool → Noise j)
    (e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirInjL J j M t u B → Fault)
    (m : Bool) (l : D.L) (s : Bool) : Bool :=
  if l ∈ J ∧ s = false then
    injVal (pic m (rawFault F l)).1.1 (N (partGot (fun _ => acc) (F ∘ offRaw) (F ∘ offRaw)
      (l, false)) m false) (fun a => injBit (fun x => F (.inr ((a, l), x)))
        (e (partGot (fun _ => acc) (F ∘ offRaw) (F ∘ offRaw) (l, false)) (false, a)) m a) m
  else dirErr acc N e (F ∘ offRaw) m l s

/-- The acceptance of the parts. -/
def injAcc {T : Type} (J : Finset T) (acc : (B.L → Fault) → Bool) :
    ∀ i : InjPart J, ((injPart t B i).L → Fault) → Bool
  | .inl _ => acc
  | .inr _ => fun _ => true

/-- The errors of the blocks of the parts. -/
def injE {T : Type} (J : Finset T) (e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)) :
    ∀ i : InjPart J, ((injPart t B i).L → Fault) → InjY j i → LErr (2 * t + 1)
  | .inl _ => e
  | .inr _ => fun F _ => (false, fun i => if i = 0 then 0 else (F ()).2.1.1)

theorem firstOk_true {M : ℕ} : firstOk (fun _ : Fin (M + 1) => true) = 0 := by
  by_contra h
  exact Bool.false_ne_true ((firstOk_spec (fun _ : Fin (M + 1) => true) ⟨0, rfl⟩).2 0
    (Fin.pos_iff_ne_zero.mpr h)).symm

theorem partGot_raw (F : DirInjL J j M t u B → Fault) {l : D.L} (hl : l ∈ J) :
    partGot (injAcc J acc) F F (.inr ⟨l, hl⟩) () = rawFault F l := by
  rw [rawFault, dite_eq_left hl]
  exact congrArg (fun k => F (.inl ⟨.inr ⟨l, hl⟩, k, ()⟩)) firstOk_true

/-- **The errors of the blocks at the other places** are those without injection. -/
theorem stageE_injSlot (hJ : ∀ l ∈ J, FreshWait D l) (F : DirInjL J j M t u B → Fault) {l : D.L}
    (hl : l ∉ J) (a : Addr j) (b : Slot) :
    stageE (injSlot D J) (injAcc J acc) (injE J e) F ((a, l), b) =
      encE D acc e (F ∘ offRaw) ((a, l), b) := by
  rw [encE, stageE, stageE]
  by_cases h : ∃ p, encSlot D p = ((a, l), b)
  · obtain ⟨⟨i, y⟩, hp⟩ := h
    have h1 : injSlot D J ⟨.inl i, y⟩ = ((a, l), b) := by
      rw [injSlot_of_notMem D, hp]
      rwa [show (homeOf D (i, y.1)).1 = l from (Prod.ext_iff.mp (Prod.ext_iff.mp hp).1).2]
    rw [← hp, (encSlot_injective D).extend_apply, hp, ← h1, (injSlot_injective D hJ).extend_apply]
    rfl
  · have h1 : ¬∃ p, injSlot D J p = ((a, l), b) := fun ⟨p, hp⟩ => by
      obtain ⟨i, y, -, h1⟩ := exists_of_injSlot D hl hp
      exact h ⟨_, h1⟩
    exact (Function.extend_apply' _ _ _ h1).trans (Function.extend_apply' _ _ _ h).symm

/-! ### The records of an injection -/

/-- The blocks of a parity. -/
theorem sum_cellPar_mul (z : Bool) (Y : Slot → Bool) : ∑ b, cellPar z b * Y b =
    Y (true, (0, false)) + bif z then Y (true, (0, true)) + Y (true, (1, true))
      else Y (true, (1, false)) := by
  have h1 : ∀ x : Bool, true * x = x := by decide
  have h2 : ∀ x : Bool, false * x = 0 := by decide
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
  cases z
  · simp [cellPar, h1, h2]
  · simp [cellPar, h1, h2]
    ring

/-- **The records of an injection at one place**: the bit `X` of the block of the Bell pair, with
the bit of the bare qubit at the first address, and the error `BiasedDirect.injBit`. -/
theorem injRec_eq {F : (Addr j × D.L) × CellL t u → Fault}
    {E : (Addr j × D.L) × Slot → LErr (2 * t + 1)} {ω : CellL t u → Bool}
    {rec : (Addr j × D.L) × CellL t u → Bool} {X : Bool → Slot → Bool} {m : Bool} {l : D.L}
    {a : Addr j} (ha : lead a = 0 ∨ lead a = prt m) (h0 : X false (true, (0, false)) = 0)
    (he : a = org → (E ((a, l), rawSlot)).2 0 = 0)
    (hV : ∀ z k, rec ((a, l), .read z k) =
      ∑ b, cellPar z b * X false b + roundX cellPar (fun x => F ((a, l), x)) z k)
    (hQ : ∀ b i, rec ((a, l), .mx b i) = X true b +
      shiftZ cellPar (univ : Finset Slot).toList (fun x => F ((a, l), x)) ω b +
        ((errZ cellPar (fun _ => false) (fun x => F ((a, l), x)) b (E ((a, l), b))).2 i +
          (F ((a, l), .mx b i)).2.2))
    (hM : ∀ b, recM rec (a, l) b = X true b +
      shiftZ cellPar (univ : Finset Slot).toList (fun x => F ((a, l), x)) ω b +
        failZ cellPar (fun _ => false) (fun x => F ((a, l), x)) b (E ((a, l), b))) :
    injRec D rec m l a = X m (injHalf a) + (if a = org then X m rawSlot else 0) +
      injBit (fun x => F ((a, l), x)) (E ((a, l), injHalf a)) m a := by
  have h2 : a = org ↔ lead a = 0 := ⟨fun h => h ▸ lead_org, eq_org_of_lead⟩
  cases m
  · have h3 : recV rec (a, l) (decide (a = org)) =
        ∑ b, cellPar (decide (a = org)) b * X false b +
          voteX cellPar (fun x => F ((a, l), x)) (decide (a = org)) := by
      rw [recV, voteX, ← BiasedRep.maj_const_add]
      exact congrArg (BitTower.maj u) (funext fun k => hV _ k)
    change recV rec (a, l) (decide (a = org)) = _ + voteX cellPar _ (decide (a = org))
    rw [h3]
    refine congrArg (· + _) ?_
    rcases ha with ha | ha
    · have h4 : injHalf a = (true, (1, true)) := ite_eq_left ha
      rw [h4, ite_eq_left (h2.mpr ha), decide_eq_true (h2.mpr ha), sum_cellPar_mul, h0, zero_add]
      exact add_comm _ _
    · have h5 : lead a ≠ 0 := ha ▸ prt_ne_zero _
      have h4 : injHalf a = (true, (1, false)) := by
        rw [injHalf, ha]
        rfl
      rw [h4, ite_eq_right fun h => h5 (h2.mp h), decide_eq_false fun h => h5 (h2.mp h),
        sum_cellPar_mul, h0, zero_add, add_zero]
      rfl
  · change recM rec (a, l) (injHalf a) + (if a = org then rec ((a, l), .mx rawSlot 0) else 0) =
      _ + _ + (slotErr _ _ (injHalf a) + if a = org then rawErr _ else 0)
    rw [hM, slotErr]
    rcases ha with ha | ha
    · have h4 : injHalf a = (true, (1, true)) := ite_eq_left ha
      have h5 : ∀ z, cellPar z (true, (1, true)) = cellPar z rawSlot := by decide
      have h6 : (errZ cellPar (fun _ => false) (fun x => F ((a, l), x)) rawSlot
          (E ((a, l), rawSlot))).2 0 = devZ cellPar (fun x => F ((a, l), x)) rawSlot 0 := by
        rw [errZ]
        simp [he (h2.mpr ha)]
      rw [h4, ite_eq_left (h2.mpr ha), ite_eq_left (h2.mpr ha), ite_eq_left (h2.mpr ha), hQ, h6,
        rawErr]
      simp only [shiftZ, mul_add, sum_add_distrib, h5]
      grind
    · have h5 : lead a ≠ 0 := ha ▸ prt_ne_zero _
      have h4 : injHalf a = (false, (1, false)) := by
        rw [injHalf, ha]
        rfl
      have h6 : ∀ z, cellPar z (false, (1, false)) = (0 : Bool) := by decide
      have h7 : ¬a = org := fun h => h5 (h2.mp h)
      rw [h4, ite_eq_right h7, ite_eq_right h7, ite_eq_right h7]
      simp only [shiftZ, h6, zero_mul, sum_const_zero, add_zero]

/-! ### The outcome -/

/-- The values of the blocks of the parts. -/
noncomputable def injW (J : Finset D.L) (F : DirInjL J j M t u B → Fault)
    (w : D.L × Bool → Bool → Bool × Addr j → Bool) :
    ∀ i : InjPart J, Bool → InjY j i → Bool
  | .inl i => w i
  | .inr l => fun m _ => (pic m (rawFault F l)).1.1

/-- **The outcome of the encoded circuit with injection**: that of `D` with the errors of the tests
as faults and the values of the Bell pairs as tape. -/
theorem outcome_directInject (hJ : ∀ l ∈ J, FreshWait D l) (hB : IsRepBell B out acc N cb e)
    (F : DirInjL J j M t u B → Fault) (ω : DirInjL J j M t u B → Bool) :
    (directInject D J B out M u).outcome F ω = D.outcome (trackF D (injErr acc N e F))
      (tapeAt D (blkVal D cb acc (F ∘ offRaw) (ω ∘ offRaw))) := by
  set F₀ := F ∘ offRaw with hF₀
  set ω₀ := ω ∘ offRaw with hω₀
  choose w hw hc using fun i => hB.bits (partGot (fun _ => acc) F₀ F₀ i)
    (partGot (fun _ => acc) F₀ ω₀ i)
  obtain ⟨X, rec, hX, hX0, hQ, hout, hV, hM, -⟩ := stage_bits (S := injPart (I := J) t B)
    (out := injOut out) (ok := injOk) (M := M)
    (rd := fun r o => D.outcome (trackF D (injDec D J r o)) 0)
    (r := 2 * u + 1) (P := cellPar) (fr := fun _ => false) (mxd := fun _ => true)
    (bs := injSlot D J) (nodup_toList (univ : Finset Slot)) (fun _ => mem_toList.mpr (mem_univ _))
    (injSlot_injective D hJ) (fun _ => rfl) (fun i => by
      rcases i with i | i
      · exact hB.ne_nil
      · exact List.cons_ne_nil _ _) (injAcc J acc) (fun i => by
      rcases i with i | i
      · exact hB.accept
      · exact fun _ _ => rfl)
    (injE J e) F ω (w := injW J F w) (fun i => by
      rcases i with i | ⟨l, hl⟩
      · exact hw i
      · have h1 := partBits_raw (n := 2 * t + 1) (partGot (injAcc J acc) F F (.inr ⟨l, hl⟩))
          (partGot (injAcc J acc) F ω (.inr ⟨l, hl⟩))
        have h2 := fun m => congrArg (fun f => (pic m f).1.1) (partGot_raw (acc := acc) F hl)
        exact ⟨fun y => (h1.1 y).trans (h2 false),
          fun y i => (h1.2 y i).trans (congrArg (· + _) (h2 true))⟩)
  rw [hout, ← outcome_track D (fun _ _ _ => rfl) (fun _ _ => rfl)]
  refine congrArg (fun d => D.outcome (trackF D d) 0) (funext fun m => funext fun l =>
    funext fun s => ?_)
  rw [injDec, injErr]
  by_cases hl : l ∈ J ∧ s = false
  · rw [ite_eq_left hl, ite_eq_left hl]
    obtain ⟨hl, rfl⟩ := hl
    have hs : ∀ a : Addr j, injSlot D J ⟨.inl (l, false), (false, a)⟩ = ((a, l), injHalf a) :=
      fun a => ite_eq_left ⟨hl, rfl, rfl⟩
    have hr : injSlot D J (j := j) ⟨.inr ⟨l, hl⟩, ()⟩ = ((org, l), rawSlot) := rfl
    have hE : ∀ a, stageE (injSlot D J) (injAcc J acc) (injE J e) F ((a, l), injHalf a) =
        e (partGot (fun _ => acc) F₀ F₀ (l, false)) (false, a) := fun a => by
      rw [← hs, stageE, (injSlot_injective D hJ).extend_apply]
      rfl
    have h1 : ∀ a, lead a = 0 ∨ lead a = prt m → injRec D rec m l a =
        w (l, false) m (false, a) + (if a = org then (pic m (rawFault F l)).1.1 else 0) +
          injBit (fun x => F (.inr ((a, l), x)))
            (e (partGot (fun _ => acc) F₀ F₀ (l, false)) (false, a)) m a := fun a ha => by
      rw [injRec_eq (D := D) (F := fun x => F (.inr x))
        (E := stageE (injSlot D J) (injAcc J acc) (injE J e) F) (ω := fun x => ω (.inr ((a, l), x)))
        (X := fun m b => X m ((a, l), b)) ha (hX0 false _ (injSlot_ne D hJ hl a) rfl)
        (fun h => by
          rw [h, ← hr, stageE, (injSlot_injective D hJ).extend_apply]
          rfl) (hV (a, l)) (fun b i => hQ (a, l) b i rfl) fun b => hM (a, l) b rfl, hE]
      refine congrArg₂ (fun x y => x + y + _) ?_ ?_
      · rw [← hs]
        exact hX m (.inl (l, false)) (false, a)
      · split_ifs with h
        · rw [h, ← hr]
          exact hX m (.inr ⟨l, hl⟩) ()
        · rfl
    set v : Addr j → Bool := fun a => injBit (fun x => F (.inr ((a, l), x)))
      (e (partGot (fun _ => acc) F₀ F₀ (l, false)) (false, a)) m a with hv
    have h2 := pathV_of_carries ((hc (l, false) m false).add (Carries.leaf fun a =>
      v a + if a = org then (pic m (rawFault F l)).1.1 else 0))
    have h3 : valAt D (blkVal D cb acc F₀ ω₀) m l false =
        cb (partGot (fun _ => acc) F₀ F₀ (l, false))
          (partGot (fun _ => acc) F₀ ω₀ (l, false)) m := by
      obtain ⟨q, hq, hH⟩ := hJ l hl
      rw [valAt, testVal, testBlk_of_wait hq, hq, hH, cellAt_fst]
      exact (zero_add (_ + (0 : Bool))).trans (add_zero _)
    refine (pathV_congr m fun a ha => ?_).trans (h2.trans ?_)
    · rw [h1 a ha]
      exact (by decide : ∀ x y z f : Bool, x + y + z + f = x + f + (z + y)) _ _ _ _
    · rw [h3, injVal, pathTop_add, pathTop_leafN, ite_eq_left rfl,
        sideN_congr m _ (v' := v) fun a ha => ?_]
      · ring
      · have h4 : ¬a = org := fun h => prt_ne_zero m (ha.symm.trans (h ▸ lead_org))
        rw [ite_eq_right h4, add_zero]
  · rw [ite_eq_right hl, ite_eq_right hl]
    refine decoded_eq D (X := fun m x => Sum.elim (fun _ => 0)
      (fun v => X m (injSlot D J ⟨.inl v.1, (v.2, x.1)⟩)) x.2)
      (N := fun i => N (partGot (fun _ => acc) F₀ F₀ i))
      (c := fun m i => cb (partGot (fun _ => acc) F₀ F₀ i) (partGot (fun _ => acc) F₀ ω₀ i) m)
      (fun _ _ _ => rfl) (fun m i h => (hc i m h).congr (fun a => ?_) rfl rfl)
        fun ha => (Carries.leaf
          (cellBit D (fun x => F₀ (Sum.inr x)) (encE D acc e F₀) m l s)).congr (fun a => ?_) rfl rfl
    · exact congrArg (· + _) (hX m (.inl i) (h, a))
    have hl' : l ∉ J := fun h => by
      obtain ⟨q, hq, -⟩ := hJ l h
      cases s
      · exact hl ⟨h, rfl⟩
      · rw [hq] at ha
        exact Bool.false_ne_true ha
    -- the values of the blocks at the places of `l`
    set Y : D.L × Slot → Bool := Function.extend (homeOf D)
      (fun v => X m (injSlot D J ⟨.inl v.1, (v.2, a)⟩)) 0 with hY
    have hY1 : ∀ b, Y (l, b) = X m ((a, l), b) := fun b => by
      by_cases h : ∃ v, homeOf D v = (l, b)
      · obtain ⟨v, hv⟩ := h
        have h1 := Prod.ext_iff.mp hv
        rw [← hv, hY, (homeOf_injective D).extend_apply, injSlot_of_notMem D (by rwa [h1.1])]
        exact congrArg (X m) (Prod.ext (Prod.ext rfl h1.1) h1.2)
      · rw [hY, Function.extend_apply' _ _ _ h]
        refine (hX0 m _ ?_ rfl).symm
        rintro ⟨p, hp⟩
        obtain ⟨i, y, -, h1⟩ := exists_of_injSlot D hl' hp
        have h2 := Prod.ext_iff.mp h1
        exact h ⟨(i, y.1), Prod.ext (Prod.ext_iff.mp h2.1).2 h2.2⟩
    have hs : ((testBlk (cellAt D l) (D.basis l ^^ m) s).map fun v => Sum.elim (fun _ => 0)
        (fun v => X m (injSlot D J ⟨.inl v.1, (v.2, a)⟩)) v).sum =
          ((testPos (cellAt D l).2.1 (D.basis l ^^ m) s).map fun p =>
            X m ((a, l), slotOf (cellAt D l).2.1 (D.basis l) p)).sum := by
      rw [testBlk_eq_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [← hY1, slot_of_mem_testPos D (X := Y) (fun x hx => Function.extend_apply' _ _ _ hx) hp]
      change Sum.elim _ _ _ = Sum.elim _ _ _
      refine congrFun (congrArg _ (funext fun v => ?_)) _
      rw [hY, (homeOf_injective D).extend_apply]
    refine (congrArg (_ + ·) hs).trans (cellRec_add D (F := fun x => F₀ (.inr x))
      (E := encE D acc e F₀) (X := fun m b => X m ((a, l), b)) (ω := fun x => ω (.inr ((a, l), x)))
      ha (fun b hb => hX0 false _ ?_ rfl) (hV (a, l)) fun b => ?_)
    · rintro ⟨p, hp⟩
      obtain ⟨i, y, -, h1⟩ := exists_of_injSlot D hl' hp
      have h2 := Prod.ext_iff.mp h1
      exact slotOf_ne_of_homeOf D (v := (i, y.1)) (Prod.ext (Prod.ext_iff.mp h2.1).2 h2.2) hb
    · rw [← stageE_injSlot hJ F hl']
      exact hM (a, l) b rfl

/-- **The law of the outcome of the encoded circuit with injection** for fixed faults is the law of
the outcome of `D` with the faults made by the errors of the tests. -/
theorem lawOf_directInject [DecidableEq Out] (hJ : ∀ l ∈ J, FreshWait D l)
    (hB : IsRepBell B out acc N cb e) (F : DirInjL J j M t u B → Fault) :
    lawOf ((directInject D J B out M u).outcome F) =
      lawOf (D.outcome (trackF D (injErr acc N e F))) := by
  let π : (DirInjL J j M t u B → Bool) →+ (DirEncL D j M t u B.L → Bool) :=
    { toFun := fun ω => ω ∘ offRaw, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 := lawOf_comp_add π (offRaw_injective.surjective_comp_right) 0 fun ω =>
    D.outcome (trackF D (injErr acc N e F)) (tapeAt D (blkVal D cb acc (F ∘ offRaw) ω))
  simp only [add_zero] at h1
  exact (congrArg lawOf (funext (outcome_directInject hJ hB F))).trans
    (h1.trans (lawOf_track D hB.flip (F ∘ offRaw) _))

end Inject

end BiasedDirect
