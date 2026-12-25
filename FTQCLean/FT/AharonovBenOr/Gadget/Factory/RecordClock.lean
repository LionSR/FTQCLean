/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SelectionClock

/-!
# Waits of retained records

Records held during the private arithmetic, the allocation of the private banks and the coupling.
-/

open Matrix

section

open scoped Kronecker

/-!
## Coupling idles on the retained record wires

After the preliminary compiler, the fourth word and the nonflag bank
sites are held by the coupling. The flags themselves remain active
ports. The coupling held operator reindexes to the same physical dit
on the inverse side and then propagates to the terminal record.
-/

namespace FTQCLean.AharonovBenOr.FactoryCouplingRecordClock

open PreparedFactory
open PrivateRejectionFlags (SpareBank CompilerSite flagSite flags splitFlags)
open PairedReplacement (packProbe Probe)
open FactoryFrontierClock (CouplingTick)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Site" => CompilerSite I p
local notation "Nonflag" => {i : Site // i ≠ flagSite p}
local notation "S" => Spectators R I p
local notation "Held" => PrivateRejectionFlags.Spectator S I p
local notation "TR" => TailReference R I p
local notation "Bank" => PreBank I p

local instance : DecidableEq S := inferInstance
local instance : DecidableEq Bank := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype TR := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Live TR I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TR I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- The actual untouched coupling sites. A preliminary flag is
excluded by its native site name, rather than by its current value. -/
inductive Wire (I : Type) [Fintype I] where
  | fourth (i : I)
  | nonflag (lane : I) (site : {s : CompilerSite I p // s ≠ flagSite p})

/-- The exact same site in the downstream record basis. -/
def Wire.record : Wire p I → FactoryInverseClock.RecordWire p I
  | .fourth i => .fourth i
  | .nonflag j s => .preliminary j s.val

private noncomputable def held (s : Wire p I) (K : DitOp) : Matrix Held Held ℂ :=
  match s with
  | .fourth i =>
    ((1 : Matrix S S ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => ZMod p) i K) ⊗ₖ
      (1 : Matrix (SpareBank I p) (SpareBank I p) ℂ)
  | .nonflag j s =>
    (1 : Matrix (S × W) (S × W) ℂ) ⊗ₖ AddressedLaneClock.onLane p j
      (ManyBody.placeAt (X := fun _ : Nonflag => ZMod p) s K)

private theorem one_pair {A B : Type} [DecidableEq A] [DecidableEq B] (a a' : A) (b b' : B) :
    (1 : Matrix (A × B) (A × B) ℂ) (a, b) (a', b') =
      (1 : Matrix A A ℂ) a a' * (1 : Matrix B B ℂ) b b' := by
  rw [← Matrix.one_kronecker_one, Matrix.kronecker_apply]

omit [Fintype R] [DecidableEq R] in
private theorem bank_identity (x y : Bank) :
    (1 : Matrix Bank Bank ℂ) x y =
      (1 : Matrix (SpareBank I p) (SpareBank I p) ℂ) (splitFlags p x).1 (splitFlags p y).1 *
        (1 : Matrix W W ℂ) (flags p x) (flags p y) := by
  rw [← one_pair]
  simp only [Matrix.one_apply]
  exact if_congr (splitFlags p).apply_eq_iff_eq.symm rfl rfl

omit [Fintype R] [DecidableEq R] in
private theorem nonflag_op (j : I) (s : Nonflag) (K : DitOp) (x y : Bank) :
    AddressedLaneClock.onLane p j (ManyBody.placeAt (X := fun _ : Site => ZMod p) s.val K) x y =
      AddressedLaneClock.onLane p j (ManyBody.placeAt (X := fun _ : Nonflag => ZMod p) s K)
        (splitFlags p x).1 (splitFlags p y).1 * (1 : Matrix W W ℂ) (flags p x) (flags p y) := by
  simp only [AddressedLaneClock.onLane, Matrix.piKronecker_apply]
  rw [← Matrix.piKronecker_one (ν := I), Matrix.piKronecker_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let u := (splitFlags p x).1 i
  let v := (splitFlags p y).1 i
  let F := flags p x i = flags p y i
  let H := ∀ k : Nonflag, k ≠ s → u k = v k
  have hf : (∀ k : Site, k ≠ s.val → x i k = y i k) ↔ H ∧ F := by
    constructor
    · intro h
      exact ⟨fun k hk => h k.val (fun eq => hk (Subtype.ext eq)), h _ (Ne.symm s.property)⟩
    · rintro ⟨h, hf⟩ k hk
      by_cases hs : k = flagSite p
      · simpa only [F, flags, hs] using hf
      · exact h ⟨k, hs⟩ (fun eq => hk (congrArg Subtype.val eq))
  by_cases hi : i = j
  · rw [ite_eq_left hi, ite_eq_left hi]
    simp only [ManyBody.placeAt_apply, Matrix.one_apply, hf]
    change (if H ∧ F then K (u s) (v s) else 0) =
      (if H then K (u s) (v s) else 0) * (if F then 1 else 0)
    by_cases hH : H <;> by_cases hF : F <;> simp [hH, hF]
  · rw [ite_eq_right hi, ite_eq_right hi]
    simp only [Matrix.one_apply]
    change (if x i = y i then (1 : ℂ) else 0) =
      (if u = v then 1 else 0) * (if F then 1 else 0)
    have he : x i = y i ↔ u = v ∧ F := by
      constructor
      · intro he
        exact ⟨funext fun k => congrFun he k.val, congrFun he _⟩
      · rintro ⟨he, hF⟩
        funext k
        by_cases hk : k = flagSite p
        · simpa only [F, flags, hk] using hF
        · exact congrFun he ⟨k, hk⟩
    simp only [he]
    by_cases hu : u = v <;> by_cases hF : F <;> simp [hu, hF]

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] [Fact p.Prime] in
private theorem pack_eq (b c b' c' : W) :
    packProbe p b c = packProbe p b' c' ↔ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (false, i), funext fun i => congrFun h (true, i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype R] in
private theorem record_reindex (s : Wire p I) (K : DitOp) :
    couplingHeld (R := R) p (held p s K) =
      FactoryInverseClock.restOp p (FactoryInverseClock.refOnRest p ((s.record p).op p K)) := by
  ext ⟨⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, c⟩, d⟩, bank⟩
    ⟨⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, c'⟩, d'⟩, bank'⟩
  let A := (1 : Matrix ((W × W) × W) ((W × W) × W) ℂ)
    ((flags p bank, a), c) ((flags p bank', a'), c')
  let P := (1 : Matrix (W × Probe I p) (W × Probe I p) ℂ)
    (e, packProbe p b c) (e', packProbe p b' c')
  have hP : P = (1 : Matrix W W ℂ) e e' *
      ((1 : Matrix W W ℂ) b b' * (1 : Matrix W W ℂ) c c') := by
    change (1 : Matrix (W × Probe I p) (W × Probe I p) ℂ)
      (e, packProbe p b c) (e', packProbe p b' c') = _
    rw [one_pair]
    congr 1
    simp only [Matrix.one_apply, pack_eq]
    by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [hb, hc]
  cases s with
  | fourth i =>
    let M := ManyBody.placeAt (X := fun _ : I => ZMod p) i K d d'
    change A * (((1 : Matrix S S ℂ) ((r, b), e) ((r', b'), e') * M) *
      (1 : Matrix (SpareBank I p) (SpareBank I p) ℂ)
        (splitFlags p bank).1 (splitFlags p bank').1) =
      (1 : Matrix W W ℂ) a a' *
        (P * (((1 : Matrix R R ℂ) r r' * M) * (1 : Matrix Bank Bank ℂ) bank bank'))
    rw [hP, bank_identity]
    simp only [A, one_pair]
    ring
  | nonflag j s =>
    let U := AddressedLaneClock.onLane p j (ManyBody.placeAt (X := fun _ : Nonflag => ZMod p) s K)
      (splitFlags p bank).1 (splitFlags p bank').1
    let V := AddressedLaneClock.onLane p j (ManyBody.placeAt (X := fun _ : Site => ZMod p) s.val K)
      bank bank'
    change A * ((1 : Matrix (S × W) (S × W) ℂ) (((r, b), e), d) (((r', b'), e'), d') * U) =
      (1 : Matrix W W ℂ) a a' * (P * ((1 : Matrix (R × W) (R × W) ℂ) (r, d) (r', d') * V))
    rw [hP, show V = U * (1 : Matrix W W ℂ) (flags p bank) (flags p bank') from
      nonflag_op p j s K bank bank']
    simp only [A, one_pair]
    ring

/-- A fourth-word dit operator in the head basis, before the preliminary bank. -/
noncomputable def fourthHeadOp (i : I) (K : DitOp) : Matrix (Head R I p) (Head R I p) ℂ :=
  (1 : Matrix ((S × W) × W) ((S × W) × W) ℂ) ⊗ₖ
    ManyBody.placeAt (X := fun _ : I => ZMod p) i K

omit [Fintype R] in
private theorem fourth_reindex (i : I) (K : DitOp) :
    fourthHeadOp (R := R) p i K ⊗ₖ (1 : Matrix Bank Bank ℂ) =
      couplingHeld (R := R) p (held p (.fourth i) K) := by
  ext ⟨⟨⟨⟨r, a⟩, c⟩, d⟩, bank⟩ ⟨⟨⟨⟨r', a'⟩, c'⟩, d'⟩, bank'⟩
  let M := ManyBody.placeAt (X := fun _ : I => ZMod p) i K d d'
  change ((1 : Matrix ((S × W) × W) ((S × W) × W) ℂ) ((r, a), c) ((r', a'), c') * M) *
    (1 : Matrix Bank Bank ℂ) bank bank' =
      (1 : Matrix ((W × W) × W) ((W × W) × W) ℂ)
        ((flags p bank, a), c) ((flags p bank', a'), c') *
        (((1 : Matrix S S ℂ) r r' * M) * (1 : Matrix (SpareBank I p) (SpareBank I p) ℂ)
          (splitFlags p bank).1 (splitFlags p bank').1)
  rw [bank_identity]
  simp only [one_pair]
  ring

private theorem afterCoupling_terminal (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (s : Wire p I) (K : DitOp) (f : W) :
    afterTail p α h₀ d f (undoFirst p (polynomialFourierWeights p α ha h₀) *
      (couplingHeld (R := R) p (held p s K) * FactoryInverseClock.inverseInput p α ha h₀ e)) =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p ((s.record p).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [record_reindex, ← FactoryInverseClock.recordBranch_terminal p α ha h₀ e ⟨0, by omega⟩
    ((s.record p).op p K), FactoryInverseClock.recordBranch, FactoryInverseClock.heldWait_pull,
    Matrix.mul_assoc]

/-- The native coherent coupling leaves the fourth word alone.
The same dit operator entering that coupling reaches the retained record. -/
theorem fourth_beforeCoupling_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (i : I) (K : DitOp) (f : W) :
    afterTail p α h₀ d f (undoFirst p (polynomialFourierWeights p α ha h₀) *
      (PrivateRejectionFlags.nativeControl p S 1 *
        ((fourthHeadOp (R := R) p i K ⊗ₖ (1 : Matrix Bank Bank ℂ)) *
          (PrivateRejectionFlags.prepare p (PrivateRejectionFlags.LiveData S I p)
            (zeroLabelCode α h₀ d : Set W) * nativeHead p R α ha h₀ e 0)))) =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p
        ((FactoryInverseClock.RecordWire.fourth i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [fourth_reindex, ← couplingOp_ideal, ← Matrix.mul_assoc
      (couplingOp (R := R) p (FlaggedCoupling.circuit p 1).op),
    (couplingHeld_commute p _ _).eq,
    Matrix.mul_assoc (couplingHeld (R := R) p (held p (.fourth i) K)),
    couplingOp_ideal, ← Matrix.mul_assoc (PrivateRejectionFlags.nativeControl p S 1)]
  exact afterCoupling_terminal p α ha h₀ e (.fourth i) K f

/-- Exact physical branch with one record-wire idle during coupling. -/
noncomputable def branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) (s : Wire p I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (undoFirst p (polynomialFourierWeights p α ha h₀) *
    ((t.part p false * couplingHeld p (held p s K) * t.part p true) *
      (PrivateRejectionFlags.prepare p (PrivateRejectionFlags.LiveData S I p)
        (zeroLabelCode α h₀ d : Set W) * nativeHead p R α ha h₀ e 0)))

/-- The identical terminal operator on each unnormalized report.
The preliminary flag controls have already run on their original
values; the late disturbance changes only the named record wire. -/
theorem branch_terminal (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) (s : Wire p I) (K : DitOp) (f : W) :
    branch (R := R) p α ha h₀ e t s K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p ((s.record p).op (R := R) p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  have h : Commute (t.part (R := R) p false) (couplingHeld (R := R) p (held p s K)) := by
    unfold CouplingTick.part
    exact couplingHeld_commute p _ _
  unfold branch
  rw [h.eq, Matrix.mul_assoc (couplingHeld (R := R) p (held p s K)), t.compose]
  simpa only [FactoryInverseClock.inverseInput, PrivateRejectionFlags.prepareAndControl,
    Matrix.mul_assoc] using afterCoupling_terminal (R := R) p α ha h₀ e s K f

/-- The new lifetime cases in the native schedule. Location indices
identify a real active occurrence, and the wire constructors encode
allocation, disjointness and block ordering where they matter. -/
inductive Idle (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) where
  | preparation (slot : FactoryResourceClock.Slot p e
      (ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)))
  | coupling (tick : CouplingTick (I := I) p) (wire : Wire p I)

/-- Exact fixed-report branch of a declared resource or record wait. -/
noncomputable def Idle.branch {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} (z : Idle p α ha h₀ e) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .preparation slot => slot.branch p α ha h₀ e K f
  | .coupling t s => FactoryCouplingRecordClock.branch p α ha h₀ e t s K f

/-- Each declared wait has one exact representative for all final
reports, either an original physical fault location or the same dit
in the terminal record. -/
theorem Idle.resolve [Nonempty I] {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} (hd : 1 ≤ d) (z : Idle p α ha h₀ e) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e ⊕ Wire p I, ∀ f : W,
      z.branch (R := R) p K f =
        match r with
        | .inl loc => loc.branch p f
        | .inr s => ElementaryReplacement.refOutOp (R := TR) (I := I) p
            ((s.record p).op (R := R) p K) * nativeFactoryBranch p R α ha h₀ e 0 f := by
  cases z with
  | preparation slot =>
    obtain ⟨r, hr⟩ := slot.resolve (R := R) p α ha h₀ e hd K
    exact ⟨.inl r, hr⟩
  | coupling t s =>
    exact ⟨.inr s, fun f => branch_terminal p α ha h₀ e t s K f⟩

end FTQCLean.AharonovBenOr.FactoryCouplingRecordClock

/-!
## Held records through preliminary and final arithmetic

The fourth word stays live after the preliminary copy gates. The
preliminary flags still act as coherent controls. After that coupling
the entire preliminary bank and fourth word are carried unchanged
through the final copy and arithmetic programs.
-/

namespace FTQCLean.AharonovBenOr.FactoryHeldRecordClock

open PreparedFactory
open FactoryPreliminaryChronology (finish)
open FactoryTailChronology (HoldCut waitingBranch compilerDataColumns)
open PairedReplacement (Input Live Probe)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "HeadBasis" => Head R I p
local notation "WithBank" => WithPreBank R I p
local notation "Bank" => PreBank I p
local notation "TR" => TailReference R I p
local notation "Held" => PrivateRejectionFlags.LiveData (Spectators R I p) I p
local notation "TLive" => Live TR I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq HeadBasis := inferInstance
local instance : DecidableEq Bank := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq TR := inferInstance
local instance : DecidableEq TLive := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : Fintype HeadBasis := inferInstance
local instance : Fintype (HeadBasis × PrivateRejectionFlags.Raw I p) := inferInstance
local instance : Fintype WithBank := inferInstance
local instance : Fintype Bank := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

private noncomputable def compilerWaitColumns {A S B : Type}
    [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    (pre post : Matrix B B ℂ) (E : Matrix S S ℂ) (alloc : Matrix (S × B) A ℂ) :
    Matrix (S × B) A ℂ :=
  ((1 : Matrix S S ℂ) ⊗ₖ post) * (E ⊗ₖ (1 : Matrix B B ℂ)) *
    (((1 : Matrix S S ℂ) ⊗ₖ pre) * alloc)

private theorem compilerWaitColumns_transport {A S B : Type}
    [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    (pre post : Matrix B B ℂ) (E : Matrix S S ℂ) (alloc : Matrix (S × B) A ℂ) :
    compilerWaitColumns pre post E alloc = (E ⊗ₖ (1 : Matrix B B ℂ)) *
      (((1 : Matrix S S ℂ) ⊗ₖ (post * pre)) * alloc) := by
  simp only [compilerWaitColumns, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Split the preliminary compiler at an actual arithmetic tick after
raw copies and compiler workspace have been allocated. -/
noncomputable def preliminaryColumns (C : Set W)
    (t : FactoryLaneClock.Tick (I := I) p (PrivateRejectionFlags.laneSchedule p C))
    (E : Matrix HeadBasis HeadBasis ℂ) : Matrix WithBank HeadBasis ℂ :=
  let gates := PrivateRejectionFlags.laneSchedule p C
  compilerWaitColumns (FactoryLaneClock.run p (t.before p gates))
    (FactoryLaneClock.run p (t.after p gates)) E
    (Matrix.basisInclusion (PrivateRejectionFlags.allocateBank p) *
      PrivateRejectionFlags.copyColumns p Held)

/-- The arithmetic can commute with any operation on the held head
factor. The raw values supplied to the compiler are the actual copied
values and do not get regenerated after the held fault. -/
theorem preliminaryColumns_transport (C : Set W)
    (t : FactoryLaneClock.Tick (I := I) p (PrivateRejectionFlags.laneSchedule p C))
    (E : Matrix HeadBasis HeadBasis ℂ) :
    preliminaryColumns p C t E = (E ⊗ₖ (1 : Matrix Bank Bank ℂ)) *
      PrivateRejectionFlags.prepare p Held C := by
  rw [preliminaryColumns, compilerWaitColumns_transport, t.ideal]
  simp only [PrivateRejectionFlags.prepare, Matrix.mul_assoc]
  rfl

/-- A fourth-word idle after a preliminary arithmetic gate, followed
by the actual coherent coupling and paired instrument. -/
noncomputable def preliminaryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryLaneClock.Tick (I := I) p
      (PrivateRejectionFlags.laneSchedule p (zeroLabelCode α h₀ d : Set W)))
    (i : I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  finish p α ha h₀ e (preliminaryColumns p _ t (FactoryCouplingRecordClock.fourthHeadOp p i K)) f

/-- Moving the held fault to the terminal fourth word leaves the exact
coupling controls and the paired report unchanged as operators. -/
theorem preliminaryBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryLaneClock.Tick (I := I) p
      (PrivateRejectionFlags.laneSchedule p (zeroLabelCode α h₀ d : Set W)))
    (i : I) (K : DitOp) (f : W) :
    preliminaryBranch (R := R) p α ha h₀ e t i K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p
        ((FactoryInverseClock.RecordWire.fourth i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [preliminaryBranch, preliminaryColumns_transport, finish,
    Matrix.mul_assoc
      (FactoryCouplingRecordClock.fourthHeadOp p i K ⊗ₖ (1 : Matrix Bank Bank ℂ))]
  exact FactoryCouplingRecordClock.fourth_beforeCoupling_terminal p α ha h₀ e i K f

/-- During preliminary workspace allocation the fourth word is
already copied. Its wait leaves the populated raw lanes in place. -/
noncomputable def preliminaryAllocationBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)
    (i : I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  finish p α ha h₀ e
    (FactoryWorkspaceClock.heldPreliminary p (zeroLabelCode α h₀ d) t
      (FactoryCouplingRecordClock.fourthHeadOp p i K)) f

theorem preliminaryAllocationBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)
    (i : I) (K : DitOp) (f : W) :
    preliminaryAllocationBranch (R := R) p α ha h₀ e t i K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p
        ((FactoryInverseClock.RecordWire.fourth i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [preliminaryAllocationBranch, FactoryWorkspaceClock.heldPreliminary_push, finish,
    Matrix.mul_assoc
      (FactoryCouplingRecordClock.fourthHeadOp p i K ⊗ₖ (1 : Matrix Bank Bank ℂ))]
  exact FactoryCouplingRecordClock.fourth_beforeCoupling_terminal p α ha h₀ e i K f

private noncomputable def tailLiveOp (E : Matrix TR TR ℂ) : Matrix TLive TLive ℂ :=
  (E ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix W W ℂ)

omit [Fintype R] [DecidableEq I] [DecidableEq R] in
private theorem tailLiveOp_eq (E : Matrix TR TR ℂ) :
    tailLiveOp p E ⊗ₖ (1 : Matrix (Probe I p) (Probe I p) ℂ) =
      ElementaryReplacement.refInOp (I := I) p E := by
  classical
  ext ⟨⟨⟨r, a⟩, b⟩, w⟩ ⟨⟨⟨r', a'⟩, b'⟩, w'⟩
  simp only [tailLiveOp, ElementaryReplacement.refInOp, Matrix.submatrix_apply,
    Matrix.kronecker_apply, ElementaryReplacement.refInput, Equiv.coe_fn_mk, Matrix.one_apply,
    Prod.mk.injEq, true_and]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hw : w = w' <;>
    simp [ha, hb, hw]

/-- A held record can wait after any final native copy SUM, or after an
actual paired compiler arithmetic gate. -/
inductive FinalTick (C D : Set W)
  | copy (tick : Fin (PairedReplacement.visits I).length)
  | compiler (tick : FactoryCompilerClock.Tick p C D)

/-- The full final instrument at a physical held cut. The operator
acts on the indicated retained factor independently of live data,
probe, paired compiler state, and final report. -/
noncomputable def FinalTick.branch {C D : Set W} (t : FinalTick p C D)
    (E : Matrix TR TR ℂ) (f : W) : Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  match t with
  | .copy n => waitingBranch p C D (.raw ⟨n.val + 1, by omega⟩) (tailLiveOp p E) f
  | .compiler t => FinalFactoryFault.projectReport p f *
      (FinalFactoryFault.workOp p
        (AddressedFaultSupport.eval (ElementarySwap.addressedSteps p
          (ElementaryReplacement.coordinates I))) * compilerDataColumns p C D t (tailLiveOp p E))

private theorem waitingBranch_transport (C D : Set W) (c : HoldCut (I := I))
    (E : Matrix TR TR ℂ) (f : W) :
    waitingBranch p C D c (tailLiveOp p E) f =
      ElementaryReplacement.refOutOp (I := I) p E *
        ElementaryReplacement.replacementBranch p TR C D f := by
  rw [FactoryTailChronology.waitingBranch_at_input, tailLiveOp_eq,
    ElementaryReplacement.replacementBranch_ref_transport]

/-- The same record operation can be moved to the output of the final
instrument for every fixed report and any joint input matrix. -/
theorem FinalTick.branch_transport {C D : Set W} (t : FinalTick p C D)
    (E : Matrix TR TR ℂ) (f : W) :
    t.branch p E f = ElementaryReplacement.refOutOp (I := I) p E *
      ElementaryReplacement.replacementBranch p TR C D f := by
  cases t with
  | copy n => exact waitingBranch_transport p C D (.raw ⟨n.val + 1, by omega⟩) E f
  | compiler t =>
    rw [FinalTick.branch, FactoryTailChronology.compilerDataColumns_eq]
    exact waitingBranch_transport p C D .workspace E f

/-- Fourth-word and preliminary-bank sites survive either partial
paired allocation. Earlier flag controls have already acted. -/
theorem allocationBranch_transport (C D : Set W)
    (t : FactoryTailChronology.AllocationTick p I) (E : Matrix TR TR ℂ) (f : W) :
    t.branch p C D (tailLiveOp p E) f = ElementaryReplacement.refOutOp (I := I) p E *
      ElementaryReplacement.replacementBranch p TR C D f := by
  rw [t.branch_eq, waitingBranch_transport]

/-- A fault on one retained early-record wire during either final
private allocation, run through the complete native factory. -/
noncomputable def finalAllocationBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryTailChronology.AllocationTick p I) (s : FactoryInverseClock.RecordWire p I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  t.branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) (tailLiveOp p (s.op p K)) f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem finalAllocationBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryTailChronology.AllocationTick p I) (s : FactoryInverseClock.RecordWire p I)
    (K : DitOp) (f : W) :
    finalAllocationBranch p α ha h₀ e t s K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p (s.op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [finalAllocationBranch, allocationBranch_transport, Matrix.mul_assoc]
  rfl

/-- The actual final gate sequence with one wait on the fourth word
or any preliminary bank site, including a preliminary flag after its
coherent use in coupling. -/
noncomputable def FinalTick.factoryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FinalTick p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W))
    (s : FactoryInverseClock.RecordWire p I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  t.branch p (s.op p K) f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem FinalTick.factoryBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FinalTick p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W))
    (s : FactoryInverseClock.RecordWire p I) (K : DitOp) (f : W) :
    t.factoryBranch p α ha h₀ e s K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p (s.op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [FinalTick.factoryBranch, FinalTick.branch_transport, Matrix.mul_assoc]
  rfl

local notation "PBank" => PairedReplacement.Bank I p
local notation "POut" => PairedReplacement.Output TR I p
local notation "PInput" => TailInput R I p

local instance : DecidableEq PInput := inferInstance
local instance : DecidableEq (PairedReplacement.SpareBank I p) := inferInstance
local instance : DecidableEq PBank := inferInstance
local instance : Fintype PBank := inferInstance
local instance : Fintype POut := inferInstance
local instance : Fintype (PInput × (I → Probe I p)) := inferInstance

private noncomputable def originalProbeOp (i : Bool × I) (K : DitOp) :
    Matrix PInput PInput ℂ :=
  (1 : Matrix TLive TLive ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) i K

omit [Fintype R] in
private theorem originalProbeOp_reindex (i : Bool × I) (K : DitOp) :
    originalProbeOp (R := R) p i K ⊗ₖ (1 : Matrix PBank PBank ℂ) =
      FactorySelectionLifetime.beforeScratchOp (R := R) p
        ((FactorySelectionLifetime.Wire.probe i).op p K) := by
  ext ⟨⟨⟨⟨r, a⟩, b⟩, w⟩, bank⟩ ⟨⟨⟨⟨r', a'⟩, b'⟩, w'⟩, bank'⟩
  let split := PairedReplacement.splitFlags (I := I) p
  let M := ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) i K w w'
  have hb : bank = bank' ↔
      (split bank).1 = (split bank').1 ∧ (split bank).2 = (split bank').2 := by
    rw [← Prod.ext_iff]
    exact split.apply_eq_iff_eq.symm
  have hp : FlaggedCoupling.pack p (split bank).2 a b =
      FlaggedCoupling.pack p (split bank').2 a' b' ↔
        a = a' ∧ b = b' ∧ (split bank).2 = (split bank').2 := by
    constructor
    · intro h
      exact ⟨funext fun j => congrFun h (j, .data), funext fun j => congrFun h (j, .target),
        funext fun j => congrFun h (j, .reject)⟩
    · rintro ⟨rfl, rfl, h⟩
      rw [h]
  change ((1 : Matrix TLive TLive ℂ) ((r, a), b) ((r', a'), b') * M) *
      (1 : Matrix PBank PBank ℂ) bank bank' =
    (((1 : Matrix TR TR ℂ) r r' * M) *
      (1 : Matrix (PairedReplacement.SpareBank I p) (PairedReplacement.SpareBank I p) ℂ)
        (split bank).1 (split bank').1) *
      (1 : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
        (FlaggedCoupling.pack p (split bank).2 a b) (FlaggedCoupling.pack p (split bank').2 a' b')
  simp only [Matrix.one_apply, Prod.mk.injEq, hb, hp]
  by_cases hr : r = r' <;> by_cases ha : a = a' <;> by_cases hd : b = b' <;>
    by_cases hw : (split bank).1 = (split bank').1 <;>
    by_cases hf : (split bank).2 = (split bank').2 <;> simp [hr, ha, hd, hw, hf]

/-- The paired predicate uses the allocated bank. The original probes
remain in the input factor while its arithmetic gates run. -/
noncomputable def pairedCompilerColumns (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (E : Matrix PInput PInput ℂ) : Matrix POut PInput ℂ :=
  compilerWaitColumns (FactoryCompilerClock.run p (t.before p C D))
    (FactoryCompilerClock.run p (t.after p C D)) E
    (Matrix.basisInclusion (PairedReplacement.allocateBank p) * PairedReplacement.copyColumns p TR)

theorem pairedCompilerColumns_transport (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (E : Matrix PInput PInput ℂ) :
    pairedCompilerColumns p C D t E =
      (E ⊗ₖ (1 : Matrix PBank PBank ℂ)) * PairedReplacement.prepare p TR C D := by
  rw [pairedCompilerColumns, compilerWaitColumns_transport, t.ideal]
  simp only [PairedReplacement.prepare, Matrix.mul_assoc]

/-- Execute a partial paired allocation with an arbitrary operation on
the held early record before the rest of the physical tail. -/
noncomputable def finalRecordAllocation (C D : Set W)
    (t : FactoryTailChronology.AllocationTick p I) (E : Matrix TR TR ℂ)
    (f : W) : Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  t.branch p C D (tailLiveOp p E) f

theorem finalRecordAllocation_terminal (C D : Set W)
    (t : FactoryTailChronology.AllocationTick p I) (E : Matrix TR TR ℂ) (f : W) :
    finalRecordAllocation (R := R) p C D t E f =
      ElementaryReplacement.refOutOp (I := I) p E *
        ElementaryReplacement.replacementBranch p TR C D f :=
  allocationBranch_transport p C D t E f

/-- A wait on an original probe after its copying: insert the fault on
that probe, not on a bank copy or a classical report. The later
predicate and swap still read the unmodified bank copies. -/
noncomputable def allocatedProbeBranch (C D : Set W)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  (FinalFactoryFault.projectReport p f * ElementaryReplacement.swapColumns p TR) *
    FactoryWorkspaceClock.heldPaired p C D t (originalProbeOp (R := R) p i K)

theorem allocatedProbeBranch_terminal (C D : Set W)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) :
    allocatedProbeBranch (R := R) p C D t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        ElementaryReplacement.replacementBranch p TR C D f := by
  rw [allocatedProbeBranch, FactoryWorkspaceClock.heldPaired_push, originalProbeOp_reindex,
    ← Matrix.mul_assoc, FactorySelectionLifetime.reportSwap_transport]
  simp only [ElementaryReplacement.replacementBranch, ElementaryReplacement.prepareAndReplace,
    FinalFactoryFault.projectReport, Matrix.mul_assoc]

/-- Wait on the same probe while the *recompiled* paired arithmetic
uses the copied bank. This takes a tick in the actual supplied schedule. -/
noncomputable def compilerProbeBranch (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (i : Bool × I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  (FinalFactoryFault.projectReport p f * ElementaryReplacement.swapColumns p TR) *
    pairedCompilerColumns p C D t (originalProbeOp (R := R) p i K)

theorem compilerProbeBranch_terminal (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (i : Bool × I) (K : DitOp) (f : W) :
    compilerProbeBranch (R := R) p C D t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        ElementaryReplacement.replacementBranch p TR C D f := by
  rw [compilerProbeBranch, pairedCompilerColumns_transport, originalProbeOp_reindex,
    ← Matrix.mul_assoc, FactorySelectionLifetime.reportSwap_transport]
  simp only [ElementaryReplacement.replacementBranch, ElementaryReplacement.prepareAndReplace,
    FinalFactoryFault.projectReport, Matrix.mul_assoc]

/-- The original probe survives workspace allocation as an
independent dit, after the copies used by the predicate already exist. -/
noncomputable def pairedProbeAllocationBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  allocatedProbeBranch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) t i K f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem pairedProbeAllocationBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) :
    pairedProbeAllocationBranch (R := R) p α ha h₀ e t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [pairedProbeAllocationBranch, allocatedProbeBranch_terminal, Matrix.mul_assoc]
  rfl

/-- The original probe dit waits after the chosen paired arithmetic
gate. Selection still uses the actual computed paired flags. -/
noncomputable def pairedProbeBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryCompilerClock.Tick p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W)) (i : Bool × I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  compilerProbeBranch p _ _ t i K f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem pairedProbeBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryCompilerClock.Tick p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W)) (i : Bool × I) (K : DitOp) (f : W) :
    pairedProbeBranch (R := R) p α ha h₀ e t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [pairedProbeBranch, compilerProbeBranch_terminal, Matrix.mul_assoc]
  rfl

end FTQCLean.AharonovBenOr.FactoryHeldRecordClock

end

/-!
## Recorded branches of the two private-bank allocation clocks

The two physical banks each have separate copy-target and compiler
workspace initializer lists. A location on either list admits its
own partial basis and one actual later gate replacement.
-/

namespace FTQCLean.AharonovBenOr.FactoryPrivateBankClock

open PreparedFactory

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- Individual initialization waits in the two distinct physical banks. -/
inductive Wait (I : Type) [Fintype I] [DecidableEq I] where
  | preliminaryCopy (slot : FactoryCopyAllocationClock.Preliminary I)
  | preliminaryWorkspace (slot : FactoryWorkspaceClock.Preliminary p I)
  | finalCopy (slot : FactoryCopyAllocationClock.Final I)
  | finalWorkspace (slot : FactoryWorkspaceClock.Final p I)

/-- The whole native circuit with one local idle replacement at the
physical initializer tick. Both reports and live reference are kept. -/
noncomputable def Wait.branch (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match j with
  | .preliminaryCopy s => FactoryCopyAllocationClock.preliminaryBranch p α ha h₀ e s K f
  | .preliminaryWorkspace s => FactoryWorkspaceClock.preliminaryBranch p α ha h₀ e s K f
  | .finalCopy s => FactoryCopyAllocationClock.finalBranch p α ha h₀ e s K f
  | .finalWorkspace s => FactoryWorkspaceClock.finalBranch p α ha h₀ e s K f

/-- Every declared wait resolves to an original native gate, with one
witness valid for all unnormalized report branches. -/
theorem Wait.resolve [Nonempty I] (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W, j.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  cases j with
  | preliminaryCopy s =>
    obtain ⟨r, hr⟩ := FactoryCopyAllocationClock.preliminaryBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.preliminaryCopy r, hr⟩
  | preliminaryWorkspace s =>
    obtain ⟨r, hr⟩ := FactoryWorkspaceClock.preliminaryBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.preliminaryPredicate s.site.1 r, hr⟩
  | finalCopy s =>
    obtain ⟨r, hr⟩ := FactoryCopyAllocationClock.finalBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.finalCopy r, hr⟩
  | finalWorkspace s =>
    obtain ⟨r, hr⟩ := FactoryWorkspaceClock.finalBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.finalTail (.predicate s.site.1 r), hr⟩

/-- The two preliminary allocation clocks use the actual raw visit
list and native workspace initializer order. -/
inductive PreliminaryTick (I : Type) [Fintype I] [DecidableEq I] where
  | copy (t : Fin (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length)
  | workspace (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)

def PreliminaryTick.cut {C : Set W} : PreliminaryTick p I → FactoryFrontierClock.HeldCut p C
  | .copy t => .copyAllocation t
  | .workspace t => .workspaceAllocation t

abbrev Tick (I : Type) [Fintype I] [DecidableEq I] :=
  PreliminaryTick p I ⊕ FactoryTailChronology.AllocationTick p I

def Wait.tick : Wait p I → Tick p I
  | .preliminaryCopy s => .inl (.copy s.tick)
  | .preliminaryWorkspace s => .inl (.workspace s.tick)
  | .finalCopy s => .inr (.copy s.tick)
  | .finalWorkspace s => .inr (.workspace s.tick)

open FactoryInitialization (Initializer)

omit [DecidableEq I] in
/-- Each workspace tick addresses a genuine noncopy site. -/
private theorem workspace_site {A : Type} [Fintype A]
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := A) p).length) :
    ∀ a : A, (FactoryWorkspaceClock.allocationOrder (J := I) (A := A) p)[t.val].2 ≠
      .raw (some a) := by
  let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := A) p)[t.val]
  have hm : v ∈ FactoryWorkspaceClock.allocationOrder p := List.getElem_mem t.isLt
  unfold FactoryWorkspaceClock.allocationOrder at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨lane, _, hm⟩ := hm
  obtain ⟨site, hs, h⟩ := List.mem_map.mp hm
  intro a he
  change v.2 = .raw (some a) at he
  have hh := congrArg Prod.snd h
  change site = v.2 at hh
  rw [he] at hh
  subst site
  simp [Schedule.isCopySite] at hs

/-- Use the actual occurrence to identify the private initializer,
including its copied-source label or workspace site. -/
noncomputable def initializer {d : ℕ} {e : Fin d ↪ I} :
    Tick p I → Initializer p e
  | .inl (.copy t) =>
    let v := (PrivateRejectionFlags.visits I)[t.val]'(by
      simpa [FactoryCopyAllocationClock.targets] using t.isLt)
    .preliminaryCopy v.1 v.2
  | .inl (.workspace t) =>
    let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p)[t.val]
    .preliminaryWorkspace v.1 ⟨v.2, workspace_site p t⟩
  | .inr (.copy t) =>
    let v := (PairedReplacement.visits I)[t.val]'(by
      simpa [FactoryCopyAllocationClock.targets] using t.isLt)
    .finalCopy v.1 v.2
  | .inr (.workspace t) =>
    let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p)[t.val]
    .finalWorkspace v.1 ⟨v.2, workspace_site p t⟩

/-- Both bank kinds and both phases use actual initializer steps of
the native schedule, even when an outer held register takes the fault. -/
theorem initializer_step_mem (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Tick p I) :
    (initializer (e := e) p t).step p ∈ Schedule.nativeSchedule p α ha h₀ e :=
  (initializer p t).step_mem p α ha h₀ e

/-- The physically held sites outside each bank's own live-site index.
The fourth word only joins this index after the preliminary copy;
the two paired probe words only join after the final copy. -/
inductive HeldWait (I : Type) [Fintype I] [DecidableEq I] where
  | preData (t : PreliminaryTick p I) (port : FactoryFrontierClock.DataPort) (i : I)
  | preOther (t : PreliminaryTick p I) (word : FactoryEarlyLifetimes.Word) (i : I)
  | preFourth (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length) (i : I)
  | finalData (t : FactoryTailChronology.AllocationTick p I) (spare : Bool) (i : I)
  | finalRecord (t : FactoryTailChronology.AllocationTick p I)
      (wire : FactoryInverseClock.RecordWire p I)
  | finalProbe (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
      (i : Bool × I)

def HeldWait.tick : HeldWait p I → Tick p I
  | .preData t _ _ | .preOther t _ _ => .inl t
  | .preFourth t _ => .inl (.workspace t)
  | .finalData t _ _ | .finalRecord t _ => .inr t
  | .finalProbe t _ => .inr (.workspace t)

local notation "TRef" => TailReference R I p

local instance : DecidableEq TRef := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- Run the full factory at a held allocation wait, with each phase using
the physical partial-bank map at that tick. -/
noncomputable def HeldWait.branch (z : HeldWait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .preData t port i => (t.cut p).branch p α ha h₀ e port i K f
  | .preOther t w i =>
    (FactoryEarlyLifetimes.Slot.preliminary (t.cut p) w).branch p α ha h₀ e i K f
  | .preFourth t i => FactoryHeldRecordClock.preliminaryAllocationBranch p α ha h₀ e t i K f
  | .finalData t spare i =>
    t.branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
      (FactoryTailChronology.dataWaitOp p spare i K) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .finalRecord t s => FactoryHeldRecordClock.finalAllocationBranch p α ha h₀ e t s K f
  | .finalProbe t i => FactoryHeldRecordClock.pairedProbeAllocationBranch p α ha h₀ e t i K f

/-- A held wait resolves either to a gate in the native circuit or
to the identical dit operator on a retained output register. -/
inductive Witness (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) where
  | gate (c : LocatedFault p α ha h₀ e)
  | earlyRecord (s : FactoryInverseClock.RecordWire p I)
  | pairedProbe (i : Bool × I)

noncomputable def Witness.branch [Nonempty I] {α : W} {ha : Function.Injective α}
    {h₀ : ∀ i, α i ≠ 0} {d : ℕ} {e : Fin d ↪ I}
    (v : Witness p α ha h₀ e) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match v with
  | .gate c => c.branch p f
  | .earlyRecord s => ElementaryReplacement.refOutOp (R := TRef) (I := I) p (s.op p K) *
      nativeFactoryBranch p R α ha h₀ e 0 f
  | .pairedProbe i =>
    FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
      nativeFactoryBranch p R α ha h₀ e 0 f

/-- The exact witness covers all report branches and retains every
output register together with the arbitrary reference. -/
theorem HeldWait.resolve [Nonempty I] (z : HeldWait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ v : Witness p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = v.branch p K f := by
  cases z with
  | preData t port i =>
    obtain ⟨c, hc⟩ := (FactoryFrontierClock.Idle.held (t.cut p) i port).resolve
      (R := R) p α ha h₀ e K
    exact ⟨.gate c, hc⟩
  | preOther t w i =>
    obtain ⟨c, hc⟩ := (FactoryEarlyLifetimes.Slot.preliminary (t.cut p) w).resolve
      (R := R) p α ha h₀ e i K
    exact ⟨.gate c, hc⟩
  | preFourth t i =>
    exact ⟨.earlyRecord (.fourth i), fun f =>
      FactoryHeldRecordClock.preliminaryAllocationBranch_terminal p α ha h₀ e t i K f⟩
  | finalData t spare i =>
    obtain ⟨c, hc⟩ := t.resolveData (R := TRef) p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) spare i K
    refine ⟨.gate (.finalTail (.swap c)), fun f => ?_⟩
    dsimp only [HeldWait.branch, Witness.branch]
    rw [hc]
    rfl
  | finalRecord t s =>
    exact ⟨.earlyRecord s, fun f =>
      FactoryHeldRecordClock.finalAllocationBranch_terminal p α ha h₀ e t s K f⟩
  | finalProbe t i =>
    exact ⟨.pairedProbe i, fun f =>
      FactoryHeldRecordClock.pairedProbeAllocationBranch_terminal p α ha h₀ e t i K f⟩

/-- An allocation idle is either on a resident in-bank site or on a
held wire from the remainder of the physical live register. -/
private theorem resolve [Nonempty I] (z : Wait p I ⊕ HeldWait p I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ v : Witness p α ha h₀ e, ∀ f : W,
      (match z with
        | .inl b => b.branch (R := R) p α ha h₀ e K f
        | .inr h => h.branch (R := R) p α ha h₀ e K f) = v.branch p K f := by
  cases z with
  | inl b =>
    obtain ⟨r, hr⟩ := b.resolve (R := R) p α ha h₀ e K
    exact ⟨.gate r, hr⟩
  | inr h => exact h.resolve p α ha h₀ e K

/-- Each declared bank or held idle belongs to a native initializer
occurrence and its exact witness covers all final reports. -/
theorem coverage [Nonempty I] (z : Wait p I ⊕ HeldWait p I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ v : Witness p α ha h₀ e,
      ((initializer (e := e) p (z.elim (Wait.tick p) (HeldWait.tick p))).step p ∈
        Schedule.nativeSchedule p α ha h₀ e) ∧
      ∀ f : W, (match z with
        | .inl b => b.branch (R := R) p α ha h₀ e K f
        | .inr h => h.branch (R := R) p α ha h₀ e K f) = v.branch p K f := by
  obtain ⟨v, hv⟩ := resolve (R := R) p z α ha h₀ e K
  exact ⟨v, initializer_step_mem p α ha h₀ e _, hv⟩

end FTQCLean.AharonovBenOr.FactoryPrivateBankClock
