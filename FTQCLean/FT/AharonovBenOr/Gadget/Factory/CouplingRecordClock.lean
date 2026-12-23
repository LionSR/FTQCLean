/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceClock

/-!
# Coupling idles on the retained record wires

After the preliminary compiler, the fourth word and the nonflag bank
sites are held by the coupling. The flags themselves remain active
ports. The coupling held operator reindexes to the same physical dit
on the inverse side and then propagates to the terminal record.
-/

open Matrix
open scoped Kronecker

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
