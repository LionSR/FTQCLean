/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Live.PrivateFlags

/-!
# Paired probes and the replacement they control

Independent sources for the paired probes, the terminal test, and the physical replacement that it
controls.
-/

/-!
## The final paired probe test for polynomial state preparation

The two probe words get a single budget of affected coordinates. In
the paired alphabet a coordinate contributes once when either letter
differs. This makes the distance a union of error supports.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.PairedProbe

variable {I A B : Type*} [Fintype I] [DecidableEq A] [DecidableEq B]

/-- Pack two words by physical coordinate, with both letters at the same site. -/
def zip (u : I → A) (v : I → B) : I → A × B := fun i => (u i, v i)

/-- The Cartesian product of the probe codes, read as a code over pairs. -/
def pairedCode (C : Set (I → A)) (D : Set (I → B)) : Set (I → A × B) :=
  {w | Prod.fst ∘ w ∈ C ∧ Prod.snd ∘ w ∈ D}

omit [Fintype I] [DecidableEq A] [DecidableEq B] in
@[simp] theorem zip_mem_pairedCode (C : Set (I → A)) (D : Set (I → B))
    (u : I → A) (v : I → B) : zip u v ∈ pairedCode C D ↔ u ∈ C ∧ v ∈ D := Iff.rfl

variable [DecidableEq I]

omit [DecidableEq I] in
private theorem dist_left_le (x u : I → A) (y v : I → B) :
    hammingDist x u ≤ hammingDist (zip x y) (zip u v) :=
  card_le_card fun _i hi => mem_filter.mpr ⟨mem_univ _, fun h =>
    (mem_filter.mp hi).2 (congrArg Prod.fst h)⟩

omit [DecidableEq I] in
private theorem dist_right_le (x u : I → A) (y v : I → B) :
    hammingDist y v ≤ hammingDist (zip x y) (zip u v) :=
  card_le_card fun _i hi => mem_filter.mpr ⟨mem_univ _, fun h =>
    (mem_filter.mp hi).2 (congrArg Prod.snd h)⟩

/-- Both words can be made valid by editing the same set of at most t sites. -/
def near (C : Set (I → A)) (D : Set (I → B)) (t : ℕ) (u : I → A) (v : I → B) : Prop :=
  ∃ w ∈ pairedCode C D, hammingDist w (zip u v) ≤ t

omit [DecidableEq I] in
theorem near_iff_shared_support (C : Set (I → A)) (D : Set (I → B)) (t : ℕ)
    (u : I → A) (v : I → B) :
    near C D t u v ↔ ∃ x ∈ C, ∃ y ∈ D, ∃ S : Finset I, S.card ≤ t ∧
      ∀ i ∉ S, x i = u i ∧ y i = v i := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨Prod.fst ∘ w, hw.1, Prod.snd ∘ w, hw.2,
      univ.filter (fun i => w i ≠ zip u v i), h, ?_⟩
    intro i hi
    have he : w i = zip u v i := by simpa using hi
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨x, hx, y, hy, S, hS, hs⟩
    exact ⟨zip x y, ⟨hx, hy⟩, (ClassicalCode.hammingDist_le_card_of_forall_notMem
      (fun i hi => Prod.ext (hs i hi).1 (hs i hi).2)).trans hS⟩

omit [DecidableEq I] in
/-- When each independently obtained near word is unique, the combined
test may use those words and count the union of their edit supports. -/
theorem near_iff_dist_of_unique (C : Set (I → A)) (D : Set (I → B)) (t : ℕ)
    (u x : I → A) (v y : I → B) (hx : x ∈ C) (hy : y ∈ D)
    (hC : ∀ a ∈ C, hammingDist a u ≤ t → a = x)
    (hD : ∀ b ∈ D, hammingDist b v ≤ t → b = y) :
    near C D t u v ↔ hammingDist (zip x y) (zip u v) ≤ t := by
  constructor
  · rintro ⟨w, hw, h⟩
    let a := Prod.fst ∘ w
    let b := Prod.snd ∘ w
    have hzip : w = zip a b := by
      funext i
      exact (Prod.eta (w i)).symm
    rw [hzip] at h
    have ha := hC a hw.1 ((dist_left_le a u b v).trans h)
    have hb := hD b hw.2 ((dist_right_le a u b v).trans h)
    rw [ha, hb] at h
    exact h
  · intro h
    exact ⟨zip x y, ⟨hx, hy⟩, h⟩

section Polynomial

variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]

/-- The published first probe is tested against the degree-d
zero-label code. The rotated second probe uses all degree-2d words. -/
def publishedNear (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (t : ℕ)
    (u v : I → ZMod p) : Prop :=
  near (zeroLabelCode α hα₀ d) (reedSolomon α (2 * d + 1)) t u v

/-- Reed–Solomon separation discharges uniqueness for either independent
probe decoder, including any subcode of the indicated degree. -/
theorem unique_near_of_le_reedSolomon (α : I → ZMod p) (hα : Function.Injective α)
    {C : LinearCode (ZMod p) I} {k t : ℕ} (hle : C ≤ reedSolomon α k)
    (hsize : 2 * t + k ≤ Fintype.card I)
    {u x y : I → ZMod p} (hx : x ∈ C) (hy : y ∈ C)
    (hxu : hammingDist x u ≤ t) (hyu : hammingDist y u ≤ t) : x = y := by
  by_contra hxy
  have hw : hammingDist x y ≤ 2 * t := by
    have ht := hammingDist_triangle x u y
    rw [hammingDist_comm u y] at ht
    omega
  have h := card_lt_hammingNorm_add_of_mem_reedSolomon hα
    (hle (C.sub_mem hx hy)) (sub_ne_zero.mpr hxy)
  rw [← hammingDist_eq_hammingNorm_sub] at h
  omega

/-- On separated published probe codes, the shared-radius test agrees
with the combined distance from the independently decoded words. -/
theorem publishedNear_iff_decoded (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d t : ℕ} (hsize : 2 * t + (2 * d + 1) ≤ Fintype.card I)
    {u v x y : I → ZMod p} (hx : x ∈ zeroLabelCode α hα₀ d)
    (hy : y ∈ reedSolomon α (2 * d + 1))
    (hxu : hammingDist x u ≤ t) (hyv : hammingDist y v ≤ t) :
    publishedNear α hα₀ d t u v ↔ hammingDist (zip x y) (zip u v) ≤ t := by
  apply near_iff_dist_of_unique _ _ _ _ _ _ _ hx hy
  · intro a ha hau
    exact unique_near_of_le_reedSolomon α hα (zeroLabelCode_le α hα₀ d) (by omega)
      ha hx hau hxu
  · intro b hb hbv
    exact unique_near_of_le_reedSolomon α hα le_rfl hsize hb hy hbv hyv

end Polynomial

end FTQCLean.AharonovBenOr.PairedProbe

end

/-!
## Independent physical sources for the paired indications

Copy the two live probes into one private workspace for each output
coordinate. The copy register has two distinct physical dits per word
coordinate. Each private compiler interprets those labels as a single
paired symbol only for its Hamming test.
-/

section

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PairedReplacement

open FeedbackGate AddressedFaultSupport
open RepeatedExtraction (wordBasis repeatedSUM extraction_eval addressedExtraction)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

abbrev Probe (I : Type) (p : ℕ) := Bool × I → ZMod p

/-- Computational basis of the two physical probe registers. -/
def packProbe (u v : DitWord I p) : Probe I p := fun s => if s.1 then v s.2 else u s.2

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem packProbe_eq (b c b' c' : DitWord I p) :
    packProbe p b c = packProbe p b' c' ↔ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (false, i), funext fun i => congrFun h (true, i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

noncomputable def reject (C D : Set (DitWord I p)) (w : Probe I p) : ZMod p := by
  classical
  exact if PairedProbe.near C D 1 (fun i => w (false, i)) (fun i => w (true, i)) then 0 else 1

omit [DecidableEq I] in
theorem reject_pack (C D : Set (DitWord I p)) (u v : DitWord I p) :
    reject p C D (packProbe p u v) = 0 ↔ PairedProbe.near C D 1 u v := by
  classical
  by_cases h : PairedProbe.near C D 1 u v <;> simp [reject, packProbe, h]

omit [DecidableEq I] in
theorem reject_pack_far (C D : Set (DitWord I p)) (u v : DitWord I p)
    (h : ¬PairedProbe.near C D 1 u v) : reject p C D (packProbe p u v) = 1 := by
  classical
  simp [reject, packProbe, h]

abbrev LaneSite (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  CompilerSite (Bool × I) p

abbrev Lane (I : Type) (p : ℕ) [Fintype I] [NeZero p] := LaneSite I p → ZMod p

abbrev Bank (I : Type) (p : ℕ) [Fintype I] [NeZero p] := I → Lane I p

noncomputable def predicateOffset (C D : Set (DitWord I p))
    (raw : Option (Bool × I) → ZMod p) : Option (Bool × I) → ZMod p
  | none => reject p C D (raw ∘ some)
  | some _ => 0

/-- One private arithmetic compiler and one private target per lane. -/
noncomputable def laneSchedule (C D : Set (DitWord I p)) : List (FeedbackGate (LaneSite I p) p) :=
  FeedbackCircuit.tableSchedule (predicateOffset p C D)

def flags (bank : Bank I p) : DitWord I p :=
  fun j => bank j (PrivateRejectionFlags.flagSite p)

noncomputable def finishedLane (C D : Set (DitWord I p)) (w : Probe I p) : Lane I p :=
  let raw := PrivateRejectionFlags.pad p w
  FeedbackCircuit.clean (predicateOffset p C D raw) raw

theorem lane_ideal (C D : Set (DitWord I p)) (w : Probe I p) :
    schedulePerm (laneSchedule p C D) (PrivateRejectionFlags.cleanLane p w) =
      finishedLane p C D w := by
  simpa only [laneSchedule, PrivateRejectionFlags.cleanLane, finishedLane, zero_add] using
    FeedbackCircuit.tableSchedule_apply (predicateOffset p C D) 0 (PrivateRejectionFlags.pad p w)

noncomputable def predicateBank (C D : Set (DitWord I p)) : Matrix (Bank I p) (Bank I p) ℂ :=
  Matrix.piKronecker fun _ : I => eval ((laneSchedule p C D).map addressed)

theorem predicateBank_entry (C D : Set (DitWord I p)) (y : Bank I p) (raw : I → Probe I p) :
    predicateBank p C D y (fun j => PrivateRejectionFlags.cleanLane p (raw j)) =
      if y = (fun j => finishedLane p C D (raw j)) then 1 else 0 := by
  simp only [predicateBank, Matrix.piKronecker_apply, eval_addressed, Qudit.permMatrix_apply,
    lane_ideal]
  rw [Fintype.prod_boole]
  simp only [funext_iff]

abbrev Live (R I : Type) (p : ℕ) := (R × DitWord I p) × DitWord I p

abbrev Input (R I : Type) (p : ℕ) := Live R I p × Probe I p

abbrev Output (R I : Type) (p : ℕ) [Fintype I] [NeZero p] := Input R I p × Bank I p

local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (DitWord I p) := inferInstance
local instance : DecidableEq (Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance

/-- Visit every labelled source coordinate and resident copy exactly once. -/
noncomputable def visits (I : Type) [Fintype I] : List (I × (Bool × I)) :=
  (Finset.univ : Finset (I × (Bool × I))).toList

/-- Native SUM columns after initializing each of the two copy banks at zero.
The first and fifth blocks are carried with the arbitrary live reference. -/
noncomputable def copyColumns (R : Type) [DecidableEq R] :
    Matrix (Input R I p × (I → Probe I p)) (Input R I p) ℂ :=
  fun y x => ((1 : Matrix (Live R I p) (Live R I p) ℂ) ⊗ₖ
      eval (addressedExtraction (p := p) (visits I)))
    (y.1.1, wordBasis.symm (y.1.2, y.2)) (x.1, wordBasis.symm (x.2, 0))

def copyEmbedding : Input R I p ↪ Input R I p × (I → Probe I p) :=
  ⟨fun x => (x, fun _ => x.2), fun _ _ h => congrArg Prod.fst h⟩

theorem copyColumns_eq :
    copyColumns (I := I) p R = Matrix.basisInclusion (copyEmbedding p) := by
  ext ⟨⟨r, w⟩, raw⟩ ⟨s, u⟩
  rw [copyColumns, Matrix.kronecker_apply, extraction_eval (visits I) (Finset.nodup_toList _)
    (fun v => by simp [visits]), Qudit.permMatrix_apply]
  change (1 : Matrix (Live R I p) (Live R I p) ℂ) r s * (if
    wordBasis (wordBasis.symm (w, raw)) = repeatedSUM (wordBasis (wordBasis.symm (u, 0)))
    then 1 else 0) = _
  simp only [Equiv.apply_symm_apply, repeatedSUM, ReversibleArithmetic.controlledAdd_apply,
    zero_add, Matrix.one_apply, Prod.mk.injEq]
  change (if r = s then (1 : ℂ) else 0) * (if w = u ∧ raw = (fun _ => u) then 1 else 0) =
    if ((r, w), raw) = ((s, u), fun _ => u) then 1 else 0
  by_cases h : r = s <;> simp [h]

def allocateBank : Input R I p × (I → Probe I p) ↪ Output R I p where
  toFun a := (a.1, fun j => PrivateRejectionFlags.cleanLane p (a.2 j))
  inj' := by
    intro a b h
    exact Prod.ext (congrArg (fun y : Output R I p => y.1) h) (funext fun j => funext fun i =>
      congrArg (fun y : Output R I p => y.2 j (.raw (some i))) h)

variable [Fintype R]

/-- Compose the actual copies and the separate private predicate schedules. -/
noncomputable def prepare (R : Type) [Fintype R] [DecidableEq R] (C D : Set (DitWord I p)) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ predicateBank p C D) *
    Matrix.basisInclusion (allocateBank p)) * copyColumns p R

noncomputable def prepared (C D : Set (DitWord I p)) : Input R I p ↪ Output R I p :=
  ⟨fun a => (a, fun _ => finishedLane p C D a.2), fun _ _ h => congrArg Prod.fst h⟩

theorem prepare_eq (C D : Set (DitWord I p)) :
    prepare p R C D = Matrix.basisInclusion (prepared p C D) := by
  ext ⟨y, bank⟩ x
  rw [prepare, copyColumns_eq, Matrix.mul_basisInclusion_apply, Matrix.mul_basisInclusion_apply,
    Matrix.kronecker_apply]
  change (1 : Matrix (Input R I p) (Input R I p) ℂ) y x *
    predicateBank p C D bank (fun _ => PrivateRejectionFlags.cleanLane p x.2) = _
  rw [predicateBank_entry, Matrix.one_apply]
  change (if y = x then (1 : ℂ) else 0) *
      (if bank = (fun _ => finishedLane p C D x.2) then 1 else 0) =
    if (y, bank) = (x, fun _ => finishedLane p C D x.2) then 1 else 0
  by_cases h : y = x <;> simp [h]

omit [Fintype R] [DecidableEq R] [DecidableEq I] in
theorem prepared_flags (C D : Set (DitWord I p)) (x : Input R I p) :
    flags p (prepared p C D x).2 = fun _ => reject p C D x.2 := rfl

end FTQCLean.AharonovBenOr.PairedReplacement

end

/-!
## Physical replacement controlled by the paired probes

A private indication dit controls precisely one addressed swap between
the first and fifth blocks. The entire ideal stage retains the probes,
all workspace, both output blocks, and an arbitrary reference.
-/

section

open Matrix QuantumCircuit ManyBody
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PairedReplacement

open FlaggedCoupling (Port Grid System CellMatrix geometry mem_cell cellBasis pack)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

private def otherPort : Port → Port
  | .data => .target
  | .target => .data
  | .reject => .reject

/-- Native three-qudit permutation. The flag label one swaps the first
and spare dits. All other flag labels give the identity. -/
def localSwap : Equiv.Perm (Port → ZMod p) :=
  Function.Involutive.toPerm
    (fun x s => if x .reject = 1 then x (otherPort s) else x s)
    (fun x => by
      funext s
      cases s <;> by_cases h : x .reject = 1 <;> simp [otherPort, h])

def gridSwap : Equiv.Perm (Grid I p) :=
  Function.Involutive.toPerm
    (fun x s => localSwap p (fun b => x (s.1, b)) s.2)
    (fun x => funext fun ⟨i, b⟩ => congrFun ((localSwap p).symm_apply_apply
      (fun s => x (i, s))) b)

def cellSwap (i : I) : Equiv.Perm (Config (fun _ : (geometry I).cell i => ZMod p)) :=
  (cellBasis p i).trans ((localSwap p).trans (cellBasis p i).symm)

noncomputable def swapCellMatrix (i : I) : CellMatrix p i := Qudit.permMatrix (cellSwap p i)

private theorem swapCells_unitary :
    (FlaggedCoupling.layer p (swapCellMatrix (I := I) p)).Forall
      KrausGate.ev KrausFamily.IsUnitary := by
  apply Layer.forall_ofCells KrausGate.ev (KrausFamily.isUnitary_single (one_mem _))
  intro b
  exact KrausFamily.isUnitary_single (Qudit.permMatrix_mem_unitaryGroup _)

/-- One layer of addressed three-dit controlled swaps. The declared
cells use the actual first, fifth and private indication ports. -/
noncomputable def swapCircuit (I : Type) [Fintype I] [DecidableEq I] :
    UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.ofLayer (FlaggedCoupling.layer p (swapCellMatrix p)) (swapCells_unitary p)

private theorem evalSwap_eq :
    FlaggedCoupling.evalLayer p (swapCellMatrix p) = (swapCircuit p I).op :=
  (UnitaryCircuit.op_ofLayer _ _ (fun _ => (), fun _ => ())).symm

omit [Fintype I] in
private theorem cellSwap_restrict (x : Grid I p) (i : I) :
    cellSwap p i (fun s => x s.val) = fun s => gridSwap p x s.val := by
  funext ⟨⟨j, s⟩, h⟩
  have hj : j = i := (mem_cell i (j, s)).mp h
  subst j
  rfl

theorem swapCircuit_eq : (swapCircuit p I).op = Qudit.permMatrix (gridSwap p) := by
  ext y x
  rw [← evalSwap_eq, Qudit.permMatrix_apply]
  exact FlaggedCoupling.evalLayer_perm_entry p (cellSwap p) (gridSwap p)
    (cellSwap_restrict p) y x

/-- An arbitrary replacement of a single physical controlled-swap cell
is exactly an output operator on that cell, even with coherent flags. -/
theorem swap_fault (i : I) (A : CellMatrix p i) :
    ∃ E ∈ ManyBody.supportedOperators (System I p) ((geometry I).cell i),
      FlaggedCoupling.evalLayer p (FlaggedCoupling.replaceAt p (swapCellMatrix p) i A) =
        E * (swapCircuit p I).op := by
  rw [← evalSwap_eq]
  exact FlaggedCoupling.evalLayer_replace_one_cell p (swapCellMatrix p) i
    (Qudit.permMatrix_mem_unitaryGroup _) A

abbrev SpareBank (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  I → {s : LaneSite I p // s ≠ PrivateRejectionFlags.flagSite p} → ZMod p

abbrev Spectator (R I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  (R × Probe I p) × SpareBank I p

local instance : DecidableEq (DitWord I p) := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance
local instance : DecidableEq (Spectator R I p) := inferInstance

/-- Move the designated physical flag out of each private workspace. -/
def splitFlags : Bank I p ≃ SpareBank I p × DitWord I p where
  toFun z := (fun j s => z j s.val, flags p z)
  invFun a j s := if h : s = PrivateRejectionFlags.flagSite p then a.2 j else a.1 j ⟨s, h⟩
  left_inv z := by
    funext j s
    by_cases h : s = PrivateRejectionFlags.flagSite p
    · subst s
      simp [flags]
    · simp [h]
  right_inv a := by
    apply Prod.ext
    · funext j s
      exact dite_eq_right s.property
    · funext j
      change (if _h : PrivateRejectionFlags.flagSite (I := Bool × I) p =
        PrivateRejectionFlags.flagSite p then a.2 j else a.1 j ⟨_, _h⟩) = _
      simp

/-- Address the native swap ports using the computed flag sites. This is
a reversible change of basis indexing and adds no copied flag register. -/
def layout : Output R I p ≃ Spectator R I p × Grid I p where
  toFun
    | ((((r, u), v), w), bank) =>
      (((r, w), (splitFlags p bank).1), pack p (splitFlags p bank).2 u v)
  invFun
    | (((r, w), spare), g) =>
      ((((r, fun i => g (i, .data)), fun i => g (i, .target)), w),
        (splitFlags p).symm (spare, fun i => g (i, .reject)))
  left_inv z := by
    rcases z with ⟨⟨⟨⟨r, u⟩, v⟩, w⟩, bank⟩
    change ((((r, u), v), w), (splitFlags p).symm (splitFlags p bank)) = _
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    rcases z with ⟨⟨⟨r, w⟩, spare⟩, g⟩
    have hb := (splitFlags p).apply_symm_apply (spare, fun i => g (i, .reject))
    have hg : pack p (fun i => g (i, .reject)) (fun i => g (i, .data))
        (fun i => g (i, .target)) = g := by
      funext ⟨i, s⟩
      cases s <;> rfl
    dsimp only
    rw [hb, hg]

def replacePerm : Equiv.Perm (Output R I p) :=
  (layout p).trans ((Equiv.prodCongr (Equiv.refl _) (gridSwap p)).trans (layout p).symm)

omit [DecidableEq R] in
/-- Zero flags leave both data blocks and the bank fixed. -/
theorem replacePerm_of_zero_flags (x : Output R I p) (h : flags p x.2 = 0) :
    replacePerm p x = x := by
  have hg : gridSwap p (layout p x).2 = (layout p x).2 := by
    funext ⟨i, b⟩
    have hf : (layout p x).2 (i, .reject) = 0 := congrFun h i
    change localSwap p (fun s => (layout p x).2 (i, s)) b = (layout p x).2 (i, b)
    change (if (layout p x).2 (i, .reject) = 1 then
      (layout p x).2 (i, otherPort b) else (layout p x).2 (i, b)) = _
    rw [hf, ite_eq_right zero_ne_one]
  change (layout p).symm ((layout p x).1, gridSwap p (layout p x).2) = x
  rw [hg]
  exact (layout p).symm_apply_apply x

noncomputable def nativeSwap (R : Type) [DecidableEq R] :
    Matrix (Output R I p) (Output R I p) ℂ :=
  ((1 : Matrix (Spectator R I p) (Spectator R I p) ℂ) ⊗ₖ
    (swapCircuit p I).op).submatrix (layout p) (layout p)

theorem nativeSwap_eq : nativeSwap (I := I) p R = Qudit.permMatrix (replacePerm p) := by
  ext y x
  rw [nativeSwap, Matrix.submatrix_apply, Matrix.kronecker_apply, swapCircuit_eq,
    Qudit.permMatrix_apply, Qudit.permMatrix_apply, Matrix.one_apply]
  have h : y = replacePerm p x ↔
      (layout p y).1 = (layout p x).1 ∧ (layout p y).2 = gridSwap p (layout p x).2 := by
    rw [← (layout p).apply_eq_iff_eq]
    have he : layout p (replacePerm p x) =
        ((layout p x).1, gridSwap p (layout p x).2) := by
      change layout p ((layout p).symm ((layout p x).1, gridSwap p (layout p x).2)) = _
      exact (layout p).apply_symm_apply _
    rw [he]
    rcases layout p y with ⟨a, b⟩
    simp only [Prod.mk.injEq]
  by_cases h₁ : (layout p y).1 = (layout p x).1 <;>
    by_cases h₂ : (layout p y).2 = gridSwap p (layout p x).2 <;> simp [h, h₁, h₂]

omit [DecidableEq R] in
theorem replacePerm_bank (x : Output R I p) : (replacePerm p x).2 = x.2 := by
  rcases x with ⟨⟨⟨⟨r, u⟩, v⟩, w⟩, bank⟩
  have h (i : I) : gridSwap p (pack p (flags p bank) u v) (i, .reject) =
      flags p bank i := by
    change (if flags p bank i = 1 then flags p bank i else flags p bank i) = _
    exact ite_self _
  change (splitFlags p).symm ((splitFlags p bank).1,
    fun i => gridSwap p (pack p (flags p bank) u v) (i, .reject)) = bank
  rw [funext h]
  exact (splitFlags p).symm_apply_apply bank

noncomputable def replaced (C D : Set (DitWord I p)) : Input R I p ↪ Output R I p :=
  (prepared p C D).trans (replacePerm p).toEmbedding

omit [DecidableEq R] in
/-- Each computed private flag either keeps its first and fifth dits or
exchanges them at the same coordinate. -/
theorem replaced_blocks (C D : Set (DitWord I p)) (r : R) (u v : DitWord I p) (w : Probe I p) :
    (replaced p C D (((r, u), v), w)).1.1 =
      ((r, if reject p C D w = 1 then v else u), if reject p C D w = 1 then u else v) := by
  by_cases h : reject p C D w = 1
  · rw [ite_eq_left h, ite_eq_left h]
    change ((r, fun i => if reject p C D w = 1 then v i else u i),
      fun i => if reject p C D w = 1 then u i else v i) = _
    simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    change ((r, fun i => if reject p C D w = 1 then v i else u i),
      fun i => if reject p C D w = 1 then u i else v i) = _
    simp [h]

variable [Fintype R]

/-- Physical composition of paired copies, private predicates and
the addressed replacement layer. -/
noncomputable def prepareAndReplace (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (DitWord I p)) : Matrix (Output R I p) (Input R I p) ℂ :=
  nativeSwap p R * prepare p R C D

theorem prepareAndReplace_eq (C D : Set (DitWord I p)) :
    prepareAndReplace p R C D = Matrix.basisInclusion (replaced p C D) := by
  ext y x
  rw [prepareAndReplace, nativeSwap_eq, prepare_eq, Matrix.mul_basisInclusion_apply,
    Qudit.permMatrix_apply]
  rfl

/-- Keep the whole unnormalized output on the sector of a specified flag
word. The native circuit itself can leave its flag sites coherent. -/
noncomputable def replacementBranch (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (DitWord I p)) (f : DitWord I p) : Matrix (Output R I p) (Input R I p) ℂ :=
  Matrix.diagonal (fun o : Output R I p => if flags p o.2 = f then (1 : ℂ) else 0) *
    prepareAndReplace p R C D

theorem replacementBranch_eq (C D : Set (DitWord I p)) (f : DitWord I p) :
    replacementBranch p R C D f =
      Matrix.basisInclusion (replaced (R := R) p C D) *
        Matrix.diagonal (fun x : Input R I p =>
          if (fun _ => reject p C D x.2) = f then (1 : ℂ) else 0) := by
  ext y x
  rw [replacementBranch, Matrix.diagonal_mul, prepareAndReplace_eq, Matrix.mul_diagonal]
  change (if flags p y.2 = f then (1 : ℂ) else 0) *
      (if y = replaced p C D x then 1 else 0) =
    (if y = replaced p C D x then 1 else 0) *
      (if (fun _ => reject p C D x.2) = f then 1 else 0)
  by_cases h : y = replaced p C D x
  · subst y
    have hf : flags p (replaced p C D x).2 = fun _ => reject p C D x.2 := by
      change flags p (replacePerm p (prepared p C D x)).2 = _
      rw [replacePerm_bank, prepared_flags]
    simp [hf]
  · simp [h]

/-- On the actual output image, the specified branch keeps exactly its
joint matrix entries. Inputs may be entangled with the live reference
or either probed/candidate block. No transcript is normalized. -/
theorem replacementBranch_map_on_image (C D : Set (DitWord I p)) (f : DitWord I p)
    (ρ : Matrix (Input R I p) (Input R I p) ℂ) (x y : Input R I p) :
    (KrausFamily.single (replacementBranch p R C D f)).map ρ
      (replaced p C D x) (replaced p C D y) =
    if (fun _ => reject p C D x.2) = f ∧ (fun _ => reject p C D y.2) = f then ρ x y else 0 := by
  rw [KrausFamily.map_single, replacementBranch_eq]
  let J := Matrix.basisInclusion (replaced (R := R) p C D)
  let F := Matrix.diagonal (fun a : Input R I p =>
    if (fun _ => reject p C D a.2) = f then (1 : ℂ) else 0)
  change ((J * F) * ρ * (J * F)ᴴ) (replaced p C D x) (replaced p C D y) = _
  rw [show (J * F) * ρ * (J * F)ᴴ = (J * (F * ρ * Fᴴ)) * Jᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
    Matrix.mul_conjTranspose_basisInclusion_apply_self, Matrix.basisInclusion_mul_apply_self]
  dsimp only [F]
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  by_cases hx : (fun _ => reject p C D x.2) = f <;>
    by_cases hy : (fun _ => reject p C D y.2) = f <;> simp [hx, hy]

/-- Addressed final instrument specialized to the two published probe codes. -/
noncomputable def publishedBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : DitWord I p) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  replacementBranch p R (zeroLabelCode α hα₀ d) (reedSolomon α (2 * d + 1)) f

end FTQCLean.AharonovBenOr.PairedReplacement

end
