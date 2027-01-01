/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PermutationCat.Destructive
import FTQCLean.Machine.Transport.Cat.Amplitude

/-!
# A gate-strength threshold for noisy permutation-cat rounds

There are two elementary unitary perturbations per arm at the Bell
cut and each comparison cut. The two slots at a comparison pay for the
reference and output operations respectively. The reference perturbation
can act jointly on that reference and any of its own flags. During the
contact part each data atom and its incident arms can suffer a joint
unitary perturbation. All these operations may vary between rounds.

Only their supports, unitarity and operator-norm deviations are given.
The output state is computed from the actual gates. Fault paths, exact
local amplitude masks and normalization are consequences.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks

namespace AtomArray.Transport.Cat.Perturbations

open Contacts Amplitude
open scoped MatrixOrder

noncomputable section

variable {J K Q V U : Type} {s T nx nz : ℕ}

abbrev Cut (s : ℕ) := Option (Fin (s + 1))

/-- Factory slots and data-contact slots of one round. -/
abbrev Slot (J K Q V : Type) (s : ℕ) :=
  (Cut s × Bool × Tips J K V) ⊕ Q

abbrev Raw (J K V : Type) (s : ℕ) := W (Tips J K V) s → F2

/-- Reference operators at a pulse, and both perturbations at a Bell
site, share a reference charge. Each output pulse has its own charge. -/
def charge : Cut s → Bool × U → Loc U (s + 1)
  | some j, (true, u) => .inr (j, u)
  | _, (_, u) => .inl u

/-- Return to the individual row's labeling of the charges. -/
def address : Loc (Tips J K V) (s + 1) → (J ⊕ K) × Loc V (s + 1)
  | .inl (i, v) => (i, .inl v)
  | .inr (j, i, v) => (i, .inr (j, v))

def bankIndex (Q : Type) : J ⊕ K → J ⊕ Q ⊕ K
  | .inl j => .inl j
  | .inr k => .inr (.inr k)

/-- Each data charge uses one fixed tag, irrespective of the number
of incident arms. -/
def mark (v₀ : V) : Fin T × Slot J K Q V s → Site J K Q V (s + 1) T
  | (t, .inl (c, i)) =>
    let x := address (charge c i)
    ((t, bankIndex Q x.1), x.2)
  | (t, .inr q) => ((t, .inr (.inl q)), .inl v₀)

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]

omit [DecidableEq V] in
/-- A bound on the number of elementary locations in one spacetime
gadget. It depends only on the width and number of matchings. -/
theorem size (v₀ : V) (i : Node J K Q T) :
    #(Quantum.near (mark (s := s) v₀) i) ≤ (s + 2) * 2 * Fintype.card V := by
  let f : Fin T × Slot J K Q V s → Cut s × Bool × V
    | (_, .inl (c, b, _, v)) => (c, b, v)
    | (_, .inr _) => (none, false, v₀)
  have hi : Set.InjOn f ↑(Quantum.near (mark (s := s) v₀) i) := by
    rintro ⟨t, x⟩ hx ⟨t', y⟩ hy he
    have hh := ((Quantum.mem_near _).mp hx).trans ((Quantum.mem_near _).mp hy).symm
    have addr (c : Cut s) (b : Bool) (j : J ⊕ K) (v : V) :
        (address (charge c (b, j, v))).1 = j := by
      cases c <;> cases b <;> rfl
    rcases x with ⟨c, b, j | k, v⟩ | q <;> rcases y with ⟨c', b', j' | k', v'⟩ | q' <;>
      simp [mark, addr, bankIndex, f] at hh he ⊢ <;> grind
  have h := card_le_card_of_injOn f (fun _ _ => mem_univ _) hi
  simpa [Cut, Fintype.card_option, mul_assoc] using h

section Region

variable [Fintype U] [DecidableEq U] (p : Fin (s + 1) → Perm U)

/-- The authorized wires at one fault cut. -/
def area (c : Cut s) (F : Finset (Loc U (s + 1))) : Finset (W U s) :=
  match c with
  | none => initialSites F
  | some j => sites p F j

def cell (c : Cut s) (i : Bool × U) : Finset (W U s) := area p c {charge c i}

theorem area_mono {F G : Finset (Loc U (s + 1))} (h : F ⊆ G) (c : Cut s) :
    area p c F ⊆ area p c G := by
  classical
  cases c with
  | none =>
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hx).2⟩
  | some j =>
    intro x hx
    rw [area, sites, mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases x with i | i | ⟨k, i⟩
    · exact h hx.2
    · exact Or.imp (fun a => h a) (fun a => ⟨a.1, h a.2⟩) hx.2
    · exact Or.imp (fun a => h a) (fun a => h a) hx.2

end Region

section Support

set_option synthInstance.maxSize 1024

variable {C : CSSCode Q} (D : Quantum.Design C J K V (s + 1))
  {o : Quantum.Record J K V (s + 1) T} {F : Finset (Site J K Q V (s + 1) T)}
  {t : Fin T}

omit [Fintype Q] [DecidableEq Q] [DecidableEq J] [DecidableEq K] in
theorem charged (x : Loc (Tips J K V) (s + 1))
    (h : ((t, bankIndex Q (address x).1), (address x).2) ∈ F) :
    let c := o.round F t
    x ∈ Batch.faults (Sum.elim c.x.faults c.z.faults) := by
  classical
  dsimp only
  rw [Batch.faults, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases x with ⟨j | k, v⟩ | ⟨i, j | k, v⟩ <;> exact mem_localSet.mpr h

def neighbors (q : Q) : Finset (Register J K Q V s) :=
  region D.a D.b (fun u => u ≠ q) _

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
theorem neighbors_subset {q : Q} {ok : Q → Prop} (h : ¬ ok q) :
    neighbors D q ⊆ region D.a D.b ok _ := by
  intro w hw
  rcases w with u | ⟨j | k, v⟩ | i
  · rw [neighbors, mem_data, not_not] at hw
    exact (mem_data _).mpr (hw.symm ▸ h)
  · rw [neighbors, mem_x] at hw
    obtain ⟨u, hu, hi, hn⟩ := hw
    exact (mem_x _ _).mpr ⟨u, hu, hi, (not_not.mp hn).symm ▸ h⟩
  · rw [neighbors, mem_z] at hw
    obtain ⟨u, hu, hi, hn⟩ := hw
    exact (mem_z _ _).mpr ⟨u, hu, hi, (not_not.mp hn).symm ▸ h⟩
  · exact (flag_notMem _ hw).elim

end Support

section Contact

variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}
  {m : FlatCircuit I} {U M : QubitOp I}

theorem end_fault (h : Interleaved S m U) (hm : M.IsSupportedOn S) :
    Interleaved S m (M * U) := by
  induction h with
  | nil h => exact .nil (hm.mul h)
  | gate hn _ ih =>
    rw [← Matrix.mul_assoc]
    exact .gate hn ih

end Contact

-- The full register uses nested pairs of controls and reference flags.
set_option synthInstance.maxSize 1024

variable {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)} {η : ℝ}

/-- A local microscopic error model. The order within each cut is part
of the implementation. Overlapping perturbations need not commute. -/
structure Errors (D : Quantum.Design C J K V (s + 1)) (η : ℝ) where
  factory : ∀ c : Cut s, Layer (cell (Batch.parallel (J ⊕ K) D.p) c) η
  data : Layer (neighbors D) η

/-- The actual measurement results supply the flags and row parities. -/
def read (y : Fin T → Raw J K V s) : Quantum.Record J K V (s + 1) T where
  x t j := Batch.flags (fun i => y t (.inr i)) (.inl j)
  z t k := Batch.flags (fun i => y t (.inr i)) (.inr k)
  mx t j := Batch.report (fun i => y t (.inl i)) (.inl j)
  mz t k := Batch.report (fun i => y t (.inl i)) (.inr k)

namespace Errors

variable (E : Errors D η) (τ : Perm (Fin s))
  (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

def op (a : Slot J K Q V s → Mode) (c : Cut s) :=
  (E.factory c).eval (fun i => a (.inl (c, i)))

def pre (a : Slot J K Q V s → Mode) : Faults (Tips J K V) s where
  init := E.op a none
  step j := E.op a (some j)

def post (a : Slot J K Q V s → Mode) :=
  E.data.eval (fun q => a (.inr q)) * zeroOp (Contacts.circuit D.a D.b cx cz _)

def row (a : Slot J K Q V s → Mode) (y : Raw J K V s) :=
  Contacts.branch D.p τ (E.pre a) (E.post cx cz a) (fun i => y (.inl i)) (fun i => y (.inr i))

theorem probability (a : Slot J K Q V s → Mode) (v : (Q → F2) → ℂ) :
    Quantum.MassBound (a = fun _ => .actual) (mass fun y => E.row τ cx cz a y *ᵥ v)
      (star v ⬝ᵥ v) := by
  let p := Batch.parallel (J ⊕ K) D.p
  have hx := bound_prepared p τ (E.pre a) (full := a = fun _ => .actual)
    ((E.factory none).gram _) (fun h => by subst a; exact (E.factory none).full)
    (fun j => (E.factory (some j)).gram _)
    (fun h j => by subst a; exact (E.factory (some j)).full)
  let M := Contacts.circuit D.a D.b cx cz (Record (Tips J K V) s)
  have hg : (zeroOp M)ᴴ * zeroOp M = 1 :=
    gram_zeroOp M (Contacts.numMeas_circuit _ _ _ _)
  apply bound_contract (E.post cx cz a) _ v hx
  · exact gram_mul_le (E.data.gram _) hg.le
  · intro ha
    subst a
    rw [post, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (E.data.eval _)ᴴ, E.data.full, Matrix.one_mul]
    exact hg

theorem split (y : Raw J K V s) : Expands (fun a => E.row τ cx cz a y) η := by
  rintro (⟨c, i⟩ | q) a ha
  · have hm (m : Mode) : E.post cx cz (a m) = E.post cx cz (a .actual) := by
      have hb : (fun q => a m (.inr q)) = fun q => a .actual (.inr q) :=
        funext fun q => ha.away _ (by simp) m
      rw [post, post, hb]
    have hc : Split (fun m => E.op (a m) c) η := by
      apply (E.factory c).expands i (fun m u => a m (.inl (c, u)))
      refine ⟨ha.here, fun j hj => ha.away _ (by simp [hj])⟩
    have hh (c' : Cut s) (h : c' ≠ c) (m) : E.op (a m) c' = E.op (a .actual) c' := by
      have hb : (fun i => a m (.inl (c', i))) = fun i => a .actual (.inl (c', i)) :=
        funext fun i => ha.away _ (by simp [h]) m
      rw [op, op, hb]
    let p := Batch.parallel (J ⊕ K) D.p
    have hv : Split (fun m => prepared p τ (E.pre (a m))) η := by
      cases c with
      | none =>
        have hf (m) : (E.pre (a m)).step = (E.pre (a .actual)).step :=
          funext fun j => hh (some j) (by simp) m
        simp_rw [prepared, hf]
        apply cascade_input
        simp only [pre]
        rw [Split] at hc ⊢
        rw [hc, add_mulVec, smul_mulVec]
      | some j =>
        have hf (m) : (E.pre (a m)).init = (E.pre (a .actual)).init := hh none (by simp) m
        simp_rw [prepared, hf]
        exact cascade_step _ (fun m => (E.pre (a m)).step) (j := j) hc
          (fun k hk => hh _ (by simpa using hk)) _
    simp_rw [row, hm, Contacts.branch]
    exact prepared_split _ _ _ hv
  · have hc (m : Mode) : E.pre (a m) = E.pre (a .actual) := by
      have h (c : Cut s) : E.op (a m) c = E.op (a .actual) c := by
        have hb : (fun i => a m (.inl (c, i))) = fun i => a .actual (.inl (c, i)) :=
          funext fun i => ha.away _ (by simp) m
        rw [op, op, hb]
      simp_rw [pre, h]
    have he := E.data.expands q (fun m i => a m (.inr i))
      ⟨ha.here, fun i hi => ha.away _ (by simp [hi])⟩
    simp_rw [row, hc, Contacts.branch]
    exact contract_split _ _ _ (he.right _)

/-- In the exact fault expansion only the specified locations carry
a nonidentity operator. This implication uses the same tagging as the
two-sided amplitude estimate. -/
theorem valid (hτ : ∀ j, τ j ≠ j) (v₀ : V)
    (F : Finset (Fin T × Slot J K Q V s)) (y : Fin T → Raw J K V s) (t : Fin T) :
    ((read y).round (F.image (mark v₀)) t).allows D.p D.a D.b
      (E.row τ cx cz (fun i => pattern univ F (t, i)) (y t)) := by
  let a := fun i => pattern univ F (t, i)
  let z := (read y).round (F.image (mark v₀)) t
  let G := Batch.faults (Sum.elim z.x.faults z.z.faults)
  let p := Batch.parallel (J ⊕ K) D.p
  have h (l) (hl : a l ≠ .ideal) : mark v₀ (t, l) ∈ F.image (mark v₀) := by
    refine mem_image_of_mem _ ?_
    by_contra he
    exact hl (by simp [a, pattern, he])
  have hg (c : Cut s) : (E.op a c).IsSupportedOn (area p c G) := by
    apply (E.factory c).support
    intro i hi
    exact area_mono p (singleton_subset_iff.mpr
      (charged (o := read y) (charge c i) (h (.inl (c, i)) hi))) c
  have he : Supported p G (E.pre a) := ⟨hg none, fun j => hg (some j)⟩
  have hq : (E.data.eval (fun q => a (.inr q))).IsSupportedOn
      (region D.a D.b z.ok (Record (Tips J K V) s)) := by
    apply E.data.support
    intro q hq
    apply neighbors_subset
    intro hok
    have ha : Sum.inl v₀ ∈ localSet (F.image (mark v₀)) (t, Sum.inr (Sum.inl q)) :=
      mem_localSet.mpr (h (.inr q) hq)
    exact notMem_empty _ (hok ▸ ha)
  exact Contacts.allows D.p τ D.a D.b cx cz hτ he
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    (end_fault (closed_circuit D.a D.b cx cz z.ok).ideal hq)

end Errors

variable (E : Fin T → Errors D η) (τ : Perm (Fin s))
  (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

/-- The same circuit with prescribed choices at the elementary slots. -/
def process (hτ : ∀ j, τ j ≠ j) (v₀ : V) :
    Quantum.Process D T (Fin T × Slot J K Q V s) (Fin T → Raw J K V s) η :=
  Quantum.Process.ofRounds (mark v₀) read (fun t => (E t).row τ cx cz)
    (fun t => (E t).split τ cx cz) (fun t => (E t).probability τ cx cz)
    (fun F y t => (E t).valid τ cx cz hτ v₀ F y t)

/-- Physical branch followed by ideal terminal recovery. All elementary
operations are the supplied unitaries. There is no fault pattern here. -/
def corrected (y : Quantum.Process.Outcome J K (Fin T → Raw J K V s)) :=
  D.recovery (read y.1) y.2 * Quantum.evolve
    (fun t => (E t).row τ cx cz (fun _ => .actual) (y.1 t))

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The state after discarding the readout register, with the data
still entangled with the reference. -/
def output (ψ : (Q → F2) × A → ℂ) :=
  ∑ y, vecMulVec (ClusterChannels.act (corrected E τ cx cz y) ψ)
    (star (ClusterChannels.act (corrected E τ cx cz y) ψ))

/-- **Explicit circuit threshold for local coherent perturbations.**
Every specified elementary perturbation has operator norm distance at
most `η` from identity. The starting data are encoded, ancillas are fresh
each round and terminal syndrome recovery is ideal. No additional local
stochastic, normalization or amplitude mask hypothesis is required. -/
theorem traceDistance_le [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    {ψ : (Q → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {w c d : ℕ} {u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ Quantum.pairBudget (2 * degree w w c c)
      ((s + 2) * 2 * Fintype.card V) u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (output E τ cx cz ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (process E τ cx cz hτ v).traceDistance_le hd hwA hwB hcA hcB (size v) hψ hc
    hu hu' hb hz hz' hη ha

/-- **Sharper physical bound by separating the CSS tests.** A factor
three in the final trace estimate buys inverse-degree exponent `3/2`
on the single-sector graph. The implementation is unchanged. -/
theorem traceDistance_le_sectors [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    {ψ : (Q → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {w c d : ℕ} {u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w c c)
      ((s + 2) * 2 * Fintype.card V) 1 u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (output E τ cx cz ψ) ≤
      3 * (Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (process E τ cx cz hτ v).traceDistance_le_sectors hd hwA hwB hcA hcB (size v) hψ hc
    hu hu' hb hz hz' hη ha

/-- Raw shots are retained only to compute the final classical answer.
No stabilizer measurement is performed after the last noisy round. -/
def destructive (ψ : (Q → F2) × A → ℂ) :=
  ∑ y : Fin T → Raw J K V s, Quantum.observe (D.readZ (read y))
    (ClusterChannels.act (Quantum.evolve
      (fun t => (E t).row τ cx cz (fun _ => .actual) (y t))) ψ)

/-- Logical Z readout using only the data bits and the transcript.
The trace distance compares the whole classical-quantum state, including
the reference, under the same elementary perturbations as the memory.
The terminal bit measurements themselves are ideal. -/
theorem destructive_distance [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    {ψ : (Q → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {w w' c c' d : ℕ} {u z b : ℝ} (hd : C.XDistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w')
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c')
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w' c c')
      ((s + 2) * 2 * Fintype.card V) 1 u b * z) :
    traceDistance (destructive E τ cx cz ψ) (Quantum.observe (Quantum.label C) ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (process E τ cx cz hτ v).destructive_distance hd hwA hwB hcA hcB (size v) hψ hc
    hu hu' hb hz hz' hη ha

end

end AtomArray.Transport.Cat.Perturbations
