/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatBath

/-!
# A noisy array circuit with a shared quantum environment

The check factories have a layer of local perturbations at each matching.
On the data side allow one perturbation per qubit before the first
contact and after every matching, including all idle qubits. These
perturbations can act on all of that qubit's partner arms. The bath can
be shared between locations in the same matching and across rounds.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve evolve_succ)
open PersistentEnv (Joint envBlock)
open scoped Kronecker MatrixOrder

namespace AtomArray.Transport.Cat.Bath

noncomputable section

open Contacts Amplitude
open Perturbations (Cut cell area address charge area_mono charged neighbors neighbors_subset
  bankIndex Raw read)

variable {J K Q V U E : Type} {s T n nx nz : ℕ} {η : ℝ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  [DecidableEq U] [DecidableEq E]

-- The physical register has a nested sum of data, tips, references and flags.
set_option synthInstance.maxSize 1024

section Timeline

variable {S : Finset U} {m l : FlatCircuit U} {N M : Quantum.Op U}

theorem first_fault (h : Interleaved S m M) (hn : N.IsSupportedOn S) :
    Interleaved S m (M * N) := by
  cases h with
  | nil h => exact .nil (h.mul hn)
  | gate h g =>
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    exact .gate (h.mul hn) g

theorem prepend (h : Closed S m) (g : Interleaved S l M) :
    Interleaved S (m ++ l) (M * zeroOp m) := by
  induction m with
  | nil => simpa only [List.nil_append, zeroOp_nil, Matrix.mul_one] using g
  | cons a m ih =>
    obtain ⟨b, rfl, _⟩ := h a List.mem_cons_self
    have hi := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.cons_append, zeroOp_gate, ← Matrix.mul_assoc]
    simpa only [Matrix.mul_one] using Interleaved.gate (g := b) (Matrix.isSupportedOn_one S) hi

theorem interleaved_layers (L : Fin n → FlatCircuit U) (H : Fin n → Quantum.Op U)
    (hl : Closed S (Cat.layers L)) (hh : ∀ t, (H t).IsSupportedOn S) :
    Interleaved S (Cat.layers L) (evolve fun t => H t * zeroOp (L t)) := by
  induction n with
  | zero => exact .nil (Matrix.isSupportedOn_one S)
  | succ n ih =>
    rw [layers_succ] at hl ⊢
    rw [evolve_succ, ← Matrix.mul_assoc]
    refine prepend (fun i hi => hl i (List.mem_append_left _ hi)) (first_fault ?_ (hh 0))
    exact ih _ _ (fun i hi => hl i (List.mem_append_right _ hi)) fun t => hh t.succ

/-- A separate perturbation layer at the entry and after each contact
matching. An empty ideal layer at the beginning indexes the entry. -/
def timeline {A : Matrix J Q F2} {B : Matrix K Q F2}
    (a : Ports A V) (b : Ports B V) (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz)) :
    Fin (nx + nz + 1) → FlatCircuit (Register J K Q V s) :=
  Fin.cons [] (Fin.append (Contacts.pulse a cx xArm false _) (Contacts.pulse b cz zArm true _))

variable {A : Matrix J Q F2} {B : Matrix K Q F2}
  (a : Ports A V) (b : Ports B V) (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz))

omit [Fintype V] in
theorem timeline_eq :
    Cat.layers (timeline (s := s) a b cx cz) = Contacts.circuit a b cx cz _ := by
  rw [layers_succ]
  simp only [timeline, Fin.cons_zero, Fin.cons_succ, List.nil_append]
  rw [layers, List.ofFn_add, List.flatten_append]
  simp only [Fin.append_left', Fin.append_right]
  rfl

omit [Fintype V] in
theorem timeline_unmeasured (t) : (timeline (s := s) a b cx cz t).numMeas = 0 := by
  cases t using Fin.cases with
  | zero => rfl
  | succ t =>
    rw [timeline, Fin.cons_succ]
    cases t using Fin.addCases with
    | left i => simp [Contacts.pulse, numMeas_controlled]
    | right i => simp [Contacts.pulse, numMeas_rydberg]

end Timeline

section Accounting

/-- The two types of elementary locations in a round. The number of
data cuts is independent of the number of rows. -/
abbrev Slot (J K Q V : Type) (s n : ℕ) :=
  (Cut s × Bool × Tips J K V) ⊕ (Fin n × Q)

/-- Collapse timing labels on each data qubit. Several marked times
on the same data qubit need only one charge in the decoder. -/
def forget : Fin T × Slot J K Q V s n → Fin T × Perturbations.Slot J K Q V s
  | (t, .inl u) => (t, .inl u)
  | (t, .inr (_, q)) => (t, .inr q)

def mark (v₀ : V) (l : Fin T × Slot J K Q V s n) : Site J K Q V (s + 1) T :=
  Perturbations.mark v₀ (forget l)

omit [DecidableEq V] in
theorem size (v₀ : V) (i : Node J K Q T) :
    #(Quantum.near (mark (s := s) (n := n) v₀) i) ≤
      max ((s + 2) * 2 * Fintype.card V) n := by
  classical
  let f := mark (J := J) (K := K) (Q := Q) (s := s) (n := n) (T := T) v₀
  by_cases h : ∃ q, i.2 = Sum.inr (Sum.inl q)
  · obtain ⟨q, hq⟩ := h
    have hh : Quantum.near f i ⊆ univ.image (fun t => (i.1, Sum.inr (t, q))) := by
      rintro ⟨t, l⟩ hl
      have he := (Quantum.mem_near _).mp hl
      rw [← Prod.eta i, hq] at he
      rcases l with x | ⟨u,r⟩
      · change (t, bankIndex Q (address (charge x.1 x.2)).1) = _ at he
        cases h : (address (charge x.1 x.2)).1 <;> simp [h, bankIndex] at he
      · change (t, Sum.inr (Sum.inl r)) = _ at he
        refine mem_image.mpr ⟨u, mem_univ _, ?_⟩
        simp at he
        simp [he.1, he.2]
    refine le_max_of_le_right ((card_le_card hh).trans (card_image_le.trans ?_))
    simp
  · refine le_max_of_le_left ((card_le_card_of_injOn forget ?_ ?_).trans
      (Perturbations.size (s := s) v₀ i))
    · exact fun l hl => (Quantum.mem_near _).mpr ((Quantum.mem_near f).mp hl)
    · have hx {t : Fin T} {u : Fin n} {q : Q} (hl : (t, Sum.inr (u, q)) ∈ Quantum.near f i) :
          False := h ⟨q, (congrArg Prod.snd ((Quantum.mem_near _).mp hl)).symm⟩
      rintro ⟨t, x | ⟨u,q⟩⟩ ha ⟨t', y | ⟨u',q'⟩⟩ hb he
      · simpa [forget] using he
      · exact (hx hb).elim
      · exact (hx ha).elim
      · exact (hx ha).elim

end Accounting

variable {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}

/-- One joint perturbation per elementary location. The order within
each cut is arbitrary. No factorization of the bath is assumed. -/
structure Errors (D : Quantum.Design C J K V (s + 1))
    (E : Type) [Fintype E] [DecidableEq E] (n : ℕ) (η : ℝ) where
  cat : ∀ c : Cut s, PersistentEnv.Layer (cell (Batch.parallel (J ⊕ K) D.p) c) E η
  data : Fin n → PersistentEnv.Layer (neighbors D) E η

namespace Errors

variable (P : Errors D E (nx + nz + 1) η) (τ : Perm (Fin s))
  (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

def pre (a : Slot J K Q V s (nx + nz + 1) → Mode) (c : Cut s) :=
  (P.cat c).eval (fun i => a (.inl (c,i)))

def post (a : Slot J K Q V s (nx + nz + 1) → Mode) :=
  execute (timeline D.a D.b cx cz) fun t => (P.data t).eval fun q => a (.inr (t,q))

/-- Simultaneous raw readout of both cat banks after the noisy contacts. -/
def row (a : Slot J K Q V s (nx + nz + 1) → Mode) (y : Raw J K V s) :=
  instrument (factory (Batch.parallel (J ⊕ K) D.p) τ (P.pre a)) (P.post cx cz a) y

theorem probability (a : Slot J K Q V s (nx + nz + 1) → Mode) (v : (Q → F2) × E → ℂ) :
    MassBound (a = fun _ => .actual) (mass fun y => P.row τ cx cz a y *ᵥ v) (star v ⬝ᵥ v) := by
  let p := Batch.parallel (J ⊕ K) D.p
  obtain ⟨hf, hf'⟩ := execute_gram (full := a = fun _ => .actual)
    (fun t => gate p τ (finSuccEquiv (s + 1) t))
    (fun t => P.pre a (finSuccEquiv (s + 1) t)) (fun t => gate_unmeasured _ _ _)
    (fun t => (P.cat _).gram _) (fun h t => by subst a; exact (P.cat _).full)
  obtain ⟨hm,hm'⟩ := execute_gram (full := a = fun _ => .actual)
    (timeline D.a D.b cx cz) (fun t => (P.data t).eval fun q => a (.inr (t,q)))
    (timeline_unmeasured _ _ _ _) (fun t => (P.data t).gram _)
    (fun h t => by subst a; exact (P.data t).full)
  exact instrument_bound _ _ hf hf' hm hm' v

theorem split (y : Raw J K V s) : Expands (fun a => P.row τ cx cz a y) η := by
  let p := Batch.parallel (J ⊕ K) D.p
  let e := finSuccEquiv (s + 1)
  rintro (⟨c, i⟩ | u) a ha
  · have hm (m) : P.post cx cz (a m) = P.post cx cz (a .actual) := by
      have he (t) : (fun q => a m (.inr (t,q))) = fun q => a .actual (.inr (t,q)) :=
        funext fun q => ha.away _ (by simp) _
      simp_rw [post, he]
    simp_rw [row, hm]
    apply instrument_first
    apply execute_split (fun t => gate p τ (e t)) (fun t => (P.cat (e t)).eval)
      (fun t => (P.cat _).expands) (e.symm c, i) (fun m u => a m (.inl (e u.1, u.2)))
    constructor
    · intro m
      change a m (.inl (e (e.symm c), i)) = m
      rw [Equiv.apply_symm_apply, ha.here]
    · rintro ⟨t,j⟩ h
      refine ha.away _ ?_
      simpa only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, ← Equiv.eq_symm_apply] using h
  · have hf (m) : P.pre (a m) = P.pre (a .actual) := by
      funext c
      have he : (fun i => a m (.inl (c,i))) = fun i => a .actual (.inl (c,i)) :=
        funext fun i => ha.away _ (by simp) _
      rw [pre, pre, he]
    simp_rw [row, hf]
    apply instrument_second
    apply execute_split (timeline D.a D.b cx cz) (fun t => (P.data t).eval)
      (fun t => (P.data t).expands) u (fun m i => a m (.inr i))
    exact ⟨ha.here, fun j hj => ha.away _ (by simp [hj])⟩

/-- Each exact substitution obeys the physical support constraints,
even though paths through the bath can change at every matching. -/
theorem valid (hτ : ∀ j, τ j ≠ j) (v₀ : V)
    (F : Finset (Fin T × Slot J K Q V s (nx + nz + 1)))
    (y : Fin T → Raw J K V s) (t : Fin T) (i j : E) :
    ((read y).round (F.image (mark v₀)) t).allows D.p D.a D.b
      (envBlock (P.row τ cx cz (fun u => pattern univ F (t, u)) (y t)) i j) := by
  let a := fun u => pattern univ F (t, u)
  let z := (read y).round (F.image (mark v₀)) t
  have h (l) (hl : a l ≠ .ideal) : mark v₀ (t, l) ∈ F.image (mark v₀) := by
    refine mem_image_of_mem _ ?_
    by_contra he
    exact hl (by simp [a, pattern, he])
  apply allows_instrument D.p τ D.a D.b cx cz hτ (P := P.pre a)
    (M := P.post cx cz a) (y := y t) _ _
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro c r l
    apply (P.cat c).block_support
    intro u hu
    exact area_mono _ (singleton_subset_iff.mpr
      (charged (o := read y) (charge c u) (h (.inl (c, u)) hu))) c
  · intro r l
    let Z := region D.a D.b z.ok (Record (Tips J K V) s)
    apply execute_blocks _ _ (fun _ => Z)
    · intro x r l
      apply (P.data x).block_support
      intro q hq
      apply neighbors_subset
      intro hok
      have ha : Sum.inl v₀ ∈ localSet (F.image (mark v₀)) (t, Sum.inr (Sum.inl q)) :=
        mem_localSet.mpr (h (.inr (x,q)) hq)
      exact notMem_empty _ (hok ▸ ha)
    · intro H hH
      apply Submodule.subset_span
      have hc := closed_circuit D.a D.b cx cz z.ok (R := Record (Tips J K V) s)
      rw [← timeline_eq] at hc
      have hi := interleaved_layers _ H hc hH
      rw [timeline_eq] at hi
      exact hi

end Errors

variable (P : Fin T → Errors D E (nx + nz + 1) η) (ξ : E → ℂ) (τ : Perm (Fin s))
  (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

/-- Accumulate the measured records while retaining the same bath. -/
def process (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ j, τ j ≠ j) (v₀ : V) :
    Quantum.Process D T (Fin T × Slot J K Q V s (nx + nz + 1))
      ((Fin T → Raw J K V s) × E) η :=
  Quantum.Process.ofMemory ξ hξ (mark v₀) read (fun t => (P t).row τ cx cz)
    (fun t => (P t).split τ cx cz) (fun t => (P t).probability τ cx cz)
    (fun F y t => (P t).valid τ cx cz hτ v₀ F y t)

/-- The actual matrix for each measured history and final bath component.
Only the final partial trace uses the latter index. -/
def run (y : (Fin T → Raw J K V s) × E) :=
  PersistentEnv.exit ξ y.2 (evolve fun t => (P t).row τ cx cz (fun _ => .actual) (y.1 t))

def corrected (y : Quantum.Process.Outcome J K ((Fin T → Raw J K V s) × E)) :=
  D.recovery (read y.1.1) y.2 * run P ξ τ cx cz y.1

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Discard the measured records and bath after ideal terminal recovery. -/
def output (ψ : (Q → F2) × A → ℂ) :=
  ∑ y, vecMulVec (ClusterChannels.act (corrected P ξ τ cx cz y) ψ)
    (star (ClusterChannels.act (corrected P ξ τ cx cz y) ψ))

/-- **Physical coherent threshold with a persistent bath.** At fixed check
weights and column bounds, the budget is independent of code and bath
dimension, and the error is exponentially suppressed in code distance
when the spacetime volume is sufficiently small. -/
theorem traceDistance_le_sectors [Nonempty V] (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ j, τ j ≠ j)
    {ψ : (Q → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {w c d : ℕ} {u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w c c)
      (max ((s + 2) * 2 * Fintype.card V) (nx + nz + 1)) 1 u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (output P ξ τ cx cz ψ) ≤
      3 * (Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (process P ξ τ cx cz hξ hτ v).traceDistance_le_sectors hd hwA hwB hcA hcB
    (size v) hψ hc hu hu' hb hz hz' hη ha

/-- Measure each data qubit in Z at the end, compute the logical bit
label classically, and keep the reference. -/
def destructive (ψ : (Q → F2) × A → ℂ) :=
  ∑ y : (Fin T → Raw J K V s) × E, Quantum.observe (D.readZ (read y.1))
    (ClusterChannels.act (run P ξ τ cx cz y) ψ)

/-- Destructive logical Z readout. This experiment has no ideal
terminal stabilizer measurement and requires only X distance. -/
theorem destructive_distance [Nonempty V] (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ j, τ j ≠ j)
    {ψ : (Q → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {w w' c c' d : ℕ} {u z b : ℝ} (hd : C.XDistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w')
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c')
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w' c c')
      (max ((s + 2) * 2 * Fintype.card V) (nx + nz + 1)) 1 u b * z) :
    traceDistance (destructive P ξ τ cx cz ψ) (Quantum.observe (Quantum.label C) ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (process P ξ τ cx cz hξ hτ v).destructive_distance hd hwA hwB hcA hcB
    (size v) hψ hc hu hu' hb hz hz' hη ha

end

end AtomArray.Transport.Cat.Bath
