/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatCells

/-!
# Refining array rounds into timed noisy substeps

Every matching can be split into any sequence of moments in the order
emitted by its implementation. Empty moments are allowed, so movement
and waiting can create additional locations without changing the ideal
circuit. At every substep an error can act on each cell and a common
quantum environment. All data and all check qubits are present.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve evolve_succ)
open PersistentEnv (Joint envBlock envBlock_mul envBlock_kronecker_one_mul)
open scoped Kronecker MatrixOrder

namespace AtomArray.Transport.Cat.Timeline

noncomputable section

open Contacts
open Perturbations (Cut Raw)
open Spectators (errorsAt)
open Cat.Cells

variable {J K Q U V E R : Type} {s T n nx nz : ℕ}
  [Fintype Q] [Fintype U] [Fintype E] [Fintype R]
  [DecidableEq Q] [DecidableEq U] [DecidableEq E] [DecidableEq R]
  {η : ℝ} {full : Prop}

section Shot

/-- Resolve the final computational-basis readout and discard the
measured ancillary wires. -/
def select (Q : Type) [Fintype Q] [DecidableEq Q] (y : U → F2) :
    Matrix (Q → F2) (Q ⊕ U → F2) ℂ :=
  Matrix.of fun d w => if Sum.elim d y = w then 1 else 0

theorem select_mulVec (y : U → F2) (v : (Q ⊕ U → F2) → ℂ) (d : Q → F2) :
    (select Q y *ᵥ v) d = v (Sum.elim d y) := by
  simp [select, mulVec, dotProduct, ite_mul]

theorem select_hadamards (y : U ⊕ R → F2) :
    select Q y * zeroOp (hadamards (xSites Q U R)) =
      Bath.acquire Q (fun i => y (.inl i)) (fun i => y (.inr i)) := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec,
    Bath.acquire_mulVec]
  funext d
  rw [select_mulVec, ← xSites_measure]
  have he : Sum.elim d y = wires d (fun i => y (.inl i)) (fun i => y (.inr i)) := by
    funext i
    rcases i with i | i | i <;> rfl
  rw [he]

theorem select_apply (y : U → F2) (v : (Q ⊕ U → F2) × E → ℂ) (d : Q → F2) (i : E) :
    ((select Q y ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) (d,i) = v (Sum.elim d y,i) := by
  simp [select, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

theorem select_mass (w : (Q ⊕ U → F2) × E → ℂ) :
    mass (fun y : U → F2 => (select Q y ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w) =
      star w ⬝ᵥ w := by
  simp only [mass, dotProduct, Fintype.sum_prod_type, Pi.star_apply, select_apply]
  rw [sum_comm, ← (sumArrowEquivProdArrow Q U F2).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Single measured branch on data and bath, starting with zeroed ancillas. -/
def shot (y : U → F2) : Joint (Q ⊕ U) E →ₗ[ℂ] Joint Q E :=
  PersistentEnv.sandwich (select Q y ⊗ₖ 1) (Bath.prepare Q 1)

theorem shot_bound {M : Joint (Q ⊕ U) E} (hm : Mᴴ * M ≤ 1) (he : full → Mᴴ * M = 1)
    (v : (Q → F2) × E → ℂ) :
    MassBound full (mass fun y => shot y M *ᵥ v) (star v ⬝ᵥ v) := by
  simp only [shot, PersistentEnv.sandwich, LinearMap.coe_mk, AddHom.coe_mk,
    ← mulVec_mulVec]
  rw [select_mass]
  exact (MassBound.gram hm he _).trans
    (Bath.prepare_bound (1 : Joint U E) (by simp) (by simp) v)

theorem block_shot (M : Joint (Q ⊕ U) E) (y : U → F2) (i j : E) :
    envBlock (shot y M) i j =
      select Q y * (envBlock M i j * Bath.attach Q 1) := by
  have he (k : E) : envBlock (Bath.prepare Q (1 : Joint U E)) k j =
      if k = j then Bath.attach Q 1 else 0 := by
    rw [Bath.block_prepare, ← one_kronecker_one, PersistentEnv.envBlock_kronecker]
    simp [Matrix.one_apply, ite_smul, apply_ite (Bath.attach Q)]
  change envBlock ((select Q y ⊗ₖ 1) * M * Bath.prepare Q 1) i j = _
  rw [Matrix.mul_assoc, envBlock_kronecker_one_mul, envBlock_mul]
  rw [Finset.sum_eq_single_of_mem j (mem_univ _) (fun k _ h => by simp [he, h])]
  simp [he]

end Shot

section Moments

theorem execute_supported (L : Fin n → FlatCircuit U) (P : Fin n → Joint U E)
    {S : Finset U} {m : FlatCircuit U} (hm : Cat.layers L = m) (hc : Closed S m)
    (hs : ∀ t i j, (envBlock (P t) i j).IsSupportedOn S) (i j : E) :
    envBlock (Bath.execute L P) i j ∈ Submodule.span ℂ (errorsAt S m) := by
  subst m
  refine Bath.execute_blocks L P (fun _ => S) hs ?_ i j
  intro H hh
  exact Submodule.subset_span ((Bath.interleaved_layers L H hc hh).collect hc)

theorem moment_unmeasured (L : Fin n → FlatCircuit U) {S : Finset U}
    {m : FlatCircuit U} (hm : Cat.layers L = m) (hc : Closed S m)
    (t : Fin n) : (L t).numMeas = 0 := by
  have h : Closed S (L t) := by
    intro i hi
    apply hc
    rw [← hm, layers]
    exact List.mem_flatten.mpr ⟨L t, List.mem_ofFn.mpr ⟨t,rfl⟩, hi⟩
  generalize L t = l at h ⊢
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨g,rfl,_⟩ := h _ List.mem_cons_self
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem evolve_gram {I : Type} [Fintype I] [DecidableEq I]
    (P : Fin n → Matrix I I ℂ)
    (h : ∀ t, (P t)ᴴ * P t ≤ 1 ∧ (full → (P t)ᴴ * P t = 1)) :
    (evolve P)ᴴ * evolve P ≤ 1 ∧ (full → (evolve P)ᴴ * evolve P = 1) := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    obtain ⟨hl,he⟩ := ih (fun t => P t.succ) (fun t => h t.succ)
    rw [evolve_succ]
    exact ⟨gram_mul_le hl (h 0).1, fun g => Bath.gram_mul (he g) ((h 0).2 g)⟩

end Moments

-- Full typeclass synthesis for matrices on the complete physical register.
set_option synthInstance.maxSize 1024

variable [Fintype J] [Fintype K] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq V]
  {C : CSSCode Q} (D : Quantum.Design C J K V (s + 1))
  (τ : Perm (Fin s)) (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

section Refine

variable (c : Quantum.Round J K Q V (s + 1)) (y : Raw J K V s)

def charges := Batch.faults (Sum.elim c.x.faults c.z.faults)

/-- A single trajectory of system operators consistent with the
specified marked cells is a valid decoder response. -/
theorem system (hτ : ∀ j, τ j ≠ j)
    (hr : Batch.Reports c D.A D.B (fun i => y (.inr i)) (fun i => y (.inl i)))
    (L : Fin (s + 3) → Quantum.Op (Register J K Q V s))
    (hl : ∀ t, L t ∈ errorsAt (marked D (charges c) c.ok t) (gates D τ cx cz t)) :
    c.allows D.p D.a D.b (select Q y * evolve L * Bath.attach Q 1) := by
  let G := charges c
  have hp : (evolve fun t : Fin (s + 2) => L t.castSucc) ∈
      Spectators.prepares (Batch.parallel (J ⊕ K) D.p) τ G (damaged c.ok) := by
    apply Spectators.prep_support _ _ hτ
    intro t
    have h := hl t.castSucc
    rw [marked, Fin.snoc_castSucc, gates, Fin.snoc_castSucc] at h
    obtain ⟨H,hH,he⟩ := h
    refine ⟨H,hH.mono ?_,he⟩
    rintro (q | w) h
    · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp h)
    · exact inr_mem_disjSum.mpr (inside_subset _ _ _ (inr_mem_disjSum.mp h))
  have hi := hl (Fin.last (s + 2))
  rw [marked, Fin.snoc_last, gates, Fin.snoc_last, finish] at hi
  obtain ⟨N,hn,he⟩ := hi
  obtain ⟨R,hR,hN⟩ := Spectators.pull
    (closed_hadamards _ (xSites Q (Tips J K V) (Record (Tips J K V) s))) hn
  rw [Spectators.evolve_last, he, zeroOp_append, ← Matrix.mul_assoc N, hN,
    Matrix.mul_assoc _ R, ← Matrix.mul_assoc (select Q y),
    ← Matrix.mul_assoc (select Q y), select_hadamards, Matrix.mul_assoc (Bath.acquire _ _ _),
    Matrix.mul_assoc (Bath.acquire _ _ _)]
  refine Spectators.allows D.p τ D.a D.b cx cz hτ ?_ ?_ (separate D G c.ok)
    (closed_post D G c.ok cx cz) hp (Submodule.subset_span ⟨_,hR,rfl⟩) hr
  · rintro (q | w) h
    · exact (mem_data _).mpr ((mem_damaged _ _).mp (inl_mem_disjSum.mp h))
    · simp at h
  · exact Subset.trans inter_subset_left (inside_subset _ _ _)

/-- Keep the bath through every time interval. A path is selected
only inside a subspace argument, never by a physical measurement. -/
theorem joint (hτ : ∀ j, τ j ≠ j)
    (hr : Batch.Reports c D.A D.B (fun i => y (.inr i)) (fun i => y (.inl i)))
    (L : Fin (s + 3) → Joint (Register J K Q V s) E)
    (hl : ∀ t i j, envBlock (L t) i j ∈
      Submodule.span ℂ (errorsAt (marked D (charges c) c.ok t) (gates D τ cx cz t)))
    (i j : E) :
    c.allows D.p D.a D.b (envBlock (shot y (evolve L)) i j) := by
  let S := Submodule.comap (PersistentEnv.sandwich (select Q y) (Bath.attach Q 1))
    (Submodule.span ℂ {M | c.Term D.p D.a D.b M})
  rw [block_shot, ← Matrix.mul_assoc]
  change envBlock (evolve L) i j ∈ S
  let A := fun t => errorsAt (marked D (charges c) c.ok t) (gates D τ cx cz t)
  have hx := Quantum.envBlock_evolve L (fun t U => U ∈ Submodule.span ℂ (A t)) hl
    (S := S) 1 1 (fun M hM => ?_) i j
  · simpa only [Matrix.one_mul, Matrix.mul_one] using hx
  · rw [Matrix.one_mul, Matrix.mul_one]
    exact Spectators.evolve_span M A hM (system D τ cx cz c y hτ hr)

end Refine

section Order

theorem evolve_one {B : Type} [Semiring B] [Algebra ℂ B]
    (G : Mode → Fin n → B) (t : Fin n) (h : Split (fun m => G m t) η)
    (he : ∀ i, i ≠ t → ∀ m, G m i = G .actual i) :
    Split (fun m => evolve (G m)) η := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    simp_rw [evolve_succ]
    cases t using Fin.cases with
    | zero =>
      have hs (m : Mode) : (fun i : Fin n => G m i.succ) = fun i => G .actual i.succ :=
        funext fun i => he _ (Fin.succ_ne_zero _) m
      simp_rw [hs]
      exact h.left _
    | succ t =>
      have hz (m) : G m 0 = G .actual 0 := he _ (Ne.symm (Fin.succ_ne_zero _)) m
      simp_rw [hz]
      exact (ih (fun m i => G m i.succ) t h
        (fun i hi => he _ (by simpa using hi))).right _

end Order

/-- A subdivision of all factory matchings and the contact interval.
The actual machine trace determines the lengths and the emitted gates. -/
structure Plan where
  step : Fin (s + 3) → List (FlatCircuit (Register J K Q V s))
  emits : ∀ t, (step t).flatten = gates D τ cx cz t

namespace Plan

variable {D τ cx cz} (L : Plan D τ cx cz)

abbrev Tick := (t : Fin (s + 3)) × Fin (L.step t).length

abbrev Location := L.Tick × Index Q (Tips J K V)

def ticks := ∑ t, (L.step t).length

theorem card_tick : Fintype.card L.Tick = L.ticks := by
  simp [Tick, ticks, Fintype.card_sigma]

theorem layers_at (t : Fin (s + 3)) :
    Cat.layers (L.step t).get = gates D τ cx cz t := by
  rw [layers, List.ofFn_get, L.emits]

theorem circuit :
    ((List.ofFn L.step).flatten).flatten = Cat.Array.unitaryPart D.p τ D.a D.b cx cz := by
  rw [List.flatten_flatten, List.map_ofFn, ← gates_eq, layers]
  exact congrArg List.flatten (congrArg List.ofFn (funext fun i => L.emits i))

/-- Couplings can depend on the tick and cell. The bath is common to
all of them. -/
abbrev Noise (E : Type) [Fintype E] [DecidableEq E]
    (w : L.Tick → Index Q (Tips J K V) → ℝ) :=
  ∀ d : L.Tick, PersistentEnv.Couplings (locations D d.1) E (w d)

/-- The homogeneous case. -/
abbrev Errors (E : Type) [Fintype E] [DecidableEq E] (η : ℝ) :=
  L.Noise E (fun _ _ => η)

variable {w : L.Tick → Index Q (Tips J K V) → ℝ} (P : L.Noise E w)

def factor (a : L.Location → Mode) (t : Fin (s + 3)) :=
  Bath.execute (L.step t).get fun u => (P ⟨t,u⟩).eval fun i => a (⟨t,u⟩,i)

def unitary (a : L.Location → Mode) := evolve (L.factor P a)

def row (a : L.Location → Mode) (y : Raw J K V s) :=
  shot y (L.unitary P a)

theorem varies : Grouped.Varying (L.unitary P) (Function.uncurry w) := by
  rintro ⟨⟨t,u⟩, i⟩ a ha
  refine evolve_one (fun m => L.factor P (a m)) t ?_ ?_
  · refine evolve_one (fun m v => (P ⟨t,v⟩).eval (fun r => a m (⟨t,v⟩,r)) *
      (zeroOp ((L.step t).get v) ⊗ₖ 1)) u ?_ ?_
    · refine ((P ⟨t,u⟩).varies i (fun m r => a m (⟨t,u⟩,r)) ?_).right _
      exact ⟨ha.here, fun j hj => ha.away _ (by simpa using hj)⟩
    · intro v hv m
      have h : (fun j => a m (⟨t,v⟩,j)) = fun j => a .actual (⟨t,v⟩,j) := by
        funext j
        exact ha.away _ (by simp [hv]) _
      rw [h]
  · intro r hr m
    have h (v : Fin (L.step r).length) :
        (fun j => a m (⟨r,v⟩,j)) = fun j => a .actual (⟨r,v⟩,j) := by
      funext j
      exact ha.away _ (fun e => hr (congrArg (fun x : L.Location => x.1.1) e)) _
    simp_rw [factor, h]

theorem split (U : L.Errors E η) (y : Raw J K V s) :
    Expands (fun a => L.row U a y) η := by
  intro l a ha
  exact (L.varies U l a ha).map (shot y)

theorem gram (hτ : ∀ j, τ j ≠ j) (a : L.Location → Mode) :
    (L.unitary P a)ᴴ * L.unitary P a ≤ 1 ∧
      (a = (fun _ => .actual) → (L.unitary P a)ᴴ * L.unitary P a = 1) := by
  refine evolve_gram _ ?_
  intro t
  apply Bath.execute_gram
  · exact moment_unmeasured _ (L.layers_at t)
      (Cat.Cells.closed D τ cx cz ∅ (fun _ => True) hτ t)
  · exact fun u => (P ⟨t,u⟩).gram _
  · intro h u
    subst a
    exact (P ⟨t,u⟩).full

theorem probability (hτ : ∀ j, τ j ≠ j) (a : L.Location → Mode) (v : (Q → F2) × E → ℂ) :
    MassBound (a = fun _ => .actual) (mass fun y => L.row P a y *ᵥ v) (star v ⬝ᵥ v) :=
  shot_bound (L.gram P hτ a).1 (L.gram P hτ a).2 v

theorem allows (hτ : ∀ j, τ j ≠ j) (a : L.Location → Mode)
    (c : Quantum.Round J K Q V (s + 1)) (y : Raw J K V s)
    (hr : Batch.Reports c D.A D.B (fun i => y (.inr i)) (fun i => y (.inl i)))
    (h : ∀ d i, a (d, i) ≠ .ideal → paid (charges c) c.ok d.1 i) (i j : E) :
    c.allows D.p D.a D.b (envBlock (L.row P a y) i j) := by
  refine joint D τ cx cz c y hτ hr (L.factor P a) ?_ i j
  intro t k l
  refine execute_supported _ _ (L.layers_at t)
    (Cat.Cells.closed D τ cx cz _ _ hτ t) ?_ k l
  intro u k l
  exact (P ⟨t,u⟩).block_support (fun r hr => subset_marked D _ _ (h ⟨t,u⟩ r hr)) k l

/-- The decoder still sees a single reference or output charge per
fault, regardless of the tick at which it occurred. -/
def mark (v₀ : V) : Fin T × L.Location → Site J K Q V (s + 1) T
  | (t,d,.inl i) => Perturbations.mark v₀ (t,.inl (cut d.1,i))
  | (t,_,.inr q) => Perturbations.mark v₀ (t,.inr q)

open Perturbations (address charge bankIndex) in
theorem size (v₀ : V) (i : Node J K Q T) :
    #(Quantum.near (L.mark v₀) i) ≤ L.ticks * 2 * Fintype.card V := by
  let f : Fin T × L.Location → L.Tick × Bool × V
    | (_, d, .inl (b, _, v)) => (d, b, v)
    | (_, d, .inr _) => (d, false, v₀)
  have hi : Set.InjOn f ↑(Quantum.near (L.mark v₀) i) := by
    rintro ⟨t, d, x⟩ hx ⟨t', d', y⟩ hy he
    have hh := ((Quantum.mem_near _).mp hx).trans ((Quantum.mem_near _).mp hy).symm
    have addr (c : Cut s) (b : Bool) (j : J ⊕ K) (v : V) :
        (address (charge c (b,j,v))).1 = j := by
      cases c <;> cases b <;> rfl
    rcases x with ⟨b,j | k,v⟩ | q <;> rcases y with ⟨b',j' | k',v'⟩ | q' <;>
      simp [mark, Perturbations.mark, addr, bankIndex, f] at hh he ⊢ <;> grind
  have h := card_le_card_of_injOn f (fun _ _ => mem_univ _) hi
  simpa [L.card_tick, mul_assoc] using h

/-- Any substitution with nonideal cells paid by the specified tags
is a valid branch. This includes simultaneous grouped substitutions. -/
theorem allowed_marks (hτ : ∀ j, τ j ≠ j) (v₀ : V)
    (F : Finset (Site J K Q V (s + 1) T)) (y : Fin T → Raw J K V s) (t : Fin T)
    (a : L.Location → Mode) (h : ∀ l, a l ≠ .ideal → L.mark v₀ (t, l) ∈ F) (i j : E) :
    ((Perturbations.read y).round F t).allows D.p D.a D.b
      (envBlock (L.row P a (y t)) i j) := by
  refine L.allows P hτ _ _ _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    ?_ i j
  rintro d (u | q) hl
  · exact Perturbations.charged (o := Perturbations.read y) (Perturbations.charge (cut d.1) u)
      (h (d,.inl u) hl)
  · intro hok
    have ha : Sum.inl v₀ ∈ localSet F (t, Sum.inr (Sum.inl q)) :=
      mem_localSet.mpr (h (d,.inr q) hl)
    exact notMem_empty _ (hok ▸ ha)

theorem valid (hτ : ∀ j, τ j ≠ j) (v₀ : V)
    (F : Finset (Fin T × L.Location)) (y : Fin T → Raw J K V s) (t : Fin T) (i j : E) :
    ((Perturbations.read y).round (F.image (L.mark v₀)) t).allows D.p D.a D.b
      (envBlock (L.row P (fun u => pattern univ F (t,u)) (y t)) i j) := by
  refine L.allowed_marks P hτ v₀ _ y t _ ?_ i j
  intro l hl
  refine mem_image_of_mem _ ?_
  by_contra he
  exact hl (by simp [pattern,he])

variable (P : Fin T → L.Errors E η) (ξ : E → ℂ)

/-- A memory process with noisy cells even at empty moments. -/
def process (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ j, τ j ≠ j) (v₀ : V) :
    Quantum.Process D T (Fin T × L.Location) ((Fin T → Raw J K V s) × E) η :=
  Quantum.Process.ofMemory ξ hξ (L.mark v₀) Perturbations.read (fun t => L.row (P t))
    (fun t => L.split (P t)) (fun t => L.probability (P t) hτ)
    (fun F y t => L.valid (P t) hτ v₀ F y t)

end Plan

end

end AtomArray.Transport.Cat.Timeline
