/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Noise
import FTQCLean.FT.Gadget.PermutationCat.Kraus

/-!
# Simultaneous preparation of all check ancillas

Instantiate the array preparation on all pairs (check, arm) at once.
The noise operator at a pulse cut can be a joint operator on affected
sites across different checks. We do not assume a tensor product of
states, even between X and Z check banks.

For an untouched row the flip of *all* its tips leaves the resulting wave
function invariant. The proof propagates that symmetry backwards through
the ideal CNOTs, then forwards through arbitrary faults on the other rows.
At intermediate cuts some flags can be half-written. Flipping only the
tips at such a cut would be incorrect.
-/

open Finset Matrix Equiv PermutationCat PermutationCat.Quantum
  PermutationCat.Syndrome

namespace AtomArray.Transport.Cat.Batch

noncomputable section

section Preparation

variable {I J K Q V : Type} {s r : ℕ}

/-- The same permutation on every row. -/
def parallel (I : Type) (p : Fin r → Perm V) (j : Fin r) : Perm (I × V) :=
  Equiv.prodCongr (Equiv.refl I) (p j)

def row : W (I × V) s → I :=
  Sum.elim Prod.fst (Sum.elim Prod.fst (fun x => x.2.1))

/-- Repackage the locations as those of the single large circuit. -/
def faults [Fintype I] [Fintype V] [DecidableEq V] (F : I → Finset (Loc V r)) :
    Finset (Loc (I × V) r) :=
  open Classical in univ.filter (Sum.elim (fun x => Sum.inl x.2 ∈ F x.1)
    (fun x => Sum.inr (x.1, x.2.2) ∈ F x.2.1))

def flags (z : Record (I × V) s → F2) (i : I) (j : Fin (s + 1)) (v : V) : F2 :=
  decode z j (i, v)

def indicator [DecidableEq I] (i : I) (x : I × V) : F2 := if x.1 = i then 1 else 0

def isolated (i : I) (d : W (I × V) s → F2) : Prop :=
  ∀ w, row w ≠ i → d w = 0

variable (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s))

theorem isolated_pull (i : I) (j : Fin (s + 1)) (u : W (I × V) s → F2)
    (h : isolated i u) : isolated i (pull (parallel I p) τ j u) := by
  intro w hw
  have ht (k : I) (hk : k ≠ i) (v : V) : u (.inl (k, v)) = 0 := h _ hk
  have ha (k : I) (hk : k ≠ i) (v : V) : u (.inr (.inl (k, v))) = 0 := h _ hk
  have hb (k : I) (hk : k ≠ i) (l : Fin s) (v : V) :
      u (.inr (.inr (l, k, v))) = 0 := h _ hk
  cases j using Fin.lastCases <;> rcases w with ⟨k,v⟩ | ⟨k,v⟩ | ⟨l,k,v⟩ <;>
    change k ≠ i at hw <;>
    simp [pull, wires, delta, parallel, ht k hw, ha k hw, hb k hw]

variable [Fintype I] [Fintype V] [DecidableEq V] {F : I → Finset (Loc V (s + 1))}

@[simp] theorem mem_faults_left (i : I) (v : V) :
    Sum.inl (i, v) ∈ faults F ↔ Sum.inl v ∈ F i := by simp [faults]

@[simp] theorem mem_faults_right (j : Fin (s + 1)) (i : I) (v : V) :
    Sum.inr (j, i, v) ∈ faults F ↔ Sum.inr (j, v) ∈ F i := by simp [faults]

variable [DecidableEq I] {E : Faults (I × V) s} {z : Record (I × V) s → F2}
  {d : I × V → F2}

/-- Project a nonzero computational amplitude to the history of
an individual row. -/
theorem path (hτ : ∀ j, τ j ≠ j) (hE : Supported (parallel I p) (faults F) E)
    (hd : noisy (parallel I p) τ E z d ≠ 0) (i : I) :
    ∃ X, Consistent p (flags z i) (F i) X ∧ out X = fun v => d (i, v) := by
  obtain ⟨P, hP, rfl⟩ := supported_path _ _ hτ hE hd
  refine ⟨fun j v => P j (i, v), ⟨?_, ?_⟩, rfl⟩
  · exact fun j v hv => hP.tip j (i, v) (by simpa using hv)
  · exact fun j v hv hv' => hP.flag j (i, v) (by simpa using hv) (by simpa using hv')

private theorem clean_init {i : I} (hi : F i = ∅) {u : W (I × V) s → F2}
    (hu : isolated i u) : ∀ w ∈ initialSites (faults F), u w = 0 := by
  intro w hw
  apply hu
  rintro rfl
  rcases w with ⟨k,v⟩ | ⟨k,v⟩ | ⟨l,k,v⟩ <;> change F k = ∅ at hi <;>
    simp [initialSites, hi] at hw

omit [DecidableEq I] in
private theorem clean_step {i : I} (hi : F i = ∅) (j : Fin (s + 1)) {u : W (I × V) s → F2}
    (hu : isolated i u) : ∀ w ∈ sites (parallel I p) (faults F) j, u w = 0 := by
  intro w hw
  apply hu
  rintro rfl
  classical
  have hm := (mem_filter.mp hw).2
  rcases w with ⟨k,v⟩ | ⟨k,v⟩ | ⟨l,k,v⟩ <;> change F k = ∅ at hi <;>
    simp [parallel, hi] at hm

/-- **Coherence of a clean row**, conditional on every flag and all
outside computational values. No expansion hypothesis is needed here. -/
theorem invariant (hτ : ∀ j, τ j ≠ j) (hE : Supported (parallel I p) (faults F) E)
    {i : I} (hi : F i = ∅) (z : Record (I × V) s → F2) (d : I × V → F2) :
    noisy (parallel I p) τ E z (d + indicator i) = noisy (parallel I p) τ E z d := by
  let u : W (I × V) s → F2 := Sum.elim (indicator i) 0
  have hu : isolated i u := by
    intro w hw
    rcases w with ⟨k,v⟩ | k
    · change k ≠ i at hw
      simp [u, indicator, hw]
    · rfl
  have hv : SymmetricAt
      (cascade (pulse (parallel I p) τ) (fun _ => 1) (zeroOp start *ᵥ vacuum)) u := by
    intro x
    obtain ⟨d', z', rfl⟩ : ∃ d' z', x = Sum.elim d' z' :=
      ⟨fun a => x (.inl a), fun a => x (.inr a), by funext w; cases w <;> rfl⟩
    have he : parity (parallel I p) (d' + indicator i) = parity (parallel I p) d' := by
      funext j a
      rcases a with ⟨k,v⟩
      simp only [parity, parallel, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        indicator, Pi.add_apply]
      rw [add_add_add_comm, F2.add_self, add_zero]
    rw [show Sum.elim d' z' + u = Sum.elim (d' + indicator i) z' by
      funext w; cases w <;> simp [u]]
    have hs (b : I × V → F2) := noisy_id (parallel I p) τ z' b
    simp only [branch _ _ hτ, noisy, Matrix.one_mulVec] at hs
    rw [hs, hs, he]
  have he := cascade_symmetry (pulse (parallel I p) τ) E.step _ hE.2
    (pull (parallel I p) τ) (pull_involutive _ τ) (pull_add _ τ) (pulse_apply _ τ hτ)
    (isolated i) (isolated_pull _ _ _) (fun j _ => clean_step _ hi j)
    (zeroOp start *ᵥ vacuum) (E.init *ᵥ (zeroOp start *ᵥ vacuum))
    (fun _ hs h => h.mulVec hE.1 (clean_init hi hs)) u hu hv (Sum.elim d z)
  rw [show Sum.elim d z + u = Sum.elim (d + indicator i) z by
    funext w; cases w <;> simp [u]] at he
  exact he

/-- X-basis outcomes on the tips. The parity of one row is the reported
stabilizer bit unless a measurement or contact error changes it. -/
def report (y : I × V → F2) (i : I) : F2 := ∑ v, y (i, v)

/-- Contract every tip with its X-basis measurement bra. -/
def amplitude (E : Faults (I × V) s) (z : Record (I × V) s → F2)
    (y d : I × V → F2) : ℂ :=
  (scale (I × V) * (-1 : ℂ) ^ (y ⬝ᵥ d).val) * noisy (parallel I p) τ E z d

omit [DecidableEq V] in
theorem dot_indicator (y : I × V → F2) (i : I) : y ⬝ᵥ indicator i = report y i := by
  rw [dotProduct, Fintype.sum_prod_type, sum_eq_single i]
  · simp [indicator, report]
  · intro j _ hj
    simp [indicator, hj]
  · simp

theorem phase (hτ : ∀ j, τ j ≠ j) (hE : Supported (parallel I p) (faults F) E)
    {i : I} (hi : F i = ∅) (z : Record (I × V) s → F2) (y d : I × V → F2) :
    amplitude p τ E z y (d + indicator i) =
      (-1 : ℂ) ^ (report y i).val * amplitude p τ E z y d := by
  rw [amplitude, invariant p τ hτ hE hi, dotProduct_add, dot_indicator,
    F2.neg_one_pow_val_add, amplitude]
  ring

end Preparation

section Coupling

variable {J K Q V : Type} {s : ℕ} {A : Matrix J Q F2} {B : Matrix K Q F2}

/-- Combine the controls for X and Z checks in the single row layout. -/
def pack (u : Arms J V) (v : Arms K V) (q : (J ⊕ K) × V) : F2 :=
  Sum.elim u v q.1 q.2

theorem pack_flip_left [DecidableEq J] [DecidableEq K] (j : J) (u : Arms J V)
    (v : Arms K V) : pack (flip j u) v = pack u v + indicator (.inl j) := by
  funext q
  rcases q with ⟨j' | k, t⟩
  · by_cases h : j' = j <;> simp [pack, Quantum.flip, indicator, h]
  · simp [pack, indicator]

theorem pack_flip_right [DecidableEq J] [DecidableEq K] (k : K) (u : Arms J V)
    (v : Arms K V) : pack u (flip k v) = pack u v + indicator (.inr k) := by
  funext q
  rcases q with ⟨j | k', t⟩
  · simp [pack, indicator]
  · by_cases h : k' = k <;> simp [pack, Quantum.flip, indicator, h]

/-- Relation between physical readout and the retained classical record.
Tip parities need only be correct on clean checks with all incident data
wires clean. Comparison flags are retained individually. -/
structure Reports [Fintype V] (c : Round J K Q V (s + 1)) (A : Matrix J Q F2) (B : Matrix K Q F2)
    (z : Record ((J ⊕ K) × V) s → F2) (y : (J ⊕ K) × V → F2) : Prop where
  xf : ∀ j, c.x.flags j = flags z (.inl j)
  zf : ∀ k, c.z.flags k = flags z (.inr k)
  xm : ∀ j, Clean A c.x.faults c.ok j → c.x.reports j = report y (.inl j)
  zm : ∀ k, Clean B c.z.faults c.ok k → c.z.reports k = report y (.inr k)

variable [Fintype J] [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq V]
  (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s))
  {E : Faults ((J ⊕ K) × V) s} {z : Record ((J ⊕ K) × V) s → F2}
  {y : (J ⊕ K) × V → F2} {c : Round J K Q V (s + 1)}

/-- Joint wave function of all the controlled ancillas and their
individual X readouts. -/
def weights (E : Faults ((J ⊕ K) × V) s) (z : Record ((J ⊕ K) × V) s → F2)
    (y : (J ⊕ K) × V → F2) (u : Arms J V) (v : Arms K V) : ℂ :=
  amplitude p τ E z y (pack u v)

theorem banks (hτ : ∀ j, τ j ≠ j)
    (hE : Supported (parallel (J ⊕ K) p) (faults (Sum.elim c.x.faults c.z.faults)) E)
    (hr : Reports c A B z y) :
    (∀ v, Bank p A c.x.faults c.ok c.x.flags c.x.reports (fun u => weights p τ E z y u v)) ∧
    (∀ u, Bank p B c.z.faults c.ok c.z.flags c.z.reports (weights p τ E z y u)) := by
  constructor
  · intro v
    constructor
    · intro u hu j
      rw [hr.xf]
      exact path _ _ hτ hE (d := pack u v) (z := z) (right_ne_zero_of_mul hu) (.inl j)
    · intro j hj u
      rw [weights, pack_flip_left, hr.xm j hj]
      exact phase p τ hτ hE (i := .inl j) hj.1 z y _
  · intro u
    constructor
    · intro v hv k
      rw [hr.zf]
      exact path _ _ hτ hE (d := pack u v) (z := z) (right_ne_zero_of_mul hv) (.inr k)
    · intro k hk v
      rw [weights, pack_flip_right, hr.zm k hk]
      exact phase p τ hτ hE (i := .inr k) hk.1 z y _

variable [Fintype Q] [DecidableEq Q]

/-- The two banks use a *single* noisy preparation. The data Pauli is
the propagated part of contact faults and is unrestricted on charged wires. -/
theorem allows (a : Ports A V) (b : Ports B V) (hτ : ∀ j, τ j ≠ j)
    (hE : Supported (parallel (J ⊕ K) p) (faults (Sum.elim c.x.faults c.z.faults)) E)
    (hr : Reports c A B z y) {D : Pauli Q} (hD : ∀ q, c.ok q → D.x q = 0 ∧ D.z q = 0) :
    c.allows p a b (Pauli.toMatrix D * joint a b (weights p τ E z y)) :=
  Submodule.subset_span (show c.Term p a b _ from
    ⟨_, D, (banks p τ hτ hE hr).1, (banks p τ hτ hE hr).2, hD, rfl⟩)

end Coupling

end

end AtomArray.Transport.Cat.Batch
