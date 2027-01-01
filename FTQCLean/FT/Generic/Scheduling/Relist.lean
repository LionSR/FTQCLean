/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.CausalHam
import FTQCLean.FT.Generic.Scheduling.Reorder

/-!
# A circuit over an alphabet with its locations listed in the order of their time steps

Gottesman, Definition 10.1, Definition 15.2, Section 15.8.3. A circuit over an alphabet is a list of
locations with a valid schedule: two locations listed against the order of their time steps act on
different systems, and the classical controller may run them in either order (`Kit.Prog.IsSched`).
A Hamiltonian model (Definition 15.2) runs the time steps one after the other, so that it needs the
locations listed in the order of their steps. This file lists them in another order and shows, with
`Kit.LocData.memL_ops_eq_of_perm` and `Kit.LocData.nxt_eq_of_perm`, that the fault runs do not
change: the runs through two lists that differ by exchanges of such locations have the same memory
and the same operators, and the first location on each system is the same.

A time step that separates the locations of the new list into its first `k'` locations and the
others separates those of the circuit into its first `k` locations and the others. The fault runs
with an operator inserted at the cut, and those of the locations before the cut, are those of the
circuit, the records being read in the new order. The comparison of one block of measurements under
Hamiltonian noise (`Kit.sum_abs_step_levSeq`) then holds for the simulation by `L` levels of a kit
with its locations listed in the order of their time steps.

## Main definitions

* `Kit.ACircuit.SwapsOn`: a listing whose inversions can be run in either order.
* `Kit.ACircuit.relist`: the circuit with its locations in another order.
* `Kit.ACircuit.relistRec`: the records of the new list as records of the circuit.
* `Kit.ACircuit.relistDec`: the same, as a decoder.

## Main statements

* `Kit.ACircuit.mem_startSet_relist`: the first locations on the systems.
* `Kit.ACircuit.cutV_relist`, `Kit.ACircuit.prefV_relist`: the fault runs of the new list at a cut.
* `Kit.ACircuit.isSpanDecoder_relist_cut`, `Kit.ACircuit.isSpanDecoder_relist_pref`: as decoders.
* `Kit.sum_abs_step_levSeq_relist`: **one block of measurements under Hamiltonian noise, for the
  simulation listed in the order of its time steps.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Definition 15.2, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix
open scoped Kronecker

universe w

namespace HilbertMB

open HilbertStrip QHam

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-! ### Runs through two lists of the same locations -/

namespace LocData

variable {A : Alphabet Lb} {V Mm I : Type} (D : LocData A V Mm I) [DecidableEq V]

/-- The operators of the first locations on the systems are those of two lists with the same first
locations. -/
theorem jn_eq_of_nxt [Fintype V] (F : I → Prop) {l l' : List I} (h : ∀ x, D.nxt l x = D.nxt l' x) :
    (D.jn F l : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)) = D.jn F l' := by
  unfold jn Hits
  simp only [h]

end LocData

/-! ### The circuit with its locations in another order -/

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- **The circuit with its locations in the order `π`**: the location `j` of the new list is the
location `π j` of the circuit. -/
def relist (π : Equiv.Perm (Fin (n + 2))) : ACircuit A n B M Out where
  prog := ⟨fun j => C.prog.sh (π j), fun j => C.prog.pos (π j), fun j => C.prog.sel (π j),
    fun j => C.prog.upd (π j)⟩
  input := C.input
  input_norm := C.input_norm
  m0 := C.m0
  read := C.read

theorem relist_data (π : Equiv.Perm (Fin (n + 2))) :
    (C.relist π).prog.data = C.prog.data.comap π :=
  rfl

/-- **The records of the new list as records of the circuit.** -/
def relistRec (π : Equiv.Perm (Fin (n + 2))) : (C.relist π).Rec ≃ C.Rec :=
  Equiv.piCongrLeft (fun i => A.O (C.prog.sh i)) π

theorem relistRec_apply (π : Equiv.Perm (Fin (n + 2))) (o : (C.relist π).Rec) (j : Fin (n + 2)) :
    C.relistRec π o (π j) = o j :=
  Equiv.piCongrLeft_apply_apply (fun i => A.O (C.prog.sh i)) π o j

theorem visR_relist (π : Equiv.Perm (Fin (n + 2))) (o : (C.relist π).Rec) :
    (C.relist π).visR o = fun j => C.visR (C.relistRec π o) (π j) :=
  funext fun j => by rw [visR, visR, relistRec_apply]; rfl

/-- **A listing whose inversions can be exchanged**: two locations of the circuit whose order the
listing `π` inverts can be run in either order. -/
def SwapsOn (π : Equiv.Perm (Fin (n + 2))) : Prop :=
  ∀ i j, i < j → π.symm j < π.symm i → C.prog.data.Indep i j

/-- **A listing in the order of a valid schedule** has exchangeable inversions. -/
theorem swapsOn_of_isSched {τ : Fin (n + 2) → ℕ} (h : C.prog.IsSched id τ)
    {π : Equiv.Perm (Fin (n + 2))} (hπ : Monotone (τ ∘ π)) : C.SwapsOn π := by
  intro i j hij hji
  have hle : τ j ≤ τ i := by
    have := hπ hji.le
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
  obtain ⟨hd, h1, h2, h3⟩ := h i j hij hle
  rw [image_id, image_id] at hd
  exact ⟨hd, h1, h2, h3⟩

variable {C} {π : Equiv.Perm (Fin (n + 2))}

/-- The locations of a part of the list of the circuit, in the new order. -/
theorem perm_map_of_mem_iff {l l' : List (Fin (n + 2))} (hl : l.Nodup) (hl' : l'.Nodup)
    (h : ∀ j, j ∈ l' ↔ π j ∈ l) : l.Perm (l'.map π) :=
  (List.perm_ext_iff_of_nodup hl (hl'.map π.injective)).2 fun i => by
    rw [List.mem_map]
    exact ⟨fun hi => ⟨π.symm i, (h _).2 (by rwa [Equiv.apply_symm_apply]), π.apply_symm_apply i⟩,
      fun ⟨j, hj, e⟩ => e ▸ (h j).1 hj⟩

/-- The runs through a sublist of the list of the circuit and through its new order. -/
theorem memL_ops_relist (hπ : C.SwapsOn π) {l l' : List (Fin (n + 2))} (hl : l.Sublist
    (List.finRange (n + 2))) (hl' : l'.Sublist (List.finRange (n + 2))) (h : ∀ j, j ∈ l' ↔ π j ∈ l)
    (F : Fin (n + 2) → Prop) (v : ∀ i, A.Ov (C.prog.sh i)) (m : M) :
    C.prog.data.memL v l m = C.prog.data.memL v (l'.map π) m ∧
      C.prog.data.ops F v l m = C.prog.data.ops F v (l'.map π) m := by
  have hnd := (List.nodup_finRange _).sublist hl
  refine LocData.memL_ops_eq_of_perm (R₁ := (· < ·)) (R₂ := fun a b => π.symm a < π.symm b)
    (perm_map_of_mem_iff hnd ((List.nodup_finRange _).sublist hl') h) hnd
    ((List.pairwise_lt_finRange _).sublist hl) ?_ (fun a b hab hba => hπ a b hab hba) F v m
  rw [List.pairwise_map]
  exact ((List.pairwise_lt_finRange _).sublist hl').imp fun hab => by
    simpa only [Equiv.symm_apply_apply] using hab

/-- The first locations on the systems in a part of the list and in its new order. -/
theorem nxt_relist (hπ : C.SwapsOn π) {l l' : List (Fin (n + 2))}
    (hl : l.Sublist (List.finRange (n + 2))) (hl' : l'.Sublist (List.finRange (n + 2)))
    (h : ∀ j, j ∈ l' ↔ π j ∈ l) (x : B) :
    C.prog.data.nxt l x = C.prog.data.nxt (l'.map π) x := by
  have hnd := (List.nodup_finRange _).sublist hl
  refine LocData.nxt_eq_of_perm (R₁ := (· < ·)) (R₂ := fun a b => π.symm a < π.symm b)
    (perm_map_of_mem_iff hnd ((List.nodup_finRange _).sublist hl') h)
    ((List.pairwise_lt_finRange _).sublist hl) ?_ (fun a b hab hba => hπ a b hab hba) x
  rw [List.pairwise_map]
  exact ((List.pairwise_lt_finRange _).sublist hl').imp fun hab => by
    simpa only [Equiv.symm_apply_apply] using hab

/-- **The first locations on the systems** are those of the circuit. -/
theorem mem_startSet_relist (hπ : C.SwapsOn π) (j : Fin (n + 2)) :
    j ∈ (C.relist π).startSet ↔ π j ∈ C.startSet := by
  have e : ∀ x, C.nxt 0 x = ((C.relist π).nxt 0 x).map π := fun x => by
    rw [nxt, nxt, relist_data, ← LocData.nxt_comap]
    exact nxt_relist hπ (List.Sublist.refl _) (List.Sublist.refl _)
      (fun _ => ⟨fun _ => List.mem_finRange _, fun _ => List.mem_finRange _⟩) x
  simp only [startSet, mem_filter, mem_univ, true_and, e]
  exact exists_congr fun x => ⟨fun h => by rw [h]; rfl,
    fun h => Option.map_injective π.injective (h.trans rfl)⟩

/-- A cut of the new list and of the circuit. -/
theorem mem_take_relist {k k' : ℕ} (hk : ∀ j : Fin (n + 2), j.val < k' ↔ (π j).val < k)
    (j : Fin (n + 2)) :
    j ∈ (List.finRange (n + 2)).take k' ↔ π j ∈ (List.finRange (n + 2)).take k := by
  rw [mem_take_finRange, mem_take_finRange, hk]

theorem mem_drop_relist {k k' : ℕ} (hk : ∀ j : Fin (n + 2), j.val < k' ↔ (π j).val < k)
    (j : Fin (n + 2)) :
    j ∈ (List.finRange (n + 2)).drop k' ↔ π j ∈ (List.finRange (n + 2)).drop k := by
  rw [mem_drop_finRange, mem_drop_finRange, ← not_lt, ← not_lt, hk]

/-- The faulty locations of the new list. -/
theorem relist_fault_iff (hπ : C.SwapsOn π) (Φ : Finset (Fin (n + 2))) (j : Fin (n + 2)) :
    j ∈ Φ ∪ (C.relist π).startSet ↔ π j ∈ Φ.map π.toEmbedding ∪ C.startSet := by
  rw [mem_union, mem_union, mem_startSet_relist hπ, mem_map_equiv, Equiv.symm_apply_apply]

/-- **The fault runs of the new list with an operator at a cut** are those of the circuit. -/
theorem cutV_relist (hπ : C.SwapsOn π) {k k' : ℕ}
    (hk : ∀ j : Fin (n + 2), j.val < k' ↔ (π j).val < k) (U : Matrix (B → Lb) (B → Lb) ℂ)
    (Φ : Finset (Fin (n + 2))) (o : (C.relist π).Rec) :
    (C.relist π).cutV U k' Φ ((C.relist π).visR o) =
      C.cutV U k (Φ.map π.toEmbedding) (C.visR (C.relistRec π o)) := by
  unfold cutV
  rw [visR_relist]
  refine congrArg (act · ⊤) ((LocData.cutOps_comap C.prog.data π
    (F := (· ∈ Φ.map π.toEmbedding ∪ C.startSet)) (F' := (· ∈ Φ ∪ (C.relist π).startSet))
    (relist_fault_iff hπ Φ) _ U _ _ C.m0).trans ?_)
  have h₁ := memL_ops_relist hπ (List.take_sublist _ _) (List.take_sublist _ _)
    (mem_take_relist hk) (· ∈ Φ.map π.toEmbedding ∪ C.startSet) (C.visR (C.relistRec π o)) C.m0
  have h₂ := memL_ops_relist hπ (List.drop_sublist _ _) (List.drop_sublist _ _)
    (mem_drop_relist hk) (· ∈ Φ.map π.toEmbedding ∪ C.startSet) (C.visR (C.relistRec π o))
    (C.prog.data.memL (C.visR (C.relistRec π o)) ((List.finRange (n + 2)).take k) C.m0)
  have h₃ := C.prog.data.jn_eq_of_nxt (· ∈ Φ.map π.toEmbedding ∪ C.startSet)
    (nxt_relist hπ (List.drop_sublist _ _) (List.drop_sublist _ _) (mem_drop_relist hk))
  unfold LocData.cutOps
  rw [← h₁.1, ← h₁.2, ← h₂.2, ← h₃]

/-- **The fault runs of the first locations of the new list** are those of the circuit. -/
theorem prefV_relist (hπ : C.SwapsOn π) {k k' : ℕ}
    (hk : ∀ j : Fin (n + 2), j.val < k' ↔ (π j).val < k) (Φ : Finset (Fin (n + 2)))
    (o : (C.relist π).Rec) :
    (C.relist π).prefV k' Φ ((C.relist π).visR o) =
      C.prefV k (Φ.map π.toEmbedding) (C.visR (C.relistRec π o)) := by
  unfold prefV
  rw [visR_relist]
  refine congrArg (act · ⊤) ((LocData.prefOps_comap C.prog.data π
    (F := (· ∈ Φ.map π.toEmbedding ∪ C.startSet)) (F' := (· ∈ Φ ∪ (C.relist π).startSet))
    (relist_fault_iff hπ Φ) _ _ _ C.m0).trans ?_)
  have h₁ := memL_ops_relist hπ (List.take_sublist _ _) (List.take_sublist _ _)
    (mem_take_relist hk) (· ∈ Φ.map π.toEmbedding ∪ C.startSet) (C.visR (C.relistRec π o)) C.m0
  have h₃ := C.prog.data.jn_eq_of_nxt (· ∈ Φ.map π.toEmbedding ∪ C.startSet)
    (nxt_relist hπ (List.drop_sublist _ _) (List.drop_sublist _ _) (mem_drop_relist hk))
  unfold LocData.prefOps
  rw [← h₁.2, ← h₃]

/-! ### The records of the new list as a decoder -/

variable (C π)

/-- **The records of the new list read as records of the circuit**, as a decoder without junk. -/
noncomputable def relistDec : ((C.relist π).Rec × (B → Lb) → ℂ) →ₗ[ℂ]
    ((C.Rec × (B → Lb)) × Unit → ℂ) where
  toFun ξ y := ξ ((C.relistRec π).symm y.1.1, y.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relistDec_apply (ξ : (C.relist π).Rec × (B → Lb) → ℂ) (y : (C.Rec × (B → Lb)) × Unit) :
    C.relistDec π ξ y = ξ ((C.relistRec π).symm y.1.1, y.1.2) :=
  rfl

/-- **Reading the records in the new order is a decoder.** -/
theorem isRecDecoder_relistDec {Rc : Type} (g : C.Rec × (B → Lb) → Rc) :
    IsRecDecoder (fun p => g (C.relistRec π p.1, p.2)) g (C.relistDec π) := by
  classical
  refine ⟨fun ξ ξ' => ?_, fun p q hq => ?_⟩
  · let e : (C.Rec × (B → Lb)) × Unit ≃ (C.relist π).Rec × (B → Lb) :=
      (Equiv.prodPUnit _).trans ((C.relistRec π).symm.prodCongr (Equiv.refl _))
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · rw [relistDec_apply] at hq
    have hp : p = ((C.relistRec π).symm q.1.1, q.1.2) := by
      by_contra hne
      exact hq (Pi.single_eq_of_ne (Ne.symm hne) _)
    rw [hp]
    exact congrArg g (Prod.ext (Equiv.apply_symm_apply _ _).symm rfl)

/-- The decoder intertwines the operators on the systems. -/
theorem relistDec_one_kronecker (N : Matrix (B → Lb) (B → Lb) ℂ)
    (ξ : (C.relist π).Rec × (B → Lb) → ℂ) :
    C.relistDec π (((1 : Matrix (C.relist π).Rec (C.relist π).Rec ℂ) ⊗ₖ N) *ᵥ ξ) =
      actFst ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ N) (C.relistDec π ξ) := by
  funext y
  rw [relistDec_apply, one_kronecker_mulVec_apply]
  exact (one_kronecker_mulVec_apply N (fun z => C.relistDec π ξ (z, y.2)) y.1.1 y.1.2).symm

variable {C π}

/-- **The fault runs of the new list with an operator at a cut** are decoded into those of the
circuit, on the same faulty locations. -/
theorem isSpanDecoder_relist_cut (hπ : C.SwapsOn π) {k k' : ℕ}
    (hk : ∀ j : Fin (n + 2), j.val < k' ↔ (π j).val < k) (U : Matrix (B → Lb) (B → Lb) ℂ)
    {Rc : Type} (g : C.Rec × (B → Lb) → Rc) :
    IsSpanDecoder ((C.relist π).cutSpan U k') (C.cutSpan U k) (fun Φ => Φ.map π.toEmbedding)
      (fun p => g (C.relistRec π p.1, p.2)) g Unit (C.relistDec π) where
  isRec := C.isRecDecoder_relistDec π g
  mem Φ ξ hξ _ o := by
    have h := hξ ((C.relistRec π).symm o)
    rwa [cutV_relist hπ hk, Equiv.apply_symm_apply] at h

/-- **The fault runs of the first locations of the new list** are decoded into those of the
circuit, on the same faulty locations. -/
theorem isSpanDecoder_relist_pref (hπ : C.SwapsOn π) {k k' : ℕ}
    (hk : ∀ j : Fin (n + 2), j.val < k' ↔ (π j).val < k) {Rc : Type}
    (g : C.Rec × (B → Lb) → Rc) :
    IsSpanDecoder ((C.relist π).prefSpan k') (C.prefSpan k) (fun Φ => Φ.map π.toEmbedding)
      (fun p => g (C.relistRec π p.1, p.2)) g Unit (C.relistDec π) where
  isRec := C.isRecDecoder_relistDec π g
  mem Φ ξ hξ _ o := by
    have h := hξ ((C.relistRec π).symm o)
    rwa [prefV_relist hπ hk, Equiv.apply_symm_apply] at h

end ACircuit

/-! ### Fault paths named in another order -/

/-- **Renaming the locations keeps the bounds of the fault paths** with one rate for all
locations. -/
theorem isLocallyBounded_map_perm {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (π : Equiv.Perm (Fin N)) {W : Finset (Fin N) → E} {a : ℝ}
    (hW : IsLocallyBounded W fun _ => a) :
    IsLocallyBounded (fun Φ => ∑ Φ' with Φ'.map π.toEmbedding = Φ, W Φ') fun _ => a := by
  classical
  intro S
  have e : ∑ Φ with S ⊆ Φ, ∑ Φ' with Φ'.map π.toEmbedding = Φ, W Φ' =
      ∑ Φ' with S.map π.symm.toEmbedding ⊆ Φ', W Φ' := by
    rw [sum_comm' (t' := univ.filter fun Φ' : Finset (Fin N) => S.map π.symm.toEmbedding ⊆ Φ')
      (s' := fun Φ' => {Φ'.map π.toEmbedding})]
    · exact sum_congr rfl fun _ _ => sum_singleton _ _
    · intro Φ Φ'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hS, rfl⟩
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
        obtain ⟨z, hz, rfl⟩ := mem_map.1 (hS hy)
        simpa using hz
      · rintro ⟨rfl, hS⟩
        refine ⟨fun x hx => mem_map.2 ⟨π.symm x, hS (mem_map.2 ⟨x, hx, rfl⟩), ?_⟩, rfl⟩
        simp
  rw [e]
  refine (hW _).trans (le_of_eq ?_)
  rw [prod_const, prod_const, card_map]

/-! ### The simulation by `L` levels of a kit, listed in the order of its time steps -/

section Seq

open QCoh CoherentTower NonMarkovianModel HamNoise CausalLaw

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)] [∀ m, Inhabited (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {fr : ∀ m, (A m).Sh → Bool} {t : ℕ}

/-- **One block of measurements of a circuit simulated by `L` levels and listed in the order of its
time steps, under Hamiltonian noise** (Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2,
Lemmas 15.6 and 15.7 and Section 15.8.3). The hypotheses on the kits, on the circuit `s` and on the
projections `E v r'` and weights `κ v r'` of the block are those of `Kit.sum_abs_step_levSeq`. The
simulation is listed in the order `π`, whose inversions can be exchanged, and its first `k'`
locations in this order are the gadgets of the first `k` locations of `s`. Then for every
Hamiltonian model of the new list with coupling terms of norm at most `η`, at most `m` of them at
each location, and a time step `c ≥ 1` that separates its first `k'` locations from the others, the
law of the class `cls'` of the decoded final record is within `8 e + 3 e ^ 2` of the law of the
class `cls` times `κ`, from every initial state of the physical systems and the bath. -/
theorem sum_abs_step_levSeq_relist (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) {Q : ∀ m, (A m).Sh → Prop}
    (hQ : ∀ m σ, Q (m + 1) σ → (K m).Idle (Q m) σ) {L : ℕ} {s : KSpec (A L) Out} {k : ℕ}
    (hk : k ≤ s.n + 2) (hf : s.circ.FirstIn (Q L) 0) (hf' : s.circ.FirstIn (Q L) k)
    {η : ℝ} {m : ℕ} {ρ : Fin (s.n + 2) → ℝ}
    (hq : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq K L s).n + 2)) → E), IsLocallyBounded Wt (fun _ => (m : ℝ) * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF K fr t L s Φ = Ω, Wt Φ) ρ)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e)
    {R R' : Type} [Finite R] [DecidableEq R] [Fintype R'] [DecidableEq R']
    {cls : s.circ.Rec → R} {cls' : s.circ.Rec → R'} {tr : R' → R} (htr : ∀ o, cls o = tr (cls' o))
    (hcls : ∀ o o' : s.circ.Rec, (∀ j : Fin (s.n + 2), j.val < k → o j = o' j) → cls o = cls o')
    {E : R → R' → Matrix (s.B → Lb L) (s.B → Lb L) ℂ} (hE1 : ∀ v, ∑ r', E v r' = 1)
    (hEm : ∀ v r' r'', (E v r')ᴴ * E v r'' = if r' = r'' then E v r' else 0)
    {κ : R → R' → ℝ} (hκ0 : ∀ v r', 0 ≤ κ v r') (hκ1 : ∀ v, ∑ r', κ v r' ≤ 1)
    (hsupp : ∀ Ω ∈ 𝒢, ∀ v r', ∀ ξ ∈ s.circ.cutSpan (E v r') k Ω,
      ∀ y : s.circ.Rec × (s.B → Lb L), cls y.1 = v → cls' y.1 ≠ r' → ξ y = 0)
    (hpure : ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ ξ ∈ s.circ.prefSpan k Ω, ∀ ξ' ∈ s.circ.prefSpan k Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf cls v) * ((1 : Matrix s.circ.Rec s.circ.Rec ℂ) ⊗ₖ E v r')) *ᵥ ξ') =
        (κ v r' : ℂ) * (star ξ ⬝ᵥ (recD (indOf cls v) *ᵥ ξ')))
    {π : Equiv.Perm (Fin ((levSeq K L s).n + 2))} (hπ : (levSeq K L s).circ.SwapsOn π) {k' : ℕ}
    (hk' : ∀ j : Fin ((levSeq K L s).n + 2), j.val < k' ↔ (π j).val < cutSeq K L s k)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    {b : ((levSeq K L s).circ.relist π).Rec}
    {M : HamNoise.HamModel (kitData ((levSeq K L s).circ.relist π) b) H r}
    (hM : M.IsStepwise) {c : ℕ} (hc : ∀ i : Fin ((levSeq K L s).n + 2), M.time i < c ↔ i.val < k')
    (hcs : c ≤ M.steps) (hc1 : 1 ≤ c) (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) {h₀ : StateSp ((levSeq K L s).B → Lb 0) H}
    (h1 : ‖h₀‖ = 1) :
    ∑ r', |outDistQ (fun p => cls' (decRSeq K L s ((levSeq K L s).circ.relistRec π p.1)))
        (M.evolution (blankI b H h₀)) r' -
      κ (tr r') r' * outDistQ (fun p => cls (decRSeq K L s ((levSeq K L s).circ.relistRec π p.1)))
        (M.evolution (blankI b H h₀)) (tr r')| ≤ 8 * e + 3 * e ^ 2 := by
  classical
  set C := (levSeq K L s).circ with hC
  obtain ⟨J, hJ, Dec, hcut, hpre, hrec, hlog⟩ :=
    exists_seqDec_cut_pref (fr := fr) (t := t) hK hsz hQ L s
  let Lg : Matrix (s.B → Lb L) (s.B → Lb L) ℂ →ₗ[ℂ] _ :=
    ⟨⟨logSeq K L s, logSeq_add K L s⟩, logSeq_smul K L s⟩
  -- the cut of the new list, at most its length
  set k'' := min k' ((levSeq K L s).n + 2) with hk''
  have hk''' : ∀ j : Fin ((levSeq K L s).n + 2), j.val < k'' ↔ (π j).val < cutSeq K L s k :=
    fun j => (lt_min_iff.trans (and_iff_left j.isLt)).trans (hk' j)
  have hc' : ∀ i : Fin ((levSeq K L s).n + 2), M.time i < c ↔ i.val < k'' :=
    fun i => (hc i).trans (lt_min_iff.trans (and_iff_left i.isLt)).symm
  have hcut' := fun U => (ACircuit.isSpanDecoder_relist_cut hπ hk''' (logSeq K L s U)
    C.readR).comp (hcut U k hk hf hf')
  have hpre' := (ACircuit.isSpanDecoder_relist_pref hπ hk''' C.readR).comp (hpre k hk hf hf')
  have hrec' := (C.isRecDecoder_relistDec π fun p => decRSeq K L s p.1).comp id (fun _ => rfl) hrec
  have he' := (he.comap _ hq).comap (fun Φ => Φ.map π.toEmbedding)
    fun V _ _ Wt hW => isLocallyBounded_map_perm π hW
  exact HamModel.sum_abs_step_ham hM hc' hcs (min_le_right _ _) hc1 hη hm hrec' (Lg := Lg)
    (logSeq_one K L s) (fun U hU => logSeq_isometry K L s hU)
    (fun U ξ => compDec_actFst (C.relistDec_one_kronecker π (logSeq K L s U)) (hlog U) ξ)
    hcut' hpre' he' htr (fun o o' h => hcls _ _ (decRSeq_congr K L s k _ _ fun x hx => by
      rw [← π.apply_symm_apply x, ACircuit.relistRec_apply, ACircuit.relistRec_apply]
      exact h _ ((hk''' _).2 (by rwa [π.apply_symm_apply])))) hE1 hEm hκ0 hκ1 hsupp hpure h1

end Seq

end Kit

end HilbertMB
