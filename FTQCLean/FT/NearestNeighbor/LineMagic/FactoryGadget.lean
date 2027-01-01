/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryCirc

/-!
# Circuits that make a magic state

A circuit with magic slots (`BS5Fac.FCirc`) whose readout is a pair of bits, the frame bit of an
output qubit and an acceptance bit, *makes* a magic state (`BS5Fac.FCirc.Makes`) if every branch
leaves a product of a vector on the output qubit and a vector on the other qubits, and the output
is a multiple of the magic state with the frame bit read out, on the accepting branches and unless
the bad slots are in a given family; on the rejecting branches the state vanishes unless the bad
slots are in a second family. Such circuits are combined into repeated attempts in
`BS5Fac.FCirc.orElse` and put in front of the slots of a circuit in `BS5Fac.FCirc.front`.

## Main definitions

* `BS5Fac.FCirc.recd`, `BS5Fac.FCirc.branch`: the record and the state of a fault-free branch.
* `BS5Fac.FCirc.Makes`: the circuit makes a magic state.
* `BS5Fac.FCirc.empty`: no attempt.

## Main statements

* `BS5Fac.qrec_sub`: the record of a part of a program.
* `BS5Fac.FCirc.makes_empty`: no attempt always rejects.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.4 (distillation with postselection).
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec)
open BS5Compile (pmY hatW dlt is2)

set_option synthInstance.maxSize 1024

namespace BS5Fac

/-! ### Records and branches -/

/-- **The record of a fault-free branch** of a program that contains the program `P` of another
branch, with the labels and the qubits renamed, is the record of `P` on the labels of `P`. -/
theorem qrec_sub {Q L Q' L' : Type} [DecidableEq L] [DecidableEq L'] {P : List (L × Op Q)}
    {P' : List (L' × Op Q')} (hP : (P.map Prod.fst).Nodup) (hc : ∀ l, l ∈ P.map Prod.fst)
    (hP' : (P'.map Prod.fst).Nodup) (lab : L → L') (φ : Op Q → Op Q')
    (hφ : ∀ op, HTower.isMeas (φ op) = HTower.isMeas op)
    (h : ∀ x ∈ P, (lab x.1, φ x.2) ∈ P') (m : L' → Bool) (l : L) :
    qrec (fun _ => false) 0 P' m (lab l) = qrec (fun _ => false) 0 P (fun l => m (lab l)) l := by
  obtain ⟨⟨l', op⟩, hx, rfl⟩ := List.mem_map.mp (hc l)
  rw [DistillTower.qrec_zero _ _ hP', DistillTower.qrec_zero _ _ hP]
  have h1 := HTower.isMeasAt_of_mem hP hx
  have h2 := HTower.isMeasAt_of_mem hP' (h _ hx)
  unfold HTower.isMeasAt at h1 h2
  rw [h1, h2, hφ]

/-- **`1 ⊗ K` on a product vector** of two systems. -/
theorem liftM_inr_mulVec {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (K : Matrix (B → F2) (B → F2) ℂ) (a : (A → F2) → ℂ) (b : (B → F2) → ℂ) :
    (DistillTower.liftM Sum.inr K *ᵥ fun σ : A ⊕ B → F2 => a (σ ∘ Sum.inl) * b (σ ∘ Sum.inr)) =
      fun σ => a (σ ∘ Sum.inl) * (K *ᵥ b) (σ ∘ Sum.inr) := by
  have h := liftM_mulVec_prod (g := (Sum.inr : B → A ⊕ B)) Sum.inr_injective K b
    (fun τ => a (τ ∘ Sum.inl)) fun u σ => by rw [comp_extend_of_ne fun _ _ => Sum.inl_ne_inr]
  funext σ
  simpa only [mul_comm] using h σ

variable {Out : Type}

namespace FCirc

/-- The record of the fault-free branch `m`. -/
def recd (F : FCirc Out) (m : F.L → Bool) : F.L → Bool := qrec (fun _ => false) 0 F.prog m

/-- **The state of the fault-free branch `m`** on the slot vectors `w`, with the frame bits `f`
told to the circuit. -/
noncomputable def branch (F : FCirc Out) (f : F.S → Bool) (w : F.S → F2 → ℂ) (m : F.L → Bool) :
    (F.Q → F2) → ℂ := kprod (F.bas f (F.recd m)) 0 F.prog m *ᵥ F.inVec w

/-- **The circuit `G` makes the magic state of the kind `k` on the qubit `o`.** Its readout is a
frame bit and an acceptance bit. On every branch the state is a product of a vector `ν` on `o` and a
vector on the other qubits. Let the slots outside `B` hold their magic states, with the frame bits
told to the circuit. On an accepting branch `ν` is a multiple of the magic state with the frame bit
read out, unless `bad B`; on a rejecting branch `ν = 0`, unless `rej B`. If `z` holds, `ν` is a
multiple of `|0⟩` on every rejecting branch. -/
def Makes (G : FCirc (Bool × Bool)) (o : G.Q) (k : Bool) (z : Prop)
    (bad rej : Finset G.S → Prop) : Prop :=
  ∀ (f : G.S → Bool) (w : G.S → F2 → ℂ) (m : G.L → Bool),
    ∃ (ν : F2 → ℂ) (J : (G.Q → F2) → ℂ), (∀ σ a, J (Function.update σ o a) = J σ) ∧
      G.branch f w m = (fun σ => ν (σ o) * J σ) ∧
      (z → (G.ro f (G.recd m)).2 = false → ∃ c : ℂ, ν = c • dlt 0) ∧
      ∀ B : Finset G.S, (∀ s, s ∉ B → w s = magZ (G.kind s) (f s)) →
        ((G.ro f (G.recd m)).2 = true → ¬ bad B →
          ∃ c : ℂ, ν = c • magZ k (G.ro f (G.recd m)).1) ∧
        ((G.ro f (G.recd m)).2 = false → ¬ rej B → ν = 0)

/-- The output qubit is a slot, or the program acts on it. -/
def Ready (G : FCirc (Bool × Bool)) (o : G.Q) : Prop :=
  o ∈ Set.range G.sq ∨ ∃ x ∈ G.prog, o ∈ x.2.supp

/-! ### The circuit that only prepares `|0⟩` -/

/-- **The circuit without attempts**: it prepares its output qubit in `|0⟩` and rejects. -/
def empty : FCirc (Bool × Bool) where
  Q := Unit
  L := Unit
  Y := Empty
  A := Empty
  prog := [((), .prep ())]
  nodup := by simp
  complete _ := by simp
  sq s := s.elim Empty.elim Empty.elim
  sq_inj s := by rcases s with s | s <;> exact s.elim
  bas _ _ _ := false
  rk _ := 0
  ro _ _ := (false, false)

theorem wf_empty : empty.WF where
  sorted := List.pairwise_singleton _ _
  causal _ _ _ _ _ := rfl
  fresh q _ := BS5Inj.firstPrep_of_allPrep [((), Op.prep ())]
    (fun x hx => ⟨(), by rw [List.mem_singleton.mp hx]⟩) q

/-- A preparation of `|0⟩` on a qubit in `|0⟩`. -/
theorem kprod_prep_ket (m : Unit → Bool) :
    (kprod (fun _ => false) 0 [((), Op.prep ())] m *ᵥ piVec fun _ : Unit => dlt 0) =
      piVec fun _ => BS5Compile.bz (m ()) • dlt 0 := by
  rw [YRound.kprod_cons]
  simp only [kprod, List.foldl_nil, Matrix.one_mul, Pi.zero_apply, YRound.kraus_zero]
  rw [YRound.prepZ_piVec, YRound.prepZf_dlt]
  congr 1

theorem ready_empty : empty.Ready () :=
  .inr ⟨((), .prep ()), List.mem_cons_self, List.mem_cons_self⟩

theorem makes_empty (k : Bool) (bad : Finset empty.S → Prop) :
    empty.Makes () k True bad fun _ => True := by
  intro f w m
  have e : empty.inVec w = piVec fun _ : Unit => dlt 0 := funext fun σ => by
    have h : (∀ q, q ∉ Set.range empty.sq → σ q = 0) ↔ σ () = 0 :=
      ⟨fun h => h () fun ⟨s, _⟩ => by rcases s with s | s <;> exact s.elim, fun h _ _ => h⟩
    have h1 : ∏ s : empty.S, w s (σ (empty.sq s)) = 1 :=
      Finset.prod_eq_one fun s _ => by rcases s with s | s <;> exact s.elim
    simp only [inVec, h1, h, one_mul, piVec, univ_unique, prod_singleton, dlt]
  refine ⟨BS5Compile.bz (m ()) • dlt 0, fun _ => 1, fun _ _ => rfl, ?_, fun _ _ => ⟨_, rfl⟩,
    fun B _ => ⟨fun h => absurd h (by simp [empty]), fun _ h => absurd trivial h⟩⟩
  rw [branch, e]
  refine (kprod_prep_ket m).trans (funext fun σ => ?_)
  simp [piVec]

end FCirc

end BS5Fac
