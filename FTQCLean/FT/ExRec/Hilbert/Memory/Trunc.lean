/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Base
import FTQCLean.FT.Threshold.Noise.RealizedDrop

/-!
# Dropping the last locations of a circuit with memory

A circuit with a noiseless classical memory whose readout reads the memory only, not the register,
has the same outcome distribution under every noise without its last locations, provided these
do not change the memory. Each of them, faulty or not, is trace preserving and keeps the memory,
so it keeps the weight of every value of the memory, which is all the readout sees.

`CMCircuit.trunc C n' h` is the circuit of the first `n' + 2` locations of `C`. A realization
of `C` confined to the fault path `Φ` restricts to a realization of the truncated circuit
confined to the faults of `Φ` among its locations, with the same outcome distribution.

## Main definitions

* `CMCircuit.truncEmb`: the locations of the truncated circuit among those of `C`.
* `CMCircuit.trunc`: **the circuit of the first `n' + 2` locations.**
* `CMCircuit.ViewRealization.trunc`: the restriction of a realization.

## Main statements

* `CMCircuit.ViewRealization.out_trunc`: the restriction has the same outcome distribution.
* `CMCircuit.noisyMeets_realizedDrop_trunc`, `CMCircuit.noisyEnvAny_realizedDrop_trunc`: **the
  realizations of `C` are realized in the truncated circuit**, with the faults kept.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

namespace CKFam

variable {X M : Type} [Fintype X] [DecidableEq X]

/-- **A chain of instruments that keep the memory keeps the memory.** -/
theorem nxt_chain_eq {f : ℕ → CKFam X M} {a : ℕ} (hf : ∀ t, a ≤ t → ∀ m k, (f t).nxt m k = m) :
    ∀ p m k, (chain f a p).nxt m k = m
  | 0, _, _ => rfl
  | p + 1, m, k => by
    change (f (a + p)).nxt ((chain f a p).nxt m k.1) k.2 = m
    rw [hf (a + p) (Nat.le_add_right a p), nxt_chain_eq hf p m k.1]

variable [Fintype M] [DecidableEq M]

/-- **A trace-preserving instrument that keeps the memory keeps the trace of every branch.** -/
theorem trace_step_of_nxt_eq {F : CKFam X M} (hF : F.IsTP) (hnxt : ∀ m k, F.nxt m k = m)
    (ρ : M → Matrix X X ℂ) (m' : M) : (F.step ρ m').trace = (ρ m').trace := by
  have h : F.step ρ m' = (F.fam m').app (ρ m') := by
    simp only [step, hnxt]
    rw [Finset.sum_eq_single m' (fun m _ hm => Finset.sum_eq_zero fun k _ => ite_eq_right hm)
      (fun h => absurd (mem_univ _) h)]
    exact Finset.sum_congr rfl fun k _ => ite_eq_left rfl
  rw [h, KFam.trace_app (hF m')]

/-- **A chain of trace-preserving instruments that keep the memory keeps the trace of every
branch.** -/
theorem trace_chain_step {f : ℕ → CKFam X M} {a : ℕ} (htp : ∀ t, a ≤ t → (f t).IsTP)
    (hf : ∀ t, a ≤ t → ∀ m k, (f t).nxt m k = m) (p : ℕ) (ρ : M → Matrix X X ℂ) (m : M) :
    ((chain f a p).step ρ m).trace = (ρ m).trace := by
  have htp' : (chain f a p).IsTP := by
    induction p with
    | zero => exact isTP_one
    | succ p ih => exact (htp (a + p) (Nat.le_add_right a p)).comp ih
  exact trace_step_of_nxt_eq htp' (nxt_chain_eq hf p) ρ m

end CKFam

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-- **The locations of the first `n' + 2`** among the locations of a circuit with `n + 2`
locations. -/
def truncEmb {n' : ℕ} (h : n' ≤ n) : Fin (n' + 2) ↪ Fin (n + 2) :=
  Fin.castLEEmb (Nat.add_le_add_right h 2)

@[simp]
theorem truncEmb_val {n' : ℕ} (h : n' ≤ n) (j : Fin (n' + 2)) : (truncEmb h j).val = j.val :=
  rfl

/-- **The circuit of the first `n' + 2` locations of `C`**: the locations `0, …, n' + 1` of `C`
on the same register, with the same memory, input and readout.

It is reducible, so that the outcomes of the truncated circuit are those of `C` at every
transparency. -/
@[reducible]
def trunc (n' : ℕ) (h : n' ≤ n) : CMCircuit n' L M Out where
  O j := C.O (truncEmb h j)
  gate j := C.gate (truncEmb h j)
  gate_proj j := C.gate_proj (truncEmb h j)
  upd j := C.upd (truncEmb h j)
  input := C.input
  input_norm := C.input_norm
  m0 := C.m0
  read := C.read

namespace ViewRealization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The restriction of a realization to the first `n' + 2` locations**, confined to any fault
path `F'` containing the faults of `F` among them. -/
def trunc (r : C.ViewRealization R F) {n' : ℕ} (h : n' ≤ n) {F' : Finset (Fin (n' + 2))}
    (hF : ∀ j ∉ F', truncEmb h j ∉ F) : (C.trunc n' h).ViewRealization R F' where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  I j := r.I (truncEmb h j)
  op j := r.op (truncEmb h j)
  outc j := r.outc (truncEmb h j)
  tp j := r.tp (truncEmb h j)
  ideal j hj := r.ideal (truncEmb h j) (hF j hj)

variable [Fintype M] [DecidableEq M]

/-- The restriction has the states of the realization after the first `t ≤ n' + 2` locations. -/
theorem state_trunc (r : C.ViewRealization R F) {n' : ℕ} (h : n' ≤ n)
    {F' : Finset (Fin (n' + 2))} (hF : ∀ j ∉ F', truncEmb h j ∉ F) :
    ∀ t, t ≤ n' + 2 → (r.trunc h hF).toRealization.state t = r.toRealization.state t
  | 0, _ => rfl
  | t + 1, ht => by
    rw [Realization.state_succ, Realization.state_succ, state_trunc r h hF t (by omega)]
    have h1 : (r.trunc h hF).toRealization.locN t = (r.trunc h hF).loc ⟨t, by omega⟩ :=
      dite_eq_left (by omega)
    have h2 : r.toRealization.locN t = r.loc ⟨t, by omega⟩ := dite_eq_left (by omega)
    rw [h1, h2]
    rfl

omit [DecidableEq L] [DecidableEq R] in
/-- The outcome distribution of a realization whose readout reads the memory only: the trace of
the state above each value of the memory. -/
theorem sum_filter_diag_eq [DecidableEq Out] {rd : L → Out} (hrd : ∀ x y, rd x = rd y)
    (ρ : Matrix (L × R) (L × R) ℂ) (o : Out) :
    ∑ x with rd x = o, ∑ e, (ρ (x, e) (x, e)).re = if ∃ x, rd x = o then ρ.trace.re else 0 := by
  split_ifs with hx
  · obtain ⟨x₀, hx₀⟩ := hx
    rw [filter_true_of_mem fun x _ => (hrd x x₀).trans hx₀, trace, Complex.re_sum,
      Fintype.sum_prod_type]
    rfl
  · rw [filter_false_of_mem fun x _ hx' => hx ⟨x, hx'⟩, sum_empty]

/-- **Dropping the last locations keeps the outcome distribution**, when the readout reads the
memory only and the dropped locations keep the memory. -/
theorem out_trunc [DecidableEq Out] (r : C.ViewRealization R F) {n' : ℕ} (h : n' ≤ n)
    {F' : Finset (Fin (n' + 2))} (hF : ∀ j ∉ F', truncEmb h j ∉ F)
    (hupd : ∀ j : Fin (n + 2), n' + 2 ≤ j.val → ∀ m o, C.upd j m o = m)
    (hread : ∀ m x y, C.read m x = C.read m y) : (r.trunc h hF).out = r.out := by
  have hs : ∀ m : M, (r.toRealization.state (n + 2) m).trace =
      ((r.trunc h hF).toRealization.state (n' + 2) m).trace := fun m => by
    rw [state_trunc r h hF _ le_rfl]
    have e : n + 2 = n' + 2 + (n - n') := by omega
    rw [e, Realization.state, CKFam.step_chain_add, ← Realization.state, zero_add]
    refine CKFam.trace_chain_step (fun t _ => r.toRealization.isTP_locN t) (fun t ht => ?_)
      _ _ m
    by_cases ht' : t < n + 2
    · rw [show r.toRealization.locN t = r.toRealization.loc ⟨t, ht'⟩ from dite_eq_left ht']
      exact fun m _ => hupd ⟨t, ht'⟩ ht m _
    · rw [show r.toRealization.locN t = CKFam.one from dite_eq_right ht']
      exact fun _ _ => rfl
  funext o
  change ∑ mr, ∑ x with C.read mr x = o, ∑ e,
      (((r.trunc h hF).toRealization.state (n' + 2)) mr (x, e) (x, e)).re =
    ∑ mr, ∑ x with C.read mr x = o, ∑ e, ((r.toRealization.state (n + 2)) mr (x, e) (x, e)).re
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_filter_diag_eq (hread m), sum_filter_diag_eq (hread m)]
  exact congrArg (fun z : ℂ => if ∃ x, C.read m x = o then z.re else 0) (hs m).symm

omit [Fintype M] [DecidableEq M] in
/-- The restriction of a realization meeting conditions meets the conditions of the kept
locations, with the kept faults. -/
theorem Meets.trunc {r : C.ViewRealization R univ} {Φ : Finset (Fin (n + 2))}
    {P Q : C.LocCond R} (hr : r.Meets Φ P Q) {n' : ℕ} (h : n' ≤ n) :
    (r.trunc h fun j hj => absurd (mem_univ j) hj).Meets (Φ.preimage (truncEmb h)
      (truncEmb h).injective.injOn) (fun j => P (truncEmb h j)) fun j => Q (truncEmb h j) :=
  ⟨fun _ hj m => hr.1 _ (fun h' => hj (mem_preimage.2 h')) m, fun _ m => hr.2 _ m⟩

end ViewRealization

section Noisy

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- **A class of realizations is realized in the class of the truncated circuit**, with the
conditions of the kept locations and the faults among them, when the readout reads the memory
only and the dropped locations keep the memory. -/
theorem noisyMeets_realizedDrop_trunc (ℰ : FinEnv → Type) [∀ i, Fintype (ℰ i)]
    [∀ i, DecidableEq (ℰ i)] (P Q : ∀ i, C.LocCond (ℰ i))
    (hP : ∀ i (r : C.ViewRealization (ℰ i) univ), r.Meets ∅ (P i) (Q i) → r.out = C.ideal)
    {n' : ℕ} (h : n' ≤ n)
    (hP' : ∀ i (r : (C.trunc n' h).ViewRealization (ℰ i) univ),
      r.Meets ∅ (fun j => P i (truncEmb h j)) (fun j => Q i (truncEmb h j)) →
        r.out = (C.trunc n' h).ideal)
    (hupd : ∀ j : Fin (n + 2), n' + 2 ≤ j.val → ∀ m o, C.upd j m o = m)
    (hread : ∀ m x y, C.read m x = C.read m y) :
    (C.noisyMeets ℰ P Q hP).RealizedDrop ((C.trunc n' h).noisyMeets ℰ
      (fun i j => P i (truncEmb h j)) (fun i j => Q i (truncEmb h j)) hP') (truncEmb h) :=
  fun _ r => ⟨⟨r.1, _, r.2.property.trunc h⟩,
    r.2.val.out_trunc h (fun j hj => absurd (mem_univ j) hj) hupd hread⟩

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]

/-- **The realizations of the noise of Definition 14.1 with environment blocks are realized in
the truncated circuit**, with the blocks of the kept locations and the same environment blocks,
when the readout reads the memory only and the dropped locations keep the memory. -/
theorem noisyEnvAny_realizedDrop_trunc (C : CMCircuit n (B → Lb) M Out)
    (blk : Fin (n + 2) → Finset B) (En : Finset B) {n' : ℕ} (h : n' ≤ n)
    (hupd : ∀ j : Fin (n + 2), n' + 2 ≤ j.val → ∀ m o, C.upd j m o = m)
    (hread : ∀ m x y, C.read m x = C.read m y) :
    (C.noisyEnvAny blk En).RealizedDrop
      ((C.trunc n' h).noisyEnvAny (fun j => blk (truncEmb h j)) En) (truncEmb h) :=
  C.noisyMeets_realizedDrop_trunc _ _ _ _ h _ hupd hread

end Noisy

end CMCircuit

end HilbertStrip
