/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.View
import FTQCLean.FT.ExRec.SharedEnvironment.Ext

/-!
# A circuit with classical control with another memory

A circuit with classical control (Gottesman, Definition 10.1) reads its memory only through the
instrument it selects at each location and through the readout. Two circuits with the same
locations, outcomes and input, whose memories are related by a map `π` that carries the
selected instruments, the updates and the readout of the first to those of the second on every
memory the first can reach, have the same noisy outcome distributions: the faults of
Definition 14.1 see only the selected instrument, so a realization of the second circuit is a
realization of the first with the same outcome distribution.

The memories the first circuit can reach are those reachable from its initial memory by its
classical update with arbitrary outcomes (`CMCircuit.Reach`). This set is closed under every
transition, faulty outcomes included, by definition: it is a property of the classical update
alone.

## Main definitions

* `HilbertStrip.CMCircuit.reMem`: a circuit with the outcomes and input of `C` and another
  memory, gates, updates and readout.
* `HilbertStrip.CMCircuit.Reach`: the memories reachable before a location.

## Main statements

* `HilbertStrip.CMCircuit.noisyEnvAny_realizedIn_reMem`: **the noise with environment blocks on
  `C` is realized on the circuit with the other memory.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 and 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]

/-- **`C` with another classical memory**: the outcomes and input of `C`, with new gates,
updates, initial memory and readout. -/
def reMem (C : CMCircuit n L M Out) {M₁ : Type} (gate : ∀ j, M₁ → C.O j → Matrix L L ℂ)
    (gate_proj : ∀ j m, (KFam.mk (C.O j) (gate j m)).IsProj) (upd : ∀ j, M₁ → C.O j → M₁)
    (m0 : M₁) (read : M₁ → L → Out) : CMCircuit n L M₁ Out where
  O := C.O
  gate := gate
  gate_proj := gate_proj
  upd := upd
  input := C.input
  input_norm := C.input_norm
  m0 := m0
  read := read

/-- **The memories reachable before the location `t`**: from the initial memory, by the classical
update with any outcomes. -/
def Reach (C : CMCircuit n L M Out) : ℕ → Set M
  | 0 => {C.m0}
  | t + 1 => if h : t < n + 2 then {m' | ∃ m ∈ C.Reach t, ∃ o, m' = C.upd ⟨t, h⟩ m o}
      else C.Reach t

theorem mem_reach_zero (C : CMCircuit n L M Out) : C.m0 ∈ C.Reach 0 :=
  rfl

/-- **The reachable memories are closed under every transition**, with any outcome. -/
theorem upd_mem_reach (C : CMCircuit n L M Out) {j : Fin (n + 2)} {m : M} (hm : m ∈ C.Reach j)
    (o : C.O j) : C.upd j m o ∈ C.Reach (j + 1) := by
  change C.upd j m o ∈ (if h : j.val < n + 2 then _ else _)
  rw [dite_eq_left j.isLt]
  exact ⟨m, hm, o, rfl⟩

theorem reach_succ_of_le (C : CMCircuit n L M Out) {t : ℕ} (ht : n + 2 ≤ t) :
    C.Reach (t + 1) = C.Reach t := by
  change (if h : t < n + 2 then _ else _) = _
  rw [dite_eq_right (by omega)]

end CMCircuit

/-! ### Summing over the fibres of the memory map -/

namespace CKFam

variable {X M₁ M₂ : Type} [Fintype X] [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂]

/-- A classical-quantum state summed over the fibres of `π`. -/
def fibre (π : M₁ → M₂) (ρ : M₁ → Matrix X X ℂ) : M₂ → Matrix X X ℂ :=
  fun d => ∑ m with π m = d, ρ m

/-- **A step supported where two memory-controlled instruments agree through `π`** acts on the
states summed over the fibres of `π` as the second instrument. -/
theorem fibre_step (F₁ : CKFam X M₁) (F₂ : CKFam X M₂) (π : M₁ → M₂) (ρ : M₁ → Matrix X X ℂ)
    (hF : ∀ m d, ∑ k, (if π (F₁.nxt m k) = d then (F₁.fam m).op k * ρ m * ((F₁.fam m).op k)ᴴ
      else 0) = ∑ k, (if F₂.nxt (π m) k = d then
        (F₂.fam (π m)).op k * ρ m * ((F₂.fam (π m)).op k)ᴴ else 0)) :
    fibre π (F₁.step ρ) = F₂.step (fibre π ρ) := by
  funext d
  simp only [fibre, step]
  calc ∑ m' with π m' = d, ∑ m, ∑ k,
        (if F₁.nxt m k = m' then (F₁.fam m).op k * ρ m * ((F₁.fam m).op k)ᴴ else 0)
      = ∑ m, ∑ k, (if π (F₁.nxt m k) = d then (F₁.fam m).op k * ρ m * ((F₁.fam m).op k)ᴴ
          else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite_eq (univ.filter fun m' => π m' = d)]
        simp only [mem_filter, mem_univ, true_and]
    _ = ∑ m, ∑ k, (if F₂.nxt (π m) k = d then
          (F₂.fam (π m)).op k * ρ m * ((F₂.fam (π m)).op k)ᴴ else 0) :=
        Finset.sum_congr rfl fun m _ => hF m d
    _ = _ := by
        rw [← Finset.sum_fiberwise univ π]
        refine Finset.sum_congr rfl fun d' _ => ?_
        calc ∑ m with π m = d', ∑ k, (if F₂.nxt (π m) k = d then
              (F₂.fam (π m)).op k * ρ m * ((F₂.fam (π m)).op k)ᴴ else 0)
            = ∑ m with π m = d', ∑ k, (if F₂.nxt d' k = d then
                (F₂.fam d').op k * ρ m * ((F₂.fam d').op k)ᴴ else 0) :=
              Finset.sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs
              · rw [Matrix.mul_sum, Matrix.sum_mul]
              · exact Finset.sum_const_zero

/-- A step from a state supported on `S`, whose transitions from `S` land in `S'`, is supported
on `S'`. -/
theorem step_eq_zero (F : CKFam X M₁) {S S' : Set M₁} {ρ : M₁ → Matrix X X ℂ}
    (hρ : ∀ m ∉ S, ρ m = 0) (hF : ∀ m ∈ S, ∀ k, F.nxt m k ∈ S') {m' : M₁} (hm' : m' ∉ S') :
    F.step ρ m' = 0 := by
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hm : m ∈ S
  · exact ite_eq_right fun h : F.nxt m k = m' => hm' (h ▸ hF m hm k)
  · rw [hρ m hm, Matrix.mul_zero, Matrix.zero_mul, ite_self]

end CKFam

/-! ### Ideal locations with unused Kraus operators -/

section Ideal

variable {L R : Type} [Fintype R] [DecidableEq R]

/-- **Zero Kraus operators keep a location ideal.** -/
theorem IdealCM.sum_zero {G : KFam L} {K : KFam (L × R)}
    {cl : K.idx → G.idx} (h : IdealCM G K cl) :
    IdealCM G ⟨K.idx ⊕ G.idx, Sum.elim K.op 0⟩ (Sum.elim cl id) := by
  obtain ⟨A, hA, hS⟩ := h
  refine ⟨Sum.elim A 0, fun k => ?_, fun a => ?_⟩
  · rcases k with k | o
    · exact hA k
    · exact (kronecker_zero _).symm
  · classical
    rw [← hS a, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Pi.zero_apply, conjTranspose_zero, mul_zero]
    exact add_eq_left.2 (Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl)

/-- **The ideal instrument with the identity on the environment**, with zero Kraus operators
added, is an ideal location. -/
theorem idealCM_zero_extOne (G : KFam L) (I : Type) [Fintype I]
    (c : I → G.idx) :
    IdealCM (R := R) G ⟨I ⊕ G.idx, Sum.elim 0 fun o => G.op o ⊗ₖ 1⟩ (Sum.elim c id) := by
  refine ⟨Sum.elim 0 1, fun k => ?_, fun a => ?_⟩
  · rcases k with k | o
    · exact (kronecker_zero _).symm
    · rfl
  · classical
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Pi.zero_apply, conjTranspose_zero, mul_zero,
      Pi.one_apply, conjTranspose_one, mul_one]
    simp only [ite_self, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte, zero_add]

end Ideal

/-! ### The simulating realization -/

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
  {M₁ : Type} {R : Type} [Fintype R] [DecidableEq R]

namespace ViewRealization

open Classical in
/-- The Kraus operators of the circuit with the other memory at the gate `G`: those of `r` if
`G` is a gate of `C`, the ideal ones with the identity on the environment otherwise. -/
noncomputable def reMemOp (r : C.ViewRealization R univ) (j : Fin (n + 2))
    (G : C.O j → Matrix L L ℂ) : r.I j ⊕ C.O j → Matrix (L × R) (L × R) ℂ :=
  if ∃ m, C.gate j m = G then Sum.elim (r.op j G) (fun _ => 0)
  else Sum.elim (fun _ => 0) fun o => G o ⊗ₖ 1

theorem reMemOp_of_eq (r : C.ViewRealization R univ) {j : Fin (n + 2)} {m : M}
    {G : C.O j → Matrix L L ℂ} (h : C.gate j m = G) :
    r.reMemOp j G = Sum.elim (r.op j G) (fun _ => 0) :=
  ite_eq_left ⟨m, h⟩

theorem reMemOp_of_not (r : C.ViewRealization R univ) {j : Fin (n + 2)}
    {G : C.O j → Matrix L L ℂ} (h : ¬ ∃ m, C.gate j m = G) :
    r.reMemOp j G = Sum.elim (fun _ => 0) fun o => G o ⊗ₖ 1 :=
  ite_eq_right h

/-- **A realization of `C` as a realization of the circuit with the other memory**: the same
environment and the same Kraus operators at the gates of `C`. -/
noncomputable def reMem (r : C.ViewRealization R univ) (gate : ∀ j, M₁ → C.O j → Matrix L L ℂ)
    (gate_proj : ∀ j m, (KFam.mk (C.O j) (gate j m)).IsProj) (upd : ∀ j, M₁ → C.O j → M₁)
    (m0 : M₁) (read : M₁ → L → Out) :
    (C.reMem gate gate_proj upd m0 read).ViewRealization R univ where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  I j := r.I j ⊕ C.O j
  op j G := r.reMemOp j G
  outc j G := Sum.elim (r.outc j G) id
  tp j m := by
    by_cases h : ∃ m', C.gate j m' = gate j m
    · obtain ⟨m', hm'⟩ := h
      change ∑ k, (r.reMemOp j (gate j m) k)ᴴ * r.reMemOp j (gate j m) k = 1
      rw [r.reMemOp_of_eq hm', Fintype.sum_sum_type, ← hm', ← r.tp j m']
      simp only [Sum.elim_inl, Sum.elim_inr, conjTranspose_zero, Matrix.mul_zero,
        Finset.sum_const_zero, add_zero]
    · have hI := (idealCM_zero_extOne (R := R) (KFam.mk (C.O j) (gate j m)) (r.I j)
        (r.outc j (gate j m))).idealOn.isTP (gate_proj j m).tp
      change ∑ k, (r.reMemOp j (gate j m) k)ᴴ * r.reMemOp j (gate j m) k = 1
      rw [r.reMemOp_of_not h]
      exact hI
  ideal j hj := absurd (mem_univ j) hj

variable [Fintype M] [DecidableEq M] [Fintype M₁] [DecidableEq M₁] (r : C.ViewRealization R univ)
  {gate : ∀ j, M₁ → C.O j → Matrix L L ℂ}
  {gate_proj : ∀ j m, (KFam.mk (C.O j) (gate j m)).IsProj} {upd : ∀ j, M₁ → C.O j → M₁}
  {m0 : M₁} {read : M₁ → L → Out} {π : M₁ → M}

/-- **The states of the two realizations agree over the fibres of `π`**, and the state of the
circuit with the other memory vanishes off the reachable memories. -/
theorem reMem_state (hπ0 : π m0 = C.m0)
    (hg : ∀ (j : Fin (n + 2)) m, m ∈ (C.reMem gate gate_proj upd m0 read).Reach j →
      gate j m = C.gate j (π m))
    (hu : ∀ (j : Fin (n + 2)) m o, m ∈ (C.reMem gate gate_proj upd m0 read).Reach j →
      π (upd j m o) = C.upd j (π m) o) (t : ℕ) :
    (∀ m ∉ (C.reMem gate gate_proj upd m0 read).Reach t,
      (r.reMem gate gate_proj upd m0 read).toRealization.state t m = 0) ∧
      CKFam.fibre π ((r.reMem gate gate_proj upd m0 read).toRealization.state t) =
        r.toRealization.state t := by
  set r₁ := r.reMem gate gate_proj upd m0 read
  induction t with
  | zero =>
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [Realization.state, CKFam.chain, CKFam.step_one]
      exact Pi.single_eq_of_ne hm _
    · funext d
      simp only [CKFam.fibre, Realization.state, CKFam.chain, CKFam.step_one]
      change ∑ m with π m = d,
          (Pi.single m0 (C.inState ⊗ₖ r.env) : M₁ → Matrix (L × R) (L × R) ℂ) m =
        (Pi.single C.m0 (C.inState ⊗ₖ r.env) : M → Matrix (L × R) (L × R) ℂ) d
      simp only [Pi.single_apply]
      rw [Finset.sum_ite_eq' (univ.filter fun m => π m = d) m0]
      simp only [mem_filter, mem_univ, true_and, hπ0, eq_comm]
  | succ t ih =>
    rw [Realization.state_succ, Realization.state_succ]
    by_cases ht : t < n + 2
    · rw [Realization.locN, Realization.locN, dite_eq_left ht, dite_eq_left ht]
      refine ⟨fun m hm => CKFam.step_eq_zero _ ih.1 (fun m hm k => ?_) hm, ?_⟩
      · exact (C.reMem gate gate_proj upd m0 read).upd_mem_reach (j := ⟨t, ht⟩) hm _
      · rw [← ih.2]
        refine CKFam.fibre_step _ _ π _ fun m d => ?_
        by_cases hm : m ∈ (C.reMem gate gate_proj upd m0 read).Reach t
        · have hG := hg ⟨t, ht⟩ m hm
          change ∑ k, (if π (upd ⟨t, ht⟩ m (Sum.elim (r.outc ⟨t, ht⟩ (gate ⟨t, ht⟩ m)) id k)) = d
              then r.reMemOp ⟨t, ht⟩ (gate ⟨t, ht⟩ m) k * _ *
                (r.reMemOp ⟨t, ht⟩ (gate ⟨t, ht⟩ m) k)ᴴ else 0) =
            ∑ k, (if C.upd ⟨t, ht⟩ (π m) (r.outc ⟨t, ht⟩ (C.gate ⟨t, ht⟩ (π m)) k) = d
              then r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ (π m)) k * _ *
                (r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ (π m)) k)ᴴ else 0)
          rw [hG, r.reMemOp_of_eq (m := π m) rfl, Fintype.sum_sum_type]
          refine (add_eq_left.2 (Finset.sum_eq_zero fun o _ => ?_)).trans
            (Finset.sum_congr rfl fun k _ => ?_)
          · simp
          · have hu' : ∀ o, π (upd ⟨t, ht⟩ m o) = C.upd ⟨t, ht⟩ (π m) o := fun o =>
              hu ⟨t, ht⟩ m o hm
            simp only [Sum.elim_inl, hu']
        · refine (Finset.sum_eq_zero fun k _ => ?_).trans (Finset.sum_eq_zero fun k _ => ?_).symm
          · rw [ih.1 m hm]
            simp
          · rw [ih.1 m hm]
            simp
    · rw [Realization.locN, Realization.locN, dite_eq_right ht, dite_eq_right ht,
        CKFam.step_one, CKFam.step_one, (C.reMem gate gate_proj upd m0 read).reach_succ_of_le
          (by omega)]
      exact ih

/-- **The two realizations have the same outcome distribution.** -/
theorem reMem_out [DecidableEq Out] (hπ0 : π m0 = C.m0)
    (hg : ∀ (j : Fin (n + 2)) m, m ∈ (C.reMem gate gate_proj upd m0 read).Reach j →
      gate j m = C.gate j (π m))
    (hu : ∀ (j : Fin (n + 2)) m o, m ∈ (C.reMem gate gate_proj upd m0 read).Reach j →
      π (upd j m o) = C.upd j (π m) o)
    (hr : ∀ m ∈ (C.reMem gate gate_proj upd m0 read).Reach (n + 2), read m = C.read (π m)) :
    (r.reMem gate gate_proj upd m0 read).out = r.out := by
  funext o
  obtain ⟨h0, hf⟩ := r.reMem_state hπ0 hg hu (n + 2)
  set S₁ : M₁ → Matrix (L × R) (L × R) ℂ :=
    (r.reMem gate gate_proj upd m0 read).toRealization.state (n + 2)
  change ∑ m, ∑ x with read m x = o, ∑ e, (S₁ m (x, e) (x, e)).re =
    ∑ d, ∑ x with C.read d x = o, ∑ e, (r.toRealization.state (n + 2) d (x, e) (x, e)).re
  rw [← hf]
  calc ∑ m, ∑ x with read m x = o, ∑ e, (S₁ m (x, e) (x, e)).re
      = ∑ m, ∑ x with C.read (π m) x = o, ∑ e, (S₁ m (x, e) (x, e)).re := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∈ (C.reMem gate gate_proj upd m0 read).Reach (n + 2)
        · rw [hr m hm]
        · simp [h0 m hm]
    _ = ∑ d, ∑ m with π m = d, ∑ x with C.read d x = o, ∑ e, (S₁ m (x, e) (x, e)).re := by
        rw [← Finset.sum_fiberwise univ π]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m hm => ?_
        rw [(mem_filter.1 hm).2]
    _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [CKFam.fibre]
        rw [Matrix.sum_apply, Complex.re_sum]

end ViewRealization

section Noisy

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out] [Fintype M₁] [DecidableEq M₁]

/-- **The noise with environment blocks on `C` is realized on the circuit with the other
memory**, if `π` carries the selected instruments, the updates and the readout of the reachable
memories to those of `C`, and every instrument of the circuit with the other memory acts on the
blocks of its location outside `En`. -/
theorem noisyEnvAny_realizedIn_reMem (C : CMCircuit n (B → Lb) M Out)
    (blk : Fin (n + 2) → Finset B) (En : Finset B)
    {gate : ∀ j, M₁ → C.O j → Matrix (B → Lb) (B → Lb) ℂ}
    {gate_proj : ∀ j m, (KFam.mk (C.O j) (gate j m)).IsProj} {upd : ∀ j, M₁ → C.O j → M₁}
    {m0 : M₁} {read : M₁ → (B → Lb) → Out} (π : M₁ → M) (hπ0 : π m0 = C.m0)
    (hg : ∀ (j : Fin (n + 2)) m, m ∈ (C.reMem gate gate_proj upd m0 read).Reach j →
      gate j m = C.gate j (π m))
    (hu : ∀ (j : Fin (n + 2)) m o, m ∈ (C.reMem gate gate_proj upd m0 read).Reach j →
      π (upd j m o) = C.upd j (π m) o)
    (hr : ∀ m ∈ (C.reMem gate gate_proj upd m0 read).Reach (n + 2), read m = C.read (π m))
    (hloc : ∀ j m o, Matrix.IsSupportedOn (X := fun _ : B => Lb) (gate j m o) (blk j \ En)) :
    (C.noisyEnvAny blk En).RealizedIn
      ((C.reMem gate gate_proj upd m0 read).noisyEnvAny blk En) := by
  rintro Φ ⟨i, r, hm⟩
  refine ⟨⟨i, r.reMem gate gate_proj upd m0 read, fun j hj m => ?_, fun j m k => ?_⟩,
    r.reMem_out hπ0 hg hu hr⟩
  · change IdealCM ⟨C.O j, gate j m⟩ ⟨r.I j ⊕ C.O j, r.reMemOp j (gate j m)⟩
      (Sum.elim (r.outc j (gate j m)) id)
    by_cases h : ∃ m', C.gate j m' = gate j m
    · obtain ⟨m', hm'⟩ := h
      rw [r.reMemOp_of_eq hm', ← hm']
      exact (hm.1 j hj m').sum_zero
    · rw [r.reMemOp_of_not h]
      exact idealCM_zero_extOne _ _ _
  · change HilbertMB.IsBlockLocal (r.reMemOp j (gate j m) k) (blk j) ∧
      HilbertMB.RegOff (r.reMemOp j (gate j m) k) En
    by_cases h : ∃ m', C.gate j m' = gate j m
    · obtain ⟨m', hm'⟩ := h
      rw [r.reMemOp_of_eq hm', ← hm']
      rcases k with k | o
      · exact hm.2 j m' k
      · exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, HilbertMB.regOff_zero _⟩
    · rw [r.reMemOp_of_not h]
      rcases k with k | o
      · exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, HilbertMB.regOff_zero _⟩
      · exact ⟨HilbertMB.isBlockLocal_kronecker ((hloc j m o).mono sdiff_subset)
          (Matrix.isSupportedOn_one (X := fun _ : B => i.1) _),
          HilbertMB.regOff_kronecker ((hloc j m o).mono fun b hb =>
            mem_compl.2 (mem_sdiff.1 hb).2) 1⟩

end Noisy

end CMCircuit

end HilbertStrip
