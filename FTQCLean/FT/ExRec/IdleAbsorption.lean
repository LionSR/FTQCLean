/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.FamilyList
import FTQCLean.FT.ExRec.Hilbert.Memory.Reorder
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClass

/-!
# Circuits with additional identity locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1, item 3 (wait
locations), and Definition 14.1 (noise with a persistent environment).

Let `C'` be the circuit `C` with additional locations at which the gate is the identity and the
memory does not change. Every location `y` of `C'` belongs to the group of a location `a y` of `C`,
where `a` is monotone, and `c j` is the location `j` of `C` in `C'`. A realization of `C'` with
completely positive faults that see the selected gate is a realization of `C`: the location `j` of
`C` is the composition of the locations of its group, and it is faulty if one of them is. The
environment and the final state are the same, and the locations are composed in the order in which
`C'` lists them, so the environment may be shared by all the locations.

## Main statements

* `KFam.IsEnvTP.comp_idealCM`: an ideal location with a family acting on the environment only after
  it is an ideal location of the same instrument.
* `CMCircuit.exists_real_of_idle`: **the realization of `C`**, with the final state of the given one
  and with Kraus operators that are products of those of the group.
* `CMCircuit.exists_real_noisySharedAny_of_idle`: the statement for the noise with one environment
  shared by all locations (`CMCircuit.noisySharedAny`). An additional location without a fault acts
  on the environment only, so nothing is assumed about its blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 10.3 and 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

/-- **The run of a realization is the composition of the steps of its locations.** -/
theorem CMCircuit.Realization.step_chain_eq {n : ℕ} {L M Out R : Type} [Fintype L]
    [DecidableEq L] {C : CMCircuit n L M Out} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (n + 2))} (r : C.Realization R F) :
    (CKFam.chain r.locN 0 (n + 2)).step =
      listComp (fun y => (r.loc y).step) (List.finRange (n + 2)) := by
  rw [CKFam.step_chain_eq_listComp, ← List.range_eq_range', ← List.map_coe_finRange_eq_range,
    listComp_map]
  congr 1
  funext y
  simp [Realization.locN, y.isLt]

/-! ### Families acting on the environment only -/

/-- A trace-preserving family of operators `1 ⊗ A k` acts on the environment only. -/
theorem KFam.IsTP.isEnvTP {L R : Type} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype R]
    [DecidableEq R] {K : KFam (L × R)} (h : K.IsTP) {A : K.idx → Matrix R R ℂ}
    (hA : ∀ k, K.op k = 1 ⊗ₖ A k) : K.IsEnvTP := by
  refine ⟨A, hA, ?_⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  have h1 : ∀ k, (K.op k)ᴴ * K.op k = 1 ⊗ₖ ((A k)ᴴ * A k) := fun k => by
    rw [hA, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul]
  ext u v
  have h2 := congrFun (congrFun h (l, u)) (l, v)
  simp only [h1] at h2
  simpa [Matrix.sum_apply, Matrix.one_apply] using h2

/-- **A family acting on the environment only after an ideal location** gives an ideal location of
the same instrument, reporting the same outcomes. -/
theorem KFam.IsEnvTP.comp_idealCM {L R : Type} [Fintype L] [DecidableEq L] [Fintype R]
    [DecidableEq R] {G : KFam L} {E F : KFam (L × R)} {cl : F.idx → G.idx} (hE : E.IsEnvTP)
    (h : IdealCM G F cl) : IdealCM G (E.comp F) fun p => cl p.1 := by
  classical
  obtain ⟨A, hA, hs⟩ := h
  obtain ⟨B, hB, hsB⟩ := hE
  refine ⟨fun p => B p.2 * A p.1, fun p => ?_, fun a => ?_⟩
  · change E.op p.2 * F.op p.1 = _
    rw [hA, hB, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · have ha := hs a
    rw [Finset.sum_filter] at ha ⊢
    rw [KFam.sum_comp_idx]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans ha
    by_cases hc : cl g = a
    · simp only [hc, ↓reduceIte, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_sum]
      simp only [← Matrix.mul_assoc]
      rw [← Matrix.sum_mul, hsB, Matrix.one_mul]
    · simp only [hc, ↓reduceIte, Finset.sum_const_zero]

namespace CKFam

variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]

/-- A location after which a family acts whatever the memory. -/
theorem step_comp_left (E : KFam X) (F : CKFam X M) (ρ : M → Matrix X X ℂ) (m' : M) :
    (CKFam.mk (fun m => E.comp (F.fam m)) fun m p => F.nxt m p.1).step ρ m' =
      E.app (F.step ρ m') := by
  simp only [step, KFam.app, KFam.sum_comp_idx, KFam.comp_op, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A location before which a family acts whatever the memory. -/
theorem step_comp_right (F : CKFam X M) (E : KFam X) (ρ : M → Matrix X X ℂ) (m' : M) :
    (CKFam.mk (fun m => (F.fam m).comp E) fun m p => F.nxt m p.2).step ρ m' =
      F.step (fun m => E.app (ρ m)) m' := by
  simp only [step, KFam.app, KFam.sum_comp_idx, KFam.comp_op, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end CKFam

namespace CMCircuit

variable {n n' : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C' : CMCircuit n' L M Out}
  {C : CMCircuit n L M Out}

/-! ### The realization of the circuit without the identity locations -/

/-- **Identity locations in a row as one family of Kraus operators**: a trace-preserving family
which acts on every branch of the memory, acts on the environment only if none of the locations is
faulty, and has products of their Kraus operators as its Kraus operators. -/
theorem exists_kfam_of_idle [Fintype M] [DecidableEq M] {R : Type} [Fintype R] [DecidableEq R]
    {F' : Finset (Fin (n' + 2))} (rr : C'.ViewRealization R F') :
    ∀ l : List (Fin (n' + 2)), (∀ y ∈ l, ∀ m o, C'.gate y m o = 1 ∧ C'.upd y m o = m) →
      ∃ K : KFam (L × R), K.IsTP ∧ ((∀ y ∈ l, y ∉ F') → K.IsEnvTP) ∧
        (∀ S : Submonoid (Matrix (L × R) (L × R) ℂ),
          (∀ y ∈ l, ∀ m k, rr.op y (C'.gate y m) k ∈ S) → ∀ k, K.op k ∈ S) ∧
          ∀ ρ, listComp (fun y => (rr.loc y).step) l ρ = fun m => K.app (ρ m)
  | [], _ => ⟨KFam.one, KFam.isTP_one, fun _ => KFam.isEnvTP_one, fun S _ _ => S.one_mem,
      fun ρ => funext fun m => (KFam.app_one (ρ m)).symm⟩
  | y :: l, h => by
    have : Nonempty L := by
      by_contra h
      have := not_nonempty_iff.1 h
      simpa [dotProduct] using C'.input_norm
    obtain ⟨K, h1, h2, h3, h4⟩ :=
      exists_kfam_of_idle rr l fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y List.mem_cons_self
    have hg : ∀ m, C'.gate y m = fun _ => 1 := fun m => funext fun o => (hy m o).1
    have hu : ∀ m o, C'.upd y m o = m := fun m o => (hy m o).2
    let E : KFam (L × R) := ⟨rr.I y, rr.op y fun _ => 1⟩
    have hE : E.IsTP := by
      have h := rr.tp y C'.m0
      rw [hg] at h
      exact h
    refine ⟨K.comp E, h1.comp hE, fun hF => (h2 fun z hz => hF z (List.mem_cons_of_mem _ hz)).comp
      ?_, fun S hS k => S.mul_mem (h3 S (fun z hz => hS z (List.mem_cons_of_mem _ hz)) _) ?_,
      fun ρ => ?_⟩
    · obtain ⟨A, hA, -⟩ := rr.ideal y (hF y List.mem_cons_self) C'.m0
      refine hE.isEnvTP (A := A) fun k => ?_
      have h := hA k
      simp only [gateK, hg] at h
      exact h
    · have h := hS y List.mem_cons_self C'.m0 k.1
      rw [hg] at h
      exact h
    · have h5 : (rr.loc y).step ρ = fun m => E.app (ρ m) := by
        funext m'
        simp only [CKFam.step, ViewRealization.loc, hu, hg]
        rw [Finset.sum_eq_single m' (fun m _ hm => Finset.sum_eq_zero fun k _ => ite_eq_right hm)
          (fun h => absurd (mem_univ _) h)]
        exact Finset.sum_congr rfl fun k _ => ite_eq_left rfl
      rw [listComp_cons, Function.comp_apply, h5, h4]
      funext m
      exact (KFam.app_comp _ _ _).symm

/-- **A realization of a circuit with additional identity locations is a realization of the
circuit** (Gottesman, Definitions 10.1 and 14.1). The location `y` of `C'` is attributed to the
location `a y` of `C`, `a` monotone; the location `c j` of `C'` is the location `j` of `C`, up to a
relabelling of the outcomes, and at every other location of `C'` the gate is the identity and the
memory does not change. For every realization of `C'` with faults confined to `F'` there is a
realization of `C` with the same environment and the same final state, with faults confined to the
locations to which those of `F'` are attributed. Its Kraus operators at `j` are products of Kraus
operators of the locations attributed to `j`. -/
theorem exists_real_of_idle [Fintype M] [DecidableEq M] {R : Type} [Fintype R] [DecidableEq R]
    {a : Fin (n' + 2) → Fin (n + 2)} {c : Fin (n + 2) → Fin (n' + 2)} (ha : Monotone a)
    (hc : ∀ j, a (c j) = j) (hinp : C'.input = C.input) (hm0 : C'.m0 = C.m0)
    (hmain : ∀ j, ∃ φ : C'.O (c j) ≃ C.O j, ∀ m o,
      C.gate j m (φ o) = C'.gate (c j) m o ∧ C.upd j m (φ o) = C'.upd (c j) m o)
    (hidle : ∀ y, y ≠ c (a y) → ∀ m o, C'.gate y m o = 1 ∧ C'.upd y m o = m)
    {F' : Finset (Fin (n' + 2))} (rr : C'.ViewRealization R F') :
    ∃ r : C.ViewRealization R (F'.image a),
      r.toRealization.state (n + 2) = rr.toRealization.state (n' + 2) ∧
        ∀ S : Fin (n + 2) → Submonoid (Matrix (L × R) (L × R) ℂ),
          (∀ y m k, rr.op y (C'.gate y m) k ∈ S (a y)) → ∀ j m k, r.op j (C.gate j m) k ∈ S j := by
  classical
  choose φ hφ using hmain
  have hφg : ∀ j m, C.gate j m ∘ φ j = C'.gate (c j) m := fun j m => funext fun o => (hφ j m o).1
  -- the locations of the group of `j`
  have hgrp : ∀ j, ∃ l₁ l₂ : List (Fin (n' + 2)),
      ((List.finRange (n' + 2)).filter fun y => (a y).val = j.val) = l₁ ++ c j :: l₂ := fun j =>
    List.append_of_mem (List.mem_filter.2 ⟨List.mem_finRange _, by simp [hc]⟩)
  choose bf af hl using hgrp
  have hmem : ∀ j, ∀ y ∈ bf j ++ af j, a y = j ∧ y ≠ c (a y) := fun j y hy => by
    have h1 : y ∈ bf j ++ c j :: af j := by
      rw [List.mem_append] at hy ⊢
      exact hy.imp id (List.mem_cons_of_mem _)
    have h2 : (a y).val = j.val := by
      rw [← hl j] at h1
      simpa using (List.mem_filter.1 h1).2
    have h3 : a y = j := Fin.ext h2
    refine ⟨h3, fun h => ?_⟩
    have h4 : (bf j ++ c j :: af j).Nodup := by
      rw [← hl j]
      exact (List.nodup_finRange _).filter _
    rw [h, h3] at hy
    exact (List.nodup_middle.1 h4).notMem hy
  have hb : ∀ j, ∀ y ∈ bf j, a y = j ∧ y ≠ c (a y) := fun j y hy =>
    hmem j y (List.mem_append_left _ hy)
  have he : ∀ j, ∀ y ∈ af j, a y = j ∧ y ≠ c (a y) := fun j y hy =>
    hmem j y (List.mem_append_right _ hy)
  choose B hB₁ hB₂ hB₃ hB₄ using fun j =>
    exists_kfam_of_idle rr (bf j) fun y hy => hidle y (hb j y hy).2
  choose A hA₁ hA₂ hA₃ hA₄ using fun j =>
    exists_kfam_of_idle rr (af j) fun y hy => hidle y (he j y hy).2
  let X : ∀ j, (C.O j → Matrix L L ℂ) → KFam (L × R) := fun j g =>
    ⟨rr.I (c j), rr.op (c j) (g ∘ φ j)⟩
  have hX : ∀ j m, (X j (C.gate j m)).IsTP := fun j m => by
    have h := rr.tp (c j) m
    rw [← hφg] at h
    exact h
  have hF : ∀ j ∉ F'.image a, ∀ y, a y = j → y ∉ F' := fun j hj y hy h =>
    hj (mem_image.2 ⟨y, h, hy⟩)
  have hXi : ∀ j ∉ F'.image a, ∀ m, IdealCM (C.gateK j m) (X j (C.gate j m))
      fun k => φ j (rr.outc (c j) (C.gate j m ∘ φ j) k) := fun j hj m => by
    obtain ⟨A, hA, hs⟩ := rr.ideal (c j) (hF j hj _ (hc j)) m
    simp only [gateK, ← hφg] at hA hs
    refine ⟨A, fun k => (hA k).trans rfl, fun o => ?_⟩
    rw [← hs ((φ j).symm o)]
    exact Finset.sum_congr (Finset.filter_congr fun k _ => (φ j).eq_symm_apply.symm) fun _ _ => rfl
  let r : C.ViewRealization R (F'.image a) :=
    { env := rr.env
      env_psd := rr.env_psd
      env_trace := rr.env_trace
      I := fun j => (B j).idx × rr.I (c j) × (A j).idx
      instFintypeI := fun _ => inferInstance
      instDecEqI := fun _ => Classical.decEq _
      op := fun j g => (((A j).comp (X j g)).comp (B j)).op
      outc := fun j g p => φ j (rr.outc (c j) (g ∘ φ j) p.2.1)
      tp := fun j m => ((hA₁ j).comp (hX j m)).comp (hB₁ j)
      ideal := fun j hj m => ((hA₂ j fun y hy => hF j hj y (he j y hy).1).comp_idealCM
        (hXi j hj m)).comp_isEnvTP (hB₂ j fun y hy => hF j hj y (hb j y hy).1) }
  refine ⟨r, ?_, fun S hS j m k => ?_⟩
  · have hloc : ∀ j, (r.loc j).step =
        listComp (fun y => (rr.loc y).step) (bf j ++ c j :: af j) := fun j => by
      funext ρ
      have h1 : ∀ ρ, (CKFam.mk (fun m => X j (C.gate j m)) fun m k =>
          C.upd j m (φ j (rr.outc (c j) (C.gate j m ∘ φ j) k))).step ρ =
            (rr.loc (c j)).step ρ := fun ρ => funext fun m' => Finset.sum_congr rfl fun m _ => by
        change ∑ k : rr.I (c j), (if C.upd j m (φ j (rr.outc (c j) (C.gate j m ∘ φ j) k)) = m' then
          rr.op (c j) (C.gate j m ∘ φ j) k * ρ m * (rr.op (c j) (C.gate j m ∘ φ j) k)ᴴ else 0) = _
        simp only [hφg, (hφ j _ _).2]
        rfl
      rw [listComp_append, listComp_cons, Function.comp_apply, Function.comp_apply, hB₄, hA₄, ← h1]
      funext m'
      rw [← CKFam.step_comp_left]
      exact CKFam.step_comp_right ⟨fun m => (A j).comp (X j (C.gate j m)), fun m p =>
        C.upd j m (φ j (rr.outc (c j) (C.gate j m ∘ φ j) p.1))⟩ (B j) ρ m'
    have h0 : r.toRealization.initState = rr.toRealization.initState := by
      change C.inState ⊗ₖ rr.env = C'.inState ⊗ₖ rr.env
      rw [inState, inState, hinp]
    unfold Realization.state
    rw [Realization.step_chain_eq, Realization.step_chain_eq,
      listComp_finRange_regroup _ (fun y => (a y).val) (fun y => (a y).isLt)
        fun x y hxy hyx => absurd hyx (not_lt.2 (ha hxy.le)),
      ← List.map_coe_finRange_eq_range, listComp_map]
    refine congr (congrArg (fun T => listComp T (List.finRange (n + 2))) (funext fun j => ?_)) ?_
    · simp only [Function.comp_apply]
      rw [hl j]
      exact hloc j
    · rw [h0]
      exact congrArg (fun m => Pi.single (M := fun _ => Matrix (L × R) (L × R) ℂ) m _) hm0.symm
  · refine (S j).mul_mem ((S j).mul_mem (hA₃ j (S j) (fun y hy m k => ?_) _) ?_)
      (hB₃ j (S j) (fun y hy m k => ?_) _)
    · exact (he j y hy).1 ▸ hS y m k
    · have h := hS (c j) m k.2.1
      rw [← hφg, hc] at h
      exact h
    · exact (hb j y hy).1 ▸ hS y m k

/-- The outcome distribution is a function of the final state and the readout. -/
theorem ViewRealization.out_eq_of_state_eq [Fintype M] [DecidableEq M] [DecidableEq Out] {R : Type}
    [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))} {F' : Finset (Fin (n' + 2))}
    {r : C.ViewRealization R F} {rr : C'.ViewRealization R F'} (hread : C'.read = C.read)
    (h : r.toRealization.state (n + 2) = rr.toRealization.state (n' + 2)) : r.out = rr.out := by
  funext o
  change r.toRealization.out o = rr.toRealization.out o
  unfold Realization.out
  rw [h]
  change ∑ m, ∑ x with C.read m x = o, _ = ∑ m, ∑ x with C'.read m x = o, _
  rw [hread]

section Shared

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C' : CMCircuit n' (B → Lb) M Out} {C : CMCircuit n (B → Lb) M Out}

/-- The operators on the blocks and an environment whose slices act on the blocks of `S`, with the
product. -/
def sliceSubmonoid (R : Type) [Fintype R] [DecidableEq R] (S : Finset B) :
    Submonoid (Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ) where
  carrier := {N | ∀ u u', Matrix.IsSupportedOn (X := fun _ : B => Lb)
    (fun σ τ => N (σ, u) (τ, u')) S}
  one_mem' := HilbertMB.isSupportedOn_slice_one S
  mul_mem' := HilbertMB.isSupportedOn_slice_mul

/-- **Noise with one shared environment on a circuit with additional identity locations is such
noise on the circuit** (Gottesman, Definitions 10.1 and 14.1): the statement of
`CMCircuit.exists_real_of_idle` for `CMCircuit.noisySharedAny`. The blocks of a location of `C'` are
blocks of the location of `C` to which it is attributed, or it is an additional location without a
fault. -/
theorem exists_real_noisySharedAny_of_idle [Fintype M] [DecidableEq M] [Fintype Out]
    [DecidableEq Out] {a : Fin (n' + 2) → Fin (n + 2)} {c : Fin (n + 2) → Fin (n' + 2)}
    (ha : Monotone a) (hc : ∀ j, a (c j) = j) (hinp : C'.input = C.input) (hm0 : C'.m0 = C.m0)
    (hread : C'.read = C.read)
    (hmain : ∀ j, ∃ φ : C'.O (c j) ≃ C.O j, ∀ m o,
      C.gate j m (φ o) = C'.gate (c j) m o ∧ C.upd j m (φ o) = C'.upd (c j) m o)
    (hidle : ∀ y, y ≠ c (a y) → ∀ m o, C'.gate y m o = 1 ∧ C'.upd y m o = m)
    {blk' : Fin (n' + 2) → Finset B} {blk : Fin (n + 2) → Finset B} {F' : Finset (Fin (n' + 2))}
    (hblk : ∀ y, blk' y ⊆ blk (a y) ∨ y ∉ F' ∧ y ≠ c (a y))
    (r : (C'.noisySharedAny blk').Real F') :
    ∃ r₀ : (C.noisySharedAny blk).Real (F'.image a),
      (C.noisySharedAny blk).out r₀ = (C'.noisySharedAny blk').out r := by
  obtain ⟨i, r, hr⟩ := r
  obtain ⟨r₁, h1, h2⟩ := exists_real_of_idle ha hc hinp hm0 hmain hidle (r.ofMeets hr)
  refine ⟨⟨i, r₁.toUniv, fun j hj m => r₁.ideal j hj m,
    h2 (fun j => sliceSubmonoid i.1 (blk j)) fun y m k u u' => ?_⟩,
    ViewRealization.out_eq_of_state_eq (rr := r.ofMeets hr) hread h1⟩
  rcases hblk y with h | ⟨hy, hya⟩
  · exact (hr.2 y m k u u').mono h
  · obtain ⟨A, hA, -⟩ := hr.1 y hy m
    have h3 : (fun σ τ => r.op y (C'.gate y m) k (σ, u) (τ, u')) =
        A k u u' • (1 : Matrix (B → Lb) (B → Lb) ℂ) := by
      ext σ τ
      refine (congrFun (congrFun (hA k) (σ, u)) (τ, u')).trans ?_
      rw [show (C'.gateK y m).op = fun _ => 1 from funext fun o => (hidle y hya m o).1]
      exact mul_comm _ _
    exact (congrArg (fun N => Matrix.IsSupportedOn (X := fun _ : B => Lb) N (blk (a y))) h3).mpr
      ((Matrix.isSupportedOn_one _).smul _)

end Shared

end CMCircuit

end HilbertStrip
