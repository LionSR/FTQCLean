/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitSteaneKit
import FTQCSkel.FT.Generic.KitSteaneBridge
import FTQCLean.FT.ExRec.HilbertMemoryRectsMeas
import FTQCLean.FT.ExRec.HilbertMemoryVPrepOutput

/-!
# The preparation and measurement gadgets of the Steane kit are fault tolerant

The gadget of a preparation is the verified preparation of `|0⟩` on the data qubits; the
gadget of a measurement is the transversal measurement of the data qubits, a verified
preparation and the logical `X` controlled by the Hamming-decoded outcome, which is the visible
outcome of the gadget.

## Main statements

* `SteaneKit.steane_prep`, `steane_measZ`, `steane_measX`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.13–10.15, Sections 12.3, 13.1, 13.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

section Chain

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  {X E Rd Ob : Type} [Fintype X] [DecidableEq X] [Fintype E]

/-- The bits read off the outcomes along a list of locations, through `ob`, padded by `0`. -/
def obs (ob : ∀ x : Fin (n + 2), C.O x → Ob) (d : Ob) :
    ∀ l : List (Fin (n + 2)), C.OPath l → ℕ → Ob
  | [], _, _ => d
  | x :: _, o, 0 => ob x o.1
  | _ :: l, o, i + 1 => obs ob d l o.2 i

/-- **Products along a trajectory with outcomes**: the products `Y (N - 1) ⋯ Y 0` with `Y l` in
`T l (rs l) (rs (l + 1)) (os l)` for a trajectory `rs` from `r` to `r'`. -/
def pathSetO (T : ℕ → Rd → Rd → Ob → Set (Matrix X X ℂ)) (N : ℕ) (r r' : Rd) (os : ℕ → Ob) :
    Set (Matrix X X ℂ) :=
  {A | ∃ (rs : ℕ → Rd) (Y : ℕ → Matrix X X ℂ), rs 0 = r ∧ rs N = r' ∧
    (∀ l < N, Y l ∈ T l (rs l) (rs (l + 1)) (os l)) ∧ A = prodUpTo Y N}

/-- A product along a trajectory, extended by one factor at its start. -/
theorem mul_mem_pathSetO {T : ℕ → Rd → Rd → Ob → Set (Matrix X X ℂ)} {N : ℕ} {r0 r1 r2 : Rd}
    {os : ℕ → Ob} {A B : Matrix X X ℂ}
    (hA : A ∈ pathSetO (fun i => T (i + 1)) N r1 r2 fun i => os (i + 1))
    (hB : B ∈ T 0 r0 r1 (os 0)) : A * B ∈ pathSetO T (N + 1) r0 r2 os := by
  obtain ⟨rs, Y, h0, hN, hY, rfl⟩ := hA
  refine ⟨fun i => if i = 0 then r0 else rs (i - 1), fun i => if i = 0 then B else Y (i - 1),
    rfl, by simpa using hN, fun l hl => ?_, ?_⟩
  · rcases l with _ | l
    · simpa [h0] using hB
    · simpa using hY l (by omega)
  · rw [show N + 1 = 1 + N by omega, prodUpTo_add]
    refine congrArg₂ (· * ·) (prodUpTo_congr fun t _ => ?_) ?_
    · simp
    · simp [prodUpTo_succ, prodUpTo_zero]

/-- **The slices of the Kraus operators of a path** are combinations of products, one factor per
location, from sets depending on the memory read through `rd` before and after the location and
on the outcome it reports. -/
theorem sl_pOp_mem (r : C.ViewRealization R F) (sl : E → E → Matrix (L × R) (L × R) ℂ →
    Matrix X X ℂ) (hsl : ∀ e e' A B, sl e e' (A * B) = ∑ e'', sl e e'' A * sl e'' e' B)
    (hsl1 : ∀ e e', sl e e' 1 ∈ Submodule.span ℂ {1}) (rd : M → Rd)
    (ob : ∀ x : Fin (n + 2), C.O x → Ob) (d : Ob) :
    ∀ (l : List (Fin (n + 2))) (T : ℕ → Rd → Rd → Ob → Set (Matrix X X ℂ)),
      (∀ i (hi : i < l.length) (m : M) (k : r.I l[i]) (e e' : E),
        sl e e' (r.op l[i] (C.gate l[i] m) k) ∈
        Submodule.span ℂ (T i (rd m) (rd (C.upd l[i] m (r.outc l[i] (C.gate l[i] m) k)))
          (ob l[i] (r.outc l[i] (C.gate l[i] m) k)))) →
      ∀ m p e e', sl e e' (r.pOp l m p) ∈ Submodule.span ℂ
        (pathSetO T l.length (rd m) (rd (r.pNxt l m p)) (obs ob d l (r.pOut l m p)))
  | [], T, _, m, p, e, e' => by
    refine Submodule.span_mono ?_ (hsl1 e e')
    rintro _ rfl
    exact ⟨fun _ => rd m, fun _ => 1, rfl, rfl, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩
  | x :: l, T, hT, m, ⟨k, p⟩, e, e' => by
    change sl e e' (r.pOp l (C.upd x m (r.outc x (C.gate x m) k)) p * r.op x (C.gate x m) k) ∈ _
    rw [hsl]
    refine Submodule.sum_mem _ fun e'' _ => ?_
    have hl := sl_pOp_mem r sl hsl hsl1 rd ob d l (fun i => T (i + 1))
      (fun i hi => hT (i + 1) (by simp; omega))
      (C.upd x m (r.outc x (C.gate x m) k)) p e e''
    have hx := hT 0 (by simp) m k e'' e'
    have h := Submodule.mul_mem_mul hl hx
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨A, hA, B, hB, rfl⟩
    exact mul_mem_pathSetO hA hB

end Chain


section KitLoc

/-- **A placed location with one slot per qubit, in a memory with a parameter**: its Kraus
operators are those of the location read through `rd`, lifted, and it updates the memory read
through `rd` as the location does. -/
theorem wrap_slotOp {α V R1 P : Type} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {ι : α → V} (hι : Function.Injective ι) {rd : (V → F2) → R1} (a : QOp α R1)
    (hl : LensOK ι rd a) (q : P) (s : V → F2) (o : (wrap (P := P) (slotOp ι rd a)).O) :
    ∃ o' : a.O, (wrap (P := P) (slotOp ι rd a)).gate (q, s) o = liftI ι (a.gate (rd s) o') ∧
      rd ((wrap (P := P) (slotOp ι rd a)).upd (q, s) o).2 = a.upd (rd s) o' := by
  cases a with
  | prep x => exact ⟨o, conv_gate rd hι (.prep x) s o, conv_upd rd (.prep x) hl s o⟩
  | had x => exact ⟨o, conv_gate rd hι (.had x) s o, conv_upd rd (.had x) hl s o⟩
  | cx x x' => exact ⟨o, conv_gate rd hι (.cx x x') s o, conv_upd rd (.cx x x') hl s o⟩
  | meas x w => exact ⟨o, conv_gate rd hι (.meas x w) s o, conv_upd rd (.meas x w) hl s o⟩
  | measX x w => exact ⟨o, conv_gate rd hι (.measX x w) s o, conv_upd rd (.measX x w) hl s o⟩
  | pauli x f => exact ⟨o, conv_gate rd hι (.pauli x f) s o, conv_upd rd (.pauli x f) hl s o⟩
  | phase x f => exact ⟨o, conv_gate rd hι (.phase x f) s o, conv_upd rd (.phase x f) hl s o⟩
  | inj x => exact ⟨o, conv_gate rd hι (.inj x) s o, conv_upd rd (.inj x) hl s o⟩

variable (σ : SSh u) (p : σ.P)

/-- The Kraus operators of a location of a gadget of the Steane kit. -/
theorem gadC_gate (i : Fin (ngS σ + 2)) (m : Fin σ.ar → MQ → F2)
    (o : ((steaneKit u).gadC σ p).O i) :
    ((steaneKit u).gadC σ p).gate i m o =
      (gq σ i.val).gate (p, unc m) (toO (gq σ i.val) (injOK_gq σ i.val) o) :=
  lift_gate_shOf (gq σ i.val) (injOK_gq σ i.val) (cxNe_gq σ i.val) (p, unc m) o

/-- The memory update of a location of a gadget of the Steane kit. -/
theorem unc_gadC_upd (i : Fin (ngS σ + 2)) (m : Fin σ.ar → MQ → F2)
    (o : ((steaneKit u).gadC σ p).O i) :
    unc (((steaneKit u).gadC σ p).upd i m o) =
      ((gq σ i.val).upd (p, unc m) (toO (gq σ i.val) (injOK_gq σ i.val) o)).2 := by
  exact congrArg Prod.snd (updOf_vis (gq σ i.val) (injOK_gq σ i.val) (p, unc m) o)

/-- The qubits of a location of a gadget of the Steane kit. -/
theorem gadAt_blk (i : Fin (ngS σ + 2)) :
    ((steaneKit u).gadAt σ p).blk i = (gq σ i.val).supp :=
  map_posOf (gq σ i.val) (injOK_gq σ i.val) (cxNe_gq σ i.val)

end KitLoc

section Slice

set_option synthInstance.maxSize 256

variable {R : Type}

/-- The data and ancilla blocks of a block of the Steane kit and its other qubits. -/
noncomputable abbrev eP : (Fin 3 × Fin 7) ⊕ Compl (ιP (0 : Fin 1)) ≃ Fin 1 × MQ :=
  eSplit (ιP_injective 0)

/-- **The slice of an operator on a block and an environment** between configurations of the
copies and of the environment: an operator on the data and ancilla blocks. -/
noncomputable def sl (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R)
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ) : Matrix V V ℂ :=
  csl eP e.1 e'.1 (EnvSlice.esl e.2 e'.2 N)

/-- The slices of a product are sums of products of slices. -/
theorem sl_mul [Fintype R] (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R)
    (A B : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ) :
    sl e e' (A * B) = ∑ e'', sl e e'' A * sl e'' e' B := by
  rw [sl, esl_mul, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ (s : Finset R) (f : R → Matrix (Fin 1 × MQ → F2) (Fin 1 × MQ → F2) ℂ),
      csl eP e.1 e'.1 (∑ x ∈ s, f x) = ∑ x ∈ s, csl eP e.1 e'.1 (f x) := fun s f => by
    ext σ τ
    simp [csl_apply, Matrix.sum_apply]
  rw [h]
  exact Finset.sum_congr rfl fun u _ => csl_mul eP _ _ _ _

/-- The slices of the identity are scalars. -/
theorem sl_one_mem [DecidableEq R] (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) :
    sl e e' (1 : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ) ∈
      Submodule.span ℂ {1} := by
  rw [sl, esl_one, csl_smul, csl_one]
  refine Submodule.smul_mem _ _ ?_
  split_ifs
  · exact Submodule.subset_span rfl
  · exact Submodule.zero_mem _

/-- Two operators with the same slices are equal. -/
theorem sl_ext {N N' : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ}
    (h : ∀ e e', sl e e' N = sl e e' N') : N = N' := by
  refine EnvSlice.esl_ext fun u u' => ?_
  ext σ τ
  have h1 := congrFun (congrFun (h ((splitE eP σ).2, u) ((splitE eP τ).2, u'))
    (splitE eP σ).1) (splitE eP τ).1
  simp only [sl, csl_apply] at h1
  have hσ : glueE eP (splitE eP σ).1 (splitE eP σ).2 = σ := (splitE eP).left_inv σ
  have hτ : glueE eP (splitE eP τ).1 (splitE eP τ).2 = τ := (splitE eP).left_inv τ
  rwa [hσ, hτ] at h1

/-- The slices of a product with an operator on the data and ancilla blocks, on the left. -/
theorem sl_liftI_mul [Fintype R] [DecidableEq R] (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R)
    (A : Matrix V V ℂ)
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ) :
    sl e e' ((liftI (ιP (0 : Fin 1)) A ⊗ₖ (1 : Matrix R R ℂ)) * N) = A * sl e e' N := by
  rw [sl, EnvSlice.esl_kron_one_mul, csl_mul, sl]
  rw [Finset.sum_eq_single e.1 (fun c _ hc => by
    rw [show liftI (ιP (0 : Fin 1)) A = liftI (eP ∘ Sum.inl) A from rfl, csl_liftI_inl,
      ite_eq_right (Ne.symm hc), Matrix.zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [show liftI (ιP (0 : Fin 1)) A = liftI (eP ∘ Sum.inl) A from rfl, csl_liftI_inl,
    ite_eq_left rfl]

/-- The slices of a product with an operator on the data and ancilla blocks, on the right. -/
theorem sl_mul_liftI [Fintype R] [DecidableEq R] (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R)
    (A : Matrix V V ℂ)
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ) :
    sl e e' (N * (liftI (ιP (0 : Fin 1)) A ⊗ₖ (1 : Matrix R R ℂ))) = sl e e' N * A := by
  rw [sl, EnvSlice.esl_mul_kron_one, csl_mul, sl]
  rw [Finset.sum_eq_single e'.1 (fun c _ hc => by
    rw [show liftI (ιP (0 : Fin 1)) A = liftI (eP ∘ Sum.inl) A from rfl, csl_liftI_inl,
      ite_eq_right hc, Matrix.mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [show liftI (ιP (0 : Fin 1)) A = liftI (eP ∘ Sum.inl) A from rfl, csl_liftI_inl,
    ite_eq_left rfl]

/-- The slices of an operator on the data and ancilla blocks times an operator on the
environment are multiples of the former. -/
theorem sl_liftI_kron (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) (G : Matrix V V ℂ)
    (W : Matrix R R ℂ) : sl e e' (liftI (ιP (0 : Fin 1)) G ⊗ₖ W) ∈ Submodule.span ℂ {G} := by
  rw [sl, EnvSlice.esl_kron, csl_smul,
    show liftI (ιP (0 : Fin 1)) G = liftI (eP ∘ Sum.inl) G from rfl, csl_liftI_inl]
  refine Submodule.smul_mem _ _ ?_
  split_ifs
  · exact Submodule.subset_span rfl
  · exact Submodule.zero_mem _

/-- The slices of an operator supported on some qubits of the data and ancilla blocks are
supported on them. -/
theorem sl_isSupportedOn {X : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ}
    {S : Finset (Fin 3 × Fin 7)}
    (h : ∀ u u' : R, (EnvSlice.esl u u' X).IsSupportedOn (S.map ⟨ιP 0, ιP_injective 0⟩))
    (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) : (sl e e' X).IsSupportedOn S :=
  csl_isSupportedOn eP (h e.2 e'.2) e.1 e'.1

end Slice

section VPrep

set_option synthInstance.maxSize 256

variable {n : ℕ} {Out : Type} {C : CMCircuit n (Fin 1 × MQ → F2) (Fin 1 → MQ → F2) Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- The records of the verified preparation in the memory of a gadget on one block. -/
def vrd (m : Fin 1 → MQ → F2) : R1 :=
  vRd (0 : Fin 1) (unc m)

/-- **A location of a verified preparation inside a gadget on one block**: its slices are
operators allowed at the location `t` of `vOp`. -/
theorem sl_op_mem_mLocSet (r : C.ViewRealization R F) (x : Fin (n + 2)) (t : ℕ)
    (F' : Finset ℕ) (hF : x ∈ F ↔ t ∈ F')
    (hg : ∀ (m : Fin 1 → MQ → F2) (o : C.O x), ∃ o' : (vOp t).O,
      C.gate x m o = liftI (ιP (0 : Fin 1)) ((vOp t).gate (vrd m) o') ∧
        vrd (C.upd x m o) = (vOp t).upd (vrd m) o')
    (hb : x ∈ F → ∀ (m : Fin 1 → MQ → F2) (k : r.I x) (u u' : R),
      (EnvSlice.esl u u' (r.op x (C.gate x m) k)).IsSupportedOn
        ((vOp t).supp.map ⟨ιP 0, ιP_injective 0⟩))
    (m : Fin 1 → MQ → F2) (k : r.I x) (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) :
    sl e e' (r.op x (C.gate x m) k) ∈ Submodule.span ℂ
      (mLocSet vOp F' t (vrd m) (vrd (C.upd x m (r.outc x (C.gate x m) k)))) := by
  obtain ⟨o', hgo, ho'⟩ := hg m (r.outc x (C.gate x m) k)
  by_cases hx : x ∈ F
  · refine Submodule.subset_span ?_
    rw [mLocSet, ite_eq_left (hF.1 hx)]
    exact ⟨sl_isSupportedOn (hb hx m k) e e', o', ho'⟩
  · obtain ⟨A, hA, -⟩ := r.ideal x hx m
    have hk : r.op x (C.gate x m) k = C.gate x m (r.outc x (C.gate x m) k) ⊗ₖ A k := hA k
    rw [hk, hgo]
    refine Submodule.span_mono ?_ (sl_liftI_kron e e' _ (A k))
    rintro _ rfl
    rw [mLocSet, ite_eq_right ((not_congr hF).1 hx)]
    exact ⟨o', ho', rfl⟩

/-- **A verified preparation inside a gadget on one block** (Gottesman, Section 13.1): if the
locations of a list of `92` locations are those of `vOp`, at most one of them faulty, every
slice of the operator of a path through them has its columns in the span of the single-qubit
errors on `|0̄⟩`, and without fault in the span of `|0̄⟩`. -/
theorem vprep_mem (r : C.ViewRealization R F) (l : List (Fin (n + 2))) (hl : l.length = 92)
    (F' : Finset ℕ) (hF1 : F'.card ≤ 1) (hF : ∀ i (hi : i < l.length), l[i] ∈ F ↔ i ∈ F')
    (hg : ∀ i (hi : i < l.length) (m : Fin 1 → MQ → F2) (o : C.O l[i]), ∃ o' : (vOp i).O,
      C.gate l[i] m o = liftI (ιP (0 : Fin 1)) ((vOp i).gate (vrd m) o') ∧
        vrd (C.upd l[i] m o) = (vOp i).upd (vrd m) o')
    (hb : ∀ i (hi : i < l.length), l[i] ∈ F → ∀ (m : Fin 1 → MQ → F2) (k : r.I l[i]) (u u' : R),
      (EnvSlice.esl u u' (r.op l[i] (C.gate l[i] m) k)).IsSupportedOn
        ((vOp i).supp.map ⟨ιP 0, ιP_injective 0⟩))
    (m : Fin 1 → MQ → F2) (p : r.PIdx l) (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R)
    (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (sl e e' (r.pOp l m p)) ∈ colSub sxV1 ∧
      ((∀ t < 92, t ∉ F') →
        vsl b c b' c' (sl e e' (r.pOp l m p)) ∈ colSub (Submodule.span ℂ {sxInd})) := by
  have h := sl_pOp_mem r sl sl_mul sl_one_mem vrd (fun _ _ => (0 : F2)) 0 l
    (fun i a b _ => mLocSet vOp F' i a b)
    (fun i hi m k e e' => sl_op_mem_mLocSet r l[i] i F' (hF i hi) (hg i hi) (hb i hi) m k e e')
    m p e e'
  rw [hl] at h
  have hlin : ∀ P : Submodule ℂ (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ),
      (∀ M ∈ pathSetO (fun i a b (_ : F2) => mLocSet vOp F' i a b) 92 (vrd m)
        (vrd (r.pNxt l m p)) (obs (fun _ _ => (0 : F2)) 0 l (r.pOut l m p)),
        vsl b c b' c' M ∈ P) → vsl b c b' c' (sl e e' (r.pOp l m p)) ∈ P :=
    fun P hP => mem_of_span_of_linear (vsl b c b' c') (vsl_add b c b' c') (vsl_smul b c b' c') h hP
  constructor
  · refine hlin _ fun M hM => ?_
    obtain ⟨rs, Y, -, -, hY, rfl⟩ := hM
    exact (vPath_mem hF1 rs Y hY b c b' c').1
  · intro hF0
    refine hlin _ fun M hM => ?_
    obtain ⟨rs, Y, -, -, hY, rfl⟩ := hM
    exact (vPath_mem hF1 rs Y hY b c b' c').2 hF0

end VPrep

section Decode

set_option synthInstance.maxSize 256

/-- The decoder of the block of a gadget on one block of the Steane kit. -/
noncomputable abbrev gd1 : Matrix ((Fin 1 → F2) × (Fin 1 → (κS → F2) × WS)) (Fin 1 × MQ → F2) ℂ :=
  gd steaneCode (Equiv.refl (Fin 1 × MQ))

/-- A block code read through a relabelling of its physical register, conjugated. -/
theorem reindexY_conj {Y Y' Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) (X : Matrix (Lb × Rb) (Lb × Rb) ℂ) :
    (Q.reindexY e).Dᴴ * X * (Q.reindexY e).D = (Q.Dᴴ * X * Q.D).submatrix e e := by
  ext i j
  simp [reindexY, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]

/-- **An operator on the data qubits of the block, in the coordinates of the slices.** -/
theorem place1_eqW (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    (place1 (0 : Fin 1) ((Φ ⊗ₖ (1 : Matrix WS WS ℂ)).submatrix eqW eqW)).submatrix
        (cur (Equiv.refl (Fin 1 × MQ)) F2).symm (cur (Equiv.refl (Fin 1 × MQ)) F2).symm =
      liftI (ιP (0 : Fin 1)) (lift0 Φ) := by
  ext σ τ
  rw [submatrix_apply, place1_apply',
    ite_eq_left (fun c hc => absurd (Fin.fin_one_eq_zero c) hc), mul_one]
  have hoff : OffImg (ιP (0 : Fin 1)) σ τ ↔
      (fun y => σ (0, Sum.inr y)) = fun y => τ (0, Sum.inr y) := by
    constructor
    · intro h
      funext y
      exact h (0, Sum.inr y) fun a ha => by simp [ιP] at ha
    · intro h g hg
      obtain ⟨i, w⟩ := g
      rw [Fin.fin_one_eq_zero i] at hg ⊢
      rcases w with q | y
      · exact absurd rfl (hg q)
      · exact congrFun h y
  have heq : ∀ σ : Fin 1 × MQ → F2, eqW ((cur (Equiv.refl (Fin 1 × MQ)) F2).symm σ 0) =
      (b0 (σ ∘ ιP 0), b1 (σ ∘ ιP 0), b2 (σ ∘ ιP 0), fun y => σ (0, Sum.inr y)) := fun _ => rfl
  simp only [liftI, of_apply, lift0, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, heq,
    Prod.mk.injEq, hoff]
  by_cases h1 : b1 (σ ∘ ιP 0) = b1 (τ ∘ ιP 0) <;> by_cases h2 : b2 (σ ∘ ιP 0) = b2 (τ ∘ ιP 0) <;>
    by_cases h3 : (fun y => σ (0, Sum.inr y)) = fun y => τ (0, Sum.inr y) <;> simp [h1, h2, h3]

/-- **A logical operator of the block in raw coordinates**: the logical operator `L` on the data
qubits, the identity on the rest. -/
theorem gd1_log (L : Matrix F2 F2 ℂ) :
    gd1ᴴ * (place1 (0 : Fin 1) L ⊗ₖ (1 : Matrix (Fin 1 → (κS → F2) × WS)
      (Fin 1 → (κS → F2) × WS) ℂ)) * gd1 =
      liftI (ιP (0 : Fin 1)) (lift0 (phiL (L.submatrix eF.symm eF.symm))) := by
  rw [conjTranspose_gd_mul_mul_gd, gDec_conj_place1_log,
    show steaneCode = (sCodeF.envExt WS 0).reindexY eqW from rfl, reindexY_conj,
    envExt_conj_log, sCodeF_conj_log]
  exact place1_eqW _

/-- **The filter of the block in raw coordinates**: the filter of the Steane code on the data
qubits, the identity on the rest. -/
theorem gd1_filt (ρ : Fin 1 → ℕ) :
    gd1ᴴ * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ steaneCode.gFilt univ ρ) * gd1 =
      liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) := by
  have hF : steaneCode.gFilt univ ρ = place1 0 ((sCodeF.envExt WS 0).filt (ρ 0)) := by
    unfold gFilt place1
    congr 1
    funext b
    rw [Fin.fin_one_eq_zero b]
    simp
    rfl
  rw [hF, conjTranspose_gd_mul_mul_gd, gDec_conj_place1,
    show steaneCode = (sCodeF.envExt WS 0).reindexY eqW from rfl, reindexY_conj,
    envExt_conj_filt, sCodeF_conj_filt]
  exact place1_eqW _

/-- **Decoding an operator given by its raw form.** -/
theorem gdec_raw {R : Type} [Fintype R] [DecidableEq R]
    {Dl : Matrix ((Fin 1 → F2) × (Fin 1 → (κS → F2) × WS))
      ((Fin 1 → F2) × (Fin 1 → (κS → F2) × WS)) ℂ}
    {A : Matrix (Fin 1 × MQ → F2) (Fin 1 × MQ → F2) ℂ} (h : gd1ᴴ * Dl * gd1 = A) :
    (steaneKit u).gdec (a := 1) (A ⊗ₖ (1 : Matrix R R ℂ)) =
      (Dl ⊗ₖ (1 : Matrix R R ℂ)).submatrix
        (Equiv.prodAssoc (Fin 1 → F2) (Fin 1 → (κS → F2) × WS) R).symm
        (Equiv.prodAssoc (Fin 1 → F2) (Fin 1 → (κS → F2) × WS) R).symm := by
  have hgg : gd1 * gd1ᴴ = 1 := (steaneKit u).gd_mul_conjTranspose_gd (a := 1)
  have key : (gd1 ⊗ₖ (1 : Matrix R R ℂ)) * (A ⊗ₖ (1 : Matrix R R ℂ)) *
      (gd1 ⊗ₖ (1 : Matrix R R ℂ))ᴴ = Dl ⊗ₖ (1 : Matrix R R ℂ) := by
    rw [← h, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hgg, Matrix.one_mul, Matrix.mul_assoc, hgg, Matrix.mul_one]
  change ((gd1 ⊗ₖ (1 : Matrix R R ℂ)) * (A ⊗ₖ (1 : Matrix R R ℂ)) *
    (gd1 ⊗ₖ (1 : Matrix R R ℂ))ᴴ).submatrix _ _ = _
  rw [key]

/-- The projector of one qubit on `a`, as an operator on the logical qubit. -/
theorem hZ_submatrix_eF (a : F2) : (hZ a).submatrix eF.symm eF.symm = AdaptiveCM.projL a := by
  ext x x'
  have hx : x = x' ↔ x 0 = x' 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => by
    rw [Fin.fin_one_eq_zero i, h]⟩
  rw [AdaptiveCM.projL_apply, submatrix_apply, hZ, of_apply]
  change (if x 0 = x' 0 ∧ x' 0 = a then (1 : ℂ) else 0) = if x = x' ∧ x 0 = a then 1 else 0
  by_cases h : x 0 = x' 0
  · simp [hx.2 h]
  · simp [h, mt hx.1 h]

/-- Reassociating `(1 ⊗ G) ⊗ 1`. -/
theorem one_kron_kron_one_assoc {A B C : Type} [DecidableEq A] [DecidableEq C]
    (G : Matrix B B ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ G) ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A B C).symm
      (Equiv.prodAssoc A B C).symm = (1 : Matrix A A ℂ) ⊗ₖ (G ⊗ₖ (1 : Matrix C C ℂ)) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply]
  ring

/-- Reassociating `(P ⊗ 1) ⊗ 1`. -/
theorem kron_one_one_assoc {A B C : Type} [DecidableEq B] [DecidableEq C]
    (P : Matrix A A ℂ) :
    ((P ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A B C).symm
      (Equiv.prodAssoc A B C).symm = P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ) := by
  rw [← one_kronecker_one (m := B) (n := C)]
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply]
  ring

/-- **A rank-one logical operator from projectors on both sides.** -/
theorem place1_hZ_mul_mul {S : Type} [Fintype S] [DecidableEq S] (a b : F2)
    (Y : Matrix ((Fin 1 → F2) × S) ((Fin 1 → F2) × S) ℂ) :
    (place1 (0 : Fin 1) (hZ a) ⊗ₖ (1 : Matrix S S ℂ)) * Y *
        (place1 (0 : Fin 1) (hZ b) ⊗ₖ (1 : Matrix S S ℂ)) =
      place1 (0 : Fin 1) (Matrix.of fun x y : F2 => if x = a ∧ y = b then (1 : ℂ) else 0) ⊗ₖ
        Matrix.of fun s t => Y (fun _ => a, s) (fun _ => b, t) := by
  have hP : ∀ c : F2, place1 (0 : Fin 1) (hZ c) =
      Matrix.single (fun _ => c) (fun _ => c) (1 : ℂ) := fun c => by
    ext x y
    have hx : ∀ z : Fin 1 → F2, (fun _ => c) = z ↔ z 0 = c := fun z =>
      ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i, h]⟩
    rw [place1_apply', ite_eq_left (fun i hi => absurd (Fin.fin_one_eq_zero i) hi), mul_one,
      Matrix.single_apply]
    simp only [hx, hZ, of_apply]
    by_cases h1 : x 0 = c <;> by_cases h2 : y 0 = c <;> simp [h1, h2]
  have hQ : place1 (0 : Fin 1) (Matrix.of fun x y : F2 => if x = a ∧ y = b then (1 : ℂ) else 0) =
      Matrix.single (fun _ => a) (fun _ => b) (1 : ℂ) := by
    ext x y
    have hx : ∀ (z : Fin 1 → F2) (c : F2), (fun _ => c) = z ↔ z 0 = c := fun z c =>
      ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i, h]⟩
    rw [place1_apply', ite_eq_left (fun i hi => absurd (Fin.fin_one_eq_zero i) hi), mul_one,
      Matrix.single_apply]
    simp only [hx, of_apply]
  rw [hP, hP, hQ]
  ext ⟨x, s⟩ ⟨y, t⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.single_apply,
    Matrix.one_apply, of_apply]
  by_cases h1 : (fun _ : Fin 1 => a) = x <;> by_cases h2 : (fun _ : Fin 1 => b) = y <;>
    simp [h1, h2]

/-- **A gadget on one block with a rank-one logical action, from raw identities**: if a raw
operator outputs the logical `|a⟩` with syndromes passing the `s₁`-filter and, on inputs passing
the `ρ`-filter, sees only their logical component `|b⟩`, its decoded form on inputs passing the
filter is `|a⟩⟨b|` times an operator on the syndromes, with outputs passing the `s₁`-filter. -/
theorem kraus_of_raw {R : Type} [Fintype R] [DecidableEq R]
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ) (ρ : Fin 1 → ℕ) (s1 : ℕ)
    (a b : F2)
    (hout : (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL a))) ⊗ₖ
      (1 : Matrix R R ℂ)) * N = N)
    (hfo : (liftI (ιP (0 : Fin 1)) (lift0 (phiF s1)) ⊗ₖ (1 : Matrix R R ℂ)) * N = N)
    (hin : N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ)) *
        (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL b))) ⊗ₖ (1 : Matrix R R ℂ)) =
      N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ))) :
    ∃ X, (steaneKit u).gdec (a := 1) N * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
        (steaneCode.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))) =
        place1 (0 : Fin 1) (Matrix.of fun x y : F2 => if x = a ∧ y = b then (1 : ℂ) else 0) ⊗ₖ
          X ∧
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
          (steaneCode.gFilt univ (fun _ => s1) ⊗ₖ (1 : Matrix R R ℂ))) *
        ((steaneKit u).gdec (a := 1) N * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
          (steaneCode.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)))) =
      (steaneKit u).gdec (a := 1) N * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
          (steaneCode.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))) := by
  have dF : ∀ ρ' : Fin 1 → ℕ, (1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
      (steaneCode.gFilt univ ρ' ⊗ₖ (1 : Matrix R R ℂ)) = (steaneKit u).gdec (a := 1)
        (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ' 0))) ⊗ₖ (1 : Matrix R R ℂ)) := fun ρ' => by
    rw [gdec_raw (gd1_filt ρ'), one_kron_kron_one_assoc]
  have dL : ∀ c : F2, place1 (0 : Fin 1) (hZ c) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × WS) × R) ((Fin 1 → (κS → F2) × WS) × R) ℂ) =
      (steaneKit u).gdec (a := 1)
        (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL c))) ⊗ₖ (1 : Matrix R R ℂ)) :=
    fun c => by
    have h := gd1_log (hZ c)
    rw [hZ_submatrix_eF] at h
    rw [gdec_raw h, kron_one_one_assoc]
  have hY : (steaneKit u).gdec (a := 1) N * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
      (steaneCode.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))) = (steaneKit u).gdec (a := 1)
        (N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ))) := by
    rw [dF, ← Kit.gdec_mul]
  rw [hY]
  set Y := (steaneKit u).gdec (a := 1)
    (N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ))) with hYdef
  have h1 : (place1 (0 : Fin 1) (hZ a) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × WS) × R) ((Fin 1 → (κS → F2) × WS) × R) ℂ)) * Y = Y := by
    rw [hYdef, dL, ← Kit.gdec_mul, ← Matrix.mul_assoc, hout]
  have h2 : Y * (place1 (0 : Fin 1) (hZ b) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × WS) × R) ((Fin 1 → (κS → F2) × WS) × R) ℂ)) = Y := by
    rw [hYdef, dL, ← Kit.gdec_mul, hin]
  refine ⟨Matrix.of fun s t => Y (fun _ => a, s) (fun _ => b, t), ?_, ?_⟩
  · rw [← place1_hZ_mul_mul, h1, h2]
  · rw [dF (fun _ => s1), hYdef, ← Kit.gdec_mul, ← Matrix.mul_assoc, hfo]

end Decode

section Prep

set_option synthInstance.maxSize 256

/-- The bit reported by an outcome of a shape: the outcome of a preparation, a measurement or an
injection, `0` otherwise. -/
def obit : ∀ σ : SSh u, σ.O → F2
  | .prep, x => x
  | .measZ, o => o
  | .measX, o => o
  | .inj _, x => x
  | .had, _ => 0
  | .cx, _ => 0
  | .pauli, _ => 0
  | .phase, _ => 0

/-- **A preparation of a qubit of the block, placed in the memory of a gadget**: its Kraus
operators prepare `|0⟩` on the qubit and report the bit found there, and it acts on that qubit
alone. -/
theorem wrap_prep {P : Type} (a : QOp (Fin 3 × Fin 7) R1) (q : Fin 3 × Fin 7)
    (ha : a = .prep q) (h : InjOK u (wrap (P := P) (slotOp (ιP (0 : Fin 1)) (vRd 0) a)))
    (s : P × (Fin 1 × MQ → F2))
    (o : SSh.O (shOf (wrap (P := P) (slotOp (ιP (0 : Fin 1)) (vRd 0) a)) h)) :
    (wrap (P := P) (slotOp (ιP (0 : Fin 1)) (vRd 0) a)).gate s (toO _ h o) =
      liftI (ιP (0 : Fin 1)) (place1 q (ket0bra (obit _ o))) ∧
    (wrap (P := P) (slotOp (ιP (0 : Fin 1)) (vRd 0) a)).supp = {ιP (0 : Fin 1) q} := by
  subst ha
  exact ⟨(liftI_place1 (ιP_injective 0) q _).symm, rfl⟩

/-- The first seven locations of the verified preparation prepare the data qubits. -/
theorem vOp_lt_seven {i : ℕ} (hi : i < 7) : vOp i = .prep ((0 : Fin 3), fin7 i) := by
  interval_cases i <;> rfl

/-- **The locations of the gadget of a preparation preparing the data qubits.** -/
theorem prep_head (p : (SSh.prep : SSh u).P) (x : Fin ((steaneKit u).ng SSh.prep + 2))
    (hx : x.val < 7) (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.prep p).O x) :
    ((steaneKit u).gadC SSh.prep p).gate x m o = liftI (ιP (0 : Fin 1))
        (place1 ((0 : Fin 3), fin7 x.val) (ket0bra (obit (gshS SSh.prep x.val) o))) ∧
      ((steaneKit u).gadAt SSh.prep p).blk x = {ιP (0 : Fin 1) ((0 : Fin 3), fin7 x.val)} := by
  have h := wrap_prep (vOp x.val) _ (vOp_lt_seven hx) (injOK_gq (SSh.prep : SSh u) x.val)
    (p, unc m) o
  exact ⟨(gadC_gate _ p x m o).trans h.1, (gadAt_blk _ p x).trans h.2⟩

/-- An operator on one data qubit is an operator on the data block. -/
theorem place1_zero_eq_lift0 (i : Fin 7) (K : Matrix F2 F2 ℂ) :
    place1 ((0 : Fin 3), i) K = lift0 (piKron fun q => if q = i then K else 1) := by
  rw [← piKron_block0, place1]
  congr 1
  funext q
  rw [Function.update_apply]
  obtain ⟨c, j⟩ := q
  by_cases hc : c = 0
  · subst hc
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  · simp [hc]

/-- **The logical input of a preparation of the data qubits, in raw coordinates**: a product
operator on the seven data qubits whose good factors read the bits `w`, with at most one other
factor, sees on the inputs passing the `r`-filter, `r + #Fs ≤ 1`, only their logical component
`decodeBit w`. -/
theorem piKron_phiF_phiL {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2} {Fs : Finset (Fin 7)}
    {r : ℕ} (hr : r + Fs.card ≤ 1) (hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z' = w i) :
    piKron W * phiF r * phiL (AdaptiveCM.projL (decodeBit w)) = piKron W * phiF r := by
  have h := congrArg (fun M => DepthOne.sCode.Dᴴ * M * DepthOne.sCode.D) (rp_sCode hr hW)
  have hI := DepthOne.sCode.D_isometry
  have hU := DepthOne.sCode.D_unitary
  simp only [phiF, phiL, Matrix.mul_assoc] at h ⊢
  simp only [← Matrix.mul_assoc DepthOne.sCode.Dᴴ DepthOne.sCode.D, hI, Matrix.one_mul] at h
  rw [← Matrix.mul_assoc DepthOne.sCode.D DepthOne.sCode.Dᴴ, hU, Matrix.one_mul]
  exact h.symm

/-- The operators allowed at the location `t` of the preparation of the data qubits: an
operator on the data qubit `t`, reading the bit `o` when the location is not faulty. -/
def headSet (F' : Finset ℕ) (t : ℕ) (o : F2) : Set (Matrix V V ℂ) :=
  {Y | ∃ K, Y = place1 ((0 : Fin 3), fin7 t) K ∧ (t ∉ F' → ∀ z z', K z z' ≠ 0 → z' = o)}

/-- **A location preparing a data qubit inside the gadget of a preparation**: its slices are
allowed at its place `t` in the preparation of the data qubits. -/
theorem sl_prep_head_mem (p : (SSh.prep : SSh u).P) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.prep + 2))}
    (r : ((steaneKit u).gadC SSh.prep p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.prep p).gate i m) k)
      (((steaneKit u).gadAt SSh.prep p).blk i))
    (F' : Finset ℕ) (x : Fin ((steaneKit u).ng SSh.prep + 2)) (t : ℕ) (ht : x.val = t)
    (h7 : t < 7) (hF : x ∈ F ↔ t ∈ F') (m : Fin 1 → MQ → F2)
    (k : r.I x) (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) :
    sl e e' (r.op x (((steaneKit u).gadC SSh.prep p).gate x m) k) ∈ Submodule.span ℂ
      (headSet F' t (obit (gshS SSh.prep x.val)
        (r.outc x (((steaneKit u).gadC SSh.prep p).gate x m) k))) := by
  subst ht
  by_cases hxF : x ∈ F
  · refine Submodule.subset_span ⟨_, CompiledEC.eq_place1_res ?_ 0, fun h => absurd (hF.1 hxF) h⟩
    refine sl_isSupportedOn (fun v v' => ?_) e e'
    have h := hr x m k v v'
    rw [(prep_head p x h7 m
      (r.outc x (((steaneKit u).gadC SSh.prep p).gate x m) k)).2] at h
    rwa [Finset.map_singleton]
  · obtain ⟨A, hA, -⟩ := r.ideal x hxF m
    have hk : r.op x (((steaneKit u).gadC SSh.prep p).gate x m) k =
        ((steaneKit u).gadC SSh.prep p).gate x m
          (r.outc x (((steaneKit u).gadC SSh.prep p).gate x m) k) ⊗ₖ A k := hA k
    rw [hk, (prep_head p x h7 m _).1]
    refine Submodule.span_mono ?_ (sl_liftI_kron e e' _ (A k))
    rintro _ rfl
    refine ⟨_, rfl, fun _ z z' hz => ?_⟩
    by_contra h
    exact hz (by simp [ket0bra, h])

/-- **The preparation of the data qubits, in raw coordinates**: a product of operators allowed
at the seven locations preparing the data qubits sees, on the inputs passing the `r`-filter,
`r + #F' ≤ 1`, only their logical component, the decoding of the reported bits. -/
theorem prodUpTo_head {Y : ℕ → Matrix V V ℂ} {os : ℕ → F2} {F' : Finset ℕ} {r : ℕ}
    (hr : r + F'.card ≤ 1) (hY : ∀ t < 7, Y t ∈ headSet F' t (os t)) :
    prodUpTo Y 7 * lift0 (phiF r) *
        lift0 (phiL (AdaptiveCM.projL (decodeBit fun j : Fin 7 => os j.val))) =
      prodUpTo Y 7 * lift0 (phiF r) := by
  choose K hK hK' using hY
  have h1 : prodUpTo Y 7 = prodUpTo (fun t => lift0 (piKron fun q : Fin 7 =>
      if t = q.val then K q.val q.isLt else 1)) 7 := by
    refine prodUpTo_congr fun t ht => ?_
    rw [hK t ht, place1_zero_eq_lift0]
    congr 2
    funext q
    by_cases hq : t = q.val
    · subst hq
      rw [ite_eq_left (Fin.ext (fin7_val_of_lt ht)).symm, ite_eq_left rfl]
    · rw [ite_eq_right hq, ite_eq_right]
      rintro rfl
      exact hq (fin7_val_of_lt ht).symm
  have h2 : prodUpTo Y 7 = lift0 (piKron fun q : Fin 7 => K q.val q.isLt) := by
    rw [h1, prodUpTo_lift0, prodUpTo_piKron]
    congr 2
    funext q
    rw [prodUpTo_ite_one, ite_eq_left q.isLt]
  have hc : (univ.filter fun j : Fin 7 => j.val ∈ F').card ≤ F'.card :=
    Finset.card_le_card_of_injOn (fun j : Fin 7 => j.val) (fun j hj => by simpa using hj)
      (fun a _ b _ h => Fin.ext h)
  rw [h2, lift0_mul, lift0_mul, piKron_phiF_phiL (Fs := univ.filter fun j : Fin 7 => j.val ∈ F')
    (by omega) fun i hi z z' hz => hK' i.val i.isLt (by simpa using hi) z z' hz]

/-- The qubits of a location of a verified preparation placed in the memory of a gadget. -/
theorem wrap_slotOp_supp {P : Type} (a : QOp (Fin 3 × Fin 7) R1) :
    (wrap (P := P) (slotOp (ιP (0 : Fin 1)) (vRd 0) a)).supp =
      a.supp.map ⟨ιP 0, ιP_injective 0⟩ := by
  cases a <;> simp [wrap, slotOp, QOp.mapMem, QOp.supp]

/-- **The locations of the gadget of a preparation are those of the verified preparation.** -/
theorem prep_vprep (p : (SSh.prep : SSh u).P) (x : Fin ((steaneKit u).ng SSh.prep + 2))
    (t : ℕ) (ht : x.val = t) (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.prep p).O x) :
    ∃ o' : (vOp t).O, ((steaneKit u).gadC SSh.prep p).gate x m o =
        liftI (ιP (0 : Fin 1)) ((vOp t).gate (vrd m) o') ∧
      vrd (((steaneKit u).gadC SSh.prep p).upd x m o) = (vOp t).upd (vrd m) o' := by
  subst ht
  obtain ⟨o', h1, h2⟩ := wrap_slotOp (ιP_injective 0) (vOp x.val) (vK_lens 0 x.val) p (unc m)
    (toO (gq (SSh.prep : SSh u) x.val) (injOK_gq (SSh.prep : SSh u) x.val) o)
  exact ⟨o', (gadC_gate (SSh.prep : SSh u) p x m o).trans h1,
    (congrArg (vRd (0 : Fin 1)) (unc_gadC_upd (SSh.prep : SSh u) p x m o)).trans h2⟩

/-- The qubits of a location of the gadget of a preparation. -/
theorem prep_blk (p : (SSh.prep : SSh u).P) (x : Fin ((steaneKit u).ng SSh.prep + 2)) (t : ℕ)
    (ht : x.val = t) : ((steaneKit u).gadAt SSh.prep p).blk x =
      (vOp t).supp.map ⟨ιP (0 : Fin 1), ιP_injective (0 : Fin 1)⟩ := by
  subst ht
  exact (gadAt_blk (SSh.prep : SSh u) p x).trans (wrap_slotOp_supp (vOp x.val))

/-- **The output of the gadget of a preparation**: the slices of the operator of a path have
their columns in the span of the single-qubit errors on `|0̄⟩`, and without fault in the span
of `|0̄⟩`. -/
theorem prep_out (p : (SSh.prep : SSh u).P) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.prep + 2))}
    (r : ((steaneKit u).gadC SSh.prep p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.prep p).gate i m) k)
      (((steaneKit u).gadAt SSh.prep p).blk i)) (hF1 : F.card ≤ 1)
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.prep + 2)))
    (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (sl e e' (r.pOp (List.finRange ((steaneKit u).ng SSh.prep + 2)) s pth)) ∈
        colSub sxV1 ∧
      (F = ∅ → vsl b c b' c' (sl e e' (r.pOp (List.finRange ((steaneKit u).ng SSh.prep + 2)) s
        pth)) ∈ colSub (Submodule.span ℂ {sxInd})) := by
  have h := vprep_mem r (List.finRange ((steaneKit u).ng SSh.prep + 2)) (by simp; rfl)
    (F.image Fin.val) (Finset.card_image_le.trans hF1) (fun i hi => ?_)
    (fun i hi m o => prep_vprep p _ i (by simp) m o)
    (fun i hi _ m k v v' => by
      have h := hr _ m k v v'
      rwa [prep_blk p _ i (by simp)] at h)
    s pth e e' b c b' c'
  · refine ⟨h.1, fun h0 => h.2 fun t _ ht => ?_⟩
    rw [h0] at ht
    simp at ht
  · simp only [List.getElem_finRange, Finset.mem_image]
    constructor
    · exact fun h => ⟨_, h, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha

/-- **An operator on the data qubits fixing a subspace fixes a raw operator** whose slices have
their columns in that subspace. -/
theorem lift0_kron_mul_eq {R : Type} [Fintype R] [DecidableEq R]
    {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {P : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    (hΦ : ∀ v ∈ P, Φ *ᵥ v = v)
    {N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ}
    (h : ∀ e e' b c b' c', vsl b c b' c' (sl e e' N) ∈ colSub P) :
    (liftI (ιP (0 : Fin 1)) (lift0 Φ) ⊗ₖ (1 : Matrix R R ℂ)) * N = N :=
  sl_ext fun e e' => by
    rw [sl_liftI_mul]
    exact lift0_mul_eq_of_vsl fun b c b' c' => mul_eq_of_mem_colSub hΦ (h e e' b c b' c')

/-- **The input of the gadget of a preparation**: on the inputs passing the `ρ₀`-filter,
`ρ₀ + #F ≤ 1`, the operator of a path sees only their logical component, the decoding of the
bits reported by the seven preparations of the data qubits. -/
theorem prep_in (p : (SSh.prep : SSh u).P) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.prep + 2))}
    (r : ((steaneKit u).gadC SSh.prep p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.prep p).gate i m) k)
      (((steaneKit u).gadAt SSh.prep p).blk i)) (ρ₀ : ℕ) (hρ : ρ₀ + F.card ≤ 1)
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.prep + 2)))
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ)
    (hN : N = r.pOp (List.finRange ((steaneKit u).ng SSh.prep + 2)) s pth) :
    N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF ρ₀)) ⊗ₖ (1 : Matrix R R ℂ)) *
        (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL (decodeBit fun j : Fin 7 =>
          obs (fun x o => obit (gshS SSh.prep x.val) o) 0
            (List.finRange ((steaneKit u).ng SSh.prep + 2))
            (r.pOut (List.finRange ((steaneKit u).ng SSh.prep + 2)) s pth) j.val)))) ⊗ₖ
          (1 : Matrix R R ℂ)) =
      N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF ρ₀)) ⊗ₖ (1 : Matrix R R ℂ)) := by
  refine sl_ext fun e e' => ?_
  rw [sl_mul_liftI, sl_mul_liftI]
  have h := hN ▸ sl_pOp_mem r sl sl_mul sl_one_mem (fun _ => ())
    (fun x o => obit (gshS SSh.prep x.val) o) 0 (List.finRange ((steaneKit u).ng SSh.prep + 2))
    (fun i _ _ o => if i < 7 then headSet (F.image Fin.val) i o else Set.univ)
    (fun i hi m k e e' => by
      by_cases h7 : i < 7
      · rw [ite_eq_left h7]
        refine sl_prep_head_mem p r hr _ _ i (by simp) h7 ?_ m k e e'
        simp only [List.getElem_finRange, Finset.mem_image]
        exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by subst h; exact ha⟩
      · rw [ite_eq_right h7, Submodule.span_univ]
        exact Submodule.mem_top) s pth e e'
  have hc : ρ₀ + (F.image Fin.val).card ≤ 1 := by
    have := Finset.card_image_le (s := F) (f := Fin.val)
    omega
  have h0 := mem_of_span_of_linear (T := ⊥) (fun M : Matrix V V ℂ =>
      M * lift0 (phiF ρ₀) * lift0 (phiL (AdaptiveCM.projL (decodeBit fun j : Fin 7 =>
        obs (fun x o => obit (gshS SSh.prep x.val) o) 0
          (List.finRange ((steaneKit u).ng SSh.prep + 2))
          (r.pOut (List.finRange ((steaneKit u).ng SSh.prep + 2)) s pth) j.val))) -
        M * lift0 (phiF ρ₀))
    (fun a b => by simp only [Matrix.add_mul]; abel)
    (fun c a => by simp only [Matrix.smul_mul, smul_sub]) h (fun M hM => ?_)
  · rw [Submodule.mem_bot, sub_eq_zero] at h0
    exact h0
  · obtain ⟨rs, Y, -, -, hY, rfl⟩ := hM
    have h7 := prodUpTo_head (Y := Y) hc fun t ht => by
      have := hY t (by rw [List.length_finRange]; change t < 92; omega)
      simp only [ht, ↓reduceIte] at this
      exact this
    have e : prodUpTo Y ((steaneKit u).ng SSh.prep + 2) =
        prodUpTo (fun t => Y (7 + t)) 85 * prodUpTo Y 7 := prodUpTo_add Y 7 85
    rw [Submodule.mem_bot, sub_eq_zero, List.length_finRange, e]
    simp only [Matrix.mul_assoc] at h7 ⊢
    rw [h7]

/-- **The output of the gadget of a preparation decodes to the logical `|0⟩`**, with syndromes
passing the `s₁`-filter for `#F ≤ s₁ ≤ 1`. -/
theorem prep_fix (p : (SSh.prep : SSh u).P) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.prep + 2))}
    (r : ((steaneKit u).gadC SSh.prep p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.prep p).gate i m) k)
      (((steaneKit u).gadAt SSh.prep p).blk i))
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.prep + 2)))
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ)
    (hN : N = r.pOp (List.finRange ((steaneKit u).ng SSh.prep + 2)) s pth) (hF1 : F.card ≤ 1) :
    (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL 0))) ⊗ₖ (1 : Matrix R R ℂ)) * N =
        N ∧
      ∀ s₁, F.card ≤ s₁ → s₁ ≤ 1 →
        (liftI (ιP (0 : Fin 1)) (lift0 (phiF s₁)) ⊗ₖ (1 : Matrix R R ℂ)) * N = N := by
  have h := fun e e' b c b' c' => hN ▸ prep_out p r hr hF1 s pth e e' b c b' c'
  refine ⟨lift0_kron_mul_eq (fun v hv => (phiL_phiF_mulVec_of_mem_sxV1 hv).1)
    fun e e' b c b' c' => (h e e' b c b' c').1, fun s₁ h1 h2 => ?_⟩
  obtain rfl | rfl : s₁ = 0 ∨ s₁ = 1 := by omega
  · refine lift0_kron_mul_eq (P := Submodule.span ℂ {sxInd}) (fun v hv => ?_)
      fun e e' b c b' c' => (h e e' b c b' c').2 (Finset.card_eq_zero.1 (by omega))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [mulVec_smul, phiL_phiF_mulVec_sxInd.2]
  · exact lift0_kron_mul_eq (fun v hv => (phiL_phiF_mulVec_of_mem_sxV1 hv).2)
      fun e e' b c b' c' => (h e e' b c b' c').1

end Prep

/-- **The gadget of a preparation is fault tolerant** (Gottesman, Definition 10.13,
Section 13.1). -/
theorem steane_prep (p : (alphabet u).P (SSh.prep : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.prep : SSh u) p := by
  refine gadFTAt_of_kraus _ _ _ fun {R} _ _ {F} r hr s ρ hρ => ?_
  obtain ⟨ρ, rfl⟩ : ∃ ρ' : Fin 1 → ℕ, ρ' = ρ := ⟨ρ, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Fin 1 → MQ → F2, s' = s := ⟨s, rfl⟩
  have hρ' : ρ 0 + F.card ≤ 1 := by
    rw [← Fin.sum_univ_one ρ]
    exact hρ
  have key := fun pth => kraus_of_raw (u := u)
    (r.pOp (List.finRange ((steaneKit u).ng SSh.prep + 2)) s pth) ρ (∑ c, ρ c + F.card) 0 _
    (prep_fix p r hr s pth _ rfl (by omega)).1
    ((prep_fix p r hr s pth _ rfl (by omega)).2 _ (by omega)
      (by rw [Fin.sum_univ_one]; omega))
    (prep_in p r hr (ρ 0) hρ' s pth _ rfl)
  refine ⟨fun o => decodeBit fun j : Fin 7 => obs (fun x o => obit (gshS SSh.prep x.val) o) 0
      (List.finRange ((steaneKit u).ng SSh.prep + 2)) o j.val,
    fun pth => Classical.choose (key pth), ?_, ?_, ?_⟩
  · intro pth
    have h := (Classical.choose_spec (key pth)).1
    refine h.trans ?_
    change _ = place1 (0 : Fin 1) (ket0bra _) ⊗ₖ _
    rfl
  · intro pth
    exact (Classical.choose_spec (key pth)).2
  · intro o
    rfl

-- SKEL unit=g14.ks_prep size=L route=gadFTAt_of_kraus with lab o the Hamming decoding of the
--   seven outcomes at the head of the path (finS reads them from the data slots, which the
--   later locations do not write: the agreement lemma of gad_self). The first seven locations:
--   the decoded operator of the column on filtered inputs is |l⟩⟨l| ⊗ X with l the decoded bit
--   (MemTower.rp_sCode, as MemTower.measZ_rect, with r + #Fs ≤ 1). The verified preparation
--   then gives X^e |0̄⟩ with |e| at most its faults (MemEC.cmVer_memE), and the last seven
--   locations the logical X^l with a fault per faulty location (steane_pauli's computation):
--   the output is |l⟩ ⊗ syndrome of weight ≤ #F, so the product is |l⟩⟨l| ⊗ X'
/-- **The gadget of a measurement in the basis `Z` is fault tolerant** (Gottesman,
Definitions 10.14, 10.15, Section 13.3). -/
theorem steane_measZ (p : (alphabet u).P (SSh.measZ : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.measZ : SSh u) p := by
  sorry

-- SKEL unit=g14.ks_prep size=L route=as steane_measZ; the measurement of a qubit in the basis
--   X is |o⟩⟨o| H, so the column is the column of measZ after the transversal Hadamard, which
--   is the logical Hadamard (steane_had): the decoded operator is |l⟩⟨l| H ⊗ X
/-- **The gadget of a measurement in the basis `X` is fault tolerant.** -/
theorem steane_measX (p : (alphabet u).P (SSh.measX : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.measX : SSh u) p := by
  sorry

end SteaneKit

end HilbertMB
