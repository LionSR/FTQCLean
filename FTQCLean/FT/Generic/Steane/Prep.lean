/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Steane.Kit
import FTQCLean.FT.Generic.Steane.Bridge
import FTQCLean.FT.ExRec.Hilbert.Memory.RectsMeas
import FTQCLean.FT.ExRec.Hilbert.Memory.VPrepOutput
import FTQCLean.FT.ExRec.Hilbert.Memory.ReaderColumns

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
noncomputable abbrev gd1 : Matrix ((Fin 1 → F2) × (Fin 1 → (κS → F2) × MemTower.QSpec.WSM)) (Fin 1
  × MQ → F2) ℂ :=
  gd steaneCode (Equiv.refl (Fin 1 × MQ))

/-- **An operator on the data qubits of the block, in the coordinates of the slices.** -/
theorem place1_eqW (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    (place1 (0 : Fin 1) ((Φ ⊗ₖ (1 : Matrix MemTower.QSpec.WSM MemTower.QSpec.WSM ℂ)).submatrix eqW
      eqW)).submatrix
        (cur (Equiv.refl (Fin 1 × MQ)) F2).symm (cur (Equiv.refl (Fin 1 × MQ)) F2).symm =
      liftI (ιP (0 : Fin 1)) (lift0 Φ) := by
  ext σ τ
  rw [submatrix_apply, place1_apply',
    ite_eq_left (fun c hc => absurd (Fin.fin_one_eq_zero c) hc), mul_one]
  have hoff : F2.EqOffRange (ιP (0 : Fin 1)) σ τ ↔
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
    gd1ᴴ * (place1 (0 : Fin 1) L ⊗ₖ (1 : Matrix (Fin 1 → (κS → F2) × MemTower.QSpec.WSM)
      (Fin 1 → (κS → F2) × MemTower.QSpec.WSM) ℂ)) * gd1 =
      liftI (ιP (0 : Fin 1)) (lift0 (phiL (L.submatrix eF.symm eF.symm))) := by
  rw [conjTranspose_gd_mul_mul_gd, gDec_conj_place1_log,
    show steaneCode = (sCodeF.envExt MemTower.QSpec.WSM 0).reindexY eqW from rfl, reindexY_conj,
    envExt_conj_log, sCodeF_conj_log]
  exact place1_eqW _

/-- **The filter of the block in raw coordinates**: the filter of the Steane code on the data
qubits, the identity on the rest. -/
theorem gd1_filt (ρ : Fin 1 → ℕ) :
    gd1ᴴ * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ steaneCode.gFilt univ ρ) * gd1 =
      liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) := by
  have hF : steaneCode.gFilt univ ρ = place1 0 ((sCodeF.envExt MemTower.QSpec.WSM 0).filt (ρ 0)) :=
    by
    unfold gFilt place1
    congr 1
    funext b
    rw [Fin.fin_one_eq_zero b]
    simp
    rfl
  rw [hF, conjTranspose_gd_mul_mul_gd, gDec_conj_place1,
    show steaneCode = (sCodeF.envExt MemTower.QSpec.WSM 0).reindexY eqW from rfl, reindexY_conj,
    envExt_conj_filt, sCodeF_conj_filt]
  exact place1_eqW _

/-- **Decoding an operator given by its raw form.** -/
theorem gdec_raw {R : Type} [Fintype R] [DecidableEq R]
    {Dl : Matrix ((Fin 1 → F2) × (Fin 1 → (κS → F2) × MemTower.QSpec.WSM))
      ((Fin 1 → F2) × (Fin 1 → (κS → F2) × MemTower.QSpec.WSM)) ℂ}
    {A : Matrix (Fin 1 × MQ → F2) (Fin 1 × MQ → F2) ℂ} (h : gd1ᴴ * Dl * gd1 = A) :
    (steaneKit u).gdec (a := 1) (A ⊗ₖ (1 : Matrix R R ℂ)) =
      (Dl ⊗ₖ (1 : Matrix R R ℂ)).submatrix
        (Equiv.prodAssoc (Fin 1 → F2) (Fin 1 → (κS → F2) × MemTower.QSpec.WSM) R).symm
        (Equiv.prodAssoc (Fin 1 → F2) (Fin 1 → (κS → F2) × MemTower.QSpec.WSM) R).symm := by
  have hgg : gd1 * gd1ᴴ = 1 := (steaneKit u).gd_mul_conjTranspose_gd (a := 1)
  have key : (gd1 ⊗ₖ (1 : Matrix R R ℂ)) * (A ⊗ₖ (1 : Matrix R R ℂ)) *
      (gd1 ⊗ₖ (1 : Matrix R R ℂ))ᴴ = Dl ⊗ₖ (1 : Matrix R R ℂ) := by
    rw [← h, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hgg, Matrix.one_mul, Matrix.mul_assoc, hgg, Matrix.mul_one]
  change ((gd1 ⊗ₖ (1 : Matrix R R ℂ)) * (A ⊗ₖ (1 : Matrix R R ℂ)) *
    (gd1 ⊗ₖ (1 : Matrix R R ℂ))ᴴ).submatrix _ _ = _
  rw [key]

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
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ) =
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
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) * Y = Y := by
    rw [hYdef, dL, ← Kit.gdec_mul, ← Matrix.mul_assoc, hout]
  have h2 : Y * (place1 (0 : Fin 1) (hZ b) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) = Y := by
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
      liftI (ιP (0 : Fin 1)) (place1 q (Matrix.single (0 : F2) (obit _ o) (1 : ℂ))) ∧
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
        (place1 ((0 : Fin 3), fin7 x.val) (Matrix.single
          (0 : F2) (obit (gshS SSh.prep x.val) o)
            (1 : ℂ))) ∧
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
    exact hz (by simp [Ne.symm h])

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
    have hs (b : F2) : Matrix.single (0 : F2) b (1 : ℂ) =
        Matrix.of fun x y : F2 => if x = 0 ∧ y = b then (1 : ℂ) else 0 := by
      ext x y
      simp [Matrix.single_apply, eq_comm]
    change _ = place1 (0 : Fin 1) (Matrix.single (0 : F2) _ (1 : ℂ)) ⊗ₖ _
    rw [hs]
    rfl
  · intro pth
    exact (Classical.choose_spec (key pth)).2
  · intro o
    rfl

section Code

/-- The vectors of a block vanishing on the words of Hamming-decoded parity other than `l`. -/
def decSet (l : F2) : Submodule ℂ ((Fin 7 → F2) → ℂ) where
  carrier := {v | ∀ y, decodeBit y ≠ l → v y = 0}
  add_mem' ha hb y hy := by simp [ha y hy, hb y hy]
  zero_mem' _ _ := rfl
  smul_mem' c v hv y hy := by simp [hv y hy]

/-- Flipping every bit of a word flips its Hamming-decoded parity. -/
theorem decodeBit_add_const (y : Fin 7 → F2) (l : F2) :
    decodeBit (y + fun _ => l) = decodeBit y + l := by
  have hc : Hamming743.checkMatrix *ᵥ (fun _ : Fin 7 => l) = 0 := by
    rcases F2.eq_zero_or_eq_one l with rfl | rfl <;> decide
  have hp : parity (fun _ : Fin 7 => l) = l := by
    rcases F2.eq_zero_or_eq_one l with rfl | rfl <;> decide
  have hp' : parity (y + fun _ => l) = parity y + parity fun _ : Fin 7 => l := by
    simp only [parity, Pi.add_apply, Finset.sum_add_distrib]
  rw [decodeBit, decodeBit, Matrix.mulVec_add, hc, add_zero, hp', hp]
  ring

/-- The logical projector on `|l⟩` of one block, pulled back to the data qubits. -/
theorem phiL_projL_eq (l : F2) : phiL (AdaptiveCM.projL l) =
    DepthOne.sFrame.embed DepthOne.sZero *
      (AdaptiveCM.projL l ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) *
        (DepthOne.sFrame.embed DepthOne.sZero)ᴴ := by
  simp [phiL, DepthOne.sCode]

/-- A vector vanishing on the words of Hamming-decoded parity other than `l` is fixed by the
logical projector on `|l⟩`. -/
theorem phiL_mulVec_of_mem_decSet {l : F2} {v : (Fin 7 → F2) → ℂ} (hv : v ∈ decSet l) :
    phiL (AdaptiveCM.projL l) *ᵥ v = v := by
  have h : (AdaptiveCM.projL l ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) *ᵥ
      ((DepthOne.sFrame.embed DepthOne.sZero)ᴴ *ᵥ v) =
      (DepthOne.sFrame.embed DepthOne.sZero)ᴴ *ᵥ v := by
    funext ⟨x, s⟩
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single s]
    · simp only [kroneckerMap_apply, AdaptiveCM.projL_apply, one_apply_eq, mul_one, true_and]
      by_cases hx : x 0 = l
      · rw [ite_eq_left hx, one_mul]
      · rw [ite_eq_right hx, zero_mul, mulVec, dotProduct]
        refine (Finset.sum_eq_zero fun y _ => ?_).symm
        by_cases hy : v y = 0
        · rw [hy, mul_zero]
        · have hd : decodeBit y ≠ x 0 := by
            rw [show decodeBit y = l by by_contra h; exact hy (hv y h)]
            exact Ne.symm hx
          rw [conjTranspose_apply, Stab.embed_apply_eq_zero DepthOne.sFrame_zbar
            DepthOne.sFrame_xbar DepthOne.sFrame_dec DepthOne.sZero s hd, star_zero, zero_mul]
    · intro s' _ hs
      simp [kroneckerMap_apply, Ne.symm hs]
    · simp
    · intro x' _ hx
      refine Finset.sum_eq_zero fun s' _ => ?_
      simp [kroneckerMap_apply, AdaptiveCM.projL_apply, Ne.symm hx]
    · simp
  rw [phiL_projL_eq, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_mulVec,
    DepthOne.sFrame.embed_mul_conjTranspose, one_mulVec]

/-- The data qubits of `|0̄⟩` after the logical `X^l`. -/
noncomputable def wL (l : F2) : (Fin 7 → F2) → ℂ :=
  fun y => sxInd (y + fun _ => l)

/-- The transversal `X^l` applied to a vector. -/
theorem xw_mulVec (w : Fin 7 → F2) (v : (Fin 7 → F2) → ℂ) : xw w *ᵥ v = fun y => v (y + w) := by
  funext y
  rw [mulVec, dotProduct, Finset.sum_eq_single (y + w)]
  · rw [xw, DepthOne.permM_apply, ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero]),
      one_mul]
  · intro y' _ hy
    rw [xw, DepthOne.permM_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hy (by rw [add_assoc, F2.vec_add_self, add_zero])
  · simp

/-- A word at distance at most one from the coset of the simplex code shifted by the constant
word `l` has Hamming-decoded parity `l`. -/
theorem decodeBit_of_isSx_update_add {y : Fin 7 → F2} {i : Fin 7} {z l : F2}
    (h : IsSx (Function.update y i z + fun _ => l)) : decodeBit y = l := by
  have e : Function.update y i z + (fun _ => l) =
      Function.update (y + fun _ => l) i (z + l) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [e] at h
  have h0 := decodeBit_eq_zero_of_isSx_update h
  rw [decodeBit_add_const] at h0
  have : decodeBit y = decodeBit y + l + l := by rw [add_assoc, F2.add_self, add_zero]
  rw [this, h0, zero_add]

/-- **A single-qubit operator on `X̄^l |0̄⟩`** gives a vector vanishing on the words of decoded
parity other than `l`. -/
theorem actQ_wL_mem_decSet (l : F2) (i : Fin 7) (e : Matrix F2 F2 ℂ) :
    actQ i e (wL l) ∈ decSet l := by
  intro y hy
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [wL, sxInd, ite_eq_right (fun h => hy (decodeBit_of_isSx_update_add h)), mul_zero]

/-- `X̄^l |0̄⟩` has decoded parity `l`. -/
theorem wL_mem_decSet (l : F2) : wL l ∈ decSet l := by
  intro y hy
  rw [wL, sxInd, ite_eq_right]
  intro h
  refine hy (decodeBit_of_isSx_update_add (i := 0) (z := y 0) ?_)
  rwa [Function.update_eq_self]

/-- `X̄^l |0̄⟩` is a codeword of the Steane code. -/
theorem wL_mem_codeSpace (l : F2) : wL l ∈ Steane713.code.codeSpace := by
  rcases F2.eq_zero_or_eq_one l with rfl | rfl
  · have e : wL 0 = sxInd := funext fun y => by
      rw [wL]
      congr 1
      funext j
      simp
    rw [e]
    exact sxInd_mem_codeSpace
  · have hu : (fun _ : Fin 7 => (1 : F2)) ∈ Steane713.css.C_Z.dual := by
      rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_Z, Hamming743.dual_code,
        LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      decide
    have e : wL 1 = Steane713.css.cosetState fun _ => 1 := funext fun y => by
      have hs : y - (fun _ => (1 : F2)) = y + fun _ => 1 := by
        funext j
        simp only [Pi.sub_apply, Pi.add_apply]
        generalize y j = a
        revert a
        decide
      simp only [wL, sxInd, CSSCode.cosetState]
      by_cases h : IsSx (y + fun _ => 1)
      · rw [ite_eq_left h, ite_eq_left (by rw [hs]; exact (isSx_iff_mem _).1 h)]
      · rw [ite_eq_right h, ite_eq_right (by rw [hs]; exact fun h' => h ((isSx_iff_mem _).2 h'))]
    rw [e]
    exact CSSCode.cosetState_mem_codeSpace hu

/-- A codeword is a code state without error. -/
theorem mem_errorSpace_of_mem_codeSpace {v : (Fin 7 → F2) → ℂ}
    (hv : v ∈ Steane713.code.codeSpace) (s : ℕ) : v ∈ Steane713.code.errorSpace s := by
  rw [StabCode.errorSpace_eq_filterSpace]
  refine QCode.filterSpace_mono _ (Nat.zero_le s) ?_
  rw [← StabCode.errorSpace_eq_filterSpace]
  exact Submodule.subset_span ⟨1, by simp, v, hv, by simp⟩

/-- **The states `X̄^l |0̄⟩` with at most one error**: a single-qubit operator on `X̄^l |0̄⟩` gives
a code state with at most one error, of decoded parity `l`. -/
theorem actQ_wL_mem (l : F2) (i : Fin 7) (e : Matrix F2 F2 ℂ) :
    actQ i e (wL l) ∈ Steane713.code.errorSpace 1 ⊓ decSet l := by
  refine ⟨?_, actQ_wL_mem_decSet l i e⟩
  rw [StabCode.errorSpace_eq_filterSpace, ← place1_mulVec]
  exact QCode.mulVec_mem_filterSpace ((isSupportedOn_place1 i e).mem_siteErrors (by simp))
    (wL_mem_codeSpace l)

/-- `X̄^l |0̄⟩` is a code state of decoded parity `l`. -/
theorem wL_mem (l : F2) (s : ℕ) : wL l ∈ Steane713.code.errorSpace s ⊓ decSet l :=
  ⟨mem_errorSpace_of_mem_codeSpace (wL_mem_codeSpace l) s, wL_mem_decSet l⟩

/-- The transversal `X^l` after a single-qubit operator on `|0̄⟩` is a single-qubit operator on
`X̄^l |0̄⟩`. -/
theorem xw_mulVec_actQ (l : F2) (i : Fin 7) (e : Matrix F2 F2 ℂ) :
    xw (fun _ => l) *ᵥ actQ i e sxInd =
      actQ i (Matrix.of fun a b => e (a + l) (b + l)) (wL l) := by
  rw [xw_mulVec]
  funext y
  simp only [actQ, wL, Pi.add_apply, of_apply]
  refine Fintype.sum_equiv (Equiv.addRight l) _ _ fun z => ?_
  have e1 : Function.update (y + fun _ => l) i z =
      Function.update y i (z + l) + fun _ => l := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [add_assoc, F2.add_self]
    · simp [hj]
  simp only [Equiv.coe_addRight, add_assoc, F2.add_self, add_zero, e1]

/-- **The transversal `X^l` on single-qubit errors on `|0̄⟩`.** -/
theorem xw_mulVec_mem_of_mem_sxV1 (l : F2) {v : (Fin 7 → F2) → ℂ} (hv : v ∈ sxV1) :
    xw (fun _ => l) *ᵥ v ∈ Steane713.code.errorSpace 1 ⊓ decSet l := by
  have h : sxV1 ≤ (Steane713.code.errorSpace 1 ⊓ decSet l).comap
      (xw (fun _ => l)).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨i, e⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, xw_mulVec_actQ]
    exact actQ_wL_mem l i _
  exact h hv

/-- The square of the Pauli `X^l` is the identity. -/
theorem pauliM_mul_self (l : F2) : xzMat l 0 * xzMat l 0 = 1 := by
  have e : xzMat l 0 = DepthOne.permM (· + l) := by
    ext a b
    simp [xzMat, DepthOne.permM_apply]
  rw [e, permM_mul, ← DepthOne.permM_id]
  congr 1
  funext a
  simp [add_assoc, F2.add_self]

/-- The transversal `X^l` as a product operator. -/
theorem piKron_pauliM (l : F2) : piKron (fun _ : Fin 7 => xzMat l 0) = xw fun _ => l := by
  ext y y'
  rw [piKron_apply, xw, DepthOne.permM_apply]
  simp only [xzMat, of_apply, zero_mul, ZMod.val_zero, pow_zero]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  simp only [Finset.mem_univ, forall_const, funext_iff, Pi.add_apply]

/-- **The transversal `X^l` with one arbitrary factor, on `|0̄⟩`**: a code state with at most one
error, of decoded parity `l`. -/
theorem piKron_mulVec_sxInd_mem (l : F2) (W : Fin 7 → Matrix F2 F2 ℂ) (q0 : Fin 7)
    (hW : ∀ q, q ≠ q0 → W q = xzMat l 0) :
    piKron W *ᵥ sxInd ∈ Steane713.code.errorSpace 1 ⊓ decSet l := by
  have e : piKron W = place1 q0 (W q0 * xzMat l 0) * piKron (fun _ : Fin 7 => xzMat l 0) := by
    rw [place1_mul_piKron]
    congr 1
    funext q
    by_cases hq : q = q0
    · subst hq
      rw [Function.update_self, Matrix.mul_assoc, pauliM_mul_self, Matrix.mul_one]
    · rw [Function.update_of_ne hq, hW q hq]
  rw [e, ← mulVec_mulVec, piKron_pauliM, xw_mulVec, place1_mulVec]
  exact actQ_wL_mem l q0 _

/-- The filters and the logical projector fix the code states with at most `s` errors of decoded
parity `l`. -/
theorem phiL_phiF_mulVec_of_mem {l : F2} {s : ℕ} {v : (Fin 7 → F2) → ℂ}
    (hv : v ∈ Steane713.code.errorSpace s ⊓ decSet l) :
    phiL (AdaptiveCM.projL l) *ᵥ v = v ∧ phiF s *ᵥ v = v :=
  ⟨phiL_mulVec_of_mem_decSet hv.2, by
    rw [phiF_eq, Submodule.projMatrix_mulVec_eq_self_iff]
    exact hv.1⟩

/-- The slices of a product with an operator on the data block, on the right. -/
theorem vsl_mul_lift0 (b c b' c' : Fin 7 → F2) (W : Matrix V V ℂ)
    (g : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    vsl b c b' c' (W * lift0 g) = vsl b c b' c' W * g := by
  have h : ∀ (a a' d d' : Fin 7 → F2) (X : Matrix V V ℂ),
      vsl a a' d d' Xᴴ = (vsl d d' a a' X)ᴴ := fun _ _ _ _ _ => by
    ext
    rfl
  rw [← conjTranspose_conjTranspose (W * lift0 g), h, conjTranspose_mul, lift0_conjTranspose,
    vsl_lift0_mul', conjTranspose_mul, conjTranspose_conjTranspose, ← h,
    conjTranspose_conjTranspose]

/-- The operators whose columns lie in `P`, multiplied on the right. -/
theorem mul_mem_colSub {P : Submodule ℂ ((Fin 7 → F2) → ℂ)} {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub P) (N : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) : M * N ∈ colSub P := by
  intro x
  have e : (fun d => (M * N) d x) = ∑ y, N y x • fun d => M d y := by
    funext d
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e]
  exact P.sum_mem fun y _ => P.smul_mem _ (hM y)

/-- An operator mapping `P` into `P'`, applied to the operators whose columns lie in `P`. -/
theorem mul_mem_colSub_of_map {P P' : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    {Φ M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} (hΦ : ∀ v ∈ P, Φ *ᵥ v ∈ P') (hM : M ∈ colSub P) :
    Φ * M ∈ colSub P' := by
  intro x
  have e : (fun d => (Φ * M) d x) = Φ *ᵥ fun d => M d x := by
    funext d
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [e]
  exact hΦ _ (hM x)

/-- **The transversal `X^l` on `|0̄⟩`.** -/
theorem piKron_mul_mem_of_span (l : F2) (s : ℕ) {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub (Submodule.span ℂ {sxInd})) :
    piKron (fun _ : Fin 7 => xzMat l 0) * M ∈
      colSub (Steane713.code.errorSpace s ⊓ decSet l) := by
  refine mul_mem_colSub_of_map (fun v hv => ?_) hM
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [mulVec_smul, piKron_pauliM, xw_mulVec]
  exact Submodule.smul_mem _ _ (wL_mem l s)

/-- **The transversal `X^l` on single-qubit errors on `|0̄⟩`**, on operators. -/
theorem piKron_mul_mem_of_sxV1 (l : F2) {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub sxV1) :
    piKron (fun _ : Fin 7 => xzMat l 0) * M ∈
      colSub (Steane713.code.errorSpace 1 ⊓ decSet l) := by
  refine mul_mem_colSub_of_map (fun v hv => ?_) hM
  rw [piKron_pauliM]
  exact xw_mulVec_mem_of_mem_sxV1 l hv

/-- **The transversal `X^l` with one arbitrary factor, on `|0̄⟩`**, on operators. -/
theorem piKron_mul_mem_of_span' (l : F2) (W : Fin 7 → Matrix F2 F2 ℂ) (q0 : Fin 7)
    (hW : ∀ q, q ≠ q0 → W q = xzMat l 0) {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub (Submodule.span ℂ {sxInd})) :
    piKron W * M ∈ colSub (Steane713.code.errorSpace 1 ⊓ decSet l) := by
  refine mul_mem_colSub_of_map (fun v hv => ?_) hM
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (piKron_mulVec_sxInd_mem l W q0 hW)

/-- **Operators on distinct data qubits multiply to a product operator**: seven operators placed
on the data qubits `g t` along a bijection with inverse `h`. -/
theorem prodUpTo_place1 {Y : ℕ → Matrix V V ℂ} {K : ℕ → Matrix F2 F2 ℂ} {g : ℕ → Fin 7}
    {h : Fin 7 → ℕ} (hh : ∀ q, h q < 7) (hgh : ∀ q, g (h q) = q) (hhg : ∀ t < 7, h (g t) = t)
    (hY : ∀ t < 7, Y t = place1 ((0 : Fin 3), g t) (K t)) :
    prodUpTo Y 7 = lift0 (piKron fun q => K (h q)) := by
  have h1 : prodUpTo Y 7 = prodUpTo (fun t => lift0 (piKron fun q : Fin 7 =>
      if t = h q then K (h q) else 1)) 7 := by
    refine prodUpTo_congr fun t ht => ?_
    rw [hY t ht, place1_zero_eq_lift0]
    congr 2
    funext q
    by_cases hq : t = h q
    · subst hq
      rw [ite_eq_left (hgh q).symm, ite_eq_left rfl]
    · rw [ite_eq_right hq, ite_eq_right]
      rintro rfl
      exact hq (hhg t ht).symm
  rw [h1, prodUpTo_lift0, prodUpTo_piKron]
  congr 2
  funext q
  rw [prodUpTo_ite_one, ite_eq_left (hh q)]

end Code

section MeasPath

/-- The faulty locations of the verified preparation inside the gadget of a measurement. -/
def vFaults (F' : Finset ℕ) : Finset ℕ :=
  (range 92).filter fun i => 7 + i ∈ F'

/-- The verified preparation has at most as many faulty locations as the whole gadget. -/
theorem card_vFaults_le (F' : Finset ℕ) : (vFaults F').card ≤ F'.card :=
  Finset.card_le_card_of_injOn (fun i => 7 + i) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun a _ b _ h => by simpa using h)

/-- **The operators allowed at the location `t` of the gadget of a measurement**, the
measurements of the data qubits being allowed in `hd`, the data slots and the records of the
verified preparation being `a` before and `a'` after the location, the location reporting `o`:
the measurements of the data qubits write their outcome in the slot of the qubit, the verified
preparation keeps the data slots, and the last seven locations apply `X` to a data qubit,
controlled by the decoded data slots, unless faulty. -/
def mzSet (hd : ℕ → F2 → Set (Matrix V V ℂ)) (F' : Finset ℕ) (t : ℕ) (a a' : (Fin 7 → F2) × R1)
    (o : F2) : Set (Matrix V V ℂ) :=
  if t < 7 then {Y | Y ∈ hd t o ∧ a'.1 = Function.update a.1 (fin7 t) o}
  else if t < 99 then {Y | Y ∈ mLocSet vOp (vFaults F') (t - 7) a.2 a'.2 ∧ a'.1 = a.1}
  else {Y | (∃ K, Y = place1 ((0 : Fin 3), fin7 t) K ∧
    (t ∉ F' → K = xzMat (decodeBit a.1) 0)) ∧ a'.1 = a.1}

/-- **The data slots along the gadget of a measurement**: after the seven measurements of the
data qubits they hold the reported outcomes, and the later locations keep them. -/
theorem mz_traj {hd : ℕ → F2 → Set (Matrix V V ℂ)} {F' : Finset ℕ}
    {rs : ℕ → (Fin 7 → F2) × R1} {Y : ℕ → Matrix V V ℂ} {os : ℕ → F2}
    (hY : ∀ t < 106, Y t ∈ mzSet hd F' t (rs t) (rs (t + 1)) (os t)) :
    ∀ t, 7 ≤ t → t ≤ 106 → (rs t).1 = fun j => os j.val := by
  have h1 : ∀ t ≤ 7, ∀ j : Fin 7, (rs t).1 j = if j.val < t then os j.val else (rs 0).1 j := by
    intro t
    induction t with
    | zero => intro _ j; simp
    | succ t ih =>
      intro ht j
      have h := (hY t (by omega))
      rw [mzSet, ite_eq_left (by omega)] at h
      rw [h.2]
      by_cases hj : j = fin7 t
      · subst hj
        rw [Function.update_self, fin7_val_of_lt (by omega), ite_eq_left (by omega)]
      · rw [Function.update_of_ne hj, ih (by omega)]
        have hjt : j.val ≠ t := fun e => hj (Fin.ext (by rw [fin7_val_of_lt (by omega), e]))
        by_cases hlt : j.val < t
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  intro t ht7 ht
  induction t, ht7 using Nat.le_induction with
  | base => exact funext fun j => by rw [h1 7 le_rfl j, ite_eq_left j.isLt]
  | succ t ht7 ih =>
    have h := hY t (by omega)
    rw [mzSet, ite_eq_right (by omega)] at h
    split_ifs at h
    · rw [h.2, ih (by omega)]
    · rw [h.2, ih (by omega)]

/-- **The gadget of a measurement in the basis `Z` sees only the logical component of its
input**: on the inputs passing the `r`-filter, `r + #F' ≤ 1`, a product along a trajectory of
the gadget sees only their logical component, the decoding of the outcomes of the seven
measurements of the data qubits. -/
theorem mz_in {F' : Finset ℕ} {rs : ℕ → (Fin 7 → F2) × R1} {Y : ℕ → Matrix V V ℂ}
    {os : ℕ → F2} (hY : ∀ t < 106, Y t ∈ mzSet (headSet F') F' t (rs t) (rs (t + 1)) (os t))
    {r : ℕ}
    (hr : r + F'.card ≤ 1) :
    prodUpTo Y 106 * lift0 (phiF r) *
        lift0 (phiL (AdaptiveCM.projL (decodeBit fun j : Fin 7 => os j.val))) =
      prodUpTo Y 106 * lift0 (phiF r) := by
  have h7 := prodUpTo_head (Y := Y) hr fun t ht => by
    have h := hY t (by omega)
    rw [mzSet, ite_eq_left ht] at h
    exact h.1
  rw [prodUpTo_add Y 7 99]
  simp only [Matrix.mul_assoc] at h7 ⊢
  rw [h7]

/-- **The output of the gadget of a measurement**: when the measurements of the data qubits act
on the measured qubit, the slices of a product along a trajectory of the gadget have their columns
in the code states of decoded parity the decoded outcome with at most `s₁` errors,
`#F' ≤ s₁ ≤ 1`. -/
theorem mz_out {hd : ℕ → F2 → Set (Matrix V V ℂ)}
    (hhd : ∀ t o, ∀ Y ∈ hd t o, ∃ K, Y = place1 ((0 : Fin 3), fin7 t) K) {F' : Finset ℕ}
    {rs : ℕ → (Fin 7 → F2) × R1} {Y : ℕ → Matrix V V ℂ} {os : ℕ → F2}
    (hY : ∀ t < 106, Y t ∈ mzSet hd F' t (rs t) (rs (t + 1)) (os t)) {s₁ : ℕ}
    (h1 : F'.card ≤ s₁) (h2 : s₁ ≤ 1) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (prodUpTo Y 106) ∈ colSub (Steane713.code.errorSpace s₁ ⊓
      decSet (decodeBit fun j : Fin 7 => os j.val)) := by
  set l := decodeBit fun j : Fin 7 => os j.val with hl
  have htr := mz_traj hY
  -- the measurements of the data qubits
  have hM : ∀ t < 7, ∃ K, Y t = place1 ((0 : Fin 3), fin7 t) K := fun t ht => by
    have h := hY t (by omega)
    rw [mzSet, ite_eq_left ht] at h
    exact hhd t _ _ h.1
  choose! KM hKM using hM
  have eM := prodUpTo_place1 (Y := Y) (K := KM) (g := fin7) (h := fun q => q.val)
    (fun q => q.isLt) (fun q => Fin.ext (fin7_val_of_lt q.isLt)) (fun t ht => fin7_val_of_lt ht)
    hKM
  -- the logical `X`
  have hX : ∀ t < 7, ∃ K, Y (99 + t) = place1 ((0 : Fin 3), fin7 (99 + t)) K ∧
      (99 + t ∉ F' → K = xzMat l 0) := fun t ht => by
    have h := hY (99 + t) (by omega)
    rw [mzSet, ite_eq_right (by omega), ite_eq_right (by omega)] at h
    obtain ⟨⟨K, hK, hK'⟩, -⟩ := h
    refine ⟨K, hK, fun hF => ?_⟩
    rw [hK' hF, htr (99 + t) (by omega) (by omega)]
  choose! KX hKX hKX' using hX
  have eX := prodUpTo_place1 (Y := fun t => Y (99 + t)) (K := KX) (g := fun t => fin7 (99 + t))
    (h := fun q => (q.val + 6) % 7) (fun q => Nat.mod_lt _ (by norm_num))
    (fun q => Fin.ext (by simp only [fin7]; omega)) (fun t ht => by simp only [fin7]; omega)
    hKX
  -- the verified preparation
  have hV : ∀ m < 92, Y (7 + m) ∈ mLocSet vOp (vFaults F') m (rs (7 + m)).2
      (rs (7 + m + 1)).2 := fun m hm => by
    have h := hY (7 + m) (by omega)
    rw [mzSet, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left] at h
    exact h.1
  have hV' := vPath_mem ((card_vFaults_le F').trans (h1.trans h2)) (fun m => (rs (7 + m)).2)
    (fun m => Y (7 + m)) hV b c b' c'
  have e : prodUpTo Y 106 = prodUpTo (fun t => Y (99 + t)) 7 *
      prodUpTo (fun t => Y (7 + t)) 92 * prodUpTo Y 7 := by
    rw [show 106 = 99 + 7 from rfl, prodUpTo_add Y 99 7, show 99 = 7 + 92 from rfl,
      prodUpTo_add Y 7 92, Matrix.mul_assoc]
  rw [e, eM, eX, vsl_mul_lift0, vsl_lift0_mul']
  refine mul_mem_colSub ?_ _
  by_cases hF : ∃ t < 7, 99 + t ∈ F'
  · obtain ⟨t0, ht0, hF0⟩ := hF
    have hone : ∀ x ∈ F', x = 99 + t0 := fun x hx =>
      Finset.card_le_one.1 (h1.trans h2) x hx _ hF0
    have hs : s₁ = 1 := by
      have := Finset.card_pos.2 ⟨_, hF0⟩
      omega
    subst hs
    refine piKron_mul_mem_of_span' l _ (fin7 (99 + t0)) (fun q hq => hKX' _
      (Nat.mod_lt _ (by norm_num)) fun hq' => hq ?_) (hV'.2 fun m _ hm => ?_)
    · have := hone _ hq'
      exact Fin.ext (by simp only [fin7]; omega)
    · have := hone _ (Finset.mem_filter.1 hm).2
      omega
  · push Not at hF
    have hW : (fun q : Fin 7 => KX ((q.val + 6) % 7)) = fun _ => xzMat l 0 :=
      funext fun q => hKX' _ (Nat.mod_lt _ (by norm_num)) (hF _ (Nat.mod_lt _ (by norm_num)))
    rw [hW]
    obtain rfl | rfl : s₁ = 0 ∨ s₁ = 1 := by omega
    · refine piKron_mul_mem_of_span l 0 (hV'.2 fun m _ hm => ?_)
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 h1)] at hm
      simp [vFaults] at hm
    · exact piKron_mul_mem_of_sxV1 l hV'.1

/-- The operators allowed at the location `t` of the measurement of the data qubits in the basis
`X`: an operator `K` on the data qubit `t` such that `K H` reads the bit `o` when the location is
not faulty. -/
def headSetX (F' : Finset ℕ) (t : ℕ) (o : F2) : Set (Matrix V V ℂ) :=
  {Y | ∃ K, Y = place1 ((0 : Fin 3), fin7 t) K ∧
    (t ∉ F' → ∀ z z', (K * hadM) z z' ≠ 0 → z' = o)}

/-- **The measurement of the data qubits in the basis `X`, in raw coordinates**: a product of
operators allowed at the seven locations measuring the data qubits sees, on the inputs passing the
`r`-filter, `r + #F' ≤ 1`, only their logical component in the basis `X`, `H |l⟩⟨l| H` for `l` the
decoding of the reported bits. -/
theorem prodUpTo_headX {Y : ℕ → Matrix V V ℂ} {os : ℕ → F2} {F' : Finset ℕ} {r : ℕ}
    (hr : r + F'.card ≤ 1) (hY : ∀ t < 7, Y t ∈ headSetX F' t (os t)) :
    prodUpTo Y 7 * lift0 (phiF r) * lift0 (phiL (Clifford.hadamard (0 : Fin 1) *
        AdaptiveCM.projL (decodeBit fun j : Fin 7 => os j.val) *
        Clifford.hadamard (0 : Fin 1))) =
      prodUpTo Y 7 * lift0 (phiF r) := by
  choose! K hK hK' using hY
  have e := prodUpTo_place1 (Y := Y) (K := K) (g := fin7) (h := fun q => q.val)
    (fun q => q.isLt) (fun q => Fin.ext (fin7_val_of_lt q.isLt)) (fun t ht => fin7_val_of_lt ht)
    hK
  have hc : (univ.filter fun j : Fin 7 => j.val ∈ F').card ≤ F'.card :=
    Finset.card_le_card_of_injOn (fun j : Fin 7 => j.val) (fun j hj => by simpa using hj)
      (fun a _ b _ h => Fin.ext h)
  rw [e, lift0_mul, lift0_mul, ← piKron_mul_phiF_eq_had
    (Fs := univ.filter fun j : Fin 7 => j.val ∈ F') (by omega)
    fun i hi z z' hz => hK' i.val i.isLt (by simpa using hi) z z' hz]

/-- **The gadget of a measurement in the basis `X` sees only the logical component of its input
in the basis `X`**: on the inputs passing the `r`-filter, `r + #F' ≤ 1`, a product along a
trajectory of the gadget sees only `H |l⟩⟨l| H`, for `l` the decoding of the outcomes of the seven
measurements of the data qubits. -/
theorem mx_in {F' : Finset ℕ} {rs : ℕ → (Fin 7 → F2) × R1} {Y : ℕ → Matrix V V ℂ}
    {os : ℕ → F2} (hY : ∀ t < 106, Y t ∈ mzSet (headSetX F') F' t (rs t) (rs (t + 1)) (os t))
    {r : ℕ} (hr : r + F'.card ≤ 1) :
    prodUpTo Y 106 * lift0 (phiF r) * lift0 (phiL (Clifford.hadamard (0 : Fin 1) *
        AdaptiveCM.projL (decodeBit fun j : Fin 7 => os j.val) *
        Clifford.hadamard (0 : Fin 1))) =
      prodUpTo Y 106 * lift0 (phiF r) := by
  have h7 := prodUpTo_headX (Y := Y) hr fun t ht => by
    have h := hY t (by omega)
    rw [mzSet, ite_eq_left ht] at h
    exact h.1
  rw [prodUpTo_add Y 7 99]
  simp only [Matrix.mul_assoc] at h7 ⊢
  rw [h7]

end MeasPath

section MeasZ

set_option synthInstance.maxSize 256

/-- **A measurement in the basis `Z` writing the slot of the measured qubit, in the memory of a
gadget**: its Kraus operators are `|o⟩⟨o|` on the qubit, it acts on that qubit alone, and it writes
the reported bit `o` in the slot of the qubit. -/
theorem wrap_meas {P : Type} (a : QOp (Fin 1 × MQ) (P × (Fin 1 × MQ → F2))) (q : Fin 1 × MQ)
    (ha : a = wrap (.meas q fun m o => Function.update m q o)) (h : InjOK u a)
    (s : P × (Fin 1 × MQ → F2)) (o : SSh.O (shOf a h)) :
    a.gate s (toO a h o) = place1 q (hZ (obit _ o)) ∧ a.supp = {q} ∧
      (a.upd s (toO a h o)).2 = Function.update s.2 q (obit _ o) := by
  subst ha
  exact ⟨rfl, rfl, rfl⟩

/-- **A Pauli controlled by the memory, in the memory of a gadget**: its Kraus operator is the
Pauli on the qubit, it acts on that qubit alone, and it keeps the memory. -/
theorem pauli_loc {P : Type} (a : QOp (Fin 1 × MQ) (P × (Fin 1 × MQ → F2))) (q : Fin 1 × MQ)
    (f : P × (Fin 1 × MQ → F2) → F2 × F2) (ha : a = .pauli q f) (h : InjOK u a)
    (s : P × (Fin 1 × MQ → F2)) (o : SSh.O (shOf a h)) :
    a.gate s (toO a h o) = place1 q (xzMat (f s).1 (f s).2) ∧ a.supp = {q} ∧
      a.upd s (toO a h o) = s := by
  subst ha
  exact ⟨rfl, rfl, rfl⟩

/-- A location of a verified preparation placed in the memory of a gadget keeps the data slots,
when it measures no data qubit. -/
theorem wrap_slotOp_upd_dq {P : Type} (a : QOp (Fin 3 × Fin 7) R1)
    (ha : ∀ x w, a = .meas x w ∨ a = .measX x w → x.1 ≠ 0) (s : P × (Fin 1 × MQ → F2))
    (o : (wrap (P := P) (slotOp (ιP (0 : Fin 1)) (vRd 0) a)).O) (j : Fin 7) :
    ((wrap (P := P) (slotOp (ιP (0 : Fin 1)) (vRd 0) a)).upd s o).2 ((0 : Fin 1), dq j) =
      s.2 ((0 : Fin 1), dq j) := by
  have hne : ∀ x : Fin 3 × Fin 7, x.1 ≠ 0 → ιP (0 : Fin 1) x ≠ ((0 : Fin 1), dq j) :=
    fun x hx e => hx (by
      simp only [ιP, dq, Prod.mk.injEq, Sum.inl.injEq, true_and] at e
      rw [e])
  cases a with
  | meas x w => exact Function.update_of_ne (Ne.symm (hne x (ha x w (Or.inl rfl)))) _ _
  | measX x w => exact Function.update_of_ne (Ne.symm (hne x (ha x w (Or.inr rfl)))) _ _
  | _ => rfl

/-- The verified preparation measures no data qubit. -/
theorem vOp_meas_ne (t : ℕ) (x : Fin 3 × Fin 7) (w : R1 → F2 → R1)
    (h : vOp t = .meas x w ∨ vOp t = .measX x w) : x.1 ≠ 0 := by
  obtain ⟨v, -, rfl, -⟩ := vOp_meas t h
  simp only [sV]
  split_ifs <;> decide

/-- The data slots of the memory of a gadget on one block. -/
def mdat (m : Fin 1 → MQ → F2) : Fin 7 → F2 :=
  fun j => m 0 (dq j)

/-- **A location of a verified preparation placed in the memory of a gadget on one block**, read
through the records of the verified preparation: it keeps the data slots. -/
theorem wrap_vprep_loc {P : Type} (a : QOp (Fin 1 × MQ) (P × (Fin 1 × MQ → F2))) (t : ℕ)
    (ha : a = wrap (slotOp (ιP (0 : Fin 1)) (vRd 0) (vOp t))) (h : InjOK u a)
    (s : P × (Fin 1 × MQ → F2)) (o : SSh.O (shOf a h)) :
    (∃ o' : (vOp t).O, a.gate s (toO a h o) = liftI (ιP (0 : Fin 1)) ((vOp t).gate (vRd 0 s.2) o')
      ∧ vRd (0 : Fin 1) (a.upd s (toO a h o)).2 = (vOp t).upd (vRd 0 s.2) o') ∧
      a.supp = (vOp t).supp.map ⟨ιP (0 : Fin 1), ιP_injective (0 : Fin 1)⟩ ∧
      ∀ j, (a.upd s (toO a h o)).2 ((0 : Fin 1), dq j) = s.2 ((0 : Fin 1), dq j) := by
  subst ha
  exact ⟨wrap_slotOp (ιP_injective 0) (vOp t) (vK_lens 0 t) s.1 s.2 _,
    wrap_slotOp_supp (vOp t), wrap_slotOp_upd_dq (vOp t) (vOp_meas_ne t) s _⟩

variable (p : (SSh.measZ : SSh u).P)

/-- **The measurements of the data qubits in the gadget of a measurement in the basis `Z`.** -/
theorem mz_head (x : Fin ((steaneKit u).ng SSh.measZ + 2)) (hx : x.val < 7)
    (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.measZ p).O x) :
    ((steaneKit u).gadC SSh.measZ p).gate x m o = liftI (ιP (0 : Fin 1))
        (place1 ((0 : Fin 3), fin7 x.val) (hZ (obit (gshS SSh.measZ x.val) o))) ∧
      ((steaneKit u).gadAt SSh.measZ p).blk x = {ιP (0 : Fin 1) ((0 : Fin 3), fin7 x.val)} ∧
      mdat (((steaneKit u).gadC SSh.measZ p).upd x m o) =
        Function.update (mdat m) (fin7 x.val) (obit (gshS SSh.measZ x.val) o) := by
  have ha : gq (SSh.measZ : SSh u) x.val = wrap (.meas ((0 : Fin 1), dq (fin7 x.val))
      fun m o => Function.update m ((0 : Fin 1), dq (fin7 x.val)) o) := by
    change measG false x.val = _
    rw [measG, ite_eq_left hx]
    rfl
  have h := wrap_meas _ _ ha (injOK_gq (SSh.measZ : SSh u) x.val) (p, unc m) o
  refine ⟨(gadC_gate _ p x m o).trans (h.1.trans
    (liftI_place1 (ιP_injective 0) ((0 : Fin 3), fin7 x.val) _).symm),
    (gadAt_blk _ p x).trans h.2.1, funext fun j => ?_⟩
  have e := congrFun ((unc_gadC_upd (SSh.measZ : SSh u) p x m o).trans h.2.2) ((0 : Fin 1), dq j)
  refine e.trans ?_
  by_cases hj : j = fin7 x.val
  · subst hj
    exact (Function.update_self _ _ _).trans
      (Function.update_self (fin7 x.val) (obit (gshS SSh.measZ x.val) o) (mdat m)).symm
  · have hne : ((0 : Fin 1), dq j) ≠ ((0 : Fin 1), dq (fin7 x.val)) :=
      fun e => hj (dq_injective (Prod.ext_iff.1 e).2)
    rw [Function.update_of_ne hj]
    exact Function.update_of_ne hne _ _

/-- **The logical `X` in the gadget of a measurement in the basis `Z`.** -/
theorem mz_pauli (x : Fin ((steaneKit u).ng SSh.measZ + 2)) (hx : 99 ≤ x.val)
    (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.measZ p).O x) :
    ((steaneKit u).gadC SSh.measZ p).gate x m o = liftI (ιP (0 : Fin 1))
        (place1 ((0 : Fin 3), fin7 x.val) (xzMat (decodeBit (mdat m)) 0)) ∧
      ((steaneKit u).gadAt SSh.measZ p).blk x = {ιP (0 : Fin 1) ((0 : Fin 3), fin7 x.val)} ∧
      ((steaneKit u).gadC SSh.measZ p).upd x m o = m := by
  have ha : gq (SSh.measZ : SSh u) x.val = .pauli ((0 : Fin 1), dq (fin7 x.val))
      fun r => (decodeBit fun j => r.2 ((0 : Fin 1), dq j), 0) := by
    change measG false x.val = _
    rw [measG, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  have h := pauli_loc _ _ _ ha (injOK_gq (SSh.measZ : SSh u) x.val) (p, unc m) o
  refine ⟨(gadC_gate _ p x m o).trans (h.1.trans
    (liftI_place1 (ιP_injective 0) ((0 : Fin 3), fin7 x.val) _).symm),
    (gadAt_blk _ p x).trans h.2.1, ?_⟩
  have e := (unc_gadC_upd (SSh.measZ : SSh u) p x m o).trans (congrArg Prod.snd h.2.2)
  funext c w
  rw [Fin.fin_one_eq_zero c]
  exact congrFun e ((0 : Fin 1), w)

/-- **The verified preparation in the gadget of a measurement in the basis `Z`.** -/
theorem mz_vprep (x : Fin ((steaneKit u).ng SSh.measZ + 2)) (t : ℕ) (ht : x.val = 7 + t)
    (h92 : t < 92) (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.measZ p).O x) :
    (∃ o' : (vOp t).O, ((steaneKit u).gadC SSh.measZ p).gate x m o =
        liftI (ιP (0 : Fin 1)) ((vOp t).gate (vrd m) o') ∧
      vrd (((steaneKit u).gadC SSh.measZ p).upd x m o) = (vOp t).upd (vrd m) o') ∧
      ((steaneKit u).gadAt SSh.measZ p).blk x =
        (vOp t).supp.map ⟨ιP (0 : Fin 1), ιP_injective (0 : Fin 1)⟩ ∧
      mdat (((steaneKit u).gadC SSh.measZ p).upd x m o) = mdat m := by
  have ha : gq (SSh.measZ : SSh u) x.val =
      wrap (slotOp (ιP (0 : Fin 1)) (vRd 0) (vOp t)) := by
    change measG false x.val = _
    rw [measG, ite_eq_right (by omega), ite_eq_left (by omega), ht, Nat.add_sub_cancel_left]
    rfl
  obtain ⟨⟨o', h1, h2⟩, h3, h4⟩ := wrap_vprep_loc _ t ha (injOK_gq (SSh.measZ : SSh u) x.val)
    (p, unc m) o
  have hu := unc_gadC_upd (SSh.measZ : SSh u) p x m o
  refine ⟨⟨o', (gadC_gate _ p x m o).trans h1, (congrArg (vRd (0 : Fin 1)) hu).trans h2⟩,
    (gadAt_blk _ p x).trans h3, funext fun j => (congrFun hu ((0 : Fin 1), dq j)).trans (h4 j)⟩

/-- The data slots and the records of the verified preparation of the memory of a gadget on one
block. -/
def mrd (m : Fin 1 → MQ → F2) : (Fin 7 → F2) × R1 :=
  (mdat m, vrd m)

/-- The data slots read off the memory of a gadget on one block. -/
theorem mrd_fst (m : Fin 1 → MQ → F2) : (mrd m).1 = mdat m :=
  rfl

/-- **A location of the gadget of a measurement in the basis `Z`**: its slices are allowed at its
place `t` in the gadget. -/
theorem sl_mz_mem {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measZ + 2))}
    (r : ((steaneKit u).gadC SSh.measZ p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measZ p).gate i m) k)
      (((steaneKit u).gadAt SSh.measZ p).blk i))
    (F' : Finset ℕ) (x : Fin ((steaneKit u).ng SSh.measZ + 2)) (t : ℕ) (ht : x.val = t)
    (hF : x ∈ F ↔ t ∈ F') (m : Fin 1 → MQ → F2) (k : r.I x)
    (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) :
    sl e e' (r.op x (((steaneKit u).gadC SSh.measZ p).gate x m) k) ∈ Submodule.span ℂ
      (mzSet (headSet F') F' t (mrd m) (mrd (((steaneKit u).gadC SSh.measZ p).upd x m
        (r.outc x (((steaneKit u).gadC SSh.measZ p).gate x m) k)))
        (obit (gshS SSh.measZ x.val)
          (r.outc x (((steaneKit u).gadC SSh.measZ p).gate x m) k))) := by
  subst ht
  set o := r.outc x (((steaneKit u).gadC SSh.measZ p).gate x m) k with ho
  have hsupp : ∀ (S : Finset (Fin 1 × MQ)) (q : Fin 3 × Fin 7),
      ((steaneKit u).gadAt SSh.measZ p).blk x = S → S = {ιP (0 : Fin 1) q} →
      ∃ K, sl e e' (r.op x (((steaneKit u).gadC SSh.measZ p).gate x m) k) = place1 q K := by
    rintro S q hS rfl
    refine ⟨_, CompiledEC.eq_place1_res ?_ 0⟩
    refine sl_isSupportedOn (fun v v' => ?_) e e'
    have h := hr x m k v v'
    rw [hS] at h
    rwa [Finset.map_singleton]
  by_cases h7 : x.val < 7
  · obtain ⟨hg, hb, hu⟩ := mz_head p x h7 m o
    rw [mzSet, ite_eq_left h7]
    have hmem : sl e e' (r.op x (((steaneKit u).gadC SSh.measZ p).gate x m) k) ∈
        Submodule.span ℂ (headSet F' x.val (obit (gshS SSh.measZ x.val) o)) := by
      by_cases hxF : x ∈ F
      · obtain ⟨K, hK⟩ := hsupp _ _ hb rfl
        exact Submodule.subset_span ⟨K, hK, fun h => absurd (hF.1 hxF) h⟩
      · obtain ⟨A, hA, -⟩ := r.ideal x hxF m
        have hk : r.op x (((steaneKit u).gadC SSh.measZ p).gate x m) k =
            ((steaneKit u).gadC SSh.measZ p).gate x m o ⊗ₖ A k := hA k
        rw [hk, hg]
        refine Submodule.span_mono ?_ (sl_liftI_kron e e' _ (A k))
        rintro _ rfl
        refine ⟨_, rfl, fun _ z z' hz => ?_⟩
        by_contra h
        exact hz (by simp [hZ, h])
    refine Submodule.span_mono ?_ hmem
    intro Y hY
    exact ⟨hY, hu⟩
  by_cases h99 : x.val < 99
  · obtain ⟨hg, hb, hu⟩ := mz_vprep p x (x.val - 7) (by omega) (by omega) m o
    rw [mzSet, ite_eq_right h7, ite_eq_left h99]
    have hmem := sl_op_mem_mLocSet r x (x.val - 7) (vFaults F') (by
        rw [hF, vFaults, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro h
          exact ⟨by omega, by rwa [show 7 + (x.val - 7) = x.val by omega]⟩
        · intro h
          rw [show 7 + (x.val - 7) = x.val by omega] at h
          exact h.2)
      (fun m' o' => (mz_vprep p x (x.val - 7) (by omega) (by omega) m' o').1)
      (fun _ m' k' v v' => by
        have h := hr x m' k' v v'
        rwa [(mz_vprep p x (x.val - 7) (by omega) (by omega) m'
          (r.outc x (((steaneKit u).gadC SSh.measZ p).gate x m') k')).2.1] at h) m k e e'
    refine Submodule.span_mono ?_ hmem
    intro Y hY
    exact ⟨hY, hu⟩
  · obtain ⟨hg, hb, hu⟩ := mz_pauli p x (by omega) m o
    rw [mzSet, ite_eq_right h7, ite_eq_right h99, hu]
    by_cases hxF : x ∈ F
    · obtain ⟨K, hK⟩ := hsupp _ _ hb rfl
      exact Submodule.subset_span ⟨⟨K, hK, fun h => absurd (hF.1 hxF) h⟩, rfl⟩
    · obtain ⟨A, hA, -⟩ := r.ideal x hxF m
      have hk : r.op x (((steaneKit u).gadC SSh.measZ p).gate x m) k =
          ((steaneKit u).gadC SSh.measZ p).gate x m o ⊗ₖ A k := hA k
      rw [hk, hg]
      refine Submodule.span_mono ?_ (sl_liftI_kron e e' _ (A k))
      rintro _ rfl
      exact ⟨⟨_, rfl, fun _ => rfl⟩, rfl⟩

/-- **The slices of the operator of a path through the gadget of a measurement in the basis
`Z`** are combinations of products along trajectories of the gadget. -/
theorem sl_mz_pOp {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measZ + 2))}
    (r : ((steaneKit u).gadC SSh.measZ p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measZ p).gate i m) k)
      (((steaneKit u).gadAt SSh.measZ p).blk i))
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.measZ + 2)))
    (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) :
    sl e e' (r.pOp (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth) ∈
      Submodule.span ℂ (pathSetO (mzSet (headSet (F.image Fin.val)) (F.image Fin.val)) 106 (mrd s)
        (mrd (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth))
        (obs (fun x o => obit (gshS SSh.measZ x.val) o) 0
          (List.finRange ((steaneKit u).ng SSh.measZ + 2))
          (r.pOut (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth))) :=
  sl_pOp_mem r sl sl_mul sl_one_mem mrd (fun x o => obit (gshS SSh.measZ x.val) o) 0
    (List.finRange ((steaneKit u).ng SSh.measZ + 2))
    (mzSet (headSet (F.image Fin.val)) (F.image Fin.val))
    (fun i hi m k e e' => sl_mz_mem p r hr _ _ i (by simp) (by
      simp only [List.getElem_finRange, Finset.mem_image]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by subst h; exact ha⟩) m k e e')
    s pth e e'

/-- **The input of the gadget of a measurement in the basis `Z`**: on the inputs passing the
`ρ₀`-filter, `ρ₀ + #F ≤ 1`, the operator of a path sees only their logical component, the
decoding of the data slots after the path. -/
theorem mz_in_N {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measZ + 2))}
    (r : ((steaneKit u).gadC SSh.measZ p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measZ p).gate i m) k)
      (((steaneKit u).gadAt SSh.measZ p).blk i)) (ρ₀ : ℕ) (hρ : ρ₀ + F.card ≤ 1)
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.measZ + 2)))
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ)
    (hN : N = r.pOp (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth) :
    N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF ρ₀)) ⊗ₖ (1 : Matrix R R ℂ)) *
        (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL (decodeBit (mdat
          (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth)))))) ⊗ₖ
          (1 : Matrix R R ℂ)) =
      N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF ρ₀)) ⊗ₖ (1 : Matrix R R ℂ)) := by
  refine sl_ext fun e e' => ?_
  rw [sl_mul_liftI, sl_mul_liftI]
  have h := hN ▸ sl_mz_pOp p r hr s pth e e'
  have hc : ρ₀ + (F.image Fin.val).card ≤ 1 := by
    have := Finset.card_image_le (s := F) (f := Fin.val)
    omega
  have h0 := mem_of_span_of_linear (T := ⊥) (fun M : Matrix V V ℂ =>
      M * lift0 (phiF ρ₀) * lift0 (phiL (AdaptiveCM.projL (decodeBit (mdat
        (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth))))) -
        M * lift0 (phiF ρ₀))
    (fun a b => by simp only [Matrix.add_mul]; abel)
    (fun c a => by simp only [Matrix.smul_mul, smul_sub]) h (fun M hM => ?_)
  · rw [Submodule.mem_bot, sub_eq_zero] at h0
    exact h0
  · obtain ⟨rs, Y, -, hN', hY, rfl⟩ := hM
    have hd : mdat (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth) =
        (rs 106).1 := ((congrArg Prod.fst hN').trans (mrd_fst _)).symm
    rw [Submodule.mem_bot, sub_eq_zero, hd, mz_traj hY 106 (by omega) le_rfl]
    exact mz_in hY hc

/-- **The output of the gadget of a measurement in the basis `Z`** decodes to the decoded data
slots after the path, with syndromes passing the `s₁`-filter for `#F ≤ s₁ ≤ 1`. -/
theorem mz_fix_N {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measZ + 2))}
    (r : ((steaneKit u).gadC SSh.measZ p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measZ p).gate i m) k)
      (((steaneKit u).gadAt SSh.measZ p).blk i))
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.measZ + 2)))
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ)
    (hN : N = r.pOp (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth) (s₁ : ℕ)
    (h1 : F.card ≤ s₁) (h2 : s₁ ≤ 1) :
    (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL (decodeBit (mdat
        (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth)))))) ⊗ₖ
        (1 : Matrix R R ℂ)) * N = N ∧
      (liftI (ιP (0 : Fin 1)) (lift0 (phiF s₁)) ⊗ₖ (1 : Matrix R R ℂ)) * N = N := by
  have hc : (F.image Fin.val).card ≤ s₁ := Finset.card_image_le.trans h1
  have hcol : ∀ e e' b c b' c', vsl b c b' c' (sl e e' N) ∈
      colSub (Steane713.code.errorSpace s₁ ⊓ decSet (decodeBit (mdat
        (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth)))) :=
    fun e e' b c b' c' => mem_of_span_of_linear (vsl b c b' c') (vsl_add b c b' c')
      (vsl_smul b c b' c') (hN ▸ sl_mz_pOp p r hr s pth e e') fun M hM => by
        obtain ⟨rs, Y, -, hN', hY, rfl⟩ := hM
        have hd : mdat (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth) =
            (rs 106).1 := ((congrArg Prod.fst hN').trans (mrd_fst _)).symm
        rw [hd, mz_traj hY 106 (by omega) le_rfl]
        exact mz_out (hd := headSet (F.image Fin.val)) (fun _ _ _ ⟨K, hK, _⟩ => ⟨K, hK⟩) hY hc h2
          b c b' c'
  exact ⟨lift0_kron_mul_eq (fun v hv => (phiL_phiF_mulVec_of_mem hv).1) hcol,
    lift0_kron_mul_eq (fun v hv => (phiL_phiF_mulVec_of_mem hv).2) hcol⟩

/-- The projector `|a⟩⟨a|` of one qubit as a rank-one operator. -/
theorem of_eq_hZ (a : F2) :
    (Matrix.of fun x y : F2 => if x = a ∧ y = a then (1 : ℂ) else 0) = hZ a := by
  ext x y
  simp only [hZ, of_apply]
  by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy]

end MeasZ

/-- **The gadget of a measurement in the basis `Z` is fault tolerant** (Gottesman,
Definitions 10.14, 10.15, Section 13.3). -/
theorem steane_measZ (p : (alphabet u).P (SSh.measZ : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.measZ : SSh u) p := by
  refine gadFTAt_of_kraus _ _ _ fun {R} _ _ {F} r hr s ρ hρ => ?_
  obtain ⟨ρ, rfl⟩ : ∃ ρ' : Fin 1 → ℕ, ρ' = ρ := ⟨ρ, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Fin 1 → MQ → F2, s' = s := ⟨s, rfl⟩
  have hρ' : ρ 0 + F.card ≤ 1 := by
    rw [← Fin.sum_univ_one ρ]
    exact hρ
  have key := fun pth => kraus_of_raw (u := u)
    (r.pOp (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth) ρ (∑ c, ρ c + F.card)
    (decodeBit (mdat (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth)))
    (decodeBit (mdat (r.pNxt (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s pth)))
    (mz_fix_N p r hr s pth _ rfl F.card le_rfl (by omega)).1
    (mz_fix_N p r hr s pth _ rfl _ (by omega) (by rw [Fin.sum_univ_one]; omega)).2
    (mz_in_N p r hr (ρ 0) hρ' s pth _ rfl)
  refine ⟨fun o => decodeBit (mdat (((steaneKit u).gadC SSh.measZ p).runMem
      (List.finRange ((steaneKit u).ng SSh.measZ + 2)) s o)),
    fun pth => Classical.choose (key pth), ?_, ?_, ?_⟩
  · intro pth
    have h := (Classical.choose_spec (key pth)).1
    refine h.trans ((congrArg (fun M => place1 (0 : Fin 1) M ⊗ₖ Classical.choose (key pth))
      (of_eq_hZ _)).trans ?_)
    change _ = place1 (0 : Fin 1) (hZ _) ⊗ₖ _
    rfl
  · intro pth
    exact (Classical.choose_spec (key pth)).2
  · intro o
    rfl

section MeasX

set_option synthInstance.maxSize 256

/-- **A measurement in the basis `X` writing the slot of the measured qubit, in the memory of a
gadget**: its Kraus operators are `|o⟩⟨o| H` on the qubit, it acts on that qubit alone, and it
writes the reported bit `o` in the slot of the qubit. -/
theorem wrap_measX {P : Type} (a : QOp (Fin 1 × MQ) (P × (Fin 1 × MQ → F2))) (q : Fin 1 × MQ)
    (ha : a = wrap (.measX q fun m o => Function.update m q o)) (h : InjOK u a)
    (s : P × (Fin 1 × MQ → F2)) (o : SSh.O (shOf a h)) :
    a.gate s (toO a h o) = place1 q (hX (obit _ o)) ∧ a.supp = {q} ∧
      (a.upd s (toO a h o)).2 = Function.update s.2 q (obit _ o) := by
  subst ha
  exact ⟨rfl, rfl, rfl⟩

/-- **A gadget on one block reading its input in the basis `X`, from raw identities**: if a raw
operator outputs the logical `|l⟩` with syndromes passing the `s₁`-filter and, on inputs passing
the `ρ`-filter, sees only their logical component `H |l⟩⟨l| H`, its decoded form on inputs passing
the filter is `|l⟩⟨l| H` times an operator on the syndromes, with outputs passing the
`s₁`-filter. -/
theorem kraus_of_rawX {R : Type} [Fintype R] [DecidableEq R]
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ) (ρ : Fin 1 → ℕ) (s1 : ℕ)
    (l : F2)
    (hout : (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL l))) ⊗ₖ
      (1 : Matrix R R ℂ)) * N = N)
    (hfo : (liftI (ιP (0 : Fin 1)) (lift0 (phiF s1)) ⊗ₖ (1 : Matrix R R ℂ)) * N = N)
    (hin : N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ)) *
        (liftI (ιP (0 : Fin 1)) (lift0 (phiL (Clifford.hadamard (0 : Fin 1) *
          AdaptiveCM.projL l * Clifford.hadamard (0 : Fin 1)))) ⊗ₖ (1 : Matrix R R ℂ)) =
      N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ))) :
    ∃ X, (steaneKit u).gdec (a := 1) N * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
        (steaneCode.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))) = place1 (0 : Fin 1) (hX l) ⊗ₖ X ∧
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
  have dG : ∀ L : Matrix F2 F2 ℂ, place1 (0 : Fin 1) L ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ) =
      (steaneKit u).gdec (a := 1) (liftI (ιP (0 : Fin 1))
        (lift0 (phiL (L.submatrix eF.symm eF.symm))) ⊗ₖ (1 : Matrix R R ℂ)) := fun L => by
    rw [gdec_raw (gd1_log L), kron_one_one_assoc]
  have hpk : ∀ M M' : Matrix F2 F2 ℂ, (place1 (0 : Fin 1) M ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) *
      (place1 (0 : Fin 1) M' ⊗ₖ
        (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
          MemTower.QSpec.WSM) × R) ℂ)) =
      place1 (0 : Fin 1) (M * M') ⊗ₖ
        (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
          MemTower.QSpec.WSM) × R) ℂ) :=
    fun M M' => by rw [← mul_kronecker_mul, place1_mul, Matrix.mul_one]
  have hY : (steaneKit u).gdec (a := 1) N * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
      (steaneCode.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))) = (steaneKit u).gdec (a := 1)
        (N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ))) := by
    rw [dF, ← Kit.gdec_mul]
  rw [hY]
  set Y := (steaneKit u).gdec (a := 1)
    (N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF (ρ 0))) ⊗ₖ (1 : Matrix R R ℂ))) with hYdef
  have h1 : (place1 (0 : Fin 1) (hZ l) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) * Y = Y := by
    rw [hYdef, dG (hZ l), hZ_submatrix_eF, ← Kit.gdec_mul, ← Matrix.mul_assoc, hout]
  have h2 : Y * (place1 (0 : Fin 1) (hadM * hZ l * hadM) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) = Y := by
    rw [hYdef, dG (hadM * hZ l * hadM), MemTower.QSpec.hadZhad_submatrix_eF, ← Kit.gdec_mul, hin]
  set Y' := Y * (place1 (0 : Fin 1) hadM ⊗ₖ
    (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
      MemTower.QSpec.WSM) × R) ℂ)) with hY'
  have h1' : (place1 (0 : Fin 1) (hZ l) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) * Y' =
      Y' := by
    rw [hY', ← Matrix.mul_assoc, h1]
  have h2' : Y' * (place1 (0 : Fin 1) (hZ l) ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) = Y' := by
    have e : hadM * hZ l = hadM * hZ l * hadM * hadM := by
      rw [Matrix.mul_assoc (hadM * hZ l), hadM_mul_self, Matrix.mul_one]
    rw [hY', Matrix.mul_assoc, hpk, e, ← hpk, ← Matrix.mul_assoc, h2]
  have hYY : Y = Y' * (place1 (0 : Fin 1) hadM ⊗ₖ
      (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
        MemTower.QSpec.WSM) × R) ℂ)) := by
    rw [hY', Matrix.mul_assoc, hpk, hadM_mul_self, place1_one, one_kronecker_one,
      Matrix.mul_one]
  refine ⟨Matrix.of fun s t => Y' (fun _ => l, s) (fun _ => l, t), ?_, ?_⟩
  · calc Y = Y' * (place1 (0 : Fin 1) hadM ⊗ₖ
          (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
            MemTower.QSpec.WSM) × R) ℂ)) := hYY
      _ = (place1 (0 : Fin 1) (hZ l) ⊗ₖ
            (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
              MemTower.QSpec.WSM) × R) ℂ)) *
          Y' * (place1 (0 : Fin 1) (hZ l) ⊗ₖ
            (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
              MemTower.QSpec.WSM) × R) ℂ)) *
          (place1 (0 : Fin 1) hadM ⊗ₖ
            (1 : Matrix ((Fin 1 → (κS → F2) × MemTower.QSpec.WSM) × R) ((Fin 1 → (κS → F2) ×
              MemTower.QSpec.WSM) × R) ℂ)) := by
        rw [Matrix.mul_assoc _ Y', h2', h1']
      _ = _ := by
        rw [place1_hZ_mul_mul, ← mul_kronecker_mul, place1_mul, Matrix.mul_one, of_eq_hZ,
          SteaneCh.hX_eq]
  · rw [dF (fun _ => s1), hYdef, ← Kit.gdec_mul, ← Matrix.mul_assoc, hfo]

variable (p : (SSh.measX : SSh u).P)

/-- **The measurements of the data qubits in the gadget of a measurement in the basis `X`.** -/
theorem mx_head (x : Fin ((steaneKit u).ng SSh.measX + 2)) (hx : x.val < 7)
    (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.measX p).O x) :
    ((steaneKit u).gadC SSh.measX p).gate x m o = liftI (ιP (0 : Fin 1))
        (place1 ((0 : Fin 3), fin7 x.val) (hX (obit (gshS SSh.measX x.val) o))) ∧
      ((steaneKit u).gadAt SSh.measX p).blk x = {ιP (0 : Fin 1) ((0 : Fin 3), fin7 x.val)} ∧
      mdat (((steaneKit u).gadC SSh.measX p).upd x m o) =
        Function.update (mdat m) (fin7 x.val) (obit (gshS SSh.measX x.val) o) := by
  have ha : gq (SSh.measX : SSh u) x.val = wrap (.measX ((0 : Fin 1), dq (fin7 x.val))
      fun m o => Function.update m ((0 : Fin 1), dq (fin7 x.val)) o) := by
    change measG true x.val = _
    rw [measG, ite_eq_left hx]
    rfl
  have h := wrap_measX _ _ ha (injOK_gq (SSh.measX : SSh u) x.val) (p, unc m) o
  refine ⟨(gadC_gate _ p x m o).trans (h.1.trans
    (liftI_place1 (ιP_injective 0) ((0 : Fin 3), fin7 x.val) _).symm),
    (gadAt_blk _ p x).trans h.2.1, funext fun j => ?_⟩
  have e := congrFun ((unc_gadC_upd (SSh.measX : SSh u) p x m o).trans h.2.2) ((0 : Fin 1), dq j)
  refine e.trans ?_
  by_cases hj : j = fin7 x.val
  · subst hj
    exact (Function.update_self _ _ _).trans
      (Function.update_self (fin7 x.val) (obit (gshS SSh.measX x.val) o) (mdat m)).symm
  · have hne : ((0 : Fin 1), dq j) ≠ ((0 : Fin 1), dq (fin7 x.val)) :=
      fun e => hj (dq_injective (Prod.ext_iff.1 e).2)
    rw [Function.update_of_ne hj]
    exact Function.update_of_ne hne _ _

/-- **The logical `X` in the gadget of a measurement in the basis `X`.** -/
theorem mx_pauli (x : Fin ((steaneKit u).ng SSh.measX + 2)) (hx : 99 ≤ x.val)
    (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.measX p).O x) :
    ((steaneKit u).gadC SSh.measX p).gate x m o = liftI (ιP (0 : Fin 1))
        (place1 ((0 : Fin 3), fin7 x.val) (xzMat (decodeBit (mdat m)) 0)) ∧
      ((steaneKit u).gadAt SSh.measX p).blk x = {ιP (0 : Fin 1) ((0 : Fin 3), fin7 x.val)} ∧
      ((steaneKit u).gadC SSh.measX p).upd x m o = m := by
  have ha : gq (SSh.measX : SSh u) x.val = .pauli ((0 : Fin 1), dq (fin7 x.val))
      fun r => (decodeBit fun j => r.2 ((0 : Fin 1), dq j), 0) := by
    change measG true x.val = _
    rw [measG, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  have h := pauli_loc _ _ _ ha (injOK_gq (SSh.measX : SSh u) x.val) (p, unc m) o
  refine ⟨(gadC_gate _ p x m o).trans (h.1.trans
    (liftI_place1 (ιP_injective 0) ((0 : Fin 3), fin7 x.val) _).symm),
    (gadAt_blk _ p x).trans h.2.1, ?_⟩
  have e := (unc_gadC_upd (SSh.measX : SSh u) p x m o).trans (congrArg Prod.snd h.2.2)
  funext c w
  rw [Fin.fin_one_eq_zero c]
  exact congrFun e ((0 : Fin 1), w)

/-- **The verified preparation in the gadget of a measurement in the basis `X`.** -/
theorem mx_vprep (x : Fin ((steaneKit u).ng SSh.measX + 2)) (t : ℕ) (ht : x.val = 7 + t)
    (h92 : t < 92) (m : Fin 1 → MQ → F2) (o : ((steaneKit u).gadC SSh.measX p).O x) :
    (∃ o' : (vOp t).O, ((steaneKit u).gadC SSh.measX p).gate x m o =
        liftI (ιP (0 : Fin 1)) ((vOp t).gate (vrd m) o') ∧
      vrd (((steaneKit u).gadC SSh.measX p).upd x m o) = (vOp t).upd (vrd m) o') ∧
      ((steaneKit u).gadAt SSh.measX p).blk x =
        (vOp t).supp.map ⟨ιP (0 : Fin 1), ιP_injective (0 : Fin 1)⟩ ∧
      mdat (((steaneKit u).gadC SSh.measX p).upd x m o) = mdat m := by
  have ha : gq (SSh.measX : SSh u) x.val =
      wrap (slotOp (ιP (0 : Fin 1)) (vRd 0) (vOp t)) := by
    change measG true x.val = _
    rw [measG, ite_eq_right (by omega), ite_eq_left (by omega), ht, Nat.add_sub_cancel_left]
    rfl
  obtain ⟨⟨o', h1, h2⟩, h3, h4⟩ := wrap_vprep_loc _ t ha (injOK_gq (SSh.measX : SSh u) x.val)
    (p, unc m) o
  have hu := unc_gadC_upd (SSh.measX : SSh u) p x m o
  refine ⟨⟨o', (gadC_gate _ p x m o).trans h1, (congrArg (vRd (0 : Fin 1)) hu).trans h2⟩,
    (gadAt_blk _ p x).trans h3, funext fun j => (congrFun hu ((0 : Fin 1), dq j)).trans (h4 j)⟩

/-- **A location of the gadget of a measurement in the basis `X`**: its slices are allowed at its
place `t` in the gadget. -/
theorem sl_mx_mem {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measX + 2))}
    (r : ((steaneKit u).gadC SSh.measX p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measX p).gate i m) k)
      (((steaneKit u).gadAt SSh.measX p).blk i))
    (F' : Finset ℕ) (x : Fin ((steaneKit u).ng SSh.measX + 2)) (t : ℕ) (ht : x.val = t)
    (hF : x ∈ F ↔ t ∈ F') (m : Fin 1 → MQ → F2) (k : r.I x)
    (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) :
    sl e e' (r.op x (((steaneKit u).gadC SSh.measX p).gate x m) k) ∈ Submodule.span ℂ
      (mzSet (headSetX F') F' t (mrd m) (mrd (((steaneKit u).gadC SSh.measX p).upd x m
        (r.outc x (((steaneKit u).gadC SSh.measX p).gate x m) k)))
        (obit (gshS SSh.measX x.val)
          (r.outc x (((steaneKit u).gadC SSh.measX p).gate x m) k))) := by
  subst ht
  set o := r.outc x (((steaneKit u).gadC SSh.measX p).gate x m) k with ho
  have hsupp : ∀ (S : Finset (Fin 1 × MQ)) (q : Fin 3 × Fin 7),
      ((steaneKit u).gadAt SSh.measX p).blk x = S → S = {ιP (0 : Fin 1) q} →
      ∃ K, sl e e' (r.op x (((steaneKit u).gadC SSh.measX p).gate x m) k) = place1 q K := by
    rintro S q hS rfl
    refine ⟨_, CompiledEC.eq_place1_res ?_ 0⟩
    refine sl_isSupportedOn (fun v v' => ?_) e e'
    have h := hr x m k v v'
    rw [hS] at h
    rwa [Finset.map_singleton]
  by_cases h7 : x.val < 7
  · obtain ⟨hg, hb, hu⟩ := mx_head p x h7 m o
    rw [mzSet, ite_eq_left h7]
    have hmem : sl e e' (r.op x (((steaneKit u).gadC SSh.measX p).gate x m) k) ∈
        Submodule.span ℂ (headSetX F' x.val (obit (gshS SSh.measX x.val) o)) := by
      by_cases hxF : x ∈ F
      · obtain ⟨K, hK⟩ := hsupp _ _ hb rfl
        exact Submodule.subset_span ⟨K, hK, fun h => absurd (hF.1 hxF) h⟩
      · obtain ⟨A, hA, -⟩ := r.ideal x hxF m
        have hk : r.op x (((steaneKit u).gadC SSh.measX p).gate x m) k =
            ((steaneKit u).gadC SSh.measX p).gate x m o ⊗ₖ A k := hA k
        rw [hk, hg]
        refine Submodule.span_mono ?_ (sl_liftI_kron e e' _ (A k))
        rintro _ rfl
        refine ⟨_, rfl, fun _ z z' hz => ?_⟩
        rw [SteaneCh.hX_eq, Matrix.mul_assoc, hadM_mul_self, Matrix.mul_one] at hz
        by_contra h
        exact hz (by simp [hZ, h])
    refine Submodule.span_mono ?_ hmem
    intro Y hY
    exact ⟨hY, hu⟩
  by_cases h99 : x.val < 99
  · obtain ⟨hg, hb, hu⟩ := mx_vprep p x (x.val - 7) (by omega) (by omega) m o
    rw [mzSet, ite_eq_right h7, ite_eq_left h99]
    have hmem := sl_op_mem_mLocSet r x (x.val - 7) (vFaults F') (by
        rw [hF, vFaults, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro h
          exact ⟨by omega, by rwa [show 7 + (x.val - 7) = x.val by omega]⟩
        · intro h
          rw [show 7 + (x.val - 7) = x.val by omega] at h
          exact h.2)
      (fun m' o' => (mx_vprep p x (x.val - 7) (by omega) (by omega) m' o').1)
      (fun _ m' k' v v' => by
        have h := hr x m' k' v v'
        rwa [(mx_vprep p x (x.val - 7) (by omega) (by omega) m'
          (r.outc x (((steaneKit u).gadC SSh.measX p).gate x m') k')).2.1] at h) m k e e'
    refine Submodule.span_mono ?_ hmem
    intro Y hY
    exact ⟨hY, hu⟩
  · obtain ⟨hg, hb, hu⟩ := mx_pauli p x (by omega) m o
    rw [mzSet, ite_eq_right h7, ite_eq_right h99, hu]
    by_cases hxF : x ∈ F
    · obtain ⟨K, hK⟩ := hsupp _ _ hb rfl
      exact Submodule.subset_span ⟨⟨K, hK, fun h => absurd (hF.1 hxF) h⟩, rfl⟩
    · obtain ⟨A, hA, -⟩ := r.ideal x hxF m
      have hk : r.op x (((steaneKit u).gadC SSh.measX p).gate x m) k =
          ((steaneKit u).gadC SSh.measX p).gate x m o ⊗ₖ A k := hA k
      rw [hk, hg]
      refine Submodule.span_mono ?_ (sl_liftI_kron e e' _ (A k))
      rintro _ rfl
      exact ⟨⟨_, rfl, fun _ => rfl⟩, rfl⟩

/-- **The slices of the operator of a path through the gadget of a measurement in the basis
`Z`** are combinations of products along trajectories of the gadget. -/
theorem sl_mx_pOp {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measX + 2))}
    (r : ((steaneKit u).gadC SSh.measX p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measX p).gate i m) k)
      (((steaneKit u).gadAt SSh.measX p).blk i))
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.measX + 2)))
    (e e' : (Compl (ιP (0 : Fin 1)) → F2) × R) :
    sl e e' (r.pOp (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth) ∈
      Submodule.span ℂ (pathSetO (mzSet (headSetX (F.image Fin.val)) (F.image Fin.val)) 106 (mrd s)
        (mrd (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth))
        (obs (fun x o => obit (gshS SSh.measX x.val) o) 0
          (List.finRange ((steaneKit u).ng SSh.measX + 2))
          (r.pOut (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth))) :=
  sl_pOp_mem r sl sl_mul sl_one_mem mrd (fun x o => obit (gshS SSh.measX x.val) o) 0
    (List.finRange ((steaneKit u).ng SSh.measX + 2))
    (mzSet (headSetX (F.image Fin.val)) (F.image Fin.val))
    (fun i hi m k e e' => sl_mx_mem p r hr _ _ i (by simp) (by
      simp only [List.getElem_finRange, Finset.mem_image]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by subst h; exact ha⟩) m k e e')
    s pth e e'

/-- **The input of the gadget of a measurement in the basis `X`**: on the inputs passing the
`ρ₀`-filter, `ρ₀ + #F ≤ 1`, the operator of a path sees only their logical component
`H |l⟩⟨l| H`, for `l` the decoding of the data slots after the path. -/
theorem mx_in_N {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measX + 2))}
    (r : ((steaneKit u).gadC SSh.measX p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measX p).gate i m) k)
      (((steaneKit u).gadAt SSh.measX p).blk i)) (ρ₀ : ℕ) (hρ : ρ₀ + F.card ≤ 1)
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.measX + 2)))
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ)
    (hN : N = r.pOp (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth) :
    N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF ρ₀)) ⊗ₖ (1 : Matrix R R ℂ)) *
        (liftI (ιP (0 : Fin 1)) (lift0 (phiL (Clifford.hadamard (0 : Fin 1) *
          AdaptiveCM.projL (decodeBit (mdat
            (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth))) *
          Clifford.hadamard (0 : Fin 1)))) ⊗ₖ (1 : Matrix R R ℂ)) =
      N * (liftI (ιP (0 : Fin 1)) (lift0 (phiF ρ₀)) ⊗ₖ (1 : Matrix R R ℂ)) := by
  refine sl_ext fun e e' => ?_
  rw [sl_mul_liftI, sl_mul_liftI]
  have h := hN ▸ sl_mx_pOp p r hr s pth e e'
  have hc : ρ₀ + (F.image Fin.val).card ≤ 1 := by
    have := Finset.card_image_le (s := F) (f := Fin.val)
    omega
  have h0 := mem_of_span_of_linear (T := ⊥) (fun M : Matrix V V ℂ =>
      M * lift0 (phiF ρ₀) * lift0 (phiL (Clifford.hadamard (0 : Fin 1) *
        AdaptiveCM.projL (decodeBit (mdat
          (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth))) *
        Clifford.hadamard (0 : Fin 1))) -
        M * lift0 (phiF ρ₀))
    (fun a b => by simp only [Matrix.add_mul]; abel)
    (fun c a => by simp only [Matrix.smul_mul, smul_sub]) h (fun M hM => ?_)
  · rw [Submodule.mem_bot, sub_eq_zero] at h0
    exact h0
  · obtain ⟨rs, Y, -, hN', hY, rfl⟩ := hM
    have hd : mdat (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth) =
        (rs 106).1 := ((congrArg Prod.fst hN').trans (mrd_fst _)).symm
    rw [Submodule.mem_bot, sub_eq_zero, hd, mz_traj hY 106 (by omega) le_rfl]
    exact mx_in hY hc

/-- **The output of the gadget of a measurement in the basis `X`** decodes to the decoded data
slots after the path, with syndromes passing the `s₁`-filter for `#F ≤ s₁ ≤ 1`. -/
theorem mx_fix_N {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ng SSh.measX + 2))}
    (r : ((steaneKit u).gadC SSh.measX p).ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i (((steaneKit u).gadC SSh.measX p).gate i m) k)
      (((steaneKit u).gadAt SSh.measX p).blk i))
    (s : Fin 1 → MQ → F2) (pth : r.PIdx (List.finRange ((steaneKit u).ng SSh.measX + 2)))
    (N : Matrix ((Fin 1 × MQ → F2) × R) ((Fin 1 × MQ → F2) × R) ℂ)
    (hN : N = r.pOp (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth) (s₁ : ℕ)
    (h1 : F.card ≤ s₁) (h2 : s₁ ≤ 1) :
    (liftI (ιP (0 : Fin 1)) (lift0 (phiL (AdaptiveCM.projL (decodeBit (mdat
        (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth)))))) ⊗ₖ
        (1 : Matrix R R ℂ)) * N = N ∧
      (liftI (ιP (0 : Fin 1)) (lift0 (phiF s₁)) ⊗ₖ (1 : Matrix R R ℂ)) * N = N := by
  have hc : (F.image Fin.val).card ≤ s₁ := Finset.card_image_le.trans h1
  have hcol : ∀ e e' b c b' c', vsl b c b' c' (sl e e' N) ∈
      colSub (Steane713.code.errorSpace s₁ ⊓ decSet (decodeBit (mdat
        (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth)))) :=
    fun e e' b c b' c' => mem_of_span_of_linear (vsl b c b' c') (vsl_add b c b' c')
      (vsl_smul b c b' c') (hN ▸ sl_mx_pOp p r hr s pth e e') fun M hM => by
        obtain ⟨rs, Y, -, hN', hY, rfl⟩ := hM
        have hd : mdat (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth) =
            (rs 106).1 := ((congrArg Prod.fst hN').trans (mrd_fst _)).symm
        rw [hd, mz_traj hY 106 (by omega) le_rfl]
        exact mz_out (hd := headSetX (F.image Fin.val)) (fun _ _ _ ⟨K, hK, _⟩ => ⟨K, hK⟩) hY hc h2
          b c b' c'
  exact ⟨lift0_kron_mul_eq (fun v hv => (phiL_phiF_mulVec_of_mem hv).1) hcol,
    lift0_kron_mul_eq (fun v hv => (phiL_phiF_mulVec_of_mem hv).2) hcol⟩

end MeasX

/-- **The gadget of a measurement in the basis `X` is fault tolerant.** -/
theorem steane_measX (p : (alphabet u).P (SSh.measX : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.measX : SSh u) p := by
  refine gadFTAt_of_kraus _ _ _ fun {R} _ _ {F} r hr s ρ hρ => ?_
  obtain ⟨ρ, rfl⟩ : ∃ ρ' : Fin 1 → ℕ, ρ' = ρ := ⟨ρ, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Fin 1 → MQ → F2, s' = s := ⟨s, rfl⟩
  have hρ' : ρ 0 + F.card ≤ 1 := by
    rw [← Fin.sum_univ_one ρ]
    exact hρ
  have key := fun pth => kraus_of_rawX (u := u)
    (r.pOp (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth) ρ (∑ c, ρ c + F.card)
    (decodeBit (mdat (r.pNxt (List.finRange ((steaneKit u).ng SSh.measX + 2)) s pth)))
    (mx_fix_N p r hr s pth _ rfl F.card le_rfl (by omega)).1
    (mx_fix_N p r hr s pth _ rfl _ (by omega) (by rw [Fin.sum_univ_one]; omega)).2
    (mx_in_N p r hr (ρ 0) hρ' s pth _ rfl)
  refine ⟨fun o => decodeBit (mdat (((steaneKit u).gadC SSh.measX p).runMem
      (List.finRange ((steaneKit u).ng SSh.measX + 2)) s o)),
    fun pth => Classical.choose (key pth), ?_, ?_, ?_⟩
  · intro pth
    refine (Classical.choose_spec (key pth)).1.trans ?_
    change _ = place1 (0 : Fin 1) (hX _) ⊗ₖ _
    rfl
  · intro pth
    exact (Classical.choose_spec (key pth)).2
  · intro o
    rfl

end SteaneKit

end HilbertMB
