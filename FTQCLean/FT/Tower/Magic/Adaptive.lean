/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.InputLaw
import FTQCLean.FT.Tower.Tableau.Cov
import FTQCLean.FT.Tower.Noiseless.EncNorm
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.FT.Tower.Magic.CTCirc

/-!
# Adaptive stabilizer circuits with magic inputs

Magic-state injection needs one classically controlled gate: after a magic state `|T⟩` is
consumed by a controlled-NOT and a measurement of `Z`, the gate `S` is applied if and only if the
outcome is `1` (Gottesman, Section 13.2, the circuit for `T` by injection; Section 13.3 for the
corrections in distillation). This file sets up such circuits in the types of the tower.

An *adaptive circuit* (`ACirc`) is a family of stabilizer circuits indexed by a *control* `u`:
every circuit of the family has the same locations, in the same time order, with the same kind of
operation at each location; only the qubits an operation acts on depend on the control
("apply `S` to the data qubit, or to a dummy qubit"). The control is a function `ctl` of the
measurement record. Classical control and addressing are noiseless. The qubits of `magic` start
in `|T⟩` (`Magic.magicInput`), the others in `|0⟩`.

The probability of the observed record `s` is that of the circuit of the control `ctl s`
observing `s`: `(A.at (ctl s)).frag.recLawFrom ρ (s + flip)`, the shifted ideal law of
`Circ.outFrom_eq`. This is the genuine probability when the control is *causal*, i.e. the qubits
of a location depend only on the outcomes recorded before it; for an arbitrary control function
these numbers need not sum to `1`. Causality is with respect to a time order that may differ from
the order of the locations, provided operations sharing a qubit keep their relative order
(`ACirc.CausalOrder`): in the tower, the decodings of the magic qubits come last in the order of
the locations, while the corrections that read them come earlier.

## Main definitions

* `FTQCLean.Tower.Op.noisyMat`, `FTQCLean.Tower.Frag.noisyOp`: branch operators with Pauli faults,
  location by location.
* `FTQCLean.Tower.Magic.ACirc`: adaptive circuits; `ACirc.frag`, `ACirc.at` the circuit of one
  control; `ACirc.out` the outcome distribution with faults per control.
* `FTQCLean.Tower.Magic.ACirc.CausalOrder`, `ACirc.CausalOrder.CausalFault`: causal time orders of
  the control and of the faults.
* `FTQCLean.Tower.Magic.ACirc.modelOn`, `ACirc.model`: the adaptive circuit under Pauli noise as a
  `NoisyCircuit`, with the faults confined to a class `R` of locations.

## Main statements

* `FTQCLean.Tower.Frag.recLawFrom_add_flip`: the shifted ideal law from a pure input is the
  squared norm of the noisy branch operator, location by location.
* `FTQCLean.Tower.Noiseless.sum_nsq_prod_of_causal`: completeness of a causally controlled
  product of instruments.
* `FTQCLean.Tower.List.prod_map_eq_of_perm`: a product is unchanged by a reordering that only
  exchanges commuting factors.
* `FTQCLean.Tower.Magic.ACirc.isProbDist_out`: for a causal control and causal faults, the outcome
  distribution is a probability distribution; `ACirc.isProbDist_out_of_const` for faults that do
  not depend on the control.

## Modelling choices

* A realization of `modelOn R` is a fault on the qubits of every location, for every control,
  zero off `Φ ∩ R`, whose outcome distribution is normalized. Faults may depend on the control,
  which strengthens the adversary; normalization is a side condition, proved here for causal
  faults (`ACirc.realOfCausal`). The class `R` confines noise to the resource locations when
  distillation is analysed with noise on the resources only.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower

open Noiseless

/-! ### Noisy branch operators -/

namespace Op

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The branch operator of the operation `o` with recorded outcome `b` and the Pauli fault `v`:
the fault acts after the operation, and before it for a measurement (as `Frag.faultStep`). -/
noncomputable def noisyMat (o : Op Q) (v : Symp Q F2) (b : F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  if o.kind.IsMeas then instrMat o.instr b * Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q)
  else Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) * instrMat o.instr b

/-- The two noisy branch operators of one operation resolve the identity. -/
theorem sum_noisyMat (o : Op Q) (v : Symp Q F2) :
    ∑ b : F2, (o.noisyMat v b)ᴴ * o.noisyMat v b = 1 := by
  have hu := Pauli.toMatrix_mem_unitaryGroup (GenPauli.ofSymp v : Pauli Q)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  have hs := o.sum_instrMat
  unfold noisyMat
  split_ifs
  · simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (instrMat o.instr _)ᴴ]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hs, Matrix.one_mul, hu]
  · simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q))ᴴ, hu,
      Matrix.one_mul]
    exact hs

/-- The branch operator of an operation acts on its qubits only. -/
theorem instrMat_mem_supportedOperators (o : Op Q) (b : F2) :
    instrMat o.instr b ∈ ManyBody.supportedOperators (fun _ : Q => F2) o.support := by
  rcases o with ⟨k, q⟩
  have h : Op.locMat ⟨k, q⟩ b = ManyBody.placeAlong (X := fun _ : Q => F2) q
      (Op.locMat (⟨k, Function.Embedding.refl _⟩ : Op (Fin k.arity)) b) :=
    Op.locMat_map q ⟨k, Function.Embedding.refl _⟩ b
  change Op.locMat ⟨k, q⟩ b ∈ _
  rw [h]
  exact ManyBody.placeAlong_mem_supportedOperators _ _

/-- A Pauli operator acts on its support only. -/
theorem toMatrix_ofSymp_mem_supportedOperators {v : Symp Q F2} {D : Finset Q}
    (hv : Symp.support v ⊆ D) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) ∈
      ManyBody.supportedOperators (fun _ : Q => F2) D := by
  refine ManyBody.supportedOperators_mono hv ?_
  have h := Pauli.isSupportedOn_toMatrix (GenPauli.ofSymp v : Pauli Q)
  rwa [GenPauli.support_def, GenPauli.toSymp_ofSymp] at h

/-- A noisy branch operator acts on the qubits of the operation, for a fault on them. -/
theorem noisyMat_mem_supportedOperators (o : Op Q) {v : Symp Q F2} (hv : Symp.support v ⊆ o.support)
    (b : F2) : o.noisyMat v b ∈ ManyBody.supportedOperators (fun _ : Q => F2) o.support := by
  unfold noisyMat
  split_ifs
  · exact mul_mem (o.instrMat_mem_supportedOperators b) (toMatrix_ofSymp_mem_supportedOperators hv)
  · exact mul_mem (toMatrix_ofSymp_mem_supportedOperators hv) (o.instrMat_mem_supportedOperators b)

/-- **A Pauli operator passes through a noisy branch operator**: the fault is added to the
propagated operator, and the outcome is shifted by the bit the operation records on the sum. -/
theorem noisyMat_mul_toMatrix (o : Op Q) (v : Symp Q F2) (b : F2) (E : Pauli Q) :
    ∃ E' : Pauli Q, E'.toSymp = o.act E.toSymp + v ∧
      o.noisyMat v b * Pauli.toMatrix E =
        Pauli.toMatrix E' * instrMat o.instr (b + o.bit (E.toSymp + v)) := by
  unfold noisyMat
  split_ifs with hm
  · refine ⟨o.instr.toPauliAut (GenPauli.ofSymp v * E), ?_, ?_⟩
    · rw [Op.toSymp_instr_apply, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, Op.act_of_isMeas hm,
        Op.act_of_isMeas hm, add_comm]
    · rw [Matrix.mul_assoc, ← map_mul, Op.instrMat_mul_toMatrix, GenPauli.toSymp_mul,
        GenPauli.toSymp_ofSymp, add_comm v]
  · refine ⟨GenPauli.ofSymp v * o.instr.toPauliAut E, ?_, ?_⟩
    · rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, Op.toSymp_instr_apply, add_comm]
    · rw [Matrix.mul_assoc, Op.instrMat_mul_toMatrix, ← Matrix.mul_assoc, ← map_mul,
        Op.bit_of_not_isMeas hm, Op.bit_of_not_isMeas hm]

end Op

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- The noisy branch operator of the locations of a list, with faults `F`, for the record `s`
per location, the first location rightmost. -/
noncomputable def noisyList (F : P.Loc → Symp Q F2) (ls : List P.Loc) (s : P.Loc → F2) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  (ls.map fun l => (P.op l).noisyMat (F l) (s l)).reverse.prod

/-- **The noisy branch operator** of a fragment with faults `F` for the observed record `s`. -/
noncomputable def noisyOp (F : P.Loc → Symp Q F2) (s : P.Loc → F2) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  P.noisyList F P.order s

theorem noisyList_cons (F : P.Loc → Symp Q F2) (a : P.Loc) (ls : List P.Loc) (s : P.Loc → F2) :
    P.noisyList F (a :: ls) s = P.noisyList F ls s * (P.op a).noisyMat (F a) (s a) := by
  simp [noisyList]

/-- Pauli operators and faults move through the noisy branch operators of a list, shifting the
record by the bits recorded on the propagated errors. -/
theorem noisyList_mul_toMatrix (F : P.Loc → Symp Q F2) (ls : List P.Loc) (hls : ls.Nodup)
    (E : Pauli Q) (s s' : P.Loc → F2)
    (hs : ∀ l ∈ ls, s' l = s l +
      (P.op l).bit ((ls.takeWhile (· ≠ l)).foldl (errStep P.op F) E.toSymp + F l)) :
    ∃ E' : Pauli Q, P.noisyList F ls s * Pauli.toMatrix E =
      Pauli.toMatrix E' * P.listOp ls s' := by
  induction ls generalizing E with
  | nil => exact ⟨E, by simp [noisyList, listOp]⟩
  | cons a ls ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.1 hls
    obtain ⟨E₁, hE₁, h₁⟩ := (P.op a).noisyMat_mul_toMatrix (F a) (s a) E
    have hsa := hs a (List.mem_cons_self ..)
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true,
      List.takeWhile_cons_of_neg, List.foldl_nil] at hsa
    obtain ⟨E', hE'⟩ := ih hnd E₁ fun l hl => by
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [hs l (List.mem_cons_of_mem _ hl), List.takeWhile_cons_of_pos (by simpa using hla.symm),
        List.foldl_cons, hE₁]
      rfl
    refine ⟨E', ?_⟩
    rw [noisyList_cons, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, hE', listOp_cons,
      Matrix.mul_assoc, hsa]

/-- **The noisy branch operator is the ideal branch operator of the shifted record**, up to a
Pauli operator on the left (Delfosse–Paetznick, arXiv:2304.05943, Proposition 1, location by
location). -/
theorem exists_noisyOp_eq (F : P.Loc → Symp Q F2) (s : P.Loc → F2) :
    ∃ E : Pauli Q, P.noisyOp F s = Pauli.toMatrix E * P.locOp (s + P.flip F) := by
  obtain ⟨E, hE⟩ := P.noisyList_mul_toMatrix F P.order P.nodup 1 s (s + P.flip F) fun l _ => by
    rw [Pi.add_apply, ← flipIn_zero, flipIn_eq, errBefore, GenPauli.toSymp_one]
  refine ⟨E, ?_⟩
  rw [noisyOp, ← Matrix.mul_one (P.noisyList F P.order s), ← map_one Pauli.toMatrix, hE]
  rfl

/-- **The shifted ideal law from a pure input is a squared norm, location by location**: the
probability that the circuit with faults `F` on the input `ψ` records `s` is the squared norm of
the noisy branch operator of `s` applied to `ψ`. -/
theorem recLawFrom_add_flip (ψ : (Q → F2) → ℂ) (F : P.Loc → Symp Q F2) (s : P.Loc → F2) :
    P.recLawFrom (vecMulVec ψ (star ψ)) (s + P.flip F) = nsq (P.noisyOp F s *ᵥ ψ) := by
  obtain ⟨E, hE⟩ := P.exists_noisyOp_eq F s
  have hu := Pauli.toMatrix_mem_unitaryGroup E
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  rw [recLawFrom_vecMulVec_eq_nsq, hE, ← Matrix.mulVec_mulVec, nsq_mulVec (Pauli.toMatrix E), hu,
    one_mulVec, nsq_eq_re]

end Frag

/-! ### Products under reordering and causal instruments -/

namespace List

/-- **A reordering that only exchanges commuting factors leaves a product unchanged**: if every
two elements whose relative order differs in `l₁` and `l₂` have commuting images, the products
of the images agree. -/
theorem prod_map_eq_of_perm {α M : Type*} [Monoid M] (f : α → M) {l₁ l₂ : _root_.List α}
    (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (hc : ∀ a b, [a, b].Sublist l₁ → [b, a].Sublist l₂ → Commute (f a) (f b)) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction l₁ generalizing l₂ with
  | nil => rw [_root_.List.Perm.nil_eq hp]
  | cons a t ih =>
    obtain ⟨hat, hnd'⟩ := _root_.List.nodup_cons.1 hnd
    obtain ⟨p, q, rfl⟩ := _root_.List.append_of_mem (hp.subset (_root_.List.mem_cons_self ..))
    have hp' : t.Perm (p ++ q) :=
      (_root_.List.perm_cons a).1 (hp.trans _root_.List.perm_middle)
    have hcp : Commute (f a) (p.map f).prod := by
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := _root_.List.mem_map.1 hy
      have hxt : x ∈ t := hp'.symm.subset (_root_.List.mem_append_left _ hx)
      refine hc a x ?_ ?_
      · exact (_root_.List.singleton_sublist.2 hxt).cons_cons a
      · exact ((_root_.List.singleton_sublist.2 hx).append
          ((_root_.List.nil_sublist q).cons_cons a))
    rw [_root_.List.map_cons, _root_.List.prod_cons, ih hp' hnd' fun x y hxy hyx => hc x y
      (hxy.cons a)
      (hyx.trans ((_root_.List.Sublist.refl p).append (_root_.List.sublist_cons_self a q)))]
    rw [_root_.List.map_append, _root_.List.prod_append, ← mul_assoc, hcp.eq, mul_assoc,
      _root_.List.map_append, _root_.List.map_cons, _root_.List.prod_append,
      _root_.List.prod_cons]

/-- In a list without repetition, two elements do not occur in both orders. -/
theorem not_sublist_pair_of_nodup {α : Type*} {l : _root_.List α} (hl : l.Nodup) {a b : α}
    (hab : [a, b].Sublist l) (hba : [b, a].Sublist l) : False := by
  induction l with
  | nil => exact absurd hab (by simp)
  | cons c t ih =>
    obtain ⟨hc, ht⟩ := _root_.List.nodup_cons.1 hl
    rw [_root_.List.sublist_cons_iff] at hab hba
    rcases hab with hab | ⟨r, hr, hab⟩ <;> rcases hba with hba | ⟨r', hr', hba⟩
    · exact ih ht hab hba
    · obtain ⟨rfl, rfl⟩ := _root_.List.cons_eq_cons.1 hr'
      exact hc (hab.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := _root_.List.cons_eq_cons.1 hr
      exact hc (hba.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := _root_.List.cons_eq_cons.1 hr
      obtain ⟨rfl, -⟩ := _root_.List.cons_eq_cons.1 hr'
      exact hc (hab.subset (by simp))

end List

namespace Noiseless

/-- **Completeness of a causally controlled product of instruments**: if the instrument
`K s l` at the location `l` resolves the identity and depends on the record `s` only through
the outcomes at the locations before `l` in the list `ls`, the squared norms of the products
over all records add up to the squared norm of the input, up to the factor `2 ^ (#L - |ls|)` of
the records off `ls`. -/
theorem sum_nsq_prod_of_causal {L ι : Type} [Fintype L] [DecidableEq L] [Fintype ι]
    [DecidableEq ι]
    (K : (L → F2) → L → F2 → Matrix ι ι ℂ) (hK : ∀ s l, ∑ b, (K s l b)ᴴ * K s l b = 1)
    (ψ : ι → ℂ) (ls : _root_.List L) (hls : ls.Nodup)
    (hc : ∀ l₁ a l₂, ls = l₁ ++ a :: l₂ → ∀ s s' : L → F2, (∀ l ∈ l₁, s l = s' l) →
      K s a = K s' a) :
    (2 : ℝ) ^ ls.length * ∑ s : L → F2, nsq ((ls.map fun l => K s l (s l)).reverse.prod *ᵥ ψ) =
      2 ^ Fintype.card L * nsq ψ := by
  induction ls using _root_.List.reverseRecOn with
  | nil =>
    simp only [_root_.List.length_nil, pow_zero, one_mul, _root_.List.map_nil,
      _root_.List.reverse_nil, _root_.List.prod_nil, one_mulVec, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    rfl
  | append_singleton ls a ih =>
    have hnd : ls.Nodup := (_root_.List.nodup_append.1 hls).1
    have ha : a ∉ ls := fun h =>
      (_root_.List.nodup_append.1 hls).2.2 a h a (_root_.List.mem_singleton_self a) rfl
    have hc' : ∀ l₁ b l₂, ls = l₁ ++ b :: l₂ → ∀ s s' : L → F2, (∀ l ∈ l₁, s l = s' l) →
        K s b = K s' b := fun l₁ b l₂ h => hc l₁ b (l₂ ++ [a]) (by simp [h])
    -- the product over `ls` does not depend on the outcome at `a`
    set v : (L → F2) → ι → ℂ := fun s => (ls.map fun l => K s l (s l)).reverse.prod *ᵥ ψ
    have hind : ∀ s (b : F2), v (Function.update s a b) = v s := by
      intro s b
      simp only [v]
      congr 3
      refine _root_.List.map_congr_left fun l hl => ?_
      obtain ⟨l₁, l₂, hl₁⟩ := _root_.List.append_of_mem hl
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      have hl₁a : ∀ l' ∈ l₁, l' ≠ a := fun l' hl' h => ha (by
        rw [← h, hl₁]; exact _root_.List.mem_append_left _ hl')
      rw [Function.update_of_ne hla, hc' l₁ l l₂ hl₁ _ s fun l' hl' =>
        Function.update_of_ne (hl₁a l' hl') _ _]
    have hKa : ∀ s (b : F2), K (Function.update s a b) a = K s a := fun s b =>
      hc ls a [] rfl _ _ fun l hl =>
        Function.update_of_ne (fun h : l = a => ha (by rw [← h]; exact hl)) _ _
    let G : (L → F2) → ℝ := fun s =>
      nsq (((ls ++ [a]).map fun l => K s l (s l)).reverse.prod *ᵥ ψ)
    have hG : ∀ s, G s = nsq (K s a (s a) *ᵥ v s) := by
      intro s
      simp [G, v, Matrix.mulVec_mulVec]
    let fl : (L → F2) ≃ (L → F2) :=
      { toFun := fun s => Function.update s a (s a + 1)
        invFun := fun s => Function.update s a (s a + 1)
        left_inv := fun s => by
          funext l; by_cases h : l = a
          · subst h; simp [add_assoc, F2.add_self]
          · simp [Function.update_of_ne h]
        right_inv := fun s => by
          funext l; by_cases h : l = a
          · subst h; simp [add_assoc, F2.add_self]
          · simp [Function.update_of_ne h] }
    have hsum : ∑ s, G s = ∑ s, G (fl s) := (Fintype.sum_equiv fl _ _ fun _ => rfl).symm
    have hpair : ∀ s, G s + G (fl s) = nsq (v s) := by
      intro s
      rw [hG, hG]
      simp only [fl, Equiv.coe_fn_mk, Function.update_self, hind, hKa]
      have h2 : ∑ b : F2, nsq (K s a (s a + b) *ᵥ v s) = nsq (v s) := by
        simp only [nsq_mulVec]
        rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec,
          Fintype.sum_equiv (Equiv.addLeft (s a)) (fun b => (K s a (s a + b))ᴴ * K s a (s a + b))
            (fun b => (K s a b)ᴴ * K s a b) fun _ => rfl, hK, one_mulVec, nsq_eq_re]
      rw [F2.sum_univ_eq, add_zero] at h2
      exact h2
    have h2G : (2 : ℝ) * ∑ s, G s = ∑ s, nsq (v s) := by
      rw [two_mul]
      nth_rewrite 2 [hsum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => hpair s
    rw [_root_.List.length_append, _root_.List.length_singleton, pow_succ, mul_assoc]
    change (2 : ℝ) ^ ls.length * (2 * ∑ s, G s) = _
    rw [h2G]
    exact ih hnd hc'

end Noiseless

/-! ### Adaptive circuits -/

namespace Magic

/-- **An adaptive circuit** with classical output in `Out`: a family of stabilizer circuits
indexed by the control `u : U`, with the same locations, time order and kinds of operations;
the qubits of the operation at a location depend on the control (classically controlled
addressing, Gottesman, Section 13.2). The control and the output are functions of the record per
location. The qubits of `magic` start in the magic state `|T⟩`, the others in `|0⟩`. -/
structure ACirc (Out : Type) where
  /-- The qubits. -/
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  /-- The locations. -/
  Loc : Type
  [fintypeLoc : Fintype Loc]
  [decEqLoc : DecidableEq Loc]
  /-- The controls. -/
  U : Type
  /-- The kind of operation at a location. -/
  kind : Loc → Kind
  /-- The qubits of the operation at a location, for a control. -/
  wire : U → (l : Loc) → Fin (kind l).arity ↪ Q
  /-- The locations in time order. -/
  order : List Loc
  nodup : order.Nodup
  mem_order : ∀ l, l ∈ order
  /-- The control as a function of the measurement record. -/
  ctl : (Loc → F2) → U
  /-- The classical output as a function of the measurement record. -/
  post : (Loc → F2) → Out
  /-- The qubits starting in the magic state `|T⟩`. -/
  magic : Finset Q

attribute [instance] ACirc.fintypeQ ACirc.decEqQ ACirc.fintypeLoc ACirc.decEqLoc

namespace ACirc

variable {Out : Type} (A : ACirc Out)

/-- The operation at a location, for the control `u`. -/
def op (u : A.U) (l : A.Loc) : Op A.Q := ⟨A.kind l, A.wire u l⟩

/-- The fragment of the control `u`. -/
abbrev frag (u : A.U) : Frag A.Q where
  Loc := A.Loc
  op := A.op u
  order := A.order
  nodup := A.nodup
  mem_order := A.mem_order

/-- The circuit of the control `u`. -/
abbrev circ (u : A.U) : Circ Out := ⟨A.Q, A.frag u, A.post⟩

/-- **The outcome distribution** of the adaptive circuit with faults `F u` in the circuit of the
control `u`: the probability of the output `x` is the probability under the shifted ideal law of
the circuit of the control `ctl s` that the record `s` is observed, summed over the records with
output `x`. -/
noncomputable def out [DecidableEq Out] (F : A.U → A.Loc → Symp A.Q F2) (x : Out) : ℝ :=
  ∑ s : A.Loc → F2, (if A.post s = x then 1 else 0) *
    (A.frag (A.ctl s)).recLawFrom (magicInput A.magic)
      (s + (A.frag (A.ctl s)).flip (F (A.ctl s)))

/-- The outcome distribution through the noisy branch operators. -/
theorem out_eq_nsq [DecidableEq Out] (F : A.U → A.Loc → Symp A.Q F2) (x : Out) :
    A.out F x = ∑ s : A.Loc → F2, (if A.post s = x then 1 else 0) *
      nsq ((A.frag (A.ctl s)).noisyOp (F (A.ctl s)) s *ᵥ magicVec A.magic) := by
  refine sum_congr rfl fun s _ => ?_
  rw [magicInput, Frag.recLawFrom_add_flip]

/-- **A circuit without control**: if the control is constant, the outcome distribution is that
of the circuit of the control, from the magic input (`Circ.outFrom`). -/
theorem out_of_ctl_eq [DecidableEq Out] {u : A.U} (hu : ∀ s, A.ctl s = u)
    (F : A.U → A.Loc → Symp A.Q F2) : A.out F = (A.circ u).outFrom (magicInput A.magic) (F u) := by
  funext x
  rw [Circ.outFrom_eq]
  simp only [out, hu]
  refine Fintype.sum_equiv (Equiv.addRight ((A.frag u).flip (F u))) _ _ fun s => ?_
  simp only [Equiv.coe_addRight, add_assoc, F2.vec_add_self, add_zero, mul_comm]
  rw [hu s]

/-- **A causal time order** of an adaptive circuit: a reordering `ord` of its locations that keeps
the relative order of any two locations acting on a common qubit, for every control, and in which
the qubits of every location depend only on the outcomes recorded at the locations before it. -/
structure CausalOrder where
  /-- The time order. -/
  ord : List A.Loc
  perm : ord.Perm A.order
  /-- Two locations whose relative order changes act on disjoint qubits, for every control. -/
  disjoint : ∀ u a b, [a, b].Sublist A.order → [b, a].Sublist ord →
    Disjoint (A.op u a).support (A.op u b).support
  /-- The qubits of a location depend only on the outcomes before it. -/
  causal : ∀ l₁ a l₂, ord = l₁ ++ a :: l₂ → ∀ s s' : A.Loc → F2, (∀ l ∈ l₁, s l = s' l) →
    A.wire (A.ctl s) a = A.wire (A.ctl s') a

/-- The order of the locations is a causal order if the qubits of every location depend only on
the outcomes recorded before it in that order. -/
def CausalOrder.ofOrder (h : ∀ l₁ a l₂, A.order = l₁ ++ a :: l₂ → ∀ s s' : A.Loc → F2,
    (∀ l ∈ l₁, s l = s' l) → A.wire (A.ctl s) a = A.wire (A.ctl s') a) : A.CausalOrder where
  ord := A.order
  perm := List.Perm.refl _
  disjoint _ _ _ hab hba := (List.not_sublist_pair_of_nodup A.nodup hab hba).elim
  causal := h

/-- An adaptive circuit is *causal* if it has a causal time order. -/
def Causal : Prop := Nonempty A.CausalOrder

variable {A}

/-- Faults that depend on the control only through the outcomes recorded before their location
in the causal order `o`. -/
def CausalOrder.CausalFault (o : A.CausalOrder) (F : A.U → A.Loc → Symp A.Q F2) : Prop :=
  ∀ l₁ a l₂, o.ord = l₁ ++ a :: l₂ → ∀ s s' : A.Loc → F2, (∀ l ∈ l₁, s l = s' l) →
    F (A.ctl s) a = F (A.ctl s') a

theorem CausalOrder.causalFault_const (o : A.CausalOrder) (F₀ : A.Loc → Symp A.Q F2) :
    o.CausalFault fun _ => F₀ := fun _ _ _ _ _ _ _ => rfl

theorem CausalOrder.causalFault_zero (o : A.CausalOrder) : o.CausalFault 0 :=
  o.causalFault_const 0

theorem CausalOrder.length_ord (o : A.CausalOrder) : o.ord.length = Fintype.card A.Loc := by
  rw [o.perm.length_eq, ← List.toFinset_card_of_nodup A.nodup]
  congr 1
  ext l
  simp [A.mem_order l]

variable (A)

theorem frag_op (u : A.U) (l : A.Loc) : (A.frag u).op l = A.op u l := rfl

/-- **The outcome distribution of a causal adaptive circuit is a probability distribution**, for
faults on the qubits of their locations that depend on the control only through the outcomes
recorded before them: the outcome probabilities add up to `1`, by completeness of the noisy
instruments taken in the causal order (`Noiseless.sum_nsq_prod_of_causal`). -/
theorem isProbDist_out [DecidableEq Out] [Fintype Out] (o : A.CausalOrder)
    {F : A.U → A.Loc → Symp A.Q F2} (hadm : ∀ u l, Symp.support (F u l) ⊆ (A.op u l).support)
    (hF : o.CausalFault F) : IsProbDist (A.out F) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [out_eq_nsq]
    exact sum_nonneg fun s _ => mul_nonneg (by split_ifs <;> norm_num) (nsq_nonneg _)
  -- the instruments, in the causal order
  set K : (A.Loc → F2) → A.Loc → F2 → Matrix (A.Q → F2) (A.Q → F2) ℂ :=
    fun s l b => (A.op (A.ctl s) l).noisyMat (F (A.ctl s) l) b
  have hK : ∀ s l, ∑ b, (K s l b)ᴴ * K s l b = 1 := fun s l => Op.sum_noisyMat _ _
  have hc : ∀ l₁ a l₂, o.ord = l₁ ++ a :: l₂ → ∀ s s' : A.Loc → F2, (∀ l ∈ l₁, s l = s' l) →
      K s a = K s' a := by
    intro l₁ a l₂ h s s' hs
    simp only [K, op, o.causal l₁ a l₂ h s s' hs, hF l₁ a l₂ h s s' hs]
  have hprod : ∀ s, (A.frag (A.ctl s)).noisyOp (F (A.ctl s)) s =
      (o.ord.map fun l => K s l (s l)).reverse.prod := by
    intro s
    unfold Frag.noisyOp Frag.noisyList
    rw [← List.map_reverse, ← List.map_reverse]
    refine List.prod_map_eq_of_perm _
      ((List.reverse_perm _).trans (o.perm.symm.trans (List.reverse_perm _).symm))
      (List.nodup_reverse.2 A.nodup)
      fun a b hab hba => ?_
    rw [← List.reverse_sublist, List.reverse_reverse] at hab hba
    have hd := o.disjoint (A.ctl s) b a (by simpa using hab) (by simpa using hba)
    exact (ManyBody.commute_of_mem_supportedOperators_of_disjoint
      (Op.noisyMat_mem_supportedOperators _ (hadm _ b) _)
      (Op.noisyMat_mem_supportedOperators _ (hadm _ a) _) hd).symm
  have h := Noiseless.sum_nsq_prod_of_causal K hK (magicVec A.magic) o.ord
    (o.perm.nodup_iff.2 A.nodup) hc
  rw [o.length_ord, nsq_eq_re, star_magicVec_dotProduct, Complex.one_re, mul_one] at h
  have h' : ∑ s : A.Loc → F2, nsq ((o.ord.map fun l => K s l (s l)).reverse.prod *ᵥ
      magicVec A.magic) = 1 := by
    have h2 : (2 : ℝ) ^ Fintype.card A.Loc ≠ 0 := pow_ne_zero _ two_ne_zero
    exact (mul_eq_left₀ h2).1 h
  simp only [out_eq_nsq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul, hprod]
  exact h'

/-- For faults that do not depend on the control, the outcome distribution of a causal adaptive
circuit is a probability distribution. -/
theorem isProbDist_out_of_const [DecidableEq Out] [Fintype Out] (o : A.CausalOrder)
    {F₀ : A.Loc → Symp A.Q F2} (hadm : ∀ u l, Symp.support (F₀ l) ⊆ (A.op u l).support) :
    IsProbDist (A.out fun _ => F₀) :=
  A.isProbDist_out o hadm (o.causalFault_const F₀)

/-- The ideal outcome distribution of a causal adaptive circuit is a probability distribution. -/
theorem isProbDist_out_zero [DecidableEq Out] [Fintype Out] (o : A.CausalOrder) :
    IsProbDist (A.out 0) :=
  A.isProbDist_out o (fun _ _ => by simp [Symp.support]) o.causalFault_zero

/-! ### The adaptive circuit under Pauli noise -/

/-- **The adaptive circuit under Pauli noise, with faults confined to the class `R`**: a
realization with fault path `Φ` is a choice, for every control, of Pauli faults on the qubits of
the locations of `Φ ∩ R`, the identity elsewhere, whose outcome distribution is normalized
(Gottesman, Definition 10.2, for Pauli faults). The faults may depend on the control; for causal
faults normalization holds (`ACirc.realOfCausal`). With `R = univ` this is the full Pauli model;
a smaller `R` confines the noise to the resource locations. -/
noncomputable def modelOn [Fintype Out] [DecidableEq Out] (R : Finset A.Loc)
    (hA : IsProbDist (A.out 0)) : NoisyCircuit A.Loc Out where
  Real Φ := {F : A.U → A.Loc → Symp A.Q F2 //
    (∀ u, (A.frag u).Adm (Φ ∩ R) (F u)) ∧ IsProbDist (A.out F)}
  out F := A.out F.1
  ideal := A.out 0
  isProbDist_out F := F.2.2
  isProbDist_ideal := hA
  out_empty F := by
    have h : F.1 = 0 := funext fun u => by
      have hu := F.2.1 u
      rw [Finset.empty_inter] at hu
      exact hu.eq_zero
    rw [h]

/-- The adaptive circuit under Pauli noise at every location. -/
noncomputable abbrev model [Fintype Out] [DecidableEq Out] (hA : IsProbDist (A.out 0)) :
    NoisyCircuit A.Loc Out :=
  A.modelOn univ hA

@[simp] theorem modelOn_out [Fintype Out] [DecidableEq Out] (R : Finset A.Loc)
    (hA : IsProbDist (A.out 0)) {Φ : Finset A.Loc} (F : (A.modelOn R hA).Real Φ) :
    (A.modelOn R hA).out F = A.out F.1 := rfl

/-- **Causal faults are realizations**: faults on the qubits of the locations of `Φ ∩ R` that
depend on the control only through the outcomes recorded before them, in a causal order. -/
def realOfCausal [Fintype Out] [DecidableEq Out] {R : Finset A.Loc} {hA : IsProbDist (A.out 0)}
    {Φ : Finset A.Loc} (o : A.CausalOrder) (F : A.U → A.Loc → Symp A.Q F2)
    (hadm : ∀ u, (A.frag u).Adm (Φ ∩ R) (F u)) (hF : o.CausalFault F) :
    (A.modelOn R hA).Real Φ :=
  ⟨F, hadm, A.isProbDist_out o (fun u l => (hadm u).2 l) hF⟩

end ACirc

/-! ### Normalization of the ideal law of a Clifford+T circuit -/

namespace CTOp

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The two branch operators of an operation of a Clifford+T circuit resolve the identity. -/
theorem sum_mat (o : CTOp Q) : ∑ b : F2, (o.mat b)ᴴ * o.mat b = 1 := by
  cases o with
  | cl o => exact o.sum_instrMat
  | T q =>
    have hu := Clifford.tGate_mem_unitaryGroup q
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
    simp [mat, hu]

end CTOp

namespace CTCirc

variable {Out : Type} (W : CTCirc Out)

/-- The branch operators of a Clifford+T circuit are complete on every input. -/
theorem sum_nsq_locOp_mulVec (ψ : (W.Q → F2) → ℂ) :
    ∑ s : W.Loc → F2, nsq (W.locOp s *ᵥ ψ) = nsq ψ := by
  have h := Noiseless.sum_nsq_prod_of_causal (fun _ l b => (W.op l).mat b)
    (fun _ l => (W.op l).sum_mat) ψ W.order W.nodup fun _ _ _ _ _ _ _ => rfl
  have hlen : W.order.length = Fintype.card W.Loc := by
    rw [← List.toFinset_card_of_nodup W.nodup]
    congr 1
    ext l
    simp [W.mem_order l]
  rw [hlen] at h
  exact (mul_right_inj' (pow_ne_zero _ two_ne_zero)).1 h

/-- **The ideal outcome law of a Clifford+T circuit is a probability distribution.** -/
theorem isProbDist_idealLaw [Fintype Out] [DecidableEq Out] : IsProbDist W.idealLaw := by
  refine ⟨W.idealLaw_nonneg, ?_⟩
  rw [show ∑ x, W.idealLaw x = ∑ s, W.recLaw s from Finset.sum_fiberwise univ W.post _]
  rw [show ∑ s, W.recLaw s = nsq (Pi.single (0 : W.Q → F2) (1 : ℂ)) from
    W.sum_nsq_locOp_mulVec _]
  rw [nsq, Finset.sum_eq_single (0 : W.Q → F2) (fun j _ hj => by simp [hj]) (by simp)]
  simp

end CTCirc

end Magic

end FTQCLean.Tower
