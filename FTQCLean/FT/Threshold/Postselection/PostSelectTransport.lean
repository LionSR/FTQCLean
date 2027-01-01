/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Postselection.PostSelectDag

/-!
# Moving a simulation with post-selected ancillas to another wiring

A circuit on a wiring (`PSDag.Circuit`) and the decoded semantics of its simulation with
post-selected ancillas (`PSDag.PSFT`) can be read on a second wiring with the same locations,
whose links correspond to the first ones by a bijection `e` preserving the location a link leaves.
The location a link enters may differ: this is the situation of a circuit with selected attempts,
whose wiring at fixed choices routes the chosen attempt into its switch, while the wiring of the
switches (`CSSTower.SelectCircuit.wiringS`) routes all attempts there (Aliferis, Gottesman and
Preskill, arXiv:quant-ph/0504218, §8.3).

The circuit read on the second wiring (`PSDag.Circuit.transport`) lets a location read only its
input links there, the others taking their ideal values. The decoded semantics move along
(`PSDag.PSFT.transport`) with any family of malignant sets containing the moved ones, provided
every location either reads in the first wiring only links that enter it in the second one, or is
*idle*: it puts nothing on a link and its record is fixed. The malignant sets, hence the bad
locations of Procedure 14.1, may then be chosen independently of the first wiring.

A realization of the circuit read on the second wiring is a realization of the original circuit
with the same faulty locations and records (`PSDag.Circuit.realOfTransport`).

## Main definitions

* `PSDag.siteEquiv`, `PSDag.instEquiv`: the sites and the ancilla instances moved along `e`.
* `PSDag.Circuit.transport`: the circuit read on the second wiring.
* `PSDag.PSFT.transport`: the decoded semantics read on the second wiring.

## Main statements

* `PSDag.Circuit.realOfTransport`: realizations move back.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3, Lemma 14.5, Procedure 14.1; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §5 and §8.3.
-/

open Finset

namespace PSDag

open DagExRec PSWiring

variable {Loc Lk Lk' Le αe : Type} {Lg Lg' αg αg' : Loc → Type}

/-! ### Sites and instances along a bijection of links -/

/-- **The sites moved along a bijection of links** `e` and of the local locations of the gadgets
`lg`. -/
def siteEquiv (e : Lk ≃ Lk') (lg : ∀ j, Lg j ≃ Lg' j) : Site Lk Le Lg ≃ Site Lk' Le Lg' :=
  Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl Le)) (Equiv.sigmaCongrRight lg)

/-- **The ancilla instances moved along a bijection of links** `e` and of the ancillas of the
gadgets `ag`. -/
def instEquiv (e : Lk ≃ Lk') (ag : ∀ j, αg j ≃ αg' j) : Inst Lk αe αg ≃ Inst Lk' αe αg' :=
  Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl αe)) (Equiv.sigmaCongrRight ag)

@[simp]
theorem siteEquiv_ec (e : Lk ≃ Lk') (lg : ∀ j, Lg j ≃ Lg' j) (k : Lk) (a : Le) :
    siteEquiv e lg (Sum.inl (k, a) : Site Lk Le Lg) = Sum.inl (e k, a) :=
  rfl

@[simp]
theorem siteEquiv_gad (e : Lk ≃ Lk') (lg : ∀ j, Lg j ≃ Lg' j) (j : Loc) (a : Lg j) :
    siteEquiv (Le := Le) e lg (Sum.inr ⟨j, a⟩ : Site Lk Le Lg) = Sum.inr ⟨j, lg j a⟩ :=
  rfl

variable (se : Le → Option αe) {sg : ∀ j, Lg j → Option (αg j)} {sg' : ∀ j, Lg' j → Option (αg' j)}

/-- The instance of a moved site is the moved instance. -/
theorem inst1_siteEquiv (e : Lk ≃ Lk') {lg : ∀ j, Lg j ≃ Lg' j} {ag : ∀ j, αg j ≃ αg' j}
    (hsg : ∀ j a, sg' j (lg j a) = (sg j a).map (ag j)) (s : Site Lk Le Lg) :
    inst1 se sg' (siteEquiv e lg s) = (inst1 se sg s).map (instEquiv e ag) := by
  rcases s with ⟨k, a⟩ | ⟨j, a⟩
  · simp only [siteEquiv_ec, inst1, Option.map_map]
    rfl
  · simp only [siteEquiv_gad, inst1, hsg, Option.map_map]
    rfl

/-! ### The exRecs along a bijection of links -/

variable {W : Wiring Loc Lk} {W' : Wiring Loc Lk'} {e : Lk ≃ Lk'} [DecidableEq Loc]

/-- An instance of a moved exRec belongs to the exRec, when the location reads in the first
wiring only links entering it in the second. -/
theorem instIn_of_instEquiv (hprod : ∀ k, W'.prod (e k) = W.prod k) {ag : ∀ j, αg j ≃ αg' j}
    {j : Loc} (hin : ∀ k', W'.cons k' = j → W.cons (e.symm k') = j) {cut : Lk → Bool}
    {x : Inst Lk αe αg} (h : instIn W' j (fun k' => cut (e.symm k')) (instEquiv e ag x) = true) :
    instIn W j cut x = true := by
  rcases x with ⟨k, b⟩ | ⟨j', b⟩
  · change instIn W' j _ (Sum.inl (e k, b)) = true at h
    simp only [instIn, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      Equiv.symm_apply_apply, hprod] at h ⊢
    refine h.imp_left fun h' => ?_
    simpa using hin (e k) h'
  · exact h

/-- A site of a moved exRec belongs to the exRec, when the location reads in the first wiring only
links entering it in the second. -/
theorem inExRec_of_siteEquiv (hprod : ∀ k, W'.prod (e k) = W.prod k) {lg : ∀ j, Lg j ≃ Lg' j}
    {j : Loc} (hin : ∀ k', W'.cons k' = j → W.cons (e.symm k') = j) {cut : Lk → Bool}
    {s : Site Lk Le Lg}
    (h : W'.inExRec j (fun k' => cut (e.symm k')) (siteEquiv e lg s) = true) :
    W.inExRec j cut s = true := by
  rcases s with ⟨k, a⟩ | ⟨j', a⟩
  · change W'.inExRec j _ (Site.ec (e k) a) = true at h
    change W.inExRec j cut (Site.ec k a) = true
    rw [Wiring.inExRec_ec] at h ⊢
    simp only [Equiv.symm_apply_apply, hprod] at h
    refine h.imp_left fun h' => ?_
    simpa using hin (e k) h'
  · change W'.inExRec j _ (Site.gad j' (lg j' a)) = true at h
    change W.inExRec j cut (Site.gad j' a) = true
    rw [Wiring.inExRec_gad] at h ⊢
    exact h

/-! ### The circuit along a bijection of links -/

namespace Circuit

variable {V R Out : Type} (C' : Circuit W' V R Out)

/-- The values on the links of the second wiring seen by the location `j`: those of its input
links of the first wiring, the ideal ones elsewhere. -/
def mask (e : Lk ≃ Lk') (j : Loc) (x : Lk → V) (k' : Lk') : V :=
  if W.cons (e.symm k') = j then x (e.symm k') else C'.ideal k'

variable (W) (e) in
/-- **The circuit read on the first wiring**: a location reads only its input links there, the
others taking their ideal values. -/
def transport (hprod : ∀ k, W'.prod (e k) = W.prod k) : Circuit W V R Out where
  act j x k := C'.act j (C'.mask (W := W) e j x) (e k)
  act_congr j x x' h k := by
    have : C'.mask (W := W) e j x = C'.mask (W := W) e j x' := by
      funext k'
      unfold mask
      split_ifs with hk
      · exact h _ hk
      · rfl
    rw [this]
  res j x := C'.res j (C'.mask (W := W) e j x)
  res_congr j x x' h := by
    have : C'.mask (W := W) e j x = C'.mask (W := W) e j x' := by
      funext k'
      unfold mask
      split_ifs with hk
      · exact h _ hk
      · rfl
    rw [this]
  readout := C'.readout
  ideal k := C'.ideal (e k)
  ideal_spec k := by
    have hm : C'.mask (W := W) e (W.prod k) (fun k => C'.ideal (e k)) = C'.ideal := by
      funext k'
      unfold mask
      split_ifs <;> simp
    rw [hm, ← hprod]
    exact C'.ideal_spec (e k)

variable (hprod : ∀ k, W'.prod (e k) = W.prod k)

/-- A location reading in the first wiring only links entering it in the second reads the values
moved along `e`. -/
theorem mask_eq_on {j : Loc} (hin : ∀ k', W'.cons k' = j → W.cons (e.symm k') = j)
    (x : Lk → V) : ∀ k', W'.cons k' = j → C'.mask (W := W) e j x k' = x (e.symm k') := by
  intro k' hk'
  simp [mask, hin k' hk']

theorem transport_act {j : Loc} (hin : ∀ k', W'.cons k' = j → W.cons (e.symm k') = j)
    (x : Lk → V) (k : Lk) :
    (C'.transport W e hprod).act j x k = C'.act j (fun k' => x (e.symm k')) (e k) :=
  C'.act_congr j _ _ (C'.mask_eq_on hin x) (e k)

theorem transport_res {j : Loc} (hin : ∀ k', W'.cons k' = j → W.cons (e.symm k') = j)
    (x : Lk → V) :
    (C'.transport W e hprod).res j x = C'.res j fun k' => x (e.symm k') :=
  C'.res_congr j _ _ (C'.mask_eq_on hin x)

variable (W) (e) in
/-- Every location either reads in the first wiring only links entering it in the second, or puts
nothing on a link and has a fixed record. -/
def Admissible : Prop :=
  ∀ j, (∀ k', W'.cons k' = j → W.cons (e.symm k') = j) ∨
    ((∀ k, W.prod k ≠ j) ∧ ∀ x x', C'.res j x = C'.res j x')

/-- **Realizations move back**: a realization of the circuit read on the first wiring with faults
on `B` is a realization of the original circuit with faults on `B` and the same records, when
every location either reads in the first wiring only links entering it in the second, or puts
nothing on a link and has a fixed record. -/
def realOfTransport (hj : C'.Admissible W e) {B : Finset Loc}
    (r : (C'.transport W e hprod).Real B) : C'.Real B := by
  refine ⟨(fun k' => r.val.1 (e.symm k'), r.val.2), fun k' hk' => ?_, fun j hj' => ?_⟩
  · have hk : W.prod (e.symm k') ∉ B := by rwa [← hprod, Equiv.apply_symm_apply]
    have h1 := r.property.1 (e.symm k') hk
    rcases hj (W.prod (e.symm k')) with hin | ⟨hno, -⟩
    · change r.val.1 (e.symm k') = C'.act (W'.prod k') (fun k' => r.val.1 (e.symm k')) k'
      rw [h1, C'.transport_act hprod hin, Equiv.apply_symm_apply, ← hprod,
        Equiv.apply_symm_apply]
    · exact absurd rfl (hno (e.symm k'))
  · have h2 := r.property.2 j hj'
    change r.val.2 j = C'.res j fun k' => r.val.1 (e.symm k')
    rcases hj j with hin | ⟨-, hres⟩
    · rw [h2, C'.transport_res hprod hin]
    · rw [h2]
      exact hres _ _

theorem realOfTransport_snd (hj : C'.Admissible W e) {B : Finset Loc}
    (r : (C'.transport W e hprod).Real B) : (C'.realOfTransport hprod hj r).val.2 = r.val.2 :=
  rfl

end Circuit

/-! ### The decoded semantics along a bijection of links -/

namespace PSFT

variable {V R Out F : Type} [Zero F] {C' : Circuit W' V R Out}
  {lg : ∀ j, Lg j ≃ Lg' j} {ag : ∀ j, αg j ≃ αg' j}

variable (hprod : ∀ k, W'.prod (e k) = W.prod k) (A : Acc (Lk := Lk) se sg F)

/-- **The decoded semantics read on the first wiring** (`PSDag.PSFT.transport`): an acceptance `A`
that is the acceptance read on the moved sites, the decoders read on the moved sites and links,
and a family of malignant sets `mal` containing the moved malignant sets, when every location
either reads in the first wiring only links entering it in the second, or puts nothing on a link
and has a record decoded as the fixed record. -/
def transport (T' : PSFT W' se sg' C' F)
    (hA : ∀ x ψ, A.acc x ψ ↔
      T'.toAcc.acc (instEquiv e ag x) fun s' => ψ ((siteEquiv e lg).symm s'))
    (mal : Loc → Finset (Finset (Site Lk Le Lg)))
    (hmal_ne : ∀ j, ∅ ∉ mal j)
    (hmal : ∀ j, ∀ M' ∈ T'.mal j, M'.map (siteEquiv e lg).symm.toEmbedding ∈ mal j)
    (hj : ∀ j, (∀ k', W'.cons k' = j → W.cons (e.symm k') = j) ∨
      ((∀ k, W.prod k ≠ j) ∧ ∀ ψ x, T'.decR ψ j = C'.res j x)) :
    PSFT W se sg (C'.transport W e hprod) F where
  toAcc := A
  decA ψ k := T'.decA (fun s' => ψ ((siteEquiv e lg).symm s')) (e k)
  decB ψ k := T'.decB (fun s' => ψ ((siteEquiv e lg).symm s')) (e k)
  decR ψ j := T'.decR (fun s' => ψ ((siteEquiv e lg).symm s')) j
  mal := mal
  mal_ne := hmal_ne
  correct j cut ψ hacc hmalj := by
    set ψ' : Site Lk' Le Lg' → F := fun s' => ψ ((siteEquiv e lg).symm s')
    rcases hj j with hin | ⟨hno, hres⟩
    · obtain ⟨h1, h2⟩ := T'.correct j (fun k' => cut (e.symm k')) ψ' (fun x' hx' => by
          have h := (hA _ ψ).mp (hacc ((instEquiv e ag).symm x') (instIn_of_instEquiv hprod hin
            (by rwa [Equiv.apply_symm_apply])))
          rwa [Equiv.apply_symm_apply] at h) (fun M' hM' hall => by
          refine hmalj _ (hmal j M' hM') fun l hl => ?_
          obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hl
          obtain ⟨h1, h2⟩ := hall l' hl'
          refine ⟨?_, inExRec_of_siteEquiv (lg := lg) hprod hin ?_⟩
          · change ψ' l' ≠ 0
            exact h1
          · simpa using h2)
      refine ⟨fun k hk => ?_, ?_⟩
      · have e1 := h1 (e k) (by rw [hprod, hk])
        simp only [Equiv.symm_apply_apply] at e1
        refine e1.trans ?_
        rw [C'.transport_act hprod hin]
        exact C'.act_congr j _ _ (fun k' _ => by simp) (e k)
      · refine h2.trans ?_
        rw [C'.transport_res hprod hin]
        exact C'.res_congr j _ _ fun k' _ => by simp
    · exact ⟨fun k hk => absurd hk (hno k), hres _ _⟩

variable (T' : PSFT W' se sg' C' F)
  (hA : ∀ x ψ, A.acc x ψ ↔
    T'.toAcc.acc (instEquiv e ag x) fun s' => ψ ((siteEquiv e lg).symm s'))
  (mal : Loc → Finset (Finset (Site Lk Le Lg))) (hmal_ne : ∀ j, ∅ ∉ mal j)
  (hmal : ∀ j, ∀ M' ∈ T'.mal j, M'.map (siteEquiv e lg).symm.toEmbedding ∈ mal j)
  (hj : ∀ j, (∀ k', W'.cons k' = j → W.cons (e.symm k') = j) ∨
    ((∀ k, W.prod k ≠ j) ∧ ∀ ψ x, T'.decR ψ j = C'.res j x))

theorem transport_toAcc : (T'.transport se hprod A hA mal hmal_ne hmal hj).toAcc = A :=
  rfl

theorem transport_mal : (T'.transport se hprod A hA mal hmal_ne hmal hj).mal = mal :=
  rfl

theorem transport_decR (ψ : Site Lk Le Lg → F) :
    (T'.transport se hprod A hA mal hmal_ne hmal hj).decR ψ =
      T'.decR fun s' => ψ ((siteEquiv e lg).symm s') :=
  rfl

end PSFT

end PSDag
