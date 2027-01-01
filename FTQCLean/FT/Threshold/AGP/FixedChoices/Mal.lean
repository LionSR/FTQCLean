/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Sites
import FTQCLean.FT.Threshold.AGP.ExRec.Count
import FTQCLean.FT.Threshold.CSSCircuit.SelectFixedArrive

/-!
# The malignant sets of a circuit with selected attempts

For a circuit with selected attempts `D` of the shape of the tower (`CSSTower.SelectCircuit`) and
fixed choices `c`, the simulation `FT(D^c)` of the circuit `D^c = D.fix c` with verified ancillas
(`AGP.Compile.psftFix`, the simulation `AGP.Compile.psftOn` with the placeholders idle) has, at
every location `j` that is not a placeholder, the malignant sets of the exRec of `j` in
`FT(D^c)` (P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3). Read on the
sites of `FT(D)` (`AGP.Compile.fixSiteEquiv`), they depend on `c` only through the choice that
feeds `j`, if `j` is a switch (`AGP.Compile.pullFam_eq`):

* at a location into which no attempt is routed, the links of the exRec are the same links of
  `D` for every choice (`CSSTower.SelectCircuit.symm_fixLink_eq`);
* at a switch, the link into it comes from the attempt that the choice feeding it takes.

The malignant sets of `j` for the simulation of `D` are all these sets
(`AGP.Compile.malU`): one family for each attempt of the choice feeding a switch
(`AGP.Compile.pullFam_eq_update`), and one family elsewhere
(`AGP.Compile.pullFam_eq_of_not_feed`).

## Main definitions

* `AGP.Compile.malFam`: the malignant sets of a certificate read through labels of its locations.
* `AGP.Compile.psftFix`: the simulation of `D` at fixed choices with verified ancillas.
* `AGP.Compile.pullFam`: its malignant sets read on the sites of `FT(D)`.
* `AGP.Compile.malU`: the malignant sets of the simulation of `D`.

## Main statements

* `AGP.Compile.pullFam_eq`: the malignant sets at two fixed choices agreeing on the choice
  feeding the location are the same.
* `AGP.Compile.pullFam_eq_update`: at a switch, the malignant sets at any fixed choices are those
  at fixed choices that differ from a given one at most at the choice feeding the switch.
* `AGP.Compile.pullFam_eq_of_not_feed`: at a location fed by no choice, the malignant sets do not
  depend on the choices.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 14.7, Section 14.5.2.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower OneBlock

/-! ### Locations moved along a renaming of qubits -/

section Map

variable {Q₁ Q₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι)

theorem exSpec_map (b : Bool) (op : CSSTower.Op Q₁) : exSpec b (op.map ι hι) = exSpec b op := by
  cases op <;> rfl

theorem nIn_map (op : CSSTower.Op Q₁) : nIn (op.map ι hι) = nIn op := by
  cases op <;> rfl

/-- The qubit of a data block of a renamed location is the renamed qubit. -/
theorem blkQ_map (b : Bool) (op : CSSTower.Op Q₁) (t : ℕ) :
    blkQ b (op.map ι hι) t = ι (blkQ b op t) := by
  cases op with
  | cnot a c h =>
    simp only [blkQ, CSSTower.Op.map]
    split_ifs <;> rfl
  | _ => rfl

end Map

/-! ### The malignant sets of a certificate read through labels -/

open scoped Classical in
/-- **The malignant sets of the certificate `S` read through the labels `lab`** of its locations
(Definition 14.7): the images of its malignant pairs and of all sets of three of its locations. -/
noncomputable def malFam {α : Type} [DecidableEq α] (S : Spec) (lab : ℕ → α) :
    Finset (Finset α) :=
  ((((range S.n ×ˢ range S.n).filter fun x => x.1 < x.2 ∧ S.IsMalignant {x.1, x.2}).image
      fun x => ({lab x.1, lab x.2} : Finset α))) ∪
    ((range S.n).powersetCard 3).image fun T => T.image lab

section Labels

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)

/-- **The malignant sets of an exRec read on other sites**: the malignant sets of the exRec of `j`
moved along `f` are those of its certificate read through the sites moved along `f`. -/
theorem image_map_malOf {α : Type} [DecidableEq α] (f : Site C.prog ↪ α) :
    (malOf hPI hMF hj).image (fun M => M.map f) =
      malFam (exSpec (C.basis j) op) (f ∘ exLab hPI hMF hj) := by
  ext M
  simp only [malOf, malFam, mem_image, mem_union, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨T, hT, rfl⟩, rfl⟩
    · exact Or.inl ⟨x, hx, by rw [map_insert, map_singleton]⟩
    · exact Or.inr ⟨T, hT, by rw [map_eq_image, image_image]⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, by rw [map_insert, map_singleton]⟩
    · exact ⟨_, Or.inr ⟨T, hT, rfl⟩, by rw [map_eq_image, image_image]⟩

end Labels

/-- **The sites of the exRec of `j` read through a family of links** `lk` of its EC gadgets, with
`n` leading EC gadgets, as in `AGP.Compile.exLab`. -/
noncomputable def labWith {Q L : Type} [DecidableEq Q] [DecidableEq L]
    (P : List (L × CSSTower.Op Q)) (j : L) (n : ℕ) (lk : ℕ → Lnk P) (a : ℕ) : Site P :=
  if a < 142 * n then DagExRec.Site.ec (lk (a / 142)) (Fin.ofNat 142 a)
  else if h : a - 142 * n < gadLen (P.lookup j) then DagExRec.Site.gad j ⟨a - 142 * n, h⟩
  else DagExRec.Site.ec (lk (n + (a - 142 * n - gadLen (P.lookup j)) / 142))
    (Fin.ofNat 142 (a - 142 * n - gadLen (P.lookup j)))

/-! ### The circuit at fixed choices -/

section Fix

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L)

/-- **A location of `D` at fixed choices** acts on the qubits renamed along the moves after it. -/
theorem mem_fix_prog {j : D.L} {op : CSSTower.Op D.Q} (hj : (j, op) ∈ D.prog) :
    (j, op.map (D.renAt c j) (Equiv.injective _)) ∈ (D.fix c).prog := by
  obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem hj
  obtain ⟨pre', h⟩ := SelectCircuit.exists_fix_split c hsplit
  have e : D.renAt c j = renSwaps (D.movesOf c ((j, op) :: rest)) :=
    SelectCircuit.renAt_of_split c hsplit
  change _ ∈ D.fixAux c D.prog
  rw [h, e]
  exact List.mem_append_right _ List.mem_cons_self

variable (hS : D.IsSwitched) (hG : D.ChoiceGap)

/-- A link of `D` read back from the circuit at fixed choices. -/
theorem fixLink_symm_val (k : (D.fix c).Link) :
    ((SelectCircuit.fixLink c hS hG).symm k).val = (k.val.1, (D.renAt c k.val.1).symm k.val.2) := by
  have h := SelectCircuit.fixLink_val c hS hG ((SelectCircuit.fixLink c hS hG).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  simp only [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem fixSiteEquiv_symm_ec (k : (D.fix c).Link) (e : Fin 142) :
    (fixSiteEquiv c hS hG).symm (DagExRec.Site.ec k e) =
      DagExRec.Site.ec ((SelectCircuit.fixLink c hS hG).symm k) e := by
  rw [Equiv.symm_apply_eq, fixSiteEquiv_ec, Equiv.apply_symm_apply]

@[simp]
theorem fixSiteEquiv_symm_gad (j : D.L) (g : Fin (gadLen ((D.fix c).prog.lookup j))) :
    (fixSiteEquiv c hS hG).symm (DagExRec.Site.gad j g) =
      DagExRec.Site.gad j (finCongr (gadLen_lookup_fix c j).symm g) := by
  rw [Equiv.symm_apply_eq, fixSiteEquiv_gad]
  rfl

section Lab

variable {j : D.L} {op : CSSTower.Op (D.fix c).Q} (hj : (j, op) ∈ (D.fix c).prog)
  (hPI : (D.fix c).PrepInitAt j) (hMF : (D.fix c).MeasFinalAt j)

/-- **The sites of an exRec at fixed choices read on the sites of `FT(D)`**: the exRec of `j`
read through the links of `D` from which the links of its EC gadgets come. -/
theorem symm_exLab (a : ℕ) :
    (fixSiteEquiv c hS hG).symm (exLab hPI hMF hj a) =
      labWith D.prog j (nIn op) (fun e => (SelectCircuit.fixLink c hS hG).symm
        (exLink hPI hMF hj e)) a := by
  unfold exLab labWith
  by_cases h1 : a < 142 * nIn op
  · simp only [h1, ↓reduceIte, fixSiteEquiv_symm_ec]
  · have hgl : gadLen (D.prog.lookup j) = gadLen ((D.fix c).prog.lookup j) :=
      gadLen_lookup_fix c j
    simp only [h1, ↓reduceIte]
    split
    · rename_i h2
      have h2' : a - 142 * nIn op < gadLen (D.prog.lookup j) := lt_of_lt_of_eq h2 hgl.symm
      simp only [h2', ↓reduceDIte]
      exact (Equiv.symm_apply_eq _).mpr rfl
    · rename_i h2
      have h2' : ¬ a - 142 * nIn op < gadLen (D.prog.lookup j) :=
        fun h => h2 (lt_of_lt_of_eq h hgl)
      simp only [h2', ↓reduceDIte, fixSiteEquiv_symm_ec]
      rw [hgl]
      exact rfl

end Lab

/-- **The links of the EC gadgets of an exRec at two fixed choices** come from the same links of
`D`, when the choices agree on the choice feeding the location, and the location at both fixed
choices is the location of `D` on renamed qubits. -/
theorem symm_exLink_eq (c' : Choice D.Q D.L) {j : D.L} (hj : D.isPlaceholder j = false)
    (hcc : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, ∀ s ∈ g.slot,
      BitTower.nextUse (skel D.prog) x.1 s = some j → c g = c' g)
    {op : CSSTower.Op D.Q} {op₁ : CSSTower.Op (D.fix c).Q} {op₂ : CSSTower.Op (D.fix c').Q}
    (hj₁ : (j, op₁) ∈ (D.fix c).prog) (hj₂ : (j, op₂) ∈ (D.fix c').prog)
    (hPI₁ : (D.fix c).PrepInitAt j) (hMF₁ : (D.fix c).MeasFinalAt j)
    (hPI₂ : (D.fix c').PrepInitAt j) (hMF₂ : (D.fix c').MeasFinalAt j)
    (hn₁ : nIn op₁ = nIn op) (hn₂ : nIn op₂ = nIn op)
    (hm₁ : op₁.isMeas = op.isMeas) (hm₂ : op₂.isMeas = op.isMeas)
    (hb₁ : ∀ t, blkQ ((D.fix c).basis j) op₁ t = D.renAt c j (blkQ (D.basis j) op t))
    (hb₂ : ∀ t, blkQ ((D.fix c').basis j) op₂ t = D.renAt c' j (blkQ (D.basis j) op t))
    (e : ℕ) :
    (SelectCircuit.fixLink c hS hG).symm (exLink hPI₁ hMF₁ hj₁ e) =
      (SelectCircuit.fixLink c' hS hG).symm (exLink hPI₂ hMF₂ hj₂ e) := by
  have hin : ∀ (hp₁ : op₁.isPrep = false) (hp₂ : op₂.isPrep = false) (t : ℕ),
      (SelectCircuit.fixLink c hS hG).symm (inLink hPI₁ hj₁ hp₁ t) =
        (SelectCircuit.fixLink c' hS hG).symm (inLink hPI₂ hj₂ hp₂ t) := by
    intro hp₁ hp₂ t
    have s1 := inLink_spec hPI₁ hj₁ hp₁ t
    have s2 := inLink_spec hPI₂ hj₂ hp₂ t
    refine SelectCircuit.symm_fixLink_eq c hS hG c' hj hcc s1.1 s2.1 ?_
    rw [s1.2, s2.2, hb₁, hb₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold exLink
  by_cases h1 : e < nIn op
  · have h1₁ : e < nIn op₁ := by rwa [hn₁]
    have h1₂ : e < nIn op₂ := by rwa [hn₂]
    simp only [h1₁, h1₂, ↓reduceDIte]
    exact hin (isPrep_false_of_lt_nIn h1₁) (isPrep_false_of_lt_nIn h1₂) e
  · have h1₁ : ¬ e < nIn op₁ := by rwa [hn₁]
    have h1₂ : ¬ e < nIn op₂ := by rwa [hn₂]
    by_cases h2 : op.isMeas = false
    · have h2₁ : op₁.isMeas = false := hm₁.trans h2
      have h2₂ : op₂.isMeas = false := hm₂.trans h2
      simp only [h1₁, h1₂, h2₁, h2₂, ↓reduceDIte]
      apply Subtype.ext
      rw [fixLink_symm_val, fixLink_symm_val]
      have v1 : (outLink hMF₁ hj₁ h2₁ (e - nIn op₁)).val =
          (j, blkQ ((D.fix c).basis j) op₁ (e - nIn op₁)) := rfl
      have v2 : (outLink hMF₂ hj₂ h2₂ (e - nIn op₂)).val =
          (j, blkQ ((D.fix c').basis j) op₂ (e - nIn op₂)) := rfl
      rw [v1, v2]
      simp only
      rw [hb₁, hb₂, hn₁, hn₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    · have h2₁ : ¬ op₁.isMeas = false := by rwa [hm₁]
      have h2₂ : ¬ op₂.isMeas = false := by rwa [hm₂]
      simp only [h1₁, h1₂, h2₁, h2₂, ↓reduceDIte]
      exact hin (isPrep_false_of_isMeas h2₁) (isPrep_false_of_isMeas h2₂) 0

end Fix

/-! ### The simulation at fixed choices and its malignant sets -/

section Mal

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L) (hS : D.IsSwitched)
  (hG : D.ChoiceGap) (hU : D.AttemptsUsed) (hPO : D.PrepInitOrSlot)
  (hMP : D.MeasFinalOrPlaceholder) (hML : D.MeasLast)

/-- **The simulation of `D` at the fixed choices `c` with verified ancillas**: the simulation
`AGP.Compile.psftOn` of `D^c = D.fix c` with the placeholders idle (P. Aliferis, D. Gottesman and
J. Preskill, §8.3). -/
noncomputable def psftFix :
    PSDag.PSFT (D.fix c).wiring ecAnc (gadAnc (D.fix c).prog) (dagRec (D.fix c)) Fault :=
  psftOn (SelectCircuit.isMeasDestructive_fix c hS hG hML) D.isPlaceholder
    (fun _ hj => SelectCircuit.isPrepAt_fix_of_firstUse c hS hG hU hPO hj)
    (fun _ hj => SelectCircuit.isMeasAt_fix_of_nextUse c hS hG hMP hj)
    (fun _ hj => SelectCircuit.idle_fix c hS hG hj)

open scoped Classical in
/-- **The malignant sets of `D` at the fixed choices `c`**, read on the sites of `FT(D)`. -/
noncomputable def pullFam (j : D.L) : Finset (Finset (Site D.prog)) :=
  ((psftFix c hS hG hU hPO hMP hML).mal j).image
    fun M => M.map (fixSiteEquiv c hS hG).symm.toEmbedding

/-- A placeholder has no malignant set. -/
theorem pullFam_of_isPlaceholder {j : D.L} (hj : D.isPlaceholder j = true) :
    pullFam c hS hG hU hPO hMP hML j = ∅ := by
  have h : (psftFix c hS hG hU hPO hMP hML).mal j = ∅ := by
    simp only [psftFix, psftOn, malOn, hj, ↓reduceDIte]
  rw [pullFam, h, image_empty]

/-- **The malignant sets of a location that is not a placeholder at fixed choices** are those of
its exRec in `FT(D^c)`. -/
theorem psftFix_mal_eq {j : D.L} (hj : D.isPlaceholder j = false) {op : CSSTower.Op D.Q}
    (hx : (j, op) ∈ D.prog) :
    (psftFix c hS hG hU hPO hMP hML).mal j =
      malOf (SelectCircuit.isPrepAt_fix_of_firstUse c hS hG hU hPO hj)
        (SelectCircuit.isMeasAt_fix_of_nextUse c hS hG hMP hj) (mem_fix_prog c hx) :=
  (malOn_of_eq_false (C := D.fix c) D.isPlaceholder _ _ hj).trans (mal_eq _ _ _)

/-- **The malignant sets of a location that is not a placeholder at fixed choices**: those of
the certificate of its exRec read through the links of `D` its EC gadgets come from. -/
theorem pullFam_eq_malFam {j : D.L} (hj : D.isPlaceholder j = false) {op : CSSTower.Op D.Q}
    (hx : (j, op) ∈ D.prog) :
    pullFam c hS hG hU hPO hMP hML j = malFam (exSpec (D.basis j) op)
      (labWith D.prog j (nIn op) fun e => (SelectCircuit.fixLink c hS hG).symm
        (exLink (SelectCircuit.isPrepAt_fix_of_firstUse c hS hG hU hPO hj)
          (SelectCircuit.isMeasAt_fix_of_nextUse c hS hG hMP hj) (mem_fix_prog c hx) e)) := by
  rw [pullFam, psftFix_mal_eq c hS hG hU hPO hMP hML hj hx]
  refine (image_map_malOf (C := D.fix c) (j := j) _ _ (mem_fix_prog c hx) _).trans ?_
  congr 1
  · exact exSpec_map _ _ _ op
  · funext a
    refine (symm_exLab c hS hG _ _ _ a).trans ?_
    congr 1
    exact nIn_map _ _ op

/-- **The malignant sets at two fixed choices agreeing on the choice feeding a location** are the
same. -/
theorem pullFam_eq (c' : Choice D.Q D.L) (j : D.L)
    (hcc : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, ∀ s ∈ g.slot,
      BitTower.nextUse (skel D.prog) x.1 s = some j → c g = c' g) :
    pullFam c hS hG hU hPO hMP hML j = pullFam c' hS hG hU hPO hMP hML j := by
  cases hj : D.isPlaceholder j
  · obtain ⟨op, hx⟩ : ∃ op, (j, op) ∈ D.prog := by
      obtain ⟨⟨j', op⟩, hx, e⟩ := List.mem_map.mp (D.complete j)
      simp only at e
      subst e
      exact ⟨op, hx⟩
    rw [pullFam_eq_malFam c hS hG hU hPO hMP hML hj hx,
      pullFam_eq_malFam c' hS hG hU hPO hMP hML hj hx]
    congr 2
    funext e
    exact symm_exLink_eq c hS hG c' hj hcc _ _ _ _ _ _ (nIn_map _ _ op) (nIn_map _ _ op)
      (Op.isMeas_map _ _ op) (Op.isMeas_map _ _ op) (blkQ_map _ _ _ op)
      (blkQ_map _ _ _ op) e
  · rw [pullFam_of_isPlaceholder c hS hG hU hPO hMP hML hj,
      pullFam_of_isPlaceholder c' hS hG hU hPO hMP hML hj]

/-- **At a location fed by no choice the malignant sets do not depend on the choices.** -/
theorem pullFam_eq_of_not_feed (c' : Choice D.Q D.L) {j : D.L}
    (h : ¬ ∃ x ∈ D.prog, ∃ g ∈ D.sel x.1, ∃ s ∈ g.slot,
      BitTower.nextUse (skel D.prog) x.1 s = some j) :
    pullFam c hS hG hU hPO hMP hML j = pullFam c' hS hG hU hPO hMP hML j :=
  pullFam_eq c hS hG hU hPO hMP hML c' j fun x hx g hg s hs hsj =>
    absurd ⟨x, hx, g, hg, s, hs, hsj⟩ h

open scoped Classical in
/-- **At a switch the malignant sets depend only on the attempt taken by the choice feeding
it.** -/
theorem pullFam_eq_update (c₀ : Choice D.Q D.L) {pre rest : List (D.L × CSSTower.Op D.Q)}
    {x : D.L × CSSTower.Op D.Q} (hsplit : D.prog = pre ++ x :: rest) {g : Select D.Q D.L}
    (hg : g ∈ D.sel x.1) {s : D.Q} (hs : s ∈ g.slot) {j : D.L}
    (hsj : BitTower.nextUse (skel D.prog) x.1 s = some j) :
    pullFam c hS hG hU hPO hMP hML j =
      pullFam (Function.update c₀ g (c g)) hS hG hU hPO hMP hML j := by
  refine pullFam_eq c hS hG hU hPO hMP hML _ j fun x' hx' g' hg' s' hs' hsj' => ?_
  obtain ⟨-, -, rfl⟩ := SelectCircuit.feed_eq hS hG hsplit hg hs hsj hx' hg' hs' hsj'
  rw [Function.update_self]

open scoped Classical in
/-- **The malignant sets of a location of `D`** in its simulation with verified ancillas: those of
its exRec at all fixed choices, read on the sites of `FT(D)`. -/
noncomputable def malU (j : D.L) : Finset (Finset (Site D.prog)) :=
  univ.filter fun M => ∃ c : Choice D.Q D.L, M ∈ pullFam c hS hG hU hPO hMP hML j

/-- The malignant sets at fixed choices are malignant sets of `D`. -/
theorem map_mem_malU {j : D.L} {M : Finset (Site (D.fix c).prog)}
    (hM : M ∈ (psftFix c hS hG hU hPO hMP hML).mal j) :
    M.map (fixSiteEquiv c hS hG).symm.toEmbedding ∈ malU hS hG hU hPO hMP hML j := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, c, mem_image_of_mem _ hM⟩

/-- A malignant set of `D` is not empty. -/
theorem empty_notMem_malU (j : D.L) : ∅ ∉ malU hS hG hU hPO hMP hML j := by
  classical
  intro h
  obtain ⟨c, hc⟩ := (mem_filter.mp h).2
  obtain ⟨M, hM, e⟩ := mem_image.mp hc
  rw [map_eq_empty] at e
  subst e
  exact (psftFix c hS hG hU hPO hMP hML).mal_ne j hM

end Mal

end Compile

end AGP
