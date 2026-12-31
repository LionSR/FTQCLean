/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Univ157Encoder
import FTQCLean.FT.Hamiltonian.Univ157RegDecoder

/-!
# The decoder of the injection encoders

A level of the tower of a universal circuit is the simulation of a circuit `E` with a register,
preceded by the injection encoders of the register blocks (`MInj.preCat`, `MInj.injPre`). Without
faults the encoders give a multiple of the encoded state of the register. The operators of a
faulty encoder act on its block, and there is an operator on the block that maps the codeword
states to the states after the encoder. It commutes with the locations before the transversal
wait of the first location on the register qubit, so it is a fault of the seven sites of this wait
(`MInj.phiS`). Hence the fault runs of the level are combinations of fault runs of the simulation
of `E` from the encoded state, and the linear map that reads the cells of the encoders as junk is
a decoder (`QHam.isRegDecoder_inject`).

## Main statements

* `QHam.runR_local_le`: an operator on qubits whose first locations are faulty waits can be moved
  into the fault path.
* `QHam.isRegDecoder_inject`.
* `QHam.exists_injectDecoder`: Lemma 15.7 for one level with the injection encoders.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (magic state injection) and Lemma 15.7 (p. 312), eqs. (15.63) and (15.67).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

/-! ### Moving an operator to the first waits of its qubits -/

section Move

variable {D : STower.Circuit Out} {Φ : Finset D.L}

/-- It is enough to compare the fault runs. -/
theorem runR_le {x y : (D.Q → F2) → ℂ}
    (h : ∀ M ∈ Frames D Φ, runF (cfgOf x) D.prog M ∈ runR D Φ y) : runR D Φ x ≤ runR D Φ y :=
  Submodule.span_le.mpr fun _ ⟨M, hM, e⟩ => e ▸ h M hM

/-- The span of the fault runs from a multiple of a state. -/
theorem runR_smul_le (c : ℂ) (x : (D.Q → F2) → ℂ) : runR D Φ (c • x) ≤ runR D Φ x := by
  refine runR_le fun M hM => ?_
  have h1 : runF (cfgOf (c • x)) D.prog M = c • runF (cfgOf x) D.prog M := funext fun p => by
    rw [runF_circuit_apply, Pi.smul_apply, runF_circuit_apply, mulVec_smul]
    rfl
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, hM, rfl⟩)

/-- **An operator on one qubit whose first location is a faulty wait** can be moved into the fault
path. -/
theorem runR_wait_le {q : D.Q} {s : D.L} (hq : FirstOn q s D.prog) (hs : s ∈ Φ)
    {A : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hA : IsLocalMat {q} A) (x : (D.Q → F2) → ℂ) :
    runR D Φ (A *ᵥ x) ≤ runR D Φ x := by
  classical
  refine runR_le fun M hM => ?_
  obtain ⟨P1, P2, hP, hP1⟩ := hq
  have hnd := D.nodup
  rw [hP, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
  have hs1 : ∀ y ∈ P1, y.1 ≠ s := fun y hy e =>
    hnd.2.2 _ (List.mem_map_of_mem hy) _ List.mem_cons_self e
  have hs2 : ∀ y ∈ P2, y.1 ≠ s := fun y hy e => 
    hnd.2.1.1 (List.mem_map.mpr ⟨y, hy, e⟩)
  set M' := Function.update M s fun b => M s b * A with hM'
  have hloc : ∀ y ∈ D.prog, ∀ b, IsLocalMat (opSupp y.2) (M y.1 b) := fun y hy b =>
    (frames_mono D (subset_univ Φ) hM y hy).2 (mem_univ _) b
  have hmem : M' ∈ Frames D Φ := fun y hy => by
    by_cases hys : y.1 = s
    · have hy' : y = (s, .wait q) := by
        have hsP : (s, Op.wait q) ∈ D.prog := by simp [hP]
        exact List.inj_on_of_nodup_map D.nodup hy hsP hys
      subst hy'
      refine ⟨fun h => absurd hs h, fun _ b => ?_⟩
      rw [hM', Function.update_self]
      exact (hloc _ hy b).mul hA
    · rw [hM', Function.update_of_ne hys]
      exact hM y hy
  have h1 : runF (cfgOf (A *ᵥ x)) D.prog M = runF (cfgOf x) D.prog M' := funext fun p => by
    rw [runF_circuit_apply, runF_circuit_apply, mulVec_mulVec]
    refine congrArg (fun K => (K *ᵥ x) p.2) ?_
    have e1 : nprod M' P1 p.1 = nprod M P1 p.1 := foldl_congr_mem (fun y hy K => by
      rw [hM', Function.update_of_ne (hs1 y hy)]) _
    have e2 : nprod M' P2 p.1 = nprod M P2 p.1 := foldl_congr_mem (fun y hy K => by
      rw [hM', Function.update_of_ne (hs2 y hy)]) _
    have e3 : Commute A (nprod M P1 p.1) := by
      refine commute_nprod (fun y hy t => ?_) _
      refine hA.commute (hloc y (hP ▸ List.mem_append_left _ hy) t) ?_
      rw [disjoint_singleton_left, mem_opSupp_iff_mem_supp]
      exact hP1 y hy
    rw [hP, nprod_append, nprod_append, nprod_cons, nprod_cons, e1, e2, hM',
      Function.update_self, Matrix.mul_assoc, ← e3.eq]
    simp only [Matrix.mul_assoc]
  rw [h1]
  exact Submodule.subset_span ⟨M', hmem, rfl⟩

/-- **An operator on qubits whose first locations are faulty waits** can be moved into the fault
path. -/
theorem runR_local_le {S : Finset D.Q} (hS : ∀ q ∈ S, ∃ s ∈ Φ, FirstOn q s D.prog)
    {A : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hA : IsLocalMat S A) (x : (D.Q → F2) → ℂ) :
    runR D Φ (A *ᵥ x) ≤ runR D Φ x := by
  classical
  have key : ∀ (S : Finset D.Q), (∀ q ∈ S, ∃ s ∈ Φ, FirstOn q s D.prog) →
      ∀ a ∈ supF S, ∀ b ∈ supF S, ∀ x, runR D Φ (pmat a b *ᵥ x) ≤ runR D Φ x := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _ a ha b hb x
      rw [funext fun q => mem_supF.mp ha q (notMem_empty q),
        funext fun q => mem_supF.mp hb q (notMem_empty q)]
      change runR D Φ (pmat (0 : D.Q → F2) 0 *ᵥ x) ≤ _
      rw [pmat_zero_zero, one_mulVec]
    | insert q S hqS ih =>
      intro h a ha b hb x
      obtain ⟨s, hs, hsq⟩ := h q (mem_insert_self q S)
      have hsp : ∀ c ∈ supF (insert q S), Function.update c q 0 ∈ supF S ∧
          c = Pi.single q (c q) + Function.update c q 0 := by
        intro c hc
        refine ⟨mem_supF.mpr fun q' hq' => ?_, funext fun q' => ?_⟩
        · by_cases hqq : q' = q
          · rw [hqq, Function.update_self]
          · rw [Function.update_of_ne hqq]
            exact mem_supF.mp hc q' fun h => (mem_insert.mp h).elim hqq hq'
        · by_cases hqq : q' = q
          · subst hqq
            rw [Pi.add_apply, Pi.single_eq_same, Function.update_self, add_zero]
          · rw [Pi.add_apply, Pi.single_eq_of_ne hqq, Function.update_of_ne hqq, zero_add]
      obtain ⟨ha1, ha2⟩ := hsp a ha
      obtain ⟨hb1, hb2⟩ := hsp b hb
      have h1 := CSSTower.pmat_mul_pmat (Pi.single q (a q)) (Pi.single q (b q))
        (Function.update a q 0)
        (Function.update b q 0)
      rw [← ha2, ← hb2] at h1
      have h2 : pmat a b = F2.sign ℂ (Pi.single q (b q) ⬝ᵥ Function.update a q 0) •
          (pmat (Pi.single q (a q)) (Pi.single q (b q)) *
            pmat (Function.update a q 0) (Function.update b q 0)) := by
        rw [h1, smul_smul, F2.sign_mul_self, one_smul]
      rw [h2, smul_mulVec, ← mulVec_mulVec]
      refine (runR_smul_le _ _).trans ((runR_wait_le hsq hs ?_ _).trans
        (ih (fun q' hq' => h q' (mem_insert_of_mem hq')) _ ha1 _ hb1 x))
      exact isLocalMat_pmat (single_mem_supF q _ (mem_singleton_self q))
        (single_mem_supF q _ (mem_singleton_self q))
  refine runR_le fun M hM => ?_
  let T : Matrix (D.Q → F2) (D.Q → F2) ℂ →ₗ[ℂ] (Cfg D.L D.Q → ℂ) :=
    { toFun := fun A => runF (cfgOf (A *ᵥ x)) D.prog M
      map_add' := fun A A' => funext fun p => by
        simp only [Pi.add_apply, runF_circuit_apply, add_mulVec, mulVec_add]
      map_smul' := fun c A => funext fun p => by
        simp only [Pi.smul_apply, runF_circuit_apply, smul_mulVec, mulVec_smul, RingHom.id_apply] }
  refine (Submodule.span_le (p := (runR D Φ x).comap T)).mpr ?_ (mem_span_pmat hA)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact key S hS a ha b hb x (Submodule.subset_span ⟨M, hM, rfl⟩)

end Move

/-! ### The states before and after the encoders -/

section States

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- A combination of functions at a point. -/
theorem sum_smul_apply {X S : Type} [Fintype S] (c : S → ℂ) (f : S → X → ℂ) (y : X) :
    (∑ x, c x • f x) y = ∑ x, c x * f x y := by
  rw [Finset.sum_apply]
  rfl

/-- The indicators of equivalent conditions agree, for all decision procedures. -/
theorem ite_congr_iff {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : p ↔ q) :
    (@ite ℂ p ip 1 0) = @ite ℂ q iq 1 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.mpr hq)]

/-- The data blocks of the register. -/
abbrev regD (E : STower.Circuit Out) (ι : R → E.Q) (r : R) : BN E.Q E.L (Lnk E.prog) :=
  dB E (ι r)

/-- The positions of the register blocks in the simulation of `E`. -/
def posR (E : STower.Circuit Out) (ι : R → E.Q) (r : R) : Fin 7 → (sft E).Q := posB (regD E ι) r

omit [Fintype R] [DecidableEq R] in
theorem posR_injective (r : R) : Function.Injective (posR E ι r) := posB_injective r

/-- A product state on the register blocks of the simulation of `E`. -/
noncomputable def regSt (E : STower.Circuit Out) (ι : R → E.Q) (w : R → V7 → ℂ) :
    ((sft E).Q → F2) → ℂ := prodSt (regD E ι) w

/-- An operator on a register block acts on the factor of the block. -/
theorem liftM_mulVec_regSt (hι : Function.Injective ι) (r : R) (A : Matrix V7 V7 ℂ)
    (w : R → V7 → ℂ) :
    liftM (posR E ι r) A *ᵥ regSt E ι w = regSt E ι (Function.update w r (A *ᵥ w r)) :=
  liftM_mulVec_prodSt (fun _ _ h => hι (Sum.inl_injective h)) r A w

/-- The encoded state of the register as a combination of product states. -/
theorem encI_eq (φ : (R → F2) → ℂ) : encI E ι φ =
    ∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) • regSt E ι fun r => indW (cwC (x r)) := by
  classical
  funext y
  refine Eq.trans ?_ (sum_smul_apply _ _ y).symm
  refine sum_congr rfl fun x _ => congrArg (φ _ * ·) ?_
  refine Eq.trans ?_ (prodSt_indW (ι := regD E ι) (fun r => cwC (x r)) y).symm
  refine ite_congr_iff (and_comm.trans (and_congr
    (forall_congr' fun b => imp_congr Iff.rfl wdB_eq_zero) (forall_congr' fun r => ?_)))
  exact (decide_eq_true_iff (p := Exact (fun i => boolOf (y (regD E ι r, i))) (x r))).symm

/-- The state of the register at the inputs of the encoders as a combination of product states. -/
theorem inpR_eq (hι : Function.Injective ι) (φ : (R → F2) → ℂ) : inpR (injQ E ι) φ =
    ∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) • regSt E ι fun r => indW (inC (x r)) := by
  classical
  funext y
  refine Eq.trans ?_ (sum_smul_apply _ _ y).symm
  have h1 : ∀ t : R → F2, isoM (injQ E ι) y t * φ t =
      φ t * if y = ext (injQ E ι) t then 1 else 0 := fun t => mul_comm _ _
  change ∑ t, isoM (injQ E ι) y t * φ t = _
  simp only [h1]
  refine (sum_bits fun t => φ t * if y = ext (injQ E ι) t then 1 else 0).symm.trans ?_
  refine sum_congr rfl fun x _ => congrArg (φ _ * ·) ?_
  refine Eq.trans ?_ (prodSt_indW (ι := regD E ι) (fun r => inC (x r)) y).symm
  refine if_congr ?_ rfl rfl
  have hQ := injQ_injective (C := E) hι
  constructor
  · rintro rfl
    refine ⟨fun b hb i => ext_off _ fun ⟨r, hr⟩ => hb ⟨r, congrArg Prod.fst hr⟩, fun r => ?_⟩
    refine decide_eq_true (funext fun i => ?_)
    by_cases hi : i = 2
    · subst hi
      rw [Pi.single_eq_same]
      exact congrFun (ext_comp hQ fun r => F2.ofBool (x r)) r
    · rw [Pi.single_eq_of_ne hi]
      exact ext_off _ fun ⟨r', hr'⟩ => hi (congrArg Prod.snd hr').symm
  · rintro ⟨h2, h3⟩
    have h4 : ∀ r i, y (regD E ι r, i) = (Pi.single 2 (F2.ofBool (x r)) : Fin 7 → F2) i :=
      fun r i =>
      congrFun (of_decide_eq_true (h3 r)) i
    refine (eq_iff_agree (e := injQ E ι) _ _).mpr ⟨fun ⟨b, i⟩ hz => ?_, funext fun r => ?_⟩
    · refine Eq.trans ?_ (ext_off _ hz).symm
      by_cases hb : b ∈ Set.range (regD E ι)
      · obtain ⟨r, rfl⟩ := hb
        rw [h4, Pi.single_eq_of_ne]
        rintro rfl
        exact hz ⟨r, rfl⟩
      · exact h2 b hb i
    · refine ((h4 r 2).trans (Pi.single_eq_same _ _)).trans ?_
      exact (congrFun (ext_comp hQ fun r => F2.ofBool (x r)) r).symm

/-- **The state after the encoders** can be replaced by the encoded state of the register: the
operator of an encoder without faults is a scalar, and that of a faulty encoder acts on qubits
whose first locations are faulty waits. -/
theorem runR_blockOps_le (hι : Function.Injective ι) {Φ : Finset (sft E).L}
    (L : R → Matrix V7 V7 ℂ)
    (hL : ∀ r, (∃ a : ℂ, L r = a • 1) ∨
      ∀ i, ∃ s ∈ Φ, FirstOn ((regD E ι r, i) : (sft E).Q) s (sft E).prog)
    (φ : (R → F2) → ℂ) : ∀ rs : List R, rs.Nodup →
      runR (sft E) Φ (∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) • regSt E ι fun r =>
        if r ∈ rs then L r *ᵥ indW (cwC (x r)) else indW (cwC (x r))) ≤
      runR (sft E) Φ (encI E ι φ) := by
  intro rs
  induction rs with
  | nil =>
    intro _
    rw [encI_eq]
    simp only [List.not_mem_nil, ite_false]
    exact le_refl _
  | cons r rs ih =>
    intro hnd
    obtain ⟨hr, hnd⟩ := List.nodup_cons.mp hnd
    have h1 : (∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) • regSt E ι fun r' =>
        if r' ∈ r :: rs then L r' *ᵥ indW (cwC (x r')) else indW (cwC (x r'))) =
        liftM (posR E ι r) (L r) *ᵥ
          ∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) • regSt E ι fun r' =>
            if r' ∈ rs then L r' *ᵥ indW (cwC (x r')) else indW (cwC (x r')) := by
      rw [mulVec_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mulVec_smul, liftM_mulVec_regSt hι]
      refine congrArg (fun w => φ _ • regSt E ι w) (funext fun r' => ?_)
      by_cases hrr : r' = r
      · subst hrr
        rw [Function.update_self, ite_eq_right hr, ite_eq_left List.mem_cons_self]
      · rw [Function.update_of_ne hrr]
        exact if_congr (List.mem_cons.trans (or_iff_right hrr)) rfl rfl
    refine (le_of_eq (congrArg (runR (sft E) Φ) h1)).trans (le_trans ?_ (ih hnd))
    rcases hL r with ⟨a, ha⟩ | hw
    · rw [ha, liftM_smul, liftM_one, smul_mulVec, one_mulVec]
      exact runR_smul_le _ _
    · refine runR_local_le (S := univ.image (posR E ι r)) (fun q hq => ?_) ?_ _
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hq
        exact hw i
      · refine isLocalMat_liftM (S := univ) ⟨fun x y ⟨q, hq, _⟩ =>
          absurd (mem_univ q) hq, fun x y z hz => ?_⟩
        rw [show z = 0 from funext fun q => hz q (mem_univ q), add_zero, add_zero]

end States

/-! ### The decoder of the encoders -/

section Decoder

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- The product of the location operators along a program with moved labels. -/
theorem nprod_mapFst {L L' Q : Type} [Fintype Q] [DecidableEq Q] (f : L → L')
    (N : L' → Bool → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × CSSTower.Op Q))
    (s : L' → Bool) :
    nprod N (P.map fun x => (f x.1, x.2)) s = nprod (fun l => N (f l)) P fun l => s (f l) :=
  List.foldl_map

/-- **The state after the encoders** with the faults of a fault path: up to operators on the blocks
of the faulty encoders and scalars it is the encoded state of the register. -/
theorem exists_blockOps (hι : Function.Injective ι) {wl : R → E.L}
    (hwl : ∀ r, FirstOn (ι r) (wl r) E.prog)
    {Φ : Finset (preCat (sft E) (injPre E ι)).L}
    {M : (preCat (sft E) (injPre E ι)).L → Bool →
      Matrix ((sft E).Q → F2) ((sft E).Q → F2) ℂ}
    (hM : M ∈ Frames (preCat (sft E) (injPre E ι)) Φ) (c : R × Fin 18 → Bool) :
    ∃ L : R → Matrix V7 V7 ℂ,
      (∀ r, (∃ a : ℂ, L r = a • 1) ∨ ∀ i, ∃ s ∈ phiS E wl Φ,
        FirstOn ((regD E ι r, i) : (sft E).Q) s (sft E).prog) ∧
      ∀ φ, nprod (fun l => M (Sum.inl l)) (injPre E ι).prog c *ᵥ inpR (injQ E ι) φ =
        ∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) • regSt E ι fun r =>
          if r ∈ (univ : Finset R).toList then L r *ᵥ indW (cwC (x r))
          else indW (cwC (x r)) := by
  classical
  have hd : Function.Injective (regD E ι) := fun _ _ h => hι (Sum.inl_injective h)
  set K : R → Fin 18 → Bool → Matrix V7 V7 ℂ := fun r k b =>
    restrM (posR E ι r) (M (Sum.inl (r, k)) b) with hK
  have hmem : ∀ r, ∀ x ∈ encProg, ((Sum.inl (r, x.1), x.2.map (posR E ι r)
      (posR_injective r)) : (preCat (sft E) (injPre E ι)).L × Op (sft E).Q) ∈
        (preCat (sft E) (injPre E ι)).prog := fun r x hx => by
    refine List.mem_append_left _ (List.mem_map.mpr ⟨((r, x.1), x.2.map (posR E ι r)
      (posR_injective r)), ?_, rfl⟩)
    refine List.mem_flatMap.mpr ⟨r, mem_toList.mpr (mem_univ r), ?_⟩
    rw [eblock_eq]
    exact (mem_mapP _).mpr ⟨x, hx, rfl⟩
  have hN : ∀ r k b, M (Sum.inl (r, k)) b = liftM (posR E ι r) (K r k b) := by
    intro r k b
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (encProg_complete k)
    have h1 := (frames_mono _ (subset_univ _) hM _ (hmem r x hx)).2 (mem_univ _) b
    exact (liftM_restrM (posR_injective r) (opSupp_map (posR_injective r) x.2 ▸ h1)).symm
  have key : ∀ r, ∃ L : Matrix V7 V7 ℂ, ((∃ a : ℂ, L = a • 1) ∨ ∀ i, ∃ s ∈ phiS E wl Φ,
        FirstOn ((regD E ι r, i) : (sft E).Q) s (sft E).prog) ∧
      ∀ x, nprod (K r) encProg (fun k => c (r, k)) *ᵥ indW (inC x) = L *ᵥ indW (cwC x) := by
    intro r
    by_cases hr : ∃ k, Sum.inl (r, k) ∈ Φ
    · obtain ⟨k, hk⟩ := hr
      obtain ⟨L, hL⟩ := exists_blockOp fun x =>
        nprod (K r) encProg (fun k => c (r, k)) *ᵥ indW (inC x)
      exact ⟨L, Or.inr fun i => ⟨_, mem_phiS_of_wait hk i, firstOn_ft (hwl r) i⟩,
        fun x => (hL x).symm⟩
    · have hKr : ∀ x ∈ encProg, K r x.1 = encK x := fun x hx => funext fun b => by
        have h1 := (hM _ (hmem r x hx)).1 fun h => hr ⟨x.1, h⟩
        have h2 : M (Sum.inl (r, x.1)) b = liftM (posR E ι r) (encK x b) :=
          (congrFun h1 b).trans (skraus_map (posR_injective r) _ _ _ _ x.2 b)
        change restrM _ (M (Sum.inl (r, x.1)) b) = _
        rw [h2]
        exact restrM_liftM (posR_injective r) _
      obtain ⟨a, ha⟩ := nprod_encProg hKr fun k => c (r, k)
      refine ⟨a • 1, Or.inl ⟨a, rfl⟩, fun x => (ha x).trans ?_⟩
      rw [smul_mulVec, one_mulVec]
  choose L hL1 hL2 using key
  refine ⟨L, hL1, fun φ => ?_⟩
  rw [inpR_eq hι, mulVec_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec_smul]
  refine congrArg (φ _ • ·) ?_
  refine (nprod_eblocks hd K hN c _ _ (nodup_toList _)).trans ?_
  refine congrArg (regSt E ι) (funext fun r => ?_)
  rw [ite_eq_left (mem_toList.mpr (mem_univ r)), ite_eq_left (mem_toList.mpr (mem_univ r))]
  exact hL2 r (x r)

variable (E ι) in
/-- The linear map that reads the cells of the encoders as junk. -/
def injectDec : (Cfg (preCat (sft E) (injPre E ι)).L (preCat (sft E) (injPre E ι)).Q → ℂ) →ₗ[ℂ]
    (Cfg (sft E).L (sft E).Q × (R × Fin 18 → Bool) → ℂ) where
  toFun ξ q := ξ (Sum.elim q.2 q.1.1, q.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The record of a program with a prefix at the labels of the program. -/
theorem regRec_append_inr {L L' Q : Type} [DecidableEq L] [DecidableEq L']
    (P : List (L × CSSTower.Op Q)) (P' : List (L' × CSSTower.Op Q)) (s : L ⊕ L' → Bool)
    (l : L') :
    regRec (P.map (fun x => ((Sum.inl x.1 : L ⊕ L'), x.2)) ++
      P'.map fun x => ((Sum.inr x.1 : L ⊕ L'), x.2)) s (Sum.inr l) =
      regRec P' (fun l => s (Sum.inr l)) l := by
  rw [Bool.eq_iff_iff, regRec_eq_true_iff, regRec_eq_true_iff]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxl, hq⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact absurd hxl Sum.inl_ne_inr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨y, hy, Sum.inr_injective hxl, hq⟩
  · rintro ⟨y, hy, rfl, hq⟩
    exact ⟨(Sum.inr y.1, y.2), List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), rfl, hq⟩

variable (E ι) in
/-- The configurations of the simulation of `E` with the cells of the encoders are the
configurations of the level. -/
def injectEquiv : Cfg (sft E).L (sft E).Q × (R × Fin 18 → Bool) ≃
    Cfg (preCat (sft E) (injPre E ι)).L (preCat (sft E) (injPre E ι)).Q where
  toFun q := (Sum.elim q.2 q.1.1, q.1.2)
  invFun p := ((fun l => p.1 (Sum.inr l), p.2), fun l => p.1 (Sum.inl l))
  left_inv _ := rfl
  right_inv p := Prod.ext (funext fun l => by rcases l with l | l <;> rfl) rfl

/-- **The decoder of the injection encoders** (Gottesman, Section 13.2 with Lemma 15.7): for every
state `φ` of the register, the fault runs on `Φ` of the simulation of `E` with the encoders are
fault runs of the simulation of `E` from the encoded state, with the faults of `Φ` on the
simulation and those of the seven sites of the first wait on every register qubit whose encoder has
a faulty location. -/
theorem isRegDecoder_inject (hι : Function.Injective ι) {wl : R → E.L}
    (hwl : ∀ r, FirstOn (ι r) (wl r) E.prog) :
    IsRegDecoder (preCat (sft E) (injPre E ι)) (sft E) (inpR (injQ E ι)) (encI E ι)
      (phiS E wl) (fun r l => r (Sum.inr l)) (R × Fin 18 → Bool) (injectDec E ι) := by
  classical
  refine ⟨⟨fun ξ ξ' => ?_, fun p q hq => ?_⟩, fun φ Φ ξ hξ => ?_⟩
  · exact Equiv.sum_comp (injectEquiv E ι) fun p => star (ξ p) * ξ' p
  · have h1 : injectEquiv E ι q = p := by
      by_contra hne
      exact hq (Pi.single_eq_of_ne hne 1)
    subst h1
    exact funext fun l => 
      (regRec_append_inr (injPre E ι).prog (sft E).prog (injectEquiv E ι q).1 l).symm
  · refine mem_slices_of_frames (F := preCat (sft E) (injPre E ι)) (E := sft E)
      (Dec := injectDec E ι) (fun M hM c => ?_) hξ
    obtain ⟨L, hL, hψ⟩ := exists_blockOps hι hwl hM c
    set M2 : (sft E).L → Bool → Matrix ((sft E).Q → F2) ((sft E).Q → F2) ℂ :=
      fun l => M (Sum.inr l) with hM2
    have hM2m : M2 ∈ Frames (sft E) (phiS E wl Φ) := fun x hx => by
      have hx' : ((Sum.inr x.1, x.2) : (preCat (sft E) (injPre E ι)).L × Op (sft E).Q) ∈
          (preCat (sft E) (injPre E ι)).prog :=
        List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact ⟨fun h => (hM _ hx').1 fun h' => h (mem_phiS_of_inr h'),
        fun _ => (frames_mono _ (subset_univ _) hM _ hx').2 (mem_univ _)⟩
    have key : (fun y => injectDec E ι (runF (cfgOf (inpR (injQ E ι) φ))
        (preCat (sft E) (injPre E ι)).prog M) (y, c)) =
        runF (cfgOf (nprod (fun l => M (Sum.inl l)) (injPre E ι).prog c *ᵥ inpR (injQ E ι) φ))
          (sft E).prog M2 := by
      funext y
      refine Eq.trans ?_ (runF_circuit_apply (sft E) _ M2 y).symm
      refine (runF_circuit_apply (preCat (sft E) (injPre E ι)) _ M
        (Sum.elim c y.1, y.2)).trans ?_
      refine Eq.trans ?_ (congrFun (mulVec_mulVec _ _ _).symm y.2)
      refine congrArg (fun K => (K *ᵥ inpR (injQ E ι) φ) y.2) ?_
      refine (nprod_append M _ _ _).trans ?_
      exact congrArg₂ (· * ·) (nprod_mapFst Sum.inr M (sft E).prog (Sum.elim c y.1))
        (nprod_mapFst Sum.inl M (injPre E ι).prog (Sum.elim c y.1))
    rw [key]
    refine runR_blockOps_le hι L hL φ _ (nodup_toList univ) ?_
    rw [← hψ φ]
    exact Submodule.subset_span ⟨M2, hM2m, rfl⟩

/-- **Lemma 15.7 for one level with injected magic states, one decoder for all fault paths and all
states of the register** (Gottesman, p. 312, eqs. (15.63) and (15.67), with Section 13.2): if every
location of `E` acts on the register `ι` or on prepared qubits and the first location on every
register qubit is a wait, there is an isometry with junk that maps the fault runs of the simulation
of `E` with the injection encoders, from every state `φ` of the register at the inputs of the
encoders, to combinations of fault runs of `E` from the state `φ`, with faults at the bad locations
only. -/
theorem exists_injectDecoder (hι : Function.Injective ι) (h : PrepFirstS (Set.range ι) E.prog)
    {wl : R → E.L} (hwl : ∀ r, FirstOn (ι r) (wl r) E.prog) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (preCat (sft E) (injPre E ι)).L (preCat (sft E) (injPre E ι)).Q → ℂ) →ₗ[ℂ]
        (Cfg E.L E.Q × J → ℂ)),
      IsRegDecoder (preCat (sft E) (injPre E ι)) E (inpR (injQ E ι)) (inpR ι)
        (fun Φ => badX E.nodup (phiS E wl Φ))
        (fun r => regRec E.prog (decRecS E.prog E.had E.ph E.basis false fun l => r (Sum.inr l)))
        J Dec := by
  obtain ⟨J, hJ, D, hD⟩ := exists_regDecoder_sft hι h
  exact ⟨_, inferInstance, _, (isRegDecoder_inject hι hwl).comp hD⟩

end Decoder

end QHam
