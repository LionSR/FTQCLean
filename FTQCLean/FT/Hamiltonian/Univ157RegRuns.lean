/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Univ157Register
import FTQCLean.FT.Hamiltonian.Univ157PrefixState
import FTQCLean.FT.LineCP5.RandomGadget

/-!
# Fault runs of a circuit at the end of another

Let the circuit `B` be the end of the circuit `F` (`QHam.IsCTail`). A fault run of `B` from a
state of its qubits is a part of a fault run of `F` with its waiting steps in which the prefix
and the waits have no faults (`QHam.runC_gluM`). This is used for the simulation `B` of a circuit
with a register and the simulation `F` of its reference circuit (`QHam.isCTail_refS`).

## Main definitions

* `QHam.IsCTail`: a circuit at the end of another.
* `QHam.gluM`: the location operators of `F` given by those of `B`.

## Main statements

* `QHam.gluM_mem_frames`, `QHam.badW_image`: the fault path and its bad locations.
* `QHam.runC_gluM`: the run of `F` given by that of `B`.
* `QHam.isCTail_refS`: the simulation of the reference circuit ends with that of the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

/-! ### Filled circuits with waits without faults -/

/-- The clear configuration is the configuration of the state `|0⟩`. -/
theorem cfg0_eq_cfgOf {L Q : Type} [Fintype L] [Fintype Q] :
    (cfg0 : Cfg L Q → ℂ) = cfgOf (Pi.single 0 1) := by
  classical
  funext p
  simp only [cfg0, cfgOf, Pi.single_apply, Prod.ext_iff]
  split_ifs <;> tauto

/-- The amplitudes of a run of a circuit from the clear configuration. -/
theorem runC_circuit_apply (D : STower.Circuit Out)
    (M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (p : Cfg D.L D.Q) :
    runC D.prog M p = (nprod M D.prog p.1 *ᵥ Pi.single 0 1) p.2 :=
  (congrArg (fun ξ₀ => runF ξ₀ D.prog M p) cfg0_eq_cfgOf).trans (runF_circuit_apply D _ M p)

/-- **The product along a filled program whose waits have no faults** is the product along the
program if the cells of the waits are `0`, and `0` otherwise. -/
theorem nprod_wprog_ideal {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q]
    {P : List (L × Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) (hP : (P.map Prod.fst).Nodup)
    (N : L ⊕ WCell P τ → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hN : ∀ y ∈ wprog P τ, ∀ b, IsLocalMat (opSupp y.2) (N y.1 b))
    (hw : ∀ c, N (Sum.inr c) = fun b => if b then 0 else 1) (s : L ⊕ WCell P τ → Bool) :
    nprod N (wprog P τ) s = if ∀ c, s (Sum.inr c) = false then
      nprod (fun l => N (Sum.inl l)) P (fun l => s (Sum.inl l)) else 0 := by
  classical
  split_ifs with hs
  · have e : s = Sum.elim (fun l => s (Sum.inl l)) fun c => s (Sum.inr c) := by
      funext l
      cases l <;> rfl
    rw [e, nprod_wprog hτ hP N hN]
    refine foldl_congr_mem (fun x _ K => ?_) 1
    refine congrArg (· * K) ?_
    refine (congrArg (· * _) (nprod_swaits_eq_one N _ fun w _ => ?_)).trans (one_mul _)
    rw [hw, hs]
    rfl
  · push Not at hs
    obtain ⟨c, hc⟩ := hs
    refine nprod_eq_zero (mem_wprog.mpr (Or.inr ⟨c, rfl⟩)) ?_
    rw [hw]
    simp only [ne_eq, Bool.not_eq_false] at hc
    exact ite_eq_left hc

/-! ### A circuit at the end of another -/

/-- **The circuit `B` is the end of the circuit `F`**: the program of `F` is a prefix `Pre` without
locations of `B`, followed by the program of `B` moved along the maps `eL` of the locations and
`e` of the qubits, and the moved locations have the same ideal operators. -/
structure IsCTail (F B : STower.Circuit Out) (eL : B.L → F.L) (e : B.Q → F.Q)
    (Pre : List (F.L × Op F.Q)) : Prop where
  injL : Function.Injective eL
  inj : Function.Injective e
  eq : F.prog = Pre ++ mapP eL e inj B.prog
  ideal : ∀ x : B.L × Op B.Q, idealK F (eL x.1, x.2.map e inj) = fun b => liftM e (idealK B x b)

section Glue

variable {F B : STower.Circuit Out} {eL : B.L → F.L} {e : B.Q → F.Q} {Pre : List (F.L × Op F.Q)}

/-- The locations of the prefix are not moved locations. -/
theorem IsCTail.off (H : IsCTail F B eL e Pre) {x : F.L × Op F.Q} (hx : x ∈ Pre) (l : B.L) :
    eL l ≠ x.1 := by
  intro hl
  have hnd := F.nodup
  rw [H.eq, List.map_append, List.nodup_append] at hnd
  refine hnd.2.2 _ (List.mem_map_of_mem hx) (eL l) ?_ hl.symm
  rw [map_fst_mapP]
  exact List.mem_map_of_mem (B.complete l)

variable (τ : F.L → ℕ)

open Classical in
/-- **The location operators of the filled circuit** with the operators `M` at the moved locations
of `B` and without faults elsewhere. -/
noncomputable def gluM (eL : B.L → F.L) (e : B.Q → F.Q) (τ : F.L → ℕ)
    (M : B.L → Bool → Matrix (B.Q → F2) (B.Q → F2) ℂ) :
    (wfill F τ).L → Bool → Matrix ((wfill F τ).Q → F2) ((wfill F τ).Q → F2) ℂ :=
  Sum.elim (fun s => if hs : ∃ s₀, eL s₀ = s then fun b => liftM e (M hs.choose b)
    else idealM F s) fun _ b => if b then 0 else 1

theorem gluM_inl_map (H : IsCTail F B eL e Pre) (M : B.L → Bool → Matrix (B.Q → F2) (B.Q → F2) ℂ)
    (s : B.L) : gluM eL e τ M (Sum.inl (eL s)) = fun b => liftM e (M s b) := by
  have hs : ∃ s₀, eL s₀ = eL s := ⟨s, rfl⟩
  exact (dite_eq_left hs).trans
    (funext fun b => congrArg (fun l => liftM e (M l b)) (H.injL hs.choose_spec))

theorem gluM_inl_of_mem (H : IsCTail F B eL e Pre)
    (M : B.L → Bool → Matrix (B.Q → F2) (B.Q → F2) ℂ) {x : F.L × Op F.Q} (hx : x ∈ Pre) :
    gluM eL e τ M (Sum.inl x.1) = idealM F x.1 :=
  dite_eq_right fun ⟨s₀, h0⟩ => H.off hx s₀ h0

/-- **The operators of a fault run of `B`, glued to a prefix and waits without faults, are those
of a fault run** of the filled circuit. -/
theorem gluM_mem_frames (H : IsCTail F B eL e Pre) {Φ : Finset B.L}
    {M : B.L → Bool → Matrix (B.Q → F2) (B.Q → F2) ℂ} (hM : M ∈ Frames B Φ) :
    gluM eL e τ M ∈ Frames (wfill F τ) (Φ.image fun s => Sum.inl (eL s)) := by
  intro y hy
  rcases mem_wprog.mp hy with ⟨z, hz, rfl⟩ | ⟨c, rfl⟩
  · have hz2 := hz
    rw [H.eq] at hz2
    rcases List.mem_append.mp hz2 with hz' | hz'
    · refine ⟨fun _ => ?_, fun hm => ?_⟩
      · rw [gluM_inl_of_mem τ H M hz', idealM_eq F hz]
        rfl
      · obtain ⟨s, -, hs⟩ := mem_image.mp hm
        exact absurd (Sum.inl_injective hs) (H.off hz' s)
    · obtain ⟨x, hx, rfl⟩ := (mem_mapP H.inj).mp hz'
      refine ⟨fun hn => ?_, fun hm b => ?_⟩
      · have hxΦ : x.1 ∉ Φ := fun hx' => hn (mem_image.mpr ⟨_, hx', rfl⟩)
        rw [gluM_inl_map τ H, (hM x hx).1 hxΦ]
        exact (H.ideal x).symm
      · obtain ⟨s, hs, hsx⟩ := mem_image.mp hm
        have hsx' : s = x.1 := H.injL (Sum.inl_injective hsx)
        subst hsx'
        rw [gluM_inl_map τ H]
        exact (BS5Line.opSupp_map _ H.inj x.2).symm ▸ isLocalMat_liftM ((hM x hx).2 hs b)
  · refine ⟨fun _ => ?_, fun hm => ?_⟩
    · exact (skraus_wait false false false false c.val.2).symm
    · obtain ⟨s, -, hs⟩ := mem_image.mp hm
      exact absurd hs Sum.inl_ne_inr

omit τ in
/-- **The product along `F`** of the moved operators of `B` and operators `N₀` on the prefix. -/
theorem IsCTail.nprod_mulVec (H : IsCTail F B eL e Pre)
    {M : B.L → Bool → Matrix (B.Q → F2) (B.Q → F2) ℂ}
    {N N₀ : F.L → Bool → Matrix (F.Q → F2) (F.Q → F2) ℂ}
    (h1 : ∀ l, N (eL l) = fun b => liftM e (M l b)) (h2 : ∀ x ∈ Pre, N x.1 = N₀ x.1)
    (s : F.L → Bool) (v : (F.Q → F2) → ℂ) (y : F.Q → F2) :
    (nprod N F.prog s *ᵥ v) y = (nprod M B.prog (fun l => s (eL l)) *ᵥ fun z =>
      (nprod N₀ Pre s *ᵥ v) (Function.extend e z y)) (y ∘ e) := by
  have e2 : nprod N Pre s = nprod N₀ Pre s :=
    foldl_congr_mem (fun x hx K => by rw [h2 x hx]) 1
  rw [H.eq, nprod_append, nprod_mapP H.inj (N := M) fun x _ b => congrFun (h1 x.1) b, e2,
    ← mulVec_mulVec]
  exact liftM_mulVec H.inj _ _ y

/-- **The run of the filled circuit with the operators of `B`**: the run of `B` from the state
after the prefix, with the qubits outside `B` frozen. -/
theorem runC_gluM (H : IsCTail F B eL e Pre) (hτ : IsSched F.prog τ)
    {Φ : Finset B.L} {M : B.L → Bool → Matrix (B.Q → F2) (B.Q → F2) ℂ} (hM : M ∈ Frames B Φ)
    (p : Cfg (wfill F τ).L (wfill F τ).Q) :
    runC (wfill F τ).prog (gluM eL e τ M) p = if ∀ c, p.1 (Sum.inr c) = false then
      (nprod M B.prog (fun l => p.1 (Sum.inl (eL l))) *ᵥ fun z =>
        (nprod (idealM F) Pre (fun l => p.1 (Sum.inl l)) *ᵥ Pi.single 0 1)
          (Function.extend e z p.2)) (p.2 ∘ e) else 0 := by
  have hloc : ∀ y ∈ wprog F.prog τ, ∀ b, IsLocalMat (opSupp y.2) (gluM eL e τ M y.1 b) :=
    fun y hy b => (frames_mono _ (subset_univ _) (gluM_mem_frames τ H hM) y hy).2 (mem_univ _) b
  have e1 := nprod_wprog_ideal hτ F.nodup (gluM eL e τ M) hloc (fun _ => rfl) p.1
  refine (runC_circuit_apply (wfill F τ) (gluM eL e τ M) p).trans ?_
  refine (congrArg (fun K => (K *ᵥ Pi.single 0 1) p.2) e1).trans ?_
  split_ifs with hs
  · exact H.nprod_mulVec (N := fun l => gluM eL e τ M (Sum.inl l))
      (fun l => gluM_inl_map τ H M l) (fun x hx => gluM_inl_of_mem τ H M hx) _ _ p.2
  · exact congrFun (zero_mulVec _) p.2

end Glue

/-! ### The simulation of `E` in the simulation of its reference circuit -/

section Ref

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- **The simulation of the reference circuit ends with that of `E`.** -/
theorem isCTail_refS (h : PrepFirstS (Set.range ι) E.prog) :
    IsCTail (refS E ι) (sft E) (isTail_refC h).eSite (isTail_refC h).eFQ (preP E ι) where
  injL := (isTail_refC h).eSite_injective
  inj := (isTail_refC h).eFQ_injective
  eq := refS_prog h
  ideal := fun x => funext fun b => by
    refine Eq.trans ?_ (skraus_map (Q' := (refS E ι).Q) (isTail_refC h).eFQ_injective _ _ _ _ x.2 b)
    have e : ∀ {β β' u u' v v' w w' : Bool} (op : Op (refS E ι).Q), β = β' → u = u' → v = v' →
        w = w' → skraus β u v w op 0 b = skraus β' u' v' w' op 0 b := by
      rintro _ _ _ _ _ _ _ _ op rfl rfl rfl rfl
      rfl
    exact e _ ((isTail_refC h).ftBasis_eSite _ _ _) ((isTail_refC h).ftHad_eSite _ _)
      ((isTail_refC h).ftHad_eSite _ _) ((isTail_refC h).ftDg_eSite _ _)

/-- **The bad locations of the fault path of `E`** in the simulation of the reference circuit. -/
theorem badW_image (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ)
    (Φ : Finset (sft E).L) :
    badW (refC E ι) σ (Φ.image fun s => Sum.inl ((isTail_refC h).eSite s)) =
      (badX E.nodup Φ).image Sum.inr := by
  refine Eq.trans ?_ ((isTail_refC h).badX_image E.nodup (refC E ι).fixC.nodup Φ)
  exact congrArg (badX (refC E ι).fixC.nodup)
    (Finset.image_image (β := (ftW (refC E ι) σ).L) (γ := (refS E ι).L))

/-- A site of the simulation of the reference circuit in the gadget of a location of the prefix. -/
def IsPre (s : Site (refC E ι).fixC.prog) : Prop :=
  ∃ x, owner (refC E ι).fixC.prog s = Sum.inl x

/-- The sites of the simulation of `E` are not in the prefix. -/
theorem not_isPre_eSite (h : PrepFirstS (Set.range ι) E.prog) (s : Site E.prog) :
    ¬ IsPre ((isTail_refC h).eSite s) := by
  rintro ⟨x, hx⟩
  rcases s with ⟨k, a⟩ | ⟨l, g⟩ <;> exact Sum.inr_ne_inl hx

/-- The sites of the program of the prefix are in the prefix. -/
theorem isPre_of_mem_preP {a : Site (refC E ι).fixC.prog × Op (FQ (refC E ι).fixC.prog)}
    (ha : a ∈ preP E ι) : IsPre a.1 := by
  obtain ⟨x, hx, hax⟩ := List.mem_flatMap.mp ha
  have hown : owner (refC E ι).fixC.prog a.1 = x.1 :=
    owner_of_mem_block (List.mem_map_of_mem hax)
  obtain ⟨r, rfl | rfl | rfl⟩ := mem_bellProg.mp hx <;> exact ⟨_, hown⟩

/-- The prefix has no measurements. -/
theorem opOf_inl_ne_meas (h : PrepFirstS (Set.range ι) E.prog) (x) (q : (refC E ι).Q) :
    opOf (refC E ι).fixC (Sum.inl x) ≠ .meas q := by
  intro hq
  have hmem : (Sum.inl x, Op.meas q) ∈ (refC E ι).fixC.prog :=
    hq ▸ mem_prog_opOf (refC E ι).fixC (Sum.inl x)
  rw [(isTail_refC h).eq] at hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · obtain ⟨r, h1 | h1 | h1⟩ := mem_bellProg.mp hmem <;> cases congrArg Prod.snd h1
  · obtain ⟨y, -, hy⟩ := (mem_mapP _).mp hmem
    exact Sum.inl_ne_inr (congrArg Prod.fst hy)

end Ref

end QHam
