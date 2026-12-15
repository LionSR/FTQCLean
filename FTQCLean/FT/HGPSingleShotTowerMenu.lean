/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotMagicSupply

/-!
# A protocol whose correction pairs are chosen from a menu of preparations

In Gottesman's teleported `π/8` gate (`arXiv:1310.2984v3`, §6, lines 441–449 and lines 573–583)
the Clifford correction after a teleportation depends on its outcome. Here this choice is made
at the level of the preparations: every gate slot `k` of a protocol `Pr` has, besides its own
preparation `Pr.prep (Fin.castAdd Ni k)`, an alternate preparation `alt k`, and a branch chooses,
slot by slot, which of the two prepares the pair (`use b k`). The noise is on the locations of
the towers of all `Nt + Ni + Nt` preparations of the menu `Pr.menuPrep alt`: the preparations of
`Pr`, then the alternates. In branch `b` the pair of slot `c` is prepared by the menu tower
`menuPick Ni (use b) c`.

At the slots of a set `Mg` the pair carries a supplied logical state `σ b c`, encoded by
`cssPairInRho`, delivered at the output of the tower of the preparation of `Pr` at that slot;
the alternate is never used there. The supply hypothesis `CSSProtocol.MenuSupply` is
`TowerSupply` for these towers, the same condition as `CSSProtocol.MagicSupply` for a protocol
without alternates: the residual error of each of these towers is supported, up to the
stabilizers of the code on both blocks, in its bad region outside an event of weight at most `δ`.
It is an assumption about delivered pairs: no circuit producing them is formalised. All other
pairs, alternates included, carry the states of their preparations, with no assumption.

## Main statements

* `SingleShotCSS.menuPick`: the menu tower of every slot of a branch.
* `SingleShotCSS.CSSProtocol.menuPrep`, `SingleShotCSS.CSSProtocol.menuRho`: the menu of
  preparations and the pair states of a branch.
* `SingleShotCSS.CSSProtocol.MenuSupply`: the supply hypothesis at the slots of `Mg`, with failure
  probability at most `δ`.
* `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawM_suppliedRho_le`: the bound `ε + δ` of
  Theorem 1 for the intermediate law with adaptively chosen branches and preparations.

**Scope restriction:** the supplied states are assumed, not produced, as in
`FTQCLean/FT/HGPSingleShotMagicSupply.lean`. The noise acts on the locations of every tower of
the menu, those not run in the chosen branch included; choosing a branch, and with it the
preparations, takes no time step and no location. The law is an intermediate law, in which the
towers enter only through their residual errors, and its normalization on every sample is a
hypothesis. Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

namespace SingleShotCSS

/-! ### The towers of a branch -/

section Pick

variable {Nt Ni : ℕ}

/-- **The slot of a menu tower**: the menu has the `Nt + Ni` towers of the slots, then one
alternate tower for each of the `Nt` gate slots; alternate `k` is assigned to the gate slot
`Fin.castAdd Ni k`. -/
def menuSlot (Nt Ni : ℕ) : Fin (Nt + Ni + Nt) → Fin (Nt + Ni) :=
  Fin.append id (Fin.castAdd Ni)

/-- **The menu towers of a branch**: on the choice `u` of alternates, gate slot `k` is prepared
by the alternate tower `Fin.natAdd (Nt + Ni) k` when `u k` holds and by its own tower otherwise;
an initial slot is prepared by its own tower. -/
def menuPick (Ni : ℕ) (u : Fin Nt → Bool) : Fin (Nt + Ni) ↪ Fin (Nt + Ni + Nt) where
  toFun := Fin.append
    (fun k => if u k then Fin.natAdd (Nt + Ni) k else Fin.castAdd Nt (Fin.castAdd Ni k))
    fun j => Fin.castAdd Nt (Fin.natAdd Nt j)
  inj' a b hab := by
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hab <;> (try split_ifs at hab) <;>
      simp_all [Fin.ext_iff] <;> omega

/-- The menu tower chosen for a slot, as a function of the slot. -/
theorem menuPick_apply (u : Fin Nt → Bool) (c : Fin (Nt + Ni)) :
    menuPick Ni u c = Fin.append
      (fun k => if u k then Fin.natAdd (Nt + Ni) k else Fin.castAdd Nt (Fin.castAdd Ni k))
      (fun j => Fin.castAdd Nt (Fin.natAdd Nt j)) c :=
  rfl

/-- The tower chosen for a slot is assigned to that slot. -/
theorem menuSlot_menuPick (u : Fin Nt → Bool) (c : Fin (Nt + Ni)) :
    menuSlot Nt Ni (menuPick Ni u c) = c := by
  induction c using Fin.addCases with
  | left k =>
    rw [menuPick_apply, Fin.append_left]
    split_ifs <;> simp [menuSlot]
  | right j => rw [menuPick_apply, Fin.append_right, menuSlot, Fin.append_left, id]

/-- At most two menu towers, the own tower and an alternate, are assigned to each slot. -/
theorem card_filter_menuSlot_le (c : Fin (Nt + Ni)) :
    #(univ.filter fun t => menuSlot Nt Ni t = c) ≤ 2 := by
  induction c using Fin.addCases with
  | left k =>
    refine (card_le_card (t := {Fin.castAdd Nt (Fin.castAdd Ni k), Fin.natAdd (Nt + Ni) k})
      fun t ht => ?_).trans (card_insert_le _ _)
    replace ht := (mem_filter.1 ht).2
    induction t using Fin.addCases with
    | left i =>
      rw [menuSlot, Fin.append_left, id] at ht
      rw [ht]
      exact mem_insert_self _ _
    | right i =>
      rw [menuSlot, Fin.append_right, Fin.castAdd_inj] at ht
      rw [ht]
      exact mem_insert_of_mem (mem_singleton_self _)
  | right j =>
    refine (card_le_card (t := {Fin.castAdd Nt (Fin.natAdd Nt j)}) fun t ht => ?_).trans
      (by simp)
    replace ht := (mem_filter.1 ht).2
    induction t using Fin.addCases with
    | left i =>
      rw [menuSlot, Fin.append_left, id] at ht
      rw [ht]
      exact mem_singleton_self _
    | right i =>
      rw [menuSlot, Fin.append_right] at ht
      have := congrArg Fin.val ht
      simp at this
      omega

/-- When no slot of `Mg` uses its alternate, the tower chosen for a slot is the own tower of a
slot of `Mg` exactly when the slot is in `Mg`. -/
theorem menuPick_mem_map_castAddEmb_iff {u : Fin Nt → Bool} {Mg : Finset (Fin (Nt + Ni))}
    (hu : ∀ k, Fin.castAdd Ni k ∈ Mg → u k = false) (c : Fin (Nt + Ni)) :
    menuPick Ni u c ∈ Mg.map (Fin.castAddEmb Nt) ↔ c ∈ Mg := by
  induction c using Fin.addCases with
  | left k =>
    rw [menuPick_apply, Fin.append_left]
    split_ifs with h
    · refine ⟨fun hm => ?_, fun hc => absurd (hu k hc) (by simp [h])⟩
      obtain ⟨a, -, ha⟩ := mem_map.1 hm
      have := congrArg Fin.val ha
      simp at this
      omega
    · rw [← Fin.castAddEmb_apply, mem_map']
  | right j =>
    rw [menuPick_apply, Fin.append_right, ← Fin.castAddEmb_apply, mem_map']

end Pick

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc CSSInput

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The menu of preparations** of a protocol with alternates `alt`: the preparations of the
protocol, then the alternate `alt k` of every gate slot `k`. -/
def menuPrep (alt : Fin Nt → PairPrep H) : Fin (Nt + Ni + Nt) → PairPrep H :=
  Fin.append Pr.prep alt

/-- **The towers of the menu**, at the level of the protocol. -/
noncomputable abbrev menuTowers (alt : Fin Nt → PairPrep H) : Fin (Nt + Ni + Nt) → Circ Unit :=
  steaneTowers (fun t => (Pr.menuPrep alt t).X) fun _ => Pr.level

/-- **The locations of the menu noise**: those of the towers of the menu and the counted cells
of the physical circuit. -/
abbrev MenuLoc (alt : Fin Nt → PairPrep H) : Type :=
  JointLoc (Pr.menuTowers alt) Pr.Cells

/-- The preparation chosen for gate slot `k` is the alternate when `u k` holds, the preparation
of the protocol otherwise. -/
theorem menuPrep_menuPick_castAdd (alt : Fin Nt → PairPrep H) (u : Fin Nt → Bool) (k : Fin Nt) :
    Pr.menuPrep alt (menuPick Ni u (Fin.castAdd Ni k)) =
      if u k then alt k else Pr.prep (Fin.castAdd Ni k) := by
  rw [menuPick_apply, Fin.append_left]
  split_ifs <;> simp [menuPrep]

/-- The preparation chosen for an initial slot is that of the protocol. -/
theorem menuPrep_menuPick_natAdd (alt : Fin Nt → PairPrep H) (u : Fin Nt → Bool) (j : Fin Ni) :
    Pr.menuPrep alt (menuPick Ni u (Fin.natAdd Nt j)) = Pr.prep (Fin.natAdd Nt j) := by
  rw [menuPick_apply, Fin.append_right, menuPrep, Fin.append_left]

/-- **The pair states of a branch** with alternates `alt` and choice `u`: the encoding
`cssPairInRho (σ c)` of the supplied logical state at the slots `c ∈ Mg`, and the state of the
chosen preparation (`menuPrep_menuPick_castAdd`, `menuPrep_menuPick_natAdd`) at the other
slots. -/
noncomputable def menuRho (alt : Fin Nt → PairPrep H) (Mg : Finset (Fin (Nt + Ni)))
    (σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (u : Fin Nt → Bool) :
    Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  fun c => if c ∈ Mg then cssPairInRho (hgpEngineCode H) (σ c)
    else (Pr.menuPrep alt (menuPick Ni u c)).ρ

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The supply hypothesis of a menu, with failure probability at most `δ`** (Gottesman
`arXiv:1310.2984v3`, §6, l.573: the ancilla arrives with local stochastic noise): the towers of
the preparations of the protocol at the slots `c ∈ Mg` are supplied towers (`TowerSupply`) for the
fault-set law `w` and the adversary's kernel `κP` on the locations of the menu noise: outside an
event of weight at most `δ`, their residual errors are supported in their bad regions modulo the
stabilizers of the code on both blocks. This is an assumption about the pairs delivered at these
slots, which are not produced by any formalised circuit; it constrains `w` and `κP` jointly. -/
def MenuSupply {C : Type} [Fintype C] (alt : Fin Nt → PairPrep H) (Mg : Finset (Fin (Nt + Ni)))
    (w : Finset (Pr.MenuLoc alt) → ℝ)
    (κP : Finset (Pr.MenuLoc alt) → TowerRec (Pr.menuTowers alt) →
      C × TowerChoice (Pr.menuTowers alt) → ℝ)
    (δ : ℝ) : Prop :=
  TowerSupply H (fun t => Steane.steanePT (Pr.menuPrep alt t).X Pr.level)
    (Mg.map (Fin.castAddEmb Nt)) w κP δ

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Relation SingleShot in
/-- **The intermediate law of a protocol whose correction pairs are chosen from a menu, on
supplied states, with adaptively chosen branches, is close to the signed logical law**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, lines 441–449 and 573–583). The
hypotheses on the protocol and the tower bound are those of
`tvDist_physAdaptLawIn_suppliedRho_le`. Every gate slot `k` has an alternate preparation `alt k`
without syndrome. Branch `b` has final bases `basb b`, frame maps `Γb b` preserving the
stabilizer with gate actions `M b` of the read-out, uses the alternate at the gate slots `k` with
`use b k`, never at a slot of `Mg`, and has supplied logical density matrices `σ b c` at the
slots `c ∈ Mg`; its pair states are `Pr.menuRho alt Mg (σ b) (use b)`. The branch `sel r` is
chosen on every record `r`, the rule `χ` on the read-outs of the controllers of the branches
fixes it (`hχ`), the supply hypothesis `MenuSupply` holds with failure probability at most `δ`,
where `ε + δ < 1`, and the law with these branches is normalized on every sample of positive
weight (`hnorm`). The adversary's kernel `κP` sees the fault path and the ideal records of the
towers, and chooses the faults of the towers and a causal strategy of the cell faults
(`Phys.Spec.Strategy`), which sees the outcomes of the engine of strictly earlier rounds and
neither the outcomes of the same or later rounds nor the quantum state. Then the intermediate
law `Phys.Spec.physAdaptLawM` with the noise on the towers of the menu and the towers
`menuPick Ni (use b)` in branch `b` is within `ε + δ` in total variation of the law whose
probability of the read-outs `o` is the signed pushforward of the coefficients of the tensor
product of the pair states of the branch `χ o` along its carried frames `Phys.Spec.pairFrameOut`
and its shifted logical run `Phys.Spec.pairLogicalOut`, each final read-out reduced to the
component of the final basis of its block in that branch; that law is a probability law. This is
`tvDist_physAdaptLawM_supplied_le` for the menu `Pr.menuPrep alt`, of `Nt + Ni + Nt` towers with
at most two at each slot. -/
theorem tvDist_physAdaptLawM_suppliedRho_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε δ : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε)
    (hε : ε + δ < 1) (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (alt : Fin Nt → PairPrep H)
    (halt : ∀ k, (alt k).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    (M : β → Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Γb b j v) = M b j ((logRead H).prod (logReadZ H) v))
    {χ : (Fin Nt → LogX H × LogZ H) × (fin → LogX H × LogZ H) → β}
    {sel : ((Pr.physSpec hs.1 d).Lab → Bool) → β}
    (hχ : IsRuleFix ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B) (ssfDecS₁ H)
      ((logRead H).prod (logReadZ H)) fin basb Γb) χ sel)
    (Mg : Finset (Fin (Nt + Ni))) (use : β → Fin Nt → Bool)
    (huse : ∀ b k, Fin.castAdd Ni k ∈ Mg → use b k = false)
    (σ : β → Fin (Nt + Ni) →
      Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
        (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (hσ : ∀ b, ∀ c ∈ Mg, MTower.IsDensity (σ b c))
    (w : Finset (Pr.MenuLoc alt) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κP : Finset (Pr.MenuLoc alt) → TowerRec (Pr.menuTowers alt) →
      (Pr.physSpec hs.1 d).Strategy × TowerChoice (Pr.menuTowers alt) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1)
    (hq : Pr.MenuSupply alt Mg w κP δ)
    (hnorm : ∀ ω : JointSampleOf (Pr.menuTowers alt) Pr.Cells (Pr.physSpec hs.1 d).Strategy,
      jointWeightRec w κP ω ≠ 0 →
      ∑ o, (Pr.physSpec hs.1 d).adaptLawG ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B)
          (ssfDecS₁ H) ((logRead H).prod (logReadZ H)) fin basb Γb) basb sel
        (fun b => outExt (Pr.physSpec hs.1 d).pairIn (conjSigma
          (fun c => (Pr.physSpec hs.1 d).towerRes
            (fun t => Steane.steanePT (Pr.menuPrep alt t).X Pr.level) ω.1.1 ω.1.2.2 ω.2
            (menuPick Ni (use b) c))
          (Pr.menuRho alt Mg (σ b) (use b))))
        (fun r l => (Pr.physSpec hs.1 d).faultOf ((Pr.physSpec hs.1 d).cellFault
          ω.1.1 (ω.1.2.1.val r)) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (Pr.menuRho alt Mg (σ (χ o)) (use (χ o))))
      (fun x z =>
        (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
              TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physAdaptLawM (ssfDecS H B) (ssfDecS₁ H)
        ((logRead H).prod (logReadZ H)) fin basb Γb sel
        (fun t => Steane.steanePT (Pr.menuPrep alt t).X Pr.level) (fun b => menuPick Ni (use b))
        (fun b => Pr.menuRho alt Mg (σ b) (use b)) w κP)
      (fun o => ppPush (sigmaTensor (Pr.menuRho alt Mg (σ (χ o)) (use (χ o)))) (fun x z =>
        (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
              TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ≤ ε + δ := by
  have hY : ∀ t, (Pr.menuPrep alt t).SynFree := fun t => by
    induction t using Fin.addCases with
    | left c => simpa [menuPrep] using hsyn c
    | right k => simpa [menuPrep] using halt k
  refine Pr.tvDist_physAdaptLawM_supplied_le hD hcn hrn h hε hs hNt hsyn d fin hfin basb Γb hΓS
    hΓ0 M hM hχ (by omega) (Pr.menuPrep alt) hY (menuSlot Nt Ni) card_filter_menuSlot_le
    (fun b => menuPick Ni (use b)) (fun _ c => menuSlot_menuPick _ c) (Mg.map (Fin.castAddEmb Nt))
    (fun b => Pr.menuRho alt Mg (σ b) (use b)) (fun b c hc => ?_) (fun b c hc => ?_) w hw κP hκ0
    hκ1 hq hnorm
  · have hc' := (menuPick_mem_map_castAddEmb_iff (huse b) c).1 hc
    exact ⟨σ b c, hσ b c hc', ite_eq_left hc'⟩
  · exact ite_eq_right ((menuPick_mem_map_castAddEmb_iff (huse b) c).not.1 hc)

end CSSProtocol

end SingleShotCSS
