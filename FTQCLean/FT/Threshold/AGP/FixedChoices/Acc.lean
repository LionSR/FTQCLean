/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.IsoProg
import FTQCLean.FT.Threshold.AGP.Attempts.Acc

/-!
# The acceptance of the ancillas of a circuit with selected attempts at fixed choices

Let `D` be a circuit with selected attempts and `c` fixed choices. The verified ancillas of the
simulation `FT(D)` and of the simulation `FT(D^c)` of the circuit `D^c = D.fix c` correspond
(`AGP.Compile.fixInstEquiv`), and so do their sites (`AGP.Compile.fixSiteEquiv`). The attempt of
an ancilla of `FT(D^c)` is the attempt of the corresponding ancilla of `FT(D)`, its sites moved
along and its qubits renamed by the moves of `D` after the location whose part holds it
(`AGP.Compile.exists_segOf_fix`). Run alone, the two attempts record the same words, so an
ancilla of `FT(D)` is accepted exactly when the corresponding ancilla of `FT(D^c)` is, with the
faults moved along the sites (`AGP.Compile.acc_fix`; P. Aliferis, D. Gottesman and J. Preskill,
§8.3).

## Main statements

* `AGP.Compile.run_r_relabel`: a program with its labels moved along a bijection and its qubits
  along an injective map records what the original records.
* `AGP.Compile.instOf_fix`: the ancilla of a moved site is the moved ancilla.
* `AGP.Compile.exists_attProg_fix`: the attempt at a moved ancilla is the moved attempt.
* `AGP.Compile.verWord_fix`: the verifier words of corresponding ancillas are equal.
* `AGP.Compile.acc_fix`: **acceptance at fixed choices**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Choice Fault)

/-! ### Programs along a relabelling -/

section Relabel

variable {Q₁ Q₂ L₁ L₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁]
  [DecidableEq L₂]

/-- **A relabelled program records what the original records**: moved along a bijection `λ` of
labels and an injective map `ρ` of qubits, it records at `λ l` what the original program records
at `l`, for the bases, faults and tape moved back along `λ`. -/
theorem run_r_relabel (lab : L₁ ≃ L₂) (ρ : Q₁ → Q₂) (hρ : Function.Injective ρ)
    (β : L₂ → Bool) (P : List (L₁ × CSSTower.Op Q₁)) (G : L₂ → CSSTower.PF) (ω : L₂ → Bool)
    (l : L₁) :
    (CSSTower.run β (P.map fun z => (lab z.1, z.2.map ρ hρ)) G ω 0).r (lab l) =
      (CSSTower.run (β ∘ lab) P (G ∘ lab) (ω ∘ lab) 0).r l := by
  have e : P.map (fun z => (lab z.1, z.2.map ρ hρ)) =
      (P.map fun z => (z.1, z.2.map ρ hρ)).map fun z => (lab z.1, z.2) := by
    simp only [List.map_map, Function.comp_def]
  have h1 := congrArg (fun s => s.r l)
    (CSSTower.run_relab lab lab.injective β (P.map fun z => (z.1, z.2.map ρ hρ)) G ω 0)
  have h2 := congrArg (fun s => s.r l)
    (CSSTower.run_map ρ hρ (β ∘ lab) P (G ∘ lab) (ω ∘ lab) 0)
  rw [e]
  exact h1.trans h2

end Relabel

/-! ### The attempts at fixed choices -/

section Fix

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L) (hS : D.IsSwitched)
  (hG : D.ChoiceGap)

/-- **The ancilla of a moved site is the moved ancilla**: the gadget of a location of `D^c`
prepares an ancilla where that of `D` does. -/
theorem instOf_fix (s : Site D.prog) :
    instOf (D.fix c).prog (fixSiteEquiv c hS hG s) =
      (instOf D.prog s).map (fixInstEquiv c hS hG) := by
  refine PSDag.inst1_siteEquiv ecAnc (SelectCircuit.fixLink c hS hG) (fun j a => ?_) s
  have hp := isPrepAt_fix c j
  unfold gadAnc
  split
  · rename_i h1
    split
    · rfl
    · rename_i h2
      exact (h2 ⟨hp.symm.trans h1.1, h1.2⟩).elim
  · rename_i h1
    split
    · rename_i h2
      exact (h1 ⟨hp.trans h2.1, h2.2⟩).elim
    · rfl

/-- The verifier of a moved ancilla is the moved verifier. -/
theorem verSite_fix (x : AInst D.prog) (i : Fin 7) :
    verSite (P := (D.fix c).prog) (fixInstEquiv c hS hG x) i =
      fixSiteEquiv c hS hG (verSite x i) := by
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · rfl
  · rfl

/-- **The local locations of the attempts at a moved ancilla** are those at the ancilla, their
sites moved along and their qubits renamed by the moves of `D` after the location whose part holds
the ancilla. -/
theorem exists_segOf_fix (x : AInst D.prog) :
    ∃ (ρ : FQ D.prog → FQ (D.fix c).prog) (hρ : Function.Injective ρ),
      segOf (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x) =
        (segOf D.prog D.basis (fun _ => true) x).map
          fun z => (fixSiteEquiv c hS hG z.1, z.2.map ρ hρ) := by
  have key : ∀ j : D.L, ∃ (ρ : FQ D.prog → FQ (D.fix c).prog) (hρ : Function.Injective ρ),
      ∀ s : Site D.prog, parent s = j →
        siteLoc (D.fix c).prog (D.fix c).basis (fun _ => true) (fixSiteEquiv c hS hG s) =
          (siteLoc D.prog D.basis (fun _ => true) s).map ρ hρ := by
    intro j
    obtain ⟨y, hy, e⟩ := List.mem_map.mp (D.complete j)
    obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem hy
    exact ⟨_, _, fun s hs => siteLoc_fix c hS hG (fun _ => true) hsplit s (hs.trans e.symm)⟩
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · obtain ⟨ρ, hρ, hL⟩ := key k.val.1
    refine ⟨ρ, hρ, ?_⟩
    change (ecProg (D.fix c).prog (D.fix c).basis (fun _ => true)
        (SelectCircuit.fixLink c hS hG k)).take 100 =
      ((ecProg D.prog D.basis (fun _ => true) k).take 100).map _
    rw [List.map_take]
    congr 1
    unfold ecProg
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    exact Prod.ext rfl (hL (DagExRec.Site.ec k e) rfl)
  · obtain ⟨ρ, hρ, hL⟩ := key j
    refine ⟨ρ, hρ, ?_⟩
    change (gadProg (D.fix c).prog (D.fix c).basis (fun _ => true) j).take 50 =
      ((gadProg D.prog D.basis (fun _ => true) j).take 50).map _
    rw [List.map_take]
    congr 1
    unfold gadProg
    rw [List.map_map]
    refine (map_finRange_finCongr (gadLen_lookup_fix c j) _).symm.trans ?_
    refine List.map_congr_left fun g _ => ?_
    exact Prod.ext rfl (hL (DagExRec.Site.gad j g) rfl)

/-- The test of the ancilla of a site, along the moved sites and ancillas. -/
theorem beq_instOf_fix (x : AInst D.prog) (s : Site D.prog) :
    (instOf (D.fix c).prog (fixSiteEquiv c hS hG s) == some (fixInstEquiv c hS hG x)) =
      (instOf D.prog s == some x) := by
  rw [instOf_fix]
  cases instOf D.prog s with
  | none => rfl
  | some a =>
    change (some (fixInstEquiv c hS hG a) == some (fixInstEquiv c hS hG x)) = (some a == some x)
    by_cases h : a = x
    · subst h
      rw [beq_self_eq_true, beq_self_eq_true]
    · have h' : fixInstEquiv c hS hG a ≠ fixInstEquiv c hS hG x := fun e =>
        h ((fixInstEquiv c hS hG).injective e)
      rw [beq_false_of_ne fun e => h' (Option.some.inj e),
        beq_false_of_ne fun e => h (Option.some.inj e)]

/-- **The attempt at a moved ancilla** is the attempt at the ancilla, its sites moved along and
its qubits renamed. -/
theorem exists_attProg_fix (x : AInst D.prog) :
    ∃ (ρ : FQ D.prog → FQ (D.fix c).prog) (hρ : Function.Injective ρ),
      attProg (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x) =
        (attProg D.prog D.basis (fun _ => true) x).map
          fun z => (fixSiteEquiv c hS hG z.1, z.2.map ρ hρ) := by
  obtain ⟨ρ, hρ, hseg⟩ := exists_segOf_fix c hS hG x
  refine ⟨ρ, hρ, ?_⟩
  unfold attProg
  rw [hseg, List.filter_map]
  congr 1
  refine List.filter_congr fun z _ => ?_
  exact beq_instOf_fix c hS hG x z.1

/-- The basis of a moved site is the basis of the site. -/
theorem sBasis_fix (s : Site D.prog) :
    sBasis (D.fix c).prog (D.fix c).basis (fun _ => true) (fixSiteEquiv c hS hG s) =
      sBasis D.prog D.basis (fun _ => true) s :=
  congrArg (fun o => o.basis) (siteOp_fix c hS hG (fun _ => true) s)

/-- **The attempt at a moved ancilla, run alone, records what the attempt at the ancilla
records**, in both pictures, for the faults moved along the sites. -/
theorem runAtt_fix (x : AInst D.prog) (ψ : Site D.prog → Fault) (v : Site D.prog) :
    (runAtt (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x)
        (ψ ∘ (fixSiteEquiv c hS hG).symm) 0).1.r (fixSiteEquiv c hS hG v) =
      (runAtt D.prog D.basis (fun _ => true) x ψ 0).1.r v ∧
    (runAtt (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x)
        (ψ ∘ (fixSiteEquiv c hS hG).symm) 0).2.r (fixSiteEquiv c hS hG v) =
      (runAtt D.prog D.basis (fun _ => true) x ψ 0).2.r v := by
  obtain ⟨ρ, hρ, hP⟩ := exists_attProg_fix c hS hG x
  have hb : sBasis (D.fix c).prog (D.fix c).basis (fun _ => true) ∘ fixSiteEquiv c hS hG =
      sBasis D.prog D.basis (fun _ => true) :=
    funext (sBasis_fix c hS hG)
  have hb' : (fun s => !sBasis (D.fix c).prog (D.fix c).basis (fun _ => true) s) ∘
      fixSiteEquiv c hS hG = fun s => !sBasis D.prog D.basis (fun _ => true) s :=
    funext fun s => congrArg (!·) (sBasis_fix c hS hG s)
  have h0 : (0 : Site (D.fix c).prog → Bool) ∘ fixSiteEquiv c hS hG = 0 := rfl
  have hψ1 : (fun s => ((ψ ∘ (fixSiteEquiv c hS hG).symm) s).1) ∘ fixSiteEquiv c hS hG =
      fun s => (ψ s).1 :=
    funext fun s => by simp
  have hψ2 : (fun s => ((ψ ∘ (fixSiteEquiv c hS hG).symm) s).2) ∘ fixSiteEquiv c hS hG =
      fun s => (ψ s).2 :=
    funext fun s => by simp
  constructor
  · change (CSSTower.run (sBasis (D.fix c).prog (D.fix c).basis fun _ => true)
        (attProg (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x))
        (fun s => ((ψ ∘ (fixSiteEquiv c hS hG).symm) s).1) 0 0).r (fixSiteEquiv c hS hG v) =
      (CSSTower.run (sBasis D.prog D.basis fun _ => true)
        (attProg D.prog D.basis (fun _ => true) x) (fun s => (ψ s).1) 0 0).r v
    rw [hP, run_r_relabel, hb, hψ1, h0]
  · change (CSSTower.run (fun s => !sBasis (D.fix c).prog (D.fix c).basis (fun _ => true) s)
        (attProg (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x))
        (fun s => ((ψ ∘ (fixSiteEquiv c hS hG).symm) s).2) 0 0).r (fixSiteEquiv c hS hG v) =
      (CSSTower.run (fun s => !sBasis D.prog D.basis (fun _ => true) s)
        (attProg D.prog D.basis (fun _ => true) x) (fun s => (ψ s).2) 0 0).r v
    rw [hP, run_r_relabel, hb', hψ2, h0]

/-- **The verifier words of corresponding ancillas are equal.** -/
theorem verWord_fix (x : AInst D.prog) (ψ : Site D.prog → Fault) :
    verWord (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x)
        (ψ ∘ (fixSiteEquiv c hS hG).symm) 0 =
      verWord D.prog D.basis (fun _ => true) x ψ 0 := by
  funext i
  obtain ⟨h1, h2⟩ := runAtt_fix c hS hG x ψ (verSite x i)
  simp only [verWord, verSite_fix, sBasis_fix, h1, h2]

/-- **Acceptance at fixed choices** (P. Aliferis, D. Gottesman and J. Preskill, §8.3): an
ancilla of `FT(D)` is accepted exactly when the corresponding ancilla of `FT(D^c)` is, with the
faults moved along the sites. -/
theorem acc_fix (x : AInst D.prog) (ψ : Site D.prog → Fault) :
    (accS D.prog D.basis fun _ => true).acc x ψ ↔
      (accS (D.fix c).prog (D.fix c).basis fun _ => true).acc (fixInstEquiv c hS hG x)
        (ψ ∘ (fixSiteEquiv c hS hG).symm) := by
  change accW (verWord D.prog D.basis (fun _ => true) x ψ 0) = true ↔
    accW (verWord (D.fix c).prog (D.fix c).basis (fun _ => true) (fixInstEquiv c hS hG x)
      (ψ ∘ (fixSiteEquiv c hS hG).symm) 0) = true
  rw [verWord_fix]

end Fix

end Compile

end AGP
