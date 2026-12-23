/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PauliLocality

/-!
# Lemma 14.5 for CSS circuits: the part that does not depend on the code

A level of a tower of CSS circuits is proved in four steps: a step lemma keeps an invariant between
the run of the circuit `C`, the run of its simulation `FT(C)` and a classical decoder; the
induction along the circuit gives the decoded record of one picture; the linearity of the runs
separates the faults from the random tape; and the X and Z pictures together give the outcome. Only
the invariant and its step depend on the code. This file proves the other three steps.

## Main statements

* `CSSTower.exists_run_gen`: the induction along the circuit, for any invariant.
* `CSSTower.decoded_r_eq`: the frame decomposition of the decoded record in one picture.
* `CSSTower.Circuit.sim_of_pictures`, `CSSTower.Circuit.exists_sim_of_pictures`: the outcome of
  the simulation from its two pictures.
* `CSSTower.Circuit.readout_pictures`: a decoder that reads one picture sees the run of that
  picture.
* `CSSTower.Circuit.exists_real_of_sim`, `LevelReduction.ideal_eq`: the outcome distributions.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Lemma 14.5 with Section 14.2 (Procedure 14.1, Definition 14.4).
-/

open Finset

/-- **A level reduction keeps the ideal outcome distribution**: without faults there is no bad
location, and a realization of either circuit without faults is the ideal one. -/
theorem LevelReduction.ideal_eq {Loc₁ Loc₀ Out : Type*} [Fintype Out] {N₁ : NoisyCircuit Loc₁ Out}
    {N₀ : NoisyCircuit Loc₀ Out} (R : LevelReduction N₁ N₀) (h : R.bad ∅ = ∅) (r : N₁.Real ∅) :
    N₁.ideal = N₀.ideal := by
  obtain ⟨r', hr'⟩ := R.sim r
  rw [← N₁.out_empty r, ← hr', N₀.out_eq_ideal r' h]

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-! ### The induction along the circuit -/

/-- `V` holds at every location of the list, with the state of the decoder there. -/
def AllV {T X : Type} (V : T → X → Prop) (trS : T → X → T) : List X → T → Prop
  | [], _ => True
  | x :: xs, t => V t x ∧ AllV V trS xs (trS t x)

theorem AllV.forall_mem {T X : Type} {V : X → Prop} {trS : T → X → T} :
    ∀ {xs : List X} {t : T}, AllV (fun _ x => V x) trS xs t → ∀ x ∈ xs, V x
  | [], _, _, _, h => by simp at h
  | _ :: _, _, hv, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hv.1
    · exact hv.2.forall_mem x h

/-- **Lemma 14.5 along the circuit, for any invariant**: if every location keeps the invariant
`Inv` between the run of `C` (basis `β`), the run of the simulation (blocks `blk`) and the decoder
(steps `trS`), with a fault of `C` only at the bad locations `B`, then from any state satisfying
the invariant the run of `C` with faults at bad locations only (and the tape `τ`) is related by
`Rel` to the decoder; when `I` holds the tape is `pT` and the validity `V` (which may depend on the
state of the decoder) holds along the run. The records `r'` read by the decoder are those of the
run at the sites `M`. -/
theorem exists_run_gen {Qf Lf T : Type} [DecidableEq Qf] [DecidableEq Lf]
    {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) (β : L → Bool)
    (blk : L × Op Q → List (Lf × Op Qf)) (βf : Lf → Bool) (Ff : Lf → PF) (ωf : Lf → Bool)
    (M : Lf → Prop) (r' : Lf → Bool)
    (Inv : List (L × Op Q) → PSt Q L → PSt Qf Lf → T → Prop) (trS : T → L × Op Q → T)
    (B : Finset L) (pT : L → Bool) (V : T → L × Op Q → Prop) (I : Prop)
    (Rel : PSt Q L → T → Prop)
    (hstep : ∀ {pre rest : List (L × Op Q)} {l : L} {op : Op Q} {sC : PSt Q L}
      {sF : PSt Qf Lf} {tr : T}, pre ++ (l, op) :: rest = P → Inv ((l, op) :: rest) sC sF tr →
      (∀ s ∈ (blk (l, op)).map Prod.fst, M s → r' s = (run βf (blk (l, op)) Ff ωf sF).r s) →
      ∃ (f : PF) (w : Bool), (l ∉ B → f = 0) ∧ (I → w = pT l ∧ V tr (l, op)) ∧
        Inv rest (step (β l) l op f w sC) (run βf (blk (l, op)) Ff ωf sF) (trS tr (l, op)))
    (hend : ∀ sC sF tr, Inv [] sC sF tr → Rel sC tr)
    (hblk : ∀ x y, x ∈ P → y ∈ P → x.1 ≠ y.1 → ∀ s ∈ (blk x).map Prod.fst,
      s ∉ (blk y).map Prod.fst) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sC : PSt Q L) (sF : PSt Qf Lf) (tr : T),
      Inv rest sC sF tr → (∀ s, M s → r' s = (run βf (rest.flatMap blk) Ff ωf sF).r s) →
      ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
        Rel (run β rest G τ sC) (rest.foldl trS tr) ∧
        (I → (∀ x ∈ rest, τ x.1 = pT x.1) ∧ AllV V trS rest tr) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _ sC sF tr hinv _
    exact ⟨0, 0, fun _ _ => rfl, hend _ _ _ hinv, fun _ => ⟨by simp, trivial⟩⟩
  | cons x rest ih =>
    intro pre hpre sC sF tr hinv hr'
    obtain ⟨l, op⟩ := x
    have hlrest : l ∉ rest.map Prod.fst := by
      have h := hpre ▸ hP
      rw [List.map_append, List.nodup_append] at h
      exact (List.nodup_cons.mp h.2.1).1
    have hrB : ∀ s ∈ (blk (l, op)).map Prod.fst, M s →
        r' s = (run βf (blk (l, op)) Ff ωf sF).r s := by
      intro s hs hM
      rw [hr' s hM, List.flatMap_cons, run_append,
        run_r_of_notMem (block_notMem_rest hP hpre hblk s hs)]
    obtain ⟨f, w, hf, hw, hinv'⟩ := hstep hpre hinv hrB
    obtain ⟨G, τ, hG, hrun, hid⟩ := ih (pre ++ [(l, op)]) (by simpa using hpre) _ _ _ hinv'
      (fun s hM => by rw [hr' s hM, List.flatMap_cons, run_append])
    have hne : ∀ y ∈ rest, y.1 ≠ l := fun y hy he =>
      hlrest (he ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
    refine ⟨Function.update G l f, Function.update τ l w, fun l' hl' => ?_, ?_,
      fun hI => ⟨fun y hy => ?_, ⟨(hw hI).2, (hid hI).2⟩⟩⟩
    · by_cases h : l' = l
      · subst h
        simp [hf hl']
      · simp [h, hG l' hl']
    · rw [run_cons, List.foldl_cons]
      simp only [Function.update_self]
      rw [run_congr (β' := β) (F' := G) (ω' := τ) fun y hy => ⟨rfl, ?_, ?_⟩]
      · exact hrun
      · simp [hne y hy]
      · simp [hne y hy]
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp [(hw hI).1]
      · simp only [Function.update_of_ne (hne y hy)]
        exact (hid hI).1 y hy

/-! ### The faults and the tape separated in one picture -/

/-- **The frame decomposition of the decoded record in one picture.** The run of the simulation
with the faults `F` and the tape `ω` is the sum of its run with `F` and the zero tape from the
zero state and of its faultless run with `ω`. If the decoder `d` is additive on these two records,
and they decode to the runs of the circuit with the faults `G` and the tape `τ₀`, and without
faults and with the tape `π`, then the record decodes to the run with `G` and the tape `π + τ₀`. -/
theorem decoded_r_eq {Qf Lf : Type} [DecidableEq Qf] [DecidableEq Lf] {P : List (L × Op Q)}
    {β : L → Bool} {Pf : List (Lf × Op Qf)} {βf : Lf → Bool} (d : (Lf → Bool) → L → Bool)
    {F : Lf → PF} {ω : Lf → Bool} {S : Qf → Bool} {G G₀ : L → PF} {τ₀ τ₁ π : L → Bool}
    {s : Q → Bool} {l : L}
    (hF : (run β P G τ₀ 0).r l = d (run βf Pf F 0 0).r l)
    (hω : (run β P G₀ τ₁ ⟨s, 0⟩).r l = d (run βf Pf 0 ω ⟨S, 0⟩).r l)
    (hG₀ : ∀ l, G₀ l = 0) (hτ : ∀ x ∈ P, τ₁ x.1 = π x.1)
    (hd : d ((run βf Pf F 0 0).r + (run βf Pf 0 ω ⟨S, 0⟩).r) =
      d (run βf Pf F 0 0).r + d (run βf Pf 0 ω ⟨S, 0⟩).r) :
    d (run βf Pf F ω ⟨S, 0⟩).r l = (run β P G (π + τ₀) ⟨s, 0⟩).r l := by
  have hz : ∀ {A B : Type} (x : A → Bool), (0 : PSt A B) + ⟨x, 0⟩ = ⟨x, 0⟩ := fun x => by
    ext <;> simp
  have e := run_add βf Pf F 0 0 ω (0 : PSt Qf Lf) ⟨S, 0⟩
  rw [add_zero, zero_add, hz] at e
  have e' := run_add β P G 0 τ₀ π (0 : PSt Q L) ⟨s, 0⟩
  rw [add_zero, hz] at e'
  have e₁ : run β P G₀ τ₁ ⟨s, 0⟩ = run β P 0 π ⟨s, 0⟩ :=
    run_congr (fun x hx => ⟨rfl, hG₀ x.1, hτ x hx⟩) _
  rw [e₁] at hω
  rw [e, add_comm π, e', PSt.add_r, hd, Pi.add_apply, ← hF, ← hω]
  rfl

/-! ### The two pictures together -/

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **Lemma 14.5 from the two pictures**: if the decoded record `rX` of the `Z` measurements is that
of the X picture of `C` with the tape `πX + hX`, and the decoded record `rZ` of the `X` measurements
that of its Z picture with the tape `πZ + hZ`, then the outcome read from them is the outcome of
`C` with one tape, which is `πX + hX` at the locations of basis `X` and `πZ + hZ` at the others. -/
theorem sim_of_pictures {Gx Gz : C.L → PF} {x z : C.Q → Bool} {πx πz π hx hz rX rZ : C.L → Bool}
    (hπx : ∀ l, C.basis l = true → π l = πx l) (hπz : ∀ l, C.basis l = false → π l = πz l)
    (ex : ∀ l, C.basis l = false → rX l = (run C.basis C.prog Gx (πx + hx) ⟨x, 0⟩).r l)
    (ez : ∀ l, (!C.basis l) = false →
      rZ l = (run (fun l => !C.basis l) C.prog Gz (πz + hz) ⟨z, 0⟩).r l) :
    (C.readout fun l => if C.basis l then rZ l else rX l) = C.readout fun l =>
      if C.basis l then (run (fun l => !C.basis l) C.prog Gz
        (π + fun l => if C.basis l then hx l else hz l) ⟨z, 0⟩).r l
      else (run C.basis C.prog Gx (π + fun l => if C.basis l then hx l else hz l) ⟨x, 0⟩).r l := by
  congr 1
  funext l
  split_ifs with hb
  · rw [ez l (by simp [hb])]
    congr 1
    refine run_congr_w (fun y _ hy => ?_) _
    have hy' : C.basis y.1 = false := by simpa using hy
    simp [hy', hπz _ hy']
  · rw [ex l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun y _ hy => ?_) _
    simp [hy, hπx _ hy]

/-- **Lemma 14.5 from the two pictures**, for all tapes at once: if the decoded records of both
pictures of a simulation are, for faults of `C` at the locations of `B` and tape shifts that do not
depend on the tape, the records of the pictures of `C`, then the outcome of the simulation is that
of `C` with faults at the locations of `B` and a shifted tape. -/
theorem exists_sim_of_pictures {T : Type} {B : Finset C.L} {πx πz π rX rZ : T → C.L → Bool}
    (hπx : ∀ t l, C.basis l = true → π t l = πx t l)
    (hπz : ∀ t l, C.basis l = false → π t l = πz t l)
    (hX : ∃ (G : C.L → PF) (h : C.L → Bool), (∀ l, l ∉ B → G l = 0) ∧ ∀ t l, C.basis l = false →
      rX t l = (run C.basis C.prog G (πx t + h) 0).r l)
    (hZ : ∃ (G : C.L → PF) (h : C.L → Bool), (∀ l, l ∉ B → G l = 0) ∧ ∀ t l,
      (!C.basis l) = false → rZ t l = (run (fun l => !C.basis l) C.prog G (πz t + h) 0).r l) :
    ∃ G : C.L → Fault, (∀ l, l ∉ B → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ t, (C.readout fun l => if C.basis l then rZ t l else rX t l) = C.outcome G (π t + h) := by
  obtain ⟨Gx, hx, cx, ex⟩ := hX
  obtain ⟨Gz, hz, cz, ez⟩ := hZ
  exact ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then hx l else hz l, fun t =>
      C.sim_of_pictures (hπx t) (hπz t) (ex t) (ez t)⟩

/-- **A decoder that reads one picture sees the run of that picture**: `dX` reads the records of
the sites of basis `Z`, `dZ` those of the sites of basis `X`, and the record is `rZ` at the sites of
basis `X` and `rX` at the others. -/
theorem readout_pictures {Lf : Type} {b : Lf → Bool} {dX dZ : (Lf → Bool) → C.L → Bool}
    (hX : ∀ r r' : Lf → Bool, (∀ s, b s = false → r s = r' s) → dX r = dX r')
    (hZ : ∀ r r' : Lf → Bool, (∀ s, (!b s) = false → r s = r' s) → dZ r = dZ r')
    (rX rZ : Lf → Bool) :
    (C.readout fun l => if C.basis l then dZ (fun s => if b s then rZ s else rX s) l
      else dX (fun s => if b s then rZ s else rX s) l) =
      C.readout fun l => if C.basis l then dZ rZ l else dX rX l := by
  rw [hX (fun s => if b s then rZ s else rX s) rX fun s hs => by simp [hs],
    hZ (fun s => if b s then rZ s else rX s) rZ fun s hs => by
      simp [show b s = true by simpa using hs]]

/-! ### The outcome distributions -/

variable {C} {α : Type} [Fintype α] [DecidableEq α] [Fintype Out] [DecidableEq Out]
  {π : (α → Bool) →+ (C.L → Bool)} {B : Finset C.L} {g : (α → Bool) → Out}

/-- **Lemma 14.5 for the outcome distributions**: if the outcome `g` of a simulation is that of `C`
with faults at the locations of `B` and a shifted tape, then its law is that of a realization of the
noisy circuit `C` confined to `B`. -/
theorem exists_real_of_sim (hπ : Function.Surjective π)
    (hs : ∃ G : C.L → Fault, (∀ l, l ∉ B → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ ω, g ω = C.outcome G (π ω + h)) :
    ∃ r : (noisy C).Real B, (noisy C).out r = lawOf g := by
  obtain ⟨G, hG, h, hout⟩ := hs
  refine ⟨⟨G, hG⟩, ?_⟩
  rw [show g = fun ω => C.outcome G (π ω + h) from funext hout]
  exact (lawOf_comp_add π hπ h (C.outcome G)).symm

end Circuit

end CSSTower
