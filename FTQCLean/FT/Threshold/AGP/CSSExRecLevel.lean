/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecCount
import FTQCLean.FT.Threshold.AGP.CSSAttemptsNoisy

/-!
# One level of the threshold theorem for the noisy simulation `FT(C)`

The simulation `FT(C)` of a CSS circuit `C` with `M + 1` attempts per verified ancilla reduces to
`C` itself: adversarial local stochastic noise of rate `q ≤ 1 / 38925` on `FT(C)` has the outcome
distribution of adversarial local stochastic noise of rate `38 925 q²` on `C`, with the same hidden
variable (`AGP.Compile.levelReduces_ftN`). This is Theorem 14.6 of Gottesman for one level, with
the enumerators of eq. (14.33).

The proof composes three steps.

* The faults at the placeholder waits of `FT(C)` do not change its outcome distribution
  (`AGP.Compile.noisy_out_ftN`), and the restriction of the noise to the other locations is
  local stochastic with the same rates (`AdvNoise.toLeft`). On these locations the outcome
  distribution is that of `FT(C)` with one attempt per ancilla, at the faults of the attempts used
  (`AGP.Compile.ftLaw`).
* The decoded semantics of `FT(C)` (`AGP.Compile.psft`) and Procedure 14.1 give, for faults on a
  fault path `Φ`, a realization of `C` on its wiring whose faults are confined to the bad
  locations of `Φ` and whose measurement records are the decoded records. It is a run of `C` with
  faults on the bad locations and the same records (`AGP.Compile.exists_fault_of_real`).
* The outcome of `FT(C)` is the readout of the decoded records shifted by the records of `C`
  without faults at the decoded tape (`AGP.Compile.outcome_ft_eq`); the decoded tape is uniform
  (`AGP.Compile.lawOf_tapeC`), and the shift by the flips of the preparations does not change the
  law of the uniform tape. So the outcome distribution of the run of `C` is that of `FT(C)`
  (`AGP.Compile.lawOf_outcome_of_record`).

## Main definitions

* `AGP.Compile.ftLaw`: `FT(C)` with attempts, on the locations of its attempts.
* `AGP.Compile.levelReductionFT`: Lemma 14.5 for `FT(C)` with attempts.

## Main statements

* `AGP.Compile.levelReduces_ftN`: the noisy simulation `FT(C)` with at least `3` attempts per
  ancilla, at rate `q ≤ 1 / 38925`, reduces to the noisy circuit `C` at rate `38 925 q²`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Lemma 14.5, Procedure 14.1, Theorem 14.6, Section 14.5.2 (eq. (14.33)); P. Aliferis,
D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower OneBlock

variable {Out : Type} {C : CSSTower.Circuit Out}

/-- The point mass determines its point. -/
theorem eq_of_dirac_eq {α : Type*} [DecidableEq α] {o o' : α}
    (h : PostSelect.dirac o = PostSelect.dirac o') : o = o' := by
  have e := congrFun h o
  simp only [PostSelect.dirac, ↓reduceIte] at e
  split_ifs at e with h'
  · exact h'
  · exact absurd e one_ne_zero

/-- **A realization of `C` on its wiring is a run of `C` with faults on the same locations**,
with the same measurement records. -/
theorem exists_fault_of_real {B : Finset C.L} (r : (dagRec C).toNoisy.Real B) :
    ∃ G : C.L → Fault, (∀ l ∉ B, G l = 0) ∧
      ∀ l, C.isMeasAt l = true → C.record G 0 l = r.val.2 l := by
  choose f hf using fun j => CSSTower.Circuit.exists_fault_at (C := C) 0 j r.val.1 (r.val.2 j)
  classical
  let G : C.L → Fault := fun j => if j ∈ B then f j else 0
  have hG : ∀ j ∉ B, G j = (0 : C.L → Fault) j := fun j hj => by simp [G, hj]
  have hx : r.val.1 = (C.dagWith G 0).ideal := by
    refine (C.dagWith G 0).eq_ideal fun k => ?_
    by_cases hk : k.val.1 ∈ B
    · exact ((hf k.val.1 G (by simp [G, hk])).1 k rfl).symm
    · rw [r.property.1 k hk]
      exact congrFun (congrFun (CSSTower.Circuit.dagWith_act_congr 0 (hG _ hk)).symm _) _
  refine ⟨G, fun l hl => by simp [G, hl], fun l hm => ?_⟩
  rw [← CSSTower.Circuit.res_dagWith_ideal, ← hx]
  by_cases hl : l ∈ B
  · exact (hf l G (by simp [G, hl])).2 hm
  · rw [r.property.2 l hl]
    exact congrFun (CSSTower.Circuit.dagWith_res_congr 0 (hG _ hl)) _

/-- The record of `C` without faults on the values of the flips is the record of `C` without
faults at the tape of the flips. -/
theorem res_flipVal (ψ : Site C.prog → Fault) (l : C.L) :
    (C.dagAt 0).res l (flipVal C ψ) = C.record 0 (prepFlip C ψ) l := by
  rw [CSSTower.Circuit.dagAt, CSSTower.Circuit.dagWith_res_tape 0 0 (prepFlip C ψ) l, flipVal,
    CSSTower.Circuit.res_dagWith_ideal]

/-- Without choices the outcome of `FT(D)` is that of `FT(C)`. -/
theorem outcome_ftS_toSelect (zf : Lnk C.prog → Bool) (F : Site C.prog → Fault)
    (ω : Site C.prog → Bool) : (ftS C.toSelect zf).outcome F ω = (ft C zf).outcome F ω := by
  have h : (ftS C.toSelect zf).outcome = ((ft C zf).toSelect).outcome :=
    eq_of_heq (congr_arg_heq SelectCircuit.outcome (ftS_toSelect C zf))
  exact (congrFun (congrFun h F) ω).trans (CSSTower.Circuit.outcome_toSelect (ft C zf) F ω)

variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- **A run of `C` with the decoded records of `FT(C)` has the outcome distribution of `FT(C)`**
when measurements are destructive: the decoded records differ from the records of the run of
`FT(C)` by the records of `C` without faults at the decoded tape, which is uniform, and from
the records of `C` at the tape `ω` by the records at `ω` plus the flips. -/
theorem lawOf_outcome_of_record (hMD : C.IsMeasDestructive) {ψ : Site C.prog → Fault}
    {G : C.L → Fault} (h : ∀ l, C.isMeasAt l = true → C.record G 0 l = psDecR C ψ l) :
    lawOf (C.outcome G) = lawOf ((ft C fun _ => true).outcome ψ) := by
  set g : (C.L → Bool) → Out := fun ω' => C.readout fun l =>
    C.isMeasAt l && (decR C (fun _ => true) ψ (0 : Site C.prog → Bool) l + C.record 0 ω' l)
    with hg
  have h1 : (ft C fun _ => true).outcome ψ = fun ω => g (tapeC C ω) := by
    funext ω
    exact outcome_ft_eq hMD ψ ω
  have h2 : C.outcome G = fun ω' => g (AddMonoidHom.id _ ω' + prepFlip C ψ) := by
    funext ω'
    simp only [CSSTower.Circuit.outcome, hg, AddMonoidHom.id_apply]
    congr 1
    funext l
    cases hm : C.isMeasAt l
    · rw [CSSTower.Circuit.record_eq_false G ω' hm]
      rfl
    · have e : C.record G ω' = C.record G 0 + C.record 0 ω' := by
        simpa using C.record_add_tape G 0 ω'
      rw [Bool.true_and, e, C.record_add_tape, Pi.add_apply, Pi.add_apply, h l hm, psDecR,
        res_flipVal]
      generalize decR C (fun _ => true) ψ (0 : Site C.prog → Bool) l = a
      generalize C.record 0 ω' l = b
      generalize C.record 0 (prepFlip C ψ) l = c
      revert a b c
      decide
  rw [h2, lawOf_comp_add _ (fun x => ⟨x, rfl⟩), h1]
  exact (lawOf_tapeC g).symm

variable (C) in
/-- **The simulation `FT(C)` with `M + 1` attempts per ancilla, on the locations of its attempts**:
a realization is a fault at every location of an attempt, and its outcome distribution is that of
`FT(C)` with one attempt per ancilla at the faults of the attempts used, the first accepted
attempt of every ancilla, else its last one (P. Aliferis, D. Gottesman and J. Preskill, §8.3). -/
noncomputable def ftLaw (M : ℕ) : NoisyCircuit (SiteN C.prog M) Out where
  Real Φ := {φ : SiteN C.prog M → Fault // ∀ s ∉ Φ, φ s = 0}
  out φ := lawOf ((ft C fun _ => true).outcome
    (PSWiring.Acc.pull φ.val ((accS C.prog C.basis fun _ => true).used φ.val)))
  ideal := lawOf ((ft C fun _ => true).outcome 0)
  isProbDist_out _ := isProbDist_lawOf _
  isProbDist_ideal := isProbDist_lawOf _
  out_empty φ := by
    have h0 : φ.val = 0 := funext fun s => φ.property s (notMem_empty _)
    have hp : PSWiring.Acc.pull φ.val ((accS C.prog C.basis fun _ => true).used φ.val) = 0 := by
      funext s
      change φ.val _ = 0
      rw [h0]
      rfl
    simp only [hp]
    rfl

variable (hPI : C.IsPrepInit) (hMF : C.IsMeasFinal) (hMD : C.IsMeasDestructive)

/-- **Lemma 14.5 and Procedure 14.1 for the simulation `FT(C)` with attempts**: the bad locations
of `C` and the malignant sets are those of the decoded semantics (`PSDag.PSFT.levelReduction` of
`AGP.Compile.psft`); a realization of `FT(C)` on a fault path has the outcome distribution of a
run of `C` with faults on its bad locations. -/
noncomputable def levelReductionFT (M : ℕ) : LevelReduction (ftLaw C M) (CSSTower.noisy C) where
  bad := ((psft hMD hPI hMF).levelReduction (M + 1)).bad
  malignant := ((psft hMD hPI hMF).levelReduction (M + 1)).malignant
  sim {Φ} φ := by
    obtain ⟨r', hr'⟩ := ((psft hMD hPI hMF).levelReduction (M + 1)).sim (Φ := Φ) φ
    set ψ : Site C.prog → Fault :=
      PSWiring.Acc.pull φ.val ((accS C.prog C.basis fun _ => true).used φ.val) with hψ
    change PostSelect.dirac (fun l => C.isMeasAt l && r'.val.2 l) =
      PostSelect.dirac (fun l => C.isMeasAt l && psDecR C ψ l) at hr'
    have e := eq_of_dirac_eq hr'
    obtain ⟨G, hG0, hG⟩ := exists_fault_of_real r'
    refine ⟨⟨G, hG0⟩, ?_⟩
    change lawOf (C.outcome G) = lawOf ((ft C fun _ => true).outcome ψ)
    refine lawOf_outcome_of_record hMD fun l hm => ?_
    have el := congrFun e l
    simp only [hm, Bool.true_and] at el
    rw [hG l hm, el]
  exists_disjoint_witness := ((psft hMD hPI hMF).levelReduction (M + 1)).exists_disjoint_witness

include hPI hMF hMD in
/-- **One level for `FT(C)` with attempts, on the locations of its attempts**: noise of rate
`q ≤ 1 / 38925` reduces to noise of rate `38 925 q²` on `C` with at least `3` attempts per
ancilla (Gottesman, Theorem 14.6 and eq. (14.33)). -/
theorem levelReduces_ftLaw {M : ℕ} (hM : 2 ≤ M) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925)
    (I : Type*) [Fintype I] : LevelReduces I (ftLaw C M) (CSSTower.noisy C) q (38925 * q ^ 2) :=
  (levelReductionFT hPI hMF hMD M).levelReduces fun j =>
    enumerator_psft_le hMD hPI hMF hM hq0 hq j

include hPI hMF hMD in
/-- **One level of the threshold theorem for the noisy simulation `FT(C)` with attempts**
(Gottesman, Theorem 14.6 with eq. (14.33); P. Aliferis, D. Gottesman and J. Preskill, §8.3):
adversarial local stochastic noise of rate `q ≤ 1 / 38925` on `FT(C)` with `M + 1 ≥ 3` attempts
per verified ancilla has the outcome distribution of adversarial local stochastic noise of rate
`38 925 q²` on `C`, with the same hidden variable, when the preparations of `C` initialize
their qubits, its measurements are final and destructive. -/
theorem levelReduces_ftN {M : ℕ} (hM : 2 ≤ M) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925)
    (I : Type*) [Fintype I] :
    LevelReduces I (ftN C.toSelect (fun _ => true) M).noisy (CSSTower.noisy C) q
      (38925 * q ^ 2) := by
  intro ν hν
  let res : ∀ {Φ : Finset (ftN C.toSelect (fun _ => true) M).L},
      (ftN C.toSelect (fun _ => true) M).noisy.Real Φ → (ftLaw C M).Real Φ.toLeft := fun {_} F =>
    ⟨fun s => F.val (Sum.inl s), fun s hs => F.property (Sum.inl s) fun h =>
      hs (Finset.mem_toLeft.mpr h)⟩
  have hres : ∀ {Φ : Finset (ftN C.toSelect (fun _ => true) M).L}
      (F : (ftN C.toSelect (fun _ => true) M).noisy.Real Φ),
      (ftLaw C M).out (res F) = (ftN C.toSelect (fun _ => true) M).noisy.out F := by
    intro Φ F
    rw [noisy_out_ftN]
    change lawOf ((ft C fun _ => true).outcome _) = _
    congr 1
    funext ω
    exact (outcome_ftS_toSelect _ _ ω).symm
  obtain ⟨ν', h1, h2⟩ := levelReduces_ftLaw hPI hMF hMD hM hq0 hq I (ν.toLeft res)
    fun a => (AdvNoise.rate_toLeft res ν a).trans_le (hν _)
  exact ⟨ν', h1.trans (AdvNoise.out_toLeft res hres ν), h2⟩

end Compile

end AGP
