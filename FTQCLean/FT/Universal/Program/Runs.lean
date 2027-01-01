/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.QOp
import FTQCLean.FT.Universal.Program.Translate

/-!
# The runs of a part of the program of a circuit with feed-forward, vector by vector

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (items 4 and 5:
measurements during the circuit, classical results controlling later locations) and Sections 13.3.2
and 13.4.

The program of a circuit with feed-forward (`FProg.progKs`) translates a location `x` of the circuit
into the locations `trOp A x`: a measurement is a `CNOT` onto the record qubit of `x`, in `|0⟩`,
followed by the `Z` measurement of the record qubit; a wait is a Hadamard gate or a phase gate
chosen on the record in the memory. Run without faults on a list `P` of locations, sorted by rank,
with given outcomes `o` of the measurements, the translations map a vector `ψ` of the qubits of
the circuit, with the record qubits of `P` in `|0⟩` and the others in any basis state `c`, into the
span of the branches of `P` consistent with `o`: the Kraus operator of the branch applied to `ψ`,
the record of the branch written in the record qubits. This is the vector form of
`FProg.runK_prefix`, for any list of locations sorted by rank and from any configuration of the
record qubits outside `P`, as the runs of a part of the program from an arbitrary initial state
need.

## Main definitions

* `FProg.trSteps`: the steps of the translation of a location, without fault.
* `FProg.brKS`: the Kraus operator of a branch of a list of locations, the flags read on its record.
* `FProg.brSpan`: the vectors of the branches consistent with the outcomes.

## Main statements

* `FProg.runOps_trSteps`: **the runs of the translations of a list of locations.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.3.2 and 13.4.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

/-- The bit shown by a location of a program whose measurement shows `o`. -/
def kbit {Q : Type} (o : F2) : QK Q → F2
  | .measZ _ => o
  | _ => 0

section Sp

variable {Q R : Type} [Fintype Q] [DecidableEq Q]

/-- **A location without fault whose gates showing `x` are one operator `G`** performs a multiple
of `G`. -/
theorem exists_smul_of_mem_sp {a : QOp Q R} {r : R} {x : F2} {G : Matrix (Q → F2) (Q → F2) ℂ}
    (hg : ∀ o, a.bit o = x → a.gate r o = G) {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : N ∈ a.sp False r x) : ∃ k : ℂ, N = k • G := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨h, -⟩ | ⟨o, ho, rfl⟩
    · exact h.elim
    · exact ⟨1, by rw [one_smul, hg o ho]⟩
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add M M' _ _ h h' =>
    obtain ⟨k, rfl⟩ := h
    obtain ⟨k', rfl⟩ := h'
    exact ⟨k + k', (add_smul _ _ _).symm⟩
  | smul c M _ h =>
    obtain ⟨k, rfl⟩ := h
    exact ⟨c * k, smul_smul _ _ _⟩

/-- **A location without fault maps a vector into a subspace** if every gate showing `x` does. -/
theorem mulVec_mem_of_mem_sp {a : QOp Q R} {r : R} {x : F2} {v : (Q → F2) → ℂ}
    {S : Submodule ℂ ((Q → F2) → ℂ)} (hg : ∀ o, a.bit o = x → a.gate r o *ᵥ v ∈ S)
    {N : Matrix (Q → F2) (Q → F2) ℂ} (hN : N ∈ a.sp False r x) : N *ᵥ v ∈ S := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨h, -⟩ | ⟨o, ho, rfl⟩
    · exact h.elim
    · exact hg o ho
  | zero => rw [zero_mulVec]; exact S.zero_mem
  | add M M' _ _ h h' => rw [add_mulVec]; exact S.add_mem h h'
  | smul c M _ h => rw [smul_mulVec]; exact S.smul_mem c h

end Sp

namespace FProg

open CSSTower HTower STower MTower SteaneCh

variable {Out : Type} (A : FCircuit Out)

/-- **The steps of the translation of a location**, without fault, its measurement showing the bit
`o x.1`. -/
def trSteps (o : A.C.L → F2) (x : A.C.L × Op A.C.Q) : List (Step (UQ A) (UQ A → F2)) :=
  (trOp A x).map fun a => (a.op, False, kbit (o x.1) a)

/-- **A branch of a list `P` of locations consistent with the outcomes `o`**: the outcome `false`
outside `P`, and the outcome `o` at the measurements of `P`. -/
def Cons (o : A.C.L → F2) (P : List (A.C.L × Op A.C.Q)) (m : A.C.L → Bool) : Prop :=
  (∀ l, l ∉ P.map Prod.fst → m l = false) ∧ ∀ x ∈ P, isMeas x.2 = true → F2.ofBool (m x.1) = o x.1

/-- **The Kraus operator of the branch `m` of a list `P` of locations**, the flags read on the
record of `P`. -/
noncomputable def brKS (P : List (A.C.L × Op A.C.Q)) (m : A.C.L → Bool) :
    Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  skprod A.C.basis (A.had (qrec A.C.basis 0 P m)) (A.ph (qrec A.C.basis 0 P m)) A.C.dg 0 P m

/-- **The vectors of the branches of `P` consistent with `o`**, from the vector `ψ` with the record
qubits in the configuration `c`. -/
noncomputable def brSpan (o : A.C.L → F2) (P : List (A.C.L × Op A.C.Q)) (c : Option A.C.L → F2)
    (ψ : (A.C.Q → F2) → ℂ) : Submodule ℂ ((UQ A → F2) → ℂ) :=
  Submodule.span ℂ {v | ∃ m, Cons A o P m ∧
    v = liftR A (c + cfgOf A (qrec A.C.basis 0 P m)) (brKS A P m *ᵥ ψ)}

variable {A}

/-- The fault-free record flip. -/
theorem add_flipOf_zero (β b : Bool) (l : A.C.L) : b + flipOf β ((0 : A.C.L → Fault) l) = b := by
  cases β <;> cases b <;> rfl

/-- The record of `P` followed by `(l, op)` on a branch with the outcome `b` at `l`. -/
theorem qrec_snoc_update {P : List (A.C.L × Op A.C.Q)} {l : A.C.L} (hl : l ∉ P.map Prod.fst)
    (op : Op A.C.Q) (m : A.C.L → Bool) (b : Bool) :
    qrec A.C.basis 0 (P ++ [(l, op)]) (Function.update m l b) =
      qupd l op b (qrec A.C.basis 0 P m) := by
  rw [qrec_snoc, qrec_update _ _ hl, Function.update_self, add_flipOf_zero]

/-- **The Kraus operator of a branch of `P` followed by a location**, for `P` sorted by rank below
the location. -/
theorem brKS_snoc (hA : Plain A) {P : List (A.C.L × Op A.C.Q)} {l : A.C.L} (op : Op A.C.Q)
    (hl : l ∉ P.map Prod.fst) (hrk : ∀ y ∈ P, A.rk y.1 ≤ A.rk l) (m : A.C.L → Bool) (b : Bool) :
    brKS A (P ++ [(l, op)]) (Function.update m l b) =
      skraus false (A.had (fun _ => false) l) (A.ph (qrec A.C.basis 0 P m) l) (A.C.dg l) op 0 b *
        brKS A P m := by
  have hr : ∀ j, j ≠ l → qrec A.C.basis 0 (P ++ [(l, op)]) (Function.update m l b) j =
      qrec A.C.basis 0 P m j := fun j hj => by
    rw [qrec_snoc_update hl, qupd_of_ne hj]
  rw [brKS, skprod_snoc, Function.update_self, skprod_update _ _ _ _ _ hl, hA.basis, hA.had]
  congr 1
  · congr 1
    exact (A.causal.flags _ _ _ fun j hj => hr j fun e => (lt_irrefl _) (e ▸ hj)).2
  · refine ATower.skprod_congr_flags _ _ _ _ _ fun y hy => A.causal.flags _ _ _ fun j hj => hr j ?_
    rintro rfl
    exact absurd (hrk y hy) (not_le.mpr hj)

/-- Adding a configuration that vanishes at `y₀` commutes with writing at `y₀`. -/
theorem add_update_of_eq_zero {Y : Type} [DecidableEq Y] {c : Y → F2} {y₀ : Y} (hc : c y₀ = 0)
    (f : Y → F2) (z : F2) : c + Function.update f y₀ z = Function.update (c + f) y₀ z := by
  funext y
  by_cases h : y = y₀
  · subst h; simp [hc]
  · simp [h]

/-- The memory after the translation of a location: a measurement writes its record. -/
theorem runMem_trSteps (o : A.C.L → F2) (l : A.C.L) (op : Op A.C.Q) (ρ : A.C.L → Bool) (b : Bool)
    (hb : isMeas op = true → F2.ofBool b = o l) :
    runMem (trSteps A o (l, op)) (memOf A ρ) = memOf A (qupd l op b ρ) := by
  cases op with
  | prep q => rfl
  | cnot a d h => rfl
  | meas q =>
    change Function.update (memOf A ρ) (.inr (some l)) (o l) = _
    rw [← hb rfl, ← memOf_update]
    rfl
  | wait q =>
    unfold trSteps trOp
    split_ifs <;> rfl

/-- The record qubit of a location outside `P` is in `|0⟩` on the branches of `P`. -/
theorem add_cfgOf_some_eq_zero {P : List (A.C.L × Op A.C.Q)} {l : A.C.L} (hl : l ∉ P.map Prod.fst)
    {c : Option A.C.L → F2} (hc : c (some l) = 0) (m : A.C.L → Bool) :
    (c + cfgOf A (qrec A.C.basis 0 P m)) (some l) = 0 := by
  change c (some l) + F2.ofBool (qrec A.C.basis 0 P m l) = 0
  rw [qrec_notMem _ _ hl, hc]
  rfl

/-- **The vector of a branch of `P` followed by `(l, op)`**, with the outcome `b` at `l`. -/
theorem mem_brSpan_snoc (hA : Plain A) (o : A.C.L → F2) {P : List (A.C.L × Op A.C.Q)} {l : A.C.L}
    (op : Op A.C.Q) (hl : l ∉ P.map Prod.fst) (hrk : ∀ y ∈ P, A.rk y.1 ≤ A.rk l)
    (c : Option A.C.L → F2) (ψ : (A.C.Q → F2) → ℂ) {m : A.C.L → Bool} (hm : Cons A o P m)
    (b : Bool) (hb : isMeas op = true → F2.ofBool b = o l) :
    liftR A (c + cfgOf A (qupd l op b (qrec A.C.basis 0 P m)))
      (skraus false (A.had (fun _ => false) l) (A.ph (qrec A.C.basis 0 P m) l) (A.C.dg l) op 0 b *ᵥ
        (brKS A P m *ᵥ ψ)) ∈ brSpan A o (P ++ [(l, op)]) c ψ := by
  refine Submodule.subset_span ⟨Function.update m l b, ⟨fun j hj => ?_, fun x hx hxm => ?_⟩, ?_⟩
  · have hj' : j ≠ l := fun e => hj (by simp [e])
    rw [Function.update_of_ne hj']
    exact hm.1 j fun h => hj (by simp [h])
  · rcases List.mem_append.1 hx with hx | hx
    · have hxl : x.1 ≠ l := fun e => hl (by rw [← e]; exact List.mem_map_of_mem hx)
      rw [Function.update_of_ne hxl]
      exact hm.2 x hx hxm
    · obtain rfl := List.mem_singleton.1 hx
      rw [Function.update_self]
      exact hb hxm
  · rw [qrec_snoc_update hl, brKS_snoc hA op hl hrk, mulVec_mulVec]

/-- The phase gate `S` is the gate `diag(1, i)` up to a phase. -/
theorem sgate_false_eq {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) :
    STower.sgate false q = Complex.exp (-(Real.pi / 4 * Complex.I)) • place1 q (phaseM 1) := by
  rw [STower.sgate, ite_eq_right Bool.false_ne_true, Clifford.phaseGate, Clifford.rot,
    rot_pi_div_four_eq, ← place1_smul]
  rfl

/-- The phase gate `S†` is the gate `diag(1, -i)` up to a phase. -/
theorem sgate_true_eq {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) :
    STower.sgate true q =
      star (Complex.exp (-(Real.pi / 4 * Complex.I))) • place1 q (phaseM 3) := by
  rw [STower.sgate, ite_eq_left rfl, Clifford.phaseGate, Clifford.rot, rot_pi_div_four_eq]
  change (place1 q _)ᴴ = _
  rw [place1_conjTranspose, conjTranspose_smul, phaseM_one_conjTranspose, place1_smul]

/-- **One location without fault on the vector of a branch of `P`.** -/
theorem trSteps_mulVec_mem (hA : Plain A) (o : A.C.L → F2) {P : List (A.C.L × Op A.C.Q)}
    {l : A.C.L} (op : Op A.C.Q) (hl : l ∉ P.map Prod.fst) (hrk : ∀ y ∈ P, A.rk y.1 ≤ A.rk l)
    (c : Option A.C.L → F2) (hc : c (some l) = 0) (ψ : (A.C.Q → F2) → ℂ) {m : A.C.L → Bool}
    (hm : Cons A o P m) {N : Matrix (UQ A → F2) (UQ A → F2) ℂ}
    (hN : N ∈ runOps (trSteps A o (l, op)) (memOf A (qrec A.C.basis 0 P m))) :
    N *ᵥ liftR A (c + cfgOf A (qrec A.C.basis 0 P m)) (brKS A P m *ᵥ ψ) ∈
      brSpan A o (P ++ [(l, op)]) c ψ := by
  have hc0 := add_cfgOf_some_eq_zero hl hc m
  have hmem := mem_brSpan_snoc hA o op hl hrk c ψ hm
  cases op with
  | prep q =>
    rw [trSteps, show trOp A (l, .prep q) = [.prep (.inl q)] from rfl, List.map_singleton,
      runOps_singleton] at hN
    refine mulVec_mem_of_mem_sp (fun x _ => ?_) hN
    change place1 (Sum.inl q : UQ A) (Matrix.single (0 : F2) x (1 : ℂ)) *ᵥ _ ∈ _
    rw [place1_inl_mulVec_liftR]
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · have h := hmem false fun h => absurd h (by simp [isMeas])
      simp only [qupd, skraus, hkraus_zero, baseH, baseKraus_prep_mulVec] at h
      exact h
    · have h := hmem true fun h => absurd h (by simp [isMeas])
      simp only [qupd, skraus, hkraus_zero, baseH, baseKraus_prep_mulVec] at h
      exact h
  | cnot a d had =>
    rw [trSteps, show trOp A (l, .cnot a d had) = [.cx (.inl a) (.inl d)] from rfl,
      List.map_singleton, runOps_singleton] at hN
    obtain ⟨k, rfl⟩ := exists_smul_of_mem_sp (G := cxQ (Sum.inl a : UQ A) (Sum.inl d))
      (fun _ _ => rfl) hN
    rw [smul_mulVec, cxQ_inl_mulVec_liftR A _ _ a d had]
    refine Submodule.smul_mem _ k ?_
    have h := hmem false fun h => absurd h (by simp [isMeas])
    simp only [qupd, skraus, hkraus_zero, baseH, baseKraus, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  | meas q =>
    rw [trSteps, show trOp A (l, .meas q) = [.cx (.inl q) (.inr (some l)), .measZ (.inr (some l))]
      from rfl, List.map_cons, List.map_singleton, runOps_cons, runOps_singleton] at hN
    refine Submodule.mul_induction_on hN (fun N₂ h₂ N₁ h₁ => ?_) fun N N' h h' => ?_
    · obtain ⟨k₁, rfl⟩ := exists_smul_of_mem_sp
        (G := cxQ (Sum.inl q : UQ A) (Sum.inr (some l))) (fun _ _ => rfl) h₁
      obtain ⟨k₂, rfl⟩ := exists_smul_of_mem_sp
        (G := place1 (Sum.inr (some l) : UQ A) (hZ (o l))) (fun o' ho' => by
          change o' = o l at ho'
          subst ho'
          rfl) h₂
      rw [smul_mul_smul_comm, smul_mulVec, ← mulVec_mulVec, measZ_mulVec_cx_liftR A _ _ l q _ hc0]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨b, hb⟩ : ∃ b : Bool, F2.ofBool b = o l := by
        rcases F2.eq_zero_or_eq_one (o l) with h | h
        · exact ⟨false, h.symm⟩
        · exact ⟨true, h.symm⟩
      have h := hmem b fun _ => hb
      simp only [qupd, skraus, hkraus_zero, baseH, baseKraus, Bool.false_eq_true, ↓reduceIte,
        cfgOf_update, add_update_of_eq_zero hc, hb] at h
      exact h
    · rw [add_mulVec]
      exact Submodule.add_mem _ h h'
  | wait q =>
    by_cases hh : A.had (fun _ => false) l = true
    · rw [trSteps, show trOp A (l, .wait q) = [.had (.inl q)] by simp [trOp, hh],
        List.map_singleton, runOps_singleton] at hN
      obtain ⟨k, rfl⟩ := exists_smul_of_mem_sp (G := place1 (Sum.inl q : UQ A) hadM)
        (fun _ _ => rfl) hN
      rw [smul_mulVec, place1_inl_mulVec_liftR, hadM_eq]
      refine Submodule.smul_mem _ k ?_
      have h := hmem false fun h => absurd h (by simp [isMeas])
      simp only [qupd, skraus, hA.excl _ _ hh, hkraus_zero, baseH, hh, Bool.false_eq_true,
        ↓reduceIte] at h
      exact h
    · have hh' : A.had (fun _ => false) l = false := by simpa using hh
      rw [trSteps, show trOp A (l, .wait q) = [.phase (.inl q) fun m =>
          if A.ph (recOf A m) l then (if A.C.dg l then 3 else 1) else 0] by simp [trOp, hh'],
        List.map_singleton, runOps_singleton] at hN
      obtain ⟨k, rfl⟩ := exists_smul_of_mem_sp (G := place1 (Sum.inl q : UQ A)
        (phaseM (if A.ph (qrec A.C.basis 0 P m) l then (if A.C.dg l then 3 else 1) else 0)))
        (fun _ _ => by
          change place1 _ (phaseM (if A.ph (recOf A (memOf A _)) l then _ else _)) = _
          rw [recOf_memOf]) hN
      rw [smul_mulVec, place1_inl_mulVec_liftR]
      refine Submodule.smul_mem _ k ?_
      have h := hmem false fun h => absurd h (by simp [isMeas])
      simp only [qupd, skraus, hh', hkraus_zero, baseH, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hp : A.ph (qrec A.C.basis 0 P m) l
      · simp only [hp, ↓reduceIte, STower.faultX_zero, STower.faultZ_zero, toF_zero,
          pmat_zero_zero, Matrix.one_mul] at h ⊢
        have hk : Complex.exp (-(Real.pi / 4 * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
        cases hd : A.C.dg l
        · rw [hd, sgate_false_eq, smul_mulVec, liftR_smul] at h
          simpa only [Bool.false_eq_true, ↓reduceIte, inv_smul_smul₀ hk] using
            Submodule.smul_mem _ (Complex.exp (-(Real.pi / 4 * Complex.I)))⁻¹ h
        · rw [hd, sgate_true_eq, smul_mulVec, liftR_smul] at h
          simpa only [↓reduceIte, inv_smul_smul₀ (star_ne_zero.2 hk)] using
            Submodule.smul_mem _ (star (Complex.exp (-(Real.pi / 4 * Complex.I))))⁻¹ h
      · have h0 : phaseM 0 = 1 := by
          rw [phaseM, ← diagonal_one]
          congr 1
          funext b
          simp
        simp only [hp, Bool.false_eq_true, ↓reduceIte, h0, place1_one, one_mulVec, baseKraus]
          at h ⊢
        exact h

/-- **The runs of the translations of a list of locations**, sorted by rank, without fault and with
the outcomes `o` at the measurements, from the vector `ψ` with the record qubits of the list in
`|0⟩` and the others in the configuration `c`: the memory holds the record of any branch
consistent with `o`, and the vectors are in the span of these branches. -/
theorem runOps_trSteps (hA : Plain A) (o : A.C.L → F2) (c : Option A.C.L → F2)
    (ψ : (A.C.Q → F2) → ℂ) : ∀ P : List (A.C.L × Op A.C.Q), (P.map Prod.fst).Nodup →
      P.Pairwise (fun x y => A.rk x.1 ≤ A.rk y.1) → (∀ x ∈ P, c (some x.1) = 0) →
        (∀ m, Cons A o P m →
          runMem (P.flatMap (trSteps A o)) 0 = memOf A (qrec A.C.basis 0 P m)) ∧
        ∀ N ∈ runOps (P.flatMap (trSteps A o)) 0, N *ᵥ liftR A c ψ ∈ brSpan A o P c ψ := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _ _
    refine ⟨fun m _ => (memOf_zero A).symm, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Submodule.mem_one.1 hN
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    refine Submodule.smul_mem _ k (Submodule.subset_span ⟨0, ⟨fun _ _ => rfl,
      fun x hx => absurd hx List.not_mem_nil⟩, ?_⟩)
    rw [show qrec A.C.basis 0 [] 0 = 0 from rfl, cfgOf_zero, add_zero,
      show brKS A [] 0 = 1 from rfl, one_mulVec]
  | append_singleton P x ih =>
    obtain ⟨l, op⟩ := x
    intro hnd hsort hc
    have hnd2 := hnd
    rw [List.map_append, List.nodup_append] at hnd2
    have hl : l ∉ P.map Prod.fst := fun h => hnd2.2.2 _ h _ (List.mem_singleton_self _) rfl
    have hrk : ∀ y ∈ P, A.rk y.1 ≤ A.rk l := fun y hy =>
      (List.pairwise_append.1 hsort).2.2 y hy (l, op) (List.mem_singleton_self _)
    have hcl : c (some l) = 0 := hc (l, op) (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨ih1, ih2⟩ := ih hnd2.1 (hsort.sublist (List.sublist_append_left _ _))
      fun x hx => hc x (List.mem_append_left _ hx)
    have hCons : ∀ m, Cons A o (P ++ [(l, op)]) m → Cons A o P (Function.update m l false) := by
      intro m hm
      refine ⟨fun j hj => ?_, fun y hy hym => ?_⟩
      · by_cases e : j = l
        · subst e
          exact Function.update_self ..
        · rw [Function.update_of_ne e]
          exact hm.1 j (by simp [hj, e])
      · have hyl : y.1 ≠ l := fun e => hl (by rw [← e]; exact List.mem_map_of_mem hy)
        rw [Function.update_of_ne hyl]
        exact hm.2 y (List.mem_append_left _ hy) hym
    refine ⟨fun m hm => ?_, fun N hN => ?_⟩
    · have e : qrec A.C.basis 0 (P ++ [(l, op)]) m = qupd l op (m l) (qrec A.C.basis 0 P m) := by
        rw [← qrec_snoc_update hl op m (m l), Function.update_eq_self]
      rw [List.flatMap_append, List.flatMap_singleton, runMem_append, ih1 _ (hCons m hm),
        qrec_update _ _ hl, e]
      exact runMem_trSteps o l op _ (m l)
        (hm.2 (l, op) (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [List.flatMap_append, List.flatMap_singleton, runOps_append] at hN
    have key : ∀ w ∈ brSpan A o P c ψ, ∀ N' ∈ runOps (trSteps A o (l, op))
        (runMem (P.flatMap (trSteps A o)) 0), N' *ᵥ w ∈ brSpan A o (P ++ [(l, op)]) c ψ := by
      intro w hw N' hN'
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨m, hm, rfl⟩ := hw
        rw [ih1 m hm] at hN'
        exact trSteps_mulVec_mem hA o op hl hrk c hcl ψ hm hN'
      | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
      | add w w' _ _ h h' => rw [mulVec_add]; exact Submodule.add_mem _ h h'
      | smul k w _ h => rw [mulVec_smul]; exact Submodule.smul_mem _ k h
    refine Submodule.mul_induction_on hN (fun N₂ h₂ N₁ h₁ => ?_) fun N N' h h' => ?_
    · rw [← mulVec_mulVec]
      exact key _ (ih2 N₁ h₁) N₂ h₂
    · rw [add_mulVec]
      exact Submodule.add_mem _ h h'

variable (A) in
/-- **A vector of the qubits of the program is the sum of the lifts of its slices** at the
configurations of the record qubits. -/
theorem eq_sum_liftR (y : (UQ A → F2) → ℂ) :
    y = ∑ c, liftR A c (fun σ => y (Sum.elim σ c)) := by
  funext τ
  rw [Finset.sum_apply, Finset.sum_eq_single (τ ∘ Sum.inr)]
  · simp [liftR, Sum.elim_comp_inl_inr]
  · intro c _ hc
    simp [liftR, Ne.symm hc]
  · simp

/-- **The runs of the translations of a list of locations on any vector** with the record qubits of
the list in `|0⟩`: the vectors are in every subspace that contains the branches from all the slices
of the vector at the configurations of the record qubits. -/
theorem runOps_trSteps_mem (hA : Plain A) (o : A.C.L → F2) {P : List (A.C.L × Op A.C.Q)}
    (hnd : (P.map Prod.fst).Nodup) (hsort : P.Pairwise fun x y => A.rk x.1 ≤ A.rk y.1)
    {y : (UQ A → F2) → ℂ} (hy : ∀ x ∈ P, DistillTower.ZeroAt y (Sum.inr (some x.1)))
    {T : Submodule ℂ ((UQ A → F2) → ℂ)}
    (hT : ∀ c : Option A.C.L → F2, (∀ x ∈ P, c (some x.1) = 0) →
      brSpan A o P c (fun σ => y (Sum.elim σ c)) ≤ T)
    {N : Matrix (UQ A → F2) (UQ A → F2) ℂ} (hN : N ∈ runOps (P.flatMap (trSteps A o)) 0) :
    N *ᵥ y ∈ T := by
  rw [eq_sum_liftR A y, mulVec_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : ∀ x ∈ P, c (some x.1) = 0
  · exact hT c hc ((runOps_trSteps hA o c _ P hnd hsort hc).2 N hN)
  · push Not at hc
    obtain ⟨x, hx, hcx⟩ := hc
    have h0 : (fun σ => y (Sum.elim σ c)) = 0 := funext fun σ => hy x hx _ (by simpa using hcx)
    have h1 : liftR A c 0 = 0 := funext fun τ => by simp [liftR]
    rw [h0, h1, mulVec_zero]
    exact T.zero_mem

end FProg

end MemTower

end HilbertMB
