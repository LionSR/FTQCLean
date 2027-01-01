/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CodeSurgery.NoisyDeformation

/-!
# The patch rotation with repeated rounds of syndrome measurement

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.4 (Figure 17.24) and
§17.3.5.

`FTQCLean.FT.Surface.LatticeSurgery.PatchRotation.AllL` certifies the rotation as a protocol of
thirteen rounds, each measured once. A fault-tolerant rotation measures the checks of each of its
eight codes (four merged, four split) `T + 1` times, and its decoders correct after each transition.
This file gives that protocol as an operator and the law of a run whose residual after each
transition is a stabilizer of the code reached there.

## Main definitions

* `CodeDeformation.Stage.IsCSS`: generators of different types commute, and each logical
  representative commutes with the generators of the other type.
* `CodeDeformation.withChecks ks P`: the rounds of `P`, the `i`-th followed by `ks[i]` rounds
  of measurement of all generators (`X` then `Z`) of the stage it reaches.
* `CodeDeformation.Seg`: a segment of a noisy run (rounds with Pauli errors before each, and a
  Pauli correction at its end); `segsOK`: the residual of every segment is a product of
  generators of the stage reached; `segsOp`, `segsIdeal`.
* `PatchRotation.rotRoundsT L T`, `rotProtoT L T`: the rotation with `T + 1` rounds of
  syndrome measurement after each of its four merges and four splits.

## Main statements

* `CodeDeformation.isCSS_of_spanOK`: certified rounds keep the CSS type.
* `CodeDeformation.spanOK_withChecks`: inserting syndrome rounds keeps a protocol certified.
* `CodeDeformation.segs_law`: a run whose segments are `segsOK` is a scalar multiple of the
  ideal branch for the shifted outcomes.
* `PatchRotation.rotationT_allL`: every branch of `rotProtoT L T` rotates the patch, up to
  signs and a logical frame.
* `PatchRotation.rotation_segs_frame`: a segmented noisy run of `rotProtoT L T` followed by a
  Pauli operator that fixes the signs and the frame takes the initial code to the rotated code
  with trivial signs, and `X̄`, `Z̄` of the data patch to those of the rotated patch exactly.

## Restrictions

Phenomenological model of `FTQCLean.FT.Gadget.CodeSurgery.NoisyDeformation`: Pauli errors between
ideal projective rounds; a wrong report is classical data of the decoder and does not enter the
operator. The four ancilla patches are in their stabilizer states at the start (`stageD`).
-/

open Finset Matrix

namespace CodeDeformation

variable {n : ℕ}

/-- A stage is of CSS type: `X` and `Z` generators commute, and each logical representative
commutes with the generators of the other type. -/
def Stage.IsCSS (s : Stage n) : Prop :=
  (∀ g ∈ s.gens true, ∀ h ∈ s.gens false, g ⬝ᵥ h = 0) ∧
    ∀ τ, ∀ g ∈ s.gens (!τ), s.logical τ ⬝ᵥ g = 0

/-- The round measuring every generator of type `τ` of a stage. -/
def Stage.checkRound (s : Stage n) (τ : Bool) : Round n := ⟨τ, s.gens τ⟩

/-- `k` rounds of syndrome measurement at the stage `s`: all `X` generators, then all `Z`
generators, `k` times. -/
def Stage.syndromeRounds (s : Stage n) (k : ℕ) : List (Round n × Stage n) :=
  (List.replicate k [(s.checkRound true, s), (s.checkRound false, s)]).flatten

/-- The rounds of `P`, the `i`-th followed by `ks[i]` rounds of syndrome measurement at the
stage it reaches (none when `ks` is too short). -/
def withChecks : List ℕ → List (Round n × Stage n) → List (Round n × Stage n)
  | _, [] => []
  | ks, (r, s) :: rest => (r, s) :: (s.syndromeRounds (ks.headD 0) ++ withChecks ks.tail rest)

/-- **Measuring the generators of a CSS stage again is a certified round** that stays at the
stage. -/
theorem spanStep_checkRound {s : Stage n} (hs : s.IsCSS) (τ : Bool) :
    SpanStep (s.checkRound τ) s s := by
  intro τ'
  refine ⟨fun g hg => ⟨subset_combSpan_gens hg, fun hne m hm => ?_⟩,
    by rw [F2.vec_add_self]; exact Submodule.zero_mem _, fun hne m hm => ?_⟩
  · change m ∈ s.gens τ at hm
    cases τ' <;> cases τ
    · exact absurd rfl hne
    · rw [dotProduct_comm]; exact hs.1 m hm g hg
    · exact hs.1 g hg m hm
    · exact absurd rfl hne
  · change m ∈ s.gens τ at hm
    have h : τ = !τ' := by cases τ <;> cases τ' <;> simp_all [Stage.checkRound]
    subst h
    exact hs.2 τ' m hm

/-- Certification of a concatenation: the first part, then the second from the stage the first
reaches. -/
theorem spanOK_append : ∀ (s : Stage n) (A B : List (Round n × Stage n)),
    SpanOK s (A ++ B) ↔ SpanOK s A ∧ SpanOK (lastStage s A) B
  | s, [], B => by simp [SpanOK, lastStage]
  | s, (r, s') :: A, B => by
    simp only [List.cons_append, SpanOK, lastStage, spanOK_append s' A B, and_assoc]

/-- The last stage of a concatenation. -/
theorem lastStage_append : ∀ (s : Stage n) (A B : List (Round n × Stage n)),
    lastStage s (A ++ B) = lastStage (lastStage s A) B
  | _, [], _ => rfl
  | _, (_, s') :: A, B => lastStage_append s' A B

/-- Rounds of syndrome measurement stay at their stage. -/
theorem lastStage_syndromeRounds (s : Stage n) (k : ℕ) :
    lastStage s (s.syndromeRounds k) = s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Stage.syndromeRounds, List.replicate_succ, List.flatten_cons, lastStage_append]
    exact ih

/-- Rounds of syndrome measurement at a stage of CSS type are certified. -/
theorem spanOK_syndromeRounds {s : Stage n} (hs : s.IsCSS) (k : ℕ) :
    SpanOK s (s.syndromeRounds k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [Stage.syndromeRounds, List.replicate_succ, List.flatten_cons, spanOK_append]
    exact ⟨⟨spanStep_checkRound hs true, spanStep_checkRound hs false, trivial⟩, ih⟩

/-- **Inserting syndrome rounds keeps a protocol certified.** -/
theorem spanOK_withChecks : ∀ (s : Stage n) (P : List (Round n × Stage n)) (ks : List ℕ),
    SpanOK s P → (∀ rs ∈ P, rs.2.IsCSS) → SpanOK s (withChecks ks P)
  | _, [], _, _, _ => trivial
  | _, (r, s') :: rest, ks, hP, hc => by
    refine ⟨hP.1, (spanOK_append _ _ _).2 ⟨spanOK_syndromeRounds (hc _ List.mem_cons_self) _,
      ?_⟩⟩
    rw [lastStage_syndromeRounds]
    exact spanOK_withChecks s' rest ks.tail hP.2 fun rs h => hc rs (List.mem_cons_of_mem _ h)

/-- Inserting syndrome rounds does not change the last stage. -/
theorem lastStage_withChecks : ∀ (s : Stage n) (P : List (Round n × Stage n)) (ks : List ℕ),
    lastStage s (withChecks ks P) = lastStage s P
  | _, [], _ => rfl
  | _, (r, s') :: rest, ks => by
    change lastStage s' (_ ++ _) = lastStage s' rest
    rw [lastStage_append, lastStage_syndromeRounds, lastStage_withChecks]

/-- **A stage of CSS type has a nonzero state**, for suitable signs: measure all `X`
generators and then all `Z` generators on any nonzero state; some branch survives. -/
theorem Stage.exists_ne_zero_of_isCSS {s : Stage n} (hs : s.IsCSS) :
    ∃ (σ : Bool → ℕ → F2) (ψ : (Fin n → F2) → ℂ), ψ ≠ 0 ∧ InStage s σ ψ := by
  let s₀ : Stage n := ⟨fun _ => [], s.logical⟩
  let s₁ : Stage n := ⟨fun τ => bif τ then s.gens true else [], s.logical⟩
  have h₁ : SpanStep (s.checkRound true) s₀ s₁ := by
    intro τ
    cases τ
    · refine ⟨fun g hg => absurd hg List.not_mem_nil, ?_, fun _ m hm => hs.2 false m hm⟩
      rw [F2.vec_add_self]; exact Submodule.zero_mem _
    · refine ⟨fun g hg => ⟨subset_combSpan_meas hg, fun h => absurd rfl h⟩, ?_,
        fun h => absurd rfl h⟩
      rw [F2.vec_add_self]; exact Submodule.zero_mem _
  have h₂ : SpanStep (s.checkRound false) s₁ s := by
    intro τ
    cases τ
    · refine ⟨fun g hg => ⟨subset_combSpan_meas hg, fun h => absurd rfl h⟩, ?_,
        fun h => absurd rfl h⟩
      rw [F2.vec_add_self]; exact Submodule.zero_mem _
    · refine ⟨fun g hg => ⟨subset_combSpan_gens hg, fun _ m hm => hs.1 g hg m hm⟩, ?_,
        fun _ m hm => hs.2 true m hm⟩
      rw [F2.vec_add_self]; exact Submodule.zero_mem _
  have hP : SpanOK s₀ [(s.checkRound true, s₁), (s.checkRound false, s)] := ⟨h₁, h₂, trivial⟩
  have hψ : (fun _ => 1 : (Fin n → F2) → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨o, ho⟩ := exists_protoBranch_ne_zero
    (spanProtocol s₀ [(s.checkRound true, s₁), (s.checkRound false, s)]) hψ
  obtain ⟨σ', _, h⟩ := protocol_sound _ _ (protocolOK_spanProtocol _ _ hP) 0 o
  rw [finalStage_spanProtocol] at h
  exact ⟨σ', _, ho, (h _ fun τ j hj => absurd hj (Nat.not_lt_zero _)).1⟩

/-- Operators of different types: `op s w * op t u` is `op t u * op s w` up to the sign of the
overlap of `u` and `w`. -/
theorem op_mul_op_of_ne {t s : Bool} (hts : t ≠ s) (u w : Fin n → F2) :
    op s w * op t u = F2.sign ℂ (u ⬝ᵥ w) • (op t u * op s w) := by
  cases t <;> cases s
  · exact absurd rfl hts
  · rw [op_true_mul_op_false, dotProduct_comm]
  · rw [op_true_mul_op_false, smul_smul, F2.sign_mul_self, one_smul]
  · exact absurd rfl hts

/-- A bit whose sign is `1` is `0`. -/
theorem eq_zero_of_sgn_eq_one {a : F2} (h : F2.sign ℂ a = 1) : a = 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rfl
  · rw [F2.sign_one] at h; norm_num at h

/-- **Commutation from a common eigenvector.** If `χ ≠ 0` and `op t u χ` are eigenvectors of an
operator `op s w` of the other type with the same eigenvalue, then `u` and `w` overlap evenly. -/
theorem dotProduct_eq_zero_of_eigen {t s : Bool} (hts : t ≠ s) {u w : Fin n → F2}
    {χ : (Fin n → F2) → ℂ} (hχ : χ ≠ 0) {d : ℂ} (hw : op s w *ᵥ χ = d • χ)
    (hw' : op s w *ᵥ (op t u *ᵥ χ) = d • (op t u *ᵥ χ)) : u ⬝ᵥ w = 0 := by
  have hv : op t u *ᵥ χ ≠ 0 := fun h => hχ (by
    rw [← Matrix.one_mulVec χ, ← op_mul_self t u, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_zero])
  have hd : d ≠ 0 := fun h => hχ (by
    rw [← Matrix.one_mulVec χ, ← op_mul_self s w, ← Matrix.mulVec_mulVec, hw, h, zero_smul,
      Matrix.mulVec_zero])
  rw [Matrix.mulVec_mulVec, op_mul_op_of_ne hts, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    hw, Matrix.mulVec_smul, smul_smul] at hw'
  have := smul_left_injective ℂ hv hw'
  exact eq_zero_of_sgn_eq_one (mul_right_cancel₀ hd (by simpa using this))

/-- At a stage of CSS type, a logical representative maps states of the stage to states of
the stage with the same signs. -/
theorem InStage.op_logical {s : Stage n} (hs : s.IsCSS) {σ : Bool → ℕ → F2}
    {ψ : (Fin n → F2) → ℂ} (hψ : InStage s σ ψ) (τ : Bool) :
    InStage s σ (op τ (s.logical τ) *ᵥ ψ) := by
  intro τ' j hj
  have hc : Commute (op τ' (s.gens τ')[j]) (op τ (s.logical τ)) := by
    refine commute_op ?_
    by_cases h : τ' = τ
    · exact Or.inl h
    · right
      have h' : τ' = !τ := by cases τ <;> cases τ' <;> simp_all
      subst h'
      rw [dotProduct_comm]
      exact hs.2 τ _ (List.getElem_mem hj)
  rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, hψ τ' j hj, Matrix.mulVec_smul]

/-- **One certified round from a CSS stage with a nonzero state** reaches a CSS stage with a
nonzero state. -/
theorem isCSS_of_spanStep {r : Round n} {s s' : Stage n} (h : SpanStep r s s') (hs : s.IsCSS)
    {σ : Bool → ℕ → F2} {ψ : (Fin n → F2) → ℂ} (hψ0 : ψ ≠ 0) (hψ : InStage s σ ψ) :
    s'.IsCSS ∧ ∃ (σ' : Bool → ℕ → F2) (χ : (Fin n → F2) → ℂ), χ ≠ 0 ∧ InStage s' σ' χ := by
  obtain ⟨o₀, hχ⟩ := exists_branch_ne_zero r.typ r.meas hψ0
  have hk := stepOK_spanCert h
  obtain ⟨h1, h2⟩ := step_sound hk hψ (F2.ext0 o₀)
  refine ⟨⟨fun g hg g' hg' => ?_, fun τ g hg => ?_⟩, _, _, hχ, h1⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
    refine dotProduct_eq_zero_of_eigen (t := true) (s := false) (by decide) hχ (h1 false j hj) ?_
    rw [h1 true i hi, Matrix.mulVec_smul, h1 false j hj, smul_comm]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hφ := (step_sound hk (hψ.op_logical hs τ) (F2.ext0 o₀)).1
    refine dotProduct_eq_zero_of_eigen (t := τ) (s := !τ) (by cases τ <;> decide) hχ
      (h1 (!τ) j hj) ?_
    rw [h2 τ, Matrix.mulVec_smul, hφ (!τ) j hj, smul_comm]

/-- Certified rounds from a CSS stage with a nonzero state reach only CSS stages. -/
theorem isCSS_of_spanOK_of_state : ∀ (s : Stage n) (P : List (Round n × Stage n)), SpanOK s P →
    s.IsCSS → (∃ (σ : Bool → ℕ → F2) (ψ : (Fin n → F2) → ℂ), ψ ≠ 0 ∧ InStage s σ ψ) →
    ∀ rs ∈ P, rs.2.IsCSS
  | _, [], _, _, _ => by simp
  | _, (_, s') :: rest, hP, hs, ⟨_, _, hψ0, hψ⟩ => by
    obtain ⟨hs', hex⟩ := isCSS_of_spanStep hP.1 hs hψ0 hψ
    intro rs hrs
    rcases List.mem_cons.1 hrs with rfl | hrs
    · exact hs'
    · exact isCSS_of_spanOK_of_state s' rest hP.2 hs' hex rs hrs

/-- **Certified rounds keep the CSS type**: every stage of a span-certified list of rounds
started at a stage of CSS type is of CSS type. -/
theorem isCSS_of_spanOK : ∀ (s : Stage n) (P : List (Round n × Stage n)), SpanOK s P →
    s.IsCSS → ∀ rs ∈ P, rs.2.IsCSS :=
  fun s P hP hs => isCSS_of_spanOK_of_state s P hP hs (Stage.exists_ne_zero_of_isCSS hs)

/-- **A segment of a noisy run**: the rounds `P` with true outcomes `o` and the Pauli error
`X^{x i} Z^{z i}` before round `i`, followed by the Pauli operator `X^{xf} Z^{zf}` (the
correction applied at the end of the segment, together with the last error). -/
structure Seg (n : ℕ) where
  /-- The rounds of the segment. -/
  P : Protocol n
  /-- The true outcomes of the rounds. -/
  o : ℕ → ℕ → F2
  /-- The `X` part of the error before each round. -/
  x : ℕ → Fin n → F2
  /-- The `Z` part of the error before each round. -/
  z : ℕ → Fin n → F2
  /-- The `X` part of the final Pauli operator. -/
  xf : Fin n → F2
  /-- The `Z` part of the final Pauli operator. -/
  zf : Fin n → F2

/-- The operator applied by a segment. -/
noncomputable def Seg.op (g : Seg n) : Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  pauliErr g.xf g.zf * noisyBranch g.P g.o g.x g.z

/-- The ideal branch of a segment: its rounds with the outcomes shifted by the errors. -/
noncomputable def Seg.ideal (g : Seg n) : Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  protoBranch g.P (shiftOuts g.P g.o g.x g.z 0 0)

/-- A segment started at the stage `s` is certified and its total residual is a product of
generators of the stage it reaches. -/
def Seg.OK (s : Stage n) (g : Seg n) : Prop :=
  ProtocolOK s g.P ∧
    (∃ cx, g.xf + accErr g.P g.x 0 = selVec ((finalStage s g.P).gens true) cx) ∧
    ∃ cz, g.zf + accErr g.P g.z 0 = selVec ((finalStage s g.P).gens false) cz

/-- Every segment of a run started at `s` is `Seg.OK` at the stage where it starts. -/
def segsOK : Stage n → List (Seg n) → Prop
  | _, [] => True
  | s, g :: l => g.OK s ∧ segsOK (finalStage s g.P) l

/-- The operator applied by a list of segments, the head first. -/
noncomputable def segsOp : List (Seg n) → Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [] => 1
  | g :: l => segsOp l * g.op

/-- The ideal branch of a list of segments, the head first. -/
noncomputable def segsIdeal : List (Seg n) → Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [] => 1
  | g :: l => segsIdeal l * g.ideal

/-- **An operator of one type through a Pauli error** `X^{fx} Z^{fz}`: the sign of the overlap
with the part of the other type. -/
theorem op_mul_pauliErr (τ : Bool) (v fx fz : Fin n → F2) :
    op τ v * pauliErr fx fz = F2.sign ℂ ((if τ then fz else fx) ⬝ᵥ v) • (pauliErr fx fz * op τ v) :=
      by
  have hz : Commute (op false v) (op false fz) := commute_op (Or.inl rfl)
  have hx : Commute (op true v) (op true fx) := commute_op (Or.inl rfl)
  cases τ
  · rw [pauliErr, ← Matrix.mul_assoc, op_mul_op_of_ne (t := true) (s := false) (by decide),
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hz.eq]
    simp
  · rw [pauliErr, ← Matrix.mul_assoc, hx.eq, Matrix.mul_assoc,
      op_mul_op_of_ne (t := false) (s := true) (by decide), Matrix.mul_smul]
    simp [Matrix.mul_assoc]

/-- `CodeDeformation.op_mul_pauliErr` on vectors. -/
theorem op_mulVec_pauliErr (τ : Bool) (v fx fz : Fin n → F2) (w : (Fin n → F2) → ℂ) :
    op τ v *ᵥ (pauliErr fx fz *ᵥ w) =
      F2.sign ℂ ((if τ then fz else fx) ⬝ᵥ v) • (pauliErr fx fz *ᵥ (op τ v *ᵥ w)) := by
  rw [Matrix.mulVec_mulVec, op_mul_pauliErr, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- The branch of a concatenation of protocols: the first protocol, then the second with the
outcome words shifted by the number of rounds of the first. -/
theorem protoBranch_append : ∀ (P Q : Protocol n) (o : ℕ → ℕ → F2),
    protoBranch (P ++ Q) o = protoBranch Q (fun i => o (i + P.length)) * protoBranch P o
  | [], Q, o => by simp [protoBranch]
  | (r, _, _) :: P, Q, o => by
    rw [List.cons_append, protoBranch, protoBranch, protoBranch_append P Q, Matrix.mul_assoc]
    congr 2

/-- The branch of a protocol depends only on the outcome words of its rounds. -/
theorem protoBranch_congr : ∀ (P : Protocol n) {o o' : ℕ → ℕ → F2},
    (∀ i < P.length, o i = o' i) → protoBranch P o = protoBranch P o'
  | [], _, _, _ => rfl
  | (r, _, _) :: P, o, o', h => by
    rw [protoBranch, protoBranch, h 0 (by simp),
      protoBranch_congr P fun i hi => h (i + 1) (by simp [hi])]

/-- **The law of a segmented noisy run.** If the residual of every segment is a product of
generators of the stage reached at its end, the run acts on the states of the initial stage
(with signs `σ`) as a scalar multiple of its ideal branch. -/
theorem segs_law : ∀ (s : Stage n) (l : List (Seg n)), segsOK s l → ∀ σ : Bool → ℕ → F2,
    ∃ κ : ℂ, ∀ ψ : (Fin n → F2) → ℂ, InStage s σ ψ →
      segsOp l *ᵥ ψ = κ • (segsIdeal l *ᵥ ψ)
  | _, [], _, _ => ⟨1, fun ψ _ => by simp [segsOp, segsIdeal]⟩
  | s, g :: l, hok, σ => by
    obtain ⟨⟨hP, ⟨cx, hx⟩, ⟨cz, hz⟩⟩, hl⟩ := hok
    obtain ⟨κ₁, h₁⟩ := noisy_law hP σ g.o g.x g.z g.xf g.zf hx hz
    obtain ⟨σ', _, hs⟩ := protocol_sound s g.P hP σ (shiftOuts g.P g.o g.x g.z 0 0)
    obtain ⟨κ₂, h₂⟩ := segs_law _ l hl σ'
    refine ⟨κ₁ * κ₂, fun ψ hψ => ?_⟩
    have e₁ : g.op *ᵥ ψ = κ₁ • (g.ideal *ᵥ ψ) := h₁ ψ hψ
    rw [segsOp, segsIdeal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e₁,
      Matrix.mulVec_smul, h₂ (g.ideal *ᵥ ψ) (hs ψ hψ).1, smul_smul]

/-- The ideal branch of a list of segments is a branch of the concatenated protocol. -/
theorem segsIdeal_eq_protoBranch (l : List (Seg n)) :
    ∃ o' : ℕ → ℕ → F2, segsIdeal l = protoBranch (l.flatMap Seg.P) o' := by
  induction l with
  | nil => exact ⟨fun _ => 0, rfl⟩
  | cons g l ih =>
    obtain ⟨o'', ho⟩ := ih
    let o₀ := shiftOuts g.P g.o g.x g.z 0 0
    refine ⟨fun i => if i < g.P.length then o₀ i else o'' (i - g.P.length), ?_⟩
    rw [List.flatMap_cons, protoBranch_append, segsIdeal, ho, Seg.ideal]
    congr 1
    · congr 1
      funext i
      simp
    · exact protoBranch_congr _ fun i hi => by simp [hi, o₀]

end CodeDeformation

namespace PatchRotation

open CodeDeformation

/-- The numbers of syndrome rounds after the thirteen rounds of the rotation: `T + 1` after
each of the four merges and the four splits, none after a seam preparation or the relabelling. -/
def rotReps (T : ℕ) : List ℕ :=
  [0, T + 1, 0, T + 1, 0, T + 1, 0, T + 1, T + 1, T + 1, T + 1, T + 1, 0]

/-- **The rounds of the fault-tolerant rotation**: those of `rotRounds L`, with `T + 1` rounds
of syndrome measurement of the current code after each merge and each split. -/
def rotRoundsT (L T : ℕ) : List (Round (N L) × Stage (N L)) :=
  withChecks (rotReps T) (rotRounds L)

/-- The rotation with repeated rounds as a protocol. -/
noncomputable def rotProtoT (L T : ℕ) : Protocol (N L) :=
  spanProtocol (stageD L) (rotRoundsT L T)

variable {L : ℕ}

/-- The initial region lies in the full cross. -/
theorem start_le_merged4 {x y : ℕ} (h : start L x y = true) : merged4 L x y = true := by
  simp only [start, uni, merged4, merged3, merged2, merged1, Bool.or_eq_true] at h ⊢
  tauto

/-- The initial region (the data patch and the four ancilla patches) is diagonally closed: two
diagonal check sites of different patches never occur, since the patches are separated by the
seams. -/
theorem start_diag : DiagClosed (start L) := by
  intro x y u v hc hf hq hd1 hd2
  have ha := a_def L
  have hb := b_def L
  simp only [start, uni, patchD, ancT, ancR, ancB, ancL, box, isQ, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_eq_false_iff_ne, ne_eq] at hc hf hq ⊢
  rcases hc with hc | hc | hc | hc | hc <;>
  rcases hf with hf | hf | hf | hf | hf <;>
  exact ⟨by pick_disj, by pick_disj⟩

/-- **The initial stage of the rotation is of CSS type**: the checks of the data patch and of
the four ancilla patches commute, and `X̄_D`, `Z̄_D` commute with the checks of the other type. -/
theorem isCSS_stageD (hL : 2 ≤ L) : (stageD L).IsCSS := by
  have h4 : ∀ x y, uni (start L) emptyR x y = true → merged4 L x y = true := by
    intro x y h
    rw [uni_emptyR] at h
    exact start_le_merged4 h
  have hsep : Separated (start L) emptyR := fun _ _ _ _ _ h => by simp [emptyR] at h
  have hM4 : ∀ u v, start L u v = true → isQ u v = true → merged4 L u v = true :=
    fun _ _ h _ => start_le_merged4 h
  refine ⟨fun g hg g' hg' => ?_, fun τ g hg => ?_⟩
  · rw [stageD_gens] at hg hg'
    obtain ⟨c, -, -, hc, hct, rfl⟩ := mem_gensOf.1 hg
    obtain ⟨f, -, -, hf, hft, rfl⟩ := mem_gensOf.1 hg'
    have h := checkSupp_dot_checkSupp L h4 hsep (start_diag.cornerSelf true) hc hct
      (by rwa [uni_emptyR]) hft
    rwa [uni_emptyR, dotProduct_comm] at h
  · rw [stageD_gens] at hg
    obtain ⟨⟨x, y⟩, -, -, hc, hct, rfl⟩ := mem_gensOf.1 hg
    dsimp only at hc hct
    obtain ⟨hx, hy, -, -⟩ := merged4_bounds (start_le_merged4 hc)
    cases τ
    · change Z0 L ⬝ᵥ _ = 0
      rw [Z0, vseg_dot_checkSupp L hx hy hM4 (fun u v h => by region_arith) (by region_arith)
        (by clear * - hct; region_arith)]
      clear hM4 h4 hsep
      unfold_regions
      ind_omega
    · change X0 L ⬝ᵥ _ = 0
      rw [X0, hseg_dot_checkSupp L hx hy hM4 (fun u v h => by region_arith) (by region_arith)
        (by clear * - hct; region_arith)]
      clear hM4 h4 hsep
      unfold_regions
      ind_omega

/-- **Every stage of the rotation is of CSS type**, and so is its initial stage. -/
theorem isCSS_rotRounds (hL : 2 ≤ L) :
    (stageD L).IsCSS ∧ ∀ rs ∈ rotRounds L, rs.2.IsCSS :=
  ⟨isCSS_stageD hL, isCSS_of_spanOK _ _ (spanOK_rotRounds hL) (isCSS_stageD hL)⟩

/-- **The rotation with repeated rounds is certified**, for every `L ≥ 2` and every `T`. -/
theorem spanOK_rotRoundsT (hL : 2 ≤ L) (T : ℕ) : SpanOK (stageD L) (rotRoundsT L T) :=
  spanOK_withChecks _ _ _ (spanOK_rotRounds hL) (isCSS_rotRounds hL).2

/-- The rotation with repeated rounds ends at the rotated stage. -/
theorem lastStage_rotRoundsT (L T : ℕ) : lastStage (stageD L) (rotRoundsT L T) = stageRot L := by
  rw [rotRoundsT, lastStage_withChecks, lastStage_rotRounds]

/-- **Every branch of the rotation with repeated rounds rotates the patch** (Fig. 17.24): for
all signs `σ` of the initial stage and all outcomes `o` there are signs `σ'` and frame bits `ε`
such that the output lies in the final code with signs `σ'`, `X̄_rot` acts on it as `±X̄_D` on
the input and `Z̄_rot` as `±Z̄_D`. -/
theorem rotationT_allL (hL : 2 ≤ L) (T : ℕ) (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N L) → F2) → ℂ,
      InStage (stageD L) σ ψ →
        InStage (stageRot L) σ' (protoBranch (rotProtoT L T) o *ᵥ ψ) ∧
        op true (Xr L) *ᵥ (protoBranch (rotProtoT L T) o *ᵥ ψ) =
          F2.sign ℂ (ε true) • (protoBranch (rotProtoT L T) o *ᵥ (op true (X0 L) *ᵥ ψ)) ∧
        op false (Zr L) *ᵥ (protoBranch (rotProtoT L T) o *ᵥ ψ) =
          F2.sign ℂ (ε false) • (protoBranch (rotProtoT L T) o *ᵥ (op false (Z0 L) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _
    (protocolOK_spanProtocol _ _ (spanOK_rotRoundsT hL T)) σ o
  rw [finalStage_spanProtocol, lastStage_rotRoundsT] at h
  exact ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, (h ψ hψ).2 true, (h ψ hψ).2 false⟩⟩

/-- **A segmented noisy rotation with its frame fixed.** Let a noisy run of the rotation with
repeated rounds be cut into segments whose residuals are stabilizers of the codes reached
(`segsOK`). There are signs `σ'` of the final generators and frame bits `ε`, determined by the
run, such that for every Pauli operator `X^{fx} Z^{fz}` that anticommutes with exactly the
generators of sign `1` and with the logical representatives of frame bit `1`, the run followed
by `X^{fx} Z^{fz}` takes every state of the initial stage with trivial signs to a state of the
rotated stage with trivial signs, and takes `X̄_D`, `Z̄_D` to `X̄_rot`, `Z̄_rot` exactly. -/
theorem rotation_segs_frame (hL : 2 ≤ L) (T : ℕ) {l : List (Seg (N L))}
    (hl : l.flatMap Seg.P = rotProtoT L T) (hok : segsOK (stageD L) l) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ fx fz : Fin (N L) → F2,
      (∀ j (h : j < ((stageRot L).gens true).length),
        fz ⬝ᵥ ((stageRot L).gens true)[j] = σ' true j) →
      (∀ j (h : j < ((stageRot L).gens false).length),
        fx ⬝ᵥ ((stageRot L).gens false)[j] = σ' false j) →
      fz ⬝ᵥ Xr L = ε true → fx ⬝ᵥ Zr L = ε false →
      ∀ ψ : (Fin (N L) → F2) → ℂ, InStage (stageD L) 0 ψ →
        InStage (stageRot L) 0 ((pauliErr fx fz * segsOp l) *ᵥ ψ) ∧
        op true (Xr L) *ᵥ ((pauliErr fx fz * segsOp l) *ᵥ ψ) =
          (pauliErr fx fz * segsOp l) *ᵥ (op true (X0 L) *ᵥ ψ) ∧
        op false (Zr L) *ᵥ ((pauliErr fx fz * segsOp l) *ᵥ ψ) =
          (pauliErr fx fz * segsOp l) *ᵥ (op false (Z0 L) *ᵥ ψ) := by
  obtain ⟨κ, hκ⟩ := segs_law (stageD L) l hok 0
  obtain ⟨o', ho'⟩ := segsIdeal_eq_protoBranch l
  rw [hl] at ho'
  obtain ⟨σ', ε, hrot⟩ := rotationT_allL hL T 0 o'
  refine ⟨σ', ε, fun fx fz hX hZ hXr hZr ψ hψ => ?_⟩
  have hrun : ∀ φ, InStage (stageD L) 0 φ → (pauliErr fx fz * segsOp l) *ᵥ φ =
      κ • (pauliErr fx fz *ᵥ (protoBranch (rotProtoT L T) o' *ᵥ φ)) := by
    intro φ hφ
    rw [← Matrix.mulVec_mulVec, hκ φ hφ, ho', Matrix.mulVec_smul]
  have hD := isCSS_stageD hL
  obtain ⟨hin, hx, hz⟩ := hrot ψ hψ
  rw [hrun ψ hψ, hrun (op true (X0 L) *ᵥ ψ) (hψ.op_logical hD true),
    hrun (op false (Z0 L) *ᵥ ψ) (hψ.op_logical hD false)]
  refine ⟨fun τ j hj => ?_, ?_, ?_⟩
  · have hs : (if τ then fz else fx) ⬝ᵥ ((stageRot L).gens τ)[j] = σ' τ j := by
      cases τ
      · exact hZ j hj
      · exact hX j hj
    rw [Matrix.mulVec_smul, op_mulVec_pauliErr, hin τ j hj, Matrix.mulVec_smul, hs,
      smul_smul (F2.sign ℂ _), F2.sign_mul_self, one_smul, Pi.zero_apply, Pi.zero_apply,
        F2.sign_zero,
        one_smul]
  · have e : (if true = true then fz else fx) ⬝ᵥ Xr L = ε true := hXr
    rw [Matrix.mulVec_smul, op_mulVec_pauliErr, hx, Matrix.mulVec_smul, e, smul_smul (F2.sign ℂ _),
      F2.sign_mul_self, one_smul]
  · have e : (if false = true then fz else fx) ⬝ᵥ Zr L = ε false := hZr
    rw [Matrix.mulVec_smul, op_mulVec_pauliErr, hz, Matrix.mulVec_smul, e, smul_smul (F2.sign ℂ _),
      F2.sign_mul_self, one_smul]

end PatchRotation
