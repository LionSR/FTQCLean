/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.DistanceSupport
import FTQCLean.FT.Hamiltonian.Coherent.Levels157Unprep
import FTQCLean.FT.Hamiltonian.UniformDecoder.Uniform157

/-!
# Lemma 15.7 iterated: one decoder for all fault paths, at every level of the tower

`QHam.exists_uniformDecoder` gives, for one level of the simulation, one decoder which sends, for
every set `Ω` of locations of the simulated circuit, the fault runs of the simulation with bad
extended rectangles in `Ω` to combinations of fault runs of the simulated circuit on `Ω`, with
junk. It asks that every location of the simulated circuit, waits included, acts on a prepared
qubit, which fails for a circuit which is itself a simulation. With the isometry of
`QHam.exists_unprep` the hypothesis is reduced to the one satisfied at every level: the gates
and the measurements act on prepared qubits (`HTower.PrepFirstH`). The decoders of the levels are
then composed.

`QHam.IsCircuitDecoder F E bad dr J Dec` collects what one level gives and the next level uses:
`Dec` is an isometry from the amplitude vectors of `F` to those of `E` with junk `J`, it maps
the record `r` of `F` to the record `dr r` of `E`, **for every fault path `Φ` of `F` it maps the
fault runs on `Φ` to combinations of fault runs of `E` on `bad Φ`**, and the readout of `F` is
the readout of `E` on the decoded record.

## Main definitions

* `QHam.IsCircuitDecoder`: a decoder from a circuit to another, for all fault paths.
* `QHam.compDec`: the composite of two decoders; the junk is the pair of the junks.
* `QHam.lvlRec`, `QHam.towerRec`: the record maps of one level and of `k` levels.

## Main statements

* `QHam.IsCircuitDecoder.comp`: decoders compose.
* `QHam.exists_levelDecoder`: one level of the simulation of any circuit whose gates and
  measurements act on prepared qubits.
* `QHam.exists_uniformDecoder_of_prepFirstH`: `QHam.exists_uniformDecoder` without its hypothesis
  on the waits.
* `QHam.exists_towerDecoder`: **`k` levels of the tower, one decoder for all fault paths.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67), and its iteration, eqs. (15.91)-(15.96).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### Record decoders -/

section Rec

variable {X Y Z J₁ J₂ Rc Rc' Rc'' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [Fintype J₁] [Fintype J₂]

omit [DecidableEq Y] in
/-- **A record decoder does not lose records**: a record in the support of a vector is the record
of a configuration in the support of the decoded vector. -/
theorem IsRecDecoder.exists_ne_zero {f : X → Rc} {g : Y → Rc} {D : (X → ℂ) →ₗ[ℂ] (Y × J₁ → ℂ)}
    (hD : IsRecDecoder f g D) {ξ : X → ℂ} {p : X} (hp : ξ p ≠ 0) :
    ∃ q, D ξ q ≠ 0 ∧ g q.1 = f p := by
  classical
  set ζ : X → ℂ := fun x => if f x = f p then ξ x else 0 with hζ
  have hζp : ∑ x, star (ζ x) * ζ x ≠ 0 := by
    have e : ∀ x, star (ζ x) * ζ x = ((‖ζ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [sum_congr rfl fun x _ => e x, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    refine (sum_pos' (fun x _ => by positivity) ⟨p, mem_univ p, ?_⟩).ne'
    have : ζ p = ξ p := by simp [hζ]
    rw [this]
    positivity
  rw [← hD.1] at hζp
  obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hζp
  have hq' : D ζ q ≠ 0 := right_ne_zero_of_mul hq
  have hrec : ∀ η : X → ℂ, D η q ≠ 0 → ∃ x, η x ≠ 0 ∧ g q.1 = f x := fun η hη => by
    obtain ⟨x, hx, hxq⟩ := exists_single_ne_zero_of_map_ne_zero D hη
    exact ⟨x, hx, hD.2 x q hxq⟩
  obtain ⟨x, hx, hgx⟩ := hrec ζ hq'
  have hxp : f x = f p := by
    by_contra h
    exact hx (by simp [hζ, h])
  refine ⟨q, fun h0 => ?_, hgx.trans hxp⟩
  have hd : D (ξ - ζ) q ≠ 0 := by
    rw [map_sub, Pi.sub_apply, h0, zero_sub]
    exact neg_ne_zero.mpr hq'
  obtain ⟨x', hx', hgx'⟩ := hrec _ hd
  refine hx' ?_
  rw [Pi.sub_apply, hζ]
  simp [← hgx', hgx, hxp]

/-- **The composite of two decoders**: the second acts on the configurations, and the junk of the
first is kept. -/
def compDec (D₁ : (X → ℂ) →ₗ[ℂ] (Y × J₁ → ℂ)) (D₂ : (Y → ℂ) →ₗ[ℂ] (Z × J₂ → ℂ)) :
    (X → ℂ) →ₗ[ℂ] (Z × (J₂ × J₁) → ℂ) where
  toFun ξ q := D₂ (fun y => D₁ ξ (y, q.2.2)) (q.1, q.2.1)
  map_add' ξ ξ' := by
    funext q
    have e : (fun y => D₁ (ξ + ξ') (y, q.2.2)) =
        (fun y => D₁ ξ (y, q.2.2)) + fun y => D₁ ξ' (y, q.2.2) := by
      rw [map_add]
      rfl
    rw [e, map_add]
    rfl
  map_smul' c ξ := by
    funext q
    have e : (fun y => D₁ (c • ξ) (y, q.2.2)) = c • fun y => D₁ ξ (y, q.2.2) := by
      rw [map_smul]
      rfl
    rw [e, map_smul]
    rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype J₁]
  [Fintype J₂] in
theorem compDec_apply (D₁ : (X → ℂ) →ₗ[ℂ] (Y × J₁ → ℂ)) (D₂ : (Y → ℂ) →ₗ[ℂ] (Z × J₂ → ℂ))
    (ξ : X → ℂ) (q : Z × (J₂ × J₁)) :
    compDec D₁ D₂ ξ q = D₂ (fun y => D₁ ξ (y, q.2.2)) (q.1, q.2.1) :=
  rfl

/-- **Record decoders compose.** -/
theorem IsRecDecoder.comp {f : X → Rc} {g : Y → Rc} {g' : Y → Rc'} {h : Z → Rc'} (dr : Rc → Rc')
    (hg : ∀ y, g' y = dr (g y)) {D₁ : (X → ℂ) →ₗ[ℂ] (Y × J₁ → ℂ)}
    {D₂ : (Y → ℂ) →ₗ[ℂ] (Z × J₂ → ℂ)} (h₁ : IsRecDecoder f g D₁) (h₂ : IsRecDecoder g' h D₂) :
    IsRecDecoder (fun x => dr (f x)) h (compDec D₁ D₂) := by
  refine ⟨fun ξ ξ' => ?_, fun p q hq => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [compDec_apply]
    have e1 : ∀ z : Z, ∑ j : J₂ × J₁, star (D₂ (fun y => D₁ ξ (y, j.2)) (z, j.1)) *
        D₂ (fun y => D₁ ξ' (y, j.2)) (z, j.1) = ∑ j₁ : J₁, ∑ j₂ : J₂,
          star (D₂ (fun y => D₁ ξ (y, j₁)) (z, j₂)) * D₂ (fun y => D₁ ξ' (y, j₁)) (z, j₂) :=
      fun z => Fintype.sum_prod_type_right _
    rw [sum_congr rfl fun z _ => e1 z, sum_comm]
    have e2 : ∀ j₁ : J₁, ∑ z : Z, ∑ j₂ : J₂,
        star (D₂ (fun y => D₁ ξ (y, j₁)) (z, j₂)) * D₂ (fun y => D₁ ξ' (y, j₁)) (z, j₂) =
          ∑ y, star (D₁ ξ (y, j₁)) * D₁ ξ' (y, j₁) := fun j₁ =>
      (Fintype.sum_prod_type _).symm.trans (h₂.1 _ _)
    rw [sum_congr rfl fun j₁ _ => e2 j₁]
    exact (Fintype.sum_prod_type_right _).symm.trans (h₁.1 ξ ξ')
  · obtain ⟨y, hy, hyq⟩ := exists_single_ne_zero_of_map_ne_zero D₂ hq
    rw [h₂.2 y (q.1, q.2.1) hyq, hg, h₁.2 p (y, q.2.2) hy]

end Rec

/-! ### Decoders from a circuit to another -/

/-- **A decoder from the circuit `F` to the circuit `E` for all fault paths** (Gottesman,
Lemma 15.7, eqs. (15.63) and (15.67)), with the map `bad` of fault paths, the map `dr` of records
and the junk `J`. -/
structure IsCircuitDecoder (F E : STower.Circuit Out) (bad : Finset F.L → Finset E.L)
    (dr : (F.L → Bool) → E.L → Bool) (J : Type) [Fintype J]
    (Dec : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)) : Prop where
  /-- It preserves the inner product and maps the record `r` to the record `dr r`. -/
  isRec : IsRecDecoder (fun p : Cfg F.L F.Q => dr (regRec F.prog p.1))
    (fun q : Cfg E.L E.Q => regRec E.prog q.1) Dec
  /-- It maps the fault runs on `Φ` to combinations of fault runs on `bad Φ`. -/
  mem : ∀ (Φ : Finset F.L) (ξ : Cfg F.L F.Q → ℂ), ξ ∈ runSpanC F Φ →
    Dec ξ ∈ slices J (runSpanC E (bad Φ))
  /-- The readout of `F` is the readout of `E` on the decoded record. -/
  readout : ∀ (Φ : Finset F.L) (ξ : Cfg F.L F.Q → ℂ), ξ ∈ runSpanC F Φ → ∀ p, ξ p ≠ 0 →
    readQ F p = E.readout (dr (regRec F.prog p.1))

/-- **Decoders compose**: the fault paths, the records and the readouts follow, and the junk is
the pair of the junks. -/
theorem IsCircuitDecoder.comp {F E C : STower.Circuit Out} {bad₁ : Finset F.L → Finset E.L}
    {dr₁ : (F.L → Bool) → E.L → Bool} {J₁ : Type} [Fintype J₁]
    {D₁ : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J₁ → ℂ)} {bad₂ : Finset E.L → Finset C.L}
    {dr₂ : (E.L → Bool) → C.L → Bool} {J₂ : Type} [Fintype J₂]
    {D₂ : (Cfg E.L E.Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J₂ → ℂ)}
    (h₁ : IsCircuitDecoder F E bad₁ dr₁ J₁ D₁) (h₂ : IsCircuitDecoder E C bad₂ dr₂ J₂ D₂) :
    IsCircuitDecoder F C (fun Φ => bad₂ (bad₁ Φ)) (fun r => dr₂ (dr₁ r)) (J₂ × J₁)
      (compDec D₁ D₂) where
  isRec := IsRecDecoder.comp dr₂ (fun _ => rfl) h₁.isRec h₂.isRec
  mem Φ ξ hξ j := h₂.mem (bad₁ Φ) _ (h₁.mem Φ ξ hξ j.2) j.1
  readout Φ ξ hξ p hp := by
    obtain ⟨q, hq, hrec⟩ := h₁.isRec.exists_ne_zero hp
    have h := h₂.readout (bad₁ Φ) _ (h₁.mem Φ ξ hξ q.2) q.1 hq
    rw [readQ, hrec] at h
    rw [h₁.readout Φ ξ hξ p hp]
    exact h

/-- **An isometry of amplitude vectors as a decoder without junk.** -/
def isoDec {X Y : Type} (U : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) : (X → ℂ) →ₗ[ℂ] (Y × Unit → ℂ) where
  toFun ξ q := U ξ q.1
  map_add' ξ ξ' := by
    funext q
    rw [map_add]
    rfl
  map_smul' c ξ := by
    funext q
    rw [map_smul]
    rfl

theorem isoDec_apply {X Y : Type} (U : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (ξ : X → ℂ) (q : Y × Unit) :
    isoDec U ξ q = U ξ q.1 :=
  rfl

/-- **The trivial decoder** of a circuit to itself. -/
theorem isCircuitDecoder_id (E : STower.Circuit Out) :
    IsCircuitDecoder E E id id Unit (isoDec LinearMap.id) where
  isRec := ⟨fun _ _ => (Fintype.sum_prod_type _).trans (by simp [isoDec_apply]), fun p q h => by
    have e : q.1 = p := by
      by_contra hne
      exact h (Pi.single_eq_of_ne hne 1)
    rw [e]
    rfl⟩
  mem _ _ hξ _ := hξ
  readout _ _ _ _ _ := rfl

/-! ### Waits on unprepared qubits -/

section Fix

variable {L Q : Type} [DecidableEq Q]

/-- A program whose locations act on touched qubits is not changed by `CSSTower.fixP`. -/
theorem fixP_eq_self {P : List (L × Op Q)} :
    ∀ {T : Finset Q}, PrepFirstS (↑T : Set Q) P → fixP T P = P := by
  induction P with
  | nil => exact fun _ => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    intro T h
    cases op with
    | prep q =>
      have h' : PrepFirstS (↑(insert q T) : Set Q) P := by
        rw [Finset.coe_insert]
        exact h
      exact congrArg _ (ih h')
    | cnot a b hab => exact congrArg _ (ih h.2.2)
    | meas q => exact congrArg _ (ih h.2)
    | wait q =>
      have hq : q ∈ T := h.1
      simp only [fixP, hq, ite_true]
      exact congrArg _ (ih h.2)

/-- The record is not changed when waits are replaced by preparations. -/
theorem regRec_fixP_eq [DecidableEq L] (T : Finset Q) (P : List (L × Op Q)) (s : L → Bool) :
    regRec (fixP T P) s = regRec P s := by
  unfold regRec
  generalize (0 : L → Bool) = r
  induction P generalizing T r with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | wait q =>
      simp only [fixP]
      split_ifs <;> exact ih _ _
    | _ => exact ih _ _

end Fix

/-- **From `E.fixC` to `E`**: the isometry of `QHam.exists_unprep` as a decoder. -/
theorem exists_fixC_decoder (E : STower.Circuit Out) (hE : PrepFirstH E.gates ∅ E.prog) :
    ∃ Dec : (Cfg E.L E.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × Unit → ℂ),
      IsCircuitDecoder E.fixC E id id Unit Dec := by
  obtain ⟨U, hin, hrec, hmem⟩ := exists_unprep E hE
  refine ⟨isoDec U, ⟨fun ξ ξ' => (Fintype.sum_prod_type _).trans ?_, fun p q h => ?_⟩,
    fun Φ ξ hξ _ => hmem Φ ξ hξ, fun _ _ _ _ _ => rfl⟩
  · simp only [Fintype.sum_unique]
    exact hin ξ ξ'
  · exact (hrec p q.1 h).trans (regRec_fixP_eq ∅ E.prog p.1).symm

/-! ### One level -/

/-- The circuit `D` with another program on the same labels and qubits. -/
def withProg (D : STower.Circuit Out) (P : List (D.L × Op D.Q)) (h1 : (P.map Prod.fst).Nodup)
    (h2 : ∀ l, l ∈ P.map Prod.fst) : STower.Circuit Out :=
  { D with prog := P, nodup := h1, complete := h2 }

/-- **The record of `E` decoded from a record of its simulation** (Procedure 14.1): the decoder of
the Steane simulation, kept at the measurements of `E`. -/
noncomputable def lvlRec (E : STower.Circuit Out) (σ : E.L → ℕ) (r : (ftW E σ).L → Bool) :
    E.L → Bool :=
  regRec E.fixC.prog (decRecS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
    fun s => r (Sum.inl s))

/-- The decoded record of a configuration of the simulation is `QHam.decR`. -/
theorem lvlRec_regRec (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : lvlRec E σ (regRec (ftW E σ).prog p.1) = decR E σ p :=
  regRec_fixP_eq ∅ E.prog _

/-- The decoder of one level does not depend on the form in which the program of the simulated
circuit is given. -/
theorem exists_decoder_withProg (D : STower.Circuit Out) (σ : D.L → ℕ) {P : List (D.L × Op D.Q)}
    (h1 : (P.map Prod.fst).Nodup) (h2 : ∀ l, l ∈ P.map Prod.fst) (hP : P = D.prog)
    (h : ∃ (J : Type) (_ : Fintype J) (Dec : _ →ₗ[ℂ] (Cfg D.L D.Q × J → ℂ)),
      IsCircuitDecoder
        (wfill (sft (withProg D P h1 h2)) (sftTime (withProg D P h1 h2) σ)) D
        (fun Φ => badX (withProg D P h1 h2).nodup
          (Φ.image (wattr (sft (withProg D P h1 h2)).prog (sftTime (withProg D P h1 h2) σ))))
        (fun r => regRec D.prog (decRecS (withProg D P h1 h2).prog (withProg D P h1 h2).had
          (withProg D P h1 h2).ph (withProg D P h1 h2).basis false fun s => r (Sum.inl s)))
        J Dec) :
    ∃ (J : Type) (_ : Fintype J) (Dec : _ →ₗ[ℂ] (Cfg D.L D.Q × J → ℂ)),
      IsCircuitDecoder (wfill (sft D) (sftTime D σ)) D
        (fun Φ => badX D.nodup (Φ.image (wattr (sft D).prog (sftTime D σ))))
        (fun r => regRec D.prog (decRecS D.prog D.had D.ph D.basis false fun s => r (Sum.inl s)))
        J Dec := by
  subst hP
  exact h

/-- **The \*-decoder of one level, to the circuit with its waits on unprepared qubits turned into
preparations.** -/
theorem exists_levelDecoder_fixC (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsCircuitDecoder (ftW E σ) E.fixC (badW E σ) (lvlRec E σ) J Dec := by
  have hS : PrepFirstS ∅ E.fixC.prog := prepFirstS_fixC E.toHCircuit.toCircuit hE.prepFirst
  have hσ' : IsSched E.fixC.prog σ := isSched_fixC hσ
  have hH : PrepFirstH E.fixC.gates ∅ E.fixC.prog := QLocal.prepFirstH_of_prepFirstS hS
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_uniformDecoder E.fixC σ hS hσ'
  refine exists_decoder_withProg E.fixC σ (P := fixP ∅ E.fixC.prog) E.fixC.fixC.nodup
    E.fixC.fixC.complete (fixP_eq_self (by rwa [Finset.coe_empty])) ⟨J, hJ, Dec, hDec.1, ?_, ?_⟩
  · exact fun Φ ξ hξ => hDec.2 _ ξ (runSpanC_le_badRuns E.fixC σ subset_rfl hξ)
  · intro Φ ξ hξ p hp
    obtain ⟨M, hM, hMp⟩ : ∃ M ∈ Frames (ftW E.fixC σ) Φ, runC (ftW E.fixC σ).prog M p ≠ 0 := by
      by_contra! hc
      refine hp ?_
      refine Submodule.span_induction (p := fun ξ _ => ξ p = 0) ?_ rfl ?_ ?_ hξ
      · rintro _ ⟨M, hM, rfl⟩
        exact hc M hM
      · intro x y _ _ hx hy
        rw [Pi.add_apply, hx, hy, add_zero]
      · intro c x _ hx
        rw [Pi.smul_apply, hx, smul_zero]
    exact congrArg E.fixC.readout (regRec_decP_of_runC_ne_zero E.fixC σ hH hσ' hM hMp).symm

/-- **Lemma 15.7 for one level, one decoder for all fault paths** (Gottesman, p. 312, eqs. (15.63)
and (15.67)), in the form that is iterated: for a scheduled circuit `E` whose gates and
measurements act on prepared qubits there is a decoder from its simulation to `E`. In contrast to
`QHam.exists_uniformDecoder` nothing is asked of the waits of `E`, so that the theorem applies to
the simulated circuits themselves (`QHam.prepFirstH_towerW`). -/
theorem exists_levelDecoder (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsCircuitDecoder (ftW E σ) E (badW E σ) (lvlRec E σ) J Dec := by
  obtain ⟨J, hJ, D₁, h₁⟩ := exists_levelDecoder_fixC E σ hE hσ
  obtain ⟨D₂, h₂⟩ := exists_fixC_decoder E hE
  exact ⟨Unit × J, inferInstance, compDec D₁ D₂, h₁.comp h₂⟩

/-- The span of the fault runs grows with the fault path. -/
theorem runSpanC_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ') :
    runSpanC D Φ ≤ runSpanC D Φ' :=
  Submodule.span_mono (Set.image_mono (frames_mono D h))

/-- **`QHam.exists_uniformDecoder` without its hypothesis on the waits**: it is enough that the
gates and the measurements of `E` act on prepared qubits. -/
theorem exists_uniformDecoder_of_prepFirstH (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec := by
  obtain ⟨J, hJ, Dec, h⟩ := exists_levelDecoder E σ hE hσ
  refine ⟨J, hJ, Dec, ⟨h.isRec.1, fun p q hq => (h.isRec.2 p q hq).trans (lvlRec_regRec E σ p)⟩,
    fun Ω ξ hξ => ?_⟩
  rw [badRuns_eq_span] at hξ
  refine (Submodule.span_le (p := (slices J (runSpanC E Ω)).comap Dec)).mpr ?_ hξ
  rintro _ ⟨Φ, hΦ, M, hM, rfl⟩
  exact slices_mono J (runSpanC_mono E hΦ) (h.mem Φ _ (Submodule.subset_span ⟨M, hM, rfl⟩))

/-! ### All levels -/

/-- **The record of `C` decoded from a record of the level `k`**: the decoders of the levels one
after the other. -/
noncomputable def towerRec (C : STower.Circuit Out) (τ : C.L → ℕ) :
    (k : ℕ) → ((towerW C τ k).L → Bool) → C.L → Bool
  | 0 => id
  | k + 1 => fun r => towerRec C τ k (lvlRec (towerW C τ k) (timeW C τ k) r)

/-- **One decoder for all fault paths of `k` levels of concatenation** (Gottesman, Lemma 15.7
iterated, eqs. (15.91)-(15.96)): for a scheduled circuit `C` whose gates and measurements act on
prepared qubits there is, for every level `k`, an isometry from the amplitude vectors of the
level-`k` simulation to those of `C` with junk which, for every fault path `Φ` of the level `k`,
maps the fault runs on `Φ` to combinations of fault runs of `C` on the level-`0` fault path
`CSSTower.cbadW` of `Φ`: outside this set the decoded operation is ideal. -/
theorem exists_towerDecoder (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) :
    ∀ k : ℕ, ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (towerW C τ k).L (towerW C τ k).Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J → ℂ)),
      IsCircuitDecoder (towerW C τ k) C (cbadW C τ k) (towerRec C τ k) J Dec
  | 0 => ⟨Unit, inferInstance, isoDec LinearMap.id, isCircuitDecoder_id C⟩
  | k + 1 => by
    obtain ⟨J₂, hJ₂, D₂, h₂⟩ := exists_towerDecoder C τ hC hτ k
    obtain ⟨J₁, hJ₁, D₁, h₁⟩ := exists_levelDecoder (towerW C τ k) (timeW C τ k)
      (prepFirstH_towerW C τ hτ hC k) (isSched_towerW C τ hτ k)
    exact ⟨J₂ × J₁, inferInstance, compDec D₁ D₂, h₁.comp h₂⟩

end QHam
