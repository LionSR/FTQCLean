/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistTwist

/-!
# The leaf Pauli of a Pauli-instrument run

This file supplies the tower half of Lemma 15.7 (p. 312) in Gram form for leaf-faulty runs of
the scheduled tower with injection: the twisted support and twisted covariance of
`QHam.gram_eq_of_twist`, for runs with Pauli instruments on their fault paths
(`QHam.pinstM`).

A Pauli-instrument run on a fault path `Φ` whose level-`0` bad set consists of leaves behaves,
after decoding, like the ideal level-`0` circuit on `P ψ`, for one Pauli frame `P` on the bad
leaves of `Φ`: the *leaf Pauli*. The injection encoders are measurement-free, so the Pauli
faults of the leaf trees move forward onto the transversal first wait of their block
(`MInj.Pre.back_frame`, `MInj.sback_addWaits`), where their logical part is a Pauli operator on
the raw qubit and the rest is corrected by the next good rectangle. Two properties of `P` are
used.
* **Twisted support**: the decoded records of the run from `ψ` are records of the ideal circuit
  from `P ψ` (the level reduction `QHam.exists_bornLawI_jbadToW`, Lemma 14.5 and Theorem 14.6).
* **Twisted covariance**: a logical frame `u` that passes the bad leaves conjugates the Pauli
  instruments there into themselves, with the total sign of the commutation of `u` with `P`.

The two must hold with the same `P`. The Gram form of a pair of runs depends on the pair, so
the statement fixes the leaf Paulis of both runs at once (`QHam.exists_twist_pinst`).

## Main statements

* `QHam.exists_smul_of_achain_pinst`: a chain of frames conjugates Pauli instruments into
  themselves up to a unit scalar.
* `QHam.exists_unit_gramW_left`, `QHam.exists_unit_gramW_right`: one-sided covariance of the
  Gram form with a Pauli-instrument partner, up to a unit scalar.
* `QHam.exists_twistSupp_pinst`: a leaf Pauli with twisted support.
* `QHam.exists_twist_pinst`: leaf Paulis of a pair of runs with twisted support and twisted
  covariance off the common bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (injection, L11774, L11813), Lemma 14.5 and Theorem 14.6 (level reduction),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

section Gen

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

open PFrame

omit [Fintype Q] [DecidableEq Q] in
/-- A sign `s` with `s * s = 1` has modulus `1`. -/
theorem star_mul_self_of_mul_self {s : ℂ} (hs : s * s = 1) : star s * s = 1 := by
  rcases mul_self_eq_one_iff.mp hs with rfl | rfl <;> simp

/-- **The frame relation of a location whose two outcomes are related by Pauli operators**: if
`K (b + 1) = F' K b F` and `K b π = ν b (π' K (b + a))` for Pauli operators, then
`ν (b + 1) = c ν b` for one sign `c`, at every `b` with `K (b + a + 1) ≠ 0`. -/
theorem exists_nu_of_flip {K : Bool → Matrix (Q → F2) (Q → F2) ℂ} {F F' π π' : Pauli Q}
    {a : Bool} {ν : Bool → ℂ}
    (hflip : ∀ b, K (b + true) = Pauli.toMatrix F' * K b * Pauli.toMatrix F)
    (hK : ∀ b, K b * Pauli.toMatrix π = ν b • (Pauli.toMatrix π' * K (b + a))) :
    ∃ c : ℂ, star c * c = 1 ∧ ∀ b, K (b + a + true) ≠ 0 → ν (b + true) = c * ν b := by
  obtain ⟨s₁, hs₁, h₁⟩ := toMatrix_comm_sign F π
  obtain ⟨s₂, hs₂, h₂⟩ := toMatrix_comm_sign F' π'
  refine ⟨s₁ * s₂, by rw [star_mul', mul_mul_mul_comm, star_mul_self_of_mul_self hs₁,
    star_mul_self_of_mul_self hs₂, one_mul], fun b hb => ?_⟩
  have e1 : K (b + true) * Pauli.toMatrix π =
      (s₁ * s₂ * ν b) • (Pauli.toMatrix π' * K (b + a + true)) := by
    calc K (b + true) * Pauli.toMatrix π =
          s₁ • (Pauli.toMatrix F' * (K b * Pauli.toMatrix π) * Pauli.toMatrix F) := by
          rw [hflip, Matrix.mul_assoc, h₁, Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
      _ = (s₁ * ν b) • (Pauli.toMatrix F' * Pauli.toMatrix π' * K (b + a) *
          Pauli.toMatrix F) := by
          rw [hK, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
      _ = (s₁ * s₂ * ν b) • (Pauli.toMatrix π' * K (b + a + true)) := by
          rw [h₂, hflip, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
          congr 1
          ring
  have e2 := hK (b + true)
  rw [add_right_comm, e1] at e2
  have hne : Pauli.toMatrix π' * K (b + a + true) ≠ 0 := fun h0 => hb (by
    have := congrArg (Pauli.toMatrix π'⁻¹ * ·) h0
    simpa only [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
      Matrix.mul_zero] using this)
  have := sub_eq_zero.mpr e2.symm
  rw [← sub_smul, smul_eq_zero] at this
  rcases this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hne

omit [Fintype Q] [DecidableEq Q] in
/-- **The frame relation of a location with one vanishing outcome** holds with one constant: at
most one outcome `b` has `K (b + a + 1) ≠ 0`. -/
theorem exists_nu_of_zero {K : Bool → Matrix (Q → F2) (Q → F2) ℂ} (h0 : K true = 0)
    {ν : Bool → ℂ} (hν : ∀ b, star (ν b) * ν b = 1) (a : Bool) :
    ∃ c : ℂ, star c * c = 1 ∧ ∀ b, K (b + a + true) ≠ 0 → ν (b + true) = c * ν b := by
  refine ⟨ν a * star (ν (a + true)), ?_, fun b hb => ?_⟩
  · rw [star_mul', star_star]
    calc star (ν a) * ν (a + true) * (ν a * star (ν (a + true))) =
        (star (ν a) * ν a) * (star (ν (a + true)) * ν (a + true)) := by ring
      _ = 1 := by rw [hν, hν, one_mul]
  · have hb' : b = a + true := by
      cases a <;> cases b <;> first | rfl | exact absurd h0 hb
    subst hb'
    rw [mul_assoc, hν, mul_one]
    cases a <;> rfl

/-- **Two frames that differ only in the phase of one cell** act in proportion on the output of a
location writing that cell, if their phases are in proportion at every value of the cell that the
location can write. -/
theorem act_next_slotC_smul {U : PFrame L Q} {l : L} (hU : U.cph l = fun _ => 1)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (a : Bool) {ν ν' : Bool → ℂ} (ε : ℂ)
    (h : ∀ b, K (b + a) ≠ 0 → ν' b = ε * ν b) (π' : Pauli Q) (ξ : Cfg L Q → ℂ) :
    (U.next l a ν' π').act (slotC l K ξ) = ε • (U.next l a ν π').act (slotC l K ξ) := by
  funext p
  obtain ⟨s, x⟩ := p
  simp only [act, Pi.smul_apply, smul_eq_mul]
  rw [ph_next hU, ph_next hU]
  change ν' (s l) * U.ph s * (Pauli.toMatrix π' *ᵥ fun y =>
      slotC l K ξ (s + Function.update U.flip l a, y)) x =
    ε * (ν (s l) * U.ph s * (Pauli.toMatrix π' *ᵥ fun y =>
      slotC l K ξ (s + Function.update U.flip l a, y)) x)
  by_cases hK : K (s l + a) = 0
  · have e : (fun y => slotC l K ξ (s + Function.update U.flip l a, y)) = 0 := by
      funext y
      rw [slotC_eq_mulVec]
      dsimp only
      rw [show (s + Function.update U.flip l a) l = s l + a by simp, hK, zero_mulVec]
    rw [e, mulVec_zero]
    simp
  · rw [h _ hK]
    ring

end Gen

section Chain

variable {Out : Type}

open PFrame

/-- **The frame relation of an ideal location, with relabelled outcomes**: if
`K b π = ν b (π' K (b + a))` for the ideal operators `K` of a location, then for each bit `d`
there is one constant `c` of modulus `1` with `ν (b + d) = c ν b` at every `b` with
`K (b + a + d) ≠ 0`. -/
theorem exists_nu_idealK (D : STower.Circuit Out) (x : D.L × Op D.Q) {π π' : Pauli D.Q}
    {a : Bool} {ν : Bool → ℂ} (hν : ∀ b, star (ν b) * ν b = 1)
    (hK : ∀ b, idealK D x b * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix π' * idealK D x (b + a))) (d : Bool) :
    ∃ c : ℂ, star c * c = 1 ∧ ∀ b, idealK D x (b + a + d) ≠ 0 → ν (b + d) = c * ν b := by
  cases d
  · exact ⟨1, by simp, fun b _ => by rw [QCoh.bool_add_false, one_mul]⟩
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    have e : ∀ b, idealK D (l, .prep q) b = pkrS (!D.basis l) q b := fun b =>
      congrFun (skraus_prep (D.basis l) (D.had l) (D.ph l) (D.dg l) q) b
    simp only [e] at hK ⊢
    refine exists_nu_of_flip (F := sq (!!D.basis l) q) (F' := 1) (fun b => ?_) hK
    rw [map_one, Matrix.one_mul]
    exact (pkr_mul_flip (sq_mul_self _ q) (sq_anti _ q) b).symm
  | meas q =>
    have e : ∀ b, idealK D (l, .meas q) b = prj (Pauli.toMatrix (sq (!D.basis l) q)) (bf b) :=
      fun b => congrFun (skraus_meas (D.basis l) (D.had l) (D.ph l) (D.dg l) q) b
    simp only [e] at hK ⊢
    refine exists_nu_of_flip (F := sq (!!D.basis l) q) (F' := sq (!!D.basis l) q)
      (fun b => ?_) hK
    rw [Matrix.mul_assoc, prj_mul_anti (sq_anti _ q), ← Matrix.mul_assoc, sq_mul_self,
      Matrix.one_mul, show b + true = !b by cases b <;> rfl, QCoh.bf_not]
  | cnot c t hct =>
    refine exists_nu_of_zero ?_ hν a
    exact congrFun (skraus_cnot (D.basis l) (D.had l) (D.ph l) (D.dg l) hct) true
  | wait q =>
    refine exists_nu_of_zero ?_ hν a
    exact congrFun (skraus_wait (D.basis l) (D.had l) (D.ph l) (D.dg l) q) true

/-- **A frame step through a Pauli instrument**: if a frame steps through the ideal location `x`
to `W`, then it steps through the Pauli instrument `g₀` at `x` to `W`, up to one scalar of
modulus `1`. -/
theorem exists_smul_slotC_pinstOp (D : STower.Circuit Out) {x : D.L × Op D.Q}
    (hx : x ∈ D.prog) (g₀ : Fault × Bool × Bool) {U W : PFrame D.L D.Q}
    (hs : FStep x.1 (idealK D x) U W) :
    ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ ξ,
      slotC x.1 (pinstOp D x.1 g₀) (U.act ξ) = ε • W.act (slotC x.1 (pinstOp D x.1 g₀) ξ) := by
  obtain ⟨a, ν, π', hc, hν, hK, rfl⟩ := hs
  obtain ⟨f, d, e⟩ := g₀
  set s : Bool → ℂ := fun b => if e && b then -1 else 1 with hs_def
  set Pf : Pauli D.Q := ⟨toF (faultX x.2 f), toF (faultZ x.2 f), 0⟩
  have hpin : ∀ b, pinstOp D x.1 (f, d, e) b =
      s b • (Pauli.toMatrix Pf * idealK D x (b + d)) := by
    intro b
    unfold pinstOp
    rw [opOf_eq' D hx, skraus_eq_pmat_mul]
    rfl
  have hss : ∀ b, s b = s a * s (b + a) := by
    intro b
    cases e <;> cases a <;> cases b <;> norm_num [s]
  have hsa : s a * s a = 1 := by cases e <;> cases a <;> norm_num [s]
  obtain ⟨σ, hσ, hcomm⟩ := toMatrix_comm_sign Pf π'
  obtain ⟨c, hc1, hrel⟩ := exists_nu_idealK D x hν hK d
  refine ⟨s a * σ * c, ?_, fun ξ => ?_⟩
  · rw [star_mul', star_mul']
    calc star (s a) * star σ * star c * (s a * σ * c) =
        (star (s a) * s a) * (star σ * σ) * (star c * c) := by ring
      _ = 1 := by
        rw [star_mul_self_of_mul_self hsa, star_mul_self_of_mul_self hσ, hc1, one_mul, one_mul]
  · have hK' : ∀ b, pinstOp D x.1 (f, d, e) b * Pauli.toMatrix U.pauli =
        (s a * σ * ν (b + d)) • (Pauli.toMatrix π' * pinstOp D x.1 (f, d, e) (b + a)) := by
      intro b
      rw [hpin, hpin, Matrix.smul_mul, Matrix.mul_assoc, hK, Matrix.mul_smul,
        ← Matrix.mul_assoc, hcomm, add_right_comm b d a, Matrix.smul_mul, smul_smul, smul_smul,
        Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hss b]
      congr 1
      ring
    rw [slotC_act hc _ a _ π' hK']
    refine act_next_slotC_smul hc.2 _ a _ (fun b hb => ?_) π' _
    rw [hrel b fun h0 => hb (by rw [hpin, h0, Matrix.mul_zero, smul_zero])]
    ring

/-- **One step of a chain avoiding `A` through Pauli instruments on `Ψ`**, up to one scalar of
modulus `1`: at a location of `A` the frame commutes with the instrument, at an ideal location
it is pushed exactly, and at a Pauli instrument outside `A` it is pushed up to a scalar. -/
theorem exists_smul_slotC_of_astep (D : STower.Circuit Out) {A Ψ : Finset D.L}
    (g : D.L → Fault × Bool × Bool) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {U W : PFrame D.L D.Q} (hs : AStep D A x U W) :
    ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ ξ,
      slotC x.1 (pinstM D Ψ g x.1) (U.act ξ) = ε • W.act (slotC x.1 (pinstM D Ψ g x.1) ξ) := by
  obtain ⟨hA, hnA⟩ := hs
  have hM := pinstM_mem_frames D Ψ g x hx
  by_cases hxA : x.1 ∈ A
  · obtain ⟨hc, htr, rfl⟩ := hA hxA
    have hloc : ∀ b, IsLocalMat (opSupp x.2) (pinstM D Ψ g x.1 b) := fun b => by
      by_cases hxΨ : x.1 ∈ Ψ
      · exact hM.2 hxΨ b
      · rw [hM.1 hxΨ]
        exact isLocalMat_skraus _ _ _ _ _ _
    refine ⟨1, by simp, fun ξ => ?_⟩
    rw [one_smul]
    exact slotC_act hc _ false (fun _ => 1) U.pauli (fun b => by
      rw [isLocalMat_mul_toMatrix (hloc b) htr, one_smul, QCoh.bool_add_false]) ξ
  · by_cases hxΨ : x.1 ∈ Ψ
    · have e : pinstM D Ψ g x.1 = pinstOp D x.1 (g x.1) := ite_eq_left hxΨ
      rw [e]
      exact exists_smul_slotC_pinstOp D hx (g x.1) (hnA hxA)
    · rw [hM.1 hxΨ]
      obtain ⟨a, ν, π', hc, -, hK, rfl⟩ := hnA hxA
      exact ⟨1, by simp, fun ξ => by rw [one_smul]; exact slotC_act hc _ a ν π' hK ξ⟩

/-- **A chain of frames conjugates Pauli instruments into themselves up to a unit scalar.**
Pushing the first frame of a chain avoiding `A` through the program with Pauli instruments on
`Ψ` gives the last frame after the program with the same instruments, times a scalar of modulus
`1` (the product of the commutation signs of the frames with the faults, and of the phase ratios
`ν (b + d) / ν b` of the steps at the instruments with relabelled records). -/
theorem exists_smul_of_achain_pinst (D : STower.Circuit Out) {A Ψ : Finset D.L}
    (g : D.L → Fault × Bool × Bool) :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, AChain D A P U V →
      (∀ x ∈ P, x ∈ D.prog) → (P.map Prod.fst).Nodup →
      ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ ξ,
        P.foldl (fun ξ x => slotC x.1 (pinstM D Ψ g x.1) ξ) (U.act ξ) =
          ε • V.act (P.foldl (fun ξ x => slotC x.1 (pinstM D Ψ g x.1) ξ) ξ)
  | [], U, V, h, _, _ => ⟨1, by simp, fun ξ => by
      change U = V at h
      subst h
      rw [one_smul]
      rfl⟩
  | x :: P, U, V, ⟨W, hs, hP⟩, hsub, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ε₁, h₁, e₁⟩ := exists_smul_slotC_of_astep D (Ψ := Ψ) g
      (hsub x List.mem_cons_self) hs
    obtain ⟨ε₂, h₂, e₂⟩ := exists_smul_of_achain_pinst D g hP
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd.2
    refine ⟨ε₁ * ε₂, ?_, fun ξ => ?_⟩
    · rw [star_mul', mul_mul_mul_comm, h₁, h₂, one_mul]
    · simp only [List.foldl_cons]
      rw [e₁ ξ]
      change QRead.runF _ P (pinstM D Ψ g) = _
      rw [QRead.runF_smul]
      change ε₁ • P.foldl _ (W.act _) = _
      rw [e₂, smul_smul]

end Chain

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm}
  {F : Fac}

/-- **A one-sided logical frame with Pauli-instrument partners.** For a path of the level `0`
from the raw frame `u` avoiding the level-`0` bad set of `Φ`, with record flip `t`, one monomial
symmetry `V` of the configurations of the level `n` shifts the decoded record by `t`, maps the
fault run on `Φ` from `ψ` to that from `X^{u.1} Z^{u.2} ψ`, and maps every Pauli-instrument run
from `φ` to the same run from `X^{u.1} Z^{u.2} φ` up to one scalar of modulus `1`. -/
theorem exists_frame_jlevelW_pinst (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ Ψ₀)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) :
    ∃ V : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q,
      (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧
      (∀ p, readQ ((lvn A M F n).slice κ') (V.shiftE p) =
        readQ ((lvn A M F n).slice κ') p +
          (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) ∧
      (∀ ψ, runW A M F n N (pmat u.1 u.2 *ᵥ ψ) = V.act (runW A M F n N ψ)) ∧
      ∀ (Ψ : Finset (jlevelW (compMagic A M F) n).B.L)
        (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool),
        ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ φ,
          runW A M F n (pinstM ((lvn A M F n).slice κ') Ψ g) (pmat u.1 u.2 *ᵥ φ) =
            ε • V.act (runW A M F n (pinstM ((lvn A M F n).slice κ') Ψ g) φ) := by
  obtain ⟨W₀, W', F', hlog, hs, hdec⟩ := liftW A M F κ' Ψ₀ u wf Fl hpath n Φ Φ
    (union_subset hΦ hΦ)
  set U : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q :=
    ⟨0, fun _ _ => 1, ⟨W₀.1, W₀.2, 0⟩⟩ with hU
  obtain ⟨V, hV, -, -, hfl⟩ := exists_achain_of_spath ((lvn A M F n).slice κ')
    (lvn A M F n).B.prog U W' F' (lvn A M F n).B.nodup (fun _ _ => ⟨rfl, rfl⟩) hs
  have hsub : ∀ x ∈ (lvn A M F n).B.prog, x ∈ ((lvn A M F n).slice κ').prog := fun _ h => h
  have hcph : ∀ l b, star (V.cph l b) * V.cph l b = 1 :=
    chain_cph_unit (chain_of_achain _ (idealM_mem_frames _ ∅) (empty_subset _) hV hsub)
      fun _ _ => by simp [hU]
  have hstart : ∀ ψ, U.act (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ ψ)) =
      QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ (pmat u.1 u.2 *ᵥ ψ)) := fun ψ => by
    rw [act_cfgOf' U rfl fun _ _ => rfl, ← hlog ψ]
    rfl
  refine ⟨V, hcph, fun p => ?_, fun ψ => ?_, fun Ψ g => ?_⟩
  · obtain ⟨s, x⟩ := p
    have e := (regRec_add (lvn A M F n).B.prog s V.flip).trans
      (congrArg (regRec (lvn A M F n).B.prog s + ·) (regRec_congr _ fun y hy => hfl y hy))
    exact (congrArg ((lvn A M F n).roK κ') e).trans (hdec _)
  · exact (congrArg (fun ξ₀ => List.foldl _ ξ₀ _) (hstart ψ)).symm.trans
      (foldl_slotC_act N _ U V _ (chain_of_achain _ hN subset_union_left hV hsub))
  · obtain ⟨ε, hε, h⟩ := exists_smul_of_achain_pinst ((lvn A M F n).slice κ') g hV hsub
      (lvn A M F n).B.nodup
    exact ⟨ε, hε, fun φ => (congrArg (fun ξ₀ => List.foldl _ ξ₀ _) (hstart φ)).symm.trans
      (h _)⟩

/-- **One-sided covariance with a Pauli-instrument partner** (the first run unchanged). For a
path of the level `0` from the raw frame `u` avoiding the level-`0` bad set of `Φ`, with record
flip `t`, and Pauli instruments `g'` on `Φ'`: the Gram form at `κ` of the runs from
`X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` is a unit scalar times the Gram form at `κ + t` of
the runs from `ψ` and `φ`. -/
theorem exists_unit_gramW_left (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ Ψ₀)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (pmat u.1 u.2 *ᵥ ψ))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') (pmat u.1 u.2 *ᵥ φ)) κ =
        ε * gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ)
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ)
          (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  obtain ⟨V, hc, hsh, h1, h2⟩ := exists_frame_jlevelW_pinst κ' hpath n hΦ hN
  obtain ⟨ε, hε, h3⟩ := h2 Φ' g'
  refine ⟨ε, hε, fun ψ φ κ => ?_⟩
  rw [h1, h3]
  refine (gramQ_smul_right _ ε _ _ κ).trans (congrArg (ε * ·) ?_)
  rw [PFrame.act_eq_mono, PFrame.act_eq_mono]
  exact gramQ_symm _ V.shiftE V.mono (PFrame.star_mul_self_mono hc) _ hsh _ _ κ

/-- **One-sided covariance with a Pauli-instrument partner** (the second run unchanged): the
mirror image of `QHam.exists_unit_gramW_left`, for a path avoiding the level-`0` bad set of the
second run. -/
theorem exists_unit_gramW_right (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ Ψ₀)
    {N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ')
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) (pmat u.1 u.2 *ᵥ ψ))
          (runW A M F n N' (pmat u.1 u.2 *ᵥ φ)) κ =
        ε * gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ) (runW A M F n N' φ)
          (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  obtain ⟨V, hc, hsh, h1, h2⟩ := exists_frame_jlevelW_pinst κ' hpath n hΦ' hN'
  obtain ⟨ε, hε, h3⟩ := h2 Φ g
  refine ⟨star ε, by rw [star_star, mul_comm, hε], fun ψ φ κ => ?_⟩
  rw [h1, h3]
  refine (gramQ_smul_left _ ε _ _ κ).trans (congrArg (star ε * ·) ?_)
  rw [PFrame.act_eq_mono, PFrame.act_eq_mono]
  exact gramQ_symm _ V.shiftE V.mono (PFrame.star_mul_self_mono hc) _ hsh _ _ κ

-- SKEL unit=g15.dsup_leaf size=M route=exists_branch_of_runF_ne_zero, exists_bornLawI_jbadToW
/-- **A leaf Pauli with twisted support.** A Pauli-instrument run on a fault path whose
level-`0` bad set consists of leaves has twisted support with a Pauli frame on its bad leaves:
its decoded records from `ψ` are records of the ideal level-`0` circuit from `P ψ`. -/
theorem exists_twistSupp_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P := by
  sorry

-- SKEL unit=g15.dsup_leaf size=L route=frame-level injection reduction; see unit file, Route
/-- **Leaf Paulis of a pair of Pauli-instrument runs.** For Pauli instruments on two fault paths
whose level-`0` bad sets consist of leaves, there are Pauli frames `P` on the bad leaves of the
first and `P'` on those of the second such that both runs have twisted support with their
frame, and the pair has twisted covariance off the common bad leaves with these frames. -/
theorem exists_twist_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P P' : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      IsLocalMat (leafBad A M F n Φ') (pmat P'.1 P'.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ' g') P' ∧
      TwistCov A M F κ' n (leafBad A M F n Φ ∩ leafBad A M F n Φ')
        (pinstM ((lvn A M F n).slice κ') Φ g) (pinstM ((lvn A M F n).slice κ') Φ' g') P P' := by
  sorry

end QHam
