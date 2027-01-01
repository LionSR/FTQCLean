/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.InjectTrack
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5CausalLaw

/-!
# The encoded circuit with injection for a universal circuit

A level of the universal tower (`BS5Inj.JLevel`) is a CSS circuit whose bases are chosen on the
decoded outcomes of earlier locations, with bare magic states on the qubits of its register. It is
encoded with the repetition code and Bell pairs as in
`FTQCLean.FT.Threshold.BiasedDirect.InjectEncode`, where the magic states are taken into the code at
the first waits of their qubits. The bases decide which blocks of a location enter which parity
measurement; the operations and the faults do not depend on them.

The outcome law of the physical circuit follows from the phase-point expansion of the input: the
circuit runs from the points `X ^ x Z ^ z A(0, 0) Z ^ z X ^ x` of its bare qubits, with the
coefficients of the input. It is the law of the level with the faults that the errors of the tests
simulate (`BiasedDirect.injLaw_eq`). These faults are causal (`BiasedDirect.causalG_injFault`), so
the law is a probability distribution.

## Main definitions

* `BiasedDirect.injCirc`, `BiasedDirect.injLaw`: the physical circuit for the decoded outcomes `κ`,
  and the physical outcome law.
* `BiasedDirect.injFault`: the simulated faults.

## Main statements

* `BiasedDirect.trackF_injErr_congr`: a simulated fault depends on the basis of its location only.
* `BiasedDirect.freshWait_of_injOK`: the first waits of the register.
* `BiasedDirect.injLaw_eq`, `BiasedDirect.isProbDist_injLaw`: **the physical law.**

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Sections 13.4 and 15.5.
-/

open Finset CSSTower

namespace BiasedDirect

open FibonacciScheme BS5Tower BS5Inj BS5Causal CSSInput

/-! ### The basis of a location -/

section Basis

variable {O O' : Type} (C : Circuit O') {b b' : C.L → Bool} {ro ro' : (C.L → Bool) → O}
  {J : Finset C.L} {j M t u : ℕ} {B : SelectCircuit (Bool × Frame j)}
  {acc : (B.L → Fault) → Bool} {n : (B.L → Fault) → Bool → Bool → Noise j}
  {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

theorem encE_congr {l : C.L} (h : b l = b' l) (F : DirEncL (reb C b ro) j M t u B.L → Fault)
    (a : Addr j) (s : Slot) :
    encE (reb C b ro) acc e F ((a, l), s) = encE (reb C b' ro') acc e F ((a, l), s) := by
  have h1 : ∀ (b b' : C.L → Bool) (ro ro' : (C.L → Bool) → O), b l = b' l → ∀ p,
      encSlot (reb C b ro) p = ((a, l), s) → encSlot (reb C b' ro') p = ((a, l), s) := by
    intro b b' ro ro' h p hp
    have h2 := Prod.ext_iff.mp hp
    have h3 : (posOf (reb C b ro) (p.1, p.2.1)).1 = l := (Prod.ext_iff.mp h2.1).2
    have h4 : ∀ k x, k = l → slotOf (cellAt (reb C b ro) k).2.1 (b' k) x =
        slotOf (cellAt (reb C b ro) k).2.1 (b k) x := fun k x hk => by rw [hk, h]
    exact Prod.ext h2.1 ((h4 _ _ h3).trans h2.2)
  rw [encE, encE, stageE, stageE]
  by_cases hp : ∃ p, encSlot (reb C b ro) p = ((a, l), s)
  · obtain ⟨p, hp⟩ := hp
    have h2 := h1 b b' ro ro' h p hp
    conv_lhs => rw [← hp]
    conv_rhs => rw [← h2]
    rw [(encSlot_injective _).extend_apply, (encSlot_injective _).extend_apply]
  · rw [Function.extend_apply' _ _ _ hp,
      Function.extend_apply' _ _ _ fun ⟨p, hq⟩ => hp ⟨p, h1 b' b ro' ro h.symm p hq⟩]

/-- **The simulated fault of a location depends on the basis of this location only.** -/
theorem trackF_injErr_congr {l : C.L} (h : b l = b' l)
    (F : DirInjL J j M t u B → Fault) :
    trackF (reb C b ro) (injErr (D := reb C b ro) (J := J) acc n e F) l =
      trackF (reb C b' ro')
        (injErr (D := reb C b' ro') (J := J) acc n e F) l := by
  have h1 : ∀ m s, injErr (D := reb C b ro) (J := J) acc n e F m l s =
      injErr (D := reb C b' ro') (J := J) acc n e F m l s := by
    intro m s
    unfold injErr
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    unfold dirErr errAt noiseAt cellBit
    have h3 : ∀ a, (fun s => encE (reb C b ro) acc e (F ∘ offRaw) ((a, l), s)) =
        fun s => encE (reb C b' ro') acc e (F ∘ offRaw) ((a, l), s) :=
      fun a => funext fun s => encE_congr C h _ _ _
    have h4 : ∀ f : C.L × Bool → Bool → Noise j,
        onBlk (reb C b ro) f = onBlk (reb C b' ro') f := fun f => by
      funext x
      rcases x with x | x <;> rfl
    simp only [h3, h4]
    change (if active _ (b l ^^ m) s then _ else _) = (if active _ (b' l ^^ m) s then _ else _)
    rw [h]
    rfl
  unfold trackF
  rw [h1, h1, h1, h1]
  rfl

end Basis

/-! ### The first waits of the register -/

section Fresh

theorem exists_mem_cells {Q L : Type} [DecidableEq Q] {r : Q} {x : L × Op Q}
    {post : List (L × Op Q)} : ∀ (pre : List (L × Op Q)) (H : Q → Blk Q L),
      (∀ y ∈ pre, r ∉ y.2.supp) → ∃ H', (x.1, x.2, H') ∈ cells H (pre ++ x :: post) ∧ H' r = H r
  | [], H, _ => ⟨H, List.mem_cons_self, rfl⟩
  | y :: pre, H, h => by
    obtain ⟨H', h1, h2⟩ := exists_mem_cells pre (next y.1 y.2 H)
      fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨H', List.mem_cons_of_mem _ h1, h2.trans (ite_eq_right (h y List.mem_cons_self))⟩

/-- **The first waits of the register** are first waits of their qubits. -/
theorem freshWait_of_injOK {Out : Type} {C : Circuit Out} {R : Finset C.Q} {wl : C.Q → C.L}
    (h : InjOK C R wl) {r : C.Q} (hr : r ∈ R) : cellAt C (wl r) =
      (wl r, .wait r, (cellAt C (wl r)).2.2) ∧ (cellAt C (wl r)).2.2 r = .inl r := by
  obtain ⟨pre, post, h1, h2⟩ := h.wait r hr
  obtain ⟨H', h3, h4⟩ := exists_mem_cells (x := (wl r, .wait r)) (post := post) pre Sum.inl h2
  have h5 : cellAt C (wl r) = (wl r, .wait r, H') :=
    cellAt_eq C (c := (wl r, .wait r, H')) (by rw [circCells, h1]; exact h3)
  rw [h5]
  exact ⟨rfl, h4⟩

end Fresh

/-! ### The bits of the bare qubits -/

section Raw

variable {T : Type} {I : Finset T} {j M t u : ℕ} {B : SelectCircuit (Bool × Frame j)}

/-- **The faults of the bare qubits** given by `f`. -/
def rawPt (f : T → Fault) : DirInjL I j M t u B → Fault
  | .inl ⟨.inr l, _⟩ => f l
  | _ => 0

theorem offRaw_rawPt (F : DirInjL I j M t u B → Fault) (f : T → Fault) :
    (F + rawPt f) ∘ offRaw = F ∘ offRaw := by
  funext x
  rcases x with ⟨i, k, b⟩ | x <;> exact add_zero _

theorem rawFault_rawPt (F : DirInjL I j M t u B → Fault) (f : T → Fault) {l : T} (hl : l ∈ I) :
    rawFault (F + rawPt f) l = rawFault F l + f l := by
  rw [rawFault, rawFault, dite_eq_left hl, dite_eq_left hl]
  rfl

variable {Out : Type} {D : Circuit Out} {J : Finset D.L}
  {acc : (B.L → Fault) → Bool} {n : (B.L → Fault) → Bool → Bool → Noise j}
  {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

/-- **A bit flip or phase of a bare qubit is a fault at the first wait**: the errors of the tests
are additive in the faults of the bare qubits. -/
theorem trackF_rawPt (hJ : ∀ l ∈ J, FreshWait D l) (F : DirInjL J j M t u B → Fault)
    {f : D.L → Fault} (hf : ∀ l, f l = ((((f l).1.1.1, 0), 0), (((f l).2.1.1, 0), 0)))
    (h0 : ∀ l ∉ J, f l = 0) :
    trackF D (injErr acc n e (F + rawPt f)) = trackF D (injErr acc n e F) + f := by
  have h1 : ∀ m l s, injErr acc n e (F + rawPt f) m l s =
      injErr acc n e F m l s + if l ∈ J ∧ s = false then (pic m (f l)).1.1 else 0 := by
    intro m l s
    unfold injErr
    by_cases hl : l ∈ J ∧ s = false
    · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl, rawFault_rawPt F f hl.1]
      have h2 : ∀ x : DirEncL D j M t u B.L,
          (F + rawPt f : DirInjL J j M t u B → Fault) (offRaw x) = F (offRaw x) :=
        fun x => congrFun (offRaw_rawPt F f) x
      have h3 : ∀ a x, (F + rawPt f : DirInjL J j M t u B → Fault) (.inr ((a, l), x)) =
          F (.inr ((a, l), x)) :=
        fun a x => h2 (.inr ((a, l), x))
      simp only [h3, offRaw_rawPt, injVal]
      have h4 : (pic m (rawFault F l + f l)).1.1 =
          (pic m (rawFault F l)).1.1 + (pic m (f l)).1.1 := by cases m <;> rfl
      rw [h4]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, offRaw_rawPt, add_zero]
  funext l
  rw [Pi.add_apply]
  unfold trackF
  rw [h1, h1, h1, h1, asFault_add, asFault_add]
  by_cases hl : l ∈ J
  · obtain ⟨q, hq, -⟩ := hJ l hl
    have h2 : l ∈ J ∧ false = false := ⟨hl, rfl⟩
    have h3 : ¬(l ∈ J ∧ true = false) := fun h => Bool.noConfusion h.2
    rw [hq, ite_eq_left h2, ite_eq_left h2, ite_eq_right h3, ite_eq_right h3]
    conv_rhs => rw [hf l]
    rfl
  · rw [ite_eq_right fun h => hl h.1, ite_eq_right fun h => hl h.1, ite_eq_right fun h => hl h.1,
      ite_eq_right fun h => hl h.1, h0 l hl, asFault_zero]
    rfl

end Raw

/-! ### The physical law -/

section Law

variable {Out : Type} {A : UCirc Out} (X : JLevel A) {j M t u : ℕ}
  {B : SelectCircuit (Bool × Frame j)}

/-- **The locations of the injections**: the first waits of the register. -/
def injSet : Finset X.lv.B.L := X.R.image X.wl

/-- **The physical circuit for the decoded outcomes `κ`**: the encoded circuit with injection at the
first waits of the register, for the bases chosen on `κ`. -/
noncomputable abbrev injCirc (B : SelectCircuit (Bool × Frame j))
    (out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q) (M u : ℕ) (κ : A.C.L → Bool) :
    SelectCircuit (A.C.L → Bool) :=
  directInject (X.lv.slice κ) (injSet X) B out M u

/-- **The physical outcome law** for the faults `F`: the physical circuit runs on the bare qubits in
the state of the input, which is expanded in the points `X ^ x Z ^ z A(0, 0) Z ^ z X ^ x` with the
coefficients `CSSInput.ppCoef`; the decoded outcomes `κ` have the probability that the circuit with
the bases chosen on `κ` gives `κ`. -/
noncomputable def injLaw [DecidableEq Out] (B : SelectCircuit (Bool × Frame j))
    (out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q) (M u : ℕ)
    (F : DirInjL (injSet X) j M t u B → Fault) (x : Out) : ℝ :=
  ∑ κ, if A.C.readout κ = x then
    (∑ x₀ : X.lv.B.Q → Bool, ∑ z₀ : X.lv.B.Q → Bool, ppCoef X.lv.inp x₀ z₀ *
      (lawOf ((injCirc X B out M u κ).outcome
        (F + rawPt (startF X.lv.B X.R X.wl x₀ z₀))) κ : ℂ)).re else 0

/-- **The simulated faults** of the level for the decoded outcomes `κ`. -/
noncomputable def injFault (acc : (B.L → Fault) → Bool)
    (n : (B.L → Fault) → Bool → Bool → Noise j)
    (e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1))
    (F : DirInjL (injSet X) j M t u B → Fault) (κ : A.C.L → Bool) : X.lv.B.L → Fault :=
  trackF (X.lv.slice κ) (injErr (D := X.lv.slice κ) (J := injSet X) acc n e F)

variable {X} {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}
  {acc : (B.L → Fault) → Bool} {n : (B.L → Fault) → Bool → Bool → Noise j}
  {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
  {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

theorem freshWait_injSet (hg : JGood X) (κ : A.C.L → Bool) :
    ∀ l ∈ injSet X, FreshWait (X.lv.slice κ) l := by
  intro l hl
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hl
  have h := freshWait_of_injOK (hg.ok_slice κ) hr
  exact ⟨r, congrArg (fun c => c.2.1) h.1, h.2⟩

/-- **The simulated faults are causal**: that of a location depends on the decoded outcomes through
the basis of this location only. -/
theorem causalG_injFault (hg : JGood X) (F : DirInjL (injSet X) j M t u B → Fault) :
    CausalG X (injFault X acc n e F) := fun κ κ' l h =>
  trackF_injErr_congr X.lv.B (hg.ug.bas κ κ' l h) F

/-- Start bits of the bare qubits are faults at the first waits. -/
theorem injFault_rawPt (hg : JGood X) (F : DirInjL (injSet X) j M t u B → Fault)
    (κ : A.C.L → Bool) (x z : X.lv.B.Q → Bool) :
    injFault X acc n e (F + rawPt (startF X.lv.B X.R X.wl x z)) κ =
      injFault X acc n e F κ + startF X.lv.B X.R X.wl x z := by
  refine trackF_rawPt (D := X.lv.slice κ) (freshWait_injSet hg κ) F (fun _ => rfl) fun l hl => ?_
  have h1 : ∀ v : X.lv.B.Q → Bool, (∑ r ∈ X.R, if X.wl r = l then v r else 0) = 0 :=
    fun v => sum_eq_zero fun r hr => ite_eq_right fun h => hl (mem_image.mpr ⟨r, hr, h⟩)
  rw [startF, h1, h1]
  rfl

/-- **The outcome of the physical circuit** from a point of the bare qubits has the law of the
outcome of the level from this point with the simulated faults. -/
theorem lawOf_injCirc (hg : JGood X) (hB : IsRepBell B out acc n cb e)
    (F : DirInjL (injSet X) j M t u B → Fault) (κ : A.C.L → Bool) (x z : X.lv.B.Q → Bool) :
    lawOf ((injCirc X B out M u κ).outcome (F + rawPt (startF X.lv.B X.R X.wl x z))) =
      lawOf fun ω => (X.lv.slice κ).readout
        (grecord (X.lv.slice κ) x z (injFault X acc n e F κ) ω) := by
  have h1 : lawOf ((injCirc X B out M u κ).outcome (F + rawPt (startF X.lv.B X.R X.wl x z))) =
      lawOf ((X.lv.slice κ).outcome
        (injFault X acc n e (F + rawPt (startF X.lv.B X.R X.wl x z)) κ)) :=
    lawOf_directInject (D := X.lv.slice κ) (J := injSet X) (freshWait_injSet hg κ) hB _
  have h2 : ∀ ω, grecord (X.lv.slice κ) x z (injFault X acc n e F κ) ω =
      (X.lv.slice κ).record (injFault X acc n e F κ + startF X.lv.B X.R X.wl x z) ω :=
    grecord_startF (C := X.lv.slice κ) (hg.ok_slice κ) x z (injFault X acc n e F κ)
  rw [h1, injFault_rawPt hg]
  exact congrArg lawOf (funext fun ω => congrArg (X.lv.slice κ).readout (h2 ω).symm)

/-- **The physical law is that of the level with the simulated faults.** -/
theorem injLaw_eq [DecidableEq Out] (hg : JGood X) (hB : IsRepBell B out acc n cb e)
    (F : DirInjL (injSet X) j M t u B → Fault) :
    injLaw X B out M u F = X.lv.lawG (injFault X acc n e F) := by
  funext x
  rw [injLaw, ULevel.lawG]
  refine sum_congr rfl fun κ _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [bornLawI_eq_lawOf]
  refine congrArg Complex.re (sum_congr rfl fun x₀ _ => sum_congr rfl fun z₀ _ => ?_)
  rw [lawOf_injCirc hg hB F κ x₀ z₀]

/-- **The physical law is a probability distribution.** -/
theorem isProbDist_injLaw [Fintype Out] [DecidableEq Out] (hg : JGood X)
    (hB : IsRepBell B out acc n cb e) (F : DirInjL (injSet X) j M t u B → Fault) :
    IsProbDist (injLaw X B out M u F) :=
  injLaw_eq hg hB F ▸ isProbDist_lawG hg.ug (causalG_injFault hg F)

end Law

end BiasedDirect
