/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.IdleWaits
import FTQCLean.FT.Generic.Stabilizer.Prep
import FTQCLean.FT.Generic.Stabilizer.Sharing

/-!
# Programs on blocks with a wait location on every idle block

Gottesman, Definition 10.1, item 3, and Section 10.1.4. A program on qubits is run on registers, the
contents of the blocks of the highest level of a concatenated code. The locations of the program
are run one after another, and during every location every register that is in use and is not
in the location has a wait location (`StabKit.waitPlace`). In the simulation the wait location of a
register is a gadget on its block: every idle block, those that no gate of the simulated circuit
touches included, has error correction and a location on every physical qubit in every time step.

## Main definitions

* `StabKit.regWait`: the wait location on a register.
* `StabKit.waitPlace`: the program on registers with the wait locations.

## Main statements

* `StabKit.inStepsCut_waitPlace`: **a program on registers with a wait location on every idle
  register in every time step.**
* `StabKit.card_waits_towPlace_le`: the number of wait locations.
* `StabKit.ampLE_waitPlace`: the total amplitude of the bad fault paths with the wait locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 10.1.4.
-/

open Finset Matrix

namespace HilbertMB.StabKit

open HilbertStrip CMCircuit KitMeas SteaneKit Kit MemEC MemTower

universe w

variable {k L : ℕ} {u : Prop} {V Out : Type} [Fintype V] [DecidableEq V]

/-- **The wait location on the register `v`**: the Pauli location that applies the identity at the
place `l`. -/
noncomputable def regWait (l : Lam k L) (v : V) :
    Σ σ : (towA k u (L + 1)).Sh, (Fin ((towA k u (L + 1)).ar σ) ↪ V) × (towA k u (L + 1)).P σ :=
  ⟨⟨SSh.pauli, _, regEmb (Equiv.refl (V × Lam k L)) (unary (v, l))⟩,
    regPos (Equiv.refl (V × Lam k L)) (unary (v, l)), ((0 : F2), (0 : F2))⟩

omit [Fintype V] in
theorem map_regWait (l : Lam k L) (v : V) : univ.map (regWait (u := u) l v).2.1 = {v} := by
  refine (map_regPos (Equiv.refl (V × Lam k L)) (unary (v, l))).trans ?_
  rw [map_unary, image_singleton]
  rfl

/-- A location on registers that applies the identity to the systems applies it to the registers. -/
theorem reg_gate_eq_one {Lb lam : Type} [Fintype Lb] [DecidableEq Lb] [Nonempty Lb] [Fintype lam]
    [DecidableEq lam] {A : Alphabet Lb} (σ : (A.reg lam).Sh) (p : A.P σ.1) (o : A.O σ.1)
    (h : A.gate σ.1 p o = 1) : (A.reg lam).gate σ p o = 1 := by
  refine (congrArg (fun N => (lift σ.2.2.val N).submatrix (Equiv.curry _ lam Lb).symm
    (Equiv.curry _ lam Lb).symm) h).trans ?_
  rw [lift_one, submatrix_one_equiv]
  rfl

/-- A location on registers whose operators are the identity does nothing. -/
theorem locSp_reg_le_one {Lb lam : Type} [Fintype Lb] [DecidableEq Lb] [Nonempty Lb] [Fintype lam]
    [DecidableEq lam] {A : Alphabet Lb} (σ : (A.reg lam).Sh) (p : A.P σ.1)
    (h : ∀ o, A.gate σ.1 p o = 1) (pos : Fin σ.2.1 ↪ V) (w : A.Ov σ.1) :
    (locSp (A := A.reg lam) σ False p w).map (liftA pos).toLinearMap ≤
      (1 : Submodule ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ)) := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro N (h' | ⟨o, -, rfl⟩)
  · exact h'.elim
  · have h2 : (A.reg lam).gate σ p o = 1 := reg_gate_eq_one σ p o (h o)
    have h4 : (1 : Matrix (V → lam → Lb) (V → lam → Lb) ℂ) ∈
        (1 : Submodule ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ)) := Submodule.one_le.1 le_rfl
    rw [← (congrArg (liftA (Lb := lam → Lb) pos) h2).trans (map_one _)] at h4
    exact h4

omit [Fintype V] in
/-- The gate of a wait location is the identity. -/
theorem gate_regWait (l : Lam k L) (v : V) (o) :
    (towA k u (L + 1)).gate (regWait (u := u) l v).1 (regWait (u := u) l v).2.2 o = 1 :=
  reg_gate_eq_one (A := alph u fun _ => ()) (regWait (u := u) l v).1 _ o (gate_pauli_one o)

/-- **A wait location without a fault does nothing.** -/
theorem locSp_regWait_le_one (l : Lam k L) (v : V) (w) :
    (locSp (regWait (u := u) l v).1 False (regWait (u := u) l v).2.2 w).map
      (liftA (regWait (u := u) l v).2.1).toLinearMap ≤
        (1 : Submodule ℂ (Matrix (V → TowLb k (L + 1)) (V → TowLb k (L + 1)) ℂ)) :=
  locSp_reg_le_one (A := alph u fun _ => ()) (regWait (u := u) l v).1 _ gate_pauli_one _ w

variable (s : KSpec (alph u fun _ => ()) Out) (e : s.B ↪ V × Lam k L)

/-- **A circuit on qubits as a circuit on registers with a wait location on every idle register**
(Gottesman, Definition 10.1, item 3): the circuit `StabKit.towPlace` on registers, one location of
which is run in a time step, while every other register that is in use waits. -/
noncomputable def waitPlace : KSpec (towA k u (L + 1)) Out :=
  (towPlace s L e).withWaits (regWait (e (Classical.arbitrary s.B)).2)

/-- **The circuit on registers runs in time steps with a wait location on every idle register**, and
the time step `c` of the circuit begins at the position `wcut c`. -/
theorem inStepsCut_waitPlace (c : ℕ) :
    (waitPlace s e).InStepsCut ((towPlace s L e).wcut c) (s.n + 2) :=
  KSpec.inStepsCut_withWaits (map_regWait _) c

/-- The number of wait locations. -/
theorem card_waits_towPlace_le [Fintype (towPlace s L e).Waits] :
    Fintype.card (towPlace s L e).Waits ≤ (s.n + 2) * Fintype.card s.B := by
  classical
  refine (KSpec.card_waits_le (s := towPlace s L e) (T := univ.image fun b => (e b).1)
    fun i v hv => ?_).trans (Nat.mul_le_mul_left _ card_image_le)
  obtain ⟨b, -, hb⟩ := (KSpec.mem_blk_place_iff s e).1 hv
  exact mem_image.2 ⟨b, mem_univ b, hb⟩

variable {s e}

/-- **The first locations on the registers** from the time step `c` on have shapes in `Q`, if those
of the circuit without wait locations have, and the Pauli shapes are in `Q`. -/
theorem firstIn_waitPlace {Q : (towA k u (L + 1)).Sh → Prop} {c : ℕ}
    (hf : (towPlace s L e).circ.FirstIn Q c) (hQ : ∀ σ : (towA k u (L + 1)).Sh,
      σ.1 = SSh.pauli → Q σ) :
    (waitPlace s e).circ.FirstIn Q ((towPlace s L e).wcut c) :=
  KSpec.FirstIn.mix (KSpec.word_symm_strictMono _) (fun _ => hQ _ rfl)
    (KSpec.word_symm_lt_wcut _ c) hf

/-- The fault paths without a fault at a wait location whose part in the circuit is in `𝒢`. -/
def waitGood (𝒢 : Set (Finset (Fin ((towPlace s L e).n + 2)))) :
    Set (Finset (Fin ((waitPlace s e).n + 2))) :=
  {Φ | (∀ j, (towPlace s L e).word.symm (.inl j) ∉ Φ) ∧
    KSpec.pull (towPlace s L e).word Φ ∈ 𝒢}

section Runs

variable {𝒢 : Set (Finset (Fin ((towPlace s L e).n + 2)))} {c : ℕ}
  {U : Matrix (V → TowLb k (L + 1)) (V → TowLb k (L + 1)) ℂ}
  {Φ : Finset (Fin ((waitPlace s e).n + 2))} (hΦ : Φ ∈ waitGood 𝒢)
  {ξ : (waitPlace s e).circ.Rec × (V → TowLb k (L + 1)) → ℂ}
  (hξ : ξ ∈ (waitPlace s e).circ.cutSpan U ((towPlace s L e).wcut c) Φ)

include hΦ hξ

/-- **The fault runs with wait locations vanish** if those of the circuit do. -/
theorem eq_zero_of_waitPlace (h : ∀ Φ ∈ 𝒢, ∀ ξ ∈ (towPlace s L e).circ.cutSpan U c Φ, ξ = 0) :
    ξ = 0 :=
  KSpec.eq_zero_of_mix (KSpec.word_symm_strictMono _)
    (KSpec.exists_word_symm_lt (map_regWait _)) (fun _ => locSp_regWait_le_one _ _)
    (KSpec.word_symm_lt_wcut _ c) hΦ.1 (h _ hΦ.2) hξ

/-- **The fault runs with wait locations give the outcome `o`** if those of the circuit do. -/
theorem eq_zero_of_waitPlace_of_readR_ne {o : Out}
    (h : ∀ Φ ∈ 𝒢, ∀ ξ ∈ (towPlace s L e).circ.cutSpan U c Φ,
      ∀ p, (towPlace s L e).circ.readR p ≠ o → ξ p = 0) (p)
    (hp : (waitPlace s e).circ.readR p ≠ o) : ξ p = 0 :=
  KSpec.eq_zero_of_mix_of_readR_ne (KSpec.word_symm_strictMono _)
    (KSpec.exists_word_symm_lt (map_regWait _)) (fun _ => locSp_regWait_le_one _ _)
    (KSpec.word_symm_lt_wcut _ c) hΦ.1 (h _ hΦ.2) hξ p hp

end Runs

/-- **The total amplitude of the bad fault paths with the wait locations**, of the rate `ω` at the
preparations of the magic states and `q` at the others: every wait location adds a factor
`1 + q`. -/
theorem ampLE_waitPlace {𝒢 : Set (Finset (Fin (s.n + 2)))} {ω q x : ℝ} (hω : 0 ≤ ω) (hq : 0 ≤ q)
    (hx : 0 ≤ x)
    (h : AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q) x) :
    AmpLE.{w} (waitGood (e := e) 𝒢)
      (fun j => if towInj k u (L + 1) ((waitPlace s e).circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ ((s.n + 2) * Fintype.card s.B) * (1 + x) - 1) := by
  classical
  exact KSpec.ampLE_mix (s := towPlace s L e)
    (ρ := fun σ => if towInj k u (L + 1) σ = true then ω else q)
    (fun σ => by split_ifs <;> assumption) (r := q) (fun _ => le_rfl)
    (card_waits_towPlace_le s e) hq hx h

end HilbertMB.StabKit
