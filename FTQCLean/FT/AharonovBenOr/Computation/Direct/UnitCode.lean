/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.UnitCode
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.OneLevel
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Decoder
import FTQCLean.FT.AharonovBenOr.Computation.Direct.OneFault
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Restore
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# The polynomial codes as computation codes for one fault

The polynomial codes of Aharonov and Ben-Or, Section 5, that correct one error are computation codes
in the sense of their Definition 20 with one fault and spread one, for a finite universal set of
gates on five sites.

The correction is not the one of the paper. It consists of the recovery of the gadget library
followed by a pass in which every syndrome is measured twice and a correction is applied only if
both results agree. The gate procedures are the gadgets of the library followed by this correction.
The case of more than one fault is not treated here.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase

open Target TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame PolynomialMachine

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (f : PolynomialFrame I p)

local notation "Letters" => Layout.many I (cell p)

section Blocks

/-- A program on the letters of a block as a circuit on its sites. -/
def onBlock (P : Program (polynomialAlphabet p) Letters Letters) :
    Script (polynomialAlphabet p) (positionsOf I) (positionsOf I) :=
  (P.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
    (LevelReduction.Wiring.flatten (fieldPorts p) I)).net

theorem onBlock_act {P : Program (polynomialAlphabet p) Letters Letters} {n : ℕ}
    {M : Act (fieldPorts p) (positionsOf I) (positionsOf I)} (h : Branch (onBlock P) n M) :
    P.act n M := by
  obtain ⟨N, hN, he⟩ := LevelReduction.Program.route_act (P := P)
    (i := LevelReduction.Wiring.flatten (fieldPorts p) I)
    (o := LevelReduction.Wiring.flatten (fieldPorts p) I) (⟨M, h, rfl⟩ : Program.act _ n M)
  have : (M : Matrix (I → ZMod p) (I → ZMod p) ℂ) = N := he
  rwa [this]

/-- A pullback of the circuit with one fault is a pullback of the program with one fault. -/
theorem onBlock_hit {P : Program (polynomialAlphabet p) Letters Letters}
    {K : Pull (fieldPorts p) (positionsOf I) (positionsOf I)} (h : Net.Hit (onBlock P) K) :
    ∃ F, P.Hit F ∧ ∀ R : Matrix (I → ZMod p) (I → ZMod p) ℂ, K R = F R := by
  obtain ⟨F, hF, he⟩ := Program.Hit.route (P := P)
    (i := LevelReduction.Wiring.flatten (fieldPorts p) I)
    (o := LevelReduction.Wiring.flatten (fieldPorts p) I) ⟨K, h, rfl⟩
  exact ⟨F, hF, fun R => he R⟩

/-- A program that takes the code words to `V` up to damage on one site, as a circuit over the
target hardware. -/
theorem block_oneSite (hd : 0 < f.degree) {P : Program (polynomialAlphabet p) Letters Letters}
    {V : Matrix (I → ZMod p) (ZMod p) ℂ} (hV : Vᴴ * V = 1)
    (h₀ : ∀ {M}, P.act 0 M → ∃ z : ℂ, M * f.encodeWord = z • V)
    (h₁ : ∀ {K}, P.Hit K → ∃ s : Finset I, s.card ≤ 1 ∧ ∀ x : I → Matrix (ZMod p) (ZMod p) ℂ,
      (∀ i ∈ s, x i = 1) →
        f.encodeWordᴴ * K (Matrix.piKron x) * f.encodeWord = Vᴴ * Matrix.piKron x * V) :
    OneSite ((physical p).script (onBlock P)) (polynomialCode f hd).embed
      (Matrix.submatrix V (Equiv.refl _) (oneBasis (fieldPorts p))) := by
  let e : Wire one (fieldPorts p) ≃ ZMod p := oneBasis (fieldPorts p)
  let V' : Act (fieldPorts p) (positionsOf I) one := V.submatrix (Equiv.refl _) e
  have hs (T : Matrix (I → ZMod p) (ZMod p) ℂ) (R : Matrix (I → ZMod p) (I → ZMod p) ℂ) :
      (T.submatrix (Equiv.refl _) e)ᴴ * R * T.submatrix (Equiv.refl _) e =
        (Tᴴ * R * T).submatrix e e := rfl
  have hV' : V'ᴴ * V' = 1 := by
    have h : (Vᴴ * V).submatrix e e = 1 := by
      rw [hV]
      exact Matrix.submatrix_one_equiv e
    exact h
  constructor
  · intro M
    rw [adjoint_map_of_map ((physical_exact p).script_ideal (onBlock P))]
    refine exact_pull (Net.ideal_tp _) (polynomialCode f hd).gram hV' (fun i => ?_) M
    obtain ⟨z, hz⟩ := h₀ (onBlock_act (ideal_branch (onBlock P) i))
    refine Submodule.mem_span_singleton.mpr ⟨z, ?_⟩
    exact (congrArg (fun T : Matrix (I → ZMod p) (ZMod p) ℂ => T.submatrix (Equiv.refl _) e)
      hz).symm
  intro K hK
  obtain ⟨F, hF, he⟩ := onBlock_hit ((physical_exact p).hit hK)
  obtain ⟨s, hc, hx⟩ := h₁ hF
  refine ⟨s, hc, fun M hM => ?_⟩
  refine Submodule.span_induction (p := fun M _ => (polynomialCode f hd).embedᴴ * K M *
    (polynomialCode f hd).embed = V'ᴴ * M * V') ?_ (by simp) ?_ ?_ hM
  · rintro _ ⟨Y, hY, rfl⟩
    have h := hx Y fun i hi => hY i (not_not.mpr hi)
    rw [← he] at h
    exact congrArg (fun T : Matrix (ZMod p) (ZMod p) ℂ => T.submatrix e e) h
  · intro x y _ _ hx hy
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hx, hy, Matrix.mul_add, Matrix.add_mul]
  intro a x _ hx
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hx, Matrix.mul_smul, Matrix.smul_mul]

end Blocks

variable [Nonempty I]

/-- The second correction of a block: two syndromes of each kind, and a correction where they
agree. -/
def refreshBlock : Script (hardware p) (positionsOf I) (positionsOf I) :=
  (physical p).script (onBlock f.refresh)

theorem refreshBlock_timed : (refreshBlock f).Timed :=
  (physical_fits p).script_timed (Program.timed _)

/-- The coherent reader of a block with a decoder for every site. -/
def coherentBlock : Script (hardware p) (positionsOf I) (positionsOf I) :=
  (physical p).script (onBlock f.coherentRead)

theorem coherentBlock_timed : (coherentBlock f).Timed :=
  (physical_fits p).script_timed (Program.timed _)

/-- The reader writes the encoded letter coherently on all sites, and one faulty gate damages one
fixed site. -/
theorem coherentBlock_oneSite (hd : 0 < f.degree) :
    OneSite (coherentBlock f) (polynomialCode f hd).embed
      (Code.repeat (fieldPorts p) (positionsOf I)) := by
  have hV : (repeatedLetter : Matrix (I → ZMod p) (ZMod p) ℂ)ᴴ *
      (repeatedLetter : Matrix (I → ZMod p) (ZMod p) ℂ) = 1 := by
    let e : Wire one (fieldPorts p) ≃ ZMod p := oneBasis (fieldPorts p)
    let _ : Nonempty (positionsOf I) := ‹Nonempty I›
    have h := congrArg (fun T : Matrix (Wire one (fieldPorts p)) (Wire one (fieldPorts p)) ℂ =>
      T.submatrix e.symm e.symm) (repeat_gram (fieldPorts p) (positionsOf I))
    exact h.trans (Matrix.submatrix_one_equiv e.symm)
  exact block_oneSite f hd hV f.coherentRead_clean (f.coherentRead_hit hd)

omit [Nonempty I] in
/-- An operator property that is linear passes to an exact implementation. -/
theorem physical_sector {u : Script (polynomialAlphabet p) (positionsOf I) (positionsOf I)}
    {c : Code (fieldPorts p) (positionsOf I)} {T : Act (fieldPorts p) (positionsOf I) one} {k : ℕ}
    (h : ∀ i, u.ideal.op i * T ∈ sector c k) (i) :
    ((physical p).script u).ideal.op i * T ∈ sector c k :=
  channel_span ((physical_exact p).script_ideal u)
    (U := (sector c k).comap (mulRightLinearMap (Wire (positionsOf I) (fieldPorts p)) ℂ T)) h i

/-- The two corrections of a block satisfy the requirements for one fault. -/
theorem renewal (hd : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1) :
    Renewal (polynomialCode f hd) (recoverBlock f) (refreshBlock f) := by
  have h₂ := f.degree_two hk
  have hr {A : Matrix (I → ZMod p) (I → ZMod p) ℂ} (ha : f.refresh.act 0 A)
      {R : Matrix (I → ZMod p) (ZMod p) ℂ} (hR : R ∈ f.sector 1) :
      ∃ z : ℂ, A * R = z • f.encodeWord :=
    f.refresh_restores h₂ (f.lowSource_clean h₂) (f.highSource_clean h₂) ha hR
  have he : f.encodeWord ∈ f.sector 1 := by
    have h := (sector_iff f hd 1 _).mp (sector_own (polynomialCode f hd) 1)
    rwa [embed_block] at h
  refine ⟨fun i T hT => ?_, fun L hL => ?_, fun i T hT => ?_, ?_⟩
  · exact physical_sector (fun i => recovery_confines f hd hk (Nat.zero_le 1)
      (ideal_branch _ i) (hb.symm ▸ hT)) i
  · obtain ⟨N, hN, hn, hi⟩ := hit_branches ((physical_exact p).hit hL)
    exact ⟨N, hN, hn, fun i T hT => recovery_confines f hd hk le_rfl (hi i) (hb.symm ▸ hT)⟩
  · refine physical_sector (fun i => ?_) i
    obtain ⟨z, hz⟩ := hr (onBlock_act (ideal_branch (onBlock f.refresh) i))
      ((sector_iff f hd 1 T).mp hT)
    rw [show (onBlock f.refresh).ideal.op i * T = z • (polynomialCode f hd).embed from
      output_injective (by rw [output_mul]; exact hz)]
    exact Submodule.smul_mem _ _ (sector_own _ 0)
  exact (block_oneSite f hd f.encodeWord_gram (fun ha => hr ha he)
    (f.refresh_keeps h₂).hit).hit

/-- Definition 20 of Aharonov and Ben-Or for the polynomial codes that correct one error, with one
fault and spread one. The letters are a finite universal set of gates on five sites. -/
def polynomialUnitCode (hd : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)
    (hp : (primeSetUp p).Valid) :
    Definition20 (alphabet (primeSetUp p)) (primeSetUp p) (positionsOf I) 1 1 :=
  unitCode (hardwareBook_rule f hd hk hb) (hardwareBook_schedule f hd hk hb)
    (renewal f hd hk hb) hp (recoverBlock_timed f) (refreshBlock_timed f) (recoverBlock_range f hd)
    (coherentBlock_timed f) (coherentBlock_oneSite f hd)

/-- The spread clauses hold as printed. -/
theorem polynomialUnitCode_stepwise (hd : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)
    (hp : (primeSetUp p).Valid) : (polynomialUnitCode f hd hk hb hp).Stepwise :=
  unitCode_stepwise ..

namespace Thirteen

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] prime

/-- A computation code with one fault and spread one, on blocks of thirteen sites over the field
of 17 elements. -/
def unitCode : Definition20 (alphabet (primeSetUp 17)) (primeSetUp 17) (positionsOf (Fin 13)) 1 1 :=
  polynomialUnitCode frame positive single.symm.le single setUp_valid

theorem unitCode_stepwise : unitCode.Stepwise := polynomialUnitCode_stepwise ..

end Thirteen

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase
