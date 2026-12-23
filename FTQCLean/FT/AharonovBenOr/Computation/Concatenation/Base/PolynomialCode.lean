/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Comparison
import FTQCLean.FT.AharonovBenOr.Computation.Code.Supported
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Library

/-!
# The polynomial code as a one-level computation code

The logical letter `a` is encoded as the uniform superposition of the values of the polynomials of
degree at most `d` with value `a` at zero. The gadgets of the polynomial library are proved correct
for a boundary written with Pauli errors, `PolynomialFrame.nativeBoundary`. Here this boundary is
identified with the boundary `cut` of Definition 9, where at most `k` sites carry an arbitrary
operator, and the exact recovery circuit of the library is shown to satisfy the correction and range
clauses of Definition 20.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q X A B S : Ports}

/-- A boundary with more readers and more writers contains more operators. -/
theorem Boundary.through_mono {b c : Boundary Q X} (hr : ∀ L, b.read L → c.read L)
    (hw : ∀ T, b.write T → c.write T) (α : A → Bool) (β : B → Bool) (U : Space Q B A) :
    b.through α β U ≤ c.through α β U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, R, G, hL, hR, hG, rfl⟩
  exact c.factor (fun i hi => hr _ (hL i hi)) (fun i hi => hw _ (hR i hi)) hG

/-- The local rule is monotone in the boundary. -/
theorem Book.LocalRule.boundary_mono {G : Alphabet Q} {m k : ℕ} {P : Book G S m}
    {b c : Boundary Q (words S Q)} (h : P.LocalRule b k) (hr : ∀ L, b.read L → c.read L)
    (hw : ∀ T, b.write T → c.write T) : P.LocalRule c k :=
  fun g a ha => (h g a ha).trans (Boundary.through_mono hr hw _ _ _)

/-- The local rule for `k` faults implies the one for fewer faults. -/
theorem Book.LocalRule.faults_mono {G : Alphabet Q} {m k l : ℕ} {P : Book G S m}
    {b : Boundary Q (words S Q)} (h : P.LocalRule b k) (hl : l ≤ k) : P.LocalRule b l :=
  fun g a ha => h g a (ha.trans hl)

namespace ComputationCode

open scoped ComplexOrder

variable {G : Alphabet Q} {c : Code Q S} {u : Script G S S} {k q : ℕ}

/-- A channel corrects `q` sites once each of its operators sends every encoding operator with at
most `q` damaged sites to a multiple of the clean one. -/
theorem corrects_of_sector [Nonempty Q]
    (h : ∀ i, ∀ T ∈ sector c q, ∃ a : ℂ, u.ideal.op i * T = a • c.embed) : Corrects c q u := by
  intro s hs N hN hsupp i j
  have he : (u.ideal.comp (N.comp (KrausFamily.single c.embed))).map =
      (KrausFamily.single c.embed).map := by
    refine line_agreement (fun _ => Classical.arbitrary Q)
      (u.ideal_tp.comp (hN.comp c.channel)) c.channel c.embed (fun x => ?_)
      (fun _ => ⟨1, (one_smul _ _).symm⟩)
    exact h x.1 _ (supported_sector c hs (hsupp x.2.1))
  have := LinearMap.congr_fun he (Matrix.single i j 1)
  simpa only [KrausFamily.map_comp, KrausFamily.map_single] using this

/-- If every operator of a channel ends with the encoding operator, its outputs are code words. -/
theorem range_of_resets (h : ∀ i, ∃ L : Act Q one S, u.ideal.op i = c.embed * L) :
    RecoveryRange c u := by
  intro ρ hρ ht
  choose L hL using h
  let Y := u.ideal.map ρ
  have hY : c.embed * c.embedᴴ * Y = Y := by
    change _ * u.ideal.map ρ = u.ideal.map ρ
    rw [KrausFamily.map_apply, Matrix.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hL i]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc c.embed, c.gram, Matrix.mul_one]
  have hp : Y.PosSemidef := by
    change (u.ideal.map ρ).PosSemidef
    rw [KrausFamily.map_apply]
    exact Matrix.posSemidef_sum _ fun i _ => hρ.mul_mul_conjTranspose_same _
  have hY' : Y * (c.embed * c.embedᴴ) = Y := by
    have e := congrArg Matrix.conjTranspose hY
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hp.isHermitian.eq] at e
  refine ⟨c.embedᴴ * Y * c.embed, ?_, ?_, ?_⟩
  · simpa using hp.mul_mul_conjTranspose_same c.embedᴴ
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hY']
    exact (KrausFamily.trace_map u.ideal_tp ρ).trans ht
  change Y = _
  calc
    Y = c.embed * c.embedᴴ * Y * (c.embed * c.embedᴴ) := by rw [hY, hY']
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The writers of the boundary of a code are closed under scalar multiples. -/
theorem cut_smul_write (c : Code Q S) (k : ℕ) (z : ℂ) {T : Mat (words S Q) Q}
    (h : (cut c k).write T) : (cut c k).write (z • T) := by
  obtain ⟨M, hm, rfl⟩ := h
  exact ⟨z • M, Submodule.smul_mem _ z hm, rfl⟩

/-- An arbitrary operator on at most `k` sites of a code block is written by the boundary. -/
theorem cut_supported_write (c : Code Q S) {s : Finset S} (hs : s.card ≤ k) {M : Act Q S S}
    (hm : Matrix.IsSupportedOn (X := fun _ : S => Q) M s) :
    (cut c k).write (outputBlock (M * c.embed)) :=
  ⟨_, supported_sector c hs hm, rfl⟩

/-! ### The polynomial code -/

namespace PolynomialBase

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame ReversibleArithmetic
open PolynomialMachine

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

instance : Nonempty (fieldPorts p) := ⟨(0 : ZMod p)⟩

/-- The encoding operator of the library as a map from one letter to the letters of a block. -/
def encoder : Mat (words (positionsOf I) (fieldPorts p)) (fieldPorts p) := f.encodeWord

/-- The span of the Pauli errors of weight at most `n` on the encoding operator. -/
def pauliSector (n : ℕ) :
    Submodule ℂ (Mat (words (positionsOf I) (fieldPorts p)) (fieldPorts p)) := f.sector n

/-- The polynomial code of the library, with one site for each evaluation point. -/
def polynomialCode (hd : 0 < f.degree) : Code (fieldPorts p) (positionsOf I) where
  longer := by
    change 1 < Fintype.card I
    rw [f.length]
    omega
  embed := (encoder f).submatrix (Equiv.refl _) (oneBasis (fieldPorts p))
  gram := by
    have h : (encoder f)ᴴ * encoder f = 1 := f.encodeWord_gram
    refine (Matrix.submatrix_mul_equiv (encoder f)ᴴ (encoder f) (oneBasis (fieldPorts p))
      (Equiv.refl _) (oneBasis (fieldPorts p))).trans ?_
    rw [h]
    exact Matrix.submatrix_one_equiv _

variable (hd : 0 < f.degree)

theorem embed_block : outputBlock (polynomialCode f hd).embed = encoder f := by
  ext x a
  exact congrArg (encoder f x) ((oneBasis (fieldPorts p)).apply_symm_apply a)

theorem output_mul (M : Act (fieldPorts p) (positionsOf I) (positionsOf I))
    (T : Act (fieldPorts p) (positionsOf I) one) :
    outputBlock (M * T) = (show Mat (words (positionsOf I) (fieldPorts p))
      (words (positionsOf I) (fieldPorts p)) from M) * outputBlock T := by
  rfl

theorem output_injective {T R : Act (fieldPorts p) (positionsOf I) one}
    (h : outputBlock T = outputBlock R) : T = R := by
  ext x y
  have e := congrFun (congrFun h x) (oneBasis _ y)
  change T x ((oneBasis _).symm (oneBasis _ y)) = R x ((oneBasis _).symm (oneBasis _ y)) at e
  rwa [Equiv.symm_apply_apply] at e

/-- The operators with at most `n` damaged sites are the span of the Pauli errors of weight at most
`n` on the encoding operator. -/
theorem sector_iff (n : ℕ) (T : Act (fieldPorts p) (positionsOf I) one) :
    T ∈ sector (polynomialCode f hd) n ↔ outputBlock T ∈ pauliSector f n := by
  let e : Act (fieldPorts p) (positionsOf I) one ≃ₗ[ℂ]
      Mat (words (positionsOf I) (fieldPorts p)) (fieldPorts p) :=
    Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (oneBasis (fieldPorts p))
  have he (T) : e T = outputBlock T := rfl
  constructor
  · intro h
    refine Submodule.span_induction (p := fun M _ => outputBlock M ∈ pauliSector f n) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨s, hs, d, b, _, rfl⟩
      change outputBlock (patch (siteSplit _ s) d b (polynomialCode f hd).embed) ∈ _
      rw [← overwrite_action, output_mul, embed_block]
      exact f.site_sector ((overwrite_supported s d (b, ())).mem_siteErrors (Limited.card hs))
    · rw [← he, map_zero]
      exact Submodule.zero_mem _
    · intro M N _ _ hm hn
      rw [← he, map_add]
      exact Submodule.add_mem _ hm hn
    intro a M _ hm
    rw [← he, map_smul]
    exact Submodule.smul_mem _ a hm
  intro h
  suffices hle : pauliSector f n ≤
      (sector (polynomialCode f hd) n).comap e.symm.toLinearMap by
    have ht : e.symm (outputBlock T) ∈ sector (polynomialCode f hd) n := hle h
    rwa [← he, e.symm_apply_apply] at ht
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, x, z, hs, hx, hz, rfl⟩
  let W : Act (fieldPorts p) (positionsOf I) (positionsOf I) := shiftWord x z
  have hw : W ∈ siteErrors (fun _ : I => ZMod p) n := by
    rw [← QuditPauli.span_toMatrix_weight_le]
    refine Submodule.subset_span ⟨⟨x, z, 0⟩, (card_le_card fun i hi => ?_).trans hs, rfl⟩
    rcases GenPauli.mem_support.mp hi with hi | hi
    · exact hx ((RecoveryFaultSets.mem_wordSupport _ _).mpr hi)
    exact hz ((RecoveryFaultSets.mem_wordSupport _ _).mpr hi)
  have hm : W * (polynomialCode f hd).embed ∈ sector (polynomialCode f hd) n := by
    let L : Act (fieldPorts p) (positionsOf I) (positionsOf I) →ₗ[ℂ]
        Act (fieldPorts p) (positionsOf I) one :=
      { toFun := fun N => N * (polynomialCode f hd).embed
        map_add' := fun _ _ => Matrix.add_mul _ _ _
        map_smul' := fun a N => Matrix.smul_mul a N _ }
    suffices hl : siteErrors (fun _ : I => ZMod p) n ≤
        (sector (polynomialCode f hd) n).comap L from hl hw
    exact iSup_le fun s N hn => supported_sector (polynomialCode f hd) s.property hn
  have hh : e (W * (polynomialCode f hd).embed) = f.disturbed x z := by
    rw [he, output_mul, embed_block]
    rfl
  change e.symm (f.disturbed x z) ∈ sector (polynomialCode f hd) n
  rw [← hh]
  exact (e.symm_apply_apply (W * (polynomialCode f hd).embed)).symm ▸ hm

/-- The boundary for which the library is proved is the boundary of Definition 9. -/
theorem cut_native : cut (polynomialCode f hd) f.budget = f.nativeBoundary := by
  have hw (T : Mat (words (positionsOf I) (fieldPorts p)) (fieldPorts p)) :
      (cut (polynomialCode f hd) f.budget).write T ↔ f.nativeBoundary.write T := by
    constructor
    · rintro ⟨H, hH, rfl⟩
      exact (sector_iff f hd _ H).mp hH
    intro h
    let H : Act (fieldPorts p) (positionsOf I) one := T.submatrix (Equiv.refl _) (oneBasis _)
    have hh : outputBlock H = T := by
      ext x a
      exact congrArg (T x) ((oneBasis (fieldPorts p)).apply_symm_apply a)
    exact ⟨H, (sector_iff f hd _ H).mpr (hh ▸ h), hh.symm⟩
  have hr (L : Mat (fieldPorts p) (words (positionsOf I) (fieldPorts p))) :
      (cut (polynomialCode f hd) f.budget).read L ↔ f.nativeBoundary.read L := by
    constructor
    · exact fun h E he => (cut (polynomialCode f hd) f.budget).pair h ((hw E).mpr he)
    intro h
    let R : Act (fieldPorts p) one (positionsOf I) := L.submatrix (oneBasis _) (Equiv.refl _)
    have hh : inputBlock R = L := by
      ext a x
      exact congrArg (fun b => L b x) ((oneBasis (fieldPorts p)).apply_symm_apply a)
    refine ⟨R, fun T ht => ?_, hh.symm⟩
    obtain ⟨z, hz⟩ : ∃ z : ℂ, L * outputBlock T = z • (1 : Mat (fieldPorts p) (fieldPorts p)) :=
      h _ ((hw _).mp ⟨T, ht, rfl⟩)
    refine ⟨z, ?_⟩
    rw [← hh, block_pair] at hz
    ext a b
    have hab := congrFun (congrFun hz (oneBasis _ a)) (oneBasis _ b)
    simpa [Matrix.one_apply] using hab
  cases hc : cut (polynomialCode f hd) f.budget with
  | mk r w _ =>
    cases hn : f.nativeBoundary with
    | mk r' w' _ =>
      have h₁ : r = r' := funext fun L => propext (by simpa only [hc, hn] using hr L)
      have h₂ : w = w' := funext fun T => propext (by simpa only [hc, hn] using hw T)
      subst h₁ h₂
      rfl

/-! ### Recovery -/

variable [Nonempty I]

/-- The recovery circuit of the library on the sites of one block. -/
def recoveryProgram : Program (polynomialAlphabet p) (registers p I) (registers p I) :=
  f.physicalRepair.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
    (LevelReduction.Wiring.flatten (fieldPorts p) I)

/-- The recovery circuit as a script. -/
def recovery : Script (polynomialAlphabet p) (positionsOf I) (positionsOf I) :=
  (recoveryProgram f).net

theorem recovery_timed : (recovery f).Timed := (recoveryProgram f).timed

theorem recovery_act {n : ℕ} {M : Act (fieldPorts p) (positionsOf I) (positionsOf I)}
    (h : Branch (recovery f) n M) : f.physicalRepair.act n M := by
  obtain ⟨N, hN, he⟩ := LevelReduction.Program.route_act
    (P := f.physicalRepair) (⟨M, h, rfl⟩ : (recoveryProgram f).act n M)
  have : (M : Matrix (I → ZMod p) (I → ZMod p) ℂ) = N := he
  rwa [this]

/-- Fault-free recovery corrects arbitrary errors on `budget` sites. -/
theorem recovery_corrects (hk : 0 < f.budget) :
    Corrects (polynomialCode f hd) f.budget (recovery f) := by
  refine corrects_of_sector fun i T ht => ?_
  obtain ⟨z, hz⟩ := (f.physical_repair_restores hk (recovery_act f (ideal_branch _ i))).2 _
    ((sector_iff f hd _ T).mp ht)
  exact ⟨z, output_injective ((output_mul _ T).trans (hz.trans
    (congrArg (z • ·) (embed_block f hd).symm)))⟩

/-- Fault-free recovery sends every state to a code word. -/
theorem recovery_range : RecoveryRange (polynomialCode f hd) (recovery f) := by
  refine range_of_resets fun i => ?_
  obtain ⟨L, hL⟩ := f.physical_repair_reset (recovery_act f (ideal_branch _ i))
  let R : Act (fieldPorts p) one (positionsOf I) :=
    (show Mat (fieldPorts p) (words (positionsOf I) (fieldPorts p)) from L).submatrix
      (oneBasis _) (Equiv.refl _)
  refine ⟨R, ?_⟩
  refine Eq.trans hL ?_
  exact (Matrix.submatrix_mul_equiv (show Mat (words (positionsOf I) (fieldPorts p))
    (fieldPorts p) from f.encodeWord) (show Mat (fieldPorts p) (words (positionsOf I)
      (fieldPorts p)) from L) (Equiv.refl _) (oneBasis (fieldPorts p)) (Equiv.refl _)).symm

/-- One arbitrary fault during recovery leaves a correctable block correctable. -/
theorem recovery_confines (hk : 0 < f.budget) {n : ℕ} (hn : n ≤ 1)
    {M : Act (fieldPorts p) (positionsOf I) (positionsOf I)} (h : Branch (recovery f) n M)
    {T : Act (fieldPorts p) (positionsOf I) one}
    (ht : T ∈ sector (polynomialCode f hd) f.budget) :
    M * T ∈ sector (polynomialCode f hd) n := by
  rw [sector_iff, output_mul]
  exact f.physical_repair_sector hk hn (recovery_act f h) ((sector_iff f hd _ T).mp ht)

/-- The library satisfies the local rule for the boundary of Definition 9: a gadget with at most
one fault acts as its gate between blocks with at most `budget` arbitrary errors. -/
theorem library_cut_rule (hk : 0 < f.budget) (hb : f.budget = 1) :
    (f.physicalLibrary hd hk hb).book.LocalRule (cut (polynomialCode f hd) 1) 1 := by
  have h := f.library_rule hd hk hb
  rw [← cut_native f hd] at h
  rwa [hb] at h

end PolynomialBase

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
