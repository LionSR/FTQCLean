/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeStab
import FTQCLean.FT.Tower.UnencodeMarginal
import FTQCLean.FT.Tower.Tableau.Gadgets

/-!
# Finite criteria for the certificates of a decoding gadget

The unencoding tower (`Gadgets.Unenc.ancillaQuality_lev_of_base`) takes three certificates on a
decoding gadget `U` and one hypothesis `h0` on the logical circuit (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–502). This file reduces each of them to checks on finitely many vectors, in
the form that a tableau or bit-mask simulation of a concrete gadget can decide.

* `Gadgets.Unenc.SupportedIn`: the records of the decoding gadget on encoded inputs lie in `RU`
  once the detector-consistent records of a tableau fixing the encoded input do
  (`SupportedIn.of_detRecords`, from `Tableau.add_flipIn_mem_detRecords`).
* `Gadgets.Unenc.IsDecoding`: the correction clauses follow from the gadget on the logical
  operators (`dual V`) and on the errors of weight at most `t`, by additivity
  (`IsDecoding.of_checks`); on the logical operators it suffices to check a spanning set
  (`forall_mem_of_le_span`). A rule `κ ∘ σ + λ` with `σ`, `λ` additive and `κ 0 = 0` is additive
  at the records with `σ = 0` (`rule_add_of_eq_zero`), as for a rule read off a syndrome.
* `h0`: it suffices to check the input errors `Z` on single qubits
  (`OutCirc.sec_comap_outFrame_mem_of_zAt`); for a circuit without measurements every `Z`-type
  input error gives a vector of the sector of the stabilizer of its output state
  (`OutCirc.sec_comap_outFrame_mem_stateStabSector`).

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.SupportedIn.of_detRecords`
* `FTQCLean.Tower.Gadgets.Unenc.IsDecoding.of_checks`
* `FTQCLean.Tower.Gadgets.Unenc.forall_mem_of_le_span`
* `FTQCLean.Tower.OutCirc.sec_comap_outFrame_mem_of_zAt`
* `FTQCLean.Tower.OutCirc.sec_comap_outFrame_mem_stateStabSector`
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc)

/-! ### The records on encoded inputs -/

/-- A Pauli error on the encoded input of the decoding gadget is the error extended by the
identity on the ancillas. -/
theorem inEnc_ofSymp_mul (f : Symp G.B F2) (E : Matrix (G.B → F2) F2 ℂ) :
    U.inEnc (Pauli.toMatrix (GenPauli.ofSymp f) * E) =
      Pauli.toMatrix (GenPauli.ofSymp (extendInl f)) * U.inEnc E :=
  (Tableau.ofSymp_extendInl_mul_encE f E).symm

variable {U}

/-- **The records of the decoding gadget on encoded inputs from a tableau** (Gottesman
`1310.2984v3`, Section 6, lines 449–502): if the encoder of the logical gadgets is the encoded
zero state with the Pauli frame applied, and the tableau `S` fixes the encoded input of the zero
frame, the certificate `SupportedIn H RU` holds for every `RU` containing the
detector-consistent records of `S`. -/
theorem SupportedIn.of_detRecords (H : G.IsLogical)
    (henc : ∀ f, H.enc f = Pauli.toMatrix (GenPauli.ofSymp f) * H.enc 0)
    (S : List (Tableau.SPauli ((G.B ⊕ U.UAnc) ⊕ Unit)))
    (hS : ∀ e ∈ S, ∀ τ, e.Fixes τ (Tableau.vec (U.inEnc (H.enc 0))))
    {RU : Set (U.frag.Loc → F2)} (hRU : Tableau.detRecords U.frag Unit S ⊆ RU) :
    U.SupportedIn H RU where
  mem f r h := by
    rw [henc, inEnc_ofSymp_mul] at h
    exact hRU (Tableau.add_flipIn_mem_detRecords U.frag S _ hS (extendInl f) r h)

/-! ### Additive rules -/

/-- **A rule read off a syndrome is additive at the records of zero syndrome**: for additive `σ`
and `λ` and `κ 0 = 0`, the rule `s ↦ κ (σ s) + λ s` satisfies the additivity clause of
`IsDecoding` at every `s₀` with `σ s₀ = 0`. -/
theorem rule_add_of_eq_zero {L A : Type*} [AddCommMonoid L] [AddCommMonoid A] (σ : L →+ A)
    (κ : A → F2) (hκ : κ 0 = 0) (lam : L →+ F2) :
    ∀ s₀ ∈ {s | σ s = 0}, ∀ δ, κ (σ (s₀ + δ)) + lam (s₀ + δ) =
      (κ (σ s₀) + lam s₀) + (κ (σ δ) + lam δ) := by
  intro s₀ hs₀ δ
  have h : σ s₀ = 0 := hs₀
  rw [map_add, map_add, h, zero_add, hκ]
  ring

/-! ### The correction clauses from finitely many checks -/

variable (U) in
/-- The flip of the extension of a sum of block errors. -/
theorem flipIn_extendInl_add (f f' : Symp G.B F2) :
    U.frag.flipIn (extendInl (f + f')) 0 =
      U.frag.flipIn (extendInl f) 0 + U.frag.flipIn (extendInl f') 0 := by
  rw [extendInl_add, ← U.frag.flipIn_add, add_zero]

private theorem f2_eq_of_add_eq_zero' {a b : F2} (h : a + b = 0) : a = b := by
  revert a b
  decide

private theorem f2_eq_zero_of_eq_add_self {a : F2} (h : a = a + a) : a = 0 := by
  revert a
  decide

/-- **One correction clause from the logical operators and the small errors**: let `o` be an
additive output coordinate, `tr` a rule additive at `RU`, and `lg` a coordinate vanishing on the
isotropic subspace `V`. If on every logical operator `m ∈ dual V` the flip lies in `RU` and the
corrected output is `lg m`, and on every error of weight at most `t` the corrected output is
zero, then on every frame `e` decoding to `l ∈ dual V` the corrected output is `lg l`. -/
theorem correct_of_checks {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
    (o : Symp G.B F2 → F2) (ho : ∀ f f', o (f + f') = o f + o f')
    (lg : Symp G.B F2 →ₗ[F2] F2) (tr : (U.frag.Loc → F2) → F2) {RU : Set (U.frag.Loc → F2)}
    (htr : ∀ s₀ ∈ RU, ∀ δ, tr (s₀ + δ) = tr s₀ + tr δ)
    (hiso : V ≤ Symp.dual V) (hlg : ∀ n ∈ V, lg n = 0)
    (hdual : ∀ m ∈ Symp.dual V, U.frag.flipIn (extendInl m) 0 ∈ RU ∧
      o m + tr (U.frag.flipIn (extendInl m) 0) = lg m)
    (hsmall : ∀ g : Symp G.B F2, Symp.weight g ≤ t →
      o g + tr (U.frag.flipIn (extendInl g) 0) = 0)
    {e l : Symp G.B F2} (hl : l ∈ Symp.dual V) (hdec : Decodes V t e l) :
    o e + tr (U.frag.flipIn (extendInl e) 0) = lg l := by
  obtain ⟨f, hf, hn⟩ := hdec
  have hself : ∀ a : Symp G.B F2, a + a = 0 := fun a => ZModModule.add_self a
  have he : e = (e + f) + f := by rw [add_assoc, hself, add_zero]
  have hm : e + f ∈ Symp.dual V := by
    have h := (Symp.dual V).add_mem (hiso hn) hl
    rwa [add_assoc (e + f), hself, add_zero] at h
  have hlm : lg (e + f) = lg l := by
    have h := hlg _ hn
    rw [map_add] at h
    exact f2_eq_of_add_eq_zero' h
  obtain ⟨hR, hm'⟩ := hdual _ hm
  calc o e + tr (U.frag.flipIn (extendInl e) 0)
      = (o (e + f) + tr (U.frag.flipIn (extendInl (e + f)) 0)) +
          (o f + tr (U.frag.flipIn (extendInl f) 0)) := by
        conv_lhs => rw [he]
        rw [ho, flipIn_extendInl_add, htr _ hR]
        ring
    _ = lg l := by rw [hm', hsmall f hf, add_zero, hlm]

/-- **The certificate of a decoding gadget from finitely many checks** (Gottesman `1310.2984v3`,
Section 6, lines 449–502): the correction clauses of `IsDecoding` follow from the gadget on the
logical operators (`hflip`, `hX`, `hZ`) and on the errors of weight at most `t` (`hsX`, `hsZ`),
for an isotropic `V` on which the logical coordinates vanish. The logical clauses may be checked
on a spanning set (`forall_mem_of_le_span`). -/
theorem IsDecoding.of_checks {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)} (hiso : V ≤ Symp.dual V) (hlx : ∀ n ∈ V, lx n = 0)
    (hlz : ∀ n ∈ V, lz n = 0)
    (trX_add : ∀ s₀ ∈ RU, ∀ δ, trX (s₀ + δ) = trX s₀ + trX δ)
    (trZ_add : ∀ s₀ ∈ RU, ∀ δ, trZ (s₀ + δ) = trZ s₀ + trZ δ)
    (hflip : ∀ m ∈ Symp.dual V, U.frag.flipIn (extendInl m) 0 ∈ RU)
    (hX : ∀ m ∈ Symp.dual V, U.outX m + trX (U.frag.flipIn (extendInl m) 0) = lx m)
    (hZ : ∀ m ∈ Symp.dual V, U.outZ m + trZ (U.frag.flipIn (extendInl m) 0) = lz m)
    (hsX : ∀ g : Symp G.B F2, Symp.weight g ≤ t →
      U.outX g + trX (U.frag.flipIn (extendInl g) 0) = 0)
    (hsZ : ∀ g : Symp G.B F2, Symp.weight g ≤ t →
      U.outZ g + trZ (U.frag.flipIn (extendInl g) 0) = 0)
    (ancX : ∀ a : U.UAnc, Symp.x (U.frag.outFrame (zAt (.inr a)) 0) (.inr U.out) +
      trX (U.frag.flipIn (zAt (.inr a)) 0) = 0)
    (ancZ : ∀ a : U.UAnc, Symp.z (U.frag.outFrame (zAt (.inr a)) 0) (.inr U.out) +
      trZ (U.frag.flipIn (zAt (.inr a)) 0) = 0) :
    U.IsDecoding V t lx lz trX trZ RU where
  correctX _ _ hl hdec := correct_of_checks U.outX U.outX_add lx trX trX_add hiso hlx
    (fun m hm => ⟨hflip m hm, hX m hm⟩) hsX hl hdec
  correctZ _ _ hl hdec := correct_of_checks U.outZ U.outZ_add lz trZ trZ_add hiso hlz
    (fun m hm => ⟨hflip m hm, hZ m hm⟩) hsZ hl hdec
  trX_add := trX_add
  trZ_add := trZ_add
  ancX := ancX
  ancZ := ancZ

/-- **The logical clauses on a spanning set**: if `RU` is closed under addition, the rule `tr`
is additive at `RU` and the coordinate `o` is additive, the clauses "the flip lies in `RU`" and
"the corrected output is `lg m`" hold on a subspace `W` once they hold on a set spanning it. -/
theorem forall_mem_of_le_span {W : Submodule F2 (Symp G.B F2)} {gens : Set (Symp G.B F2)}
    (hW : W ≤ Submodule.span F2 gens)
    (o : Symp G.B F2 → F2) (ho : ∀ f f', o (f + f') = o f + o f')
    (lg : Symp G.B F2 →ₗ[F2] F2) (tr : (U.frag.Loc → F2) → F2) {RU : Set (U.frag.Loc → F2)}
    (hRU0 : (0 : U.frag.Loc → F2) ∈ RU) (hRUadd : ∀ a ∈ RU, ∀ b ∈ RU, a + b ∈ RU)
    (htr : ∀ s₀ ∈ RU, ∀ δ, tr (s₀ + δ) = tr s₀ + tr δ)
    (hg : ∀ g ∈ gens, U.frag.flipIn (extendInl g) 0 ∈ RU ∧
      o g + tr (U.frag.flipIn (extendInl g) 0) = lg g) :
    ∀ m ∈ W, U.frag.flipIn (extendInl m) 0 ∈ RU ∧
      o m + tr (U.frag.flipIn (extendInl m) 0) = lg m := by
  have hf0 : U.frag.flipIn (extendInl (0 : Symp G.B F2)) 0 = 0 := by
    rw [extendInl_zero, Frag.flipIn_zero_zero]
  have ho0 : o 0 = 0 := by
    have h := ho 0 0
    rw [add_zero] at h
    exact f2_eq_zero_of_eq_add_self h
  have htr0 : tr 0 = 0 := by
    have h := htr 0 hRU0 0
    rw [add_zero] at h
    exact f2_eq_zero_of_eq_add_self h
  have hzero : U.frag.flipIn (extendInl (0 : Symp G.B F2)) 0 ∈ RU ∧
      o 0 + tr (U.frag.flipIn (extendInl (0 : Symp G.B F2)) 0) = lg 0 := by
    rw [hf0, ho0, htr0, map_zero, add_zero]
    exact ⟨hRU0, rfl⟩
  suffices hs : ∀ m ∈ Submodule.span F2 gens, U.frag.flipIn (extendInl m) 0 ∈ RU ∧
      o m + tr (U.frag.flipIn (extendInl m) 0) = lg m from fun m hm => hs m (hW hm)
  intro m hm
  induction hm using Submodule.span_induction with
  | mem x hx => exact hg x hx
  | zero => exact hzero
  | add x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · rw [flipIn_extendInl_add]
      exact hRUadd _ hx.1 _ hy.1
    · rw [flipIn_extendInl_add, ho, htr _ hx.1, map_add, ← hx.2, ← hy.2]
      ring
  | smul c x _ hx =>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul]
      exact hzero
    · rw [one_smul]
      exact hx

end Gadgets.Unenc

/-! ### The hypothesis at level `0` -/

namespace OutCirc

variable {Out O : Type} (X : OutCirc Out O)

/-- **The hypothesis at level `0` from single-qubit `Z` errors** (Gottesman `1310.2984v3`,
Section 6, lines 441–502): the final error of a `Z`-type input error is the sum of those of its
single-qubit components, so the hypothesis `h0` of `Gadgets.Unenc.ancillaQuality_lev_of_base`
holds for a subspace `Sp` once it holds for every input error `zAt q`. -/
theorem sec_comap_outFrame_mem_of_zAt {P : Type} (sec : Symp O F2 →+ (P → F2))
    {Sp : Submodule F2 (P → F2)}
    (h : ∀ q, sec (Symp.comap X.out (X.circ.frag.outFrame (zAt q) 0)) ∈ Sp) :
    ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      sec (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp := by
  intro v hv
  suffices hs : ∀ s : Finset X.circ.Q,
      sec (Symp.comap X.out (X.circ.frag.outFrame (∑ q ∈ s, zAt q) 0)) ∈ Sp by
    rw [eq_sum_zAt hv]
    exact hs _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, Frag.outFrame_zero_zero, map_zero, map_zero]
    exact Sp.zero_mem
  | insert q s hq ih =>
    rw [sum_insert hq, ← add_zero (0 : X.circ.frag.Loc → Symp X.circ.Q F2),
      Frag.outFrame_add, map_add, map_add]
    exact Sp.add_mem (h q) ih

/-- **The hypothesis at level `0` for a circuit without measurements** (Gottesman `1310.2984v3`,
Section 6, lines 441–502): a `Z`-type input error flips no record, so its final error on the
outputs is the vector of a Pauli operator fixing the output state at any record
(`OutCirc.comap_outFrame_mem_stateStab`), and its image under `sec` lies in the sector of the
stabilizer of that state. -/
theorem sec_comap_outFrame_mem_stateStabSector [Fintype O] [DecidableEq O]
    (fr : (X.circ.Loc → F2) → Symp O F2) (sec : Symp O F2 →+ (O → F2))
    (hX : ∀ l, ¬ (X.circ.frag.op l).kind.IsMeas) (r : X.circ.Loc → F2)
    (v : Symp X.circ.Q F2) (hv : Symp.x v = 0) :
    sec (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈
      stateStabSector sec (outTrace X.out (X.outState fr r)) :=
  Submodule.subset_span ⟨_, X.comap_outFrame_mem_stateStab fr hv
    (Frag.flipIn_eq_zero_of_not_isMeas _ hX v 0) r, rfl⟩

end OutCirc

end FTQCLean.Tower
