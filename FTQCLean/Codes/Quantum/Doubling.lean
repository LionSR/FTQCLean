/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalCliffordLength
import FTQCLean.FT.Transversal

/-!
# The doubling map for codes with transversal `T`

Jain and Albert (arXiv:2408.12752, Section II, Theorem II.1) double a self-dual doubly-even code
`[[n_sd, 1, d_sd]]` of odd length and a triply-even code `[[n_te, 1, d_te]]` with transversal
logical `X` into a triply-even code `[[2 n_sd + n_te, 1, min(d_sd, d_te + 2)]]`.

This file proves that theorem in the following form. A *self-dual input* (`IsSD C d`) is a
binary code `C` of odd length whose words have weight divisible by `4`, with
`C^⊥ = C ⊕ ⟨1⟩` and every word of `1 + C` of weight at least `d`. A *triply-even input*
(`IsTE S d`) is a binary code `S` whose words have weight divisible by `8`, with `1 ∉ S`, such that
the CSS code with `X`-checks `S` and `Z`-checks `(S ⊕ ⟨1⟩)^⊥` (`toCSS S`) has `X`- and `Z`-distance
at least `d`. The doubled code `double C S` on `α ⊕ (α ⊕ β)` has `X`-checks
`(c | c | 0)`, `(0 | 0 | s)` and `(0 | 1 | 1)` for `c ∈ C`, `s ∈ S`.

* `isTE_double`: if `IsSD C d_sd`, `IsTE S d_te` and `8 ∣ n_sd + n_te`, then
  `IsTE (double C S) d` for every `d ≤ min(d_sd, d_te + 2)`.
* `transversalT_mulVec_cosetState`: for a triply-even input, `T^{⊗n}` multiplies the coset state
  `|u + S⟩` by `e^{-i n π / 8} e^{i |u| π / 4}`, and `|u| ≡ n (mod 8)` on the logical coset, so
  `T^{⊗n}` preserves the code space and acts as logical `T^n` (`map_codeSpace_transversalT`).
-/

open Finset Matrix

namespace Doubling

open TransversalCliffordLength (mem_sup_one_iff)

section Basic

variable {ι : Type*} [Fintype ι]

theorem hammingNorm_sumElim {α β : Type*} [Fintype α] [Fintype β] (f : α → F2) (g : β → F2) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem hammingNorm_add_mod_two (x y : ι → F2) :
    hammingNorm (x + y) % 2 = (hammingNorm x + hammingNorm y) % 2 := by
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [← sum_zmod_two_eq_hammingNorm, ← sum_zmod_two_eq_hammingNorm,
    ← sum_zmod_two_eq_hammingNorm, ← Finset.sum_add_distrib]
  rfl

theorem one_dotProduct (x : ι → F2) : (1 : ι → F2) ⬝ᵥ x = (hammingNorm x : F2) := by
  rw [← sum_zmod_two_eq_hammingNorm, dotProduct]
  simp

theorem one_dotProduct_eq_zero_iff (x : ι → F2) :
    (1 : ι → F2) ⬝ᵥ x = 0 ↔ hammingNorm x % 2 = 0 := by
  rw [one_dotProduct, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']

theorem hammingNorm_one_add (x : ι → F2) :
    hammingNorm (1 + x) + hammingNorm x = Fintype.card ι :=
  hammingNorm_one_add_add_hammingNorm x

/-- The dual of `S ⊕ ⟨1⟩`: the even-weight vectors of `S^⊥`. -/
theorem mem_dual_sup_one_iff {S : LinearCode F2 ι} {z : ι → F2} :
    z ∈ (S ⊔ Submodule.span F2 {(1 : ι → F2)}).dual ↔
      z ∈ S.dual ∧ hammingNorm z % 2 = 0 := by
  rw [← one_dotProduct_eq_zero_iff, LinearCode.mem_dual, LinearCode.mem_dual]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),
      h 1 (Submodule.mem_sup_right (Submodule.subset_span rfl))⟩
  · rintro ⟨h, h1⟩ x hx
    rcases mem_sup_one_iff.1 hx with hx | hx
    · exact h x hx
    · have hx' : x = (1 + x) + 1 := by
        rw [add_comm (1 : ι → F2) x, add_assoc, F2.vec_add_self, add_zero]
      rw [hx', add_dotProduct, h _ hx, h1, add_zero]

end Basic

/-! ### Inputs -/

/-- A self-dual input of distance `d`: a binary code `C` whose words have weight divisible by
`4`, with `1 ∉ C`, `C^⊥ = C ⊕ ⟨1⟩`, and every word of `1 + C` of weight at least `d`. These are the
`X`-checks of a self-dual doubly-even CSS code with one logical qubit and distance at least `d`
(`isSD_of_css`). -/
structure IsSD {α : Type*} [Fintype α] (C : LinearCode F2 α) (d : ℕ) : Prop where
  four_dvd : ∀ c ∈ C, 4 ∣ hammingNorm c
  one_notMem : (1 : α → F2) ∉ C
  dual_eq : C.dual = C ⊔ Submodule.span F2 {(1 : α → F2)}
  dist : ∀ v : α → F2, 1 + v ∈ C → d ≤ hammingNorm v

/-- A triply-even input of distance `d`: a binary code `S` whose words have weight divisible by
`8`, with `1 ∉ S`, such that every word of `1 + S` and every odd-weight word of `S^⊥` has weight at
least `d`. These are the `X`- and `Z`-distance conditions of `toCSS S` (`xDistGE_toCSS`,
`zDistGE_toCSS`). -/
structure IsTE {β : Type*} [Fintype β] (S : LinearCode F2 β) (d : ℕ) : Prop where
  eight_dvd : ∀ s ∈ S, 8 ∣ hammingNorm s
  one_notMem : (1 : β → F2) ∉ S
  xdist : ∀ v : β → F2, 1 + v ∈ S → d ≤ hammingNorm v
  zdist : ∀ z ∈ S.dual, hammingNorm z % 2 = 1 → d ≤ hammingNorm z

/-- The CSS code of a triply-even input: `X`-checks `S`, `Z`-checks `(S ⊕ ⟨1⟩)^⊥`, logical `X`
the all-ones vector. -/
def toCSS {β : Type*} [Fintype β] (S : LinearCode F2 β) : CSSCode β where
  C_X := S
  C_Z := (S ⊔ Submodule.span F2 {(1 : β → F2)}).dual
  orth := by
    rw [LinearCode.dual_dual]
    exact le_sup_left

/-! ### The doubled code -/

section Double

variable {α β : Type*}

/-- The first block. -/
def pA (v : α ⊕ (α ⊕ β) → F2) : α → F2 := fun a => v (Sum.inl a)
/-- The second block. -/
def pB (v : α ⊕ (α ⊕ β) → F2) : α → F2 := fun a => v (Sum.inr (Sum.inl a))
/-- The third block. -/
def pC (v : α ⊕ (α ⊕ β) → F2) : β → F2 := fun b => v (Sum.inr (Sum.inr b))

theorem hammingNorm_split [Fintype α] [Fintype β] (v : α ⊕ (α ⊕ β) → F2) :
    hammingNorm v = hammingNorm (pA v) + hammingNorm (pB v) + hammingNorm (pC v) := by
  have hv : v = Sum.elim (pA v) (Sum.elim (pB v) (pC v)) := by
    funext i
    rcases i with a | a | b <;> rfl
  conv_lhs => rw [hv]
  rw [hammingNorm_sumElim, hammingNorm_sumElim, add_assoc]

theorem dotProduct_split [Fintype α] [Fintype β] (v z : α ⊕ (α ⊕ β) → F2) :
    v ⬝ᵥ z = pA v ⬝ᵥ pA z + pB v ⬝ᵥ pB z + pC v ⬝ᵥ pC z := by
  simp only [dotProduct, Fintype.sum_sum_type, pA, pB, pC, add_assoc]

/-- **The doubled code** (Jain–Albert, arXiv:2408.12752, eq. (26)): the vectors `(a | b | c)` with
`a ∈ C`, `b = a + e 1` and `c + e 1 ∈ S` for some `e ∈ F₂`; it is spanned by `(c | c | 0)`,
`(0 | 0 | s)` and `(0 | 1 | 1)`. -/
def double (C : LinearCode F2 α) (S : LinearCode F2 β) : LinearCode F2 (α ⊕ (α ⊕ β)) where
  carrier := {v | pA v ∈ C ∧ ∃ e : F2, pB v = pA v + e • 1 ∧ pC v + e • 1 ∈ S}
  add_mem' := by
    rintro v w ⟨hv, e, hvB, hvC⟩ ⟨hw, f, hwB, hwC⟩
    refine ⟨C.add_mem hv hw, e + f, ?_, ?_⟩
    · change pB v + pB w = (pA v + pA w) + (e + f) • 1
      rw [hvB, hwB, add_smul]
      abel
    · have h : pC (v + w) + (e + f) • 1 = (pC v + e • 1) + (pC w + f • 1) := by
        change pC v + pC w + (e + f) • 1 = _
        rw [add_smul]
        abel
      rw [h]
      exact S.add_mem hvC hwC
  zero_mem' := by
    refine ⟨C.zero_mem, 0, ?_, ?_⟩
    · rw [zero_smul, add_zero]
      rfl
    · rw [zero_smul, add_zero]
      exact S.zero_mem
  smul_mem' := by
    rintro c v ⟨hv, e, hvB, hvC⟩
    refine ⟨C.smul_mem c hv, c * e, ?_, ?_⟩
    · change c • pB v = c • pA v + (c * e) • 1
      rw [hvB, smul_add, mul_smul]
    · have h : pC (c • v) + (c * e) • 1 = c • (pC v + e • 1) := by
        change c • pC v + (c * e) • 1 = _
        rw [smul_add, mul_smul]
      rw [h]
      exact S.smul_mem c hvC

theorem mem_double {C : LinearCode F2 α} {S : LinearCode F2 β} {v : α ⊕ (α ⊕ β) → F2} :
    v ∈ double C S ↔ pA v ∈ C ∧ ∃ e : F2, pB v = pA v + e • 1 ∧ pC v + e • 1 ∈ S :=
  Iff.rfl

theorem pA_one : pA (1 : α ⊕ (α ⊕ β) → F2) = 1 := rfl
theorem pB_one : pB (1 : α ⊕ (α ⊕ β) → F2) = 1 := rfl
theorem pC_one : pC (1 : α ⊕ (α ⊕ β) → F2) = 1 := rfl
theorem pA_add (v w : α ⊕ (α ⊕ β) → F2) : pA (v + w) = pA v + pA w := rfl
theorem pB_add (v w : α ⊕ (α ⊕ β) → F2) : pB (v + w) = pB v + pB w := rfl
theorem pC_add (v w : α ⊕ (α ⊕ β) → F2) : pC (v + w) = pC v + pC w := rfl

theorem add_one_eq {ι' : Type*} (x y : ι' → F2) (h : 1 + x = (1 + y) + (1 : F2) • 1) :
    x = 1 + y := by
  rw [one_smul] at h
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.one_apply] at this ⊢
  generalize x i = p at this ⊢
  generalize y i = q at this ⊢
  revert p q
  decide

/-- **The doubling theorem** (Jain–Albert, arXiv:2408.12752, Theorem II.1, distance and
triply-even parts): doubling a self-dual input of distance `d_sd` and a triply-even input of
distance `d_te` with `8 ∣ n_sd + n_te` gives a triply-even input of distance
`min(d_sd, d_te + 2)`. -/
theorem isTE_double [Fintype α] [Fintype β] {C : LinearCode F2 α} {S : LinearCode F2 β}
    {ds dt d : ℕ} (hC : IsSD C ds) (hS : IsTE S dt)
    (hcard : 8 ∣ Fintype.card α + Fintype.card β) (hd1 : d ≤ ds) (hd2 : d ≤ dt + 2) :
    IsTE (double C S) d where
  eight_dvd := by
    rintro v ⟨hA, e, hB, hCm⟩
    rw [hammingNorm_split]
    have h4 := hC.four_dvd _ hA
    rcases F2.eq_zero_or_eq_one e with rfl | rfl
    · rw [zero_smul, add_zero] at hB hCm
      rw [hB]
      have := hS.eight_dvd _ hCm
      omega
    · rw [one_smul] at hB hCm
      rw [add_comm (pC v)] at hCm
      have h8 := hS.eight_dvd _ hCm
      have h1 := hammingNorm_one_add (pA v)
      have h2 := hammingNorm_one_add (pC v)
      rw [hB, add_comm (pA v)]
      omega
  one_notMem h := hC.one_notMem h.1
  xdist := by
    rintro v ⟨hA, e, hB, hCm⟩
    rw [pA_add, pA_one] at hA
    have hdA := hC.dist _ hA
    have hall : ds ≤ Fintype.card α := by
      have h1 := hC.dist 1 (by rw [F2.vec_add_self]; exact C.zero_mem)
      have h0 := hammingNorm_one_add (0 : α → F2)
      rw [add_zero, hammingNorm_zero, add_zero] at h0
      omega
    rw [hammingNorm_split]
    rcases F2.eq_zero_or_eq_one e with rfl | rfl
    · omega
    · rw [pB_add, pA_add, pB_one, pA_one] at hB
      have hB' := add_one_eq _ _ hB
      have h1 := hammingNorm_one_add (pA v)
      rw [hB']
      omega
  zdist := by
    intro z hz hodd
    rw [LinearCode.mem_dual] at hz
    have hw : pA z + pB z ∈ C.dual := by
      rw [LinearCode.mem_dual]
      intro c hc
      have hmem : (Sum.elim c (Sum.elim c 0) : α ⊕ (α ⊕ β) → F2) ∈ double C S :=
        ⟨hc, 0, by rw [zero_smul, add_zero]; rfl, by rw [zero_smul, add_zero]; exact S.zero_mem⟩
      have h := hz _ hmem
      rw [dotProduct_split] at h
      change c ⬝ᵥ pA z + c ⬝ᵥ pB z + (0 : β → F2) ⬝ᵥ pC z = 0 at h
      rwa [zero_dotProduct, add_zero, ← dotProduct_add] at h
    have hzC : pC z ∈ S.dual := by
      rw [LinearCode.mem_dual]
      intro s hs
      have hmem : (Sum.elim 0 (Sum.elim 0 s) : α ⊕ (α ⊕ β) → F2) ∈ double C S :=
        ⟨C.zero_mem, 0, by rw [zero_smul, add_zero]; rfl, by rw [zero_smul, add_zero]; exact hs⟩
      have h := hz _ hmem
      rw [dotProduct_split] at h
      change (0 : α → F2) ⬝ᵥ pA z + (0 : α → F2) ⬝ᵥ pB z + s ⬝ᵥ pC z = 0 at h
      rwa [zero_dotProduct, zero_dotProduct, zero_add, zero_add] at h
    have hBC : (hammingNorm (pB z) + hammingNorm (pC z)) % 2 = 0 := by
      have hmem : (Sum.elim 0 (Sum.elim 1 1) : α ⊕ (α ⊕ β) → F2) ∈ double C S := by
        refine ⟨C.zero_mem, 1, by funext a; simp [pA, pB], ?_⟩
        rw [one_smul]
        change (1 : β → F2) + 1 ∈ S
        rw [F2.vec_add_self]
        exact S.zero_mem
      have h := hz _ hmem
      rw [dotProduct_split] at h
      change (0 : α → F2) ⬝ᵥ pA z + (1 : α → F2) ⬝ᵥ pB z + (1 : β → F2) ⬝ᵥ pC z = 0 at h
      rw [zero_dotProduct, zero_add, one_dotProduct, one_dotProduct, ← Nat.cast_add,
        ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff'] at h
      omega
    rw [hammingNorm_split] at hodd ⊢
    have hpar := hammingNorm_add_mod_two (pA z) (pB z)
    have htri := hammingNorm_add_le (pA z) (pB z)
    rw [hC.dual_eq] at hw
    rcases mem_sup_one_iff.1 hw with hw | hw
    · have h4 := hC.four_dvd _ hw
      have hCodd : hammingNorm (pC z) % 2 = 1 := by omega
      have := hS.zdist _ hzC hCodd
      omega
    · have := hC.dist _ hw
      omega

end Double

/-! ### The base case and self-dual inputs -/

/-- The trivial code `[[1, 1, 1]]`: no checks on one qubit. -/
theorem isTE_bot : IsTE (⊥ : LinearCode F2 Unit) 1 where
  eight_dvd s hs := by
    rw [Submodule.mem_bot] at hs
    subst hs
    simp
  one_notMem h := by
    rw [Submodule.mem_bot] at h
    exact one_ne_zero (congrFun h ())
  xdist v hv := by
    rw [Submodule.mem_bot] at hv
    have hne : v ≠ 0 := by
      rintro rfl
      rw [add_zero] at hv
      exact one_ne_zero (congrFun hv ())
    exact Nat.one_le_iff_ne_zero.2 fun h => hne (hammingNorm_eq_zero.1 h)
  zdist _ _ h := by omega

/-- The `X`-checks of a self-dual doubly-even CSS code with one logical qubit and `X`-distance at
least `d` form a self-dual input of distance `d`. -/
theorem isSD_of_css {α : Type*} [Fintype α] (Q : CSSCode α)
    (hSD : Q.IsSelfDual) (hDE : Q.IsDoublyEven) (hk : Q.toStabCode.numLogical = 1) {d : ℕ}
    (hd : Q.XDistGE d) : IsSD Q.C_X d := by
  set C := Q.C_X with hCdef
  have hZ : Q.C_Z = C := hSD.symm
  have hadd := Q.numLogical_toStabCode_add
  rw [hk, hZ] at hadd
  change 1 + Module.finrank F2 C + Module.finrank F2 C = _ at hadd
  have hw1 : hammingNorm (1 : α → F2) = Fintype.card α := by
    have h0 := hammingNorm_one_add (0 : α → F2)
    rwa [add_zero, hammingNorm_zero, add_zero] at h0
  have h1mem : (1 : α → F2) ∈ C.dual := by
    rw [LinearCode.mem_dual]
    intro x hx
    rw [dotProduct_comm, one_dotProduct_eq_zero_iff]
    obtain ⟨t, ht⟩ := hDE x hx
    omega
  have h1not : (1 : α → F2) ∉ C := by
    intro h
    have := hDE _ h
    rw [hw1] at this
    omega
  have hdual : C.dual = C ⊔ Submodule.span F2 {(1 : α → F2)} := by
    have h1ne : (1 : α → F2) ≠ 0 := fun h0 => h1not (h0 ▸ C.zero_mem)
    have hle : C ⊔ Submodule.span F2 {(1 : α → F2)} ≤ C.dual :=
      sup_le (by have := Q.orth; rwa [hZ] at this)
        ((Submodule.span_singleton_le_iff_mem _ _).2 h1mem)
    have hinf : C ⊓ Submodule.span F2 {(1 : α → F2)} = ⊥ := by
      refine eq_bot_iff.2 fun v hv => ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv
        exact absurd hv.1 h1not
    have hdd := LinearCode.finrank_dual_add_finrank C
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span F2 {(1 : α → F2)})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
    have hfr : Module.finrank F2 ↥(C ⊔ Submodule.span F2 {(1 : α → F2)}) =
        Module.finrank F2 C.dual := by
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
  refine ⟨hDE, h1not, hdual, fun v hv => ?_⟩
  have hmem : v ∈ Q.C_Z.dual := by
    rw [hZ, hdual]
    have hv' : v = (1 + v) + 1 := by
      rw [add_comm (1 : α → F2) v, add_assoc, F2.vec_add_self, add_zero]
    rw [hv']
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have hnot : v ∉ Q.C_X := by
    intro h
    apply h1not
    have : (1 : α → F2) = (1 + v) + v := by rw [add_assoc, F2.vec_add_self, add_zero]
    rw [this]
    exact C.add_mem hv h
  by_contra hlt
  exact hnot (hd _ hmem (not_le.1 hlt))

/-! ### The CSS code of a triply-even input -/

section ToCSS

variable {β : Type*} [Fintype β] {S : LinearCode F2 β}

theorem mem_dual_C_Z_toCSS {u : β → F2} :
    u ∈ (toCSS S).C_Z.dual ↔ u ∈ S ⊔ Submodule.span F2 {(1 : β → F2)} := by
  change u ∈ (S ⊔ _).dual.dual ↔ _
  rw [LinearCode.dual_dual]

theorem xDistGE_toCSS {d : ℕ} (h : IsTE S d) : (toCSS S).XDistGE d := by
  intro x hx hlt
  rcases mem_sup_one_iff.1 (mem_dual_C_Z_toCSS.1 hx) with hx | hx
  · exact hx
  · exact absurd (h.xdist x hx) (not_le.2 hlt)

theorem zDistGE_toCSS {d : ℕ} (h : IsTE S d) : (toCSS S).ZDistGE d := by
  intro z hz hlt
  change z ∈ (S ⊔ _).dual
  rw [mem_dual_sup_one_iff]
  refine ⟨hz, ?_⟩
  by_contra hne
  exact absurd (h.zdist z hz (by omega)) (not_le.2 hlt)

theorem numLogical_toCSS (h1 : (1 : β → F2) ∉ S) : (toCSS S).toStabCode.numLogical = 1 := by
  have hadd := (toCSS S).numLogical_toStabCode_add
  have hdd := LinearCode.finrank_dual_add_finrank (S ⊔ Submodule.span F2 {(1 : β → F2)})
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F2 {(1 : β → F2)})
  have hinf : S ⊓ Submodule.span F2 {(1 : β → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 h1
  have h1ne : (1 : β → F2) ≠ 0 := fun h0 => h1 (h0 ▸ S.zero_mem)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
  change _ + Module.finrank F2 S +
    Module.finrank F2 (S ⊔ Submodule.span F2 {(1 : β → F2)}).dual = _ at hadd
  omega


/-- An odd-weight word of `S^⊥` bounds the `Z`-distance of `toCSS S`. -/
theorem zDistance_toCSS_le {z : β → F2} (hz : z ∈ S.dual) (hodd : hammingNorm z % 2 = 1) :
    (toCSS S).zDistance ≤ hammingNorm z := by
  have hnot : z ∉ (toCSS S).C_Z := by
    intro h
    change z ∈ (S ⊔ _).dual at h
    rw [mem_dual_sup_one_iff] at h
    omega
  exact iInf_le (fun x : {x : β → F2 // x ∈ (toCSS S).C_X.dual ∧ x ∉ (toCSS S).C_Z} =>
    (hammingNorm x.val : ℕ∞)) ⟨z, hz, hnot⟩

/-- A word of `C^⊥` on the first block is orthogonal to the doubled code. -/
theorem sumElim_mem_dual_double {α : Type*} [Fintype α] {C : LinearCode F2 α} {w : α → F2}
    (hw : w ∈ C.dual) : (Sum.elim w 0 : α ⊕ (α ⊕ β) → F2) ∈ (double C S).dual := by
  rw [LinearCode.mem_dual]
  intro v hv
  rw [dotProduct_split]
  change pA v ⬝ᵥ w + pB v ⬝ᵥ (0 : α → F2) + pC v ⬝ᵥ (0 : β → F2) = 0
  rw [dotProduct_zero, dotProduct_zero, add_zero, add_zero]
  exact LinearCode.mem_dual.1 hw _ hv.1

/-- On the code `S ⊕ ⟨1⟩`, the Hamming weight mod `8` is constant on cosets of `S`. -/
theorem hammingNorm_add_mod_eight (h8 : ∀ s ∈ S, 8 ∣ hammingNorm s) {u s : β → F2}
    (hu : u ∈ S ⊔ Submodule.span F2 {(1 : β → F2)}) (hs : s ∈ S) :
    hammingNorm (u + s) % 8 = hammingNorm u % 8 := by
  rcases mem_sup_one_iff.1 hu with hu | hu
  · have := h8 _ (S.add_mem hu hs)
    have := h8 _ hu
    omega
  · have h1 := h8 _ (S.add_mem hu hs)
    have h2 := h8 _ hu
    have e1 := hammingNorm_one_add (u + s)
    have e2 := hammingNorm_one_add u
    rw [← add_assoc] at e1
    omega

/-- Every logical `X` representative has weight `n (mod 8)`. -/
theorem hammingNorm_mod_eight_of_one_add (h8 : ∀ s ∈ S, 8 ∣ hammingNorm s) {u : β → F2}
    (hu : 1 + u ∈ S) : hammingNorm u % 8 = Fintype.card β % 8 := by
  have := h8 _ hu
  have := hammingNorm_one_add u
  omega

theorem exp_pi_div_four_eq {m n : ℕ} (h : m % 8 = n % 8) :
    Complex.exp ((m : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp ((n : ℂ) * (Real.pi / 4) * Complex.I) := by
  wlog hmn : n ≤ m generalizing m n
  · exact (this h.symm (by omega)).symm
  obtain ⟨k, rfl⟩ : ∃ k, m = n + 8 * k := ⟨(m - n) / 8, by omega⟩
  rw [show ((n + 8 * k : ℕ) : ℂ) * (Real.pi / 4) * Complex.I =
      (n : ℂ) * (Real.pi / 4) * Complex.I + k * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem one_mem_dual_C_Z : (1 : β → F2) ∈ (toCSS S).C_Z.dual :=
  mem_dual_C_Z_toCSS.2 (Submodule.mem_sup_right (Submodule.subset_span rfl))

variable [DecidableEq β]

/-- **Transversal `T` on coset states**: `T^{⊗n} |u + S⟩ = e^{-i n π / 8} e^{i |u| π / 4} |u + S⟩`
for every `u ∈ S ⊕ ⟨1⟩`. -/
theorem transversalT_mulVec_cosetState (h8 : ∀ s ∈ S, 8 ∣ hammingNorm s) {u : β → F2}
    (hu : u ∈ (toCSS S).C_Z.dual) :
    Clifford.transversalT β *ᵥ (toCSS S).cosetState u =
      (Complex.exp (-(Fintype.card β : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp ((hammingNorm u : ℂ) * (Real.pi / 4) * Complex.I)) •
        (toCSS S).cosetState u := by
  have hu' := mem_dual_C_Z_toCSS.1 hu
  rw [Clifford.transversalT_eq_diagonal]
  funext t
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  simp only [CSSCode.cosetState]
  split_ifs with ht
  · have hmod := hammingNorm_add_mod_eight h8 hu' ht
    rw [show u + (t - u) = t by abel] at hmod
    rw [exp_pi_div_four_eq hmod]
  · simp

/-- **Transversal `T` preserves the code space.** -/
theorem map_codeSpace_transversalT (h8 : ∀ s ∈ S, 8 ∣ hammingNorm s) {ψ : (β → F2) → ℂ}
    (hψ : ψ ∈ (toCSS S).toStabCode.codeSpace) :
    Clifford.transversalT β *ᵥ ψ ∈ (toCSS S).toStabCode.codeSpace := by
  rw [← CSSCode.span_cosetState_eq_codeSpace] at hψ ⊢
  have hle : Submodule.span ℂ ((toCSS S).cosetState '' ((toCSS S).C_Z.dual : Set (β → F2))) ≤
      (Submodule.span ℂ ((toCSS S).cosetState '' ((toCSS S).C_Z.dual : Set (β → F2)))).comap
        (Matrix.mulVecLin (Clifford.transversalT β)) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply,
      transversalT_mulVec_cosetState h8 hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  exact hle hψ

/-- **Transversal `T` acts as logical `T`** when `n ≡ 1 (mod 8)`: up to the global phase
`e^{-i n π / 8}` it fixes `|0_L⟩ = |S⟩` and multiplies `|1_L⟩ = |1 + S⟩` by `e^{i π / 4}`. -/
theorem transversalT_logical (h8 : ∀ s ∈ S, 8 ∣ hammingNorm s) (hn : Fintype.card β % 8 = 1) :
    Clifford.transversalT β *ᵥ (toCSS S).cosetState 0 =
        Complex.exp (-(Fintype.card β : ℂ) * (Real.pi / 8) * Complex.I) •
          (toCSS S).cosetState 0 ∧
      Clifford.transversalT β *ᵥ (toCSS S).cosetState 1 =
        (Complex.exp (-(Fintype.card β : ℂ) * (Real.pi / 8) * Complex.I) *
          Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)) • (toCSS S).cosetState 1 := by
  refine ⟨?_, ?_⟩
  · rw [transversalT_mulVec_cosetState h8 (Submodule.zero_mem _), hammingNorm_zero,
      Nat.cast_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one]
  · rw [transversalT_mulVec_cosetState h8 one_mem_dual_C_Z]
    have hw : hammingNorm (1 : β → F2) % 8 = (1 : ℕ) % 8 := by
      have h0 := hammingNorm_one_add (0 : β → F2)
      rw [add_zero, hammingNorm_zero, add_zero] at h0
      omega
    rw [exp_pi_div_four_eq hw, Nat.cast_one, one_mul]

end ToCSS

end Doubling
