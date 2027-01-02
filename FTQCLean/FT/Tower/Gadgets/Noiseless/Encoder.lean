/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.Factor

/-!
# The encoder of a register of blocks, and lifting a gadget identity

A register of blocks has the qubits `Q × B ⊕ Anc`: a block of qubits `B` for every logical qubit
`q : Q`, and ancillas `Anc`. Given for every logical qubit an *encoder* `ω q`, a matrix from one
qubit to its block, the *encoder of the register* (`Noiseless.enc`) maps a state of the logical
qubits to the state of the register with the block of `q` encoded by `ω q` and every ancilla in
`|0⟩`. Its entries are products of entries of the `ω q`.

A gadget acts on some blocks and some ancillas, the *local register* of the gadget: the qubits
`S` with local blocks `blkL p` for `p : P` and local ancillas `ancL a` for `a : A`
(`Noiseless.LocReg`). Its *local encoder* (`Noiseless.encLoc`) is built the same way. The main
statement, `Noiseless.LocReg.placeAlong_mul_enc`, lifts an identity of local matrices

  `K * encLoc ω_in = junkMat a χ (encLoc ω_out) * U`

(the gadget `K` maps the encoded input to the encoded output with the local register `a`
discarded in the state `χ`, and acts on the logical qubits as `U`) to the whole register: the
gadget placed on its local register maps the encoder of the register to the encoder with the
encoders of its blocks replaced, after `U` on its logical qubits, with `a` discarded in `χ`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of gadgets: a gadget
followed by the ideal decoder equals the ideal decoder followed by the ideal gate, stated here
with an encoder instead of a decoder); Gottesman, *Surviving as a Quantum Computer in a Classical
World*, Section 10.1.3.

## Main definitions

* `FTQCLean.Tower.Noiseless.enc`, `FTQCLean.Tower.Noiseless.encLoc`: encoders.
* `FTQCLean.Tower.Noiseless.LocReg`: a local register inside a register of blocks.

## Main statements

* `FTQCLean.Tower.Noiseless.LocReg.placeAlong_mul_enc`: lifting a gadget identity.
* `FTQCLean.Tower.Noiseless.commute_junkMat_placeAlong`: discarding a register commutes with
  operators acting elsewhere.
-/

open Finset Matrix

namespace FTQCLean.Tower.Noiseless

/-! ### Discarded registers -/

section Junk

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

omit [Fintype T] in
theorem junkMat_mul {X Z : Type} [Fintype X] (a : J ↪ T) (χ : (J → F2) → ℂ)
    (M : Matrix (T → F2) X ℂ) (N : Matrix X Z ℂ) :
    junkMat a χ M * N = junkMat a χ (M * N) := by
  ext y z
  simp only [junkMat, Matrix.mul_apply, mul_sum, mul_assoc]

theorem junkMat_eq_mul {X : Type} (a : J ↪ T) (χ : (J → F2) → ℂ)
    (M : Matrix (T → F2) X ℂ) :
    junkMat a χ M = junkMat a χ 1 * M := by
  rw [junkMat_mul, Matrix.one_mul]

omit [Fintype T] [DecidableEq J] in
theorem zeroOn_trans_comp {S : Type} [DecidableEq S] (a : J ↪ S) (e : S ↪ T)
    (y : T → F2) :
    Finset.piecewise (univ.map (a.trans e)) 0 y ∘ e = Finset.piecewise (univ.map a) 0 (y ∘ e) := by
  funext s
  simp only [Function.comp_apply, Finset.piecewise, mem_map, mem_univ, true_and,
    Function.Embedding.trans_apply, e.injective.eq_iff, Pi.zero_apply]

omit [Fintype T] [DecidableEq J] in
theorem zeroOn_eq_of_disjoint {S : Type} (a : J ↪ T) (e : S ↪ T)
    (h : ∀ j s, a j ≠ e s) (y : T → F2) (s : S) : Finset.piecewise (univ.map a) 0 y (e s) = y (e s)
      := by
  simp only [Finset.piecewise, mem_map, mem_univ, true_and]
  rw [ite_eq_right fun ⟨j, hj⟩ => h j s hj]

/-- **Discarding a register commutes with operators acting elsewhere.** -/
theorem commute_junkMat_placeAlong {S : Type} [Fintype S] (a : J ↪ T)
    (χ : (J → F2) → ℂ) (e : S ↪ T) (h : ∀ j s, a j ≠ e s) (K : Matrix (S → F2) (S → F2) ℂ) :
    Commute (junkMat a χ 1) (ManyBody.placeAlong (X := fun _ : T => F2) e K) := by
  classical
  let R : (T → F2) → (T → F2) → ℂ := fun y x =>
    χ (y ∘ a) * if ∀ v, (∀ u, e u ≠ v) → x v = Finset.piecewise (univ.map a) 0 y v then 1 else 0
  have hM : ∀ y x,
      junkMat a χ 1 y x = (1 : Matrix (S → F2) (S → F2) ℂ) (y ∘ e) (x ∘ e) * R y x := by
    intro y x
    simp only [junkMat, Matrix.one_apply, R]
    by_cases hx : Finset.piecewise (univ.map a) 0 y = x
    · subst hx
      have : y ∘ e = Finset.piecewise (univ.map a) 0 y ∘ e :=
        funext fun s => (zeroOn_eq_of_disjoint a e h y s).symm
      rw [ite_eq_left rfl, ite_eq_left this, ite_eq_left fun _ _ => rfl]
      ring
    · rw [ite_eq_right hx]
      by_cases hc : y ∘ e = x ∘ e
      · rw [ite_eq_left hc]
        have hne : ¬∀ v, (∀ u, e u ≠ v) → x v = Finset.piecewise (univ.map a) 0 y v := fun h' =>
          hx (funext fun v => by
            by_cases hv : ∃ u, e u = v
            · obtain ⟨u, rfl⟩ := hv
              rw [zeroOn_eq_of_disjoint a e h y u]
              exact congrFun hc u
            · push Not at hv
              exact (h' v hv).symm)
        rw [ite_eq_right hne]
        ring
      · rw [ite_eq_right hc]
        ring
  have hRy : ∀ y y' x, (∀ v, (∀ u, e u ≠ v) → y v = y' v) → R y' x = R y x := by
    intro y y' x hyy
    have ha : y' ∘ a = y ∘ a := funext fun j => (hyy (a j) fun u hu => h j u hu.symm).symm
    have hz : ∀ v, (∀ u, e u ≠ v) → Finset.piecewise (univ.map a) 0 y' v =
        Finset.piecewise (univ.map a) 0 y v :=
      fun v hv => by simp only [Finset.piecewise]; split_ifs <;> [rfl; exact (hyy v hv).symm]
    simp only [R, ha]
    congr 1
    exact if_congr (forall_congr' fun v => imp_congr_right fun hv => by rw [hz v hv]) rfl rfl
  have hRx : ∀ y x x', (∀ v, (∀ u, e u ≠ v) → x v = x' v) → R y x' = R y x := by
    intro y x x' hxx
    simp only [R]
    congr 1
    exact if_congr (forall_congr' fun v => imp_congr_right fun hv => by rw [hxx v hv]) rfl rfl
  ext y x
  rw [placeAlong_mul_apply_of_factor e K _ 1 (· ∘ e) R hM hRy,
    mul_placeAlong_apply_of_factor e K _ 1 (· ∘ e) R hM hRx, Matrix.one_mul, Matrix.mul_one]

end Junk

/-! ### Encoders -/

variable {Q B Anc : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc]

/-- The block of the logical qubit `q` in a configuration of the register. -/
def blk (y : Q × B ⊕ Anc → F2) (q : Q) : B → F2 := fun b => y (.inl (q, b))

/-- **The encoder of a register of blocks**: the block of `q` encoded by `ω q`, every ancilla in
`|0⟩`. -/
noncomputable def enc (ω : Q → Matrix (B → F2) F2 ℂ) : Matrix (Q × B ⊕ Anc → F2) (Q → F2) ℂ :=
  fun y x => (if ∀ a, y (.inr a) = 0 then 1 else 0) * ∏ q, ω q (blk y q) (x q)

variable {P S A : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype A]
  [DecidableEq A]

/-- **The encoder of a local register** with blocks `blkL p` and ancillas `ancL a`. -/
noncomputable def encLoc (blkL : P → B → S) (ancL : A → S) (ω : P → Matrix (B → F2) F2 ℂ) :
    Matrix (S → F2) (P → F2) ℂ :=
  fun z w => (if ∀ a, z (ancL a) = 0 then 1 else 0) * ∏ p, ω p (fun b => z (blkL p b)) (w p)

/-- A local register inside the register of blocks `Q × B ⊕ Anc`: its qubits `S` are its blocks
`blkL p`, placed at the blocks of the logical qubits `ι p`, and its ancillas `ancL a`, placed at
the ancillas `anc a`. -/
structure LocReg (Q B Anc P S A : Type) where
  /-- The local qubits in the register. -/
  e : S ↪ Q × B ⊕ Anc
  /-- The logical qubits of the local blocks. -/
  ι : P ↪ Q
  /-- The ancillas of the local ancillas. -/
  anc : A ↪ Anc
  /-- The local blocks. -/
  blkL : P → B → S
  /-- The local ancillas. -/
  ancL : A → S
  e_blkL : ∀ p b, e (blkL p b) = .inl (ι p, b)
  e_ancL : ∀ a, e (ancL a) = .inr (anc a)
  cover : ∀ s, (∃ p b, blkL p b = s) ∨ ∃ a, ancL a = s

namespace LocReg

variable (r : LocReg Q B Anc P S A)

/-- The factor of the encoder of the register off the local register. -/
noncomputable def rest (ω : Q → Matrix (B → F2) F2 ℂ) (y : Q × B ⊕ Anc → F2) (x : Q → F2) : ℂ :=
  (if ∀ a', ¬(∃ a, r.anc a = a') → y (.inr a') = 0 then 1 else 0) *
    ∏ q with ¬∃ p, r.ι p = q, ω q (blk y q) (x q)

omit [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc] [DecidableEq Anc]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] in
theorem not_inr_mem {a' : Anc} (h : ¬∃ a, r.anc a = a') (s : S) : r.e s ≠ .inr a' := by
  rcases r.cover s with ⟨p, b, rfl⟩ | ⟨a, rfl⟩
  · rw [r.e_blkL]
    exact Sum.inl_ne_inr
  · rw [r.e_ancL]
    exact fun h' => h ⟨a, Sum.inr_injective h'⟩

omit [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc] [DecidableEq Anc]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] in
theorem not_inl_mem {q : Q} (h : ¬∃ p, r.ι p = q) (b : B) (s : S) : r.e s ≠ .inl (q, b) := by
  rcases r.cover s with ⟨p, b', rfl⟩ | ⟨a, rfl⟩
  · rw [r.e_blkL]
    exact fun h' => h ⟨p, (Prod.ext_iff.1 (Sum.inl_injective h')).1⟩
  · rw [r.e_ancL]
    exact Sum.inr_ne_inl

omit [Fintype B] [DecidableEq B] [DecidableEq P] [Fintype S] [DecidableEq S] [DecidableEq A] in
/-- The encoder of the register factors through the local register. -/
theorem enc_apply (ω : Q → Matrix (B → F2) F2 ℂ) (y : Q × B ⊕ Anc → F2) (x : Q → F2) :
    enc ω y x = encLoc r.blkL r.ancL (fun p => ω (r.ι p)) (y ∘ r.e) (x ∘ r.ι) * r.rest ω y x := by
  have hanc : (∀ a', y (.inr a') = 0) ↔
      (∀ a, y (.inr (r.anc a)) = 0) ∧ ∀ a', ¬(∃ a, r.anc a = a') → y (.inr a') = 0 := by
    refine ⟨fun h => ⟨fun a => h _, fun a' _ => h a'⟩, fun h a' => ?_⟩
    by_cases ha : ∃ a, r.anc a = a'
    · obtain ⟨a, rfl⟩ := ha
      exact h.1 a
    · exact h.2 a' ha
  have hprod : ∏ q, ω q (blk y q) (x q) =
      (∏ p, ω (r.ι p) (blk y (r.ι p)) (x (r.ι p))) *
        ∏ q with ¬∃ p, r.ι p = q, ω q (blk y q) (x q) := by
    rw [← prod_filter_mul_prod_filter_not univ fun q => ∃ p, r.ι p = q]
    congr 1
    have : univ.filter (fun q => ∃ p, r.ι p = q) = univ.map r.ι := by
      ext q
      simp
    rw [this, prod_map]
  simp only [enc, encLoc, rest, Function.comp_apply, r.e_blkL, r.e_ancL]
  have hite : ∀ (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂],
      (if P₁ ∧ P₂ then (1 : ℂ) else 0) = (if P₁ then 1 else 0) * (if P₂ then 1 else 0) :=
    fun P₁ P₂ _ _ => by split_ifs <;> simp_all
  rw [if_congr hanc rfl rfl, hite, hprod, mul_mul_mul_comm]
  rfl

omit [Fintype B] [DecidableEq B] [DecidableEq P] [Fintype S] [DecidableEq S] [DecidableEq A] in
theorem rest_congr_y (ω : Q → Matrix (B → F2) F2 ℂ) (y y' : Q × B ⊕ Anc → F2) (x : Q → F2)
    (h : ∀ v, (∀ u, r.e u ≠ v) → y v = y' v) : r.rest ω y' x = r.rest ω y x := by
  simp only [rest]
  congr 1
  · refine if_congr (forall_congr' fun a' => imp_congr_right fun ha => ?_) rfl rfl
    rw [h _ fun s => r.not_inr_mem ha s]
  · refine prod_congr rfl fun q hq => ?_
    have hq' : ¬∃ p, r.ι p = q := (mem_filter.1 hq).2
    have : blk y' q = blk y q := funext fun b => (h _ fun s => r.not_inl_mem hq' b s).symm
    rw [this]

omit [Fintype B] [DecidableEq B] [DecidableEq P] [Fintype S] [DecidableEq S] [DecidableEq A] in
theorem rest_congr_x (ω : Q → Matrix (B → F2) F2 ℂ) (y : Q × B ⊕ Anc → F2) (x x' : Q → F2)
    (h : ∀ v, (∀ u, r.ι u ≠ v) → x v = x' v) : r.rest ω y x' = r.rest ω y x := by
  simp only [rest]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  have hq' : ¬∃ p, r.ι p = q := (mem_filter.1 hq).2
  rw [h q fun p hp => hq' ⟨p, hp⟩]

omit [Fintype B] [DecidableEq B] [DecidableEq P] [Fintype S] [DecidableEq S] [DecidableEq A] in
theorem rest_extend (ω : Q → Matrix (B → F2) F2 ℂ) (ω' : P → Matrix (B → F2) F2 ℂ) :
    r.rest (Function.extend r.ι ω' ω) = r.rest ω := by
  funext y x
  simp only [rest]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  rw [Function.extend_apply' _ _ _ (mem_filter.1 hq).2]

omit [DecidableEq A] in
/-- **Lifting a gadget identity to the register.** If the local matrix `K` maps the local encoder
with the encoders `ω (ι p)` to the local encoder with the encoders `ω' p`, with the local qubits
`a` discarded in `χ`, followed by `U` on the logical qubits, then `K` placed on the local
register maps the encoder of the register to the encoder with the encoders of the blocks of the
`ι p` replaced by `ω' p`, after `U` placed on the `ι p`, with the qubits `a` discarded in `χ`. -/
theorem placeAlong_mul_enc {J : Type} [Fintype J] [DecidableEq J] (ω : Q → Matrix (B → F2) F2 ℂ)
    (ω' : P → Matrix (B → F2) F2 ℂ) (K : Matrix (S → F2) (S → F2) ℂ) (a : J ↪ S)
    (χ : (J → F2) → ℂ) (U : Matrix (P → F2) (P → F2) ℂ)
    (hK : K * encLoc r.blkL r.ancL (fun p => ω (r.ι p)) =
      junkMat a χ (encLoc r.blkL r.ancL ω') * U) :
    ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K * enc ω =
      junkMat (a.trans r.e) χ (enc (Function.extend r.ι ω' ω) *
        ManyBody.placeAlong (X := fun _ : Q => F2) r.ι U) := by
  ext y x
  rw [placeAlong_mul_apply_of_factor r.e K (enc ω) _ (· ∘ r.ι) (r.rest ω) (r.enc_apply ω)
    fun y y' x h => r.rest_congr_y ω y y' x h, hK, junkMat_mul]
  have hω' : (fun p => Function.extend r.ι ω' ω (r.ι p)) = ω' :=
    funext fun p => r.ι.injective.extend_apply _ _ _
  have hfac : ∀ y x, enc (Function.extend r.ι ω' ω) y x =
      encLoc r.blkL r.ancL ω' (y ∘ r.e) (x ∘ r.ι) * r.rest ω y x := by
    intro y x
    rw [r.enc_apply, hω', rest_extend]
  simp only [junkMat]
  rw [mul_placeAlong_apply_of_factor r.ι U _ _ (· ∘ r.e) (r.rest ω) hfac
    fun y x x' h => r.rest_congr_x ω y x x' h, zeroOn_trans_comp,
    r.rest_congr_y ω y (Finset.piecewise (univ.map (a.trans r.e)) 0 y) x fun v hv => ?_]
  · simp only [Function.comp_def, Function.Embedding.trans_apply, mul_assoc]
  · simp only [Finset.piecewise, mem_map, mem_univ, true_and, Function.Embedding.trans_apply]
    rw [ite_eq_right fun ⟨j, hj⟩ => hv (a j) hj]

end LocReg

end FTQCLean.Tower.Noiseless
