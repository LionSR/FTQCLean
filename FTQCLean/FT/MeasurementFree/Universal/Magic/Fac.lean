/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Code
/-!
# The magic state factory corrects one wrong magic state (Sections 13.5, 15.3.1)

Gottesman, Section 13.5 with Section 15.3.1 (pp. 288–291): the factory
`MFGad.facL` of `FTQCLean.FT.MeasurementFree.Universal.Magic.Code` prepares the magic state `T|+⟩`
on its output qubit from fifteen magic states, without measurement. This file states its
correctness for products of Kraus operators: with ideal locations, and also when one of the
fifteen preparations of magic states is replaced by an arbitrary operator on its qubit, every
product of one operator per location is the preparation of `T|+⟩` on the output qubit times
an operator on the other wires of the factory.

The reason: a wrong magic state makes its injection apply `T` or `Z T`
(`MFGad.listProds_tInjL_fault`): a phase error on one qubit of the code after the transversal
`T`. The decoder moves it to the four stabilizer qubits, where it is the column of that qubit,
never zero, and to a `Z` on the logical qubit, undone by the `Z` controlled by the syndrome
bits.

## Main statements

* `MFGad.listProds_facL`: the statement above.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

local notation "ω" => Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

section Generic

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **Products along a concatenation of lists**: a product of one operator per location of
`L₁ ++ L₂` is a product for `L₂` times a product for `L₁`, with the faulty positions read
off in each part. -/
theorem mem_listProds_append {L₁ L₂ : List (WLoc W)} {F F₁ F₂ : Finset ℕ}
    (h₁ : ∀ l < L₁.length, (l ∈ F ↔ l ∈ F₁))
    (h₂ : ∀ l < L₂.length, (L₁.length + l ∈ F ↔ l ∈ F₂))
    {P : Matrix (W → F2) (W → F2) ℂ} (hP : P ∈ listProds (L₁ ++ L₂) F) :
    ∃ P₁ ∈ listProds L₁ F₁, ∃ P₂ ∈ listProds L₂ F₂, P = P₂ * P₁ := by
  obtain ⟨Y, hY, rfl⟩ := hP
  rw [List.length_append] at hY ⊢
  refine ⟨prodUpTo Y L₁.length, ⟨Y, fun l hl => ?_, rfl⟩,
    prodUpTo (fun t => Y (L₁.length + t)) L₂.length, ⟨_, fun l hl => ?_, rfl⟩,
    prodUpTo_add _ _ _⟩
  · have h : Y l ∈ locSet ((L₁ ++ L₂).getD l (WLoc.idle ∅)) (l ∈ F) := hY l (by omega)
    rw [List.getD_append _ _ _ _ hl] at h
    simpa only [locSet, h₁ l hl] using h
  · have h : Y (L₁.length + l) ∈ locSet ((L₁ ++ L₂).getD (L₁.length + l) (WLoc.idle ∅))
        (L₁.length + l ∈ F) := hY (L₁.length + l) (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at h
    simpa only [locSet, h₂ l hl] using h

/-- The only product along the empty list is the identity. -/
theorem eq_one_of_mem_listProds_nil {F : Finset ℕ} {P : Matrix (W → F2) (W → F2) ℂ}
    (hP : P ∈ listProds ([] : List (WLoc W)) F) : P = 1 := by
  obtain ⟨Y, -, rfl⟩ := hP
  rfl

/-- **Products along a list with an ideal first location**: a product along `k :: L` with no
faulty location is a product along `L` times a Kraus operator of `k`. -/
theorem mem_listProds_cons {k : WLoc W} {L : List (WLoc W)} {P : Matrix (W → F2) (W → F2) ℂ}
    (hP : P ∈ listProds (k :: L) ∅) :
    ∃ a, ∃ P' ∈ listProds L ∅, P = P' * k.fam.op a := by
  obtain ⟨P₁, ⟨Y, hY, rfl⟩, P₂, hP₂, rfl⟩ :=
    mem_listProds_append (L₁ := [k]) (L₂ := L) (F₁ := ∅) (F₂ := ∅)
      (fun _ _ => Iff.rfl) (fun _ _ => by simp) hP
  obtain ⟨a, ha⟩ := hY 0 (by simp)
  exact ⟨a, P₂, hP₂, by
    change P₂ * (Y 0 * 1) = P₂ * k.fam.op a
    rw [Matrix.mul_one, ← ha]
    rfl⟩

/-- A row of `|ζ⟩⟨x| B` on one wire. -/
theorem eraseOp_mul_apply (w : W) (ζ : Lab ({w} : Finset W) → ℂ) (x : Lab ({w} : Finset W))
    (B : Matrix (W → F2) (W → F2) ℂ) (σ τ : W → F2) :
    (eraseOp {w} ζ x * B) σ τ = ζ (labOf {w} σ) * B (Function.update σ w (x.val w)) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update σ w (x.val w))]
  · simp only [eraseOp, of_apply]
    rw [ite_eq_left ⟨fun v hv => (Function.update_of_ne (by simpa using hv) _ _).symm,
      labOf_eq_iff.2 fun v hv => by rw [Finset.mem_singleton.1 hv, Function.update_self]⟩]
  · intro ρ _ hρ
    simp only [eraseOp, of_apply]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩
    refine hρ (funext fun v => ?_)
    by_cases hv : v = w
    · subst hv
      rw [Function.update_self]
      exact labOf_eq_iff.1 h2 v (Finset.mem_singleton_self v)
    · rw [Function.update_of_ne hv]
      exact (h1 v (by simpa using hv)).symm
  · simp

/-- A row of `U B` for the matrix `U` of an involution of the basis states. -/
theorem permM_mul_apply {f : (W → F2) → W → F2} (hf : Function.Involutive f)
    (B : Matrix (W → F2) (W → F2) ℂ) (σ τ : W → F2) :
    (DepthOne.permM f * B) σ τ = B (f σ) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f σ)]
  · rw [DepthOne.permM_apply, ite_eq_left (hf σ).symm, one_mul]
  · intro ρ _ hρ
    rw [DepthOne.permM_apply, ite_eq_right fun h => hρ (by rw [h, hf]), zero_mul]
  · simp

/-- A row of `P_s B` for the projector on a value of wires. -/
theorem projOn_mul_apply (D : Finset W) (s : Lab D) (B : Matrix (W → F2) (W → F2) ℂ)
    (σ τ : W → F2) :
    (projOn D s * B) σ τ = (if labOf D σ = s then 1 else 0) * B σ τ := by
  rw [projOn, diagonal_mul]

/-- A row of `e_q B` for an operator `e` on the wire `q`. -/
theorem on1_mul_apply (q : W) (e : Matrix F2 F2 ℂ) (B : Matrix (W → F2) (W → F2) ℂ)
    (σ τ : W → F2) :
    (on1 q e * B) σ τ = ∑ t, e (σ q) t * B (Function.update σ q t) τ := by
  have h := F2.sum_ite_agree q σ fun ρ => e (σ q) (ρ q) * B ρ τ
  simp only [Function.update_self] at h
  rw [Matrix.mul_apply, ← h]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [on1, of_apply, ite_mul, zero_mul]
  exact if_congr ⟨fun h w hw => (h w hw).symm, fun h w hw => (h w hw).symm⟩ rfl rfl

/-- A row of `C B` for a controlled operator `C` on the wire `q` that is diagonal. -/
theorem ctl1_mul_apply {S : Finset W} {q : W} {P : Lab S → Matrix F2 F2 ℂ}
    (hP : ∀ s x y, x ≠ y → P s x y = 0) (B : Matrix (W → F2) (W → F2) ℂ) (σ τ : W → F2) :
    (ctl1 S q P * B) σ τ = P (labOf S σ) (σ q) (σ q) * B σ τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single σ]
  · simp [ctl1]
  · intro ρ _ hρ
    simp only [ctl1, of_apply]
    split_ifs with h
    · rw [hP _ _ _ fun hq => hρ (funext fun w => if hw : w = q then hw ▸ hq.symm
        else (h w hw).symm), zero_mul]
    · rw [zero_mul]
  · simp

/-- The matrices of maps of basis states compose as the maps. -/
theorem permM_mul_permM (f g : (W → F2) → W → F2) :
    DepthOne.permM f * DepthOne.permM g = DepthOne.permM (f ∘ g) := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (g τ)]
  · simp [DepthOne.permM_apply]
  · intro ρ _ hρ
    rw [DepthOne.permM_apply g ρ τ, ite_eq_right hρ, mul_zero]
  · simp

/-- **A diagonal operator between a map of basis states and its inverse** is diagonal. -/
theorem permM_mul_diagonal_mul_permM {f g : (W → F2) → W → F2} (hgf : ∀ σ, g (f σ) = σ)
    (d : (W → F2) → ℂ) :
    DepthOne.permM g * diagonal d * DepthOne.permM f = diagonal (d ∘ f) := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (f τ)]
  · rw [DepthOne.permM_apply, ite_eq_left rfl, mul_one, Matrix.mul_diagonal,
      DepthOne.permM_apply, hgf, diagonal_apply]
    split_ifs with h
    · subst h
      simp
    · simp
  · intro ρ _ hρ
    rw [DepthOne.permM_apply f ρ τ, ite_eq_right hρ, mul_zero]
  · simp

/-- A row of a Kraus operator of the preparation of `|0⟩` on the wire `w` times `B`. -/
theorem prep0_op_mul_apply (w : W) (a : Lab ({w} : Finset W)) (B : Matrix (W → F2) (W → F2) ℂ)
    (σ τ : W → F2) :
    ((prep0 w).fam.op a * B) σ τ =
      (if σ w = 0 then 1 else 0) * B (Function.update σ w (a.val w)) τ := by
  change (eraseOp {w} (fun s => if s.val w = 0 then 1 else 0) a * B) σ τ = _
  rw [eraseOp_mul_apply]
  simp [labOf]

/-- A row of a Kraus operator of the reset of the bit `c` times `B`. -/
theorem reset_op_mul_apply (c : W) (a : Lab ({c} : Finset W)) (B : Matrix (W → F2) (W → F2) ℂ)
    (σ τ : W → F2) :
    ((WLoc.reset c).fam.op a * B) σ τ =
      (if σ c = 0 then 1 else 0) * B (Function.update σ c (a.val c)) τ :=
  prep0_op_mul_apply c a B σ τ

/-- A row of the Kraus operator of a Hadamard gate times `B`. -/
theorem had_op_mul_apply (a : W) (s : Lab (∅ : Finset W)) (B : Matrix (W → F2) (W → F2) ℂ)
    (σ τ : W → F2) :
    ((WLoc.had a).fam.op s * B) σ τ = ∑ t, hb (σ a) t * B (Function.update σ a t) τ := by
  change (on1 a hadM * projOn ∅ s * B) σ τ = _
  rw [projOn_empty, Matrix.mul_one, on1_mul_apply]
  rfl

/-- The Kraus operator of a `CNOT` is the matrix of its map of basis states. -/
theorem cnot_op_eq (a b : W) (s : Lab (∅ : Finset W)) :
    (WLoc.cnot a b).fam.op s = DepthOne.permM (F2.cnotMap a b) := by
  change DepthOne.permM (F2.cnotMap a b) * projOn ∅ s = _
  rw [projOn_empty, Matrix.mul_one]

/-- A row of the Kraus operator of a `CNOT` times `B`. -/
theorem cnot_op_mul_apply {a b : W} (hab : a ≠ b) (s : Lab (∅ : Finset W))
    (B : Matrix (W → F2) (W → F2) ℂ) (σ τ : W → F2) :
    ((WLoc.cnot a b).fam.op s * B) σ τ = B (F2.cnotMap a b σ) τ := by
  change (DepthOne.permM (F2.cnotMap a b) * projOn ∅ s * B) σ τ = _
  rw [projOn_empty, Matrix.mul_one, permM_mul_apply (F2.cnotMap_cnotMap hab)]

/-- A row of a Kraus operator of the copy of the qubit `q` onto the bit `c` times `B`. -/
theorem copy_op_mul_apply {q c : W} (hqc : q ≠ c) (l : Lab ({q, c} : Finset W))
    (B : Matrix (W → F2) (W → F2) ℂ) (σ τ : W → F2) :
    ((WLoc.copy q c).fam.op l * B) σ τ =
      (if labOf {q, c} (F2.cnotMap q c σ) = l then 1 else 0) * B (F2.cnotMap q c σ) τ := by
  change (DepthOne.permM (F2.cnotMap q c) * projOn {q, c} l * B) σ τ = _
  rw [Matrix.mul_assoc, permM_mul_apply (F2.cnotMap_cnotMap hqc), projOn_mul_apply]

/-- A row of a Kraus operator of a Pauli `Z` controlled by bits times `B`. -/
theorem cpauli_op_mul_apply (S : Finset W) (q : W) (b : Lab S → F2)
    (l : Lab S) (B : Matrix (W → F2) (W → F2) ℂ)
    (σ τ : W → F2) :
    ((WLoc.cpauli S q (fun _ => 0) b).fam.op l * B) σ τ =
      PauliFrame.ECCircuit.sgn (b (labOf S σ) * σ q) *
        ((if labOf S σ = l then 1 else 0) * B σ τ) := by
  change (ctl1 S q (fun s => pauli1 0 (b s)) * projOn S l * B) σ τ = _
  rw [Matrix.mul_assoc, ctl1_mul_apply (fun s x y hxy => by simp [pauli1, hxy]),
    projOn_mul_apply]
  congr 1
  rcases F2.eq_zero_or_eq_one (b (labOf S σ)) with h | h <;>
    rcases F2.eq_zero_or_eq_one (σ q) with h' | h' <;>
    simp [pauli1, h, h', PauliFrame.ECCircuit.sgn_one]

/-- A row of the Kraus operator of the phase gate times `B`. -/
theorem phaseL_op_mul_apply (q : W) (s : Lab (∅ : Finset W)) (B : Matrix (W → F2) (W → F2) ℂ)
    (σ τ : W → F2) :
    ((phaseL q).fam.op s * B) σ τ = (if σ q = 1 then Complex.I else 1) * B σ τ := by
  change (ctl1 ∅ q (fun s => phaseM (if ∀ w ∈ (none : Option W).toFinset, s.val w = 1 then 1
    else 0)) * projOn ∅ s * B) σ τ = _
  rw [projOn_empty, Matrix.mul_one, ctl1_mul_apply fun s x y hxy => by
    rw [phaseM]; exact diagonal_apply_ne _ hxy]
  simp [phaseM, diagonal_apply_eq, show (1 : ZMod 4).val = 1 from rfl]

/-- **Products of preparations of `|0⟩` on distinct wires**: if every Kraus operator of the
location `mk w` acts on rows as a preparation of `|0⟩` on the wire `w`, a product along the
locations `mk w`, `w ∈ l`, sets the wires of `l` to `0` in the row and to values `x w` in the
column. -/
theorem zeroList_mul_apply {mk : W → WLoc W}
    (hmk : ∀ w (a : (mk w).fam.idx), ∃ y : F2, ∀ (B : Matrix (W → F2) (W → F2) ℂ) (σ τ : W → F2),
      ((mk w).fam.op a * B) σ τ = (if σ w = 0 then 1 else 0) * B (Function.update σ w y) τ) :
    ∀ {l : List W}, l.Nodup → ∀ {P : Matrix (W → F2) (W → F2) ℂ}, P ∈ listProds (l.map mk) ∅ →
      ∃ x : W → F2, ∀ (B : Matrix (W → F2) (W → F2) ℂ) (σ τ : W → F2), (P * B) σ τ =
        (if ∀ w ∈ l, σ w = 0 then 1 else 0) * B (fun w => if w ∈ l then x w else σ w) τ
  | [], _, P, hP => ⟨0, fun B σ τ => by rw [eq_one_of_mem_listProds_nil hP]; simp⟩
  | a :: l, hl, P, hP => by
    obtain ⟨b, P', hP', rfl⟩ := mem_listProds_cons hP
    obtain ⟨y, hy⟩ := hmk a b
    have ha := (List.nodup_cons.1 hl).1
    obtain ⟨x, hx⟩ := zeroList_mul_apply hmk (List.nodup_cons.1 hl).2 hP'
    refine ⟨Function.update x a y, fun B σ τ => ?_⟩
    rw [Matrix.mul_assoc, hx, hy, ite_eq_right_iff.2 fun h => absurd h ha]
    have e : Function.update (fun w => if w ∈ l then x w else σ w) a y =
        fun w => if w ∈ a :: l then Function.update x a y w else σ w := by
      funext w
      by_cases hw : w = a
      · subst hw
        simp
      · simp [hw]
    have hc : (if ∀ w ∈ a :: l, σ w = 0 then (1 : ℂ) else 0) =
        (if ∀ w ∈ l, σ w = 0 then 1 else 0) * (if σ a = 0 then 1 else 0) := by
      simp only [List.forall_mem_cons]
      split_ifs <;> simp_all
    rw [e, hc]
    ring

/-- **Products of Hadamard gates on distinct wires** applied to an operator whose rows factor
over the wires of `l`: each factor `g w` is replaced by its image `∑ t, hb (σ w) t * g w t`. -/
theorem hadList_mul_apply (g : W → F2 → ℂ) :
    ∀ {l : List W}, l.Nodup → ∀ {P : Matrix (W → F2) (W → F2) ℂ}, P ∈ listProds (l.map WLoc.had) ∅ →
      ∀ B' : (W → F2) → (W → F2) → ℂ,
        (∀ σ τ w t, w ∈ l → B' (Function.update σ w t) τ = B' σ τ) → ∀ σ τ,
        (P * Matrix.of fun σ τ => (l.map fun w => g w (σ w)).prod * B' σ τ) σ τ =
          (l.map fun w => ∑ t, hb (σ w) t * g w t).prod * B' σ τ
  | [], _, P, hP, B', _, σ, τ => by simp [eq_one_of_mem_listProds_nil hP]
  | a :: l, hl, P, hP, B', hB', σ, τ => by
    obtain ⟨b, P', hP', rfl⟩ := mem_listProds_cons hP
    have ha := (List.nodup_cons.1 hl).1
    have e : (WLoc.had a).fam.op b * (Matrix.of fun σ τ =>
        ((a :: l).map fun w => g w (σ w)).prod * B' σ τ) =
        Matrix.of fun σ τ => (l.map fun w => g w (σ w)).prod *
          ((∑ t, hb (σ a) t * g a t) * B' σ τ) := by
      ext σ τ
      rw [had_op_mul_apply a b, of_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hl' : (l.map fun w => g w (Function.update σ a t w)) = l.map fun w => g w (σ w) :=
        List.map_congr_left fun w hw => by
          rw [Function.update_of_ne (by rintro rfl; exact ha hw)]
      rw [of_apply, List.map_cons, List.prod_cons, Function.update_self, hl',
        hB' σ τ a t (by simp)]
      ring
    have IH := hadList_mul_apply g (List.nodup_cons.1 hl).2 hP'
      (fun σ τ => (∑ t, hb (σ a) t * g a t) * B' σ τ) (fun σ τ w t hw => by
        rw [Function.update_of_ne (by rintro rfl; exact ha hw), hB' σ τ w t (by simp [hw])]) σ τ
    beta_reduce at IH
    rw [Matrix.mul_assoc, e, IH, List.map_cons, List.prod_cons]
    ring

/-- The map of basis states of a location: `F2.cnotMap a b` for a `CNOT`, the identity otherwise. -/
def locMap : WLoc W → (W → F2) → W → F2
  | WLoc.cnot a b => F2.cnotMap a b
  | _ => id

/-- The map of basis states of a list of locations, the head applied first. -/
def listMap (L : List (WLoc W)) (σ : W → F2) : W → F2 :=
  L.foldl (fun σ k => locMap k σ) σ

/-- **Products along a list of `CNOT`s** are the matrix of the map of basis states of the
list. -/
theorem eq_permM_of_mem_listProds_cnot :
    ∀ {L : List (WLoc W)}, (∀ k ∈ L, ∃ a b, k = WLoc.cnot a b) →
      ∀ {P : Matrix (W → F2) (W → F2) ℂ}, P ∈ listProds L ∅ → P = DepthOne.permM (listMap L)
  | [], _, P, hP => by
    rw [eq_one_of_mem_listProds_nil hP]
    exact DepthOne.permM_id.symm
  | k :: L, hL, P, hP => by
    obtain ⟨s, P', hP', rfl⟩ := mem_listProds_cons hP
    obtain ⟨a, b, rfl⟩ := hL k (by simp)
    rw [eq_permM_of_mem_listProds_cnot (fun k hk => hL k (by simp [hk])) hP']
    rw [cnot_op_eq a b s, permM_mul_permM]
    rfl

/-- A product of one ideal Kraus operator per location of a list whose locations act on the
wires of `T` acts on the wires of `T`. -/
theorem isSupportedOn_of_mem_listProds {L : List (WLoc W)} {T : Finset W}
    (hL : ∀ k ∈ L, k.supp ⊆ T) {P : Matrix (W → F2) (W → F2) ℂ} (hP : P ∈ listProds L ∅) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) P T := by
  obtain ⟨Y, hY, rfl⟩ := hP
  refine SteaneCh.isSupportedOn_prodUpTo fun t ht => ?_
  obtain ⟨a, ha⟩ : Y t ∈ Set.range (L.getD t (WLoc.idle ∅)).fam.op := by
    simpa [locSet] using hY t ht
  rw [← ha]
  refine (WLoc.fam_local _ a).mono (hL _ ?_)
  rw [List.getD_eq_getElem _ _ ht]
  exact List.getElem_mem ht

/-- **An operator given by its rows as `|ζ⟩⟨s|` on the wire `o` times an operator on the other
wires**: if `M σ τ = ζ (σ o) K σ τ` for `τ o = s` and `0` otherwise, with `K` independent of
`σ o`, then `M = |ζ⟩⟨s| R` for an operator `R` on the wires other than `o`. -/
theorem exists_eq_eraseOp_mul {o : W} {ζ : Lab ({o} : Finset W) → ℂ} (s : Lab ({o} : Finset W))
    {M : Matrix (W → F2) (W → F2) ℂ} (K : (W → F2) → (W → F2) → ℂ)
    (hK : ∀ σ a τ, K (Function.update σ o a) τ = K σ τ)
    (hM : ∀ σ τ, M σ τ = ζ (labOf {o} σ) * (if τ o = s.val o then K σ τ else 0)) :
    ∃ R : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R (univ.erase o) ∧ M = eraseOp {o} ζ s * R := by
  refine ⟨Matrix.of fun ρ τ => if ρ o = τ o then K ρ (Function.update τ o (s.val o)) else 0,
    ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩, ?_⟩
  · obtain rfl : v = o := by simpa using hv
    exact ite_eq_right hne
  · have ho : o ∉ univ.erase o := by simp
    rw [of_apply, of_apply, ite_eq_left (h3 o ho), ite_eq_left (h4 o ho)]
    have hτ : Function.update τ o (s.val o) = Function.update τ' o (s.val o) :=
      funext fun w => by
        by_cases hw : w = o
        · subst hw
          simp
        · rw [Function.update_of_ne hw, Function.update_of_ne hw, h2 w (by simp [hw])]
    have hσ : σ' = Function.update σ o (σ' o) := funext fun w => by
      by_cases hw : w = o
      · subst hw
        simp
      · rw [Function.update_of_ne hw, h1 w (by simp [hw])]
    rw [hτ, hσ, hK]
  · ext σ τ
    rw [hM, eraseOp_mul_apply, of_apply, Function.update_self]
    congr 1
    by_cases h : τ o = s.val o
    · rw [ite_eq_left h, ite_eq_left h.symm, hK, show Function.update τ o (s.val o) = τ by
        rw [← h, Function.update_eq_self]]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

/-- An operator on one wire acts on that wire. -/
theorem isSupportedOn_on1 (q : W) (e : Matrix F2 F2 ℂ) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (on1 q e) {q} := by
  rw [on1_eq_ctl1]
  exact isSupportedOn_ctl1 (Finset.mem_singleton_self q) (Finset.empty_subset _)

end Generic

/-- The map of a `CNOT` between two qubits of the code on the values of the fifteen qubits of
the code; the other locations act as the identity. -/
def qcnot (k : WLoc FW) (v : Fin 15 → F2) : Fin 15 → F2 :=
  match k with
  | WLoc.cnot (FW.q a) (FW.q b) => Function.update v b (v b + v a)
  | _ => v

/-- The map of a list of `CNOT`s between qubits of the code on the values of these qubits, the
head applied first. -/
def qcnots (L : List (WLoc FW)) (v : Fin 15 → F2) : Fin 15 → F2 :=
  L.foldl (fun v k => qcnot k v) v

/-- The `CNOT`s of the encoder. -/
def encC : List (WLoc FW) := rmStA ++ rmStB ++ rmStC

/-- The values of the qubits of the code in a configuration of the wires of a factory. -/
def qv (σ : FW → F2) (i : Fin 15) : F2 := σ (FW.q i)

/-- The configuration `σ` with the values `v` on the qubits of the code. -/
def withQ (σ : FW → F2) (v : Fin 15 → F2) : FW → F2
  | FW.q i => v i
  | w => σ w

/-- The configuration of the five qubits that carry the logical qubit and the four generators of
the stabilizer, all other qubits of the code being `0`. -/
def place (u₀ : F2) (u : Fin 4 → F2) (i : Fin 15) : F2 :=
  if i = 2 then u₀ else if i = 0 then u 0 else if i = 1 then u 1 else if i = 3 then u 2
  else if i = 7 then u 3 else 0

/-- **The code word of `u₀, u`**: `u₀` times the all-ones word plus the combination of the rows
of the check matrix with coefficients `u`. -/
def rmWord (u₀ : F2) (u : Fin 4 → F2) (i : Fin 15) : F2 :=
  u₀ + ∑ k, if rmH i k then u k else 0

/-- The map of a `CNOT` on the qubits of the code is additive. -/
theorem qcnot_add (k : WLoc FW) (v w : Fin 15 → F2) : qcnot k (v + w) = qcnot k v + qcnot k w := by
  unfold qcnot
  split
  · rename_i a b
    funext i
    by_cases hi : i = b
    · subst hi
      simp only [Pi.add_apply, Function.update_self]
      ring
    · simp [Function.update_of_ne hi]
  · rfl

/-- The map of a list of `CNOT`s on the qubits of the code is additive. -/
theorem qcnots_add : ∀ (L : List (WLoc FW)) (v w : Fin 15 → F2),
    qcnots L (v + w) = qcnots L v + qcnots L w
  | [], _, _ => rfl
  | k :: L, v, w => by
    simp only [qcnots, List.foldl_cons] at *
    rw [qcnot_add]
    exact qcnots_add L _ _

/-- The map of a list of `CNOT`s on the qubits of the code fixes `0`. -/
theorem qcnots_zero : ∀ (L : List (WLoc FW)), qcnots L 0 = 0 := fun L => by
  have h := qcnots_add L 0 0
  rw [add_zero] at h
  exact add_eq_left.1 h.symm

/-- The map of the `CNOT`s on the qubits of the code as an additive map. -/
def qcnotsHom (L : List (WLoc FW)) : (Fin 15 → F2) →+ (Fin 15 → F2) where
  toFun := qcnots L
  map_zero' := qcnots_zero L
  map_add' := qcnots_add L

/-- The decoder undoes the encoding `CNOT`s on the configurations with one nonzero qubit. -/
theorem qcnots_rmDec_encC_single : ∀ (j : Fin 15) (x : F2),
    qcnots rmDec (qcnots encC (Pi.single j x)) = Pi.single j x := by
  decide +kernel

/-- **The decoder undoes the encoding `CNOT`s.** -/
theorem qcnots_rmDec_encC (v : Fin 15 → F2) : qcnots rmDec (qcnots encC v) = v := by
  have h : (qcnotsHom rmDec).comp (qcnotsHom encC) = AddMonoidHom.id _ :=
    AddMonoidHom.functions_ext _ _ _ qcnots_rmDec_encC_single
  exact DFunLike.congr_fun h v

/-- **The encoding `CNOT`s make the code word**: the configuration `u₀, u` of the five encoded
qubits becomes `u₀` times the all-ones word plus the rows of the check matrix with coefficients `u`.
-/
theorem qcnots_encC_place : ∀ (u₀ : F2) (u : Fin 4 → F2),
    qcnots encC (place u₀ u) = rmWord u₀ u := by
  decide +kernel

/-- A configuration is its values on the qubits of the code placed on itself. -/
theorem withQ_qv (σ : FW → F2) : withQ σ (qv σ) = σ := by
  funext w
  cases w <;> rfl

/-- **The `CNOT`s between qubits of the code act through their values on these qubits.** -/
theorem listMap_eq_withQ : ∀ {L : List (WLoc FW)},
    (∀ k ∈ L, ∃ a b, k = WLoc.cnot (FW.q a) (FW.q b)) →
    ∀ σ, listMap L σ = withQ σ (qcnots L (qv σ))
  | [], _, σ => (withQ_qv σ).symm
  | k :: L, hL, σ => by
    obtain ⟨a, b, rfl⟩ := hL k (by simp)
    have IH := listMap_eq_withQ (L := L) (fun k hk => hL k (by simp [hk]))
      (F2.cnotMap (FW.q a) (FW.q b) σ)
    have h1 : qv (F2.cnotMap (FW.q a) (FW.q b) σ) = qcnot (WLoc.cnot (FW.q a) (FW.q b)) (qv σ) := by
      funext i
      by_cases hi : i = b
      · subst hi
        simp [qv, qcnot, F2.cnotMap]
      · simp [qv, qcnot, F2.cnotMap, Function.update_of_ne hi,
          Function.update_of_ne (show FW.q i ≠ FW.q b from fun h => hi (FW.q.inj h))]
    change listMap L (F2.cnotMap (FW.q a) (FW.q b) σ) =
      withQ σ (qcnots L (qcnot (WLoc.cnot (FW.q a) (FW.q b)) (qv σ)))
    rw [IH, h1]
    funext w
    cases w <;> simp [withQ, F2.cnotMap]

/-- The encoding `CNOT`s act between qubits of the code. -/
theorem mem_encC {k : WLoc FW} (hk : k ∈ encC) : ∃ a b, k = WLoc.cnot (FW.q a) (FW.q b) := by
  simp only [encC, rmStA, rmStB, rmStC, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_cons, List.not_mem_nil] at hk
  aesop

/-- The decoding `CNOT`s act between qubits of the code. -/
theorem mem_rmDec {k : WLoc FW} (hk : k ∈ rmDec) : ∃ a b, k = WLoc.cnot (FW.q a) (FW.q b) := by
  simp only [rmDec, rmStA, rmStB, rmStC, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_cons, List.not_mem_nil] at hk
  aesop

/-- The combination of the rows of the check matrix at the qubit `i` is the parity of a count. -/
theorem sum_ite_rmH (u : Fin 4 → F2) (i : Fin 15) :
    (∑ k, if rmH i k then u k else 0) =
      ((#(univ.filter fun k => (decide (u k = 1) && rmH i k) = true) : ℕ) : F2) := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (u k) with h | h <;> cases rmH i k <;> simp [h]

/-- A letter of a code word in terms of Booleans. -/
theorem rmWord_eq_one_iff (u₀ : F2) (u : Fin 4 → F2) (i : Fin 15) :
    rmWord u₀ u i = 1 ↔ (decide (u₀ = 1) ^^
      (#(univ.filter fun k => (decide (u k = 1) && rmH i k) = true) % 2 == 1)) = true := by
  rw [rmWord, sum_ite_rmH]
  generalize #(univ.filter fun k => (decide (u k = 1) && rmH i k) = true) = n
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;>
    rcases F2.eq_zero_or_eq_one u₀ with rfl | rfl <;> decide

/-- **The weights of the code words modulo `8`**, in bits: `7` if the all-ones word occurs and `0`
otherwise. -/
theorem card_rmWord_mod' (u₀ : F2) (u : Fin 4 → F2) :
    #(univ.filter fun i => rmWord u₀ u i = 1) % 8 = if u₀ = 1 then 7 else 0 := by
  have h := card_rmWord_mod (decide (u₀ = 1)) (fun k => decide (u k = 1))
  simp only [← rmWord_eq_one_iff] at h
  rw [h]
  rcases F2.eq_zero_or_eq_one u₀ with rfl | rfl <;> simp

/-- **The diagonal entries of `Z^e T`.** -/
noncomputable def tz (e x : F2) : ℂ :=
  PauliFrame.ECCircuit.sgn (e * x) * (if x = 1 then ω else 1)

/-- **The gates `Z^{e i} T` on the qubits `i ∈ S` of the code.** -/
noncomputable def ddT (S : Finset (Fin 15)) (e : Fin 15 → F2) : Matrix (FW → F2) (FW → F2) ℂ :=
  diagonal fun ρ => ∏ i ∈ S, tz (e i) (ρ (FW.q i))

/-- The qubits of the magic states and the bits of the injections. -/
def mcS : Finset FW := univ.image FW.m ∪ univ.image FW.c

/-- `T` is the diagonal matrix of the entries of `Z⁰ T`. -/
theorem tM_eq_diagonal : tM = diagonal (tz 0) := by
  rw [tM]
  congr 1
  funext x
  simp [tz]

/-- `Z T` is the diagonal matrix of the entries of `Z¹ T`. -/
theorem pauli1_mul_tM_eq_diagonal : pauli1 0 1 * tM = diagonal (tz 1) := by
  ext x y
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [tM, tz, pauli1, Matrix.mul_apply, PauliFrame.ECCircuit.sgn_one]

/-- One more qubit of the code in the gates `Z^e T`. -/
theorem ddT_mul_on1 {S : Finset (Fin 15)} {a : Fin 15} (ha : a ∉ S) (e : Fin 15 → F2) :
    ddT S e * on1 (FW.q a) (diagonal (tz (e a))) = ddT (insert a S) e := by
  rw [on1_diagonal, ddT, ddT, diagonal_mul_diagonal]
  congr 1
  funext ρ
  rw [Finset.prod_insert ha]
  ring

/-- The gates `Z^e T` on the qubits of `S` depend on `e` only on `S`. -/
theorem ddT_congr {S : Finset (Fin 15)} {e e' : Fin 15 → F2} (h : ∀ i ∈ S, e i = e' i) :
    ddT S e = ddT S e' := by
  rw [ddT, ddT]
  congr 1
  funext ρ
  exact Finset.prod_congr rfl fun i hi => by rw [h i hi]

/-- The gates `Z^e T` on no qubit are the identity. -/
theorem ddT_empty (e : Fin 15 → F2) : ddT ∅ e = 1 := by
  rw [ddT, ← diagonal_one]
  simp

/-- An operator on the magic qubits and the injection bits commutes with an operator on a qubit
of the code. -/
theorem commute_on1_q {R : Matrix (FW → F2) (FW → F2) ℂ}
    (hR : Matrix.IsSupportedOn (X := fun _ : FW => F2) R mcS) (a : Fin 15) (e : Matrix F2 F2 ℂ) :
    R * on1 (FW.q a) e = on1 (FW.q a) e * R :=
  hR.commute_of_disjoint (isSupportedOn_on1 _ e) (by simp [mcS])

/-- **The transversal `T` by injections with at most one wrong magic state**: a product along
the injections on the qubits of `l` is `T` on these qubits times an operator on the magic
qubits and the injection bits, plus, when one magic state is wrong, `Z T` on these qubits with
a `Z` on one of them times another such operator. -/
theorem tStage : ∀ {l : List (Fin 15)}, l.Nodup → ∀ {F' : Finset ℕ}, (∀ p ∈ F', 5 ∣ p) →
    #F' ≤ 1 → ∀ {P : Matrix (FW → F2) (FW → F2) ℂ},
    P ∈ listProds (l.flatMap fun i => tInjL (FW.q i) (FW.m i) (FW.c i)) F' →
    ∃ (i₀ : Fin 15) (R₀ R₁ : Matrix (FW → F2) (FW → F2) ℂ),
      Matrix.IsSupportedOn (X := fun _ : FW => F2) R₀ mcS ∧
      Matrix.IsSupportedOn (X := fun _ : FW => F2) R₁ mcS ∧ (R₁ = 0 ∨ i₀ ∈ l ∧ F' ≠ ∅) ∧
      P = ddT l.toFinset 0 * R₀ + ddT l.toFinset (Pi.single i₀ 1) * R₁
  | [], _, F', _, _, P, hP => ⟨0, 1, 0, Matrix.isSupportedOn_one _,
      Matrix.IsSupportedOn.zero _, Or.inl rfl, by
        rw [eq_one_of_mem_listProds_nil hP, List.toFinset_nil, ddT_empty, ddT_empty]
        simp⟩
  | a :: l, hl, F', h5, h1, P, hP => by
    rw [List.flatMap_cons] at hP
    have hal := (List.nodup_cons.1 hl).1
    have haS : a ∉ l.toFinset := by simpa using hal
    obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := mem_listProds_append
      (F₁ := if 0 ∈ F' then {0} else ∅) (F₂ := (F'.filter (5 ≤ ·)).image (· - 5))
      (fun p hp => by
        rw [length_tInjL] at hp
        constructor
        · intro h
          obtain rfl : p = 0 := by obtain ⟨r, hr⟩ := h5 p h; omega
          simp [h]
        · intro h
          split_ifs at h with h0
          · rw [Finset.mem_singleton.1 h]
            exact h0
          · exact absurd h (Finset.notMem_empty p))
      (fun p _ => by
        rw [length_tInjL]
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · intro h
          exact ⟨5 + p, ⟨h, by omega⟩, by omega⟩
        · rintro ⟨r, ⟨hr, h5r⟩, rfl⟩
          rwa [show 5 + (r - 5) = r by omega]) hP
    have h5' : ∀ p ∈ (F'.filter (5 ≤ ·)).image (· - 5), 5 ∣ p := by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨r, ⟨hr, h5r⟩, rfl⟩
      exact Nat.dvd_sub (h5 r hr) (dvd_refl 5)
    have h1' : #((F'.filter (5 ≤ ·)).image (· - 5)) ≤ 1 :=
      (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans h1
    obtain ⟨i₀, R₀, R₁, hR₀, hR₁, hc, rfl⟩ := tStage (List.nodup_cons.1 hl).2 h5' h1' hP₂
    have hmc : ({FW.m a, FW.c a} : Finset FW) ⊆ mcS := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [mcS]
    rw [List.toFinset_cons]
    by_cases h0 : 0 ∈ F'
    · rw [ite_eq_left h0] at hP₁
      obtain ⟨A₀, A₁, hA₀, hA₁, rfl⟩ := listProds_tInjL_fault (by simp) (by simp) (by simp) hP₁
      have hF' : F' = {0} := Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun p hp =>
        Finset.card_le_one.1 h1 p hp 0 h0⟩
      have hR₁0 : R₁ = 0 := by
        rcases hc with hc | ⟨-, hc⟩
        · exact hc
        · exact absurd (by subst hF'; decide) hc
      subst hR₁0
      refine ⟨a, R₀ * A₀, R₀ * A₁, hR₀.mul (hA₀.mono hmc), hR₀.mul (hA₁.mono hmc),
        Or.inr ⟨by simp, by simp [hF']⟩, ?_⟩
      have e1 : ddT l.toFinset 0 = ddT l.toFinset (Pi.single a 1) :=
        ddT_congr fun i hi => by
          rw [Pi.single_apply, ite_eq_right (by rintro rfl; exact haS hi)]; rfl
      rw [← ddT_mul_on1 haS, ← ddT_mul_on1 haS, ← e1]
      simp only [Pi.zero_apply, Pi.single_eq_same, ← tM_eq_diagonal, ← pauli1_mul_tM_eq_diagonal,
        Matrix.mul_zero, add_zero, Matrix.mul_add, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ R₀, commute_on1_q hR₀, Matrix.mul_assoc _ R₀, commute_on1_q hR₀]
      simp only [Matrix.mul_assoc]
    · rw [ite_eq_right h0] at hP₁
      obtain ⟨A, hA, rfl⟩ := listProds_tInjL (by simp) (by simp) (by simp) hP₁
      refine ⟨i₀, R₀ * A, R₁ * A, hR₀.mul (hA.mono hmc), hR₁.mul (hA.mono hmc), ?_, ?_⟩
      · rcases hc with rfl | ⟨hi, hF⟩
        · exact Or.inl (Matrix.zero_mul A)
        · exact Or.inr ⟨List.mem_cons_of_mem a hi, fun h => hF (by simp [h])⟩
      · have k : ∀ (e : Fin 15 → F2) (R : Matrix (FW → F2) (FW → F2) ℂ),
            Matrix.IsSupportedOn (X := fun _ : FW => F2) R mcS → e a = 0 →
            ddT l.toFinset e * R * (on1 (FW.q a) tM * A) =
              ddT (insert a l.toFinset) e * (R * A) := by
          intro e R hR he
          have ht : tM = diagonal (tz (e a)) := by rw [he, tM_eq_diagonal]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, commute_on1_q hR, Matrix.mul_assoc,
            ← Matrix.mul_assoc, ht, ddT_mul_on1 haS]
        rw [Matrix.add_mul, k 0 R₀ hR₀ rfl]
        rcases hc with rfl | ⟨hi, -⟩
        · simp
        · rw [k _ R₁ hR₁ (by rw [Pi.single_apply, ite_eq_right (by rintro rfl; exact hal hi)])]

local notation "sgn" => PauliFrame.ECCircuit.sgn

/-- The eighth power of `e^{iπ/4}` is `1`. -/
theorem omega_pow_eight : ω ^ 8 = 1 := by
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  exact ⟨1, by push_cast; ring⟩

/-- The phase gate turns the phase `e^{7iπ/4}` of `T†` into the phase `e^{iπ/4}` of `T`. -/
theorem omega_pow_seven_mul_I : ω ^ 7 * Complex.I = ω := by
  have h : ω ^ 2 = Complex.I := by
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  calc ω ^ 7 * Complex.I = ω ^ 7 * ω ^ 2 := by rw [h]
    _ = ω := by rw [← pow_add, pow_eq_pow_mod _ omega_pow_eight, pow_one]

/-- The product of the diagonal entries of the gates `Z^{e i} T` at the bits `w i` is the sign of `∑
e i w i` times `e^{iπ/4}` to the weight of `w`. -/
theorem prod_tz (e w : Fin 15 → F2) :
    ∏ i, tz (e i) (w i) = sgn (∑ i, e i * w i) * ω ^ #(univ.filter fun i => w i = 1) := by
  simp only [tz, Finset.prod_mul_distrib, PauliFrame.TInjection.sgn_sum, Finset.prod_ite,
    Finset.prod_const, one_pow,
    mul_one]

/-- A configuration whose qubits of the code other than the five encoded ones are `0` is the
placement of its values on these five qubits. -/
theorem qv_eq_place {σ : FW → F2} (h : ∀ i, i ∉ infoQ → σ (FW.q i) = 0) :
    qv σ = place (σ FW.out) fun k => σ (FW.q (synQ k)) := by
  funext i
  simp only [qv, place, FW.out]
  split_ifs with h2 h0 h1 h3 h7
  · rw [h2]
  · rw [h0]
    rfl
  · rw [h1]
    rfl
  · rw [h3]
    rfl
  · rw [h7]
    rfl
  · exact h i (by simp [infoQ, h2, h0, h1, h3, h7])

/-- The column `i₀` of the check matrix on the four stabilizer qubits of the code, `0` on the other
wires. -/
def hW (i₀ : Fin 15) (w : FW) : F2 := ∑ k, if w = FW.q (synQ k) ∧ rmH i₀ k then 1 else 0

/-- On the stabilizer qubit `k`, the column `i₀` of the check matrix is its bit `k`. -/
theorem hW_synQ (i₀ : Fin 15) (k : Fin 4) :
    hW i₀ (FW.q (synQ k)) = if rmH i₀ k then 1 else 0 := by
  simp only [hW, Fin.sum_univ_four]
  fin_cases k <;> simp [synQ]

/-- **The gates `Z^e T` after the encoder**: on a configuration that is `0` on the qubits of the
code other than the five encoded ones, the transversal `T` with `Z^b` on the qubit `i₀`, after the
encoding `CNOT`s, is a sign `(-1)^{b h_k t}` on each stabilizer qubit `k` with `h` the column `i₀`,
times `(-1)^{b t}` and the logical `T†` on the output qubit. -/
theorem prod_tz_listMap {σ : FW → F2} (h : ∀ i, i ∉ infoQ → σ (FW.q i) = 0) (i₀ : Fin 15)
    (b : F2) :
    ∏ i, tz ((Pi.single i₀ b : Fin 15 → F2) i) (listMap encC σ (FW.q i)) =
      (((List.finRange 4).map fun k => FW.q (synQ k)).map fun w => sgn (b * hW i₀ w * σ w)).prod *
        (sgn (b * σ FW.out) * (if σ FW.out = 1 then ω ^ 7 else 1)) := by
  have e : ∀ i, listMap encC σ (FW.q i) = rmWord (σ FW.out) (fun k => σ (FW.q (synQ k))) i := by
    intro i
    rw [listMap_eq_withQ (fun k hk => mem_encC hk), qv_eq_place h, qcnots_encC_place]
    rfl
  simp only [e, prod_tz]
  rw [pow_eq_pow_mod _ omega_pow_eight, card_rmWord_mod']
  have hs : ∀ w : Fin 15 → F2, ∑ i, (Pi.single i₀ b : Fin 15 → F2) i * w i = b * w i₀ := by
    intro w
    simp [Pi.single_apply]
  rw [hs, rmWord, mul_add, PauliFrame.ECCircuit.sgn_add, Finset.mul_sum,
    PauliFrame.TInjection.sgn_sum, List.map_map,
    ← List.ofFn_eq_map, List.prod_ofFn]
  have hp : ∀ k, b * (if rmH i₀ k then σ (FW.q (synQ k)) else 0) =
      b * (if rmH i₀ k then 1 else 0) * σ (FW.q (synQ k)) := by
    intro k
    split <;> ring
  simp only [Function.comp_apply, hW_synQ, hp]
  split_ifs <;> ring

/-- A Hadamard gate after the phase `(-1)^{c t}`: `∑ t, H a t (-1)^{c t}` is `√2` if `a = c` and `0`
otherwise. -/
theorem sum_hb_mul_sgn (a c : F2) :
    ∑ t, hb a t * sgn (c * t) = if a = c then 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [F2.sum_eq]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [hb, PauliFrame.ECCircuit.sgn_one] <;> ring

/-- **Entries `φ(σ out) G(σ, τ)`**: the operator `M` has the entries `φ (σ out) * G σ τ`, where `G`
does not depend on the output qubit of the row and vanishes unless the row satisfies `C` and the
column has `x out` on the output qubit. -/
def OutForm (x : FW → F2) (φ : F2 → ℂ) (C : (FW → F2) → Prop)
    (M : Matrix (FW → F2) (FW → F2) ℂ) : Prop :=
  ∃ G : (FW → F2) → (FW → F2) → ℂ, (∀ σ a τ, G (Function.update σ FW.out a) τ = G σ τ) ∧
    (∀ σ τ, G σ τ ≠ 0 → C σ ∧ τ FW.out = x FW.out) ∧ ∀ σ τ, M σ τ = φ (σ FW.out) * G σ τ

/-- A left factor with rows `a σ` times the row `π σ` of the right factor, where `a` and `π` do not
read and `π` does not move the output qubit, keeps the form with the condition pulled back by `π`.
-/
theorem OutForm.step {x : FW → F2} {φ : F2 → ℂ} {C : (FW → F2) → Prop}
    {A B : Matrix (FW → F2) (FW → F2) ℂ} (a : (FW → F2) → ℂ) (π : (FW → F2) → FW → F2)
    (hA : ∀ σ τ, (A * B) σ τ = a σ * B (π σ) τ)
    (ha : ∀ σ t, a (Function.update σ FW.out t) = a σ)
    (hπ : ∀ σ t, π (Function.update σ FW.out t) = Function.update (π σ) FW.out t)
    (hπo : ∀ σ, π σ FW.out = σ FW.out) (h : OutForm x φ C B) :
    OutForm x φ (fun σ => a σ ≠ 0 ∧ C (π σ)) (A * B) := by
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := h
  refine ⟨fun σ τ => a σ * G (π σ) τ, fun σ t τ => by simp only [ha, hπ, hG₁],
    fun σ τ hne => ?_, fun σ τ => by rw [hA, hG₃, hπo]; ring⟩
  obtain ⟨hC, ho⟩ := hG₂ _ _ (right_ne_zero_of_mul hne)
  exact ⟨⟨left_ne_zero_of_mul hne, hC⟩, ho⟩

/-- A diagonal left factor that is, under the condition, a function `ψ₀` of the output qubit times a
function of the other wires multiplies `φ` by `ψ₀`. -/
theorem OutForm.mul_left {x : FW → F2} {φ : F2 → ℂ} {C : (FW → F2) → Prop}
    {A B : Matrix (FW → F2) (FW → F2) ℂ} (ψ : (FW → F2) → ℂ) (ψ₀ : F2 → ℂ)
    (a : (FW → F2) → ℂ) (hA : ∀ σ τ, (A * B) σ τ = ψ σ * B σ τ)
    (hψ : ∀ σ, C σ → ψ σ = ψ₀ (σ FW.out) * a σ)
    (ha : ∀ σ t, a (Function.update σ FW.out t) = a σ) (h : OutForm x φ C B) :
    OutForm x (fun t => ψ₀ t * φ t) C (A * B) := by
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := h
  refine ⟨fun σ τ => a σ * G σ τ, fun σ t τ => by simp only [ha, hG₁],
    fun σ τ hne => hG₂ _ _ (right_ne_zero_of_mul hne), fun σ τ => ?_⟩
  rw [hA, hG₃]
  by_cases hG : G σ τ = 0
  · simp [hG]
  · rw [hψ σ (hG₂ σ τ hG).1]
    ring

/-- **The preparation of `T|+⟩`**: an operator with the entries `e^{iπ/4 · σ out} G σ τ` of the form
above is the preparation of the output qubit in `T|+⟩` from the input `x out` times an operator on
the other wires. -/
theorem OutForm.exists_eq_eraseOp {x : FW → F2} {φ : F2 → ℂ} {C : (FW → F2) → Prop}
    {M : Matrix (FW → F2) (FW → F2) ℂ} (h : OutForm x φ C M)
    (hφ : ∀ t, φ t = if t = 1 then ω else 1) :
    ∃ R : Matrix (FW → F2) (FW → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : FW => F2) R (univ.erase FW.out) ∧
        M = eraseOp {FW.out} (tState FW.out) (labOf {FW.out} x) * R := by
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := h
  refine exists_eq_eraseOp_mul _ (fun σ τ => ((√2 : ℝ) : ℂ) * G σ τ)
    (fun σ a τ => by simp only [hG₁]) fun σ τ => ?_
  have hl : ∀ ρ : FW → F2, (labOf {FW.out} ρ).val FW.out = ρ FW.out := fun ρ => by simp [labOf]
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  rw [hl, hG₃, hφ, tState, hl]
  by_cases hτ : τ FW.out = x FW.out
  · rw [ite_eq_left_iff.2 fun h => absurd hτ h]
    field_simp
  · rw [ite_eq_right_iff.2 fun h => absurd h hτ, not_not.1 fun h => hτ (hG₂ σ τ h).2]
    simp

/-- The product of indicators along a list is the indicator of their conjunction. -/
theorem prod_map_ite {α : Type} (p : α → Prop) [DecidablePred p] : ∀ l : List α,
    (l.map fun w => if p w then (1 : ℂ) else 0).prod = if ∀ w ∈ l, p w then 1 else 0
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_ite p l]
    simp only [List.forall_mem_cons]
    split_ifs <;> simp_all

/-- **The encoder, the transversal `T` with `Z^b` on the qubit `i₀`, the decoder and the Hadamard
gates of the syndrome**: the product has the entries `(-1)^{b σ out}` times the logical `T†` on the
output qubit times a function vanishing unless each stabilizer qubit holds `b` times the column `i₀`
of the check matrix. -/
theorem outForm_had {x : FW → F2} {Pp Ph P4 : Matrix (FW → F2) (FW → F2) ℂ}
    (hx : ∀ (B : Matrix (FW → F2) (FW → F2) ℂ) σ τ, (Pp * B) σ τ =
      (if ∀ w ∈ (List.finRange 15).map FW.q, σ w = 0 then 1 else 0) *
        B (fun w => if w ∈ (List.finRange 15).map FW.q then x w else σ w) τ)
    (hPh : Ph ∈ listProds ((infoQ.map FW.q).map WLoc.had) ∅)
    (hP4 : P4 ∈ listProds (((List.finRange 4).map fun k => FW.q (synQ k)).map WLoc.had) ∅)
    (i₀ : Fin 15) (b : F2) :
    OutForm x (fun t => sgn (b * t) * (if t = 1 then ω ^ 7 else 1))
      (fun σ => ∀ k, σ (FW.q (synQ k)) = b * hW i₀ (FW.q (synQ k)))
      (P4 * (diagonal (fun ρ => ∏ i, tz ((Pi.single i₀ b : Fin 15 → F2) i)
        (listMap encC ρ (FW.q i))) * (Ph * Pp))) := by
  set Ql := (List.finRange 15).map FW.q with hQl
  set IW := infoQ.map FW.q with hIW
  set SW := (List.finRange 4).map fun k => FW.q (synQ k) with hSW
  set up : (FW → F2) → FW → F2 := fun σ w => if w ∈ Ql then x w else σ w with hup
  set B₁ : (FW → F2) → (FW → F2) → ℂ := fun σ τ =>
    (if ∀ i, i ∉ infoQ → σ (FW.q i) = 0 then 1 else 0) * (if up σ = τ then 1 else 0) with hB₁
  have hupu : ∀ σ j t, up (Function.update σ (FW.q j) t) = up σ := by
    intro σ j t
    funext w
    by_cases hw : w ∈ Ql
    · simp only [hup, hw, ite_true]
    · have : w ≠ FW.q j := fun h => hw (h ▸ by simp [hQl])
      simp only [hup, hw, ite_false, Function.update_of_ne this]
  have hZu : ∀ σ j t, j ∈ infoQ →
      ((∀ i, i ∉ infoQ → (Function.update σ (FW.q j) t : FW → F2) (FW.q i) = 0) ↔
        ∀ i, i ∉ infoQ → σ (FW.q i) = 0) := by
    intro σ j t hj
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [Function.update_of_ne fun h => hi ((FW.q.inj h : i = j) ▸ hj)]
  have hB₁u : ∀ σ τ w t, w ∈ IW → B₁ (Function.update σ w t) τ = B₁ σ τ := by
    intro σ τ w t hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    simp only [hB₁, hupu, hZu σ j t hj]
  have hPp : Pp = of fun σ τ =>
      (IW.map fun w => (fun _ t => if t = 0 then (1 : ℂ) else 0) w (σ w)).prod * B₁ σ τ := by
    ext σ τ
    have h := hx 1 σ τ
    rw [Matrix.mul_one] at h
    rw [h, of_apply, prod_map_ite (fun w => σ w = 0), hB₁, Matrix.one_apply, ← mul_assoc]
    congr 1
    have hiff : (∀ w ∈ Ql, σ w = 0) ↔
        (∀ w ∈ IW, σ w = 0) ∧ ∀ i, i ∉ infoQ → σ (FW.q i) = 0 := by
      simp only [hQl, hIW, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, forall_apply_eq_imp_iff]
      exact ⟨fun h => ⟨fun i _ => h i, fun i _ => h i⟩,
        fun h i => if hi : i ∈ infoQ then h.1 i hi else h.2 i hi⟩
    rw [if_congr hiff rfl rfl, ite_and]
    split_ifs <;> simp
  have hX₁ : ∀ σ τ, (Ph * Pp) σ τ = (IW.map fun _ => ((√2 : ℝ) : ℂ)⁻¹).prod * B₁ σ τ := by
    intro σ τ
    rw [hPp, hadList_mul_apply (fun _ t => if t = 0 then (1 : ℂ) else 0) (by rw [hIW]; decide) hPh
      B₁ hB₁u]
    have e : ∀ a : F2, ∑ t, hb a t * (if t = 0 then (1 : ℂ) else 0) = ((√2 : ℝ) : ℂ)⁻¹ := by
      intro a
      simp [hb]
    simp only [e]
  set c₁ := (IW.map fun _ => ((√2 : ℝ) : ℂ)⁻¹).prod with hc₁
  set g₀ : F2 → ℂ := fun t => sgn (b * t) * (if t = 1 then ω ^ 7 else 1) with hg₀
  set B₂ : (FW → F2) → (FW → F2) → ℂ := fun σ τ => g₀ (σ FW.out) * (c₁ * B₁ σ τ) with hB₂
  have hD : diagonal (fun ρ => ∏ i, tz ((Pi.single i₀ b : Fin 15 → F2) i)
      (listMap encC ρ (FW.q i))) * (Ph * Pp) = of fun σ τ =>
        (SW.map fun w => (fun w t => sgn (b * hW i₀ w * t)) w (σ w)).prod * B₂ σ τ := by
    ext σ τ
    rw [diagonal_mul, hX₁, of_apply]
    by_cases hZσ : ∀ i, i ∉ infoQ → σ (FW.q i) = 0
    · rw [prod_tz_listMap hZσ]
      ring
    · simp [hB₂, hB₁, hZσ]
  have hSWo : ∀ w ∈ SW, w ≠ FW.out := by
    intro w hw
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
    fin_cases k <;> decide
  have hoIW : FW.out ∈ IW := by rw [hIW]; decide
  have hB₂u : ∀ σ τ w t, w ∈ SW → B₂ (Function.update σ w t) τ = B₂ σ τ := by
    intro σ τ w t hw
    have hwI : w ∈ IW := by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
      rw [hIW]
      fin_cases k <;> decide
    simp only [hB₂, Function.update_of_ne (hSWo w hw).symm, hB₁u σ τ w t hwI]
  refine ⟨fun σ τ => (SW.map fun w => if σ w = b * hW i₀ w then 2 * ((√2 : ℝ) : ℂ)⁻¹ else 0).prod *
    (c₁ * B₁ σ τ), fun σ t τ => ?_, fun σ τ hne => ?_, fun σ τ => ?_⟩
  · beta_reduce
    rw [hB₁u σ τ _ t hoIW, List.map_congr_left fun w hw => by
      rw [Function.update_of_ne (hSWo w hw)]]
  · beta_reduce at hne
    refine ⟨fun k => ?_, ?_⟩
    · by_contra hk
      apply left_ne_zero_of_mul hne
      rw [List.prod_eq_zero_iff]
      exact List.mem_map.2 ⟨FW.q (synQ k), List.mem_map_of_mem (List.mem_finRange k),
        by rw [ite_eq_right hk]⟩
    · have h₁ := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
      have h₂ : up σ = τ := by
        by_contra h
        exact h₁ (by simp only [hB₁, ite_eq_right h, mul_zero])
      rw [← h₂]
      simp only [hup, show FW.out ∈ Ql by rw [hQl]; decide, ite_true]
  · have h := hadList_mul_apply (fun w t => sgn (b * hW i₀ w * t)) (by rw [hSW]; decide) hP4 B₂
      hB₂u σ τ
    beta_reduce at h
    rw [hD, h]
    simp only [sum_hb_mul_sgn, hB₂]
    ring

/-- A `CNOT` commutes with changing a third wire. -/
theorem cnotMap_update_of_ne {q c o : FW} (hq : q ≠ o) (hc : c ≠ o) (σ : FW → F2) (t : F2) :
    F2.cnotMap q c (Function.update σ o t) = Function.update (F2.cnotMap q c σ) o t := by
  simp only [F2.cnotMap, Function.update_of_ne hq, Function.update_of_ne hc]
  exact (Function.update_comm hc _ _ _).symm

/-- The condition of the form may be weakened. -/
theorem OutForm.mono {x : FW → F2} {φ : F2 → ℂ} {C C' : (FW → F2) → Prop}
    {M : Matrix (FW → F2) (FW → F2) ℂ} (h : OutForm x φ C M) (hC : ∀ σ, C σ → C' σ) :
    OutForm x φ C' M := by
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := h
  exact ⟨G, hG₁, fun σ τ hne => ⟨hC σ (hG₂ σ τ hne).1, (hG₂ σ τ hne).2⟩, hG₃⟩

/-- A copy between two wires other than the output qubit keeps the form. -/
theorem OutForm.copy {x : FW → F2} {φ : F2 → ℂ} {C : (FW → F2) → Prop}
    {B : Matrix (FW → F2) (FW → F2) ℂ} {q c : FW} (hqc : q ≠ c) (hq : q ≠ FW.out)
    (hc : c ≠ FW.out) (l : Lab ({q, c} : Finset FW)) (h : OutForm x φ C B) :
    OutForm x φ (fun σ => (if labOf {q, c} (F2.cnotMap q c σ) = l then (1 : ℂ) else 0) ≠ 0 ∧
      C (F2.cnotMap q c σ)) ((WLoc.copy q c).fam.op l * B) :=
  OutForm.step _ _ (copy_op_mul_apply hqc l B)
    (fun σ t => by
      rw [cnotMap_update_of_ne hq hc, labOf_update_of_notMem (by simp [hq.symm, hc.symm])])
    (fun σ t => cnotMap_update_of_ne hq hc σ t)
    (fun σ => by simp only [F2.cnotMap, Function.update_of_ne hc.symm]) h

/-- The four copies add the stabilizer qubits onto the syndrome bits and keep the stabilizer qubits.
-/
theorem copies_apply (σ : FW → F2) (k : Fin 4) :
    F2.cnotMap (FW.q (synQ 0)) (FW.s 0) (F2.cnotMap (FW.q (synQ 1)) (FW.s 1)
      (F2.cnotMap (FW.q (synQ 2)) (FW.s 2) (F2.cnotMap (FW.q (synQ 3)) (FW.s 3) σ))) (FW.s k) =
        σ (FW.s k) + σ (FW.q (synQ k)) ∧
    F2.cnotMap (FW.q (synQ 0)) (FW.s 0) (F2.cnotMap (FW.q (synQ 1)) (FW.s 1)
      (F2.cnotMap (FW.q (synQ 2)) (FW.s 2) (F2.cnotMap (FW.q (synQ 3)) (FW.s 3) σ)))
          (FW.q (synQ k)) =
        σ (FW.q (synQ k)) := by
  fin_cases k <;> simp [F2.cnotMap, synQ]

/-- Every column of the check matrix is nonzero. -/
theorem exists_rmH (i₀ : Fin 15) : ∃ k, rmH i₀ k = true := by
  revert i₀
  decide

/-- **The decision**: if the syndrome bits hold `b` times the column `i₀` of the check matrix, the
`Z` on the output qubit is controlled by the bit `b`. -/
theorem syn_decision {i₀ : Fin 15} {b : F2} {σ : FW → F2}
    (h : ∀ k, σ (FW.s k) = b * hW i₀ (FW.q (synQ k))) :
    (if ∀ k, (labOf synS σ).val (FW.s k) = 0 then (0 : F2) else 1) = b := by
  have hl : ∀ k, (labOf synS σ).val (FW.s k) = σ (FW.s k) := fun k => by simp [labOf, synS]
  simp only [hl, h, hW_synQ]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · obtain ⟨k, hk⟩ := exists_rmH i₀
    rw [ite_eq_right fun h' => by simpa [hk] using h' k]

/-- **The syndrome and the decision**: after the resets of the syndrome bits, the copies, the `Z`
controlled by the syndrome and the phase gate, an operator of the form of `outForm_had` is the
preparation of `T|+⟩` on the output qubit times an operator on the other wires. -/
theorem outForm_tail {x : FW → F2} {i₀ : Fin 15} {b : F2}
    {M Pr Pc Pe : Matrix (FW → F2) (FW → F2) ℂ}
    (hM : OutForm x (fun t => sgn (b * t) * (if t = 1 then ω ^ 7 else 1))
      (fun σ => ∀ k, σ (FW.q (synQ k)) = b * hW i₀ (FW.q (synQ k))) M)
    (hPr : Pr ∈ listProds ((List.finRange 4).map fun k => WLoc.reset (FW.s k)) ∅)
    (hPc : Pc ∈ listProds ((List.finRange 4).map fun k => WLoc.copy (FW.q (synQ k)) (FW.s k)) ∅)
    (hPe : Pe ∈ listProds [WLoc.cpauli synS FW.out (fun _ => 0)
      (fun l => if ∀ k, l.val (FW.s k) = 0 then 0 else 1), phaseL FW.out] ∅) :
    ∃ R : Matrix (FW → F2) (FW → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : FW => F2) R (univ.erase FW.out) ∧
        Pe * (Pc * (Pr * M)) = eraseOp {FW.out} (tState FW.out) (labOf {FW.out} x) * R := by
  set SL := (List.finRange 4).map FW.s with hSL
  have hSLo : ∀ w ∈ SL, w ≠ FW.out := by
    intro w hw
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
    simp [FW.out]
  rw [show ((List.finRange 4).map fun k => WLoc.reset (FW.s k)) = SL.map WLoc.reset by
    rw [hSL, List.map_map]; rfl] at hPr
  obtain ⟨y, hy⟩ := zeroList_mul_apply (mk := WLoc.reset)
    (fun w a => ⟨a.val w, reset_op_mul_apply w a⟩) (by rw [hSL]; decide) hPr
  have h₄ := OutForm.step (A := Pr) (B := M) (fun σ => if ∀ w ∈ SL, σ w = 0 then (1 : ℂ) else 0)
    (fun σ w => if w ∈ SL then y w else σ w) (hy M) (fun σ t => ?_) (fun σ t => ?_)
    (fun σ => by simp only [show FW.out ∉ SL from fun h => hSLo _ h rfl, ite_false]) hM
  rotate_left
  · exact if_congr (forall₂_congr fun w hw => by rw [Function.update_of_ne (hSLo w hw)]) rfl rfl
  · funext w
    by_cases hw : w ∈ SL
    · simp only [hw, ite_true, Function.update_of_ne (hSLo w hw)]
    · by_cases hwo : w = FW.out
      · subst hwo
        simp only [hw, ite_false, Function.update_self]
      · simp only [hw, ite_false, Function.update_of_ne hwo]
  have hqSL : ∀ k, FW.q (synQ k) ∉ SL := fun k => by simp [hSL]
  replace h₄ := h₄.mono (C' := fun σ => (∀ w ∈ SL, σ w = 0) ∧
      ∀ k, σ (FW.q (synQ k)) = b * hW i₀ (FW.q (synQ k))) fun σ hC =>
    ⟨fun w hw => by_contra fun h => hC.1 (ite_eq_right fun h' => h (h' w hw)),
      fun k => by simpa only [hqSL k, ite_false] using hC.2 k⟩
  rw [show ((List.finRange 4).map fun k => WLoc.copy (FW.q (synQ k)) (FW.s k)) =
    [WLoc.copy (FW.q (synQ 0)) (FW.s 0), WLoc.copy (FW.q (synQ 1)) (FW.s 1),
      WLoc.copy (FW.q (synQ 2)) (FW.s 2), WLoc.copy (FW.q (synQ 3)) (FW.s 3)] from rfl] at hPc
  obtain ⟨l₀, P₁, hP₁, rfl⟩ := mem_listProds_cons hPc
  obtain ⟨l₁, P₂, hP₂, rfl⟩ := mem_listProds_cons hP₁
  obtain ⟨l₂, P₃, hP₃, rfl⟩ := mem_listProds_cons hP₂
  obtain ⟨l₃, P₄, hP₄, rfl⟩ := mem_listProds_cons hP₃
  rw [eq_one_of_mem_listProds_nil hP₄, Matrix.one_mul]
  have h₅ := (((h₄.copy (by decide) (by decide) (by decide) l₀).copy (by decide) (by decide)
    (by decide) l₁).copy (by decide) (by decide) (by decide) l₂).copy (by decide) (by decide)
    (by decide) l₃
  have key : ∀ u v : F2, u + v = 0 → u = v := by decide
  replace h₅ := h₅.mono (C' := fun σ => ∀ k, σ (FW.s k) = b * hW i₀ (FW.q (synQ k)))
    fun σ hC k => by
      obtain ⟨-, -, -, -, h₁, h₂⟩ := hC
      have e := copies_apply σ k
      rw [← (e.2.symm.trans (h₂ k))]
      exact key _ _ (e.1 ▸ h₁ (FW.s k) (by simp [hSL]))
  obtain ⟨a, Q₁, hQ₁, rfl⟩ := mem_listProds_cons hPe
  obtain ⟨a', Q₂, hQ₂, rfl⟩ := mem_listProds_cons hQ₁
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Lab synS, a₀ = a := ⟨a, rfl⟩
  subst ha₀
  rw [eq_one_of_mem_listProds_nil hQ₂, Matrix.one_mul]
  have hoS : FW.out ∉ synS := by simp [synS, FW.out]
  have h₆ := OutForm.mul_left _ (fun t => sgn (b * t))
    (fun σ => if labOf synS σ = a₀ then (1 : ℂ) else 0)
    (fun σ τ => by
      rw [cpauli_op_mul_apply synS FW.out (fun l => if ∀ k, l.val (FW.s k) = 0 then 0 else 1) a₀,
        ← mul_assoc])
    (fun σ hC => by rw [syn_decision hC]) (fun σ t => by rw [labOf_update_of_notMem hoS]) h₅
  have h₇ := OutForm.mul_left _ (fun t => if t = 1 then Complex.I else 1) (fun _ => 1)
    (fun σ τ => phaseL_op_mul_apply FW.out a' _ σ τ) (fun σ _ => (mul_one _).symm)
    (fun _ _ => rfl) h₆
  obtain ⟨R, hR, hE⟩ := h₇.exists_eq_eraseOp fun t => by
    rcases F2.eq_zero_or_eq_one t with rfl | rfl
    · simp
    · simp only [ite_true, mul_one, ← mul_assoc, PauliFrame.ECCircuit.sgn_mul_self, one_mul]
      rw [mul_comm, omega_pow_seven_mul_I]
  refine ⟨R, hR, ?_⟩
  rw [← hE]
  simp only [Matrix.mul_assoc]

/-- **The magic state factory without measurement corrects one wrong magic state**
(Gottesman, Section 13.5 with Section 15.3.1): if at most one of the fifteen preparations of
magic states is replaced by an arbitrary operator on its qubit, every product of one operator
per location of the factory, the other locations contributing Kraus operators of their ideal
channels, is a Kraus operator of the preparation of the output qubit in the magic state `T|+⟩`
times an operator on the other wires. -/
theorem listProds_facL {F : Finset ℕ} (hF : ∀ l ∈ F, ∃ i : Fin 15, l = 62 + 5 * i.val)
    (hc : #F ≤ 1) {P : Matrix (FW → F2) (FW → F2) ℂ} (hP : P ∈ listProds facL F) :
    ∃ (s : Lab ({FW.out} : Finset FW)) (R : Matrix (FW → F2) (FW → F2) ℂ),
      Matrix.IsSupportedOn (X := fun _ : FW => F2) R (univ.erase FW.out) ∧
        P = eraseOp {FW.out} (tState FW.out) s * R := by
  have hA : rmStA.length = 26 := by decide
  have hB : rmStB.length = 14 := by decide
  have hEnc : rmEnc.length = 62 := by simp [rmEnc, infoQ, hA, hB, rmStC]
  have hT : rmT.length = 75 := by simp [rmT, List.length_flatMap, length_tInjL]
  have hDec : rmDec.length = 42 := by simp [rmDec, hA, hB, rmStC]
  have hFb : ∀ l ∈ F, 62 ≤ l ∧ l ≤ 132 := by
    intro l hl
    obtain ⟨i, rfl⟩ := hF l hl
    have := i.isLt
    omega
  unfold facL at hP
  obtain ⟨P₃, hP₃, Ps, hPs, rfl⟩ := mem_listProds_append (F₁ := F) (F₂ := ∅)
    (fun _ _ => Iff.rfl) (fun l _ => by
      simp only [List.length_append, hEnc, hT, hDec, Finset.notMem_empty, iff_false]
      exact fun h => by have := (hFb _ h).2; omega) hP
  obtain ⟨P₂, hP₂, Pdec, hPdec, rfl⟩ := mem_listProds_append (F₁ := F) (F₂ := ∅)
    (fun _ _ => Iff.rfl) (fun l _ => by
      simp only [List.length_append, hEnc, hT, Finset.notMem_empty, iff_false]
      exact fun h => by have := (hFb _ h).2; omega) hP₃
  obtain ⟨Penc, hPenc, PT, hPT, rfl⟩ := mem_listProds_append (F₁ := ∅)
    (F₂ := F.image (· - 62)) (fun l hl => by
      rw [hEnc] at hl
      simp only [Finset.notMem_empty, iff_false]
      exact fun h => by have := (hFb _ h).1; omega) (fun l _ => by
      rw [hEnc, Finset.mem_image]
      constructor
      · exact fun h => ⟨62 + l, h, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        rwa [Nat.add_sub_cancel' (hFb m hm).1]) hP₂
  obtain ⟨i₀, R₀, R₁, hR₀, hR₁, -, rfl⟩ := tStage (List.nodup_finRange 15) (fun p hp => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨i, rfl⟩ := hF m hm
      exact ⟨i.val, by omega⟩) (Finset.card_image_le.trans hc) hPT
  rw [List.toFinset_finRange] at *
  have eEnc : rmEnc = ((List.finRange 15).map FW.q).map prep0 ++ (infoQ.map FW.q).map WLoc.had ++
      encC := by
    simp only [rmEnc, encC, List.map_map, List.append_assoc]
    rfl
  have hEncS : Matrix.IsSupportedOn (X := fun _ : FW => F2) Penc (univ.image FW.q) := by
    refine isSupportedOn_of_mem_listProds (fun k hk => ?_) hPenc
    rw [eEnc] at hk
    simp only [List.mem_append, List.mem_map] at hk
    rcases hk with (⟨w, ⟨i, -, rfl⟩, rfl⟩ | ⟨w, ⟨i, -, rfl⟩, rfl⟩) | hk
    · simp [prep0, WLoc.supp]
    · simp [WLoc.supp]
    · obtain ⟨a, b, rfl⟩ := mem_encC hk
      simp [WLoc.supp, Finset.insert_subset_iff]
  have hdis : Disjoint mcS (univ.image FW.q) := by simp [mcS, Finset.disjoint_left]
  rw [eEnc] at hPenc
  obtain ⟨P₁, hP₁, PC, hPC, rfl⟩ := mem_listProds_append (F₁ := ∅) (F₂ := ∅)
    (fun _ _ => Iff.rfl) (fun _ _ => by simp) hPenc
  obtain ⟨Pp, hPp, Ph, hPh, rfl⟩ := mem_listProds_append (F₁ := ∅) (F₂ := ∅)
    (fun _ _ => Iff.rfl) (fun _ _ => by simp) hP₁
  obtain ⟨x, hx⟩ := zeroList_mul_apply (mk := prep0) (fun w a => ⟨a.val w, prep0_op_mul_apply w a⟩)
    ((List.nodup_finRange 15).map fun _ _ h => FW.q.inj h) hPp
  rw [eq_permM_of_mem_listProds_cnot (fun k hk => let ⟨_, _, h⟩ := mem_encC hk; ⟨_, _, h⟩) hPC]
    at hEncS ⊢
  rw [eq_permM_of_mem_listProds_cnot (fun k hk => let ⟨_, _, h⟩ := mem_rmDec hk; ⟨_, _, h⟩) hPdec]
  unfold rmSyn at hPs
  obtain ⟨Q₁, hQ₁, Pe, hPe, rfl⟩ := mem_listProds_append (F₁ := ∅) (F₂ := ∅)
    (fun _ _ => Iff.rfl) (fun _ _ => by simp) hPs
  obtain ⟨Q₂, hQ₂, Pc, hPc, rfl⟩ := mem_listProds_append (F₁ := ∅) (F₂ := ∅)
    (fun _ _ => Iff.rfl) (fun _ _ => by simp) hQ₁
  obtain ⟨P₄, hP₄, Pr, hPr, rfl⟩ := mem_listProds_append (F₁ := ∅) (F₂ := ∅)
    (fun _ _ => Iff.rfl) (fun _ _ => by simp) hQ₂
  rw [show ((List.finRange 4).map fun k => WLoc.had (FW.q (synQ k))) =
    ((List.finRange 4).map fun k => FW.q (synQ k)).map WLoc.had by rw [List.map_map]; rfl] at hP₄
  have hgf : ∀ σ, listMap rmDec (listMap encC σ) = σ := by
    intro σ
    rw [listMap_eq_withQ (fun k hk => mem_encC hk), listMap_eq_withQ (fun k hk => mem_rmDec hk)]
    have e₁ : ∀ v, qv (withQ σ v) = v := fun v => rfl
    have e₂ : ∀ v v', withQ (withQ σ v) v' = withQ σ v' := fun v v' => by
      funext w
      cases w <;> rfl
    rw [e₁, e₂, qcnots_rmDec_encC, withQ_qv]
  have core : ∀ b : F2, ∃ R' : Matrix (FW → F2) (FW → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : FW => F2) R' (univ.erase FW.out) ∧
      Pe * (Pc * (Pr * P₄)) * (DepthOne.permM (listMap rmDec) * (ddT univ (Pi.single i₀ b) *
        (DepthOne.permM (listMap encC) * (Ph * Pp)))) =
        eraseOp {FW.out} (tState FW.out) (labOf {FW.out} x) * R' := by
    intro b
    obtain ⟨R', hR', hE⟩ := outForm_tail (outForm_had hx hPh hP₄ i₀ b) hPr hPc hPe
    refine ⟨R', hR', ?_⟩
    have hm : ∀ (d : (FW → F2) → ℂ) (Z : Matrix (FW → F2) (FW → F2) ℂ),
        DepthOne.permM (listMap rmDec) * (diagonal d * (DepthOne.permM (listMap encC) * Z)) =
          diagonal (d ∘ listMap encC) * Z := fun d Z => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permM_mul_diagonal_mul_permM hgf]
    rw [← hE, ddT, hm]
    simp only [Matrix.mul_assoc]
    rfl
  obtain ⟨R'₀, hR'₀, h₀⟩ := core 0
  obtain ⟨R'₁, hR'₁, h₁⟩ := core 1
  rw [Pi.single_zero] at h₀
  have hsub : mcS ⊆ univ.erase FW.out := by
    simp only [mcS, Finset.subset_iff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_erase, and_true]
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp [FW.out]
  have hc₀ : R₀ * (DepthOne.permM (listMap encC) * (Ph * Pp)) =
      DepthOne.permM (listMap encC) * (Ph * Pp) * R₀ := hR₀.commute_of_disjoint hEncS hdis
  have hc₁ : R₁ * (DepthOne.permM (listMap encC) * (Ph * Pp)) =
      DepthOne.permM (listMap encC) * (Ph * Pp) * R₁ := hR₁.commute_of_disjoint hEncS hdis
  refine ⟨labOf {FW.out} x, R'₀ * R₀ + R'₁ * R₁,
    (hR'₀.mul (hR₀.mono hsub)).add (hR'₁.mul (hR₁.mono hsub)), ?_⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc _ R'₀, ← Matrix.mul_assoc _ R'₁, ← h₀, ← h₁,
    Matrix.add_mul, Matrix.mul_assoc _ R₀, Matrix.mul_assoc _ R₁, hc₀, hc₁]
  simp only [Matrix.mul_add, Matrix.mul_assoc]

end MFGad

end HilbertMB
