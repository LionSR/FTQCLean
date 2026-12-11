/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftKit

/-!
# The lifting step of Lemma 15.7: binary symplectic paths through the Steane gadgets

`FTQCLean.FT.Tower.CoherentCliffordLiftKit` reduces Theorem 15.5 for every Clifford circuit to the
binary lifting step `QCoh.LiftSymp`. This file constructs the binary symplectic paths
(`QCoh.SPath`) through each gadget of `FT(C)`: the verified ancilla `P0` and its encoders, the
coupling gadget (Steane measurement, and each half of the EC gadget), the preparation gadget, the
transversal gadgets, and the EC gadget with a change of representative.

## Model

A frame is a pair of bit vectors `(x, z)` on the qubits; on the qubits `B × Fin 7` of `FT(C)`, a
block `b` carries two words (`QCoh.setB`). The encoded frame of a logical Pauli operator with bits
`(x, z)` is `(x · u, z · u)` on the data block for a Hamming codeword `u` of odd parity, here a
line of the Fano plane (`QCoh.line`). A path avoids a location by carrying the trivial frame on its
qubits there.

## Main statements

* `QCoh.spath_congr`, `QCoh.sstep_local`, `QCoh.spath_par` (**locations with disjoint qubits**
  are traversed in parallel), `QCoh.spath_swp` (**duality**: exchanging the bits `x` and `z` and
  the bases, for programs without phase gates).
* `QCoh.enc7_x`, `QCoh.enc7_z` (kernel `decide`): the nine `CNOT`s of the encoder of `|0̄⟩` map
  the restriction of a simplex word (of a Hamming codeword) to the sources `0, 1, 3` (to the
  targets `2, 4, 5, 6`) to the word itself.
* `QCoh.p0_spath` (**the verified ancilla `P0`**): a path through `P0` from the trivial frame of
  its ancillas to an `X` simplex word `s` and a `Z` codeword `u` on its output copy, sourced from
  one of its three encoders, flipping both comparisons by `s`, and avoiding every location whose
  qubits these words miss.
* `QCoh.meas_spath`, `QCoh.ech_spath`, `QCoh.prep_spath`: the coupling gadget of a measurement,
  the half of an EC gadget (with an injected simplex word), the preparation gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 12.3 (Steane error correction), Section 13.1.2 (the Steane
code), Section 14.5.2 (the verified ancillas).
-/

open Finset

namespace QCoh

open CSSTower HTower STower

/-- A binary frame: the bits `x` and `z` of a Pauli operator. -/
abbrev Fr (X : Type) : Type := (X → F2) × (X → F2)

/-! ### Generic tools for binary symplectic paths -/

section Generic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **A path depends only on the flips of its own locations.** -/
theorem spath_congr (β h p : L → Bool) (A : Finset L) :
    ∀ (P : List (L × Op Q)) (w w' : Fr Q) (F G : L → Bool),
      SPath β h p A P w w' F → (∀ y ∈ P, F y.1 = G y.1) → SPath β h p A P w w' G
  | [], _, _, _, _, h1, _ => h1
  | y :: P, w, w', F, G, h1, hFG => by
    unfold SPath at h1 ⊢
    have hP : ∀ z ∈ P, F z.1 = G z.1 := fun z hz => hFG z (List.mem_cons_of_mem _ hz)
    have hy := hFG y List.mem_cons_self
    by_cases hA : y.1 ∈ A
    · simp only [hA, ↓reduceIte] at h1 ⊢
      exact ⟨hy ▸ h1.1, h1.2.1, spath_congr β h p A P w w' F G h1.2.2 hP⟩
    · simp only [hA, ↓reduceIte] at h1 ⊢
      obtain ⟨w₁, hs, hr⟩ := h1
      exact ⟨w₁, hy ▸ hs, spath_congr β h p A P w₁ w' F G hr hP⟩

/-- Paths compose, with the flips of each part. -/
theorem spath_append_of (β h p : L → Bool) (A : Finset L) {P P' : List (L × Op Q)}
    {w w' w'' : Fr Q} {F₁ F₂ F : L → Bool} (h1 : SPath β h p A P w w' F₁)
    (h2 : SPath β h p A P' w' w'' F₂) (e1 : ∀ y ∈ P, F₁ y.1 = F y.1)
    (e2 : ∀ y ∈ P', F₂ y.1 = F y.1) : SPath β h p A (P ++ P') w w'' F :=
  spath_append β h p A F P P' w w' w'' (spath_congr β h p A P w w' F₁ F h1 e1)
    (spath_congr β h p A P' w' w'' F₂ F h2 e2)

/-- A location of a path changes only its qubits. -/
theorem sstep_local {β h p : Bool} {op : Op Q} {w v w2 v2 : Fr Q} {a : Bool}
    (hs : SStep β h p op w v a) (hw : ∀ x ∈ opSupp op, w2.1 x = w.1 x ∧ w2.2 x = w.2 x)
    (hv : ∀ x ∈ opSupp op, v2.1 x = v.1 x ∧ v2.2 x = v.2 x)
    (ho : ∀ x ∉ opSupp op, v2.1 x = w2.1 x ∧ v2.2 x = w2.2 x) : SStep β h p op w2 v2 a := by
  cases op with
  | prep q =>
    obtain ⟨ha, -, hc⟩ := hs
    have hq : q ∈ opSupp (Op.prep q) := by simp [opSupp]
    refine ⟨?_, fun j hj => ho j (by simpa [opSupp] using hj), ?_⟩
    · rw [ha, (hw q hq).1, (hw q hq).2]
    · rw [(hv q hq).1, (hv q hq).2]
      exact hc
  | meas q =>
    obtain ⟨ha, -, hc⟩ := hs
    have hq : q ∈ opSupp (Op.meas q) := by simp [opSupp]
    refine ⟨?_, fun j hj => ho j (by simpa [opSupp] using hj), ?_⟩
    · rw [ha, (hw q hq).1, (hw q hq).2]
    · rw [(hv q hq).1, (hv q hq).2, (hw q hq).1, (hw q hq).2]
      exact hc
  | cnot c t hct =>
    obtain ⟨ha, rfl⟩ := hs
    refine ⟨ha, ?_⟩
    have hc : c ∈ opSupp (Op.cnot c t hct) := by simp [opSupp]
    have ht : t ∈ opSupp (Op.cnot c t hct) := by simp [opSupp]
    obtain ⟨wc1, wc2⟩ := hw c hc
    obtain ⟨wt1, wt2⟩ := hw t ht
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · by_cases hx : x ∈ opSupp (Op.cnot c t hct)
      · rw [(hv x hx).1]
        simp only [opSupp, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> cases β <;>
          simp [cxz, Function.update_apply, wc1, wt1, wc2, wt2]
      · rw [(ho x hx).1]
        simp only [opSupp, mem_insert, mem_singleton, not_or] at hx
        cases β <;> simp [cxz, hx.1, hx.2]
    · by_cases hx : x ∈ opSupp (Op.cnot c t hct)
      · rw [(hv x hx).2]
        simp only [opSupp, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> cases β <;>
          simp [cxz, Function.update_apply, wc1, wt1, wc2, wt2]
      · rw [(ho x hx).2]
        simp only [opSupp, mem_insert, mem_singleton, not_or] at hx
        cases β <;> simp [cxz, hx.1, hx.2]
  | wait q =>
    obtain ⟨ha, rfl⟩ := hs
    refine ⟨ha, ?_⟩
    have hq : q ∈ opSupp (Op.wait q) := by simp [opSupp]
    obtain ⟨wq1, wq2⟩ := hw q hq
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · by_cases hx : x = q
      · subst hx
        rw [(hv x hq).1]
        cases p <;> cases h <;> simp [sxz, hxz, wq1, wq2]
      · rw [(ho x (by simpa [opSupp] using hx)).1]
        cases p <;> cases h <;> simp [sxz, hxz, hx]
    · by_cases hx : x = q
      · subst hx
        rw [(hv x hq).2]
        cases p <;> cases h <;> simp [sxz, hxz, wq1, wq2]
      · rw [(ho x (by simpa [opSupp] using hx)).2]
        cases p <;> cases h <;> simp [sxz, hxz, hx]

/-- The frame `v` on the qubits of `S`, `w` elsewhere. -/
def patch (S : Finset Q) (v w : Fr Q) : Fr Q :=
  (fun x => if x ∈ S then v.1 x else w.1 x, fun x => if x ∈ S then v.2 x else w.2 x)

/-- The condition of a location in a parallel path from `w` to `w'`. -/
def ParOK (β h p : L → Bool) (A : Finset L) (F : L → Bool) (w w' : Fr Q) (y : L × Op Q) :
    Prop :=
  (y.1 ∈ A → F y.1 = false ∧ ZeroOn w y.2 ∧
    ∀ x ∈ opSupp y.2, w'.1 x = w.1 x ∧ w'.2 x = w.2 x) ∧
  (y.1 ∉ A → SStep (β y.1) (h y.1) (p y.1) y.2 w (patch (opSupp y.2) w' w) (F y.1))

/-- **Locations with pairwise disjoint qubits are traversed in parallel**: a path from `w` to `w'`
exists if every location is a step from `w` to `w'` on its own qubits (or is avoided where the
frame is trivial and does not change), and `w'` agrees with `w` off the qubits of the program. -/
theorem spath_par (β h p : L → Bool) (A : Finset L) (F : L → Bool) :
    ∀ (P : List (L × Op Q)) (w w' : Fr Q),
      P.Pairwise (fun y z => Disjoint (opSupp y.2) (opSupp z.2)) →
      (∀ x, (∀ y ∈ P, x ∉ opSupp y.2) → w'.1 x = w.1 x ∧ w'.2 x = w.2 x) →
      (∀ y ∈ P, ParOK β h p A F w w' y) → SPath β h p A P w w' F
  | [], w, w', _, hout, _ => by
    change w' = w
    exact Prod.ext (funext fun x => (hout x (by simp)).1) (funext fun x => (hout x (by simp)).2)
  | y :: P, w, w', hdis, hout, hok => by
    rw [List.pairwise_cons] at hdis
    unfold SPath
    have hy := hok y List.mem_cons_self
    by_cases hA : y.1 ∈ A
    · simp only [hA, ↓reduceIte]
      obtain ⟨hF, hz, hw'⟩ := hy.1 hA
      refine ⟨hF, hz, spath_par β h p A F P w w' hdis.2 (fun x hx => ?_)
        fun z hz => hok z (List.mem_cons_of_mem _ hz)⟩
      by_cases hxy : x ∈ opSupp y.2
      · exact hw' x hxy
      · exact hout x fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hxy
          · exact hx z hz
    · simp only [hA, ↓reduceIte]
      set w₁ := patch (opSupp y.2) w' w
      refine ⟨w₁, hy.2 hA, spath_par β h p A F P w₁ w' hdis.2 (fun x hx => ?_) fun z hz => ?_⟩
      · by_cases hxy : x ∈ opSupp y.2
        · simp [w₁, patch, hxy]
        · have := hout x fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hxy
            · exact hx z hz
          simpa [w₁, patch, hxy] using this
      · have hd := hdis.1 z hz
        have hagree : ∀ x ∈ opSupp z.2, w₁.1 x = w.1 x ∧ w₁.2 x = w.2 x := fun x hx => by
          have : x ∉ opSupp y.2 := fun h' => disjoint_left.mp hd h' hx
          simp [w₁, patch, this]
        have hz' := hok z (List.mem_cons_of_mem _ hz)
        refine ⟨fun hzA => ?_, fun hzA => ?_⟩
        · obtain ⟨hF, hzero, hw'⟩ := hz'.1 hzA
          refine ⟨hF, fun x hx => ?_, fun x hx => ?_⟩
          · rw [(hagree x hx).1, (hagree x hx).2]
            exact hzero x hx
          · rw [(hagree x hx).1, (hagree x hx).2]
            exact hw' x hx
        · refine sstep_local (hz'.2 hzA) hagree (fun x hx => by simp [patch, hx])
            fun x hx => by simp [patch, hx]

/-- Exchange of the bits `x` and `z`. -/
def swp (w : Fr Q) : Fr Q := (w.2, w.1)

omit [DecidableEq Q] in
@[simp] theorem swp_swp (w : Fr Q) : swp (swp w) = w := rfl

theorem swp_cxz (c t : Q) (w : Fr Q) : swp (cxz c t w) = cxz t c (swp w) := rfl

theorem swp_hxz (q : Q) (w : Fr Q) : swp (hxz q w) = hxz q (swp w) := rfl

/-- **Duality of a step without phase gate**: exchanging the bits `x`, `z` and the basis. -/
theorem sstep_swp {β h : Bool} {op : Op Q} {w v : Fr Q} {a : Bool}
    (hs : SStep β h false op w v a) : SStep (!β) h false op (swp w) (swp v) a := by
  cases op with
  | prep q =>
    obtain ⟨ha, ho, hc⟩ := hs
    refine ⟨?_, fun j hj => ⟨(ho j hj).2, (ho j hj).1⟩, ?_⟩
    · rw [ha]; cases β <;> rfl
    · cases β <;> exact hc
  | meas q =>
    obtain ⟨ha, ho, hc⟩ := hs
    refine ⟨?_, fun j hj => ⟨(ho j hj).2, (ho j hj).1⟩, ?_⟩
    · rw [ha]; cases β <;> rfl
    · cases β <;> exact hc
  | cnot c t hct =>
    obtain ⟨ha, rfl⟩ := hs
    refine ⟨ha, ?_⟩
    cases β <;> rfl
  | wait q =>
    obtain ⟨ha, rfl⟩ := hs
    refine ⟨ha, ?_⟩
    cases h <;> rfl

/-- **Duality of a path without phase gates.** -/
theorem spath_swp (β h p : L → Bool) (A : Finset L) (F : L → Bool) :
    ∀ (P : List (L × Op Q)) (w w' : Fr Q), (∀ y ∈ P, p y.1 = false) →
      SPath β h p A P w w' F → SPath (fun l => !β l) h p A P (swp w) (swp w') F
  | [], w, w', _, h1 => by
    change w' = w at h1
    subst h1
    rfl
  | y :: P, w, w', hp, h1 => by
    unfold SPath at h1 ⊢
    have hP : ∀ z ∈ P, p z.1 = false := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    by_cases hA : y.1 ∈ A
    · simp only [hA, ↓reduceIte] at h1 ⊢
      exact ⟨h1.1, fun q hq => ⟨(h1.2.1 q hq).2, (h1.2.1 q hq).1⟩,
        spath_swp β h p A F P w w' hP h1.2.2⟩
    · simp only [hA, ↓reduceIte] at h1 ⊢
      obtain ⟨w₁, hs, hr⟩ := h1
      rw [hp y List.mem_cons_self] at hs ⊢
      exact ⟨swp w₁, sstep_swp hs, spath_swp β h p A F P w₁ w' hP hr⟩

end Generic

/-! ### Words on blocks -/

/-- A word on a block, with bits in `F2`. -/
abbrev V7 : Type := Fin 7 → F2

/-- The Boolean word of a word. -/
def wb (s : V7) : W7 := fun i => boolOf (s i)

section Blocks

variable {B : Type} [DecidableEq B]

/-- **The frame `w` with the words `u` (bits `x`) and `v` (bits `z`) on the block `b`.** -/
def setB (w : Fr (B × Fin 7)) (b : B) (u v : V7) : Fr (B × Fin 7) :=
  (fun x => if x.1 = b then u x.2 else w.1 x, fun x => if x.1 = b then v x.2 else w.2 x)

theorem setB_fst (w : Fr (B × Fin 7)) (b : B) (u v : V7) (x : B × Fin 7) :
    (setB w b u v).1 x = if x.1 = b then u x.2 else w.1 x := rfl

theorem setB_snd (w : Fr (B × Fin 7)) (b : B) (u v : V7) (x : B × Fin 7) :
    (setB w b u v).2 x = if x.1 = b then v x.2 else w.2 x := rfl

theorem setB_setB (w : Fr (B × Fin 7)) (b : B) (u v u' v' : V7) :
    setB (setB w b u v) b u' v' = setB w b u' v' := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
    simp only [setB_fst, setB_snd] <;> split_ifs <;> rfl

theorem setB_self (w : Fr (B × Fin 7)) (b : B) :
    setB w b (fun i => w.1 (b, i)) (fun i => w.2 (b, i)) = w := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> rcases x with ⟨b', i⟩ <;>
    simp only [setB_fst, setB_snd] <;> split_ifs with h <;> simp_all

/-- The block `b` of `w` is trivial. -/
def BZero (w : Fr (B × Fin 7)) (b : B) : Prop :=
  ∀ i, w.1 (b, i) = 0 ∧ w.2 (b, i) = 0

theorem setB_of_bzero {w : Fr (B × Fin 7)} {b : B} (h : BZero w b) : setB w b 0 0 = w := by
  conv_rhs => rw [← setB_self w b]
  congr 1 <;> funext i
  · exact (h i).1.symm
  · exact (h i).2.symm

end Blocks

/-! ### The encoder of `|0̄⟩` -/

/-- The sources `0`, `1`, `3` of the encoder, prepared in `|+⟩`. -/
def srcs (i : Fin 7) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 3)

theorem encBasis_inl (i : Fin 7) : encBasis (Sum.inl i) = srcs i := rfl

/-- The `x` bits after the nine `CNOT`s of the encoder. -/
def encX (x : V7) : V7 :=
  (List.finRange 9).foldl (fun x j => Function.update x (tgt j) (x (tgt j) + x (src j))) x

/-- The `z` bits after the nine `CNOT`s of the encoder. -/
def encZ (z : V7) : V7 :=
  (List.finRange 9).foldl (fun z j => Function.update z (src j) (z (src j) + z (tgt j))) z

/-- The `x` bits prepared by the encoder for the simplex word `s`: `s` on the sources. -/
def patX (s : V7) : V7 := fun i => if srcs i then s i else 0

/-- The `z` bits prepared by the encoder for the codeword `u`: `u` off the sources. -/
def patZ (u : V7) : V7 := fun i => if srcs i then 0 else u i

theorem syn_wb_zero : syn (wb 0) = 0 := by decide

/-- **The encoder spreads the restriction of a simplex word to the sources into the word.** -/
theorem enc7_x : ∀ s : V7, Exact (wb s) false → encX (patX s) = s := by
  decide +kernel

/-- **The encoder spreads the restriction of a Hamming codeword off the sources into the word.**
-/
theorem enc7_z : ∀ u : V7, syn (wb u) = 0 → encZ (patZ u) = u := by
  decide +kernel

/-! ### Transversal pieces -/

section Trans

variable {B L : Type} [DecidableEq B] [DecidableEq L] (β h p : L → Bool) (A : Finset L)
  (F : L → Bool)

omit [DecidableEq L] in
theorem pairwise_pos (P : Fin 7 → L × Op (B × Fin 7))
    (hP : ∀ i, ∀ x ∈ opSupp (P i).2, x.2 = i) :
    ((List.finRange 7).map P).Pairwise (fun y z => Disjoint (opSupp y.2) (opSupp z.2)) := by
  rw [List.pairwise_map]
  exact (List.nodup_finRange 7).imp fun {i j} hij => disjoint_left.mpr fun x hx hx' =>
    hij ((hP i x hx).symm.trans (hP j x hx'))

theorem setB_apply_ne {w : Fr (B × Fin 7)} {b : B} {u v : V7} {x : B × Fin 7} (h : x.1 ≠ b) :
    (setB w b u v).1 x = w.1 x ∧ (setB w b u v).2 x = w.2 x := by
  simp [setB, h]

/-- **Transversal preparations of a block** with the bases `bas`, to the words `x`, `z`. -/
theorem spath_tprep (b : B) (lab : Fin 7 → L) (bas : Fin 7 → Bool)
    (hβ : ∀ i, β (lab i) = bas i) (w : Fr (B × Fin 7)) (x z : V7)
    (hx : ∀ i, bas i = false → x i = 0) (hz : ∀ i, bas i = true → z i = 0)
    (hF : ∀ i, F (lab i) = boolOf (if bas i then w.2 (b, i) else w.1 (b, i)))
    (hA : ∀ i, lab i ∈ A → w.1 (b, i) = 0 ∧ w.2 (b, i) = 0 ∧ x i = 0 ∧ z i = 0) :
    SPath β h p A ((List.finRange 7).map fun i => (lab i, Op.prep (b, i))) w (setB w b x z) F := by
  refine spath_par β h p A F _ w _ (pairwise_pos _ fun i y hy => by simp_all [opSupp])
    (fun y hy => ?_) fun y hy => ?_
  · refine setB_apply_ne fun hb => hy (lab y.2, Op.prep (b, y.2)) (by simp) ?_
    simp [opSupp, ← hb]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    refine ⟨fun hA' => ?_, fun _ => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hA i hA'
      refine ⟨by rw [hF i, h1, h2]; split_ifs <;> rfl, fun q hq => ?_, fun q hq => ?_⟩
      · simp only [opSupp, mem_singleton] at hq
        subst hq
        exact ⟨h1, h2⟩
      · simp only [opSupp, mem_singleton] at hq
        subst hq
        simp [setB, h1, h2, h3, h4]
    · refine ⟨by rw [hβ, hF], fun j hj => ?_, ?_⟩
      · simp [patch, opSupp, hj]
      · rw [hβ]
        cases hb : bas i
        · simp [patch, opSupp, setB, hx i hb]
        · simp [patch, opSupp, setB, hz i hb]

/-- **A transversal measurement** keeps the frame and flips the cells by the measured bits. -/
theorem spath_tmeas (b : B) (lab : Fin 7 → L) (d : Bool) (hβ : ∀ i, β (lab i) = d)
    (w : Fr (B × Fin 7)) (hF : ∀ i, F (lab i) = boolOf (if d then w.2 (b, i) else w.1 (b, i)))
    (hA : ∀ i, lab i ∈ A → w.1 (b, i) = 0 ∧ w.2 (b, i) = 0) :
    SPath β h p A ((List.finRange 7).map fun i => (lab i, Op.meas (b, i))) w w F := by
  refine spath_par β h p A F _ w _ (pairwise_pos _ fun i y hy => by simp_all [opSupp])
    (fun y _ => ⟨rfl, rfl⟩) fun y hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
  refine ⟨fun hA' => ?_, fun _ => ?_⟩
  · obtain ⟨h1, h2⟩ := hA i hA'
    refine ⟨by rw [hF i, h1, h2]; split_ifs <;> rfl, fun q hq => ?_, fun q _ => ⟨rfl, rfl⟩⟩
    simp only [opSupp, mem_singleton] at hq
    subst hq
    exact ⟨h1, h2⟩
  · refine ⟨by rw [hβ, hF], fun j hj => by simp [patch, opSupp], ?_⟩
    rw [hβ]
    cases d <;> simp [patch, opSupp]

/-- The frame after a transversal `CNOT` from the block `a` to the block `c`
(`d = false`), or from `c` to `a` (`d = true`). -/
def tcx (d : Bool) (a c : B) (w : Fr (B × Fin 7)) : Fr (B × Fin 7) :=
  if d then
    setB (setB w a (fun i => w.1 (a, i) + w.1 (c, i)) (fun i => w.2 (a, i))) c
      (fun i => w.1 (c, i)) (fun i => w.2 (c, i) + w.2 (a, i))
  else
    setB (setB w a (fun i => w.1 (a, i)) (fun i => w.2 (a, i) + w.2 (c, i))) c
      (fun i => w.1 (c, i) + w.1 (a, i)) (fun i => w.2 (c, i))

/-- **A transversal `CNOT`** between two blocks. -/
theorem spath_tcnot (a c : B) (hac : a ≠ c) (hne : ∀ i : Fin 7, (a, i) ≠ (c, i)) (lab : Fin 7 → L)
    (d : Bool) (hβ : ∀ i, β (lab i) = d) (hF : ∀ i, F (lab i) = false) (w : Fr (B × Fin 7))
    (hA : ∀ i, lab i ∈ A →
      w.1 (a, i) = 0 ∧ w.2 (a, i) = 0 ∧ w.1 (c, i) = 0 ∧ w.2 (c, i) = 0) :
    SPath β h p A ((List.finRange 7).map fun i => (lab i, Op.cnot (a, i) (c, i) (hne i))) w
      (tcx d a c w) F := by
  have hca : c ≠ a := Ne.symm hac
  refine spath_par β h p A F _ w _ (pairwise_pos _ fun i y hy => by
    simp only [opSupp, mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> rfl)
    (fun y hy => ?_) fun y hy => ?_
  · have h1 : y.1 ≠ a := fun e => hy (lab y.2, Op.cnot (a, y.2) (c, y.2) (hne y.2)) (by simp)
      (by simp [opSupp, ← e])
    have h2 : y.1 ≠ c := fun e => hy (lab y.2, Op.cnot (a, y.2) (c, y.2) (hne y.2)) (by simp)
      (by simp [opSupp, ← e])
    cases d <;> simp [tcx, setB, h1, h2]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    refine ⟨fun hA' => ?_, fun _ => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hA i hA'
      refine ⟨hF i, fun q hq => ?_, fun q hq => ?_⟩ <;>
        simp only [opSupp, mem_insert, mem_singleton] at hq <;> rcases hq with rfl | rfl <;>
        cases d <;> simp [tcx, setB, h1, h2, h3, h4, hac]
    · refine ⟨hF i, ?_⟩
      rw [hβ]
      clear hA hF hβ
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> obtain ⟨b, j⟩ := x <;>
        by_cases hj : j = i <;> by_cases hb : b = a <;> by_cases hb' : b = c <;>
        cases d <;> simp [patch, opSupp, cxz, tcx, setB, hj, hb, hb', hac, hca]

/-- **The nine `CNOT`s of an encoder on the block `b`** (none avoided): the encoder map on the
words of the block. -/
theorem spath_encC (b : B) (lab : Fin 9 → L) (hA : ∀ j, lab j ∉ A)
    (hβ : ∀ j, β (lab j) = false) (hF : ∀ j, F (lab j) = false) :
    ∀ (js : List (Fin 9)) (w : Fr (B × Fin 7)),
      SPath β h p A (js.map fun j => (lab j, Op.cnot (b, src j) (b, tgt j)
          fun e => src_ne_tgt j (congrArg Prod.snd e))) w
        (setB w b (js.foldl (fun x j => Function.update x (tgt j) (x (tgt j) + x (src j)))
            fun i => w.1 (b, i))
          (js.foldl (fun z j => Function.update z (src j) (z (src j) + z (tgt j)))
            fun i => w.2 (b, i))) F
  | [], w => by
    change setB w b (fun i => w.1 (b, i)) (fun i => w.2 (b, i)) = w
    exact setB_self w b
  | j :: js, w => by
    rw [List.map_cons]
    unfold SPath
    simp only [hA j, ↓reduceIte]
    set w₁ := cxz (b, src j) (b, tgt j) w
    refine ⟨w₁, ⟨hF j, by rw [hβ j]; rfl⟩, ?_⟩
    have ih := spath_encC b lab hA hβ hF js w₁
    have hst := src_ne_tgt j
    have e1 : (fun i => w₁.1 (b, i)) =
        Function.update (fun i => w.1 (b, i)) (tgt j) (w.1 (b, tgt j) + w.1 (b, src j)) := by
      funext i
      by_cases hi : i = tgt j
      · subst hi; simp [w₁, cxz]
      · simp [w₁, cxz, hi]
    have e2 : (fun i => w₁.2 (b, i)) =
        Function.update (fun i => w.2 (b, i)) (src j) (w.2 (b, src j) + w.2 (b, tgt j)) := by
      funext i
      by_cases hi : i = src j
      · subst hi; simp [w₁, cxz]
      · simp [w₁, cxz, hi]
    have e3 : ∀ u v : V7, setB w₁ b u v = setB w b u v := fun u v => by
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> obtain ⟨b', i⟩ := x <;>
        by_cases hb : b' = b <;> simp [setB, w₁, cxz, Function.update_apply, hb]
    rw [e1, e2, e3] at ih
    simpa only [List.foldl_cons] using ih

/-- **The encoder of `|0̄⟩` on the copy `c`** from any frame of the block to the simplex word `s`
(bits `x`) and the Hamming codeword `u` (bits `z`). An avoided preparation needs trivial bits
before it and trivial words at its position; an avoided `CNOT` needs `s = u = 0`. -/
theorem spath_enc {blk : Fin 3 → B} (hblk : Function.Injective blk) (c : Fin 3)
    (lab : EncLoc → L) (hβ : ∀ e, β (lab e) = encBasis e) (w : Fr (B × Fin 7)) (s u : V7)
    (hs : Exact (wb s) false) (hu : syn (wb u) = 0)
    (hFp : ∀ i, F (lab (Sum.inl i)) =
      boolOf (if srcs i then w.2 (blk c, i) else w.1 (blk c, i)))
    (hFc : ∀ j, F (lab (Sum.inr j)) = false)
    (hAp : ∀ i, lab (Sum.inl i) ∈ A →
      w.1 (blk c, i) = 0 ∧ w.2 (blk c, i) = 0 ∧ s i = 0 ∧ u i = 0)
    (hAc : ∀ j, lab (Sum.inr j) ∈ A → s = 0 ∧ u = 0) :
    SPath β h p A (encLabels.map fun e => (lab e, pOp blk hblk (Sum.inl (c, e)))) w
      (setB w (blk c) s u) F := by
  have hsplit : encLabels.map (fun e => (lab e, pOp blk hblk (Sum.inl (c, e)))) =
      (List.finRange 7).map (fun i => (lab (Sum.inl i), Op.prep (blk c, i))) ++
        (List.finRange 9).map (fun j => (lab (Sum.inr j), Op.cnot (blk c, src j) (blk c, tgt j)
          fun e => src_ne_tgt j (congrArg Prod.snd e))) := by
    simp only [encLabels, List.map_append, List.map_map]
    rfl
  rw [hsplit]
  set w₁ := setB w (blk c) (patX s) (patZ u)
  have h1 : SPath β h p A ((List.finRange 7).map fun i => (lab (Sum.inl i), Op.prep (blk c, i)))
      w w₁ F :=
    spath_tprep β h p A F (blk c) (fun i => lab (Sum.inl i)) srcs (fun i => hβ _) w _ _
      (fun i hi => by simp [patX, hi]) (fun i hi => by simp [patZ, hi]) hFp fun i hi => by
        obtain ⟨a1, a2, a3, a4⟩ := hAp i hi
        exact ⟨a1, a2, by simp [patX, a3], by simp [patZ, a4]⟩
  refine spath_append β h p A F _ _ w w₁ _ h1 ?_
  by_cases hz : s = 0 ∧ u = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have e : setB w (blk c) 0 0 = w₁ := by
      simp only [w₁]
      congr 1 <;> funext i <;> simp [patX, patZ]
    rw [e]
    refine spath_of_zero β h p A F _ w₁ (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
      intro q hq
      simp only [opSupp, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp [w₁, setB, patX, patZ]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
      exact hFc j
  · have hA : ∀ j, lab (Sum.inr j) ∉ A := fun j hj => hz (hAc j hj)
    have := spath_encC β h p A F (blk c) (fun j => lab (Sum.inr j)) hA (fun j => hβ _) hFc
      (List.finRange 9) w₁
    have ex : (fun i => w₁.1 (blk c, i)) = patX s := by funext i; simp [w₁, setB]
    have ez : (fun i => w₁.2 (blk c, i)) = patZ u := by funext i; simp [w₁, setB]
    rw [ex, ez] at this
    change SPath β h p A _ w₁ (setB w₁ (blk c) (encX (patX s)) (encZ (patZ u))) F at this
    rwa [enc7_x s hs, enc7_z u hu, setB_setB] at this

end Trans

/-! ### The verified ancilla `P0` -/

section P0

variable {B L : Type} [DecidableEq B] [DecidableEq L] (β h p : L → Bool) (A : Finset L)
  (F : L → Bool)

/-- **The flips of `P0`** on the path of `QCoh.p0_spath`: the preparations flip by the bits they
erase, the comparisons by the simplex word `s`. -/
def p0F (w : Fr (B × Fin 7)) (blk : Fin 3 → B) (s : V7) : PLoc → Bool
  | Sum.inl (c, Sum.inl i) => boolOf (if srcs i then w.2 (blk c, i) else w.1 (blk c, i))
  | Sum.inl (_, Sum.inr _) => false
  | Sum.inr (_, false, _) => false
  | Sum.inr (_, true, i) => boolOf (s i)

omit [DecidableEq B] [DecidableEq L] in
theorem pProg_split {blk : Fin 3 → B} (hblk : Function.Injective blk) (lab : PLoc → L) :
    pLabels.map (fun q => (lab q, pOp blk hblk q)) =
      encLabels.map (fun e => (lab (Sum.inl (0, e)), pOp blk hblk (Sum.inl (0, e)))) ++
      (encLabels.map (fun e => (lab (Sum.inl (1, e)), pOp blk hblk (Sum.inl (1, e)))) ++
      (encLabels.map (fun e => (lab (Sum.inl (2, e)), pOp blk hblk (Sum.inl (2, e)))) ++
      ((List.finRange 7).map (fun i => (lab (Sum.inr (0, false, i)),
        Op.cnot (blk 0, i) (blk 1, i) fun e => absurd (hblk (congrArg Prod.fst e)) (by decide)))
        ++
      ((List.finRange 7).map (fun i => (lab (Sum.inr (0, true, i)), Op.meas (blk 1, i))) ++
      ((List.finRange 7).map (fun i => (lab (Sum.inr (1, false, i)),
        Op.cnot (blk 0, i) (blk 2, i) fun e => absurd (hblk (congrArg Prod.fst e)) (by decide)))
        ++
      (List.finRange 7).map (fun i => (lab (Sum.inr (1, true, i)), Op.meas (blk 2, i)))))))) := by
  simp only [pLabels, cmpLabels, List.map_append, List.map_map, List.append_assoc]
  rfl

/-- **A path through the verified ancilla `P0`.** From any frame, the encoder of the copy `c`
prepares the word `uZ c` (bits `z`, a Hamming codeword), the encoder of the output copy `0` also
the simplex word `s` (bits `x`); the comparisons copy `s` into the copies `1`, `2` (flipping both
comparisons by `s`) and gather the words `uZ` on the output copy.
A location may be avoided where these words vanish at its position (a preparation also needs
trivial bits before it); a `CNOT` of an encoder only if its encoder prepares nothing. -/
theorem p0_spath {blk : Fin 3 → B} (hblk : Function.Injective blk) (lab : PLoc → L)
    (hβ : ∀ q, β (lab q) = p0Basis q) (w : Fr (B × Fin 7)) (s : V7) (uZ : Fin 3 → V7)
    (hs : Exact (wb s) false)
    (hu : ∀ c, syn (wb (uZ c)) = 0) (hF : ∀ q, F (lab q) = p0F w blk s q)
    (hAp : ∀ c i, lab (Sum.inl (c, Sum.inl i)) ∈ A →
      w.1 (blk c, i) = 0 ∧ w.2 (blk c, i) = 0 ∧ s i = 0 ∧ ∀ c', uZ c' i = 0)
    (hAc : ∀ c j, lab (Sum.inl (c, Sum.inr j)) ∈ A → (c = 0 → s = 0) ∧ uZ c = 0)
    (hAm : ∀ j b i, lab (Sum.inr (j, b, i)) ∈ A → s i = 0 ∧ ∀ c, uZ c i = 0) :
    SPath β h p A (pLabels.map fun q => (lab q, pOp blk hblk q)) w
      (setB (setB (setB w (blk 0) s (uZ 0 + uZ 1 + uZ 2)) (blk 1) s (uZ 1)) (blk 2) s (uZ 2))
      F := by
  have h01 : blk 0 ≠ blk 1 := fun e => absurd (hblk e) (by decide)
  have h02 : blk 0 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  have h12 : blk 1 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  rw [pProg_split hblk lab]
  set w₁ := setB w (blk 0) s (uZ 0)
  set w₂ := setB w₁ (blk 1) 0 (uZ 1)
  set w₃ := setB w₂ (blk 2) 0 (uZ 2)
  set w₄ := tcx false (blk 0) (blk 1) w₃
  set w₅ := tcx false (blk 0) (blk 2) w₄
  have r1 : ∀ c i, c ≠ 0 → w₁.1 (blk c, i) = w.1 (blk c, i) ∧ w₁.2 (blk c, i) = w.2 (blk c, i) :=
    fun c i hc => setB_apply_ne fun e => hc (hblk e)
  have r2 : ∀ i, w₂.1 (blk 2, i) = w.1 (blk 2, i) ∧ w₂.2 (blk 2, i) = w.2 (blk 2, i) := fun i => by
    simp [w₂, w₁, setB, h12.symm, h02.symm]
  have hpb : ∀ e, β (lab (Sum.inl (0, e))) = encBasis e ∧ β (lab (Sum.inl (1, e))) = encBasis e ∧
      β (lab (Sum.inl (2, e))) = encBasis e := fun e => ⟨hβ _, hβ _, hβ _⟩
  -- the three encoders
  have e0 := spath_enc β h p A F hblk 0 (fun e => lab (Sum.inl (0, e))) (fun e => (hpb e).1) w s
    (uZ 0) hs (hu 0) (fun i => hF _) (fun j => hF _) (fun i hi => by
      obtain ⟨a1, a2, a3, a4⟩ := hAp 0 i hi; exact ⟨a1, a2, a3, a4 0⟩)
    fun j hj => by obtain ⟨a1, a2⟩ := hAc 0 j hj; exact ⟨a1 rfl, a2⟩
  have f1 : ∀ i, F (lab (Sum.inl (1, Sum.inl i))) =
      boolOf (if srcs i then w₁.2 (blk 1, i) else w₁.1 (blk 1, i)) := fun i => by
    rw [hF, (r1 1 i (by decide)).1, (r1 1 i (by decide)).2]
    rfl
  have a1 : ∀ i, lab (Sum.inl (1, Sum.inl i)) ∈ A →
      w₁.1 (blk 1, i) = 0 ∧ w₁.2 (blk 1, i) = 0 ∧ (0 : V7) i = 0 ∧ uZ 1 i = 0 := fun i hi => by
    obtain ⟨a1, a2, -, a4⟩ := hAp 1 i hi
    exact ⟨(r1 1 i (by decide)).1.trans a1, (r1 1 i (by decide)).2.trans a2, rfl, a4 1⟩
  have e1 := spath_enc β h p A F hblk 1 (fun e => lab (Sum.inl (1, e))) (fun e => (hpb e).2.1) w₁ 0
    (uZ 1) (by decide) (hu 1) f1 (fun j => hF _) a1 fun j hj => ⟨rfl, (hAc 1 j hj).2⟩
  have f2 : ∀ i, F (lab (Sum.inl (2, Sum.inl i))) =
      boolOf (if srcs i then w₂.2 (blk 2, i) else w₂.1 (blk 2, i)) := fun i => by
    rw [hF, (r2 i).1, (r2 i).2]
    rfl
  have a2 : ∀ i, lab (Sum.inl (2, Sum.inl i)) ∈ A →
      w₂.1 (blk 2, i) = 0 ∧ w₂.2 (blk 2, i) = 0 ∧ (0 : V7) i = 0 ∧ uZ 2 i = 0 := fun i hi => by
    obtain ⟨a1, a2, -, a4⟩ := hAp 2 i hi
    exact ⟨(r2 i).1.trans a1, (r2 i).2.trans a2, rfl, a4 2⟩
  have e2 := spath_enc β h p A F hblk 2 (fun e => lab (Sum.inl (2, e))) (fun e => (hpb e).2.2) w₂
    0 (uZ 2) (by decide) (hu 2) f2 (fun j => hF _) a2 fun j hj => ⟨rfl, (hAc 2 j hj).2⟩
  -- the first comparison
  have v3 : ∀ i, w₃.1 (blk 0, i) = s i ∧ w₃.2 (blk 0, i) = uZ 0 i ∧ w₃.1 (blk 1, i) = 0 ∧
      w₃.2 (blk 1, i) = uZ 1 i ∧ w₃.1 (blk 2, i) = 0 ∧ w₃.2 (blk 2, i) = uZ 2 i := fun i => by
    simp [w₃, w₂, w₁, setB, h01, h02, h12]
  have c0 := spath_tcnot β h p A F (blk 0) (blk 1) h01
    (fun i e => absurd (hblk (congrArg Prod.fst e)) (by decide))
    (fun i => lab (Sum.inr (0, false, i))) false (fun i => hβ _) (fun i => hF _) w₃ fun i hi => by
      obtain ⟨a1, a2⟩ := hAm 0 false i hi
      obtain ⟨b1, b2, b3, b4, -, -⟩ := v3 i
      exact ⟨b1.trans a1, b2.trans (a2 0), b3, b4.trans (a2 1)⟩
  have v4 : ∀ i, w₄.1 (blk 0, i) = s i ∧ w₄.2 (blk 0, i) = uZ 0 i + uZ 1 i ∧
      w₄.1 (blk 1, i) = s i ∧ w₄.2 (blk 1, i) = uZ 1 i ∧ w₄.1 (blk 2, i) = 0 ∧
      w₄.2 (blk 2, i) = uZ 2 i := fun i => by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := v3 i
    simp [w₄, tcx, setB, h01, h02.symm, h12.symm, b1, b2, b3, b4, b5, b6]
  have m0 := spath_tmeas β h p A F (blk 1) (fun i => lab (Sum.inr (0, true, i))) false
    (fun i => hβ _) w₄ (fun i => by rw [hF]; simp [p0F, (v4 i).2.2.1]) fun i hi => by
      obtain ⟨a1, a2⟩ := hAm 0 true i hi
      exact ⟨(v4 i).2.2.1.trans a1, (v4 i).2.2.2.1.trans (a2 1)⟩
  -- the second comparison
  have c1 := spath_tcnot β h p A F (blk 0) (blk 2) h02
    (fun i e => absurd (hblk (congrArg Prod.fst e)) (by decide))
    (fun i => lab (Sum.inr (1, false, i))) false (fun i => hβ _) (fun i => hF _) w₄ fun i hi => by
      obtain ⟨a1, a2⟩ := hAm 1 false i hi
      obtain ⟨b1, b2, -, -, b5, b6⟩ := v4 i
      exact ⟨b1.trans a1, b2.trans (by rw [a2 0, a2 1, add_zero]), b5, b6.trans (a2 2)⟩
  have v5 : ∀ i, w₅.1 (blk 0, i) = s i ∧ w₅.2 (blk 0, i) = uZ 0 i + uZ 1 i + uZ 2 i ∧
      w₅.1 (blk 1, i) = s i ∧ w₅.2 (blk 1, i) = uZ 1 i ∧ w₅.1 (blk 2, i) = s i ∧
      w₅.2 (blk 2, i) = uZ 2 i := fun i => by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := v4 i
    simp [w₅, tcx, setB, h02, h12, h01.symm, b1, b2, b3, b4, b5, b6]
  have o5 : ∀ x : B × Fin 7, x.1 ≠ blk 0 → x.1 ≠ blk 1 → x.1 ≠ blk 2 →
      w₅.1 x = w.1 x ∧ w₅.2 x = w.2 x := fun x h0 h1 h2 => by
    simp [w₅, w₄, w₃, w₂, w₁, tcx, setB, h0, h1, h2]
  have m1 := spath_tmeas β h p A F (blk 2) (fun i => lab (Sum.inr (1, true, i))) false
    (fun i => hβ _) w₅ (fun i => by rw [hF]; simp [p0F, (v5 i).2.2.2.2.1]) fun i hi => by
      obtain ⟨a1, a2⟩ := hAm 1 true i hi
      exact ⟨(v5 i).2.2.2.2.1.trans a1, (v5 i).2.2.2.2.2.trans (a2 2)⟩
  have efin : w₅ = setB (setB (setB w (blk 0) s (uZ 0 + uZ 1 + uZ 2)) (blk 1) s (uZ 1)) (blk 2) s
      (uZ 2) := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> obtain ⟨b, i⟩ := x <;>
      by_cases hb0 : b = blk 0 <;> by_cases hb1 : b = blk 1 <;> by_cases hb2 : b = blk 2 <;>
      first
      | (subst hb0; simp [setB, h01, h02, (v5 i).1, (v5 i).2.1])
      | (subst hb1; simp [setB, h12, (v5 i).2.2.1, (v5 i).2.2.2.1])
      | (subst hb2; simp [setB, (v5 i).2.2.2.2.1, (v5 i).2.2.2.2.2])
      | simp [setB, hb0, hb1, hb2, o5 (b, i) hb0 hb1 hb2]
  rw [← efin]
  exact spath_append β h p A F _ _ _ _ _ e0 <| spath_append β h p A F _ _ _ _ _ e1 <|
    spath_append β h p A F _ _ _ _ _ e2 <| spath_append β h p A F _ _ _ _ _ c0 <|
    spath_append β h p A F _ _ _ _ _ m0 <| spath_append β h p A F _ _ _ _ _ c1 m1

omit [DecidableEq B] [DecidableEq L] in
theorem p0F_fresh {w : Fr (B × Fin 7)} {blk : Fin 3 → B} (hz : ∀ c, BZero w (blk c)) (q : PLoc) :
    p0F w blk 0 q = false := by
  rcases q with ⟨c, i | j⟩ | ⟨j, b, i⟩
  · simp [p0F, (hz c i).1, (hz c i).2, boolOf_zero]
  · rfl
  · cases b <;> rfl

end P0

/-! ### The gadgets -/

/-- The position of a label of a gadget, if it has one: every label but the `CNOT`s of the
encoders. -/
def hpos : HLoc → Option (Fin 7)
  | Sum.inl (Sum.inl (_, Sum.inl i)) => some i
  | Sum.inl (Sum.inl (_, Sum.inr _)) => none
  | Sum.inl (Sum.inr (_, _, i)) => some i
  | Sum.inr (_, i) => some i

theorem gProg_split {L' B' : Type} (lab : HLoc → L') (f : HLoc → Op B') :
    gProg lab f = pLabels.map (fun q => (lab (Sum.inl q), f (Sum.inl q))) ++
      ((List.finRange 7).map (fun i => (lab (Sum.inr (false, i)), f (Sum.inr (false, i)))) ++
        (List.finRange 7).map fun i => (lab (Sum.inr (true, i)), f (Sum.inr (true, i)))) := by
  simp only [gProg, hLabels, List.map_append, List.map_map, List.append_assoc]
  rfl

section Gadgets

variable {B L : Type} [DecidableEq B] [DecidableEq L] (β h p : L → Bool) (A : Finset L)
  (F : L → Bool)

/-- The flips of a coupling gadget measuring `Z` on the data block `d`: the `x` word of the block
on its transversal measurement. -/
def measF (w : Fr (B × Fin 7)) (d : B) : HLoc → Bool
  | Sum.inr (true, i) => boolOf (w.1 (d, i))
  | _ => false

/-- **The coupling gadget of a `Z` measurement** (`P0` ancilla, transversal `CNOT` from the data
block `d`, `Z` measurement of the ancilla), with the Hamming codeword `u` sourced from the
encoder `c₀` of `P0`: the data block keeps its `x` word, which flips the measurement, and its `z`
word changes by `u`. Every location with a position may be avoided where `u` and the data words
vanish; the `CNOT`s of the encoder `c₀` only if `u = 0`. -/
theorem meas_spath (d : B) {blk : Fin 3 → B} (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (lab : HLoc → L) (f : HLoc → Op (B × Fin 7))
    (hf1 : ∀ q, f (Sum.inl q) = pOp blk hblk q)
    (hf2 : ∀ i, f (Sum.inr (false, i)) =
      Op.cnot (d, i) (blk 0, i) fun e => hd 0 (congrArg Prod.fst e))
    (hf3 : ∀ i, f (Sum.inr (true, i)) = Op.meas (blk 0, i))
    (hβ : ∀ g, β (lab g) = hBasis false false g) (w : Fr (B × Fin 7)) (hz : ∀ c, BZero w (blk c))
    (c₀ : Fin 3) (u : V7) (hu : syn (wb u) = 0) (hF : ∀ g, F (lab g) = measF w d g)
    (hAe : ∀ j, lab (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∈ A → u = 0)
    (hAp : ∀ g i, hpos g = some i → lab g ∈ A → u i = 0 ∧ w.1 (d, i) = 0 ∧ w.2 (d, i) = 0) :
    ∃ w', SPath β h p A (gProg lab f) w w' F ∧ ∀ x : B × Fin 7, (∀ c, x.1 ≠ blk c) →
      w'.1 x = (setB w d (fun i => w.1 (d, i)) (fun i => w.2 (d, i) + u i)).1 x ∧
      w'.2 x = (setB w d (fun i => w.1 (d, i)) (fun i => w.2 (d, i) + u i)).2 x := by
  set uZ : Fin 3 → V7 := fun c => if c = c₀ then u else 0
  have hsum : uZ 0 + uZ 1 + uZ 2 = u := by
    funext i; simp only [uZ, Pi.add_apply]; fin_cases c₀ <;> simp
  have h0 := p0_spath β h p A F hblk (fun q => lab (Sum.inl q))
    (fun q => by rw [hβ]; simp [hBasis]) w 0 uZ
    (by decide) (fun c => by simp only [uZ]; split_ifs; exacts [hu, by decide])
    (fun q => by rw [hF, p0F_fresh hz]; rcases q with ⟨c, i | j⟩ | ⟨j, b, i⟩ <;> rfl)
    (fun c i hi => ⟨(hz c i).1, (hz c i).2, rfl, fun c' => by
      simp only [uZ]; split_ifs
      · exact (hAp _ i rfl hi).1
      · rfl⟩)
    (fun c j hj => ⟨fun _ => rfl, by
      simp only [uZ]; split_ifs with hc
      · subst hc; exact hAe j hj
      · rfl⟩)
    fun j b i hi => ⟨rfl, fun c => by
      simp only [uZ]; split_ifs
      · exact (hAp _ i rfl hi).1
      · rfl⟩
  rw [hsum] at h0
  set w₁ := setB (setB (setB w (blk 0) 0 u) (blk 1) 0 (uZ 1)) (blk 2) 0 (uZ 2)
  have h01 : blk 0 ≠ blk 1 := fun e => absurd (hblk e) (by decide)
  have h02 : blk 0 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  have v1 : ∀ i, w₁.1 (d, i) = w.1 (d, i) ∧ w₁.2 (d, i) = w.2 (d, i) ∧ w₁.1 (blk 0, i) = 0 ∧
      w₁.2 (blk 0, i) = u i := fun i => by
    simp [w₁, setB, hd 0, hd 1, hd 2, h01, h02]
  have hc := spath_tcnot β h p A F d (blk 0) (hd 0) (fun i e => hd 0 (congrArg Prod.fst e))
    (fun i => lab (Sum.inr (false, i))) false (fun i => hβ _) (fun i => hF _) w₁ fun i hi => by
      obtain ⟨a1, a2, a3⟩ := hAp _ i rfl hi
      obtain ⟨b1, b2, b3, b4⟩ := v1 i
      exact ⟨b1.trans a2, b2.trans a3, b3, b4.trans a1⟩
  set w₂ := tcx false d (blk 0) w₁
  have v2 : ∀ i, w₂.1 (blk 0, i) = w.1 (d, i) ∧ w₂.2 (blk 0, i) = u i := fun i => by
    obtain ⟨b1, b2, b3, b4⟩ := v1 i
    simp [w₂, tcx, setB, b1, b3, b4]
  have hm := spath_tmeas β h p A F (blk 0) (fun i => lab (Sum.inr (true, i))) false
    (fun i => hβ _) w₂ (fun i => by rw [hF, (v2 i).1]; rfl) fun i hi => by
      obtain ⟨a1, a2, -⟩ := hAp _ i rfl hi
      exact ⟨(v2 i).1.trans a2, (v2 i).2.trans a1⟩
  refine ⟨w₂, ?_, fun x hx => ?_⟩
  · rw [gProg_split, show (pLabels.map fun q => (lab (Sum.inl q), f (Sum.inl q))) =
        pLabels.map fun q => (lab (Sum.inl q), pOp blk hblk q) by simp only [hf1],
      show ((List.finRange 7).map fun i => (lab (Sum.inr (false, i)), f (Sum.inr (false, i)))) =
        (List.finRange 7).map (fun i => (lab (Sum.inr (false, i)),
          Op.cnot (d, i) (blk 0, i) fun e => hd 0 (congrArg Prod.fst e))) by simp only [hf2],
      show ((List.finRange 7).map fun i => (lab (Sum.inr (true, i)), f (Sum.inr (true, i)))) =
        (List.finRange 7).map (fun i => (lab (Sum.inr (true, i)), Op.meas (blk 0, i))) by
        simp only [hf3]]
    exact spath_append β h p A F _ _ _ _ _ h0 (spath_append β h p A F _ _ _ _ _ hc hm)
  · obtain ⟨b, i⟩ := x
    have hx0 := hx 0
    have hx1 := hx 1
    have hx2 := hx 2
    simp only at hx0 hx1 hx2
    by_cases hb : b = d
    · subst hb
      simp [w₂, tcx, setB, hx0, (v1 i).1, (v1 i).2.1, (v1 i).2.2.2]
    · simp [w₂, w₁, tcx, setB, hb, hx0, hx1, hx2]

omit [DecidableEq B] [DecidableEq L] in
theorem p0F_fresh_s {w : Fr (B × Fin 7)} {blk : Fin 3 → B} (hz : ∀ c, BZero w (blk c)) (s : V7)
    (q : PLoc) : p0F w blk s q = match q with
      | Sum.inr (_, true, i) => boolOf (s i)
      | _ => false := by
  rcases q with ⟨c, i | j⟩ | ⟨j, b, i⟩
  · simp [p0F, (hz c i).1, (hz c i).2, boolOf_zero]
  · rfl
  · cases b <;> rfl

omit [DecidableEq B] [DecidableEq L] in
theorem gProg_rw {L' : Type} (lab : HLoc → L') (f : HLoc → Op (B × Fin 7))
    (f₁ : PLoc → Op (B × Fin 7)) (f₂ f₃ : Fin 7 → Op (B × Fin 7))
    (hf1 : ∀ q, f (Sum.inl q) = f₁ q) (hf2 : ∀ i, f (Sum.inr (false, i)) = f₂ i)
    (hf3 : ∀ i, f (Sum.inr (true, i)) = f₃ i) :
    gProg lab f = pLabels.map (fun q => (lab (Sum.inl q), f₁ q)) ++
      ((List.finRange 7).map (fun i => (lab (Sum.inr (false, i)), f₂ i)) ++
        (List.finRange 7).map fun i => (lab (Sum.inr (true, i)), f₃ i)) := by
  rw [gProg_split]
  simp only [hf1, hf2, hf3]

/-- The flips of a half of an EC gadget (`P0` ancilla, `CNOT` into the data block, `X`
measurement): the injected simplex word on the comparisons, the `z` word of the data block on the
transversal measurement. -/
def echF (w : Fr (B × Fin 7)) (d : B) (s : V7) : HLoc → Bool
  | Sum.inl (Sum.inr (_, true, i)) => boolOf (s i)
  | Sum.inr (true, i) => boolOf (w.2 (d, i))
  | _ => false

/-- **A half of an EC gadget with an injected simplex word** (`P0` ancilla, transversal `CNOT`
from the ancilla into the data block `d`, `X` measurement of the ancilla): the `x` word of the
data block changes by the simplex word `s` (the change of representative), its `z` word flips the
measurement, `s` flips both comparisons. A location of `P0` may be avoided only if `s = 0`, the
transversal locations where `s` and the data words vanish. -/
theorem ech_spath (d : B) {blk : Fin 3 → B} (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (lab : HLoc → L) (f : HLoc → Op (B × Fin 7))
    (hf1 : ∀ q, f (Sum.inl q) = pOp blk hblk q)
    (hf2 : ∀ i, f (Sum.inr (false, i)) =
      Op.cnot (d, i) (blk 0, i) fun e => hd 0 (congrArg Prod.fst e))
    (hf3 : ∀ i, f (Sum.inr (true, i)) = Op.meas (blk 0, i))
    (hβ : ∀ g, β (lab g) = hBasis false true g) (w : Fr (B × Fin 7)) (hz : ∀ c, BZero w (blk c))
    (s : V7) (hs : Exact (wb s) false) (hF : ∀ g, F (lab g) = echF w d s g)
    (hAe : ∀ q, lab (Sum.inl q) ∈ A → s = 0)
    (hAp : ∀ b i, lab (Sum.inr (b, i)) ∈ A → s i = 0 ∧ w.1 (d, i) = 0 ∧ w.2 (d, i) = 0) :
    ∃ w', SPath β h p A (gProg lab f) w w' F ∧ ∀ x : B × Fin 7, (∀ c, x.1 ≠ blk c) →
      w'.1 x = (setB w d (fun i => w.1 (d, i) + s i) (fun i => w.2 (d, i))).1 x ∧
      w'.2 x = (setB w d (fun i => w.1 (d, i) + s i) (fun i => w.2 (d, i))).2 x := by
  have h0 := p0_spath β h p A F hblk (fun q => lab (Sum.inl q))
    (fun q => by rw [hβ]; simp [hBasis]) w s 0 hs (fun _ => syn_wb_zero)
    (fun q => by rw [hF, p0F_fresh_s hz]; rcases q with ⟨c, i | j⟩ | ⟨j, b, i⟩ <;> try rfl
                 cases b <;> rfl)
    (fun c i hi => ⟨(hz c i).1, (hz c i).2, by rw [hAe _ hi]; rfl, fun c' => rfl⟩)
    (fun c j hj => ⟨fun _ => hAe _ hj, rfl⟩)
    fun j b i hi => ⟨by rw [hAe _ hi]; rfl, fun c => rfl⟩
  have hz0 : (0 : V7) + 0 + 0 = 0 := by simp
  simp only [Pi.zero_apply, hz0] at h0
  set w₁ := setB (setB (setB w (blk 0) s 0) (blk 1) s 0) (blk 2) s 0
  have h01 : blk 0 ≠ blk 1 := fun e => absurd (hblk e) (by decide)
  have h02 : blk 0 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  have v1 : ∀ i, w₁.1 (d, i) = w.1 (d, i) ∧ w₁.2 (d, i) = w.2 (d, i) ∧ w₁.1 (blk 0, i) = s i ∧
      w₁.2 (blk 0, i) = 0 := fun i => by
    simp [w₁, setB, hd 0, hd 1, hd 2, h01, h02]
  have hc := spath_tcnot β h p A F d (blk 0) (hd 0) (fun i e => hd 0 (congrArg Prod.fst e))
    (fun i => lab (Sum.inr (false, i))) true (fun i => hβ _) (fun i => hF _) w₁ fun i hi => by
      obtain ⟨a1, a2, a3⟩ := hAp _ i hi
      obtain ⟨b1, b2, b3, b4⟩ := v1 i
      exact ⟨b1.trans a2, b2.trans a3, b3.trans a1, b4⟩
  set w₂ := tcx true d (blk 0) w₁
  have v2 : ∀ i, w₂.1 (blk 0, i) = s i ∧ w₂.2 (blk 0, i) = w.2 (d, i) := fun i => by
    obtain ⟨b1, b2, b3, b4⟩ := v1 i
    simp [w₂, tcx, setB, b2, b3, b4]
  have hm := spath_tmeas β h p A F (blk 0) (fun i => lab (Sum.inr (true, i))) true
    (fun i => hβ _) w₂ (fun i => by rw [hF, (v2 i).2]; rfl) fun i hi => by
      obtain ⟨a1, -, a3⟩ := hAp _ i hi
      exact ⟨(v2 i).1.trans a1, (v2 i).2.trans a3⟩
  refine ⟨w₂, ?_, fun x hx => ?_⟩
  · rw [gProg_rw lab f _ _ _ hf1 hf2 hf3]
    exact spath_append β h p A F _ _ _ _ _ h0 (spath_append β h p A F _ _ _ _ _ hc hm)
  · obtain ⟨b, i⟩ := x
    have hx0 := hx 0
    have hx1 := hx 1
    have hx2 := hx 2
    simp only at hx0 hx1 hx2
    by_cases hb : b = d
    · subst hb
      simp [w₂, tcx, setB, hx0, (v1 i).1, (v1 i).2.1, (v1 i).2.2.1]
    · simp [w₂, w₁, tcx, setB, hb, hx0, hx1, hx2]

/-- The flips of a preparation gadget: the bits erased by the preparations. -/
def prepF (w : Fr (B × Fin 7)) (blk : Fin 3 → B) : HLoc → Bool
  | Sum.inl q => p0F w blk 0 q
  | Sum.inr _ => false

/-- **The preparation gadget of `|0̄⟩`** (`P0` on the data block `blk 0`, the other labels waits
on an idle qubit), with the Hamming codeword `u` sourced from the encoder `c₀`: from any frame of
the data block to the words `0` (bits `x`) and `u` (bits `z`). -/
theorem prep_spath {blk : Fin 3 → B} (hblk : Function.Injective blk) (lab : HLoc → L)
    (f : HLoc → Op (B × Fin 7)) (idq : B × Fin 7) (hid : ∀ c, idq.1 ≠ blk c)
    (hf1 : ∀ q, f (Sum.inl q) = pOp blk hblk q) (hf2 : ∀ x, f (Sum.inr x) = Op.wait idq)
    (hβ : ∀ g, β (lab g) = hBasis false false g) (w : Fr (B × Fin 7))
    (hwid : w.1 idq = 0 ∧ w.2 idq = 0) (hz1 : BZero w (blk 1)) (hz2 : BZero w (blk 2))
    (c₀ : Fin 3) (u : V7) (hu : syn (wb u) = 0) (hF : ∀ g, F (lab g) = prepF w blk g)
    (hAe : ∀ j, lab (Sum.inl (Sum.inl (c₀, Sum.inr j))) ∈ A → u = 0)
    (hAp : ∀ g i, hpos g = some i → lab g ∈ A →
      u i = 0 ∧ w.1 (blk 0, i) = 0 ∧ w.2 (blk 0, i) = 0) :
    ∃ w', SPath β h p A (gProg lab f) w w' F ∧ ∀ x : B × Fin 7, x.1 ≠ blk 1 → x.1 ≠ blk 2 →
      w'.1 x = (setB w (blk 0) 0 u).1 x ∧ w'.2 x = (setB w (blk 0) 0 u).2 x := by
  set uZ : Fin 3 → V7 := fun c => if c = c₀ then u else 0
  have hsum : uZ 0 + uZ 1 + uZ 2 = u := by
    funext i; simp only [uZ, Pi.add_apply]; fin_cases c₀ <;> simp
  have hzc : ∀ c i, lab (Sum.inl (Sum.inl (c, Sum.inl i))) ∈ A →
      w.1 (blk c, i) = 0 ∧ w.2 (blk c, i) = 0 := fun c i hi => by
    fin_cases c
    · exact ⟨(hAp _ i rfl hi).2.1, (hAp _ i rfl hi).2.2⟩
    · exact hz1 i
    · exact hz2 i
  have h0 := p0_spath β h p A F hblk (fun q => lab (Sum.inl q))
    (fun q => by rw [hβ]; simp [hBasis]) w 0 uZ
    (by decide) (fun c => by simp only [uZ]; split_ifs; exacts [hu, by decide])
    (fun q => by rw [hF]; rfl)
    (fun c i hi => ⟨(hzc c i hi).1, (hzc c i hi).2, rfl, fun c' => by
      simp only [uZ]; split_ifs
      · exact (hAp _ i rfl hi).1
      · rfl⟩)
    (fun c j hj => ⟨fun _ => rfl, by
      simp only [uZ]; split_ifs with hc
      · subst hc; exact hAe j hj
      · rfl⟩)
    fun j b i hi => ⟨rfl, fun c => by
      simp only [uZ]; split_ifs
      · exact (hAp _ i rfl hi).1
      · rfl⟩
  rw [hsum] at h0
  set w₁ := setB (setB (setB w (blk 0) 0 u) (blk 1) 0 (uZ 1)) (blk 2) 0 (uZ 2)
  have hid1 : w₁.1 idq = 0 ∧ w₁.2 idq = 0 := by
    simp [w₁, setB, hid 0, hid 1, hid 2, hwid.1, hwid.2]
  have hidle : ∀ (P : List (L × Op (B × Fin 7))), (∀ y ∈ P, y.2 = Op.wait idq ∧ F y.1 = false) →
      SPath β h p A P w₁ w₁ F := fun P hP =>
    spath_of_zero β h p A F P w₁ (fun y hy q hq => by
      rw [(hP y hy).1] at hq
      simp only [opSupp, mem_singleton] at hq
      subst hq
      exact hid1) fun y hy => (hP y hy).2
  refine ⟨w₁, ?_, fun x hx1 hx2 => ?_⟩
  · rw [gProg_rw lab f _ (fun _ => Op.wait idq) (fun _ => Op.wait idq) hf1 (fun i => hf2 _)
      fun i => hf2 _]
    refine spath_append β h p A F _ _ _ _ _ h0 (spath_append β h p A F _ _ _ _ _
      (hidle _ fun y hy => ?_) (hidle _ fun y hy => ?_))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨rfl, by rw [hF]; rfl⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨rfl, by rw [hF]; rfl⟩
  · simp [w₁, setB, hx1, hx2]

/-- The frame after a transversal wait of the block `a`: a phase gate (`p`), a Hadamard gate
(`h`), or nothing. -/
def twx (hb pb : Bool) (a : B) (w : Fr (B × Fin 7)) : Fr (B × Fin 7) :=
  if pb then setB w a (fun i => w.1 (a, i)) (fun i => w.2 (a, i) + w.1 (a, i))
  else if hb then setB w a (fun i => w.2 (a, i)) (fun i => w.1 (a, i)) else w

/-- **A transversal wait** (with the flags of a Hadamard or phase gate) on the block `a`. -/
theorem spath_twait (a : B) (lab : Fin 7 → L) (hb pb : Bool) (hh : ∀ i, h (lab i) = hb)
    (hp : ∀ i, p (lab i) = pb) (hF : ∀ i, F (lab i) = false) (w : Fr (B × Fin 7))
    (hA : ∀ i, lab i ∈ A → w.1 (a, i) = 0 ∧ w.2 (a, i) = 0) :
    SPath β h p A ((List.finRange 7).map fun i => (lab i, Op.wait (a, i))) w (twx hb pb a w) F := by
  refine spath_par β h p A F _ w _ (pairwise_pos _ fun i y hy => by simp_all [opSupp])
    (fun y hy => ?_) fun y hy => ?_
  · have h1 : y.1 ≠ a := fun e => hy (lab y.2, Op.wait (a, y.2)) (by simp) (by simp [opSupp, ← e])
    cases pb <;> cases hb <;> simp [twx, setB, h1]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    refine ⟨fun hA' => ?_, fun _ => ⟨hF i, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := hA i hA'
      refine ⟨hF i, fun q hq => ?_, fun q hq => ?_⟩ <;>
        simp only [opSupp, mem_singleton] at hq <;> subst hq
      · exact ⟨h1, h2⟩
      · cases pb <;> cases hb <;> simp [twx, setB, h1, h2]
    · rw [hh, hp]
      clear hA hF hh hp
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> obtain ⟨b, j⟩ := x <;>
        by_cases hj : j = i <;> by_cases hb' : b = a <;>
        cases pb <;> cases hb <;> simp [patch, opSupp, sxz, hxz, twx, setB, hj, hb']

theorem spath_idle (idq : B × Fin 7) (w : Fr (B × Fin 7)) (hw : w.1 idq = 0 ∧ w.2 idq = 0)
    (P : List (L × Op (B × Fin 7))) (hP : ∀ y ∈ P, y.2 = Op.wait idq ∧ F y.1 = false) :
    SPath β h p A P w w F :=
  spath_of_zero β h p A F P w (fun y hy q hq => by
    rw [(hP y hy).1] at hq
    simp only [opSupp, mem_singleton] at hq
    subst hq
    exact hw) fun y hy => (hP y hy).2

/-- **The transversal `CNOT` gadget**: the transversal `CNOT` between the data blocks `a` and `c`,
the other labels waits on an idle qubit. -/
theorem tcnot_gadget (a c : B) (hac : a ≠ c) (hne : ∀ i : Fin 7, (a, i) ≠ (c, i))
    (lab : HLoc → L) (f : HLoc → Op (B × Fin 7)) (idq : B × Fin 7)
    (hf1 : ∀ q, f (Sum.inl q) = Op.wait idq)
    (hf2 : ∀ i, f (Sum.inr (false, i)) = Op.cnot (a, i) (c, i) (hne i))
    (hf3 : ∀ i, f (Sum.inr (true, i)) = Op.wait idq) (d : Bool)
    (hβ : ∀ i, β (lab (Sum.inr (false, i))) = d) (hF : ∀ g, F (lab g) = false)
    (w : Fr (B × Fin 7)) (hid : w.1 idq = 0 ∧ w.2 idq = 0) (hida : idq.1 ≠ a) (hidc : idq.1 ≠ c)
    (hA : ∀ i, lab (Sum.inr (false, i)) ∈ A →
      w.1 (a, i) = 0 ∧ w.2 (a, i) = 0 ∧ w.1 (c, i) = 0 ∧ w.2 (c, i) = 0) :
    SPath β h p A (gProg lab f) w (tcx d a c w) F := by
  rw [gProg_rw lab f _ _ _ hf1 hf2 hf3]
  have hid' : (tcx d a c w).1 idq = 0 ∧ (tcx d a c w).2 idq = 0 := by
    cases d <;> simp [tcx, setB, hida, hidc, hid.1, hid.2]
  refine spath_append β h p A F _ _ _ _ _ (spath_idle β h p A F idq w hid _ fun y hy => ?_)
    (spath_append β h p A F _ _ _ _ _ (spath_tcnot β h p A F a c hac hne _ d hβ (fun i => hF _) w
      hA) (spath_idle β h p A F idq _ hid' _ fun y hy => ?_))
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨rfl, hF _⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨rfl, hF _⟩

/-- **The transversal wait gadget** (a Hadamard or phase gate, or a wait), the other labels waits
on an idle qubit. -/
theorem twait_gadget (a : B) (lab : HLoc → L) (f : HLoc → Op (B × Fin 7)) (idq : B × Fin 7)
    (hf1 : ∀ q, f (Sum.inl q) = Op.wait idq) (hf2 : ∀ i, f (Sum.inr (false, i)) = Op.wait (a, i))
    (hf3 : ∀ i, f (Sum.inr (true, i)) = Op.wait idq) (hb pb : Bool)
    (hh : ∀ i, h (lab (Sum.inr (false, i))) = hb) (hp : ∀ i, p (lab (Sum.inr (false, i))) = pb)
    (hF : ∀ g, F (lab g) = false) (w : Fr (B × Fin 7)) (hid : w.1 idq = 0 ∧ w.2 idq = 0)
    (hida : idq.1 ≠ a) (hA : ∀ i, lab (Sum.inr (false, i)) ∈ A → w.1 (a, i) = 0 ∧ w.2 (a, i) = 0) :
    SPath β h p A (gProg lab f) w (twx hb pb a w) F := by
  rw [gProg_rw lab f _ _ _ hf1 hf2 hf3]
  have hid' : (twx hb pb a w).1 idq = 0 ∧ (twx hb pb a w).2 idq = 0 := by
    cases pb <;> cases hb <;> simp [twx, setB, hida, hid.1, hid.2]
  refine spath_append β h p A F _ _ _ _ _ (spath_idle β h p A F idq w hid _ fun y hy => ?_)
    (spath_append β h p A F _ _ _ _ _ (spath_twait β h p A F a _ hb pb hh hp (fun i => hF _) w
      hA) (spath_idle β h p A F idq _ hid' _ fun y hy => ?_))
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨rfl, hF _⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨rfl, hF _⟩

/-- **The EC gadget with a change of representative**: the first half (`P+` ancilla, `CNOT`
from the data block, `Z` measurement) changes the `z` word of the data block `d` by the simplex
word `sZ` and is flipped by its `x` word; the second half (`P0` ancilla, `CNOT` into the data
block, `X` measurement) changes the `x` word by the simplex word `sX` and is flipped by the new
`z` word. A half may be avoided at its ancilla only if it injects nothing, at its transversal
locations where the words vanish. -/
theorem ec_spath (d : B) {blk₀ blk₁ : Fin 3 → B} (hb₀ : Function.Injective blk₀)
    (hb₁ : Function.Injective blk₁) (hd₀ : ∀ c, d ≠ blk₀ c) (hd₁ : ∀ c, d ≠ blk₁ c)
    (hdis : ∀ c c', blk₀ c ≠ blk₁ c') (lab₀ lab₁ : HLoc → L) (f₀ f₁ : HLoc → Op (B × Fin 7))
    (hf₀1 : ∀ q, f₀ (Sum.inl q) = pOp blk₀ hb₀ q)
    (hf₀2 : ∀ i, f₀ (Sum.inr (false, i)) =
      Op.cnot (d, i) (blk₀ 0, i) fun e => hd₀ 0 (congrArg Prod.fst e))
    (hf₀3 : ∀ i, f₀ (Sum.inr (true, i)) = Op.meas (blk₀ 0, i))
    (hf₁1 : ∀ q, f₁ (Sum.inl q) = pOp blk₁ hb₁ q)
    (hf₁2 : ∀ i, f₁ (Sum.inr (false, i)) =
      Op.cnot (d, i) (blk₁ 0, i) fun e => hd₁ 0 (congrArg Prod.fst e))
    (hf₁3 : ∀ i, f₁ (Sum.inr (true, i)) = Op.meas (blk₁ 0, i))
    (hβ₀ : ∀ g, β (lab₀ g) = hBasis true false g) (hβ₁ : ∀ g, β (lab₁ g) = hBasis false true g)
    (hp₀ : ∀ g, p (lab₀ g) = false) (w : Fr (B × Fin 7)) (hz₀ : ∀ c, BZero w (blk₀ c))
    (hz₁ : ∀ c, BZero w (blk₁ c)) (sX sZ : V7) (hsX : Exact (wb sX) false)
    (hsZ : Exact (wb sZ) false)
    (hF₀ : ∀ g, F (lab₀ g) = echF (swp w) d sZ g)
    (hF₁ : ∀ g, F (lab₁ g) = echF (setB w d (fun i => w.1 (d, i)) (fun i => w.2 (d, i) + sZ i))
      d sX g)
    (hA₀e : ∀ q, lab₀ (Sum.inl q) ∈ A → sZ = 0)
    (hA₀p : ∀ b i, lab₀ (Sum.inr (b, i)) ∈ A → sZ i = 0 ∧ w.1 (d, i) = 0 ∧ w.2 (d, i) = 0)
    (hA₁e : ∀ q, lab₁ (Sum.inl q) ∈ A → sX = 0)
    (hA₁p : ∀ b i, lab₁ (Sum.inr (b, i)) ∈ A →
      sX i = 0 ∧ w.1 (d, i) = 0 ∧ w.2 (d, i) + sZ i = 0) :
    ∃ w', SPath β h p A (gProg lab₀ f₀ ++ gProg lab₁ f₁) w w' F ∧
      ∀ x : B × Fin 7, (∀ c, x.1 ≠ blk₀ c) → (∀ c, x.1 ≠ blk₁ c) →
        w'.1 x = (setB w d (fun i => w.1 (d, i) + sX i) (fun i => w.2 (d, i) + sZ i)).1 x ∧
        w'.2 x = (setB w d (fun i => w.1 (d, i) + sX i) (fun i => w.2 (d, i) + sZ i)).2 x := by
  -- the first half, by duality
  obtain ⟨v₁, hv₁, ev₁⟩ := ech_spath (fun l => !β l) h p A F d hb₀ hd₀ lab₀ f₀ hf₀1 hf₀2 hf₀3
    (fun g => by rw [hβ₀, hBasis_not]; rfl) (swp w)
    (fun c i => ⟨(hz₀ c i).2, (hz₀ c i).1⟩) sZ hsZ hF₀ hA₀e
    fun b i hi => ⟨(hA₀p b i hi).1, (hA₀p b i hi).2.2, (hA₀p b i hi).2.1⟩
  have hs₁ := spath_swp (fun l => !β l) h p A F _ _ _ (fun y hy => by
    simp only [gProg, List.mem_map] at hy
    obtain ⟨g, -, rfl⟩ := hy
    exact hp₀ g) hv₁
  simp only [Bool.not_not, swp_swp] at hs₁
  set w₁ := swp v₁
  have e₁ : ∀ x : B × Fin 7, (∀ c, x.1 ≠ blk₀ c) →
      w₁.1 x = (setB w d (fun i => w.1 (d, i)) (fun i => w.2 (d, i) + sZ i)).1 x ∧
      w₁.2 x = (setB w d (fun i => w.1 (d, i)) (fun i => w.2 (d, i) + sZ i)).2 x :=
    fun x hx => by
      obtain ⟨a1, a2⟩ := ev₁ x hx
      exact ⟨by rw [show w₁.1 x = v₁.2 x from rfl, a2]; rfl,
        by rw [show w₁.2 x = v₁.1 x from rfl, a1]; rfl⟩
  have hd₀' : ∀ c, d ≠ blk₀ c := hd₀
  have hz₁' : ∀ c, BZero w₁ (blk₁ c) := fun c i => by
    obtain ⟨a1, a2⟩ := e₁ (blk₁ c, i) fun c' e => hdis c' c e.symm
    rw [a1, a2]
    simp [setB, (hd₁ c).symm, (hz₁ c i).1, (hz₁ c i).2]
  have wd : ∀ i, w₁.1 (d, i) = w.1 (d, i) ∧ w₁.2 (d, i) = w.2 (d, i) + sZ i := fun i => by
    obtain ⟨a1, a2⟩ := e₁ (d, i) hd₀'
    rw [a1, a2]
    simp [setB]
  have hF₁' : ∀ g, F (lab₁ g) = echF w₁ d sX g := fun g => by
    rw [hF₁]
    rcases g with (q | ⟨j, b, i⟩) | ⟨b, i⟩
    · rfl
    · cases b <;> rfl
    · cases b
      · rfl
      · simp [echF, setB, (wd i).2]
  -- the second half
  obtain ⟨v₂, hv₂, ev₂⟩ := ech_spath β h p A F d hb₁ hd₁ lab₁ f₁ hf₁1 hf₁2 hf₁3 hβ₁ w₁ hz₁' sX
    hsX hF₁' hA₁e fun b i hi => by
      obtain ⟨a1, a2, a3⟩ := hA₁p b i hi
      exact ⟨a1, (wd i).1.trans a2, (wd i).2.trans a3⟩
  refine ⟨v₂, spath_append β h p A F _ _ _ _ _ hs₁ hv₂, fun x hx₀ hx₁ => ?_⟩
  obtain ⟨a1, a2⟩ := ev₂ x hx₁
  obtain ⟨b1, b2⟩ := e₁ x hx₀
  rw [a1, a2]
  obtain ⟨b, i⟩ := x
  by_cases hb : b = d
  · subst hb
    simp [setB, (wd i).1, (wd i).2]
  · simp only [setB, hb, ↓reduceIte] at b1 b2 ⊢
    exact ⟨b1, b2⟩

end Gadgets

end QCoh
