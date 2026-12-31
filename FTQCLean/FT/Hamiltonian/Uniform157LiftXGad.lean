/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157CodeCells
import FTQCLean.FT.Hamiltonian.Uniform157Lift

/-!
# Lemma 15.7: the exact frame of the simulation along one gadget

A fixed word `QHam.lamW` of the Hamming code of odd weight lifts a Pauli operator of `E` to the
data blocks of the simulation: `X^(x λ) Z^(z λ)` for `X^x Z^z`. The transversal gates move the
lifted operator exactly as the gates of `E` move the operator, phase included: the Hadamard gate
since `3 · 2xz ≡ 2xz (mod 4)`, the inverse phase gate since `-3x ≡ x (mod 4)`. An exact pass with
given cells (`QHam.XPas`) records the flips, the sign bits and the constants of the cells along a
program. Along the gadget of each kind of location the preparations of the encoders and the
measured ancillas absorb and create the lifted operator, with flips and sign bits by `λ`.

## Main statements

* `QHam.xpas_gad_prep`: the gadget of a preparation.
* `QHam.xpas_gad_measZ`, `QHam.xpas_gad_measX`: the gadgets of the measurements.
* `QHam.pas_gad_cnot'`, `QHam.pas_gad_wait_ph'`, `QHam.pas_gad_wait_had'`,
  `QHam.pas_gad_wait_id'`: the gadgets of the gates.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The representative of the lift -/

/-- **The representative of the lift**: the line `{2, 4, 5}` of the Fano plane, a Hamming
codeword of odd weight off the positions `0`, `1`, `3` that the encoder prepares in the other
basis. -/
def lamW : W7 := oddRep (some 6)

/-- The representative is a Hamming codeword. -/
theorem syn_lamW : syn lamW = 0 := by
  decide

/-- The representative avoids the positions that the encoder prepares in the other basis. -/
theorem encBasis_of_lamW : ∀ i : Fin 7, lamW i = true → encBasis (Sum.inl i) = false := by
  decide

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The pairing of the representative with a Hamming codeword is its parity. -/
theorem par_lamW_and : ∀ w : W7, syn w = 0 → par (fun i => lamW i && w i) = par w := by
  decide

/-- The multiple of the representative by a bit. -/
def lamB (b : Bool) : W7 := fun i => b && lamW i

/-- The multiples of the representative are Hamming codewords. -/
theorem syn_lamB (b : Bool) : syn (lamB b) = 0 := by
  cases b <;> decide

/-- The multiples of the representative are added as their bits. -/
theorem lamB_add (a b : Bool) : lamB (a + b) = lamB a + lamB b := by
  funext i
  simp only [lamB, Pi.add_apply]
  cases a <;> cases b <;> cases lamW i <;> rfl

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The `X` part of the encoder of `|+̄⟩`: the sources in the basis `X` give every Hamming
codeword. -/
theorem encX_mask_syn : ∀ w : W7, syn w = 0 →
    (List.finRange 9).foldl (fun v j => cxWx true j v)
      (fun i => (true + encBasis (Sum.inl i)) && w i) = w := by
  decide

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The `Z` part of the encoder of `|0̄⟩`: the sources in the basis `Z` give every Hamming
codeword. -/
theorem encZ_mask_syn : ∀ w : W7, syn w = 0 →
    (List.finRange 9).foldl (fun v j => cxWz false j v)
      (fun i => !(false + encBasis (Sum.inl i)) && w i) = w := by
  decide

/-- The `X` part of the encoder: every Hamming codeword for `|+̄⟩`, every codeword of the simplex
code for `|0̄⟩`. -/
theorem encX_mask' : ∀ (pol : Bool) (w : W7), (if pol then syn w = 0 else Exact w false) →
    (List.finRange 9).foldl (fun v j => cxWx pol j v)
      (fun i => (pol + encBasis (Sum.inl i)) && w i) = w
  | false, w, h => encX_mask false w h
  | true, w, h => encX_mask_syn w h

/-- The `Z` part of the encoder: every Hamming codeword for `|0̄⟩`, every codeword of the simplex
code for `|+̄⟩`. -/
theorem encZ_mask' : ∀ (pol : Bool) (w : W7), (if pol then Exact w false else syn w = 0) →
    (List.finRange 9).foldl (fun v j => cxWz pol j v)
      (fun i => !(pol + encBasis (Sum.inl i)) && w i) = w
  | false, w, h => encZ_mask_syn w h
  | true, w, h => encZ_mask true w h

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The phase of the transversal phase gate on a multiple of the representative: three times the
phase of one qubit, the opposite of it modulo `4`. -/
theorem ph_sum_lamB (s b : Bool) :
    ((List.finRange 7).map fun j => if s then -STower.bph (lamB b j) else STower.bph
      (lamB b j)).sum =
      if s then STower.bph b else -STower.bph b := by
  cases s <;> cases b <;> decide

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The phase of the transversal Hadamard gate on multiples of the representative: three times
the sign of one qubit, the sign itself modulo `4`. -/
theorem had_sum_lamB (a b : Bool) :
    ((List.finRange 7).map fun j => if lamB a j && lamB b j then (2 : ZMod 4) else 0).sum =
      if a && b then 2 else 0 := by
  cases a <;> cases b <;> decide

/-! ### Clean passes with the Hamming codewords -/

section Blocks

variable {L B : Type} [Fintype B] [DecidableEq B] {β h p d : L → Bool}

/-- **The encoder** of the block `b` with the basis `pol` creates any Hamming codeword of the type
of its stabilizers and any codeword of the simplex code of the other type. -/
theorem pas_enc' (le : EncLoc → L) (b : B) (pol : Bool) (hβ : ∀ e, β (le e) = pol + encBasis e)
    (x z : B → W7) (φ : ZMod 4) (hx : x b = 0) (hz : z b = 0) (ax az : W7)
    (hax : if pol then syn ax = 0 else Exact ax false)
    (haz : if pol then Exact az false else syn az = 0) :
    Pas β h p d (encLabels.map fun e => (le e, encOp b e)) (bw x z φ)
      (bw (Function.update x b ax) (Function.update z b az) φ) := by
  have hl : encLabels.map (fun e => (le e, encOp b e)) =
      (List.finRange 7).map (fun i => (le (Sum.inl i), Op.prep (b, i))) ++
        (List.finRange 9).map fun j => (le (Sum.inr j), Op.cnot (b, src j) (b, tgt j)
          fun e => src_ne_tgt j (congrArg Prod.snd e)) := by
    simp only [encLabels, List.map_append, List.map_map]
    rfl
  rw [hl]
  have h1 := pas_tprep (β := β) (h := h) (p := p) (d := d) (fun i => le (Sum.inl i)) b ax az
    (List.finRange 7) (List.nodup_finRange 7) x z φ
    (fun i _ => ⟨by rw [hx]; rfl, by rw [hz]; rfl⟩)
  have h2 := pas_encCnot (β := β) (h := h) (p := p) (d := d) (fun j => le (Sum.inr j)) b pol
    (fun j => by rw [hβ]; cases pol <;> rfl) (fun j e => src_ne_tgt j (congrArg Prod.snd e))
    (List.finRange 9)
  refine h1.append ?_
  convert h2 _ _ φ using 2
  · simp only [Function.update_idem, Function.update_self, List.mem_finRange, ↓reduceIte, hβ]
    rw [encX_mask' pol ax hax]
  · simp only [Function.update_idem, Function.update_self, List.mem_finRange, ↓reduceIte, hβ]
    rw [encZ_mask' pol az haz]


/-- **The verified preparation `P0`** with the basis `pol` creates on the output copy any Hamming
codeword of the type of its stabilizers and any codeword of the simplex code of the other
type. -/
theorem pas_pOp' (lab : PLoc → L) (blk : Fin 3 → B) (hblk : Function.Injective blk) (pol : Bool)
    (hβ : ∀ q, β (lab q) = pol + p0Basis q) (x z : B → W7) (φ : ZMod 4)
    (h0 : ∀ c, x (blk c) = 0 ∧ z (blk c) = 0) (dx dz : W7)
    (hdx : if pol then syn dx = 0 else Exact dx false)
    (hdz : if pol then Exact dz false else syn dz = 0) :
    Pas β h p d (pLabels.map fun q => (lab q, pOp blk hblk q)) (bw x z φ)
      (bw (Function.update x (blk 0) dx) (Function.update z (blk 0) dz) φ) := by
  have h01 : blk 0 ≠ blk 1 := fun e => absurd (hblk e) (by decide)
  have h02 : blk 0 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  have h12 : blk 1 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  set cx : W7 := if pol then 0 else dx
  set cz : W7 := if pol then dz else 0
  have hcx : if pol then syn cx = 0 else Exact cx false := by
    by_cases hp : pol
    · simp only [cx, hp, ↓reduceIte]
      decide
    · simpa [cx, hp] using hdx
  have hcz : if pol then Exact cz false else syn cz = 0 := by
    by_cases hp : pol
    · simpa [cz, hp] using hdz
    · simp only [cz, hp, Bool.false_eq_true, ↓reduceIte]
      decide
  rw [pLabels_map]
  have e0 := pas_enc' (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (0, e))) (blk 0)
    pol (fun e => hβ _) x z φ (h0 0).1 (h0 0).2 dx dz hdx hdz
  have e1 := pas_enc' (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (1, e))) (blk 1)
    pol (fun e => hβ _) (Function.update x (blk 0) dx) (Function.update z (blk 0) dz) φ
    (by rw [Function.update_of_ne h01.symm]; exact (h0 1).1)
    (by rw [Function.update_of_ne h01.symm]; exact (h0 1).2) cx cz hcx hcz
  have e2 := pas_enc' (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (2, e))) (blk 2)
    pol (fun e => hβ _) (Function.update (Function.update x (blk 0) dx) (blk 1) cx)
    (Function.update (Function.update z (blk 0) dz) (blk 1) cz) φ
    (by rw [Function.update_of_ne h12.symm, Function.update_of_ne h02.symm]; exact (h0 2).1)
    (by rw [Function.update_of_ne h12.symm, Function.update_of_ne h02.symm]; exact (h0 2).2)
    cx cz hcx hcz
  have c0 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (0, false, i)))
    (fun i => lab (Sum.inr (0, true, i))) (blk 0) (blk (0 : Fin 2).succ)
    (fun i e => Fin.succ_ne_zero (0 : Fin 2) (hblk (congrArg Prod.fst e)).symm) pol
    (fun i => by rw [hβ]; cases pol <;> rfl) (fun i => by rw [hβ]; cases pol <;> rfl)
    (Function.update (Function.update (Function.update x (blk 0) dx) (blk 1) cx) (blk 2) cx)
    (Function.update (Function.update (Function.update z (blk 0) dz) (blk 1) cz) (blk 2) cz) φ
    (by
      rw [show (0 : Fin 2).succ = 1 from rfl, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12,
        Function.update_self])
    (by
      rw [show (0 : Fin 2).succ = 1 from rfl, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12,
        Function.update_self])
  have c1 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (1, false, i)))
    (fun i => lab (Sum.inr (1, true, i))) (blk 0) (blk (1 : Fin 2).succ)
    (fun i e => Fin.succ_ne_zero (1 : Fin 2) (hblk (congrArg Prod.fst e)).symm) pol
    (fun i => by rw [hβ]; cases pol <;> rfl) (fun i => by rw [hβ]; cases pol <;> rfl)
    (Function.update (Function.update (Function.update (Function.update x (blk 0) dx) (blk 1)
      cx) (blk 2) cx) (blk 1) 0)
    (Function.update (Function.update (Function.update (Function.update z (blk 0) dz) (blk 1)
      cz) (blk 2) cz) (blk 1) 0) φ
    (by
      rw [show (1 : Fin 2).succ = 2 from rfl, Function.update_of_ne h12.symm,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self])
    (by
      rw [show (1 : Fin 2).succ = 2 from rfl, Function.update_of_ne h12.symm,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self])
  have hx1 : x (blk 1) = 0 := (h0 1).1
  have hx2 : x (blk 2) = 0 := (h0 2).1
  have hz1 : z (blk 1) = 0 := (h0 1).2
  have hz2 : z (blk 2) = 0 := (h0 2).2
  have fx : Function.update (Function.update (Function.update (Function.update
      (Function.update x (blk 0) dx) (blk 1) cx) (blk 2) cx) (blk 1) 0) (blk (1 : Fin 2).succ) 0 =
      Function.update x (blk 0) dx := by
    rw [show (1 : Fin 2).succ = 2 from rfl]
    funext b
    by_cases hb1 : b = blk 1
    · subst hb1
      simp [Function.update_of_ne h12, Function.update_of_ne h01.symm, hx1]
    · by_cases hb2 : b = blk 2
      · subst hb2
        simp [Function.update_of_ne h02.symm, hx2]
      · simp [Function.update_of_ne hb1, Function.update_of_ne hb2]
  have fz : Function.update (Function.update (Function.update (Function.update
      (Function.update z (blk 0) dz) (blk 1) cz) (blk 2) cz) (blk 1) 0) (blk (1 : Fin 2).succ) 0 =
      Function.update z (blk 0) dz := by
    rw [show (1 : Fin 2).succ = 2 from rfl]
    funext b
    by_cases hb1 : b = blk 1
    · subst hb1
      simp [Function.update_of_ne h12, Function.update_of_ne h01.symm, hz1]
    · by_cases hb2 : b = blk 2
      · subst hb2
        simp [Function.update_of_ne h02.symm, hz2]
      · simp [Function.update_of_ne hb1, Function.update_of_ne hb2]
  rw [fx, fz] at c1
  have l0 : (encLabels.map fun e => (lab (Sum.inl (0, e)), pOp blk hblk (Sum.inl (0, e)))) =
      encLabels.map fun e => (lab (Sum.inl (0, e)), encOp (blk 0) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  have l1 : (encLabels.map fun e => (lab (Sum.inl (1, e)), pOp blk hblk (Sum.inl (1, e)))) =
      encLabels.map fun e => (lab (Sum.inl (1, e)), encOp (blk 1) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  have l2 : (encLabels.map fun e => (lab (Sum.inl (2, e)), pOp blk hblk (Sum.inl (2, e)))) =
      encLabels.map fun e => (lab (Sum.inl (2, e)), encOp (blk 2) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  rw [l0, l1, l2]
  exact (((e0.append e1).append e2).append c0).append c1


/-- **A coupling gadget** with the ancilla `P0` of the basis opposite to that of the coupling: an
operator with Hamming codewords on the data block and nothing on the ancillas passes
unchanged. -/
theorem pas_hOp' (lab : HLoc → L) (D : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, D ≠ blk c) (pol b : Bool) (hβ : ∀ g, β (lab g) = hBasis pol b g) (x z : B → W7)
    (φ : ZMod 4) (h0 : ∀ c, x (blk c) = 0 ∧ z (blk c) = 0) (hpol : pol = !b)
    (hx : syn (x D) = 0) (hz : syn (z D) = 0) :
    Pas β h p d (gProg lab (hOp D blk hblk hd)) (bw x z φ) (bw x z φ) := by
  rw [gProg_eq]
  have hax : if pol then syn (if b then 0 else x D) = 0 else Exact (if b then 0 else x D) false :=
    by
    subst hpol
    cases b
    · simpa using hx
    · exact exact_zero
  have haz : if pol then Exact (if b then z D else 0) false else syn (if b then z D else 0) = 0 :=
    by
    subst hpol
    cases b
    · exact exact_zero
    · simpa using hz
  have h1 := pas_pOp' (β := β) (h := h) (p := p) (d := d) (fun q => lab (Sum.inl q)) blk hblk pol
    (fun q => hβ _) x z φ h0 _ _ hax haz
  have h2 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (false, i)))
    (fun i => lab (Sum.inr (true, i))) D (blk 0)
    (fun i e => hd 0 (congrArg Prod.fst e)) b (fun i => hβ _) (fun i => hβ _)
    (Function.update x (blk 0) (if b then 0 else x D))
    (Function.update z (blk 0) (if b then z D else 0)) φ
    (by rw [Function.update_self, Function.update_of_ne (hd 0)])
    (by rw [Function.update_self, Function.update_of_ne (hd 0)])
  have e1 : Function.update x (blk 0) (0 : W7) = x := by
    rw [← (h0 0).1]
    exact Function.update_eq_self _ _
  have e2 : Function.update z (blk 0) (0 : W7) = z := by
    rw [← (h0 0).2]
    exact Function.update_eq_self _ _
  rw [Function.update_idem, Function.update_idem, e1, e2] at h2
  exact h1.append h2


end Blocks

section FTBlocks

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool)

/-- **An EC gadget** passes an operator with Hamming codewords on its data block and nothing on
its ancillas. -/
theorem pas_ecProg' (k : Lnk P) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4)
    (hD : syn (x (Sum.inl k.val.2)) = 0 ∧ syn (z (Sum.inl k.val.2)) = 0)
    (h0 : ∀ h c, x (eb k h c) = 0 ∧ z (eb k h c) = 0) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) (ecProg P k) (bw x z φ)
      (bw x z φ) := by
  rw [ecProg]
  refine (pas_hOp' (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (es P k false) _ _ _ _ (false + false + 1) (false + false) (fun g => rfl)
    x z φ (fun c => h0 false c) rfl hD.1 hD.2).append ?_
  exact pas_hOp' (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (es P k true) _ _ _ _ (false + true + 1) (false + true) (fun g => rfl)
    x z φ (fun c => h0 true c) rfl hD.1 hD.2

/-- **The EC gadgets of a location** pass an operator with Hamming codewords on the data blocks
and nothing on the ancillas of the EC gadgets. -/
theorem pas_ecsOf' (l : L) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4)
    (hD : ∀ q, syn (x (Sum.inl q)) = 0 ∧ syn (z (Sum.inl q)) = 0)
    (h0 : ∀ k h c, x (eb k h c) = 0 ∧ z (eb k h c) = 0) :
    ∀ qs : List Q, Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (ecsOf P l qs) (bw x z φ) (bw x z φ)
  | [] => Pas.nil _
  | q :: qs => by
    rw [ecsOf, List.flatMap_cons]
    refine Pas.append ?_ (pas_ecsOf' l x z φ hD h0 qs)
    by_cases hl : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hl]
      exact pas_ecProg' β₀ had₀ ph₀ dg₀ _ x z φ (hD _) (h0 _)
    · rw [dite_eq_right hl]
      exact Pas.nil _

end FTBlocks

/-! ### Exact passes with given cells -/

section XPas

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **An exact pass along a program with given cells**: the operator `π` becomes `π'` along `P`
with suitable source bits, the cell of every location with the flip `F` and the sign bit `A`,
and with the constant `K` where it has a sign bit. -/
inductive XPas (β h p d F A K : L → Bool) : List (L × Op Q) → Pauli Q → Pauli Q → Prop
  | nil (π : Pauli Q) : XPas β h p d F A K [] π π
  | cons {y : L × Op Q} {P : List (L × Op Q)} {π π' π'' : Pauli Q} (g c : Bool) :
      xStep (β y.1) (h y.1) (p y.1) (d y.1) g y.2 π = (π', F y.1, A y.1, c) →
      (A y.1 = true → c = K y.1) →
      XPas β h p d F A K P π' π'' → XPas β h p d F A K (y :: P) π π''

variable {β h p d F A K : L → Bool}

omit [DecidableEq L] in
/-- Exact passes along two programs compose along their concatenation. -/
theorem XPas.append {P₁ P₂ : List (L × Op Q)} {π π' π'' : Pauli Q} :
    XPas β h p d F A K P₁ π π' → XPas β h p d F A K P₂ π' π'' →
      XPas β h p d F A K (P₁ ++ P₂) π π''
  | .nil _, h₂ => h₂
  | .cons g c hy hk h₁, h₂ => .cons g c hy hk (h₁.append h₂)

omit [DecidableEq L] in
/-- A clean pass is an exact pass whose cells have no flip and no sign bit. -/
theorem Pas.toXPas {P : List (L × Op Q)} {π π' : Pauli Q} (hP : Pas β h p d P π π')
    (hc : ∀ y ∈ P, F y.1 = false ∧ A y.1 = false) : XPas β h p d F A K P π π' := by
  induction hP with
  | nil π => exact .nil π
  | @cons y P π π' π'' g c hy _ ih =>
    obtain ⟨hF, hA⟩ := hc y List.mem_cons_self
    refine .cons g c (by rw [hy, hF, hA]) (fun h => absurd (hA.symm.trans h) Bool.false_ne_true)
      (ih fun z hz => hc z (List.mem_cons_of_mem _ hz))

/-- **An exact pass is an exact frame** with the flips, the sign bits and the constants of the
pass on its cells, for some source bits. -/
theorem XPas.exists_xRun {P : List (L × Op Q)} {π π' : Pauli Q}
    (hP : XPas β h p d F A K P π π') (hnd : (P.map Prod.fst).Nodup) :
    ∃ g : L → Bool, ∀ W : XFr L Q, W.π = π →
      (xRun β h p d g P W).π = π' ∧
      (∀ l, (xRun β h p d g P W).c l = if l ∈ P.map Prod.fst then F l else W.c l) ∧
      (∀ l, (xRun β h p d g P W).a l = if l ∈ P.map Prod.fst then A l else W.a l) ∧
      (∀ l ∈ P.map Prod.fst, A l = true → (xRun β h p d g P W).k l = K l) ∧
      ∀ l, l ∉ P.map Prod.fst → (xRun β h p d g P W).k l = W.k l := by
  induction hP with
  | nil π =>
    exact ⟨0, fun W hW => ⟨hW, fun l => by simp [xRun], fun l => by simp [xRun],
      fun l hl => by simp at hl, fun l _ => rfl⟩⟩
  | @cons y P π π' π'' b c hy hk _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨g, hg⟩ := ih hnd.2
    refine ⟨Function.update g y.1 b, fun W hW => ?_⟩
    have hgP : ∀ z ∈ P, Function.update g y.1 b z.1 = g z.1 := fun z hz =>
      Function.update_of_ne (fun e => hnd.1 (by rw [← e]; exact List.mem_map_of_mem hz)) _ _
    have e1 : xRun β h p d (Function.update g y.1 b) (y :: P) W =
        xRun β h p d g P ⟨Function.update W.c y.1 (F y.1), Function.update W.a y.1 (A y.1),
          Function.update W.k y.1 c, π'⟩ := by
      simp only [xRun, Function.update_self, hW, hy]
      exact xRun_congr P _ hgP
    rw [e1]
    obtain ⟨i1, i2, i3, i4, i5⟩ := hg ⟨Function.update W.c y.1 (F y.1),
      Function.update W.a y.1 (A y.1), Function.update W.k y.1 c, π'⟩ rfl
    refine ⟨i1, fun l => ?_, fun l => ?_, fun l hl hA => ?_, fun l hl => ?_⟩
    · rw [i2]
      by_cases hlP : l ∈ P.map Prod.fst
      · simp [hlP]
      · by_cases hly : l = y.1
        · subst hly
          simp [hlP]
        · simp [hlP, hly]
    · rw [i3]
      by_cases hlP : l ∈ P.map Prod.fst
      · simp [hlP]
      · by_cases hly : l = y.1
        · subst hly
          simp [hlP]
        · simp [hlP, hly]
    · by_cases hlP : l ∈ P.map Prod.fst
      · exact i4 l hlP hA
      · have hly : l = y.1 := by
          rcases List.mem_cons.mp hl with h' | h'
          exacts [h', absurd h' hlP]
        subst hly
        rw [i5 _ hlP]
        exact (Function.update_self _ _ _).trans (hk hA)
    · rw [List.map_cons, List.mem_cons, not_or] at hl
      rw [i5 l hl.2]
      exact Function.update_of_ne hl.1 _ _

end XPas

/-! ### Exact steps on operators of the blocks -/

section Steps

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Removing a qubit** from the operator `i^φ X^x Z^z` erases its two bits and keeps the
phase. -/
theorem offQ_bp_update (x z : Q → Bool) (φ : ZMod 4) (r : Q) :
    offQ (bp x z φ) r = bp (Function.update x r false) (Function.update z r false) φ := by
  ext j
  · rw [offQ_x]
    by_cases hj : j = r
    · subst hj
      simp [bp]
    · simp [bp, hj]
  · rw [offQ_z]
    by_cases hj : j = r
    · subst hj
      simp [bp]
    · simp [bp, hj]
  · simp only [offQ, GenPauli.mul_phase, GenPauli.inv_phase, Pauli.inv_x, bp, neg_zero,
      zero_add, dotProduct_single, Pi.single_eq_same]
    have e : ∀ a : F2, F2.toPhase a + F2.toPhase a = 0 := by decide
    rw [add_assoc, e, add_zero]

/-- **A preparation** of a qubit where the operator may act: the cell flips by the bit of the
other basis and takes the sign of the bit of the basis, and the source bit `g` adds the
prepared operator. -/
theorem xStep_prep_bp_gen (β h p d g : Bool) (x z : Q → Bool) (φ : ZMod 4) (r : Q) :
    xStep β h p d g (.prep r) (bp x z φ) =
      (bp (Function.update x r (β && g)) (Function.update z r (!β && g)) φ,
        if β then z r else x r, if β then x r else z r, if β then false else x r) := by
  have e := xStep_prep_bp β h p d g (Function.update x r false) (Function.update z r false) φ r
    (Function.update_self _ _ _) (Function.update_self _ _ _)
  simp only [Function.update_idem] at e
  have e1 := congrArg Prod.fst e
  simp only [xStep, offQ_bp_update, Function.update_idem] at e1 ⊢
  refine Prod.ext e1 ?_
  cases β <;> cases hx : x r <;> cases hz : z r <;> simp [bp, boolOf, hx, hz]

end Steps

section Steps2

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The bit of the element of `F2` of a bit is the bit. -/
theorem boolOf_bf (b : Bool) : boolOf (F2.ofBool b) = b := by
  cases b <;> rfl

/-- **A measurement** with the source bit `g`: the cell flips by the bit of the other basis,
takes the sign bit `g`, and the source adds the measured operator. -/
theorem xStep_meas_bp_gen (β h p d g : Bool) (x z : Q → Bool) (φ : ZMod 4) (r : Q) :
    xStep β h p d g (.meas r) (bp x z φ) =
      (if β then bp (Function.update x r (x r + g)) z (φ + if z r && g then 2 else 0)
        else bp x (Function.update z r (z r + g)) φ,
        if β then z r else x r, g, if β then z r else x r) := by
  have ex : Function.update x r (x r + false) = x := by
    rw [Bool.add_false]
    exact Function.update_eq_self _ _
  have ez : Function.update z r (z r + false) = z := by
    rw [Bool.add_false]
    exact Function.update_eq_self _ _
  cases β <;> cases g
  · simp [xStep, abit, bp, boolOf_bf]
  · simp only [xStep, abit, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    refine Prod.ext (GenPauli.ext ?_ ?_ ?_) ?_
    · simp [bp, sq_x]
    · simp only [GenPauli.mul_z, sq_z, ↓reduceIte, bp]
      rw [F2.add_single_eq_update, bf_update, bf_add]
      rfl
    · simp [bp, QCoh.sq]
    · simp [bp, boolOf_bf]
  · simp [xStep, abit, bp, boolOf_bf]
  · simp only [xStep, abit, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    refine Prod.ext (GenPauli.ext ?_ ?_ ?_) ?_
    · simp only [GenPauli.mul_x, sq_x, Bool.false_eq_true, ↓reduceIte, bp]
      rw [F2.add_single_eq_update, bf_update, bf_add]
      rfl
    · simp [bp, sq_z]
    · simp only [GenPauli.mul_phase, bp, QCoh.sq, Bool.false_eq_true, ↓reduceIte,
        dotProduct_single, mul_one, add_zero, Bool.and_true]
      cases hz : z r <;> simp [F2.toPhase_one]
    · simp [bp, boolOf_bf]

end Steps2

section BlockSteps

variable {L B : Type} [Fintype B] [DecidableEq B] {β h p d F A K : L → Bool}

/-- **Transversal preparations of a block carrying an operator**: the cells flip by the bits of
the other basis and take the signs of the bits of their basis, and the source bits `sx` (in the
basis `X`) and `sz` (in the basis `Z`) give the new words. -/
theorem xpas_tprep (lab : Fin 7 → L) (b : B) (sx sz : W7) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (x z : B → W7) (φ : ZMod 4),
      (∀ i ∈ is, F (lab i) = (if β (lab i) then z b i else x b i) ∧
        A (lab i) = (if β (lab i) then x b i else z b i) ∧
        (A (lab i) = true → K (lab i) = (if β (lab i) then false else x b i))) →
      XPas β h p d F A K (is.map fun i => (lab i, .prep (b, i))) (bw x z φ)
        (bw (Function.update x b fun j => if j ∈ is then β (lab j) && sx j else x b j)
          (Function.update z b fun j => if j ∈ is then !β (lab j) && sz j else z b j) φ)
  | [], _, x, z, φ, _ => by
    rw [update_ite_nil, update_ite_nil]
    exact XPas.nil _
  | i :: is, hnd, x, z, φ, hc => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hF, hA, hK⟩ := hc i List.mem_cons_self
    have hs := xStep_prep_bp_gen (β (lab i)) (h (lab i)) (p (lab i)) (d (lab i))
      (if β (lab i) then sx i else sz i) (fun r => x r.1 r.2) (fun r => z r.1 r.2) φ (b, i)
    have e1 : (β (lab i) && if β (lab i) then sx i else sz i) = (β (lab i) && sx i) := by
      cases β (lab i) <;> rfl
    have e2 : (!β (lab i) && if β (lab i) then sx i else sz i) = (!β (lab i) && sz i) := by
      cases β (lab i) <;> rfl
    rw [e1, e2, uncurry_update, uncurry_update] at hs
    refine XPas.cons (π' := bw (Function.update x b (Function.update (x b) i (β (lab i) && sx i)))
      (Function.update z b (Function.update (z b) i (!β (lab i) && sz i))) φ)
      (if β (lab i) then sx i else sz i) (if β (lab i) then false else x b i)
      (by rw [hF, hA]; exact hs) (fun h' => (hK h').symm) ?_
    have key := xpas_tprep lab b sx sz is hnd.2
      (Function.update x b (Function.update (x b) i (β (lab i) && sx i)))
      (Function.update z b (Function.update (z b) i (!β (lab i) && sz i))) φ (fun j hj => by
        have hji : j ≠ i := fun e => hnd.1 (e ▸ hj)
        simpa [Function.update_of_ne hji] using hc j (List.mem_cons_of_mem _ hj))
    simp only [Function.update_self] at key
    rwa [update_ite_cons x b (fun j => β (lab j) && sx j) _ i is hnd.1 (fun _ _ => rfl),
      update_ite_cons z b (fun j => !β (lab j) && sz j) _ i is hnd.1 (fun _ _ => rfl)] at key

/-- **A transversal measurement of a block carrying an operator** in the basis `bβ`, with the
source bits `s`: the cells flip by the bits of the other basis and take the sign bits `s`, and
the sources add the measured operator. -/
theorem xpas_tmeas (lab : Fin 7 → L) (b : B) (bβ : Bool) (hβ : ∀ i, β (lab i) = bβ) (s : W7) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (x z : B → W7) (φ : ZMod 4),
      (∀ i ∈ is, F (lab i) = (if bβ then z b i else x b i) ∧ A (lab i) = s i ∧
        (s i = true → K (lab i) = (if bβ then z b i else x b i))) →
      XPas β h p d F A K (is.map fun i => (lab i, .meas (b, i))) (bw x z φ)
        (if bβ then bw (Function.update x b fun j => if j ∈ is then x b j + s j else x b j) z
            (φ + (is.map fun j => if z b j && s j then (2 : ZMod 4) else 0).sum)
          else bw x (Function.update z b fun j => if j ∈ is then z b j + s j else z b j) φ)
  | [], _, x, z, φ, _ => by
    rw [update_ite_nil, update_ite_nil]
    cases bβ <;> simpa using XPas.nil _
  | i :: is, hnd, x, z, φ, hc => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hF, hA, hK⟩ := hc i List.mem_cons_self
    have hji : ∀ j ∈ is, j ≠ i := fun j hj e => hnd.1 (e ▸ hj)
    have hs := xStep_meas_bp_gen (β (lab i)) (h (lab i)) (p (lab i)) (d (lab i)) (s i)
      (fun r => x r.1 r.2) (fun r => z r.1 r.2) φ (b, i)
    rw [hβ] at hs
    cases bβ
    · simp only [Bool.false_eq_true, ↓reduceIte, uncurry_update] at hs ⊢
      refine XPas.cons (π' := bw x (Function.update z b (Function.update (z b) i (z b i + s i))) φ)
        (s i) (x b i) (by simp only [hβ, hF, hA, Bool.false_eq_true, ↓reduceIte]; exact hs)
        (fun h' => (hK (hA ▸ h')).symm) ?_
      have key := xpas_tmeas lab b false hβ s is hnd.2 x
        (Function.update z b (Function.update (z b) i (z b i + s i))) φ (fun j hj => by
          simpa [Function.update_of_ne (hji j hj)] using hc j (List.mem_cons_of_mem _ hj))
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self] at key
      rwa [update_ite_cons z b (fun j => z b j + s j) _ i is hnd.1
        (fun j hj => by rw [Function.update_of_ne (hji j hj)])] at key
    · simp only [↓reduceIte, uncurry_update] at hs ⊢
      refine XPas.cons (π' := bw (Function.update x b (Function.update (x b) i (x b i + s i))) z
        (φ + if z b i && s i then 2 else 0)) (s i) (z b i)
        (by simp only [hβ, hF, hA, ↓reduceIte]; exact hs) (fun h' => (hK (hA ▸ h')).symm) ?_
      have key := xpas_tmeas lab b true hβ s is hnd.2
        (Function.update x b (Function.update (x b) i (x b i + s i))) z
        (φ + if z b i && s i then 2 else 0) (fun j hj => by
          simpa [Function.update_of_ne (hji j hj)] using hc j (List.mem_cons_of_mem _ hj))
      simp only [↓reduceIte, Function.update_self] at key
      rw [update_ite_cons x b (fun j => x b j + s j) _ i is hnd.1
        (fun j hj => by rw [Function.update_of_ne (hji j hj)]), add_assoc] at key
      rwa [List.map_cons, List.sum_cons]

end BlockSteps

section BlockEnc

variable {L B : Type} [Fintype B] [DecidableEq B] {β h p d F A K : L → Bool}

omit [Fintype B] [DecidableEq B] in
/-- The labels of an encoder: seven preparations and nine `CNOT`s. -/
theorem encLabels_map_encOp (le : EncLoc → L) (b : B) :
    encLabels.map (fun e => (le e, encOp b e)) =
      (List.finRange 7).map (fun i => (le (Sum.inl i), Op.prep (b, i))) ++
        (List.finRange 9).map fun j => (le (Sum.inr j), Op.cnot (b, src j) (b, tgt j)
          fun e => src_ne_tgt j (congrArg Prod.snd e)) := by
  simp only [encLabels, List.map_append, List.map_map]
  rfl

/-- **The encoder of a block carrying an operator**: its seven preparations flip their cells by
the bits of the other basis and give them the signs of the bits of their basis, and the encoder
creates any Hamming codeword of the type of its stabilizers and any codeword of the simplex code
of the other type. -/
theorem xpas_enc (le : EncLoc → L) (b : B) (pol : Bool) (hβ : ∀ e, β (le e) = pol + encBasis e)
    (x z : B → W7) (φ : ZMod 4) (ax az : W7)
    (hax : if pol then syn ax = 0 else Exact ax false)
    (haz : if pol then Exact az false else syn az = 0)
    (hc : ∀ i, F (le (Sum.inl i)) = (if β (le (Sum.inl i)) then z b i else x b i) ∧
      A (le (Sum.inl i)) = (if β (le (Sum.inl i)) then x b i else z b i) ∧
      (A (le (Sum.inl i)) = true →
        K (le (Sum.inl i)) = (if β (le (Sum.inl i)) then false else x b i)))
    (hcn : ∀ j, F (le (Sum.inr j)) = false ∧ A (le (Sum.inr j)) = false) :
    XPas β h p d F A K (encLabels.map fun e => (le e, encOp b e)) (bw x z φ)
      (bw (Function.update x b ax) (Function.update z b az) φ) := by
  rw [encLabels_map_encOp]
  have h1 := xpas_tprep (β := β) (h := h) (p := p) (d := d) (F := F) (A := A) (K := K)
    (fun i => le (Sum.inl i)) b ax az (List.finRange 7) (List.nodup_finRange 7) x z φ
    (fun i _ => hc i)
  have h2 := pas_encCnot (β := β) (h := h) (p := p) (d := d) (fun j => le (Sum.inr j)) b pol
    (fun j => by rw [hβ]; cases pol <;> rfl) (fun j e => src_ne_tgt j (congrArg Prod.snd e))
    (List.finRange 9)
  refine h1.append (Pas.toXPas ?_ fun y hy => ?_)
  · convert h2 _ _ φ using 2
    · simp only [Function.update_idem, Function.update_self, List.mem_finRange, ↓reduceIte, hβ]
      rw [encX_mask' pol ax hax]
    · simp only [Function.update_idem, Function.update_self, List.mem_finRange, ↓reduceIte, hβ]
      rw [encZ_mask' pol az haz]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact hcn j

end BlockEnc

/-- The empty word satisfies the condition of the words of type `X` of an encoder. -/
theorem encX_zero (pol : Bool) : if pol then syn (0 : W7) = 0 else Exact 0 false := by
  cases pol
  · exact exact_zero
  · decide

/-- The empty word satisfies the condition of the words of type `Z` of an encoder. -/
theorem encZ_zero (pol : Bool) : if pol then Exact (0 : W7) false else syn 0 = 0 := by
  cases pol
  · decide
  · exact exact_zero

section BlockP0

variable {L B : Type} [Fintype B] [DecidableEq B] {β h p d F A K : L → Bool}

/-- **The verified preparation `P0` on a block carrying an operator**: its output copy `blk 0`
is the block; the preparations of its encoder absorb the operator, and it creates on the block a
codeword of each type that its comparisons do not read. -/
theorem xpas_pOp0 (lab : PLoc → L) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (pol : Bool) (hβ : ∀ q, β (lab q) = pol + p0Basis q) (x z : B → W7) (φ : ZMod 4)
    (h12 : ∀ c, c ≠ 0 → x (blk c) = 0 ∧ z (blk c) = 0) (ax az : W7)
    (hax : if pol then syn ax = 0 else Exact ax false)
    (haz : if pol then Exact az false else syn az = 0)
    (hax0 : pol = false → ax = 0) (haz0 : pol = true → az = 0)
    (hc : ∀ i, F (lab (Sum.inl (0, Sum.inl i))) =
        (if β (lab (Sum.inl (0, Sum.inl i))) then z (blk 0) i else x (blk 0) i) ∧
      A (lab (Sum.inl (0, Sum.inl i))) =
        (if β (lab (Sum.inl (0, Sum.inl i))) then x (blk 0) i else z (blk 0) i) ∧
      (A (lab (Sum.inl (0, Sum.inl i))) = true → K (lab (Sum.inl (0, Sum.inl i))) =
        (if β (lab (Sum.inl (0, Sum.inl i))) then false else x (blk 0) i)))
    (hcn : ∀ j, F (lab (Sum.inl (0, Sum.inr j))) = false ∧
      A (lab (Sum.inl (0, Sum.inr j))) = false)
    (hr : ∀ c e, c ≠ 0 → F (lab (Sum.inl (c, e))) = false ∧ A (lab (Sum.inl (c, e))) = false)
    (hm : ∀ r, F (lab (Sum.inr r)) = false ∧ A (lab (Sum.inr r)) = false) :
    XPas β h p d F A K (pLabels.map fun q => (lab q, pOp blk hblk q)) (bw x z φ)
      (bw (Function.update x (blk 0) ax) (Function.update z (blk 0) az) φ) := by
  have h01 : blk 0 ≠ blk 1 := fun e => absurd (hblk e) (by decide)
  have h02 : blk 0 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  set x' := Function.update x (blk 0) ax with hx'
  set z' := Function.update z (blk 0) az with hz'
  have hx1 : x' (blk 1) = 0 := by
    rw [hx', Function.update_of_ne h01.symm]; exact (h12 1 (by decide)).1
  have hz1 : z' (blk 1) = 0 := by
    rw [hz', Function.update_of_ne h01.symm]; exact (h12 1 (by decide)).2
  have hx2 : x' (blk 2) = 0 := by
    rw [hx', Function.update_of_ne h02.symm]; exact (h12 2 (by decide)).1
  have hz2 : z' (blk 2) = 0 := by
    rw [hz', Function.update_of_ne h02.symm]; exact (h12 2 (by decide)).2
  have ex1 : Function.update x' (blk 1) 0 = x' := Function.update_eq_self_iff.mpr hx1.symm
  have ez1 : Function.update z' (blk 1) 0 = z' := Function.update_eq_self_iff.mpr hz1.symm
  have ex2 : Function.update x' (blk 2) 0 = x' := Function.update_eq_self_iff.mpr hx2.symm
  have ez2 : Function.update z' (blk 2) 0 = z' := Function.update_eq_self_iff.mpr hz2.symm
  rw [pLabels_map]
  have l0 : (encLabels.map fun e => (lab (Sum.inl (0, e)), pOp blk hblk (Sum.inl (0, e)))) =
      encLabels.map fun e => (lab (Sum.inl (0, e)), encOp (blk 0) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  have l1 : (encLabels.map fun e => (lab (Sum.inl (1, e)), pOp blk hblk (Sum.inl (1, e)))) =
      encLabels.map fun e => (lab (Sum.inl (1, e)), encOp (blk 1) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  have l2 : (encLabels.map fun e => (lab (Sum.inl (2, e)), pOp blk hblk (Sum.inl (2, e)))) =
      encLabels.map fun e => (lab (Sum.inl (2, e)), encOp (blk 2) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  rw [l0, l1, l2]
  have e0 := xpas_enc (β := β) (h := h) (p := p) (d := d) (F := F) (A := A) (K := K)
    (fun e => lab (Sum.inl (0, e))) (blk 0) pol (fun e => hβ _) x z φ ax az hax haz hc hcn
  have e1 := pas_enc' (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (1, e))) (blk 1)
    pol (fun e => hβ _) x' z' φ hx1 hz1 0 0 (encX_zero pol) (encZ_zero pol)
  have e2 := pas_enc' (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (2, e))) (blk 2)
    pol (fun e => hβ _) x' z' φ hx2 hz2 0 0 (encX_zero pol) (encZ_zero pol)
  rw [ex1, ez1] at e1
  rw [ex2, ez2] at e2
  have hv : ∀ c : Fin 3, c ≠ 0 → (x' (blk c) = if pol then 0 else x' (blk 0)) ∧
      (z' (blk c) = if pol then z' (blk 0) else 0) := by
    intro c hc0
    have hxc : x' (blk c) = 0 := by
      rw [hx', Function.update_of_ne fun e => hc0 (hblk e)]; exact (h12 c hc0).1
    have hzc : z' (blk c) = 0 := by
      rw [hz', Function.update_of_ne fun e => hc0 (hblk e)]; exact (h12 c hc0).2
    rw [hxc, hzc, hx', hz', Function.update_self, Function.update_self]
    cases pol
    · exact ⟨(hax0 rfl).symm, rfl⟩
    · exact ⟨rfl, (haz0 rfl).symm⟩
  have c0 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (0, false, i)))
    (fun i => lab (Sum.inr (0, true, i))) (blk 0) (blk (0 : Fin 2).succ)
    (fun i e => Fin.succ_ne_zero (0 : Fin 2) (hblk (congrArg Prod.fst e)).symm) pol
    (fun i => by rw [hβ]; cases pol <;> rfl) (fun i => by rw [hβ]; cases pol <;> rfl) x' z' φ
    (hv 1 (by decide)).1 (hv 1 (by decide)).2
  have c1 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (1, false, i)))
    (fun i => lab (Sum.inr (1, true, i))) (blk 0) (blk (1 : Fin 2).succ)
    (fun i e => Fin.succ_ne_zero (1 : Fin 2) (hblk (congrArg Prod.fst e)).symm) pol
    (fun i => by rw [hβ]; cases pol <;> rfl) (fun i => by rw [hβ]; cases pol <;> rfl) x' z' φ
    (hv 2 (by decide)).1 (hv 2 (by decide)).2
  rw [show Function.update x' (blk (0 : Fin 2).succ) 0 = x' from ex1,
    show Function.update z' (blk (0 : Fin 2).succ) 0 = z' from ez1] at c0
  rw [show Function.update x' (blk (1 : Fin 2).succ) 0 = x' from ex2,
    show Function.update z' (blk (1 : Fin 2).succ) 0 = z' from ez2] at c1
  refine (((e0.append (e1.toXPas ?_)).append (e2.toXPas ?_)).append (c0.toXPas ?_)).append
    (c1.toXPas ?_)
  · intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
    exact hr 1 e (by decide)
  · intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
    exact hr 2 e (by decide)
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy <;>
      exact hm _
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy <;>
      exact hm _

end BlockP0

/-- **The cells of a gadget that a lifted operator flips or reads**, from a word `w` on the
seven positions: the preparations of the encoder of the output copy of a preparation gadget, and
the transversal measurement of a measurement gadget. -/
def gadCell {Q : Type} (op : Op Q) (w : W7) (g : HLoc) : Bool :=
  match op, g with
  | .prep _, Sum.inl (Sum.inl (c, Sum.inl i)) => decide (c = 0) && w i
  | .meas _, Sum.inr (b, i) => b && w i
  | _, _ => false

/-- The word `lamB` of a choice between two bits, in the basis of a preparation of an encoder. -/
theorem lamB_ite_enc (β a b : Bool) (i : Fin 7) :
    lamB (if β then a else b) i = if β + encBasis (Sum.inl i) then lamB a i else lamB b i := by
  revert i
  cases β <;> cases a <;> cases b <;> decide

/-- A position of the word `lamB` is a position of `lamW`. -/
theorem lamW_of_lamB {b : Bool} {i : Fin 7} (h : lamB b i = true) : lamW i = true :=
  (Bool.and_eq_true _ _).mp h |>.2

/-- The constant of a preparation of the encoder at a position of `lamW`. -/
theorem prep_K_lamW (β x : Bool) {i : Fin 7} (hl : lamW i = true) :
    (if β + encBasis (Sum.inl i) then false else lamB x i) = if β then false else x := by
  rw [encBasis_of_lamW i hl]
  simp [lamB, hl]

section FTGad

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool) {F A K : Site P → Bool}

/-- **The gadget of a preparation on a block carrying a lifted operator**: the preparations of
the encoder of the data block absorb the operator `X^(x λ) Z^(z λ)`, flipping their cells by the
bits of the other basis and giving them the signs of the bits of the basis, and the gadget
creates `X^(s λ)` (basis `X`) or `Z^(s λ)` (basis `Z`). -/
theorem xpas_gad_prep (l : L) (q : Q) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4) (xq zq s : Bool)
    (hxq : x (Sum.inl q) = lamB xq) (hzq : z (Sum.inl q) = lamB zq)
    (h0 : ∀ c, x (gb l c) = 0 ∧ z (gb l c) = 0)
    (hF : ∀ g, F (gs P l g) = gadCell (.prep q) (lamB (if β₀ l then zq else xq)) g)
    (hA : ∀ g, A (gs P l g) = gadCell (.prep q) (lamB (if β₀ l then xq else zq)) g)
    (hK : ∀ g, A (gs P l g) = true → K (gs P l g) = if β₀ l then false else xq) :
    XPas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) F A K
      (gProg (gs P l) (gadOp l (.prep q))) (bw x z φ)
      (bw (Function.update x (Sum.inl q) (lamB (β₀ l && s)))
        (Function.update z (Sum.inl q) (lamB (!β₀ l && s))) φ) := by
  rw [gProg_eq]
  have hax : if β₀ l then syn (lamB (β₀ l && s)) = 0 else Exact (lamB (β₀ l && s)) false := by
    cases β₀ l
    · exact exact_zero
    · exact syn_lamB _
  have haz : if β₀ l then Exact (lamB (!β₀ l && s)) false else syn (lamB (!β₀ l && s)) = 0 := by
    cases β₀ l
    · exact syn_lamB _
    · exact exact_zero
  have h12 : ∀ c : Fin 3, c ≠ 0 → x (prepBlk q l c) = 0 ∧ z (prepBlk q l c) = 0 := by
    intro c hc
    fin_cases c
    · exact absurd rfl hc
    · exact h0 1
    · exact h0 2
  have hc : ∀ i : Fin 7, F (gs P l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
        (if β₀ l + encBasis (Sum.inl i) then z (Sum.inl q) i else x (Sum.inl q) i) ∧
      A (gs P l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
        (if β₀ l + encBasis (Sum.inl i) then x (Sum.inl q) i else z (Sum.inl q) i) ∧
      (A (gs P l (Sum.inl (Sum.inl (0, Sum.inl i)))) = true →
        K (gs P l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
          (if β₀ l + encBasis (Sum.inl i) then false else x (Sum.inl q) i)) := by
    intro i
    have eA : A (gs P l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
        lamB (if β₀ l then xq else zq) i := by
      rw [hA]
      exact Bool.true_and _
    refine ⟨?_, ?_, fun hAi => ?_⟩
    · rw [hF, hxq, hzq, ← lamB_ite_enc]
      exact Bool.true_and _
    · rw [eA, hxq, hzq, lamB_ite_enc]
    · rw [hK _ hAi, hxq, prep_K_lamW _ _ (lamW_of_lamB (eA ▸ hAi))]
  have h1 := xpas_pOp0 (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (F := F) (A := A) (K := K) (fun r => gs P l (Sum.inl r)) (prepBlk q l)
    (prepBlk_injective q l) (β₀ l) (fun r => rfl) x z φ h12 _ _ hax haz
    (fun hb => by rw [hb]; rfl) (fun hb => by rw [hb]; rfl) hc
    (fun j => by rw [hF, hA]; exact ⟨rfl, rfl⟩)
    (fun c e hc0 => by
      rw [hF, hA]
      rcases e with i | j
      · simp [gadCell, hc0]
      · exact ⟨rfl, rfl⟩)
    (fun r => by rw [hF, hA]; exact ⟨rfl, rfl⟩)
  have hx0 : Function.update x (Sum.inl q) (lamB (β₀ l && s)) (gb l 0) 0 = false := by
    rw [Function.update_of_ne (show (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl q from Sum.inr_ne_inl)]
    exact congrFun (h0 0).1 0
  have hz0 : Function.update z (Sum.inl q) (lamB (!β₀ l && s)) (gb l 0) 0 = false := by
    rw [Function.update_of_ne (show (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl q from Sum.inr_ne_inl)]
    exact congrFun (h0 0).2 0
  refine (h1.append ((pas_idle _ (gb l 0) 0 _ _ φ hx0 hz0 _).toXPas ?_)).append
    ((pas_idle _ (gb l 0) 0 _ _ φ hx0 hz0 _).toXPas ?_)
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    rw [hF, hA]
    exact ⟨rfl, rfl⟩
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    rw [hF, hA]
    exact ⟨rfl, rfl⟩

end FTGad

section FTGadMeas

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool) {F A K : Site P → Bool}

omit [Fintype Q] [Fintype L] in
/-- The block of the qubit of a measurement is not an ancilla copy of its gadget. -/
theorem gb_ne_inl (l : L) (c : Fin 3) (q : Q) : (gb l c : BN Q L (Lnk P)) ≠ Sum.inl q :=
  Sum.inr_ne_inl

/-- **The gadget of a measurement in the basis `Z` on a block carrying a lifted operator**: the
ancilla `|0̄⟩` gives `Z^(s λ)`, the transversal `CNOT` copies `X^(x λ)` onto the ancilla and
`Z^(s λ)` onto the data block, and the transversal measurement flips its cells by `x λ` and gives
them the signs of `s λ`, leaving `X^(x λ)` on the measured ancilla. -/
theorem xpas_gad_measZ (l : L) (q : Q) (hb : β₀ l = false) (x z : BN Q L (Lnk P) → W7)
    (φ : ZMod 4) (xq zq s : Bool) (hxq : x (Sum.inl q) = lamB xq)
    (hzq : z (Sum.inl q) = lamB zq) (h0 : ∀ c, x (gb l c) = 0 ∧ z (gb l c) = 0)
    (hF : ∀ g, F (gs P l g) = gadCell (.meas q) (lamB xq) g)
    (hA : ∀ g, A (gs P l g) = gadCell (.meas q) (lamB s) g)
    (hK : ∀ g, A (gs P l g) = true → K (gs P l g) = xq) :
    XPas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) F A K
      (gProg (gs P l) (gadOp l (.meas q))) (bw x z φ)
      (bw (Function.update x (gb l 0) (lamB xq)) (Function.update z (Sum.inl q) (lamB (zq + s)))
        φ) := by
  rw [gProg_eq]
  have hne : (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl q := gb_ne_inl l 0 q
  have h1 := pas_pOp' (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun r => gs P l (Sum.inl r)) (gb l) (gb_injective l) (β₀ l) (fun r => rfl)
    x z φ h0 0 (lamB s) (by rw [hb]; exact exact_zero) (by rw [hb]; exact syn_lamB s)
  rw [Function.update_eq_self_iff.mpr (h0 0).1.symm] at h1
  set z1 := Function.update z (gb l 0) (lamB s) with hz1
  have h2 := pas_tcnot (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (gb l 0)
    (fun i e => hne (congrArg Prod.fst e).symm) false (fun i => hb) (Sum.inl q) (gb l 0) rfl
    (List.finRange 7) (List.nodup_finRange 7) x z1 φ
  set x2 := Function.update x (gb l 0) (lamB xq) with hx2
  set z2 := Function.update z1 (Sum.inl q) (lamB (zq + s)) with hz2
  have ex : (Function.update x (gb l 0) fun j => if j ∈ List.finRange 7 then
      x (gb l 0) j + x (Sum.inl q) j else x (gb l 0) j) = x2 := by
    rw [hx2, (h0 0).1, hxq]
    congr 1
    funext j
    simp only [List.mem_finRange, ↓reduceIte, Pi.zero_apply]
    exact Bool.false_xor _
  have ez : (Function.update z1 (Sum.inl q) fun j => if j ∈ List.finRange 7 then
      z1 (Sum.inl q) j + z1 (gb l 0) j else z1 (Sum.inl q) j) = z2 := by
    rw [hz2, hz1, Function.update_self, Function.update_of_ne hne.symm, hzq, lamB_add]
    congr 1
    funext j
    simp only [List.mem_finRange, ↓reduceIte, Pi.add_apply]
  rw [ex, ez] at h2
  have h3 := xpas_tmeas (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (F := F) (A := A) (K := K) (fun i => gs P l (Sum.inr (true, i))) (gb l 0)
    false (fun i => hb) (lamB s) (List.finRange 7) (List.nodup_finRange 7) x2 z2 φ
    (fun i _ => by
      have eA : A (gs P l (Sum.inr (true, i))) = lamB s i := by rw [hA]; exact Bool.true_and _
      refine ⟨?_, eA, fun hs => ?_⟩
      · rw [hF, hx2, Function.update_self]
        exact Bool.true_and _
      · rw [hK _ (eA ▸ hs), hx2, Function.update_self]
        simp [lamB, lamW_of_lamB hs])
  have ez3 : (Function.update z2 (gb l 0) fun j => if j ∈ List.finRange 7 then
      z2 (gb l 0) j + lamB s j else z2 (gb l 0) j) =
      Function.update z (Sum.inl q) (lamB (zq + s)) := by
    funext b
    by_cases hb0 : b = gb l 0
    · subst hb0
      simp only [Function.update_self, hz2, Function.update_of_ne hne, hz1, List.mem_finRange,
        ↓reduceIte]
      rw [(h0 0).2]
      funext j
      exact Bool.xor_self _
    · rw [Function.update_of_ne hb0, hz2]
      by_cases hq : b = Sum.inl q
      · subst hq
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hq, Function.update_of_ne hq, hz1, Function.update_of_ne hb0]
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  rw [ez3] at h3
  refine ((h1.toXPas fun y hy => ?_).append (h2.toXPas fun y hy => ?_)).append h3
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
    rw [hF, hA]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    rw [hF, hA]
    exact ⟨rfl, rfl⟩

/-- **The gadget of a measurement in the basis `X` on a block carrying a lifted operator**: the
ancilla `|+̄⟩` gives `X^(s λ)`, the transversal `CNOT` into the data copies `X^(s λ)` onto the
data block and `Z^(z λ)` onto the ancilla, and the transversal measurement flips its cells by
`z λ` and gives them the signs of `s λ`, leaving `Z^(z λ)` on the measured ancilla. -/
theorem xpas_gad_measX (l : L) (q : Q) (hb : β₀ l = true) (x z : BN Q L (Lnk P) → W7)
    (φ : ZMod 4) (xq zq s : Bool) (hxq : x (Sum.inl q) = lamB xq)
    (hzq : z (Sum.inl q) = lamB zq) (h0 : ∀ c, x (gb l c) = 0 ∧ z (gb l c) = 0)
    (hF : ∀ g, F (gs P l g) = gadCell (.meas q) (lamB zq) g)
    (hA : ∀ g, A (gs P l g) = gadCell (.meas q) (lamB s) g)
    (hK : ∀ g, A (gs P l g) = true → K (gs P l g) = zq) :
    XPas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) F A K
      (gProg (gs P l) (gadOp l (.meas q))) (bw x z φ)
      (bw (Function.update x (Sum.inl q) (lamB (xq + s))) (Function.update z (gb l 0) (lamB zq))
        (φ + if zq && s then 2 else 0)) := by
  rw [gProg_eq]
  have hne : (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl q := gb_ne_inl l 0 q
  have h1 := pas_pOp' (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun r => gs P l (Sum.inl r)) (gb l) (gb_injective l) (β₀ l) (fun r => rfl)
    x z φ h0 (lamB s) 0 (by rw [hb]; exact syn_lamB s) (by rw [hb]; exact exact_zero)
  rw [show Function.update z (gb l 0) 0 = z from Function.update_eq_self_iff.mpr (h0 0).2.symm]
    at h1
  set x1 := Function.update x (gb l 0) (lamB s) with hx1
  have h2 := pas_tcnot (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (gb l 0)
    (fun i e => hne (congrArg Prod.fst e).symm) true (fun i => hb) (gb l 0) (Sum.inl q) rfl
    (List.finRange 7) (List.nodup_finRange 7) x1 z φ
  set x2 := Function.update x1 (Sum.inl q) (lamB (xq + s)) with hx2
  set z2 := Function.update z (gb l 0) (lamB zq) with hz2
  have ex : (Function.update x1 (Sum.inl q) fun j => if j ∈ List.finRange 7 then
      x1 (Sum.inl q) j + x1 (gb l 0) j else x1 (Sum.inl q) j) = x2 := by
    rw [hx2, hx1, Function.update_self, Function.update_of_ne hne.symm, hxq, lamB_add]
    congr 1
    funext j
    simp only [List.mem_finRange, ↓reduceIte, Pi.add_apply]
  have ez : (Function.update z (gb l 0) fun j => if j ∈ List.finRange 7 then
      z (gb l 0) j + z (Sum.inl q) j else z (gb l 0) j) = z2 := by
    rw [hz2, (h0 0).2, hzq]
    congr 1
    funext j
    simp only [List.mem_finRange, ↓reduceIte, Pi.zero_apply]
    exact Bool.false_xor _
  rw [ex, ez] at h2
  have h3 := xpas_tmeas (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (F := F) (A := A) (K := K) (fun i => gs P l (Sum.inr (true, i))) (gb l 0)
    true (fun i => hb) (lamB s) (List.finRange 7) (List.nodup_finRange 7) x2 z2 φ
    (fun i _ => by
      have eA : A (gs P l (Sum.inr (true, i))) = lamB s i := by rw [hA]; exact Bool.true_and _
      refine ⟨?_, eA, fun hs => ?_⟩
      · rw [hF, hz2, Function.update_self]
        exact Bool.true_and _
      · rw [hK _ (eA ▸ hs), hz2, Function.update_self]
        simp [lamB, lamW_of_lamB hs])
  have ex3 : (Function.update x2 (gb l 0) fun j => if j ∈ List.finRange 7 then
      x2 (gb l 0) j + lamB s j else x2 (gb l 0) j) =
      Function.update x (Sum.inl q) (lamB (xq + s)) := by
    funext b
    by_cases hb0 : b = gb l 0
    · subst hb0
      simp only [Function.update_self, hx2, Function.update_of_ne hne, hx1, List.mem_finRange,
        ↓reduceIte]
      rw [(h0 0).1]
      funext j
      exact Bool.xor_self _
    · rw [Function.update_of_ne hb0, hx2]
      by_cases hq : b = Sum.inl q
      · subst hq
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hq, Function.update_of_ne hq, hx1, Function.update_of_ne hb0]
  have hph : ((List.finRange 7).map fun j => if z2 (gb l 0) j && lamB s j then (2 : ZMod 4)
      else 0).sum = if zq && s then 2 else 0 := by
    rw [hz2, Function.update_self]
    exact had_sum_lamB zq s
  simp only [↓reduceIte] at h3
  rw [ex3, hph] at h3
  refine ((h1.toXPas fun y hy => ?_).append (h2.toXPas fun y hy => ?_)).append h3
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
    rw [hF, hA]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    rw [hF, hA]
    exact ⟨rfl, rfl⟩

end FTGadMeas

section FTGadGate

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool)

omit [Fintype Q] [Fintype L] in
/-- The idle qubit of a gadget is not on a data block. -/
theorem idle_update {x : BN Q L (Lnk P) → W7} (l : L) (q : Q) (w : W7)
    (h : x (gb l 0) 0 = false) : Function.update x (Sum.inl q) w (gb l 0) 0 = false := by
  rw [Function.update_of_ne (gb_ne_inl l 0 q)]
  exact h

/-- **The gadget of a `CNOT`**, forward: the transversal `CNOT` between the data blocks, with the
effective control `c'` and target `t'` of its basis, on any operator without support on the
idle qubit. -/
theorem pas_gad_cnot' (l : L) (a c : Q) (hac : a ≠ c) (c' t' : Q)
    (hct : (c', t') = if β₀ l then (c, a) else (a, c)) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4)
    (hx0 : x (gb l 0) 0 = false) (hz0 : z (gb l 0) 0 = false) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.cnot a c hac))) (bw x z φ)
      (bw (Function.update x (Sum.inl t') (x (Sum.inl t') + x (Sum.inl c')))
        (Function.update z (Sum.inl c') (z (Sum.inl c') + z (Sum.inl t'))) φ) := by
  rw [gProg_eq]
  have hct' : ((Sum.inl c' : BN Q L (Lnk P)), (Sum.inl t' : BN Q L (Lnk P))) =
      if β₀ l then (Sum.inl c, Sum.inl a) else (Sum.inl a, Sum.inl c) := by
    cases hb : β₀ l <;> rw [hb] at hct <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] at hct ⊢ <;> rw [hct.1, hct.2] <;> exact ⟨rfl, rfl⟩
  have h1 := pas_tcnot (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl a) (Sum.inl c)
    (fun i he => hac (Sum.inl_injective (congrArg Prod.fst he))) (β₀ l) (fun i => rfl) _ _ hct'
    (List.finRange 7) (List.nodup_finRange 7) x z φ
  simp only [List.mem_finRange, ↓reduceIte] at h1
  exact ((pas_idle _ (gb l 0) 0 x z φ hx0 hz0 _).append h1).append
    (pas_idle _ (gb l 0) 0 _ _ φ (idle_update l t' _ hx0) (idle_update l c' _ hz0) _)

/-- **The gadget of a phase gate** (or of its inverse), forward: on `X^(x λ)` it adds `x λ` to
the `Z` part and the phase of one phase gate, since `λ` has three positions. -/
theorem pas_gad_wait_ph' (l : L) (q : Q) (hp : isHAt P ph₀ l = true)
    (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4) (xq : Bool) (hxq : x (Sum.inl q) = lamB xq)
    (hx0 : x (gb l 0) 0 = false) (hz0 : z (gb l 0) 0 = false) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.wait q))) (bw x z φ)
      (bw x (Function.update z (Sum.inl q) (z (Sum.inl q) + x (Sum.inl q)))
        (if dg₀ l then φ - STower.bph xq else φ + STower.bph xq)) := by
  rw [gProg_eq]
  have h1 := pas_twait_ph (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (!dg₀ l) (fun i => hp)
    (fun i => rfl) (List.finRange 7) (List.nodup_finRange 7) x z φ
  simp only [List.mem_finRange, ↓reduceIte] at h1
  rw [hxq, ph_sum_lamB, ← hxq] at h1
  have e : (φ + if !dg₀ l then STower.bph xq else -STower.bph xq) =
    if dg₀ l then φ - STower.bph xq else φ + STower.bph xq := by
    cases dg₀ l
    · rfl
    · simp [sub_eq_add_neg]
  rw [e] at h1
  exact ((pas_idle _ (gb l 0) 0 x z φ hx0 hz0 _).append h1).append
    (pas_idle _ (gb l 0) 0 _ _ _ hx0 (idle_update l q _ hz0) _)

/-- **The gadget of a Hadamard gate**, forward: it exchanges the `X` and the `Z` parts on the data
block, with the sign of one Hadamard gate, since `λ` has three positions. -/
theorem pas_gad_wait_had' (l : L) (q : Q) (hp : isHAt P ph₀ l = false)
    (hh : isHAt P had₀ l = true) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4) (xq zq : Bool)
    (hxq : x (Sum.inl q) = lamB xq) (hzq : z (Sum.inl q) = lamB zq)
    (hx0 : x (gb l 0) 0 = false) (hz0 : z (gb l 0) 0 = false) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.wait q))) (bw x z φ)
      (bw (Function.update x (Sum.inl q) (z (Sum.inl q)))
        (Function.update z (Sum.inl q) (x (Sum.inl q))) (φ + if xq && zq then 2 else 0)) := by
  rw [gProg_eq]
  have h1 := pas_twait_had (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (fun i => hp)
    (fun i => hh) (List.finRange 7) (List.nodup_finRange 7) x z φ
  simp only [List.mem_finRange, ↓reduceIte] at h1
  rw [hxq, hzq, had_sum_lamB, ← hxq, ← hzq] at h1
  exact ((pas_idle _ (gb l 0) 0 x z φ hx0 hz0 _).append h1).append
    (pas_idle _ (gb l 0) 0 _ _ _ (idle_update l q _ hx0) (idle_update l q _ hz0) _)

/-- **The gadget of a wait with no gate**, forward: it changes nothing. -/
theorem pas_gad_wait_id' (l : L) (q : Q) (hp : isHAt P ph₀ l = false)
    (hh : isHAt P had₀ l = false) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4)
    (hx0 : x (gb l 0) 0 = false) (hz0 : z (gb l 0) 0 = false) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.wait q))) (bw x z φ) (bw x z φ) := by
  rw [gProg_eq]
  exact ((pas_idle _ (gb l 0) 0 x z φ hx0 hz0 _).append
    (pas_twait_id (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
      (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (fun i => hp)
      (fun i => hh) x z φ _)).append (pas_idle _ (gb l 0) 0 x z φ hx0 hz0 _)

end FTGadGate

end QHam
