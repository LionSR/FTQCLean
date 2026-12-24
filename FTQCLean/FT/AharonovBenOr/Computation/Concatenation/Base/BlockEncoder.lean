/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerProcedures
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.CodeLibrary

/-!
# The code given by an encoder of one letter

Let `E` be an isometry which encodes one letter over a prime field in a block. A program which
corrects errors of `E` satisfies the correction clause of Definition 20, a program all of whose
operators end with `E` satisfies the range clause, and a library for errors on at most `n` letters
satisfies the local rule for the boundary of Definition 9.

Suppose that a function `d` of words finds the encoded letter, and that adding the constant word `a`
sends the encoded letter `0` to the encoded letter `a`. Then there are exact circuits for the maps
`|a⟩ ↦ E |a⟩` and `E |a⟩ ↦ |a⟩`, also on superpositions of letters. Both use the reversible map
`(x, z) ↦ (x - (z + d(x)) 1, z + d(x))`, which sends `E |a⟩ |0⟩` to `E |0⟩ |a⟩`. Only the behaviour
without faults is considered: a single fault may damage the whole block. The last circuit copies a
letter to all sites of a block and does not depend on the code.

The polynomial codes and the CSS codes are the examples.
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

section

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

/-- An arbitrary operator on at most `k` sites of a code block is written by the boundary. -/
theorem cut_supported_write (c : Code Q S) {s : Finset S} (hs : s.card ≤ k) {M : Act Q S S}
    (hm : Matrix.IsSupportedOn (X := fun _ : S => Q) M s) :
    (cut c k).write (outputBlock (M * c.embed)) :=
  ⟨_, supported_sector c hs hm, rfl⟩

/-- Copying a letter to all sites of a nonempty block is an isometry. -/
theorem repeat_gram (Q S : Ports) [Nonempty S] : (Code.repeat Q S)ᴴ * Code.repeat Q S = 1 := by
  ext a b
  rw [Matrix.mul_apply, sum_eq_single fun _ => oneBasis Q a]
  · simp only [Matrix.conjTranspose_apply, Code.repeat, Matrix.of_apply, ite_true, star_one,
      one_mul, Matrix.one_apply]
    refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) (fun _ => rfl)
    · exact (oneBasis Q).injective (congrFun h (Classical.arbitrary S))
    rw [h]
  · intro x _ hx
    simp only [Matrix.conjTranspose_apply, Code.repeat, Matrix.of_apply, ite_eq_right hx, star_zero,
      zero_mul]
  exact fun hh => (hh (mem_univ _)).elim

end

/-! ### Errors on few letters -/

section

variable {Q A B S X : Ports} {G : Alphabet Q}

/-- The operators with at most `n` damaged sites are the span of the encoding operator with
arbitrary operators on at most `n` sites. -/
theorem sector_siteImages (d : Code Q S) (n : ℕ) (T : Act Q S one) :
    T ∈ sector d n ↔ outputBlock T ∈ siteImages (outputBlock d.embed) n := by
  let e : Act Q S one ≃ₗ[ℂ] Mat (words S Q) Q :=
    Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (oneBasis Q)
  have he (T) : e T = outputBlock T := rfl
  constructor
  · intro h
    refine Submodule.span_induction
      (p := fun M _ => outputBlock M ∈ siteImages (outputBlock d.embed) n) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨s, hs, a, b, _, rfl⟩
      change outputBlock (patch (siteSplit _ s) a b d.embed) ∈ _
      rw [← overwrite_action]
      exact site_images_local (outputBlock d.embed) n (Limited.card hs)
        (overwrite_supported s a (b, ()))
    · rw [← he 0, map_zero]
      exact Submodule.zero_mem _
    · intro M N _ _ hm hn
      rw [← he (M + N), map_add]
      exact Submodule.add_mem _ hm hn
    intro a M _ hm
    rw [← he (a • M), map_smul]
    exact Submodule.smul_mem _ a hm
  intro h
  suffices hle : siteImages (outputBlock d.embed) n ≤ (sector d n).comap e.symm.toLinearMap by
    have ht : e.symm (outputBlock T) ∈ sector d n := hle h
    rwa [← he, e.symm_apply_apply] at ht
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, R, hs, hR, rfl⟩
  let M : Act Q S S := bank R
  change e.symm (e (M * d.embed)) ∈ sector d n
  rw [e.symm_apply_apply]
  exact supported_sector d hs (product_support hR)

/-- The local rule for the boundary of a coding, whose errors are the arbitrary operators on at most
`n` letters, is the local rule for the boundary of Definition 9. -/
theorem cut_rule {d : Code Q S} {c : Coding Q S} {n k m : ℕ} (hc : SiteCode c n)
    (he : c.encode = outputBlock d.embed) {P : Book G S m} (h : P.LocalRule c.full.cut k) :
    P.LocalRule (cut d n) k := by
  have hw (T : Mat (words S Q) Q) : c.cut.write T ↔ (cut d n).write T := by
    rw [hc, he]
    let H : Act Q S one := T.submatrix (Equiv.refl _) (oneBasis Q)
    have hh : outputBlock H = T := by
      ext x a
      exact congrArg (T x) ((oneBasis Q).apply_symm_apply a)
    constructor
    · exact fun h => ⟨H, (sector_siteImages d n H).mpr (hh ▸ h), hh.symm⟩
    rintro ⟨T, hT, rfl⟩
    exact (sector_siteImages d n T).mp hT
  refine h.boundary_mono (fun L hL => ?_) fun T => (hw T).mp
  let R : Act Q one S := L.submatrix (oneBasis Q) (Equiv.refl _)
  have hh : inputBlock R = L := by
    ext a x
    exact congrArg (fun b => L b x) ((oneBasis Q).apply_symm_apply a)
  refine ⟨R, fun T ht => ?_, hh.symm⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, L * outputBlock T = z • (1 : Mat Q Q) :=
    hL _ ((hw _).mpr ⟨T, ht, rfl⟩)
  refine ⟨z, ?_⟩
  rw [← hh, block_pair] at hz
  ext a b
  have hab := congrFun (congrFun hz (oneBasis _ a)) (oneBasis _ b)
  simpa [Matrix.one_apply] using hab

/-- If every fault-free branch of a circuit takes `E` to a multiple of `V`, the circuit takes `E` to
`V`. -/
theorem performs_of_branch {u : Script G A B} {E : Act Q A X} {V : Act Q B X} (hE : Eᴴ * E = 1)
    (hV : Vᴴ * V = 1) (h : ∀ {M}, Branch u 0 M → ∃ z : ℂ, M * E = z • V) : Performs u E V :=
  exact_channel u.ideal_tp hE hV fun i =>
    Submodule.mem_span_singleton.mpr ((h (ideal_branch u i)).imp fun _ hz => hz.symm)

end

/-! ### Codes given by an encoder -/

section

open TwoBlockSumBoundary.PolynomialFrame ReversibleArithmetic PolynomialMachine

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {G : Alphabet (fieldPorts p)}

local notation "κ" => ZMod p
local notation "Wd" => (I → ZMod p)

instance : Nonempty (fieldPorts p) := ⟨(0 : ZMod p)⟩

/-- The code whose encoding operator is the isometry `E`. -/
def blockCode (hI : 1 < Fintype.card I) (E : Matrix (I → ZMod p) (ZMod p) ℂ) (hE : Eᴴ * E = 1) :
    Code (fieldPorts p) (positionsOf I) where
  longer := hI
  embed := (blockEncoder E).submatrix (Equiv.refl _) (oneBasis (fieldPorts p))
  gram := by
    have h : (blockEncoder E)ᴴ * blockEncoder E = 1 := hE
    refine (Matrix.submatrix_mul_equiv (blockEncoder E)ᴴ (blockEncoder E)
      (oneBasis (fieldPorts p)) (Equiv.refl _) (oneBasis (fieldPorts p))).trans ?_
    rw [h]
    exact Matrix.submatrix_one_equiv _

variable {hI : 1 < Fintype.card I} {E : Matrix (I → ZMod p) (ZMod p) ℂ} {hE : Eᴴ * E = 1}

theorem blockCode_embed : outputBlock (blockCode hI E hE).embed = blockEncoder E := by
  ext x a
  exact congrArg (blockEncoder E x) ((oneBasis (fieldPorts p)).apply_symm_apply a)

theorem blockCode_sector (n : ℕ) (T : Act (fieldPorts p) (positionsOf I) one) :
    T ∈ sector (blockCode hI E hE) n ↔
      (show Matrix (I → ZMod p) (ZMod p) ℂ from outputBlock T) ∈ PolynomialMachine.damaged E n := by
  rw [sector_siteImages, blockCode_embed]
  exact (siteImages_iff _).symm

/-- A program on the letters of one block, as a circuit on the sites of the block. -/
def onSites (R : Program G ((cell p).many I) ((cell p).many I)) :
    Script G (positionsOf I) (positionsOf I) :=
  (R.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
    (LevelReduction.Wiring.flatten (fieldPorts p) I)).net

variable {R : Program G ((cell p).many I) ((cell p).many I)}

theorem onSites_timed : (onSites R).Timed :=
  (R.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
    (LevelReduction.Wiring.flatten (fieldPorts p) I)).timed

theorem onSites_act {n : ℕ} {M : Act (fieldPorts p) (positionsOf I) (positionsOf I)}
    (h : Branch (onSites R) n M) : R.act n M := by
  obtain ⟨N, hN, he⟩ := LevelReduction.Program.route_act (P := R)
    (⟨M, h, rfl⟩ : (R.route (LevelReduction.Wiring.flatten (fieldPorts p) I)
      (LevelReduction.Wiring.flatten (fieldPorts p) I)).act n M)
  have : (M : Matrix (I → ZMod p) (I → ZMod p) ℂ) = N := he
  rwa [this]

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

/-- A program which corrects the errors of the encoder on `q` letters satisfies the correction
clause of Definition 20. -/
theorem onSites_corrects {q : ℕ} (h : PolynomialMachine.Corrects R q E E) :
    Corrects (blockCode hI E hE) q (onSites R) := by
  refine corrects_of_sector fun i T ht => ?_
  obtain ⟨z, hz⟩ := h.damaged (onSites_act (ideal_branch _ i)) ((blockCode_sector q T).mp ht)
  exact ⟨z, output_injective ((output_mul _ T).trans (hz.trans
    (congrArg (z • ·) (blockCode_embed (hI := hI) (hE := hE)).symm)))⟩

/-- A program which sends every state to an encoded state satisfies the range clause of
Definition 20. -/
theorem onSites_range (h : ∀ A, R.act 0 A → ∃ L, A = E * L) :
    RecoveryRange (blockCode hI E hE) (onSites R) := by
  refine range_of_resets fun i => ?_
  obtain ⟨L, hL⟩ := h _ (onSites_act (ideal_branch _ i))
  let T : Act (fieldPorts p) one (positionsOf I) :=
    (show Mat (fieldPorts p) (words (positionsOf I) (fieldPorts p)) from L).submatrix
      (oneBasis _) (Equiv.refl _)
  refine ⟨T, hL.trans ?_⟩
  exact (Matrix.submatrix_mul_equiv (blockEncoder E) (show Mat (fieldPorts p)
    (words (positionsOf I) (fieldPorts p)) from L) (Equiv.refl _) (oneBasis (fieldPorts p))
      (Equiv.refl _)).symm

/-! ### Exact encoding and decoding

Let `d` be a function of words with value `a` on the words of the encoded letter `a`, and suppose
that adding the constant word `a` sends the encoded letter `0` to the encoded letter `a`. -/

/-- Subtract the letter read from a word from every site of the word, and add it to a second
register. -/
def moveLetter (d : (I → ZMod p) → ZMod p) : Equiv.Perm ((I → ZMod p) × ZMod p) where
  toFun x := (x.1 - fun _ => x.2 + d x.1, x.2 + d x.1)
  invFun x := (x.1 + fun _ => x.2, x.2 - d (x.1 + fun _ => x.2))
  left_inv x := by simp
  right_inv x := by simp

/-- One branch of the encoder, which discards the cell of the letter with outcome `y`. -/
theorem loaded_row {d : (I → ZMod p) → ZMod p} (hd : ∀ x a, E x a ≠ 0 → d x = a)
    (hs : ∀ x a, E (x + fun _ => a) a = E x 0) (y : κ) :
    selectRow Wd y * (forwardMatrix (moveLetter d).symm *
      ((E * freshState (0 : κ)) ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix id fun a => ((), a)) =
        (if y = 0 then (1 : ℂ) else 0) • E := by
  ext x a
  have hr (T : Matrix (Wd × κ) κ ℂ) : (selectRow Wd y * T) x a = T (x, y) a := by
    rw [Matrix.mul_apply, sum_eq_single (x, y)]
    · simp [selectRow]
    · rintro ⟨c, e⟩ _ hc
      have : ¬ (x = c ∧ y = e) := fun hh => hc (by rw [hh.1, hh.2])
      simp [selectRow, this]
    exact fun hh => (hh (mem_univ _)).elim
  rw [hr, pre_map, Equiv.symm_symm, Matrix.smul_apply, smul_eq_mul]
  change (E * freshState (0 : κ)) (x - fun _ => y + d x) () * (1 : Matrix κ κ ℂ) (y + d x) a = _
  rw [fresh_column, Matrix.one_apply]
  by_cases ha : y + d x = a
  · have ht := hs (x - fun _ => a) a
    rw [sub_add_cancel] at ht
    rw [ite_eq_left ha, mul_one, ha, ← ht]
    by_cases hy : y = 0
    · rw [ite_eq_left hy, one_mul]
    rw [ite_eq_right hy, zero_mul]
    by_contra hn
    exact hy (add_eq_right.mp (ha.trans (hd _ _ hn).symm))
  rw [ite_eq_right ha, mul_zero]
  by_cases hy : y = 0
  · rw [ite_eq_left hy, one_mul]
    by_contra hn
    refine ha ?_
    rw [hy, zero_add]
    exact hd _ _ (Ne.symm hn)
  rw [ite_eq_right hy, zero_mul]

/-- One branch of the decoder on the encoded letters. -/
theorem unloaded_row {d : (I → ZMod p) → ZMod p} (hd : ∀ x a, E x a ≠ 0 → d x = a)
    (hs : ∀ x a, E (x + fun _ => a) a = E x 0) (y : Wd) :
    (Matrix.of fun (b : κ) (x : Wd) => if (y, b) = moveLetter d (x, 0) then (1 : ℂ) else 0) * E =
      E y 0 • (1 : Matrix κ κ ℂ) := by
  ext b a
  have hx (x : Wd) : (y, b) = moveLetter d (x, 0) ↔
      x = (y + fun _ => b) ∧ d (y + fun _ => b) = b := by
    change (y, b) = (_, _) ↔ _
    rw [Prod.mk.injEq, zero_add]
    constructor
    · rintro ⟨h₁, h₂⟩
      have : x = y + fun _ => b := by rw [h₁, ← h₂, sub_add_cancel]
      exact ⟨this, this ▸ h₂.symm⟩
    rintro ⟨rfl, h₂⟩
    rw [h₂, add_sub_cancel_right]
    exact ⟨rfl, rfl⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [Matrix.of_apply, hx]
  by_cases hb : d (y + fun _ => b) = b
  · simp only [hb, and_true, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    by_cases ha : b = a
    · rw [ite_eq_left ha, mul_one, ← ha, hs]
    rw [ite_eq_right ha, mul_zero]
    exact Classical.byContradiction fun hn => ha (hb.symm.trans (hd _ _ hn))
  have hy : E y 0 = 0 := by
    rw [← hs y b]
    exact Classical.byContradiction fun hn => hb (hd _ _ hn)
  simp only [hb, and_false, ite_false, zero_mul, sum_const_zero, hy]

/-- Apply a permutation to a register and a second register in the state `y₀`, and discard the first
register with outcome `x`. -/
theorem discard_first {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : Equiv.Perm (X × Y)) (y₀ : Y) (x : X) :
    selectRow Y x * ((forwardMatrix e).submatrix (Equiv.prodComm Y X) (Equiv.refl _) *
      columnsOf fun a => (a, y₀)) =
        Matrix.of fun b a => if (x, b) = e (a, y₀) then (1 : ℂ) else 0 := by
  ext b a
  rw [← Matrix.mul_assoc, post_map, Matrix.mul_apply, sum_eq_single (b, x)]
  · rw [Matrix.submatrix_apply]
    change (if b = b ∧ x = x then (1 : ℂ) else 0) * forwardMatrix e (x, b) (a, y₀) = _
    rw [ite_eq_left ⟨rfl, rfl⟩, one_mul, fwd]
    rfl
  · rintro ⟨c, d⟩ _ hc
    have : ¬ (b = c ∧ x = d) := fun hh => hc (by rw [hh.1, hh.2])
    simp only [selectRow, Matrix.of_apply, this, ite_false, zero_mul]
  exact fun hh => (hh (mem_univ _)).elim

variable [Nonempty I]

omit [Nonempty I] in
/-- A program which prepares a block, on the registers of the block. -/
def preparedBlock (P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I)) :
    Program (polynomialAlphabet p) (vacuum p) (registers p I) :=
  P.route (Wiring.refl _) (Wiring.flatten (fieldPorts p) I)

/-- Encode a letter: prepare the encoded letter `0` in a fresh block with the program `P`, move the
letter into the block, and discard its cell. -/
def loadLetter (P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I))
    (d : (I → ZMod p) → ZMod p) : Program (polynomialAlphabet p) (cell p) (registers p I) :=
  let P' := preparedBlock P
  ((((extraWait P' 1).par (extraWait (PolynomialMachine.hold (cell p)) P'.time) (by
    rw [wait_time, wait_time, PolynomialMachine.hold_time, add_comm])).route
      (Wiring.addLeft (cell p)) (Wiring.refl _)).seq
    (PolynomialMachine.reversible ((registers p I).pair (cell p)) (moveLetter d).symm)).seq
      (release (registers p I) (cell p))

/-- Every fault-free branch of the encoder sends each letter to the encoded letter, with an
amplitude which does not depend on it. -/
theorem loadLetter_line {P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I)}
    (hP : P.Line (E * freshState (0 : κ))) {d : (I → ZMod p) → ZMod p}
    (hd : ∀ x a, E x a ≠ 0 → d x = a) (hs : ∀ x a, E (x + fun _ => a) a = E x 0) :
    (loadLetter P d).Line E := by
  intro T h
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((((wait_line _
    (show (preparedBlock P).Line _ from hP.route (Wiring.refl _) (Wiring.flatten (fieldPorts p) I))
      1).par
      (wait_line _ (hold_exact (cell p)).line _) _).route _ _).seq
        (reversible_line _ (moveLetter d).symm)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (registers p I) (cell p) hb
  refine ⟨z * if y = 0 then 1 else 0, ?_⟩
  rw [Matrix.mul_smul, ← smul_smul, ← loaded_row hd hs y]
  rfl

/-- Decode a block into one site: move the letter into a fresh cell, and discard the block. -/
def unloadLetter (d : (I → ZMod p) → ZMod p) :
    Program (polynomialAlphabet p) (registers p I) (cell p) :=
  let e := PolynomialMachine.reversible ((registers p I).pair (cell p)) (moveLetter d)
  ((allocate (registers p I) (cell p)).seq
    (e.route (Wiring.refl _) (Wiring.flip (cell p) (registers p I)))).seq
      (release (cell p) (registers p I))

/-- Every fault-free branch of the decoder sends each encoded letter to the letter, with an
amplitude which does not depend on it. -/
theorem unloadLetter_act {d : (I → ZMod p) → ZMod p} (hd : ∀ x a, E x a ≠ 0 → d x = a)
    (hs : ∀ x a, E (x + fun _ => a) a = E x 0) {T : Matrix κ Wd ℂ}
    (h : (unloadLetter d).act 0 T) : ∃ s : ℂ, T * E = s • (1 : Matrix κ κ ℂ) := by
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((allocate_matrix (registers p I) (cell p)).line.seq
    ((reversible_line _ (moveLetter d)).route _ _)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (cell p) (registers p I) hb
  refine ⟨z * E y 0, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_smul, ← unloaded_row hd hs y]
  exact congrArg (fun M : Matrix κ Wd ℂ => z • (M * E))
    (discard_first (moveLetter d) 0 y)

omit [Nonempty I] in
/-- A program which sends every letter to the encoded letter is a circuit for the encoding
isometry. -/
theorem performs_load {P : Program G (cell p) (registers p I)}
    (h : ∀ T, P.act 0 T → ∃ z : ℂ, T = z • E) :
    Performs P.net (1 : Act (fieldPorts p) one one) (blockCode hI E hE).embed := by
  have h₀ : (1 : Act (fieldPorts p) one one)ᴴ * 1 = 1 := by simp
  refine performs_of_branch h₀ (blockCode hI E hE).gram fun {M} hM => ?_
  obtain ⟨z, hz⟩ := h _ ⟨M, hM, rfl⟩
  exact ⟨z, (Matrix.mul_one M).trans (congrArg (fun T : Matrix Wd κ ℂ =>
    T.submatrix (Equiv.refl _) (oneBasis (fieldPorts p))) hz)⟩

omit [Nonempty I] in
/-- A program which sends every encoded letter to the letter is a circuit for the inverse of the
encoding isometry. -/
theorem performs_unload {P : Program G (registers p I) (cell p)}
    (h : ∀ T, P.act 0 T → ∃ z : ℂ, T * E = z • (1 : Matrix κ κ ℂ)) :
    Performs P.net (blockCode hI E hE).embed (1 : Act (fieldPorts p) one one) := by
  have h₀ : (1 : Act (fieldPorts p) one one)ᴴ * 1 = 1 := by simp
  refine performs_of_branch (blockCode hI E hE).gram h₀ fun {M} hM => ?_
  obtain ⟨z, hz⟩ := h _ ⟨M, hM, rfl⟩
  let e : Wire one (fieldPorts p) ≃ κ := oneBasis (fieldPorts p)
  have h₁ : (z • (1 : Matrix κ κ ℂ)).submatrix e e = z • 1 := by
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.submatrix_one_equiv]
  exact ⟨z, (congrArg (fun T : Matrix κ κ ℂ => T.submatrix e e) hz).trans h₁⟩

/-! ### Copying a letter -/

omit [Nonempty I] in
/-- Adding a letter to every site of a word, and subtracting one site from the letter. -/
def copying (i : I) : Equiv.Perm (κ × Wd) where
  toFun x := (x.1 - (x.2 i + x.1), x.2 + fun _ => x.1)
  invFun x := (x.1 + x.2 i, x.2 - fun _ => x.1 + x.2 i)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Copy one site to every site of a fresh block, and clear the site. -/
def spreadLetter (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program (polynomialAlphabet p) (cell p) (registers p I) :=
  let e := PolynomialMachine.reversible ((cell p).pair (registers p I))
    (copying (Classical.arbitrary I))
  ((allocate (cell p) (registers p I)).seq
    (e.route (Wiring.refl _) (Wiring.flip (registers p I) (cell p)))).seq
      (release (registers p I) (cell p))

theorem spreadLetter_line :
    (spreadLetter p I).Line (columnsOf fun a _ => a) := by
  intro T h
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((allocate_matrix (cell p) (registers p I)).line.seq
    ((reversible_line _ (copying (Classical.arbitrary I))).route _ _)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (registers p I) (cell p) hb
  refine ⟨z * if y = 0 then 1 else 0, ?_⟩
  rw [Matrix.mul_smul, ← smul_smul]
  refine congrArg (z • ·) ((discard_first (copying (Classical.arbitrary I)) 0 y).trans ?_)
  ext x a
  have : copying (Classical.arbitrary I) (a, (0 : Wd)) = ((0 : κ), fun _ => a) := by
    ext <;> simp [copying]
  rw [Matrix.of_apply, this, Matrix.smul_apply, smul_eq_mul]
  simp only [columnsOf, Matrix.of_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- A program which sends the letter `a` to the word `a, a, …, a` is a circuit for the copying
isometry. -/
theorem performs_fan {P : Program G (cell p) (registers p I)}
    (h : ∀ T, P.act 0 T → ∃ z : ℂ, T = z • columnsOf fun (a : κ) (_ : I) => a) :
    Performs P.net (1 : Act (fieldPorts p) one one)
      (Code.repeat (fieldPorts p) (positionsOf I)) := by
  have : Nonempty (positionsOf I) := inferInstanceAs (Nonempty I)
  have h₀ : (1 : Act (fieldPorts p) one one)ᴴ * 1 = 1 := by simp
  refine performs_of_branch h₀ (repeat_gram _ _) fun {M} hM => ?_
  obtain ⟨z, hz⟩ := h _ ⟨M, hM, rfl⟩
  exact ⟨z, (Matrix.mul_one M).trans (congrArg (fun T : Matrix Wd κ ℂ =>
    T.submatrix (Equiv.refl _) (oneBasis (fieldPorts p))) hz)⟩

end

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
