/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.SignatureEC

/-!
# The malignant pairs of the CNOT extended rectangle

The `CNOT` extended rectangle of arXiv:quant-ph/0504218, Section 8, has 575 locations: two leading
and two trailing error corrections of 142 locations and seven `CNOT`s (`AGP.UL`). A fault pattern
which passes the verifications (`AGP.Acc`) is *bad* (`AGP.Bad`) if the rectangle is incorrect: the
ideal decoding of an output differs from the `CNOT` of the ideal decodings after the leading error
corrections. A pair of locations is malignant if some faults at the two locations are bad.

* `AGP.badP`: the test on packed signatures; its soundness is `AGP.support_mem_malPairs` in
  `FTQCLean.FT.Tower.AGP.Malignant`.
* `AGP.cnt_listUL`: **37689 pairs pass the test**, evaluated in the kernel.

The paper counts 35235 malignant pairs (Section 8.2, the matrix `α`) for the rectangle of its
Figure 13, in which the order of the halves of the error correction is different on the control
and the target block. Here it is the same on both blocks, since in a concatenated circuit a block
is the control of one `CNOT` and the target of the next; the count of the rectangle of the figure
is verified in `FTQCLean.FT.Tower.AGP.FigureCount`.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.2.
-/

open Finset

namespace AGP

open CSSTower

/-- The error corrections of the rectangle: leading (`false`) or trailing (`true`), on the control
(`false`) or the target (`true`). -/
abbrev Rg : Type := Bool × Bool

/-- **The locations of the `CNOT` extended rectangle**: four error corrections and the gate. -/
abbrev UL : Type := (Rg × UE) ⊕ Fin 7

instance : DecidableEq UE := inferInstanceAs (DecidableEq (Bool × (AL ⊕ Bool × Fin 7)))

instance : DecidableEq UL := inferInstanceAs (DecidableEq ((Rg × UE) ⊕ Fin 7))

theorem card_UL : Fintype.card UL = 575 := by decide +kernel

/-- The faults in one error correction. -/
def rgF (f : UL → Fault) (r : Rg) : UE → Fault := fun u => f (.inl (r, u))

/-- The faults of the gate on the control (`false`) or the target (`true`). -/
def gtF (f : UL → Fault) (p j : Bool) : W7 := fun i =>
  if j then (fpic p (f (.inr i))).1.2 else (fpic p (f (.inr i))).1.1

/-- The error of the block `j` between the gate and the measurement of the syndrome. In the `X`
picture the target receives the error of the control, in the `Z` picture the control that of the
target. -/
def midE (p j : Bool) (f : UL → Fault) : W7 :=
  eres p (rgF f (false, j)) + (if j = p then 0 else eres p (rgF f (false, !j))) + gtF f p j +
    einn p (rgF f (true, j))

/-- **The logical error of the rectangle** on the block `j` in the picture `p`. -/
def exErr (p j : Bool) (f : UL → Fault) : Bool :=
  dec (midE p j f) + dec (eres p (rgF f (true, j))) + dec (eres p (rgF f (false, j))) +
    if j = p then 0 else dec (eres p (rgF f (false, !j)))

/-- The faults pass the verifications of all ancillas. -/
def Acc (f : UL → Fault) : Prop :=
  ∀ r h, Exact (ev h (rgF f r)) 0

/-- The rectangle is incorrect. -/
def Bad (f : UL → Fault) : Prop :=
  ∃ p j, exErr p j f = true

/-! ### Additivity of the words -/

theorem ea_add (f f' : UE → Fault) (h p : Bool) : ea (f + f') h p = ea f h p + ea f' h p := by
  have : clean h (fun x => (f + f') (h, .inl x)) =
      clean h (fun x => f (h, .inl x)) + clean h fun x => f' (h, .inl x) := clean_add h _ _
  rw [ea, this, ea, ea, ← aw_add, add_zero]

theorem ev_add (f f' : UE → Fault) (h : Bool) : ev h (f + f') = ev h f + ev h f' := by
  have : clean h (fun x => (f + f') (h, .inl x)) =
      clean h (fun x => f (h, .inl x)) + clean h fun x => f' (h, .inl x) := clean_add h _ _
  rw [ev, this, ev, ev, ← vw_add, add_zero]

theorem fpic_add (p : Bool) (a a' : Fault) : fpic p (a + a') = fpic p a + fpic p a' := by
  cases p <;> rfl

theorem ec_add (f f' : UE → Fault) (h p c : Bool) :
    ecCpl (f + f') h p c = ecCpl f h p c + ecCpl f' h p c := by
  funext i
  cases c <;> simp [ecCpl, fpic_add]

theorem em_add (f f' : UE → Fault) (h p : Bool) : em (f + f') h p = em f h p + em f' h p := by
  funext i
  simp [em, fpic_add]

theorem ez_add (p : Bool) (f f' : UE → Fault) : ez p (f + f') = ez p f + ez p f' := by
  simp only [ez, ea_add, ec_add, em_add]
  abel

theorem einn_add (p : Bool) (f f' : UE → Fault) : einn p (f + f') = einn p f + einn p f' := by
  cases p <;> simp only [einn, ez_add, ea_add, ec_add, ite_true, Bool.false_eq_true, ite_false]
  abel

theorem eres_add (p : Bool) (f f' : UE → Fault) : eres p (f + f') = eres p f + eres p f' := by
  cases p <;> simp only [eres, ez_add, ea_add, ec_add, ite_true, Bool.false_eq_true, ite_false] <;>
    abel

theorem gtF_add (f f' : UL → Fault) (p j : Bool) : gtF (f + f') p j = gtF f p j + gtF f' p j := by
  funext i
  cases j <;> simp [gtF, fpic_add]

theorem eres_zero (p : Bool) : eres p 0 = 0 := by simpa using eres_add p 0 0

theorem einn_zero (p : Bool) : einn p 0 = 0 := by simpa using einn_add p 0 0

theorem ev_zero (h : Bool) : ev h 0 = 0 := by simpa using ev_add 0 0 h

/-! ### Signatures of the rectangle -/

/-- The words which decide the correctness in the picture `p`; the block `p` acts on the block
`!p`. The last four are the verifications of the ancillas checked in this picture. -/
def wds (p : Bool) (f : UL → Fault) : List W7 :=
  [eres p (rgF f (false, p)), eres p (rgF f (false, !p)), midE p p f, eres p (rgF f (true, p)),
    midE p (!p) f, eres p (rgF f (true, !p)), ev p (rgF f (false, p)), ev p (rgF f (false, !p)),
    ev p (rgF f (true, p)), ev p (rgF f (true, !p))]

/-- The packed signature of the faults of the rectangle in the picture `p`. -/
def sigX (p : Bool) (f : UL → Fault) : ℕ :=
  packL (wds p f)

theorem midE_add (p j : Bool) (f f' : UL → Fault) :
    midE p j (f + f') = midE p j f + midE p j f' := by
  have : ∀ r, rgF (f + f') r = rgF f r + rgF f' r := fun _ => rfl
  by_cases h : j = p <;> simp only [midE, this, eres_add, einn_add, gtF_add, h, ite_true,
    ite_false] <;> abel

theorem sigX_add (p : Bool) (f f' : UL → Fault) : sigX p (f + f') = sigX p f ^^^ sigX p f' := by
  have : ∀ r, rgF (f + f') r = rgF f r + rgF f' r := fun _ => rfl
  rw [sigX, sigX, sigX, ← packL_add (wds p f) (wds p f') (by simp [wds])]
  simp only [wds, this, eres_add, ev_add, midE_add, List.zipWith_cons_cons, List.zipWith_nil_left]

/-- The test for a bad fault pattern on the packed signature in one picture: the verifications are
trivial and a block decodes to the wrong value. -/
def chk (s : ℕ) : Bool :=
  let d := fun k => Nat.testBit 510 (s / 16 ^ k % 16)
  s / 16 ^ 6 == 0 &&
    ((d 2 ^^ d 3 ^^ d 0) || (d 4 ^^ d 5 ^^ d 0 ^^ d 1))

/-- The test on the packed words `w`: the last four are the verifications. -/
theorem chk_packL {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : W7} (h6 : Exact w6 0) (h7 : Exact w7 0)
    (h8 : Exact w8 0) (h9 : Exact w9 0)
    (h : ((dec w2 ^^ dec w3 ^^ dec w0) || (dec w4 ^^ dec w5 ^^ dec w0 ^^ dec w1)) = true) :
    chk (packL [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]) = true := by
  set l := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] with hl
  have hs : ∀ (l : List W7) (k : ℕ) (hk : k < l.length), packL l / 16 ^ k % 16 = cl l[k] := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons w ws ih =>
      intro k hk
      cases k with
      | zero => simpa using packL_mod w ws
      | succ k =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, packL_div]
        simpa using ih k (by simpa using hk)
  have hd : ∀ (k : ℕ) (hk : k < l.length), Nat.testBit 510 (packL l / 16 ^ k % 16) = dec l[k] :=
    fun k hk => by rw [hs _ k hk, dec_eq_testBit]
  have hv : packL l / 16 ^ 6 = 0 := by
    have : ∀ ws, packL (w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: ws) / 16 ^ 6 = packL ws := by
      intro ws
      have e : 16 ^ 6 = 16 * 16 * 16 * 16 * 16 * 16 := by norm_num
      rw [e]
      simp only [← Nat.div_div_eq_div_mul, packL_div]
    rw [hl, this]
    simp [packL, (cl_eq_zero_iff _).mpr h6, (cl_eq_zero_iff _).mpr h7, (cl_eq_zero_iff _).mpr h8,
      (cl_eq_zero_iff _).mpr h9]
  simp only [chk, hd 0 (by simp [hl]), hd 1 (by simp [hl]), hd 2 (by simp [hl]),
    hd 3 (by simp [hl]), hd 4 (by simp [hl]), hd 5 (by simp [hl]), hv, beq_self_eq_true,
    Bool.true_and]
  exact h

theorem chk_sigX {p j : Bool} {f : UL → Fault} (ha : Acc f) (hb : exErr p j f = true) :
    chk (sigX p f) = true := by
  refine chk_packL (ha _ p) (ha _ p) (ha _ p) (ha _ p) ?_
  by_cases hj : j = p
  · subst hj
    rw [exErr, ite_eq_left rfl, add_zero] at hb
    exact Bool.or_eq_true _ _ ▸ .inl hb
  · obtain rfl : j = !p := by revert hj; cases j <;> cases p <;> simp
    rw [exErr, ite_eq_right hj, Bool.not_not] at hb
    refine Bool.or_eq_true _ _ ▸ .inr (Eq.trans ?_ hb)
    generalize dec (midE p (!p) f) = a, dec (eres p (rgF f (true, !p))) = b,
      dec (eres p (rgF f (false, !p))) = c, dec (eres p (rgF f (false, p))) = d
    revert a b c d
    decide

/-! ### One faulty location -/

/-- The signature in the rectangle of a fault in the error correction `r`, from its signature `n`
in the error correction. -/
def regV (p : Bool) (r : Rg) (n : ℕ) : ℕ :=
  if r.1 then
    if r.2 = p then 16 ^ 2 * (n / 16 % 16) + 16 ^ 3 * (n % 16) + 16 ^ 8 * (n / 256) else
      16 ^ 4 * (n / 16 % 16) + 16 ^ 5 * (n % 16) + 16 ^ 9 * (n / 256)
  else
    if r.2 = p then (1 + 16 ^ 2 + 16 ^ 4) * (n % 16) + 16 ^ 6 * (n / 256) else
      (16 + 16 ^ 4) * (n % 16) + 16 ^ 7 * (n / 256)

theorem rgF_single (r r' : Rg) (u : UE) (a : Fault) :
    rgF (Pi.single (.inl (r', u)) a) r = if r' = r then Pi.single u a else 0 := by
  funext v
  by_cases h : r' = r
  · subst h
    by_cases hv : v = u
    · subst hv
      simp [rgF]
    · simp [rgF, hv]
  · simp [rgF, h, Ne.symm h]

theorem gtF_single_inl (r : Rg) (u : UE) (a : Fault) (p j : Bool) :
    gtF (Pi.single (.inl (r, u)) a) p j = 0 := by
  funext i
  simp [gtF, fpic_zero]

theorem rgF_single_inr (r : Rg) (i : Fin 7) (a : Fault) :
    rgF (Pi.single (.inr i) a) r = 0 := by
  funext v
  simp [rgF]

theorem gtF_single_inr (i : Fin 7) (a : Fault) (p j : Bool) :
    gtF (Pi.single (.inr i) a) p j =
      sing i (if j then (fpic p a).1.2 else (fpic p a).1.1) := by
  funext k
  by_cases h : k = i
  · subst h
    simp [gtF, sing]
  · simp [gtF, sing, h, fpic_zero]

theorem sigX_single_inl (p : Bool) (r : Rg) (u : UE) (a : Fault) :
    sigX p (Pi.single (.inl (r, u)) a) = regV p r (sigE p (Pi.single u a)) := by
  set w := (Pi.single u a : UE → Fault)
  have h1 : sigE p w % 16 = cl (eres p w) := packL_mod _ _
  have h2 : sigE p w / 16 % 16 = cl (einn p w) := by
    rw [sigE, packL_div]
    exact packL_mod _ _
  have h3 : sigE p w / 256 = cl (ev p w) := by
    rw [sigE, show 256 = 16 * 16 from rfl, ← Nat.div_div_eq_div_mul, packL_div, packL_div]
    simp [packL]
  rw [regV, h1, h2, h3]
  simp only [sigX, wds, midE, rgF_single, gtF_single_inl]
  obtain ⟨t, j⟩ := r
  cases t <;> cases j <;> cases p <;>
    simp [packL, eres_zero, einn_zero, ev_zero, w] <;> ring

theorem sigX_single_inr (p : Bool) (i : Fin 7) (a : Fault) :
    sigX p (Pi.single (.inr i) a) = 16 ^ 2 * cs i (if p then (fpic p a).1.2 else (fpic p a).1.1) +
      16 ^ 4 * cs i (if p then (fpic p a).1.1 else (fpic p a).1.2) := by
  simp only [sigX, wds, midE, rgF_single_inr, gtF_single_inr]
  cases p <;> simp [packL, eres_zero, einn_zero, ev_zero, cl_sing] <;> ring

/-! ### The count -/

/-- The signatures of a gate in the picture `p`. -/
def gateV (i : Fin 7) : List ℕ :=
  [16 ^ 2 * (i.val + 9), 16 ^ 4 * (i.val + 9), (16 ^ 2 + 16 ^ 4) * (i.val + 9)]

/-- **The 575 locations with their signatures** in the `X` and in the `Z` picture. -/
def listUL : List (UL × List ℕ × List ℕ) :=
  ([(false, false), (false, true), (true, false), (true, true)].flatMap fun r =>
    (listUE.zip (tabEX.zip tabEZ)).map fun y =>
      (.inl (r, y.1), y.2.1.map (regV false r), y.2.2.map (regV true r))) ++
    (List.finRange 7).map fun i => (.inr i, gateV i, gateV i)

/-- Is some pair of faults at two locations bad, by the signatures? -/
def malN (a b : List ℕ) : Bool :=
  a.any fun x => b.any fun y => chk (x ^^^ y)

/-- **The test for a malignant pair.** -/
def badP (x y : UL × List ℕ × List ℕ) : Bool :=
  malN x.2.1 y.2.1 || malN x.2.2 y.2.2

/-- The pairs of entries of a list, in the order of the list. -/
def pairsL {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairsL l

theorem mem_pairsL {α : Type} {a b : α} (hab : a ≠ b) : ∀ {l : List α}, a ∈ l → b ∈ l →
    (a, b) ∈ pairsL l ∨ (b, a) ∈ pairsL l
  | [], h, _ => by simp at h
  | c :: l, ha, hb => by
    rw [pairsL, List.mem_append, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact .inl (.inl (List.mem_map.mpr ⟨b, hb', rfl⟩))
    · exact .inr (.inl (List.mem_map.mpr ⟨a, ha', rfl⟩))
    · exact (mem_pairsL hab ha' hb').imp .inr .inr

/-- The number of entries of a list which form a malignant pair with `x`, plus `n`. -/
def cntRow (x : UL × List ℕ × List ℕ) : List (UL × List ℕ × List ℕ) → ℕ → ℕ
  | [], n => n
  | y :: l, n => cntRow x l (bif badP x y then n + 1 else n)

/-- The number of malignant pairs of a list, plus `n`. -/
def cnt : List (UL × List ℕ × List ℕ) → ℕ → ℕ
  | [], n => n
  | x :: l, n => cnt l (cntRow x l n)

theorem cntRow_eq (x : UL × List ℕ × List ℕ) : ∀ (l : List (UL × List ℕ × List ℕ)) (n : ℕ),
    cntRow x l n = n + (l.filter fun y => badP x y).length
  | [], n => rfl
  | y :: l, n => by
    rw [cntRow, cntRow_eq x l, List.filter_cons]
    cases badP x y <;> simp
    omega

theorem cnt_eq : ∀ (l : List (UL × List ℕ × List ℕ)) (n : ℕ),
    cnt l n = n + ((pairsL l).filter fun y => badP y.1 y.2).length
  | [], n => rfl
  | x :: l, n => by
    rw [cnt, cnt_eq l, cntRow_eq, pairsL, List.filter_append, List.length_append, List.filter_map,
      List.length_map, add_assoc]
    rfl

set_option maxRecDepth 100000 in
/-- **The count, in the kernel**: 37689 pairs of locations of the `CNOT` extended rectangle
pass the test for a malignant pair. -/
theorem cnt_listUL : cnt listUL 0 = 37689 := by decide +kernel

/-- The pairs of locations of a list which pass the test for a malignant pair. -/
def malOf (l : List (UL × List ℕ × List ℕ)) : Finset (Finset UL) :=
  (((pairsL l).filter fun y => badP y.1 y.2).map fun y => {y.1.1, y.2.1}).toFinset

theorem card_malOf_le {l : List (UL × List ℕ × List ℕ)} {n : ℕ} (hn : cnt l 0 = n) :
    #(malOf l) ≤ n := by
  have h : ((pairsL l).filter fun y => badP y.1 y.2).length = n :=
    (Nat.zero_add _).symm.trans ((cnt_eq l 0).symm.trans hn)
  exact (List.toFinset_card_le _).trans ((List.length_map _).trans h).le

/-- **The malignant pairs** of locations of the `CNOT` extended rectangle. -/
def malPairs : Finset (Finset UL) :=
  malOf listUL

theorem card_malPairs_le : #malPairs ≤ 37689 :=
  card_malOf_le cnt_listUL

end AGP
