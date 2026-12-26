/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Signature

/-!
# The signatures of the locations of an error correction

`AGP.mem_tabE`: the lists `AGP.tabEX` and `AGP.tabEZ` contain the packed classes of the words by
which the faults at the 142 locations of an error correction act. The classes for the attempts
come from the tables of `FTQCLean.FT.Tower.AGP.Signature`; the rest is linear algebra.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.2.
-/

open Finset

namespace AGP

open CSSTower

/-! ### One faulty location in an attempt -/

/-- The combination of three numbers with the flips of a fault as coefficients. -/
def comb (r : Fin 3 → ℕ) (f : PF) : ℕ :=
  (if f.1.1 then r 0 else 0) ^^^ (if f.1.2 then r 1 else 0) ^^^ if f.2 then r 2 else 0

theorem clean_add (b : Bool) (F F' : AL → Fault) : clean b (F + F') = clean b F + clean b F' := by
  funext x
  rcases x with ⟨c, i | k⟩ | y
  · cases hb : b ^^ attB (.inl (c, .inl i)) <;> simp [clean, hb]
  · rfl
  · rfl

theorem clean_zero (b : Bool) : clean b 0 = 0 := by
  simpa using clean_add b 0 0

theorem inj_add (p : Bool) (f f' : PF) : inj p (f + f') = inj p f + inj p f' := by
  cases p <;> simp [inj]

theorem inj_zero (p : Bool) : inj p 0 = 0 := by
  cases p <;> rfl

theorem cl_comb (G : (AL → Fault) → W7) (hG : ∀ F F', G (F + F') = G F + G F') (p : Bool) (x : AL)
    (r : Fin 3 → ℕ) (hr : ∀ k, cl (G (one p x k)) = r k) (f : PF) :
    cl (G (clean false (Pi.single x (inj p f)))) = comb r f := by
  have h0 : G 0 = 0 := by simpa using hG 0 0
  have key : ∀ f f', cl (G (clean false (Pi.single x (inj p (f + f'))))) =
      cl (G (clean false (Pi.single x (inj p f)))) ^^^
        cl (G (clean false (Pi.single x (inj p f')))) := fun f f' => by
    rw [inj_add, Pi.single_add, clean_add, hG, cl_add]
  have hz : cl (G (clean false (Pi.single x (inj p 0)))) = 0 := by
    rw [inj_zero, Pi.single_zero, clean_zero, h0, cl_zero]
  have hf : f = ((if f.1.1 then flp 0 else 0) + if f.1.2 then flp 1 else 0) +
      if f.2 then flp 2 else 0 := by
    revert f
    decide
  have hk : ∀ (c : Bool) k, cl (G (clean false (Pi.single x (inj p (if c then flp k else 0))))) =
      if c then r k else 0 := by
    intro c k
    cases c
    · exact hz
    · exact hr k
  rw [hf, key, key, hk, hk, hk]
  rw [comb, ← hf]

theorem aw_zero (h p : Bool) : aw h p 0 0 = 0 := by
  simpa using aw_add (b := h) p 0 0 0 0

theorem vw_zero (h : Bool) : vw h 0 0 = 0 := by
  simpa using vw_add (b := h) 0 0 0 0

theorem swp_clean (F : AL → Fault) :
    (fun x => swp (clean true F x)) = clean false fun x => swp (F x) := by
  funext x
  rcases x with ⟨c, i | k⟩ | y
  · cases hb : attB (.inl (c, .inl i)) <;> simp [clean, hb, swp]
  · rfl
  · rfl

theorem swp_single (x : AL) (a : Fault) :
    (fun y => swp ((Pi.single x a : AL → Fault) y)) = Pi.single x (swp a) := by
  funext y
  by_cases h : y = x
  · subst h
    simp
  · simp [h, swp]

/-- The faults of an attempt with one faulty location: the classes are in the tables. -/
theorem cl_att (h p : Bool) (x : AL) (a : Fault) :
    cl (aw h p (clean h (Pi.single x a)) 0) =
        (if h = p then comb (fun k => look tabC x k % 16) (fpic p a) else
          comb (look tabD x) (fpic p a)) ∧
      (h = p → cl (vw h (clean h (Pi.single x a)) 0) =
        comb (fun k => look tabC x k / 16) (fpic p a)) := by
  have c1 : ∀ k, cl (aw false false (one false x k) 0) = look tabC x k % 16 := fun k => by
    have := List.all_eq_true.mp (List.all_eq_true.mp tabC_aw x (mem_attL x)) k (List.mem_finRange k)
    rw [← clF_eq]
    simpa using this
  have c2 : ∀ k, cl (vw false (one false x k) 0) = look tabC x k / 16 := fun k => by
    have := List.all_eq_true.mp (List.all_eq_true.mp tabC_vw x (mem_attL x)) k (List.mem_finRange k)
    rw [← clF_eq]
    simpa using this
  have c3 : ∀ k, cl (aw false true (one true x k) 0) = look tabD x k := fun k => by
    have := List.all_eq_true.mp (List.all_eq_true.mp tabD_aw x (mem_attL x)) k (List.mem_finRange k)
    rw [← clF_eq]
    simpa using this
  have ha : ∀ p F F', aw false p (F + F') 0 = aw false p F 0 + aw false p F' 0 := fun p F F' => by
    simpa using aw_add (b := false) p F F' 0 0
  have hv : ∀ F F', vw false (F + F') 0 = vw false F 0 + vw false F' 0 := fun F F' => by
    simpa using vw_add (b := false) F F' 0 0
  have hpart : ∀ (p : Bool) (a : Fault) (y : AL),
      fpic p (clean false (Pi.single x a) y) =
        fpic p (clean false (Pi.single x (inj p (fpic p a))) y) := by
    intro p a y
    have hs : ∀ y, fpic p ((Pi.single x a : AL → Fault) y) =
        fpic p ((Pi.single x (inj p (fpic p a)) : AL → Fault) y) := by
      intro y
      by_cases h : y = x
      · subst h
        cases p <;> simp [fpic, inj]
      · simp [h]
    rcases y with ⟨c, i | k⟩ | y
    · have := hs (.inl (c, .inl i))
      cases p <;> cases hb : attB (.inl (c, .inl i)) <;> simp_all [clean, fpic]
    · exact hs _
    · exact hs _
  have base : ∀ a : Fault,
      cl (aw false false (clean false (Pi.single x a)) 0) =
          comb (fun k => look tabC x k % 16) a.1 ∧
        cl (vw false (clean false (Pi.single x a)) 0) = comb (fun k => look tabC x k / 16) a.1 ∧
        cl (aw false true (clean false (Pi.single x a)) 0) = comb (look tabD x) a.2 := by
    intro a
    obtain ⟨e1, e2⟩ := (attRun_part 0).1 (hpart false a)
    have e3 := (attRun_part 0).2 (hpart true a)
    rw [e1, e2, e3]
    exact ⟨cl_comb (fun F => aw false false F 0) (ha false) false x _ c1 a.1,
      cl_comb (fun F => vw false F 0) hv false x _ c2 a.1,
      cl_comb (fun F => aw false true F 0) (ha true) true x _ c3 a.2⟩
  cases h
  · obtain ⟨b1, b2, b3⟩ := base a
    cases p
    · exact ⟨b1, fun _ => b2⟩
    · exact ⟨b3, by simp⟩
  · obtain ⟨b1, b2, b3⟩ := base (swp a)
    obtain ⟨d1, d2⟩ := attRun_dual (clean true (Pi.single x a)) 0 p
    rw [d1, d2, swp_clean, swp_single]
    cases p
    · exact ⟨b3, by simp⟩
    · exact ⟨b1, fun _ => b2⟩

/-! ### One faulty location in an error correction -/

/-- The signature of the faults of an error correction in the picture `p`. -/
def sigE (p : Bool) (f : UE → Fault) : ℕ :=
  packL [eres p f, einn p f, ev p f]

/-- The class of the word with one letter at the position `i`. -/
def cs (i : Fin 7) (c : Bool) : ℕ :=
  if c then i.val + 9 else 0

/-- The signature of one faulty location of an error correction. -/
def valE (p : Bool) (f : PF) : UE → ℕ
  | (h, .inl x) => if h = p then
      (if p then comb (fun k => look tabC x k % 16) f else
        16 * comb (fun k => look tabC x k % 16) f) + 256 * comb (fun k => look tabC x k / 16) f
      else 17 * comb (look tabD x) f
  | (h, .inr (false, i)) => if h = p then (if p then cs i f.1.1 else 16 * cs i f.1.1) else
      (cs i f.1.1 ^^^ cs i f.1.2) + 16 * cs i f.1.2
  | (h, .inr (true, i)) => if h = p then 0 else 17 * cs i f.2

theorem cl_sing (i : Fin 7) (c : Bool) : cl (sing i c) = cs i c := by
  revert i c
  decide

theorem fpic_zero (p : Bool) : fpic p 0 = 0 := by
  cases p <;> rfl

theorem fun_single_inl (h h' : Bool) (x : AL) (a : Fault) :
    (fun y => (Pi.single (h', .inl x) a : UE → Fault) (h, .inl y)) =
      if h' = h then Pi.single x a else 0 := by
  funext y
  by_cases hh : h' = h
  · subst hh
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]
  · simp [hh, Ne.symm hh]

theorem fun_single_inr (h h' : Bool) (x : Bool × Fin 7) (a : Fault) :
    (fun y => (Pi.single (h', .inr x) a : UE → Fault) (h, .inl y)) = 0 := by
  funext y
  simp

theorem ea_inl (h h' p : Bool) (x : AL) (a : Fault) : ea (Pi.single (h', .inl x) a) h p =
    if h' = h then aw h p (clean h (Pi.single x a)) 0 else 0 := by
  rw [ea, fun_single_inl]
  split_ifs
  · rfl
  · rw [clean_zero, aw_zero]

theorem ev_inl (h h' : Bool) (x : AL) (a : Fault) : ev h (Pi.single (h', .inl x) a) =
    if h' = h then vw h (clean h (Pi.single x a)) 0 else 0 := by
  rw [ev, fun_single_inl]
  split_ifs
  · rfl
  · rw [clean_zero, vw_zero]

theorem ea_inr (h h' p : Bool) (x : Bool × Fin 7) (a : Fault) :
    ea (Pi.single (h', .inr x) a) h p = 0 := by
  rw [ea, fun_single_inr, clean_zero, aw_zero]

theorem ev_inr (h h' : Bool) (x : Bool × Fin 7) (a : Fault) :
    ev h (Pi.single (h', .inr x) a) = 0 := by
  rw [ev, fun_single_inr, clean_zero, vw_zero]

theorem ec_inl (h h' p c : Bool) (x : AL) (a : Fault) :
    ecCpl (Pi.single (h', .inl x) a) h p c = 0 := by
  funext i
  simp [ecCpl, fpic_zero]

theorem em_inl (h h' p : Bool) (x : AL) (a : Fault) : em (Pi.single (h', .inl x) a) h p = 0 := by
  funext i
  simp [em, fpic_zero]

theorem ec_inr (h h' p c m : Bool) (i : Fin 7) (a : Fault) :
    ecCpl (Pi.single (h', .inr (m, i)) a) h p c = if h' = h ∧ m = false then
      sing i (if c then (fpic p a).1.2 else (fpic p a).1.1) else 0 := by
  funext j
  by_cases hh : h' = h ∧ m = false
  · obtain ⟨rfl, rfl⟩ := hh
    by_cases hj : j = i
    · subst hj
      simp [ecCpl, sing]
    · simp [ecCpl, sing, hj, fpic_zero]
  · have : ((h, .inr (false, j)) : UE) ≠ (h', .inr (m, i)) := by
      rintro he
      simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      exact hh ⟨he.1.symm, he.2.1.symm⟩
    rw [ite_eq_right hh, ecCpl, Pi.single_eq_of_ne this]
    simp [fpic_zero]

theorem em_inr (h h' p m : Bool) (i : Fin 7) (a : Fault) :
    em (Pi.single (h', .inr (m, i)) a) h p = if h' = h ∧ m = true then
      sing i (fpic p a).2 else 0 := by
  funext j
  by_cases hh : h' = h ∧ m = true
  · obtain ⟨rfl, rfl⟩ := hh
    by_cases hj : j = i
    · subst hj
      simp [em, sing]
    · simp [em, sing, hj, fpic_zero]
  · have : ((h, .inr (true, j)) : UE) ≠ (h', .inr (m, i)) := by
      rintro he
      simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      exact hh ⟨he.1.symm, he.2.1.symm⟩
    rw [ite_eq_right hh, em, Pi.single_eq_of_ne this]
    simp [fpic_zero]

theorem sigE_single (p : Bool) (u : UE) (a : Fault) :
    sigE p (Pi.single u a) = valE p (fpic p a) u := by
  obtain ⟨h, x | ⟨m, i⟩⟩ := u
  · obtain ⟨h1, h2⟩ := cl_att h p x a
    simp only [sigE, packL, eres, einn, ez, ea_inl, ev_inl, ec_inl, em_inl]
    by_cases hp : h = p
    · subst hp
      have h2 := h2 rfl
      rw [ite_eq_left rfl] at h1
      cases h <;> simp [valE, h1, h2] <;> ring
    · have hp' : h = !p := by
        cases h <;> cases p <;> simp_all
      rw [ite_eq_right hp] at h1
      subst hp'
      cases p <;> simp_all [valE] <;> ring
  · simp only [sigE, packL, eres, einn, ez, ea_inr, ev_inr, ec_inr, em_inr]
    cases p <;> cases h <;> cases m <;> simp [valE, cl_sing, cl_add, Nat.xor_comm] <;> ring

/-- The signatures of the 142 locations of an error correction in the `X` picture: for every fault
the number `cl eres + 16 * cl einn + 256 * cl ev`, if it is not zero. -/
def tabEX : List (List ℕ) := [
  [], [], [2992], [], [3536], [3808], [4080], [2992], [3808], [4080], [1632, 2992, 3536], [272,
  3808, 4080], [272, 3808, 4080], [2992], [272, 2720, 2992], [272, 3264, 3536], [1632, 2448,
  4080], [3808], [], [], [2816], [], [3328], [3584], [3840], [2816], [3584], [3840], [1536, 2816,
  3328], [256, 3584, 3840], [256, 3584, 3840], [2816], [256, 2560, 2816], [256, 3072, 3328],
  [1536, 2304, 3840], [3584], [144, 2304, 2448], [160, 2560, 2720], [176, 2816, 2992], [192, 3072,
  3264], [208, 3328, 3536], [224, 3584, 3808], [240, 3840, 4080], [2304], [2560], [2816], [3072],
  [3328], [3584], [3840], [144], [160], [176], [192], [208], [224], [240], [144], [160], [176],
  [192], [208], [224], [240], [], [], [], [], [], [], [], [153], [170], [], [204], [], [], [],
  [17, 136, 153], [68, 136, 204], [170], [17, 136, 153], [102, 170, 204], [68, 170, 238], [17],
  [17, 170, 187], [17, 204, 221], [102, 153, 255], [238], [153], [170], [], [204], [], [], [],
  [17, 136, 153], [68, 136, 204], [170], [17, 136, 153], [102, 170, 204], [68, 170, 238], [17],
  [17, 170, 187], [17, 204, 221], [102, 153, 255], [238], [153], [170], [187], [204], [221],
  [238], [255], [], [], [], [], [], [], [], [153], [170], [187], [204], [221], [238], [255], [9,
  144, 153], [10, 160, 170], [11, 176, 187], [12, 192, 204], [13, 208, 221], [14, 224, 238], [15,
  240, 255], [153], [170], [187], [204], [221], [238], [255]]
/-- The signatures of the 142 locations of an error correction in the `Z` picture. -/
def tabEZ : List (List ℕ) := [
  [153], [170], [], [204], [], [], [], [17, 136, 153], [68, 136, 204], [170], [17, 136, 153],
  [102, 170, 204], [68, 170, 238], [17], [17, 170, 187], [17, 204, 221], [102, 153, 255], [238],
  [153], [170], [], [204], [], [], [], [17, 136, 153], [68, 136, 204], [170], [17, 136, 153],
  [102, 170, 204], [68, 170, 238], [17], [17, 170, 187], [17, 204, 221], [102, 153, 255], [238],
  [153], [170], [187], [204], [221], [238], [255], [], [], [], [], [], [], [], [153], [170],
  [187], [204], [221], [238], [255], [9, 144, 153], [10, 160, 170], [11, 176, 187], [12, 192,
  204], [13, 208, 221], [14, 224, 238], [15, 240, 255], [153], [170], [187], [204], [221], [238],
  [255], [], [], [2827], [], [3341], [3598], [3855], [2827], [3598], [3855], [1542, 2827, 3341],
  [257, 3598, 3855], [257, 3598, 3855], [2827], [257, 2570, 2827], [257, 3084, 3341], [1542, 2313,
  3855], [3598], [], [], [2816], [], [3328], [3584], [3840], [2816], [3584], [3840], [1536, 2816,
  3328], [256, 3584, 3840], [256, 3584, 3840], [2816], [256, 2560, 2816], [256, 3072, 3328],
  [1536, 2304, 3840], [3584], [9, 2304, 2313], [10, 2560, 2570], [11, 2816, 2827], [12, 3072,
  3084], [13, 3328, 3341], [14, 3584, 3598], [15, 3840, 3855], [2304], [2560], [2816], [3072],
  [3328], [3584], [3840], [9], [10], [11], [12], [13], [14], [15], [9], [10], [11], [12], [13],
  [14], [15], [], [], [], [], [], [], []]

/-- The list of signatures in the picture `p`. -/
def tabE (p : Bool) : List (List ℕ) :=
  if p then tabEZ else tabEX

/-- The used locations of an error correction, in order. -/
def listUE : List UE :=
  [false, true].flatMap fun h => attL.map (fun x => (h, .inl x)) ++
    (List.finRange 7).map (fun i => (h, .inr (false, i))) ++
    (List.finRange 7).map fun i => (h, .inr (true, i))

/-- The faults in one picture. -/
def listPF : List PF :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c =>
    ((a, b), c)

set_option maxRecDepth 100000 in
theorem tabE_check : ([false, true].all fun p => (listUE.zip (tabE p)).all fun y =>
    listPF.all fun f => (0 :: y.2).any fun n => n == valE p f y.1) = true := by
  decide +kernel

/-- **The lists of signatures are correct.** -/
theorem mem_tabE (p : Bool) {y : UE × List ℕ} (hy : y ∈ listUE.zip (tabE p)) (a : Fault) :
    sigE p (Pi.single y.1 a) ∈ 0 :: y.2 := by
  have h1 := List.all_eq_true.mp tabE_check p (by cases p <;> simp)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 y hy) (fpic p a) (by
    generalize fpic p a = f
    revert f
    decide)
  obtain ⟨n, hn, he⟩ := List.any_eq_true.mp h2
  rw [sigE_single, ← eq_of_beq he]
  exact hn

end AGP
