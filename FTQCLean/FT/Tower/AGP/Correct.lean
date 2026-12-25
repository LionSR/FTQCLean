/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Rectangle

/-!
# Correct and incorrect rectangles

`AGP.Env.fine`: either the extended rectangle of a location contains a malignant set, or the
location is simulated correctly: the values to which its output blocks decode after the trailing
error corrections are obtained from those of the input blocks by the ideal operation. An output
whose trailing error correction belongs to the rectangle of the next location is not considered.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 3
(correctness of rectangles, Lemmas 3 and 4).
-/

open Finset

namespace AGP

open CSSTower

/-- Is it a preparation? -/
def isPrep {Q : Type} : Op Q → Bool
  | .prep _ => true
  | _ => false

/-- The ideal value of the output `k` in the picture `p`, from the values `v` of the qubits. A
preparation gives `0` in the picture of its basis. -/
def idl {Q : Type} (b : Bool) (v : Bool → Q → Bool) (p : Bool) : Op Q → Bool → Bool
  | .cnot a c _, false => v p a + if b ^^ p then v p c else 0
  | .cnot a c _, true => v p c + if b ^^ p then 0 else v p a
  | .wait q, _ => v p q
  | _, _ => 0

/-- The faults of the gate on the control and the target, which are the second and the first qubit
if the basis is `true`. -/
def cvG (b : Bool) (f : Fault) : Fault :=
  if b then (((f.1.1.2, f.1.1.1), f.1.2), ((f.2.1.2, f.2.1.1), f.2.2)) else f

/-- The flip of a measurement as an error of the measured block. -/
def cvM (f : Fault) : Fault :=
  (((f.1.2, f.1.2), 0), ((f.2.2, f.2.2), 0))

theorem fpic_cvG (b p j : Bool) (f : Fault) :
    (if j then (fpic p (cvG b f)).1.2 else (fpic p (cvG b f)).1.1) =
      if b ^^ j then (fpic p f).1.2 else (fpic p f).1.1 := by
  cases b <;> cases p <;> cases j <;> rfl

theorem fpic_cvM (p j : Bool) (f : Fault) :
    (if j then (fpic p (cvM f)).1.2 else (fpic p (cvM f)).1.1) = (fpic p f).2 := by
  cases p <;> cases j <;> rfl

theorem dec_zero : dec 0 = 0 := by decide

/-- The error of a block after the gate and the error correction. -/
theorem dec_out {x x' κ κ' κo ρ ρ' ρo y g z out : W7} (c : Bool) (h : syn κ = 0) (h' : syn κ' = 0)
    (ho : syn κo = 0) (hx : x = κ + ρ) (hx' : x' = κ' + ρ') (hy : y = x + (if c then x' else 0) + g)
    (hp : par κo = dec (y + z)) (hout : out = κo + ρo) :
    dec out + (dec x + if c then dec x' else 0) =
      dec (ρ + (if c then ρ' else 0) + g + z) + dec ρo + dec ρ + if c then dec ρ' else 0 := by
  have e1 : dec out = dec (y + z) + dec ρo := by rw [hout, dec_add_of_syn ho, hp]
  have e2 : dec x = par κ + dec ρ := by rw [hx, dec_add_of_syn h]
  have e3 : dec x' = par κ' + dec ρ' := by rw [hx', dec_add_of_syn h']
  have e4 : dec (y + z) = par κ + (if c then par κ' else 0) +
      dec (ρ + (if c then ρ' else 0) + g + z) := by
    cases c
    · have : y + z = κ + (ρ + 0 + g + z) := by
        rw [hy, hx]
        simp only [Bool.false_eq_true, ite_false]
        abel
      simp only [Bool.false_eq_true, ite_false, add_zero] at this ⊢
      rw [this, dec_add_of_syn h]
    · have : y + z = κ + κ' + (ρ + ρ' + g + z) := by
        rw [hy, hx, hx']
        simp only [ite_true]
        abel
      simp only [ite_true]
      rw [this, dec_add_of_syn (by rw [syn_add, h, h', add_zero]), par_add]
  rw [e1, e2, e3, e4]
  clear e1 e2 e3 e4 hy
  generalize dec (ρ + (if c then ρ' else 0) + g + z) = A
  generalize par κ = a1
  generalize par κ' = a2
  generalize dec ρ = a3
  generalize dec ρ' = a4
  generalize dec ρo = a5
  revert c A a1 a2 a3 a4 a5
  decide

/-- The error of a prepared block after the error correction; `t` is the word of the tape. -/
theorem dec_out_prep {κ ρ A t g z v out : W7} (h : syn κ = 0) (hp : par κ = dec (v + z))
    (hout : out = κ + ρ) (hv : v = A + t + g) (ht : Exact t 0) :
    dec out = dec (A + g + z) + dec ρ := by
  have : v + z = t + (A + g + z) := by rw [hv]; abel
  rw [hout, dec_add_of_syn h, hp, this, dec_add_of_syn ht.1, ht.2, zero_add]

section Env

variable {Q L : Type}

/-- **The state of affairs around the simulation of the location** `l`: `s` and `s'` are the
states before and after it, `se` is the final state, `lst` gives the last location on every qubit
of the simulated circuit. -/
structure Env (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (l : L) (op : Op Q)
    (s s' se : St (FQ Q L) (FL L) (FL L × Bool)) (y : Bool → Bool → W7)
    (lst : Q → Option (L × Bool)) : Prop where
  step : StepOK β F ω l op s s' y
  keep : ∀ x, homeL x = l → se.o x = s'.o x
  hist : ∀ q e, lst q = some e → Hist β F ω se e
  res : ∀ q p, ∃ κ, syn κ = 0 ∧ bl s p q = κ + eres p (fO F se.r (lst q))
  last : ∀ q i, s.last (.inl q, i) = lE (lst q) i
  inj : ∀ q q' e, lst q = some e → lst q' = some e → q = q'
  done : ∀ q e, lst q = some e → e.1 ≠ l

variable {β : L → Bool} {F : FL L → Fault} {ω : FL L → Bool} {l : L} {op : Op Q}
  {s s' se : St (FQ Q L) (FL L) (FL L × Bool)} {y : Bool → Bool → W7}
  {lst : Q → Option (L × Bool)} {K : Q → Prop}

/-- The outputs whose error correction belongs to the rectangle. -/
def ownO (op : Op Q) (K : Q → Prop) (k : Bool) : Prop :=
  ∃ u, outW op k = some u ∧ ¬K u

namespace Env

theorem input {lst : Q → Option (L × Bool)} {e : L × Bool}
    (h : (inputs op lst).1 = some e ∨ (inputs op lst).2 = some e) :
    ∃ q ∈ op.supp, lst q = some e := by
  cases op <;> simp_all [inputs, Op.supp]

theorem sep (E : Env β F ω l op s s' se y lst) : Sep (β l) l (inputs op lst) := by
  have h12 : ∀ e, (inputs op lst).1 = some e → (inputs op lst).2 ≠ some e := by
    intro e h1 h2
    cases op with
    | cnot a c h => exact h (E.inj a c e h1 h2)
    | _ => simp [inputs] at h2
  have hl : ∀ e, (inputs op lst).1 = some e ∨ (inputs op lst).2 = some e → e.1 ≠ l := fun e h => by
    obtain ⟨q, -, hq⟩ := input h
    exact E.done q e hq
  rintro ⟨t, j⟩ ⟨t', j'⟩ e h h'
  unfold er at h h'
  cases t <;> cases t' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h h'
  · by_cases hj : j = j'
    · rw [hj]
    · have : j' = !j := by cases j <;> cases j' <;> simp_all
      subst this
      cases hb : β l ^^ j <;> cases hb' : β l ^^ !j <;>
        simp only [hb, hb', Bool.false_eq_true, ite_false, ite_true] at h h'
      · revert hb hb'; cases β l <;> cases j <;> decide
      · exact absurd h' (h12 e h)
      · exact absurd h (h12 e h')
      · revert hb hb'; cases β l <;> cases j <;> decide
  · refine absurd (Option.some.inj h') ?_
    rintro rfl
    split_ifs at h with h1
    · exact hl _ (.inr h) rfl
    · exact hl _ (.inl h) rfl
  · refine absurd (Option.some.inj h) ?_
    rintro rfl
    split_ifs at h' with h1
    · exact hl _ (.inr h') rfl
    · exact hl _ (.inl h') rfl
  · have := (Option.some.inj h).trans (Option.some.inj h').symm
    simp only [Prod.mk.injEq, true_and] at this
    revert this
    cases β l <;> cases j <;> cases j' <;> simp

theorem histOut (E : Env β F ω l op s s' se y lst) {k : Bool} {u : Q} (hu : outW op k = some u) :
    EcOK β F ω s' (l, k) u (y k) ∧ Hist β F ω se (l, k) ∧
      fO F s'.r (some (l, k)) = fO F se.r (some (l, k)) := by
  have hk : ∀ x, home x = .inr (l, k) → se.o x = s'.o x := fun x hx =>
    E.keep x (by rw [homeL, hx]; rfl)
  exact ⟨E.step.out k u hu, (E.step.out k u hu).1.congr hk,
    fO_congr fun x hx => (o_eq_iff.mp (hk x hx)).1.symm⟩

theorem histEr (E : Env β F ω l op s s' se y lst) {g : Rg} {e : L × Bool}
    (hg : g.1 = true → ownO op K (β l ^^ g.2)) (he : er (β l) l (inputs op lst) g = some e) :
    Hist β F ω se e := by
  unfold er at he
  split_ifs at he with h1 h2
  · obtain rfl := Option.some.inj he
    obtain ⟨u, hu, -⟩ := hg h1
    exact (E.histOut hu).2.1
  · obtain ⟨q, -, hq⟩ := input (.inr he)
    exact E.hist q e hq
  · obtain ⟨q, -, hq⟩ := input (.inl he)
    exact E.hist q e hq

/-- The records of the ancillas of the rectangle. -/
theorem histSl (E : Env β F ω l op s s' se y lst) {t : Sl} {σ : Slot L}
    (ht : t.1.1 = true → ownO op K (β l ^^ t.1.2))
    (hσ : slX (isPrep op) (β l) l (inputs op lst) t = some σ) :
    (∀ i x, se.o (att σ i x) = (attE β F ω σ i).o x) ∧ pol β σ = t.2 := by
  unfold slX at hσ
  split_ifs at hσ with h1 h2
  · obtain rfl := Option.some.inj hσ
    refine ⟨fun i x => (E.keep _ rfl).trans ?_, h2.2.symm⟩
    have := E.step.spec
    cases op with
    | prep q => exact this.2.1 i x
    | _ => simp [isPrep] at h1
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hσ
    exact ⟨(E.histEr ht he).1 t.2, rfl⟩

theorem slOK (E : Env β F ω l op s s' se y lst) {t : Sl} {σ : Slot L}
    (ht : t.1.1 = true → ownO op K (β l ^^ t.1.2))
    (hσ : slX (isPrep op) (β l) l (inputs op lst) t = some σ) : SlOK β F ω se.r σ :=
  fun i x => (o_eq_iff.mp ((E.histSl ht hσ).1 i x)).1

theorem pick_eq (E : Env β F ω l op s s' se y lst) {cv : Fault → Fault} {t : Sl} {σ : Slot L}
    (ht : t.1.1 = true → ownO op K (β l ^^ t.1.2))
    (hσ : slX (isPrep op) (β l) l (inputs op lst) t = some σ) :
    pickF (phi F cv (isPrep op) (β l) l (inputs op lst) (ownO op K)) t = pick se.r σ :=
  pickF_phi ht hσ (E.histSl ht hσ).2 (E.slOK ht hσ)

/-- **An incorrect rectangle contains a malignant set**, whose locations have the contexts of the
run. -/
theorem exists_mal [DecidableEq L] (E : Env β F ω l op s s' se y lst) (K : Q → Prop)
    {cv : Fault → Fault}
    (hcv : cv 0 = 0)
    (hB : if isPrep op then (∀ u, u ∉ regP (β l) →
          useF (phi F cv (isPrep op) (β l) l (inputs op lst) (ownO op K)) u = 0) ∧
        errP (β l) (useF (phi F cv (isPrep op) (β l) l (inputs op lst) (ownO op K))) = true else
      Bad (useF (phi F cv (isPrep op) (β l) l (inputs op lst) (ownO op K)))) :
    ∃ S ∈ mal (isPrep op) (β l) l (inputs op lst), ∀ z ∈ S, F z.1 ≠ 0 ∧ z.2 = se.ctx z.1 ∧
      (home z.1 = .inl l ∨ (∃ k, ownO op K k ∧ home z.1 = .inr (l, k)) ∨
        ∃ e, ((inputs op lst).1 = some e ∨ (inputs op lst).2 = some e) ∧ home z.1 = .inr e) := by
  refine AGP.exists_mal hcv E.sep (fun x z hx hz => ?_) hB
  rcases x with ⟨t, i, x⟩ | ⟨t, m, i⟩ | i <;> simp only [place] at hz
  · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hz
    exact ((o_eq_iff.mp ((E.histSl hx hσ).1 i x)).2).trans (attE_ctx σ i x)
  · split_ifs at hz with hp
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hz
    refine ((E.histEr hx he).2 t.2 m i).trans ?_
    dsimp only
    congr 1
    funext h
    refine (E.pick_eq (t := (t.1, h)) hx ?_).symm
    rw [slX_eq (by simpa using hp), he]
    rfl
  · obtain rfl := Option.some.inj hz
    have h1 := (o_eq_iff.mp (E.keep (gad l i) rfl)).2
    have h2 := E.step.spec
    have hs : ∀ t x, se.o (att (.inl l) t x) = s'.o (att (.inl l) t x) := fun t x => E.keep _ rfl
    cases op with
    | prep q =>
      rw [E.pick_eq (t := ((false, β l), β l)) (σ := .inl l) (by simp) (by simp [slX, isPrep])]
      rw [h1, pick_congr fun t x => (o_eq_iff.mp (hs t x)).1]
      exact congrArg Prod.snd (h2.2.2 i)
    | cnot a c h =>
      refine h1.trans ((congrArg Prod.snd (h2.2.2 i)).trans ?_)
      rw [E.last, E.last]
      rfl
    | meas q =>
      refine h1.trans ((congrArg Prod.snd (h2 i)).trans ?_)
      rw [E.last]
      rfl
    | wait q =>
      refine h1.trans ((congrArg Prod.snd (h2.2 i)).trans ?_)
      rw [E.last]
      rfl

/-! ### The faults of the rectangle -/

/-- The faults of the gate as faults of the `CNOT` rectangle. -/
def cvO (b : Bool) : Op Q → Fault → Fault
  | .meas _ => cvM
  | _ => cvG b

theorem cvO_zero (b : Bool) (op : Op Q) : cvO b op 0 = 0 := by
  cases op <;> cases b <;> rfl

/-- The faults of the rectangle which are used. -/
noncomputable def flt (β : L → Bool) (F : FL L → Fault) (l : L) (op : Op Q)
    (lst : Q → Option (L × Bool)) (K : Q → Prop) : UL → Fault :=
  useF (phi F (cvO (β l) op) (isPrep op) (β l) l (inputs op lst) (ownO op K))

theorem rgF_flt (E : Env β F ω l op s s' se y lst) {g : Rg}
    (hg : g.1 = true → ownO op K (β l ^^ g.2)) (hp : (isPrep op && !g.1) = false) :
    rgF (flt β F l op lst K) g = fO F se.r (er (β l) l (inputs op lst) g) :=
  rgF_phi hg hp fun e he h => E.slOK (t := (g, h)) hg (by rw [slX_eq hp, he]; rfl)

theorem rgF_out (E : Env β F ω l op s s' se y lst) {k : Bool} {u : Q} (hu : outW op k = some u)
    (hK : ¬K u) : rgF (flt β F l op lst K) (true, β l ^^ k) = fO F s'.r (some (l, k)) := by
  rw [E.rgF_flt (fun _ => by simpa using ⟨u, hu, hK⟩) (by simp), (E.histOut hu).2.2]
  simp [er]

theorem gtF_flt (hm : ∀ q, op ≠ .meas q) (p k : Bool) :
    gtF (flt β F l op lst K) p (β l ^^ k) = gW F l p k := by
  rw [flt, gtF_phi]
  funext i
  have : cvO (β l) op = cvG (β l) := by
    cases op with
    | meas q => exact absurd rfl (hm q)
    | _ => rfl
  rw [this, fpic_cvG, gW, show (β l ^^ (β l ^^ k)) = k by simp]

/-- A block after a gate of a correct rectangle and the error correction. -/
theorem dec_eq_of_good {f : UL → Fault} {p j : Bool} (hf : exErr p j f = false) {x x' v out : W7}
    (hx : ∃ κ, syn κ = 0 ∧ x = κ + eres p (rgF f (false, j)))
    (hx' : ∃ κ, syn κ = 0 ∧ x' = κ + eres p (rgF f (false, !j)))
    (hy : v = x + (if j = p then 0 else x') + gtF f p j)
    (ho : ∃ κ, syn κ = 0 ∧ par κ = dec (v + einn p (rgF f (true, j))) ∧
      out = κ + eres p (rgF f (true, j))) :
    dec out = dec x + if j = p then 0 else dec x' := by
  obtain ⟨κ, h, hx⟩ := hx
  obtain ⟨κ', h', hx'⟩ := hx'
  obtain ⟨κo, ho, hp, hout⟩ := ho
  have := dec_out (c := !decide (j = p)) h h' ho hx hx' (g := gtF f p j) (y := v)
    (by rw [hy]; by_cases hj : j = p <;> simp [hj]) hp hout
  rw [exErr, midE] at hf
  by_cases hj : j = p
  · simp only [hj, ite_true, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, add_zero]
      at this hf ⊢
    rw [hf] at this
    exact CharTwo.add_eq_zero.mp this
  · simp only [hj, ite_false, decide_false, Bool.not_false, ite_true] at this hf ⊢
    rw [hf] at this
    exact CharTwo.add_eq_zero.mp this

/-- **Correctness** of the rectangle of the location `l`: the simulation does to the decoded
values what the location does to the bits. -/
def Good (β : L → Bool) (l : L) (op : Op Q) (s s' : St (FQ Q L) (FL L) (FL L × Bool))
    (K : Q → Prop) : Prop :=
  (∀ k u, outW op k = some u → ¬K u → ∀ p, (isPrep op = true → p = β l) →
    dec (bl s' p u) = idl (β l) (fun p q => dec (bl s p q)) p op k) ∧
  ∀ q, op = .meas q → dec (fun i => s'.r (gad l i)) = dec (bl s (β l) q)

theorem resNone (p : Bool) : ∃ κ : W7, syn κ = 0 ∧ (0 : W7) = κ + eres p 0 :=
  ⟨0, by decide, by rw [eres_zero, add_zero]⟩

theorem good_cnot {a c : Q} {h : a ≠ c} (E : Env β F ω l (.cnot a c h) s s' se y lst)
    (hB : ¬Bad (flt β F l (.cnot a c h) lst K)) : Good β l (.cnot a c h) s s' K := by
  refine ⟨fun k u hu hK p _ => ?_, by simp⟩
  have hf : exErr p (β l ^^ k) (flt β F l (.cnot a c h) lst K) = false := by
    by_contra hn
    exact hB ⟨p, _, by simpa using hn⟩
  have hr : ∀ j, rgF (flt β F l (.cnot a c h) lst K) (false, j) =
      fO F se.r (if β l ^^ j then lst c else lst a) := fun j => by
    rw [E.rgF_flt (by simp) rfl]
    simp [er, inputs]
  have ho := (E.step.out k u hu).2.2 p
  rw [← E.rgF_out hu hK] at ho
  have hg := gtF_flt (β := β) (F := F) (l := l) (lst := lst) (K := K) (op := .cnot a c h)
    (by simp) p k
  have hs := E.step.spec
  cases k <;> simp only [outW, Option.some.injEq] at hu <;> subst hu
  · have := dec_eq_of_good hf (x := bl s p a) (x' := bl s p c) (v := y false p)
      (by rw [hr]; simpa using E.res a p) (by rw [hr]; simpa using E.res c p)
      (by rw [hs.1, hg]; congr 2; cases β l <;> cases p <;> rfl) ho
    rw [this, idl]
    cases β l <;> cases p <;> rfl
  · have := dec_eq_of_good hf (x := bl s p c) (x' := bl s p a) (v := y true p)
      (by rw [hr]; simpa using E.res c p) (by rw [hr]; simpa using E.res a p)
      (by rw [hs.2.1, hg]; congr 2; cases β l <;> cases p <;> rfl) ho
    rw [this, idl]
    cases β l <;> cases p <;> rfl

theorem good_wait {q : Q} (E : Env β F ω l (.wait q) s s' se y lst)
    (hB : ¬Bad (flt β F l (.wait q) lst K)) : Good β l (.wait q) s s' K := by
  refine ⟨fun k u hu hK p _ => ?_, by simp⟩
  have hf : exErr p (β l ^^ k) (flt β F l (.wait q) lst K) = false := by
    by_contra hn
    exact hB ⟨p, _, by simpa using hn⟩
  have hr : ∀ j, rgF (flt β F l (.wait q) lst K) (false, j) =
      fO F se.r (if β l ^^ j then none else lst q) := fun j => by
    rw [E.rgF_flt (by simp) rfl]
    simp [er, inputs]
  have ho := (E.step.out k u hu).2.2 p
  rw [← E.rgF_out hu hK] at ho
  have hg := gtF_flt (β := β) (F := F) (l := l) (lst := lst) (K := K) (op := .wait q)
    (by simp) p k
  have hs := E.step.spec
  cases k <;> simp only [outW, Option.some.injEq, reduceCtorEq] at hu
  subst hu
  have := dec_eq_of_good hf (x := bl s p q) (x' := 0) (v := y false p)
    (by rw [hr]; simpa using E.res q p) (by rw [hr]; simpa [fO] using resNone p)
    (by rw [hs.1, hg, ite_self, add_zero]) ho
  rw [this, idl, dec_zero]
  simp

theorem good_meas {q : Q} (E : Env β F ω l (.meas q) s s' se y lst)
    (hB : ¬Bad (flt β F l (.meas q) lst K)) : Good β l (.meas q) s s' K := by
  refine ⟨fun k u hu => by cases k <;> simp [outW] at hu, fun q' hq => ?_⟩
  obtain rfl : q = q' := by simpa using hq
  have hf : exErr (β l) (β l) (flt β F l (.meas q) lst K) = false := by
    by_contra hn
    exact hB ⟨_, _, by simpa using hn⟩
  have hr : rgF (flt β F l (.meas q) lst K) (false, β l) = fO F se.r (lst q) := by
    rw [E.rgF_flt (by simp) rfl]
    simp [er, inputs]
  have hn : ∀ k, ¬ownO (.meas q) K k := by rintro (_ | _) ⟨u, hu, -⟩ <;> simp [outW] at hu
  have ht : rgF (flt β F l (.meas q) lst K) (true, β l) = 0 := by
    funext ⟨h, y⟩
    rcases y with x | ⟨m, i⟩ <;>
      exact ite_eq_right fun hl => hn _ (hl rfl)
  have hg : gtF (flt β F l (.meas q) lst K) (β l) (β l) =
      fun i => (fpic (β l) (F (gad l i))).2 := by
    rw [flt, gtF_phi]
    exact funext fun i => fpic_cvM _ _ _
  obtain ⟨κ, h, hx⟩ := E.res q (β l)
  have ho : (fun i => s'.r (gad l i)) =
      bl s (β l) q + gtF (flt β F l (.meas q) lst K) (β l) (β l) :=
    funext fun i => by rw [hg]; exact congrArg Prod.fst (E.step.spec i)
  rw [exErr, midE, hg, ht, hr, ite_eq_left rfl, ite_eq_left rfl, einn_zero, eres_zero, dec_zero,
    add_zero, add_zero, add_zero, add_zero, ← hg] at hf
  rw [ho, hx, add_assoc, dec_add_of_syn h, dec_add_of_syn h, CharTwo.add_eq_zero.mp hf]

theorem flt_prep {q : Q} :
    ∀ u, u ∉ regP (β l) → flt β F l (.prep q) lst K u = 0 := by
  rintro (⟨⟨t, j⟩, h, x⟩ | i) hu
  · have hn : t = true → j ≠ β l := by
      rintro rfl rfl
      exact hu (by simp [mem_regP, inP])
    have ho : t = true → ¬ownO (.prep q) K (β l ^^ j) := by
      rintro ht ⟨v, hv, -⟩
      have hj := hn ht
      revert hv hj
      cases β l <;> cases j <;> simp [outW]
    cases t
    · rcases x with x | ⟨m, i⟩
      · have hs : slX true (β l) l (inputs (.prep q) lst) ((false, j), h) = none := by
          rw [slX]
          simp only [Bool.not_false, Bool.and_self, ite_true]
          refine ite_eq_right fun hj => hu ?_
          simp [mem_regP, inP, hj]
        rw [flt, useF, up, phi_att (by simp), isPrep, hs]
        rfl
      · rw [flt, useF, up, phi]
        exact ite_self _
    · rcases x with x | ⟨m, i⟩ <;> exact ite_eq_right fun hl => ho rfl (hl rfl)
  · exact absurd (by simp [mem_regP, inP]) hu

theorem good_prep {q : Q} (E : Env β F ω l (.prep q) s s' se y lst)
    (hB : errP (β l) (flt β F l (.prep q) lst K) = false) : Good β l (.prep q) s s' K := by
  refine ⟨fun k u hu hK p hp => ?_, by simp⟩
  obtain rfl := hp rfl
  obtain ⟨κ, h, hκ, ho⟩ := (E.step.out k u hu).2.2 (β l)
  rw [← E.rgF_out hu hK] at hκ ho
  have hg := gtF_flt (β := β) (F := F) (l := l) (lst := lst) (K := K) (op := .prep q)
    (by simp) (β l) k
  have hs := E.step.spec.1 (β l)
  cases k <;> simp only [outW, Option.some.injEq, reduceCtorEq] at hu
  subst hu
  simp only [Bool.xor_false] at hκ ho hg
  have hsl : slX true (β l) l (inputs (.prep q) lst) ((false, β l), β l) = some (.inl l) := by
    simp [slX]
  have hpk : pick s'.r (.inl l) = pick se.r (.inl l) := pick_congr fun t x =>
    (o_eq_iff.mp (E.keep (att (.inl l) t x) rfl)).1.symm
  have ha : ea (rgF (flt β F l (.prep q) lst K) (false, β l)) (β l) (β l) =
      aw (β l) (β l) (clean (β l) fun x => F (att (.inl l) (pick s'.r (.inl l)) x)) 0 := by
    rw [ea]
    congr 2
    funext x
    rw [rgF, flt, useF, up, phi_att (by simp), isPrep, hsl]
    have := E.pick_eq (K := K) (cv := cvO (β l) (.prep q)) (t := ((false, β l), β l))
      (σ := .inl l) (by simp) hsl
    rw [isPrep] at this
    rw [this, hpk]
    rfl
  have hv : y false (β l) = ea (rgF (flt β F l (.prep q) lst K) (false, β l)) (β l) (β l) +
      aw (β l) (β l) 0 ((fun x => ω (att (.inl l) (pick s'.r (.inl l)) x)) +
        cleanω (β l) fun x => F (att (.inl l) (pick s'.r (.inl l)) x)) +
      gtF (flt β F l (.prep q) lst K) (β l) (β l) := by
    rw [hs, ha, hg]
    exact congrArg (· + _) (aw_clean (β l) (β l) _ _)
  rw [dec_out_prep h hκ ho hv (att_tape _ _).1]
  exact hB

/-- **A rectangle without a malignant set is correct** (Aliferis, Gottesman, Preskill,
Lemmas 3 and 4). -/
theorem fine [DecidableEq L] (E : Env β F ω l op s s' se y lst) (K : Q → Prop) :
    (∃ S ∈ mal (isPrep op) (β l) l (inputs op lst), ∀ z ∈ S, F z.1 ≠ 0 ∧ z.2 = se.ctx z.1 ∧
      (home z.1 = .inl l ∨ (∃ k, ownO op K k ∧ home z.1 = .inr (l, k)) ∨
        ∃ e, ((inputs op lst).1 = some e ∨ (inputs op lst).2 = some e) ∧ home z.1 = .inr e)) ∨
      Good β l op s s' K := by
  rw [or_iff_not_imp_left]
  intro hn
  have h := mt (E.exists_mal K (cvO_zero (β l) op)) hn
  cases op with
  | prep q =>
    refine E.good_prep (K := K) (by_contra fun hb => h ?_)
    exact ⟨flt_prep, Bool.eq_true_of_not_eq_false hb⟩
  | cnot a c hac => exact E.good_cnot fun hb => h hb
  | meas q => exact E.good_meas fun hb => h hb
  | wait q => exact E.good_wait fun hb => h hb

end Env

end Env

end AGP
