/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Step

/-!
# The classical control does not depend on the tape

The outcomes of a stabilizer circuit are random (the tape `ω`), but the classical control of the
simulation reads only the verifications of the ancillas and the syndromes of the error
corrections, which are determined by the faults.

* `AGP.Agree`: two runs of a program with different tapes make the same choices.
* `AGP.agree_ctx`: then the contexts of all locations are the same.
* `AGP.agree_ftStep`: the simulation of a location makes the same choices from two states whose
  blocks have the same syndromes.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 7.
-/

open Finset

namespace AGP

open CSSTower

section Agree

variable {Q L K : Type} [DecidableEq Q] [DecidableEq L]

/-- The step makes the same choice for the records `r` and `r'`. -/
def AStep.Same : AStep Q L → (L → Bool) → (L → Bool) → Prop
  | .loc _ _, _, _ => True
  | .sel _ c, r, r' => c r = c r'
  | .fix _ f g, r, r' => f r = f r' ∧ g r = g r'

/-- **The runs with the tapes `ω` and `ω'` make the same choices.** -/
def Agree (mk : L → Bool → K) (β : L → Bool) (F : L → Fault) (ω ω' : L → Bool) :
    List (AStep Q L) → St Q L K → St Q L K → Prop
  | [], _, _ => True
  | t :: P, s, s' => t.Same s.r s'.r ∧
      Agree mk β F ω ω' P (exec mk β F ω s t) (exec mk β F ω' s' t)

variable {mk : L → Bool → K} {β : L → Bool} {F : L → Fault} {ω ω' : L → Bool}

theorem agree_append {P P' : List (AStep Q L)} {s s' : St Q L K} :
    Agree mk β F ω ω' (P ++ P') s s' ↔ Agree mk β F ω ω' P s s' ∧
      Agree mk β F ω ω' P' (arun mk β F ω P s) (arun mk β F ω' P s') := by
  induction P generalizing s s' with
  | nil => simp [Agree]
  | cons t P ih => simp only [List.cons_append, Agree, ih, arun_cons, and_assoc]

theorem agree_map_loc {ι : Type*} (is : List ι) (g : ι → L) (f : ι → Op Q) (s s' : St Q L K) :
    Agree mk β F ω ω' (is.map fun i => .loc (g i) (f i)) s s' := by
  induction is generalizing s s' with
  | nil => trivial
  | cons i is ih => exact ⟨trivial, ih _ _⟩

theorem agree_map_sel {ι : Type*} (is : List ι) (q : ι → Q) (c : ι → (L → Bool) → Q)
    {s s' : St Q L K} (h : ∀ i, c i s.r = c i s'.r) :
    Agree mk β F ω ω' (is.map fun i => .sel (q i) (c i)) s s' := by
  induction is generalizing s s' with
  | nil => trivial
  | cons i is ih => exact ⟨h i, ih h⟩

theorem agree_map_fix {ι : Type*} (is : List ι) (q : ι → Q) (f g : ι → (L → Bool) → Bool)
    {s s' : St Q L K} (h : ∀ i, f i s.r = f i s'.r ∧ g i s.r = g i s'.r) :
    Agree mk β F ω ω' (is.map fun i => .fix (q i) (f i) (g i)) s s' := by
  induction is generalizing s s' with
  | nil => trivial
  | cons i is ih => exact ⟨h i, ih h⟩

/-- **The same choices give the same contexts.** -/
theorem agree_ctx {P : List (AStep Q L)} {s s' : St Q L K} (h : Agree mk β F ω ω' P s s')
    (hl : s.last = s'.last) (hc : s.ctx = s'.ctx) :
    (arun mk β F ω P s).last = (arun mk β F ω' P s').last ∧
      (arun mk β F ω P s).ctx = (arun mk β F ω' P s').ctx := by
  induction P generalizing s s' with
  | nil => exact ⟨hl, hc⟩
  | cons t P ih =>
    refine ih h.2 ?_ ?_
    · cases t with
      | loc l op => simp only [exec, hl]
      | sel q c => simp only [exec, hl, show c s.r = c s'.r from h.1]
      | fix q f g => exact hl
    · cases t with
      | loc l op => simp only [exec, hl, hc]
      | sel q c => exact hc
      | fix q f g => exact hc

end Agree

section Ft

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {F : FL L → Fault}
  {ω ω' : FL L → Bool} {s s' : St (FQ Q L) (FL L) (FL L × Bool)}

/-- **The attempt which is used** is determined by the faults. -/
def pickT (β : L → Bool) (F : FL L → Fault) (σ : Slot L) : Fin 3 :=
  if Exact (vw (pol β σ) (fun x => F (att σ 0 x)) 0) 0 then 0 else
    if Exact (vw (pol β σ) (fun x => F (att σ 1 x)) 0) 0 then 1 else 2

omit [DecidableEq Q] [DecidableEq L] in
theorem pick_eq_pickT {r : FL L → Bool} {σ : Slot L}
    (h : ∀ t x, r (att σ t x) = (attE β F ω σ t).r x) : pick r σ = pickT β F σ := by
  have h1 : ∀ t, Exact (vrec r σ t) 0 ↔ Exact (vw (pol β σ) (fun x => F (att σ t x)) 0) 0 := by
    intro t
    have : vrec r σ t = vw (pol β σ) (fun x => F (att σ t x)) fun x => ω (att σ t x) :=
      funext fun i => (h t _).trans (attE_vrec σ t i)
    rw [this, exact_vw_iff]
  simp only [pick, pickT, h1]

omit [DecidableEq L] in
theorem syn_awE (σ : Slot L) (t : Fin 3) (p : Bool) : syn (awE β F ω σ t p) =
    syn (aw (pol β σ) p (fun x => F (att σ t x)) 0) := by
  have h := att_tape (pol β σ) fun x => ω (att σ t x)
  have h0 : syn (aw (pol β σ) p 0 fun x => ω (att σ t x)) = 0 := by
    by_cases hp : p = pol β σ
    · subst hp
      exact h.1.1
    · obtain rfl : p = !pol β σ := by revert hp; cases p <;> cases pol β σ <;> simp
      exact h.2.2
  rw [awE, aw_tape, syn_add, h0, add_zero]

theorem agree_halfS {e : L × Bool} {q : Q} {h : Bool}
    (hf : ∀ t x, fresh s (att (.inr (e, h)) t x)) (hf' : ∀ t x, fresh s' (att (.inr (e, h)) t x))
    (hs : ∀ p, syn (bl s p q) = syn (bl s' p q)) :
    Agree Prod.mk (ftB β) F ω ω' (halfS e q h) s s' ∧
      ∀ p, syn (bl (frun β F ω (halfS e q h) s) p q) =
        syn (bl (frun β F ω' (halfS e q h) s') p q) := by
  obtain ⟨a1, -, -, -, a5, a6, -, a8⟩ := arun_halfS (β := β) (F := F) (ω := ω) e q h s hf
  obtain ⟨b1, -, -, -, b5, b6, -, b8⟩ := arun_halfS (β := β) (F := F) (ω := ω') e q h s' hf'
  rw [pick_eq_pickT fun t x => (o_eq_iff.mp (a1 t x)).1] at a5 a6 a8
  rw [pick_eq_pickT fun t x => (o_eq_iff.mp (b1 t x)).1] at b5 b6 b8
  refine ⟨?_, fun p => ?_⟩
  · obtain ⟨-, c2, -⟩ := arun_ancS (Q := Q) (β := β) (F := F) (ω := ω) (.inr (e, h)) s hf
    obtain ⟨-, d2, -⟩ := arun_ancS (Q := Q) (β := β) (F := F) (ω := ω') (.inr (e, h)) s' hf'
    have hm : syn (mrec (frun β F ω (halfS e q h) s).r e h) =
        syn (mrec (frun β F ω' (halfS e q h) s').r e h) := by
      rw [a8, b8]
      simp only [syn_add, syn_awE, hs]
    rw [halfS, frun, frun, arun_append,
      (arun_tfix (.inl q : FB Q L) (fun r => if h then corr (syn (mrec r e h)) else 0)
        (fun r => if h then 0 else corr (syn (mrec r e h))) _).2.2.2.1, arun_append _ _ s',
      (arun_tfix (.inl q : FB Q L) (fun r => if h then corr (syn (mrec r e h)) else 0)
        (fun r => if h then 0 else corr (syn (mrec r e h))) _).2.2.2.1] at hm
    rw [halfS, agree_append, agree_append, agree_append, agree_append]
    refine ⟨⟨⟨⟨?_, agree_map_sel _ _ _ fun i => ?_⟩, agree_map_loc _ _ _ _ _⟩,
      agree_map_loc _ _ _ _ _⟩, agree_map_fix _ _ _ _ fun i => ?_⟩
    · rw [ancS, agree_append, agree_append]
      exact ⟨⟨agree_map_loc _ _ _ _ _, agree_map_loc _ _ _ _ _⟩, agree_map_loc _ _ _ _ _⟩
    · rw [pick_eq_pickT fun t x => (o_eq_iff.mp (c2 t x)).1,
        pick_eq_pickT fun t x => (o_eq_iff.mp (d2 t x)).1]
    · rw [hm]
      exact ⟨rfl, rfl⟩
  · by_cases hp : p = h
    · subst hp
      rw [a5, b5]
      simp only [syn_add, syn_awE, hs]
    · obtain rfl : p = !h := by revert hp; cases p <;> cases h <;> simp
      rw [a6, b6]
      simp only [syn_add, syn_awE, hs]

theorem agree_ecS {e : L × Bool} {q : Q} (hf : ∀ x, home x = .inr e → fresh s x)
    (hf' : ∀ x, home x = .inr e → fresh s' x) (hs : ∀ p, syn (bl s p q) = syn (bl s' p q)) :
    Agree Prod.mk (ftB β) F ω ω' (ecStep e q) s s' := by
  obtain ⟨h1, h2⟩ := agree_halfS (β := β) (F := F) (ω := ω) (ω' := ω') (h := false)
    (fun t x => hf _ rfl) (fun t x => hf' _ rfl) hs
  rw [ecStep, agree_append]
  have a3 := (arun_halfS (β := β) (F := F) (ω := ω) e q false s fun t x => hf _ rfl).2.2.1
  have b3 := (arun_halfS (β := β) (F := F) (ω := ω') e q false s' fun t x => hf' _ rfl).2.2.1
  exact ⟨h1, (agree_halfS (fun t x => (a3 _ (by simp) (by simp)).trans (hf _ rfl))
    (fun t x => (b3 _ (by simp) (by simp)).trans (hf' _ rfl)) h2).1⟩

/-- The state of a prepared block before the error correction. -/
theorem bl_prep {l : L} {q : Q} (hf : ∀ t x, fresh s (att (.inl l) t x)) (p : Bool) :
    bl (frun β F ω (tloc (gad l) fun i => .wait ((.inl q, i) : FQ Q L))
      (frun β F ω ((List.finRange 7).map fun i => .sel (.inl q, i)
        fun r => (.inr (.inl l, pick r (.inl l), false), i))
          (frun β F ω (ancS Q (.inl l)) s))) p q =
      awE β F ω (.inl l) (pickT β F (.inl l)) p + gW F l p false := by
  obtain ⟨d1, d2, -, -⟩ := arun_ancS (Q := Q) (β := β) (F := F) (ω := ω) (.inl l) s hf
  obtain ⟨g1, -, -⟩ := arun_tsel (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F)
    (ω := ω) (.inl q : FB Q L) (fun r => .inr (.inl l, pick r (.inl l), false))
    (frun β F ω (ancS Q (.inl l)) s)
  obtain ⟨a1, -⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (gad l) (gad_injective l) (fun i => .wait ((.inl q, i) : FQ Q L)) (fun i u hu => by
      simp only [Op.supp, List.mem_singleton] at hu
      rw [hu]) (frun β F ω ((List.finRange 7).map fun i => .sel (.inl q, i)
        fun r => (.inr (.inl l, pick r (.inl l), false), i)) (frun β F ω (ancS Q (.inl l)) s))
  funext i
  refine (w_pic (a1 (.inl q, i)) p).trans ?_
  have hw := g1 (.inl q) i
  rw [Equiv.swap_apply_left, pick_eq_pickT fun t x => (o_eq_iff.mp (d2 t x)).1] at hw
  have h1 := (w_pic (hw.trans (d1 _ i)) p).trans (attE_pic _ _ _ _)
  rw [Pi.add_apply, ← h1]
  cases p <;> simp [St.pic, exec, step, kill, gW, fpic]

/-- The blocks after the gates of a `CNOT`. -/
theorem bl_cnot {l : L} {a c : Q} (h : a ≠ c) (p : Bool) :
    let s₁ := frun β F ω (tloc (gad l) fun i =>
      .cnot ((.inl a, i) : FQ Q L) (.inl c, i) (by simpa using h)) s
    bl s₁ p a = bl s p a + (if β l ^^ p then bl s p c else 0) + gW F l p false ∧
      bl s₁ p c = bl s p c + (if β l ^^ p then 0 else bl s p a) + gW F l p true := by
  obtain ⟨a1, -⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (gad l) (gad_injective l)
    (fun i => .cnot ((.inl a, i) : FQ Q L) (.inl c, i) (by simpa using h)) (fun i u hu => by
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rfl) s
  constructor
  · funext i
    refine (w_pic (a1 (.inl a, i)) p).trans ?_
    cases p <;> cases hb : β l <;> simp [St.pic, exec, step, kill, ftB, gW, fpic, bl, hb, h]
  · funext i
    refine (w_pic (a1 (.inl c, i)) p).trans ?_
    cases p <;> cases hb : β l <;> simp [St.pic, exec, step, kill, ftB, gW, fpic, bl, hb]

/-- The block after the gates of a rest. -/
theorem bl_wait {l : L} {q : Q} (p : Bool) :
    bl (frun β F ω (tloc (gad l) fun i => .wait ((.inl q, i) : FQ Q L)) s) p q =
      bl s p q + gW F l p false := by
  obtain ⟨a1, -⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (gad l) (gad_injective l) (fun i => .wait ((.inl q, i) : FQ Q L)) (fun i u hu => by
      simp only [Op.supp, List.mem_singleton] at hu
      rw [hu]) s
  funext i
  refine (w_pic (a1 (.inl q, i)) p).trans ?_
  cases p <;> simp [St.pic, exec, step, kill, gW, fpic, bl]

/-- **The simulation of a location makes the same choices** from two states whose blocks have the
same syndromes. -/
theorem agree_ftStep {l : L} {op : Op Q} (hf : ∀ x, homeL x = l → fresh s x)
    (hf' : ∀ x, homeL x = l → fresh s' x) (hs : ∀ p q, syn (bl s p q) = syn (bl s' p q)) :
    Agree Prod.mk (ftB β) F ω ω' (ftStep (.loc l op)) s s' := by
  have hg : ∀ {ω} {s : St (FQ Q L) (FL L) (FL L × Bool)} {f : Fin 7 → Op (FQ Q L)}
      {x : FL L} {k : Bool}, home x = .inr (l, k) → fresh s x →
        fresh (frun β F ω (tloc (gad l) f) s) x := fun hx hs =>
    (o_eq_of_home (home_not_mem_tloc (by simp [hx]))).trans hs
  have hl : ∀ {x : FL L} {k : Bool}, home x = .inr (l, k) → homeL x = l := fun hx => by
    rw [homeL, hx]
    rfl
  cases op with
  | meas q => exact agree_map_loc _ _ _ _ _
  | wait q =>
    rw [ftStep, agree_append]
    refine ⟨agree_map_loc _ _ _ _ _, agree_ecS (fun x hx => hg hx (hf x (hl hx)))
      (fun x hx => hg hx (hf' x (hl hx))) fun p => ?_⟩
    have h1 := bl_wait (β := β) (F := F) (ω := ω) (s := s) (l := l) (q := q) p
    have h2 := bl_wait (β := β) (F := F) (ω := ω') (s := s') (l := l) (q := q) p
    rw [h1, h2, syn_add, syn_add, hs]
  | cnot a c h =>
    rw [ftStep, agree_append, agree_append]
    have hb := bl_cnot (β := β) (F := F) (ω := ω) (s := s) (l := l) h
    have hb' := bl_cnot (β := β) (F := F) (ω := ω') (s := s') (l := l) h
    refine ⟨⟨agree_map_loc _ _ _ _ _, agree_ecS (fun x hx => hg hx (hf x (hl hx)))
      (fun x hx => hg hx (hf' x (hl hx))) fun p => ?_⟩, ?_⟩
    · rw [(hb p).1, (hb' p).1]
      split_ifs <;> simp only [syn_add, hs]
    · rw [arun_append, arun_append]
      have key : ∀ {ω} {s : St (FQ Q L) (FL L) (FL L × Bool)}, (∀ x, homeL x = l → fresh s x) →
          (∀ x, home x = .inr (l, true) → fresh (frun β F ω (ecStep (l, false) a) (frun β F ω
            (tloc (gad l) fun i => .cnot ((.inl a, i) : FQ Q L) (.inl c, i) (by simpa using h))
              s)) x) ∧ ∀ p, bl (frun β F ω (ecStep (l, false) a) (frun β F ω
            (tloc (gad l) fun i => .cnot ((.inl a, i) : FQ Q L) (.inl c, i) (by simpa using h))
              s)) p c = bl (frun β F ω (tloc (gad l) fun i =>
                .cnot ((.inl a, i) : FQ Q L) (.inl c, i) (by simpa using h)) s) p c := by
        intro ω s hf
        refine ⟨fun x hx => (o_eq_of_home ?_).trans (hg hx (hf x (hl hx))), fun p => ?_⟩
        · rw [labels_ecS, mem_ecL, hx]
          simp
        · exact funext fun i => w_pic ((arun_ecS (l, false) a _ fun h t x =>
            hg (k := false) rfl (hf _ rfl)).2.2.2.2.2 (.inl c) i (by simpa using h.symm)
              (by simp)) p
      refine agree_ecS (key hf).1 (key hf').1 fun p => ?_
      have e1 := (key (ω := ω) hf).2 p
      have e2 := (key (ω := ω') hf').2 p
      rw [frun, frun] at e1 e2
      rw [e1, e2, (hb p).2, (hb' p).2]
      split_ifs <;> simp only [syn_add, hs]
  | prep q =>
    rw [ftStep, agree_append, agree_append, agree_append]
    have hr : ∀ {ω} {s : St (FQ Q L) (FL L) (FL L × Bool)}, (∀ x, homeL x = l → fresh s x) →
        pick (frun β F ω (ancS Q (.inl l)) s).r (.inl l) = pickT β F (.inl l) := fun hf =>
      pick_eq_pickT fun t x => (o_eq_iff.mp ((arun_ancS _ _ fun t x => hf _ rfl).2.1 t x)).1
    have hq : ∀ {ω} {s : St (FQ Q L) (FL L) (FL L × Bool)}, (∀ x, homeL x = l → fresh s x) →
        ∀ x, home x = .inr (l, false) → fresh (frun β F ω (tloc (gad l) fun i =>
          .wait ((.inl q, i) : FQ Q L)) (frun β F ω ((List.finRange 7).map fun i =>
            .sel (.inl q, i) fun r => (.inr (.inl l, pick r (.inl l), false), i))
              (frun β F ω (ancS Q (.inl l)) s))) x := by
      intro ω s hf x hx
      refine hg hx ((o_eq_of_home ?_).trans ((o_eq_of_home ?_).trans (hf x (hl hx))))
      · rw [labels_sel_map]
        simp
      · rw [labels_ancS, mem_ancL]
        rintro ⟨t, y, rfl⟩
        simp [home] at hx
    refine ⟨⟨⟨?_, agree_map_sel _ _ _ fun i => ?_⟩, agree_map_loc _ _ _ _ _⟩, ?_⟩
    · rw [ancS, agree_append, agree_append]
      exact ⟨⟨agree_map_loc _ _ _ _ _, agree_map_loc _ _ _ _ _⟩, agree_map_loc _ _ _ _ _⟩
    · rw [hr hf, hr hf']
    · rw [arun_append, arun_append, arun_append, arun_append]
      refine agree_ecS (hq hf) (hq hf') fun p => ?_
      have e1 := bl_prep (β := β) (F := F) (ω := ω) (s := s) (l := l) (q := q)
        (fun t x => hf _ rfl) p
      have e2 := bl_prep (β := β) (F := F) (ω := ω') (s := s') (l := l) (q := q)
        (fun t x => hf' _ rfl) p
      rw [frun, frun, frun] at e1 e2
      rw [e1, e2, syn_add, syn_add, syn_awE, syn_awE]

end Ft

end AGP
