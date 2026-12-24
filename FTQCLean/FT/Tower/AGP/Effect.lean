/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Gadgets

/-!
# The effect of the gadgets on the blocks

This file computes the effect of the gadgets of `FTQCLean.FT.Tower.AGP.Gadgets` on the blocks and
the records.

* An attempt (`AGP.arun_ancS`) prepares the words `AGP.aw` on the ancilla and `AGP.vw` in the
  record, whatever the state before.
* One half of the error correction (`AGP.arun_halfS`) adds to the data in one picture the error of
  its ancilla, and in the other picture the correction of the measured syndrome.
* The error correction (`AGP.arun_ecS`) maps a block `x` to a codeword of logical value
  `dec (x + einn)` plus the residual error `eres`, where the words `AGP.einn` and `AGP.eres`
  are additive functions of the faults in the 142 locations which are used.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.1.
-/

open Finset

namespace AGP

open CSSTower

/-! ### Attempts -/

section Att

variable {K : Type} {mk : AL → Bool → K} {b : Bool}

theorem closed_attP : closed (fun _ => false) attP = true := by decide +kernel

theorem grow_attP (u : Bool × Fin 7) :
    attP.foldl (fun D x => grow D x.2) (fun _ => false) u = true := by
  revert u
  decide +kernel

theorem attRun_bits (F : AL → Fault) (ω : AL → Bool) :
    (∀ p i, (attRun mk b F ω).pic p (false, i) = aw b p F ω i) ∧
      ∀ i, (attRun mk b F ω).r (.inr (1, i)) = vw b F ω i := by
  obtain ⟨h1, h2, h3⟩ := arun_locs_bits (mk := mk) (mk' := fun _ _ => ())
    (β := fun x => b ^^ attB x) (F := F) (ω := ω) attP St.init St.init rfl rfl rfl
  refine ⟨fun p i => ?_, fun i => congrFun h3 _⟩
  cases p
  · exact congrFun h1 _
  · exact congrFun h2 _

theorem attRun_last (F : AL → Fault) (ω : AL → Bool) :
    (∀ i, (attRun mk b F ω).last (false, i) = some (mk (.inr (2, i)) false)) ∧
      (attRun mk b F ω).ctx = (attRun mk false 0 0).ctx := by
  obtain ⟨h1, h2⟩ := arun_locs_last (mk := mk) (β := fun x => b ^^ attB x)
    (β' := fun x => false ^^ attB x) attP F 0 ω 0 St.init St.init rfl rfl
  refine ⟨fun i => (congrFun h1 _).trans ?_, h2⟩
  fin_cases i <;> rfl

theorem pic_add {Q L K : Type} {s s' s'' : St Q L K} (hx : s''.x = s.x + s'.x)
    (hz : s''.z = s.z + s'.z) (p : Bool) : s''.pic p = s.pic p + s'.pic p := by
  cases p
  · exact hx
  · exact hz

theorem aw_add (p : Bool) (F F' : AL → Fault) (ω ω' : AL → Bool) :
    aw b p (F + F') (ω + ω') = aw b p F ω + aw b p F' ω' := by
  obtain ⟨h1, h2, -⟩ := arun_locs_add (mk := fun _ _ => ()) (β := fun x => b ^^ attB x) attP F F'
    ω ω' St.init St.init St.init (by simp [St.init]) (by simp [St.init]) (by simp [St.init])
  funext i
  exact congrFun (pic_add h1 h2 p) _

theorem vw_add (F F' : AL → Fault) (ω ω' : AL → Bool) :
    vw b (F + F') (ω + ω') = vw b F ω + vw b F' ω' := by
  obtain ⟨-, -, h3⟩ := arun_locs_add (mk := fun _ _ => ()) (β := fun x => b ^^ attB x) attP F F'
    ω ω' St.init St.init St.init (by simp [St.init]) (by simp [St.init]) (by simp [St.init])
  funext i
  exact congrFun h3 _

end Att

/-- An additive function of a tape vanishes if it vanishes on the tapes with one bit. -/
theorem eq_zero_of_single {ι M : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup M]
    (g : (ι → Bool) → M) (hg : ∀ ω ω', g (ω + ω') = g ω + g ω')
    (h : ∀ i, g (Pi.single i true) = 0) (ω : ι → Bool) : g ω = 0 := by
  have h0 : g 0 = 0 := by simpa using hg 0 0
  let G : (ι → Bool) →+ M := ⟨⟨g, h0⟩, hg⟩
  have : G = 0 := AddMonoidHom.functions_ext _ _ _ fun i x => by
    cases x
    · exact (congrArg G (Pi.single_zero i)).trans (map_zero G)
    · exact h i
  exact DFunLike.congr_fun this ω

theorem att_tape_single :
    ∀ x : AL, ∀ b : Bool, Exact (aw b b 0 (Pi.single x true)) 0 ∧
      Exact (vw b 0 (Pi.single x true)) 0 ∧ syn (aw b (!b) 0 (Pi.single x true)) = 0 := by
  decide +kernel

/-- **The tape** gives codewords: in the checked picture of the ancilla and in the verification
the logical value of the codeword is `0`. -/
theorem att_tape (b : Bool) (ω : AL → Bool) :
    Exact (aw b b 0 ω) 0 ∧ Exact (vw b 0 ω) 0 ∧ syn (aw b (!b) 0 ω) = 0 := by
  have ha : ∀ p ω ω', aw b p 0 (ω + ω') = aw b p 0 ω + aw b p 0 ω' := fun p ω ω' => by
    simpa using aw_add (b := b) p 0 0 ω ω'
  have hv : ∀ ω ω', vw b 0 (ω + ω') = vw b 0 ω + vw b 0 ω' := fun ω ω' => by
    simpa using vw_add (b := b) 0 0 ω ω'
  exact ⟨⟨eq_zero_of_single (fun ω => syn (aw b b 0 ω)) (fun _ _ => by rw [ha, syn_add])
        (fun x => (att_tape_single x b).1.1) ω,
      eq_zero_of_single (fun ω => par (aw b b 0 ω)) (fun _ _ => by rw [ha, par_add])
        (fun x => (att_tape_single x b).1.2) ω⟩,
    ⟨eq_zero_of_single (fun ω => syn (vw b 0 ω)) (fun _ _ => by rw [hv, syn_add])
        (fun x => (att_tape_single x b).2.1.1) ω,
      eq_zero_of_single (fun ω => par (vw b 0 ω)) (fun _ _ => by rw [hv, par_add])
        (fun x => (att_tape_single x b).2.1.2) ω⟩,
    eq_zero_of_single (fun ω => syn (aw b (!b) 0 ω)) (fun _ _ => by rw [ha, syn_add])
      (fun x => (att_tape_single x b).2.2) ω⟩

theorem aw_tape (b p : Bool) (F : AL → Fault) (ω : AL → Bool) :
    aw b p F ω = aw b p F 0 + aw b p 0 ω := by
  simpa using aw_add (b := b) p F 0 0 ω

/-- The verification does not depend on the tape. -/
theorem exact_vw_iff (b : Bool) (F : AL → Fault) (ω : AL → Bool) :
    Exact (vw b F ω) 0 ↔ Exact (vw b F 0) 0 := by
  have h : vw b F ω = vw b F 0 + vw b 0 ω := by simpa using vw_add (b := b) F 0 0 ω
  obtain ⟨h1, h2⟩ := (att_tape b ω).2.1
  rw [h, Exact, Exact, syn_add, par_add, h1, h2, add_zero, add_zero]

/-! ### An ancilla of the simulation -/

section Ft

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {F : FL L → Fault}
  {ω : FL L → Bool}

/-- The final state of the attempt `t` for the ancilla `σ`. -/
def attE (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (σ : Slot L) (t : Fin 3) :
    St (Bool × Fin 7) AL (FL L × Bool) :=
  attRun (fun x => Prod.mk (att σ t x)) (pol β σ) (fun x => F (att σ t x))
    fun x => ω (att σ t x)

/-- The run of the simulation. -/
abbrev frun (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool)
    (P : List (AStep (FQ Q L) (FL L))) (s : St (FQ Q L) (FL L) (FL L × Bool)) :
    St (FQ Q L) (FL L) (FL L × Bool) :=
  arun Prod.mk (ftB β) F ω P s

/-- The entry of a label which has not been executed. -/
def fresh {Q' L' K : Type} (s : St Q' L' K) (l : L') : Prop :=
  s.o l = (0, none, none)

omit [DecidableEq Q] [DecidableEq L] in
theorem labels_attS (σ : Slot L) (t : Fin 3) :
    labels (attS Q σ t) = attL.map (att σ t) := by
  rw [attS, labels_map_loc]
  simp [attP]

omit [DecidableEq Q] [DecidableEq L] in
theorem mem_labels_attS {σ : Slot L} {t : Fin 3} {l : FL L} :
    l ∈ labels (attS Q σ t) ↔ ∃ x, l = att σ t x := by
  rw [labels_attS, List.mem_map]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, mem_attL x, h.symm⟩⟩

theorem arun_attS (σ : Slot L) (t : Fin 3) (s : St (FQ Q L) (FL L) (FL L × Bool))
    (hf : ∀ x, fresh s (att σ t x)) :
    (∀ u, (frun β F ω (attS Q σ t) s).w (attι σ t u) = (attE β F ω σ t).w u) ∧
      (∀ x, (frun β F ω (attS Q σ t) s).o (att σ t x) = (attE β F ω σ t).o x) ∧
      (∀ v, (∀ b i, v ≠ (.inr (σ, t, b), i)) → (frun β F ω (attS Q σ t) s).w v = s.w v) := by
  have h := arun_pull (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (attι σ t : _ → FQ Q L) (attι_injective σ t) (att σ t) (att_injective σ t) attP s
  obtain ⟨h1, h2⟩ := arun_locs_closed (mk := fun x => Prod.mk (att σ t x))
    (β := ftB β ∘ att σ t) (F := F ∘ att σ t) (ω := ω ∘ att σ t) attP _ closed_attP
    (s.pull (attι σ t) (att σ t)) St.init (fun _ h => by simp at h) fun x => hf x
  refine ⟨fun u => ?_, fun x => ?_, fun v hv => ?_⟩
  · refine Eq.trans ?_ (h1 u (grow_attP u))
    exact congrArg (fun s => s.w u) h
  · refine Eq.trans ?_ (h2 x)
    exact congrArg (fun s => s.o x) h
  · exact arun_map_w_of_notMem (attι σ t : _ → FQ Q L) (attι_injective σ t) _ _
      (fun u => hv u.1 u.2) s

theorem arun_ancS (σ : Slot L) (s : St (FQ Q L) (FL L) (FL L × Bool))
    (hf : ∀ t x, fresh s (att σ t x)) :
    (∀ t i, (frun β F ω (ancS Q σ) s).w (.inr (σ, t, false), i) =
      (attE β F ω σ t).w (false, i)) ∧
      (∀ t x, (frun β F ω (ancS Q σ) s).o (att σ t x) = (attE β F ω σ t).o x) ∧
      (∀ l, (∀ t x, l ≠ att σ t x) → (frun β F ω (ancS Q σ) s).o l = s.o l) ∧
      ∀ B i, (∀ t b, B ≠ .inr (σ, t, b)) →
        (frun β F ω (ancS Q σ) s).w (B, i) = s.w (B, i) := by
  have ho : ∀ (t : Fin 3) (s : St (FQ Q L) (FL L) (FL L × Bool)) (l : FL L),
      (∀ x, l ≠ att σ t x) → (frun β F ω (attS Q σ t) s).o l = s.o l := fun t s l hl =>
    arun_o_of_notMem (fun h => by obtain ⟨x, hx⟩ := mem_labels_attS.mp h; exact hl x hx) s
  have hne : ∀ {t t' : Fin 3}, t ≠ t' → ∀ x y, (att σ t x : FL L) ≠ att σ t' y := by
    intro t t' h x y he
    simp only [att, Sum.inl.injEq, Prod.mk.injEq] at he
    exact h he.2.1
  have hnw : ∀ {t t' : Fin 3}, t ≠ t' → ∀ (c : Bool) (i : Fin 7) (b : Bool) (j : Fin 7),
      ((.inr (σ, t, c), i) : FQ Q L) ≠ (.inr (σ, t', b), j) := by
    intro t t' h c i b j he
    simp only [Prod.mk.injEq, Sum.inr.injEq] at he
    exact h he.1.2.1
  set s₀ := frun β F ω (attS Q σ 0) s with hs₀
  set s₁ := frun β F ω (attS Q σ 1) s₀ with hs₁
  have hrun : frun β F ω (ancS Q σ) s = frun β F ω (attS Q σ 2) s₁ := by
    rw [ancS, frun, arun_append, arun_append]
  have f1 : ∀ x, fresh s₀ (att σ 1 x) := fun x => (ho 0 s _ (hne (by decide) x)).trans (hf 1 x)
  have f2 : ∀ x, fresh s₁ (att σ 2 x) := fun x =>
    (ho 1 s₀ _ (hne (by decide) x)).trans ((ho 0 s _ (hne (by decide) x)).trans (hf 2 x))
  obtain ⟨a1, a2, a3⟩ := arun_attS (Q := Q) (β := β) (F := F) (ω := ω) σ 0 s (hf 0)
  obtain ⟨b1, b2, b3⟩ := arun_attS (Q := Q) (β := β) (F := F) (ω := ω) σ 1 s₀ f1
  obtain ⟨c1, c2, c3⟩ := arun_attS (Q := Q) (β := β) (F := F) (ω := ω) σ 2 s₁ f2
  rw [hrun]
  refine ⟨fun t i => ?_, fun t x => ?_, fun l hl => ?_, fun B i hB => ?_⟩
  · fin_cases t
    · exact (c3 _ fun _ _ => hnw (by decide) _ _ _ _).trans
        ((b3 _ fun _ _ => hnw (by decide) _ _ _ _).trans (a1 (false, i)))
    · exact (c3 _ fun _ _ => hnw (by decide) _ _ _ _).trans (b1 (false, i))
    · exact c1 (false, i)
  · fin_cases t
    · exact (ho 2 _ _ (hne (by decide) x)).trans ((ho 1 _ _ (hne (by decide) x)).trans (a2 x))
    · exact (ho 2 _ _ (hne (by decide) x)).trans (b2 x)
    · exact c2 x
  · exact (ho 2 _ _ (hl 2)).trans ((ho 1 _ _ (hl 1)).trans (ho 0 _ _ (hl 0)))
  · have : ∀ t b (j : Fin 7), ((B, i) : FQ Q L) ≠ (.inr (σ, t, b), j) := fun t b j h =>
      hB t b (Prod.ext_iff.mp h).1
    exact (c3 _ (this 2)).trans ((b3 _ (this 1)).trans (a3 _ (this 0)))

/-! ### One half of the error correction -/

/-- The word of a data block in one picture. -/
def bl (s : St (FQ Q L) (FL L) (FL L × Bool)) (p : Bool) (q : Q) : W7 :=
  fun i => s.pic p (.inl q, i)

/-- The faults of the couplings on the data (`false`) and on the ancilla (`true`), in the
picture `p`. -/
def fcp (F : FL L → Fault) (e : L × Bool) (h p : Bool) (c : Bool) : W7 :=
  fun i => if c then (fpic p (F (ecl e h false i))).1.2 else (fpic p (F (ecl e h false i))).1.1

/-- The faults of the measurements in the picture `p`. -/
def fms (F : FL L → Fault) (e : L × Bool) (h p : Bool) : W7 :=
  fun i => (fpic p (F (ecl e h true i))).2

/-- The word of the ancilla of an attempt in the picture `p`. -/
def awE (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (σ : Slot L) (t : Fin 3) (p : Bool) :
    W7 :=
  aw (pol β σ) p (fun x => F (att σ t x)) fun x => ω (att σ t x)

omit [DecidableEq L] in
theorem attE_pic (σ : Slot L) (t : Fin 3) (p : Bool) (i : Fin 7) :
    (attE β F ω σ t).pic p (false, i) = awE β F ω σ t p i :=
  (attRun_bits _ _).1 p i

theorem w_pic {Q₁ L₁ Q₂ L₂ K : Type} {s : St Q₁ L₁ K} {s' : St Q₂ L₂ K} {u : Q₁} {v : Q₂}
    (h : s.w u = s'.w v) (p : Bool) :
    s.pic p u = s'.pic p v := by
  obtain ⟨h1, h2, -⟩ := w_eq_iff.mp h
  cases p
  · exact h1
  · exact h2

omit [DecidableEq Q] [DecidableEq L] in
theorem vrec_congr {r r' : FL L → Bool} {σ : Slot L}
    (h : ∀ t i, r (att σ t (.inr (1, i))) = r' (att σ t (.inr (1, i)))) : pick r σ = pick r' σ := by
  have : ∀ t, vrec r σ t = vrec r' σ t := fun t => funext fun i => h t i
  rw [pick, pick, this, this]

theorem arun_halfS (e : L × Bool) (q : Q) (h : Bool) (s : St (FQ Q L) (FL L) (FL L × Bool))
    (hf : ∀ t x, fresh s (att (.inr (e, h)) t x)) :
    let σ : Slot L := .inr (e, h)
    let s' := frun β F ω (halfS e q h) s
    let τ := pick s'.r σ
    (∀ t x, s'.o (att σ t x) = (attE β F ω σ t).o x) ∧
      (∀ i, s'.ctx (ecl e h false i) = (s.last (.inl q, i), some (att σ τ (.inr (2, i)), false)) ∧
        s'.ctx (ecl e h true i) = (some (ecl e h false i, true), none)) ∧
      (∀ l, (∀ t x, l ≠ att σ t x) → (∀ m i, l ≠ ecl e h m i) → s'.o l = s.o l) ∧
      (∀ i, s'.last (.inl q, i) = some (ecl e h false i, false)) ∧
      bl s' h q = bl s h q + awE β F ω σ τ h + fcp F e h h false ∧
      bl s' (!h) q = bl s (!h) q + fcp F e h (!h) false + corr (syn (bl s (!h) q +
        awE β F ω σ τ (!h) + fcp F e h (!h) true + fms F e h (!h))) ∧
      ∀ B i, B ≠ .inl q → (∀ t b, B ≠ .inr (σ, t, b)) → s'.w (B, i) = s.w (B, i) := by
  intro σ s' τ
  obtain ⟨a1, a2, a3, a4⟩ := arun_ancS (Q := Q) (β := β) (F := F) (ω := ω) σ s hf
  set s₁ := frun β F ω (ancS Q σ) s with hs₁
  obtain ⟨b1, b2, b3⟩ := arun_tsel (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F)
    (ω := ω) (.inr (σ, 0, false) : FB Q L) (fun r => .inr (σ, pick r σ, false)) s₁
  set s₂ := frun β F ω ((List.finRange 7).map fun i => .sel (.inr (σ, 0, false), i)
      fun r => (.inr (σ, pick r σ, false), i)) s₁ with hs₂
  obtain ⟨c1, c2⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F)
    (ω := ω) (ecl e h false) (fun i j hij => by simpa using hij)
    (fun i => .cnot ((.inl q, i) : FQ Q L) (.inr (σ, 0, false), i) (by simp))
    (fun i u hu => by
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rfl) s₂
  set s₃ := frun β F ω (tloc (ecl e h false) fun i =>
    .cnot ((.inl q, i) : FQ Q L) (.inr (σ, 0, false), i) (by simp)) s₂ with hs₃
  obtain ⟨d1, d2⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F)
    (ω := ω) (ecl e h true) (fun i j hij => by simpa using hij)
    (fun i => .meas ((.inr (σ, 0, false), i) : FQ Q L))
    (fun i u hu => by
      simp only [Op.supp, List.mem_singleton] at hu
      rw [hu]) s₃
  set s₄ := frun β F ω (tloc (ecl e h true) fun i =>
    .meas ((.inr (σ, 0, false), i) : FQ Q L)) s₃ with hs₄
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := arun_tfix (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β)
    (F := F) (ω := ω) (.inl q : FB Q L)
    (fun r => if h then corr (syn (mrec r e h)) else 0)
    (fun r => if h then 0 else corr (syn (mrec r e h))) s₄
  have hrun : s' = arun Prod.mk (ftB β) F ω ((List.finRange 7).map fun i =>
      .fix (.inl q, i) (fun r => (if h then corr (syn (mrec r e h)) else 0) i)
        fun r => (if h then 0 else corr (syn (mrec r e h))) i) s₄ := by
    rw [hs₄, hs₃, hs₂, hs₁]
    simp only [s', halfS, frun, arun_append]
    rfl
  rw [← hrun] at g1 g2 g3 g4 g5 g6
  -- the entries outside the coupling and the measurement
  have ho : ∀ l, (∀ m i, l ≠ ecl e h m i) → s'.o l = s₁.o l := by
    intro l hl
    have e4 : s'.o l = s₄.o l := o_eq_iff.mpr ⟨congrFun g4 l, congrFun g6 l⟩
    have e3 : s₄.o l = s₃.o l := arun_o_of_notMem (by
      rw [labels_map_loc]
      intro hm
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
      exact hl true i hi.symm) s₃
    have e2 : s₃.o l = s₂.o l := arun_o_of_notMem (by
      rw [labels_map_loc]
      intro hm
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
      exact hl false i hi.symm) s₂
    exact e4.trans (e3.trans (e2.trans (o_eq_iff.mpr ⟨congrFun b2 l, congrFun b3 l⟩)))
  have hτ : pick s₁.r σ = τ := (vrec_congr fun t i => (o_eq_iff.mp (ho _ (by simp))).1).symm
  -- the wires before the coupling
  have wq : ∀ i, s₂.w (.inl q, i) = s.w (.inl q, i) := fun i => by
    rw [b1, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact a4 _ _ (by simp)
  have wa : ∀ i, s₂.w (.inr (σ, 0, false), i) = (attE β F ω σ τ).w (false, i) := fun i => by
    rw [b1, Equiv.swap_apply_left, hτ]
    exact a1 _ _
  have xq : ∀ p i, s₂.pic p (.inl q, i) = bl s p q i := fun p i => w_pic (wq i) p
  have xa : ∀ p i, s₂.pic p (.inr (σ, 0, false), i) = awE β F ω σ τ p i := fun p i =>
    (w_pic (wa i) p).trans (attE_pic _ _ _ _)
  have lq : ∀ i, s₂.last (.inl q, i) = s.last (.inl q, i) := fun i => (w_eq_iff.mp (wq i)).2.2
  have la : ∀ i, s₂.last (.inr (σ, 0, false), i) = some (att σ τ (.inr (2, i)), false) := fun i =>
    (w_eq_iff.mp (wa i)).2.2.trans ((attRun_last _ _).1 i)
  -- the wires after the coupling
  have w3 : ∀ i, s₄.w (.inl q, i) = s₃.w (.inl q, i) := fun i => by
    rw [d1]
    exact exec_loc_w_of_notMem (by simp [Op.supp])
  have w3l : ∀ i, s₃.last (.inl q, i) = some (ecl e h false i, false) := fun i => by
    rw [(w_eq_iff.mp (c1 (.inl q, i))).2.2]
    simp [exec, after]
  have w3a : ∀ i, s₃.last (.inr (σ, 0, false), i) = some (ecl e h false i, true) := fun i => by
    rw [(w_eq_iff.mp (c1 (.inr (σ, 0, false), i))).2.2]
    simp [exec, after]
  have x1 : ∀ i, s₃.pic h (.inl q, i) =
      bl s h q i + awE β F ω σ τ h i + fcp F e h h false i := fun i => by
    rw [w_pic (c1 (.inl q, i)) h, ← xq, ← xa]
    cases h <;> simp [St.pic, exec, step, kill, ftB, fcp, fpic]
  have x2 : ∀ i, s₃.pic (!h) (.inl q, i) = bl s (!h) q i + fcp F e h (!h) false i := fun i => by
    rw [w_pic (c1 (.inl q, i)) (!h), ← xq]
    cases h <;> simp [St.pic, exec, step, kill, ftB, fcp, fpic]
  have x3 : ∀ i, s₃.pic (!h) (.inr (σ, 0, false), i) =
      bl s (!h) q i + awE β F ω σ τ (!h) i + fcp F e h (!h) true i := fun i => by
    rw [w_pic (c1 (.inr (σ, 0, false), i)) (!h), ← xq, ← xa]
    cases h <;> simp [St.pic, exec, step, kill, ftB, fcp, fpic] <;> grind
  -- the record of the measurement
  have hm : mrec s₄.r e h = bl s (!h) q + awE β F ω σ τ (!h) + fcp F e h (!h) true +
      fms F e h (!h) := by
    funext i
    rw [mrec, (o_eq_iff.mp (d2 i)).1]
    simp only [Pi.add_apply]
    rw [← x3]
    cases h <;> simp [St.pic, exec, step, ftB, fms, fpic]
  refine ⟨fun t x => (ho _ (by simp)).trans (a2 t x), fun i => ⟨?_, ?_⟩, fun l hl hl' =>
    (ho l hl').trans (a3 l hl), fun i => ?_, ?_, ?_, fun B i hB hB' => ?_⟩
  · have e4 : s'.ctx (ecl e h false i) = s₄.ctx (ecl e h false i) := congrFun g6 _
    have e3 : s₄.o (ecl e h false i) = s₃.o (ecl e h false i) := arun_o_of_notMem (by
      rw [labels_map_loc]
      simp) s₃
    rw [e4, (o_eq_iff.mp e3).2, (o_eq_iff.mp (c2 i)).2, ← lq, ← la]
    simp [exec, inputs]
  · rw [g6, (o_eq_iff.mp (d2 i)).2, ← w3a]
    simp [exec, inputs]
  · rw [g5, (w_eq_iff.mp (w3 i)).2.2, w3l]
  · funext i
    have : s'.pic h (.inl q, i) = s₄.pic h (.inl q, i) := by
      cases h
      · simpa [St.pic] using g1 i
      · simpa [St.pic] using g2 i
    exact this.trans ((w_pic (w3 i) h).trans (x1 i))
  · funext i
    have : s'.pic (!h) (.inl q, i) = s₄.pic (!h) (.inl q, i) + corr (syn (mrec s₄.r e h)) i := by
      cases h
      · simpa [St.pic] using g2 i
      · simpa [St.pic] using g1 i
    rw [bl, this, w_pic (w3 i) (!h), x2, hm]
    rfl
  · rw [g3 B i hB, d1]
    have h0 : B ≠ .inr (σ, 0, false) := hB' 0 false
    rw [exec_loc_w_of_notMem (by simp [Op.supp, h0]), c1,
      exec_loc_w_of_notMem (by simp [Op.supp, h0, hB]), b1,
      Equiv.swap_apply_of_ne_of_ne h0 (hB' _ _)]
    exact a4 _ _ hB'

end Ft

end AGP
