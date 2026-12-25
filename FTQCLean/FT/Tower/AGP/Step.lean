/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Effect

/-!
# The simulation of one location

For every location of a program this file states what its simulation (`AGP.ftStep`) does to the
data blocks and the records (`AGP.StepOK`): the blocks of the outputs after the gate and the error
corrections, and the contexts of the locations, which determine the extended rectangle.

* `AGP.Hist`: the records and contexts which an error correction leaves behind.
* `AGP.EcOK`: the state of a block after an error correction.
* `AGP.stepOK_prep`, `AGP.stepOK_cnot`, `AGP.stepOK_wait`, `AGP.stepOK_meas`.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Sections 4 and 8.1.
-/

open Finset

namespace AGP

open CSSTower

/-! ### Homes of the labels -/

section Homes

variable {Q L : Type}

/-- The gadget (`inl l`) or error correction (`inr e`) to which a location belongs. -/
def home : FL L → L ⊕ (L × Bool)
  | .inl (.inl l, _, _) => .inl l
  | .inl (.inr (e, _), _, _) => .inr e
  | .inr (.inl (l, _)) => .inl l
  | .inr (.inr (e, _, _, _)) => .inr e

/-- The location of the simulated program to which a location belongs. -/
def homeL (x : FL L) : L :=
  (home x).elim id Prod.fst

theorem labels_sel_map {ι : Type*} (is : List ι) (f : ι → FQ Q L)
    (g : ι → (FL L → Bool) → FQ Q L) :
    labels (is.map fun i => (.sel (f i) (g i) : AStep (FQ Q L) (FL L))) = [] := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, labels_sel, ih]

theorem labels_fix_map {ι : Type*} (is : List ι) (f : ι → FQ Q L)
    (g g' : ι → (FL L → Bool) → Bool) :
    labels (is.map fun i => (.fix (f i) (g i) (g' i) : AStep (FQ Q L) (FL L))) = [] := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, labels_fix, ih]

/-- The labels of the three attempts for an ancilla. -/
def ancL (σ : Slot L) : List (FL L) :=
  attL.map (att σ 0) ++ attL.map (att σ 1) ++ attL.map (att σ 2)

theorem labels_ancS (σ : Slot L) : labels (ancS Q σ) = ancL σ := by
  rw [ancS, labels_append, labels_append, labels_attS, labels_attS, labels_attS, ancL]

/-- The labels of an error correction. -/
def ecL (e : L × Bool) : List (FL L) :=
  [false, true].flatMap fun h => ancL (.inr (e, h)) ++ (List.finRange 7).map (ecl e h false) ++
    (List.finRange 7).map (ecl e h true)

theorem labels_ecS (e : L × Bool) (q : Q) : labels (ecStep e q) = ecL e := by
  simp only [ecStep, halfS, labels_append, labels_ancS, labels_sel_map, labels_fix_map,
    labels_map_loc, ecL, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem mem_ancL {σ : Slot L} {x : FL L} : x ∈ ancL σ ↔ ∃ t y, x = att σ t y := by
  simp only [ancL, List.mem_append, List.mem_map]
  constructor
  · rintro ((⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩)
    exacts [⟨0, y, rfl⟩, ⟨1, y, rfl⟩, ⟨2, y, rfl⟩]
  · rintro ⟨t, y, rfl⟩
    fin_cases t
    · exact .inl (.inl ⟨y, mem_attL y, rfl⟩)
    · exact .inl (.inr ⟨y, mem_attL y, rfl⟩)
    · exact .inr ⟨y, mem_attL y, rfl⟩

theorem nodup_ancL (σ : Slot L) : (ancL σ).Nodup := by
  have h : ∀ t, (attL.map (att σ t)).Nodup := fun t =>
    nodup_attL.map (att_injective σ t)
  refine List.Nodup.append (List.Nodup.append (h 0) (h 1) ?_) (h 2) ?_
  · intro x hx hy
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    simp at hy
  · intro x hx hy
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
    simp at hx

theorem mem_ecL {e : L × Bool} {x : FL L} : x ∈ ecL e ↔ home x = .inr e := by
  constructor
  · intro h
    obtain ⟨h', -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨t, y, rfl⟩ := mem_ancL.mp h
        rfl
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      rfl
  · intro h
    rcases x with ⟨l | ⟨e', h'⟩, t, y⟩ | ⟨l, i⟩ | ⟨e', h', m, i⟩ <;>
      simp only [home, reduceCtorEq, Sum.inr.injEq] at h
    · subst h
      refine List.mem_flatMap.mpr ⟨h', by cases h' <;> simp, ?_⟩
      exact List.mem_append_left _ (List.mem_append_left _ (mem_ancL.mpr ⟨t, y, rfl⟩))
    · subst h
      refine List.mem_flatMap.mpr ⟨h', by cases h' <;> simp, ?_⟩
      cases m
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem nodup_ecL (e : L × Bool) : (ecL e).Nodup := by
  have hf : ∀ h m, ((List.finRange 7).map (ecl e h m)).Nodup := fun h m =>
    (List.nodup_finRange 7).map fun i j hij => by simpa using hij
  have hh : ∀ h, (ancL (.inr (e, h)) ++ (List.finRange 7).map (ecl e h false) ++
      (List.finRange 7).map (ecl e h true)).Nodup := by
    intro h
    refine List.Nodup.append (List.Nodup.append (nodup_ancL _) (hf h false) ?_) (hf h true) ?_
    · intro x hx hy
      obtain ⟨t, y, rfl⟩ := mem_ancL.mp hx
      simp at hy
    · intro x hx hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨t, y, h⟩ := mem_ancL.mp h
        simp at h
      · simp at h
  simp only [ecL, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.Nodup.append (hh false) (hh true) ?_
  have key : ∀ h x, x ∈ ancL (.inr (e, h)) ++ (List.finRange 7).map (ecl e h false) ++
      (List.finRange 7).map (ecl e h true) → (∃ t y, x = att (.inr (e, h)) t y) ∨
        ∃ m i, x = ecl e h m i := by
    intro h x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inl (mem_ancL.mp hx)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact .inr ⟨_, _, rfl⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact .inr ⟨_, _, rfl⟩
  intro x hx hy
  rcases key _ _ hx with ⟨t, y, rfl⟩ | ⟨m, i, rfl⟩ <;>
    rcases key _ _ hy with ⟨t', y', h⟩ | ⟨m', i', h⟩ <;> simp at h

/-- The labels of the simulation of a step. -/
def stepL : AStep Q L → List (FL L)
  | .loc l (.prep _) => ancL (.inl l) ++ (List.finRange 7).map (gad l) ++ ecL (l, false)
  | .loc l (.cnot _ _ _) => (List.finRange 7).map (gad l) ++ ecL (l, false) ++ ecL (l, true)
  | .loc l (.meas _) => (List.finRange 7).map (gad l)
  | .loc l (.wait _) => (List.finRange 7).map (gad l) ++ ecL (l, false)
  | _ => []

theorem labels_ftStep (t : AStep Q L) : labels (ftStep t) = stepL t := by
  rcases t with ⟨l, q | ⟨a, c, h⟩ | q | q⟩ | ⟨q, c⟩ | ⟨q, f, g⟩ <;>
    simp only [ftStep, labels_append, labels_ancS, labels_sel_map, labels_fix_map,
      labels_map_loc, labels_ecS, stepL, List.append_nil]

theorem homeL_of_mem_stepL {t : AStep Q L} {x : FL L} (h : x ∈ stepL t) :
    t.lab? = some (homeL x) := by
  have h1 : ∀ l : L, x ∈ (List.finRange 7).map (gad l) → homeL x = l := by
    intro l h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    rfl
  have h2 : ∀ e : L × Bool, x ∈ ecL e → homeL x = e.1 := fun e h => by
    rw [homeL, mem_ecL.mp h]
    rfl
  have h3 : ∀ l : L, x ∈ ancL (.inl l) → homeL x = l := by
    intro l h
    obtain ⟨t, y, rfl⟩ := mem_ancL.mp h
    rfl
  rcases t with ⟨l, q | ⟨a, c, h⟩ | q | q⟩ | ⟨q, c⟩ | ⟨q, f, g⟩ <;>
    simp only [stepL, List.mem_append, List.not_mem_nil] at h
  · rcases h with (h | h) | h
    · rw [h3 _ h]; rfl
    · rw [h1 _ h]; rfl
    · rw [h2 _ h]; rfl
  · rcases h with (h | h) | h
    · rw [h1 _ h]; rfl
    · rw [h2 _ h]; rfl
    · rw [h2 _ h]; rfl
  · rw [h1 _ h]; rfl
  · rcases h with h | h
    · rw [h1 _ h]; rfl
    · rw [h2 _ h]; rfl

theorem nodup_stepL (t : AStep Q L) : (stepL t).Nodup := by
  have hg : ∀ l : L, ((List.finRange 7).map (gad l)).Nodup := fun l =>
    (List.nodup_finRange 7).map fun i j hij => by simpa using hij
  have hge : ∀ (l : L) e, ((List.finRange 7).map (gad l) ++ ecL e).Nodup := by
    intro l e
    refine (hg l).append (nodup_ecL e) fun x hx hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simpa [home] using mem_ecL.mp hy
  rcases t with ⟨l, q | ⟨a, c, h⟩ | q | q⟩ | ⟨q, c⟩ | ⟨q, f, g⟩
  · rw [stepL, List.append_assoc]
    refine (nodup_ancL _).append (hge l _) fun x hx hy => ?_
    obtain ⟨t, y, rfl⟩ := mem_ancL.mp hx
    rcases List.mem_append.mp hy with h | h
    · simp at h
    · simpa [home] using mem_ecL.mp h
  · refine (hge l _).append (nodup_ecL _) fun x hx hy => ?_
    have h2 := mem_ecL.mp hy
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      simp [home] at h2
    · rw [mem_ecL.mp h] at h2
      simp at h2
  · exact hg l
  · exact hge l _
  · exact List.nodup_nil
  · exact List.nodup_nil

/-- The simulation of a program changes only the entries which belong to its locations. -/
theorem homeL_mem_of_mem_labels_ft {P : List (AStep Q L)} {x : FL L} (h : x ∈ labels (ft P)) :
    homeL x ∈ labels P := by
  induction P with
  | nil => simp [ft] at h
  | cons t P ih =>
    rw [ft, List.flatMap_cons, labels_append, labels_ftStep] at h
    rcases List.mem_append.mp h with h | h
    · have := homeL_of_mem_stepL h
      cases t with
      | loc l op =>
        have : l = homeL x := by simpa [AStep.lab?] using this
        simp [this]
      | _ => simp [stepL] at h
    · have := ih h
      cases t <;> simp [this]

/-- The locations of the simulation have distinct labels. -/
theorem nodup_labels_ft {P : List (AStep Q L)} (h : (labels P).Nodup) :
    (labels (ft P)).Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons t P ih =>
    rw [ft, List.flatMap_cons, labels_append, labels_ftStep]
    have hP : (labels P).Nodup := by
      cases t <;> simp_all
    refine (nodup_stepL t).append (ih hP) fun x hx hy => ?_
    have h1 := homeL_of_mem_stepL hx
    have h2 := homeL_mem_of_mem_labels_ft hy
    cases t with
    | loc l op =>
      have h3 : l = homeL x := by simpa [AStep.lab?] using h1
      rw [labels_loc, List.nodup_cons, h3] at h
      exact h.1 h2
    | _ => simp [stepL] at hx

end Homes

section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {F : FL L → Fault}
  {ω : FL L → Bool} {s s' : St (FQ Q L) (FL L) (FL L × Bool)}

/-! ### After an error correction -/

/-- The faults in the used locations of the last error correction on a block, if there is one. -/
def fO (F : FL L → Fault) (r : FL L → Bool) : Option (L × Bool) → UE → Fault
  | none => 0
  | some e => fun u => F (labE e (fun h => pick r (.inr (e, h))) u)

/-- The last locations on the qubits of a block, from the last error correction. -/
def lE : Option (L × Bool) → Fin 7 → Option (FL L × Bool)
  | none, _ => none
  | some e, i => some (ecl e true false i, false)

/-- **The records and contexts of the error correction** `e`, which follows the output `e.2` of
the gadget of `e.1`. -/
def Hist (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool)
    (s : St (FQ Q L) (FL L) (FL L × Bool)) (e : L × Bool) : Prop :=
  (∀ h t x, s.o (att (.inr (e, h)) t x) = (attE β F ω (.inr (e, h)) t).o x) ∧
    ∀ h m i, s.ctx (ecl e h m i) = ctxM e (fun h => pick s.r (.inr (e, h)))
      (fun i => some (gad e.1 i, e.2)) h (m, i)

/-- **The block `u` after the error correction** `e`, applied to the words `y`: a codeword plus
the residual error. -/
def EcOK (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool)
    (s : St (FQ Q L) (FL L) (FL L × Bool)) (e : L × Bool) (u : Q) (y : Bool → W7) : Prop :=
  Hist β F ω s e ∧ (∀ i, s.last (.inl u, i) = lE (some e) i) ∧
    ∀ p, ∃ κ, syn κ = 0 ∧ par κ = dec (y p + einn p (fO F s.r (some e))) ∧
      bl s p u = κ + eres p (fO F s.r (some e))

theorem o_eq_of_home {P : List (AStep (FQ Q L) (FL L))} {x : FL L} (h : x ∉ labels P) :
    (frun β F ω P s).o x = s.o x :=
  arun_o_of_notMem h s

theorem ecOK_ecS {e : L × Bool} {u : Q} (hf : ∀ x, home x = .inr e → fresh s x)
    (hl : ∀ i, s.last (.inl u, i) = some (gad e.1 i, e.2)) :
    EcOK β F ω (frun β F ω (ecStep e u) s) e u (fun p => bl s p u) ∧
      (∀ x, home x ≠ .inr e → (frun β F ω (ecStep e u) s).o x = s.o x) ∧
      ∀ v i, v ≠ u → (frun β F ω (ecStep e u) s).w (.inl v, i) = s.w (.inl v, i) := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := arun_ecS (β := β) (F := F) (ω := ω) e u s
    fun h t x => hf _ rfl
  refine ⟨⟨⟨h2, fun h m i => ?_⟩, h5, h1⟩, fun x hx => arun_o_of_notMem ?_ s, fun v i hv =>
    h6 (.inl v) i (by simpa using hv) (by simp)⟩
  · rw [h3]
    congr 1
    exact funext hl
  · rw [labels_ecS, mem_ecL]
    exact hx

omit [DecidableEq L] in
theorem pick_congr {r r' : FL L → Bool} {σ : Slot L}
    (h : ∀ t x, r (att σ t x) = r' (att σ t x)) : pick r σ = pick r' σ :=
  vrec_congr fun t _ => h t _

omit [DecidableEq L] in
theorem fO_congr {r r' : FL L → Bool} {e : L × Bool}
    (h : ∀ x, home x = .inr e → r x = r' x) : fO F r (some e) = fO F r' (some e) := by
  have : (fun h => pick r (.inr (e, h))) = fun h => pick r' (.inr (e, h)) :=
    funext fun h' => pick_congr fun t x => h _ rfl
  rw [fO, fO, this]

omit [DecidableEq Q] [DecidableEq L] in
theorem Hist.congr {e : L × Bool} (h : Hist β F ω s e)
    (ho : ∀ x, home x = .inr e → s'.o x = s.o x) : Hist β F ω s' e := by
  have : (fun h => pick s'.r (.inr (e, h))) = fun h => pick s.r (.inr (e, h)) :=
    funext fun h' => pick_congr fun t x => (o_eq_iff.mp (ho _ rfl)).1
  refine ⟨fun h' t x => (ho _ rfl).trans (h.1 h' t x), fun h' m i => ?_⟩
  rw [(o_eq_iff.mp (ho (ecl e h' m i) rfl)).2, h.2, this]

omit [DecidableEq Q] [DecidableEq L] in
theorem EcOK.congr {e : L × Bool} {u : Q} {y : Bool → W7} (h : EcOK β F ω s e u y)
    (ho : ∀ x, home x = .inr e → s'.o x = s.o x)
    (hw : ∀ i, s'.w (.inl u, i) = s.w (.inl u, i)) : EcOK β F ω s' e u y := by
  refine ⟨h.1.congr ho, fun i => (w_eq_iff.mp (hw i)).2.2.trans (h.2.1 i), fun p => ?_⟩
  have hb : bl s' p u = bl s p u := funext fun i => w_pic (hw i) p
  rw [hb, fO_congr (r' := s.r) fun x hx => (o_eq_iff.mp (ho x hx)).1]
  exact h.2.2 p

/-! ### The gates -/

/-- The faults of the gadget `l` on its first (`false`) or second (`true`) block. -/
def gW (F : FL L → Fault) (l : L) (p j : Bool) : W7 := fun i =>
  if j then (fpic p (F (gad l i))).1.2 else (fpic p (F (gad l i))).1.1

/-- The output `k` of an operation. -/
def outW : Op Q → Bool → Option Q
  | .prep q, false => some q
  | .cnot a _ _, false => some a
  | .cnot _ c _, true => some c
  | .wait q, false => some q
  | _, _ => none

/-- The words of the outputs of the operation `op` in the picture `p` after its gadget, and what
the gadget writes. -/
def Spec (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (l : L)
    (s s' : St (FQ Q L) (FL L) (FL L × Bool)) (y : Bool → Bool → W7) : Op Q → Prop
  | .prep _ =>
    (∀ p, y false p = awE β F ω (.inl l) (pick s'.r (.inl l)) p + gW F l p false) ∧
      (∀ t x, s'.o (att (.inl l) t x) = (attE β F ω (.inl l) t).o x) ∧
      ∀ i, s'.o (gad l i) =
        (s.r (gad l i), some (att (.inl l) (pick s'.r (.inl l)) (.inr (2, i)), false), none)
  | .cnot a c _ =>
    (∀ p, y false p = bl s p a + (if β l ^^ p then bl s p c else 0) + gW F l p false) ∧
      (∀ p, y true p = bl s p c + (if β l ^^ p then 0 else bl s p a) + gW F l p true) ∧
      ∀ i, s'.o (gad l i) = (s.r (gad l i), s.last (.inl a, i), s.last (.inl c, i))
  | .meas q => ∀ i, s'.o (gad l i) =
      (bl s (β l) q i + (fpic (β l) (F (gad l i))).2, s.last (.inl q, i), none)
  | .wait q => (∀ p, y false p = bl s p q + gW F l p false) ∧
      ∀ i, s'.o (gad l i) = (s.r (gad l i), s.last (.inl q, i), none)

/-- **The simulation of a location is as it should be.** -/
structure StepOK (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (l : L) (op : Op Q)
    (s s' : St (FQ Q L) (FL L) (FL L × Bool)) (y : Bool → Bool → W7) : Prop where
  other : ∀ u, u ∉ op.supp → ∀ i, s'.w (.inl u, i) = s.w (.inl u, i)
  dead : ∀ u, op = .meas u → ∀ i, s'.w (.inl u, i) = (false, false, none)
  out : ∀ k u, outW op k = some u → EcOK β F ω s' (l, k) u (y k)
  spec : Spec β F ω l s s' y op

omit [DecidableEq L] in
theorem gad_injective (l : L) : Function.Injective (gad l) := fun i j hij => by
  simpa using hij

omit [DecidableEq Q] [DecidableEq L] in
theorem home_not_mem_tloc {l : L} {f : Fin 7 → Op (FQ Q L)} {x : FL L} (h : home x ≠ .inl l) :
    x ∉ labels (tloc (gad l) f) := by
  rw [labels_map_loc]
  intro hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact h rfl

theorem stepOK_wait {l : L} {q : Q} (hf : ∀ x, homeL x = l → fresh s x) :
    ∃ y, StepOK β F ω l (.wait q) s (frun β F ω (ftStep (.loc l (.wait q))) s) y := by
  obtain ⟨a1, a2⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (gad l) (gad_injective l) (fun i => .wait ((.inl q, i) : FQ Q L)) (fun i u hu => by
      simp only [Op.supp, List.mem_singleton] at hu
      rw [hu]) s
  set s₁ := frun β F ω (tloc (gad l) fun i => .wait ((.inl q, i) : FQ Q L)) s with hs₁
  have hrun : frun β F ω (ftStep (.loc l (.wait q))) s = frun β F ω (ecStep (l, false) q) s₁ := by
    rw [ftStep, frun, arun_append]
  obtain ⟨b1, b2, b3⟩ := ecOK_ecS (β := β) (F := F) (ω := ω) (s := s₁) (e := (l, false)) (u := q)
    (fun x hx => (o_eq_of_home (home_not_mem_tloc (by simp [hx]))).trans
      (hf x (by rw [homeL, hx]; rfl)))
    (fun i => by rw [(w_eq_iff.mp (a1 _)).2.2]; simp [exec, after])
  rw [hrun]
  refine ⟨fun _ p => bl s₁ p q, fun u hu i => ?_, by simp, fun k u hk => ?_, fun p => ?_,
    fun i => ?_⟩
  · have hu' : u ≠ q := by simpa [Op.supp] using hu
    rw [b3 u i hu', a1]
    exact exec_loc_w_of_notMem (by simp [Op.supp, hu'])
  · cases k <;> simp only [outW, reduceCtorEq, Option.some.injEq] at hk
    subst hk
    exact b1
  · funext i
    refine (w_pic (a1 (.inl q, i)) p).trans ?_
    cases p <;> simp [St.pic, exec, step, kill, gW, fpic, bl]
  · rw [b2 _ (by simp [home]), a2]
    simp [St.o, exec, step, inputs]

theorem stepOK_meas {l : L} {q : Q} :
    ∃ y, StepOK β F ω l (.meas q) s (frun β F ω (ftStep (.loc l (.meas q))) s) y := by
  obtain ⟨a1, a2⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (gad l) (gad_injective l) (fun i => .meas ((.inl q, i) : FQ Q L)) (fun i u hu => by
      simp only [Op.supp, List.mem_singleton] at hu
      rw [hu]) s
  refine ⟨fun _ _ => 0, fun u hu i => ?_, fun u hu i => ?_, fun k u hk => ?_, fun i => ?_⟩
  · have hu' : u ≠ q := by simpa [Op.supp] using hu
    rw [ftStep, a1]
    exact exec_loc_w_of_notMem (by simp [Op.supp, hu'])
  · obtain rfl : q = u := by simpa using hu
    rw [ftStep, a1]
    simp only [St.w, exec, kill, after, Function.update_self]
    rfl
  · cases k <;> simp [outW] at hk
  · rw [ftStep, a2]
    cases hb : β l <;> simp [St.o, exec, step, ftB, inputs, hb, bl, St.pic, fpic]

theorem stepOK_cnot {l : L} {a c : Q} {h : a ≠ c} (hf : ∀ x, homeL x = l → fresh s x) :
    ∃ y, StepOK β F ω l (.cnot a c h) s (frun β F ω (ftStep (.loc l (.cnot a c h))) s) y := by
  obtain ⟨a1, a2⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (gad l) (gad_injective l)
    (fun i => .cnot ((.inl a, i) : FQ Q L) (.inl c, i) (by simpa using h)) (fun i u hu => by
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rfl) s
  set s₁ := frun β F ω (tloc (gad l) fun i =>
    .cnot ((.inl a, i) : FQ Q L) (.inl c, i) (by simpa using h)) s with hs₁
  have hac : ∀ i, ((.inl a, i) : FQ Q L) ≠ (.inl c, i) := fun i => by simpa using h
  have hla : ∀ i, s₁.last (.inl a, i) = some (gad l i, false) := fun i => by
    rw [(w_eq_iff.mp (a1 _)).2.2]
    simp [exec, after, h]
  have hlc : ∀ i, s₁.last (.inl c, i) = some (gad l i, true) := fun i => by
    rw [(w_eq_iff.mp (a1 _)).2.2]
    simp [exec, after]
  have hf₁ : ∀ x k, home x = .inr (l, k) → fresh s₁ x := fun x k hx =>
    (o_eq_of_home (home_not_mem_tloc (by simp [hx]))).trans (hf x (by rw [homeL, hx]; rfl))
  obtain ⟨b1, b2, b3⟩ := ecOK_ecS (β := β) (F := F) (ω := ω) (s := s₁) (e := (l, false)) (u := a)
    (fun x hx => hf₁ x _ hx) hla
  set s₂ := frun β F ω (ecStep (l, false) a) s₁ with hs₂
  have hcw : ∀ i, s₂.w (.inl c, i) = s₁.w (.inl c, i) := fun i => b3 c i h.symm
  obtain ⟨c1, c2, c3⟩ := ecOK_ecS (β := β) (F := F) (ω := ω) (s := s₂) (e := (l, true)) (u := c)
    (fun x hx => (b2 x (by simp [hx])).trans (hf₁ x _ hx))
    (fun i => ((w_eq_iff.mp (hcw i)).2.2).trans (hlc i))
  have hrun : frun β F ω (ftStep (.loc l (.cnot a c h))) s =
      frun β F ω (ecStep (l, true) c) s₂ := by
    rw [ftStep, frun, arun_append, arun_append]
  have hbc : ∀ p, bl s₂ p c = bl s₁ p c := fun p => funext fun i => w_pic (hcw i) p
  rw [hrun]
  refine ⟨fun k p => if k then bl s₁ p c else bl s₁ p a, fun u hu i => ?_, by simp,
    fun k u hk => ?_, fun p => ?_, fun p => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ : u ≠ a ∧ u ≠ c := by simpa [Op.supp] using hu
    rw [c3 u i h2, b3 u i h1, a1]
    exact exec_loc_w_of_notMem (by simp [Op.supp, h1, h2])
  · cases k <;> simp only [outW, Option.some.injEq] at hk <;> subst hk
    · exact b1.congr (fun x hx => c2 x (by simp [hx])) fun i => c3 a i h
    · simp only [hbc] at c1
      exact c1
  · funext i
    refine (w_pic (a1 (.inl a, i)) p).trans ?_
    cases p <;> cases hb : β l <;>
      simp [St.pic, exec, step, kill, ftB, gW, fpic, bl, hb, h]
  · funext i
    refine (w_pic (a1 (.inl c, i)) p).trans ?_
    cases p <;> cases hb : β l <;>
      simp [St.pic, exec, step, kill, ftB, gW, fpic, bl, hb]
  · rw [c2 _ (by simp [home]), b2 _ (by simp [home]), a2]
    cases hb : β l <;> simp [St.o, exec, step, ftB, inputs, hb]

theorem stepOK_prep {l : L} {q : Q} (hf : ∀ x, homeL x = l → fresh s x) :
    ∃ y, StepOK β F ω l (.prep q) s (frun β F ω (ftStep (.loc l (.prep q))) s) y := by
  set σ : Slot L := .inl l with hσ
  obtain ⟨d1, d2, d3, d4⟩ := arun_ancS (Q := Q) (β := β) (F := F) (ω := ω) σ s fun t x => hf _ rfl
  set s₀ := frun β F ω (ancS Q σ) s with hs₀
  obtain ⟨g1, g2, g3⟩ := arun_tsel (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F)
    (ω := ω) (.inl q : FB Q L) (fun r => .inr (σ, pick r σ, false)) s₀
  set s₃ := frun β F ω ((List.finRange 7).map fun i => .sel (.inl q, i)
      fun r => (.inr (σ, pick r σ, false), i)) s₀ with hs₃
  obtain ⟨a1, a2⟩ := arun_tloc (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F) (ω := ω)
    (gad l) (gad_injective l) (fun i => .wait ((.inl q, i) : FQ Q L)) (fun i u hu => by
      simp only [Op.supp, List.mem_singleton] at hu
      rw [hu]) s₃
  set s₁ := frun β F ω (tloc (gad l) fun i => .wait ((.inl q, i) : FQ Q L)) s₃ with hs₁
  have hrun : frun β F ω (ftStep (.loc l (.prep q))) s = frun β F ω (ecStep (l, false) q) s₁ := by
    rw [ftStep, frun, arun_append, arun_append, arun_append]
  have ho₁ : ∀ x, home x ≠ .inl l → s₁.o x = s.o x := fun x hx =>
    (o_eq_of_home (home_not_mem_tloc hx)).trans ((o_eq_iff.mpr ⟨congrFun g2 x, congrFun g3 x⟩).trans
      (d3 x (by rintro t y rfl; exact hx rfl)))
  obtain ⟨b1, b2, b3⟩ := ecOK_ecS (β := β) (F := F) (ω := ω) (s := s₁) (e := (l, false)) (u := q)
    (fun x hx => (ho₁ x (by simp [hx])).trans (hf x (by rw [homeL, hx]; rfl)))
    (fun i => by rw [(w_eq_iff.mp (a1 _)).2.2]; simp [exec, after])
  rw [hrun]
  have hsl : ∀ t x, (frun β F ω (ecStep (l, false) q) s₁).o (att σ t x) = s₀.o (att σ t x) :=
    fun t x => (b2 _ (by simp [home, hσ])).trans ((o_eq_of_home (by
      rw [labels_map_loc]
      simp)).trans (o_eq_iff.mpr ⟨congrFun g2 _, congrFun g3 _⟩))
  have hp : pick s₀.r σ = pick (frun β F ω (ecStep (l, false) q) s₁).r σ :=
    pick_congr fun t x => (o_eq_iff.mp (hsl t x)).1.symm
  have hw : ∀ i, s₃.w (.inl q, i) =
      (attE β F ω σ (pick (frun β F ω (ecStep (l, false) q) s₁).r σ)).w (false, i) := fun i => by
    rw [g1, Equiv.swap_apply_left, hp]
    exact d1 _ i
  refine ⟨fun _ p => bl s₁ p q, fun u hu i => ?_, by simp, fun k u hk => ?_, fun p => ?_,
    fun t x => (hsl t x).trans (d2 t x), fun i => ?_⟩
  · have hu' : u ≠ q := by simpa [Op.supp] using hu
    rw [b3 u i hu', a1, exec_loc_w_of_notMem (by simp [Op.supp, hu']), g1,
      Equiv.swap_apply_of_ne_of_ne (by simpa using hu') (by simp)]
    exact d4 _ i (by simp)
  · cases k <;> simp only [outW, reduceCtorEq, Option.some.injEq] at hk
    subst hk
    exact b1
  · funext i
    refine (w_pic (a1 (.inl q, i)) p).trans ?_
    have h1 : s₃.pic p (.inl q, i) = _ := (w_pic (hw i) p).trans (attE_pic _ _ _ _)
    rw [Pi.add_apply, ← h1]
    cases p <;> simp [St.pic, exec, step, kill, gW, fpic]
  · have h1 : s₃.last (.inl q, i) = _ := (w_eq_iff.mp (hw i)).2.2.trans ((attRun_last _ _).1 i)
    have h2 : s₀.o (gad l i) = s.o (gad l i) := d3 _ (by simp)
    rw [b2 _ (by simp [home]), a2]
    have h3 : s₃.r (gad l i) = s.r (gad l i) := (congrFun g2 _).trans (o_eq_iff.mp h2).1
    simp only [St.o, exec, step, inputs, h1, h3, Function.update_self]
    rfl

/-- **The simulation of a location** does to the blocks what it should do. -/
theorem stepOK (l : L) (op : Op Q) (hf : ∀ x, homeL x = l → fresh s x) :
    ∃ y, StepOK β F ω l op s (frun β F ω (ftStep (.loc l op)) s) y := by
  cases op with
  | prep q => exact stepOK_prep hf
  | cnot a c h => exact stepOK_cnot hf
  | meas q => exact stepOK_meas
  | wait q => exact stepOK_wait hf

end Step

end AGP
