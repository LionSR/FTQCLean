/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Circuit
import FTQCLean.FT.Tower.CSS.Circuits.SteaneGadgets

/-!
# Runs of CSS circuits with classically controlled wiring

The facts about the runs of `FTQCLean.FT.Tower.AGP.Circuit` that the level reduction uses:
lists of locations, additivity, embeddings of small programs, and transversal steps on blocks of
seven wires.

Source: P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218v3, Sections 7 and 8.
-/

open Finset

namespace AGP

open CSSTower

section Defs

variable {Q L K : Type} [DecidableEq Q] [DecidableEq L]

variable {mk : L → Bool → K} {β : L → Bool} {F : L → Fault} {ω : L → Bool}


theorem kill_add (op : Op Q) (v v' : Q → Bool) : kill op (v + v') = kill op v + kill op v' := by
  cases op <;> try rfl
  funext u
  simp only [kill, Function.update_apply, Pi.add_apply]
  split_ifs <;> rfl

/-- **A list of locations is additive** in the faults, the tape and the bits of the initial
state. -/
theorem arun_locs_add (P : List (L × Op Q)) (F F' : L → Fault) (ω ω' : L → Bool)
    (s s' s'' : St Q L K) (hx : s''.x = s.x + s'.x) (hz : s''.z = s.z + s'.z)
    (hr : s''.r = s.r + s'.r) :
    (arun mk β (F + F') (ω + ω') (locs P) s'').x =
        (arun mk β F ω (locs P) s).x + (arun mk β F' ω' (locs P) s').x ∧
      (arun mk β (F + F') (ω + ω') (locs P) s'').z =
        (arun mk β F ω (locs P) s).z + (arun mk β F' ω' (locs P) s').z ∧
      (arun mk β (F + F') (ω + ω') (locs P) s'').r =
        (arun mk β F ω (locs P) s).r + (arun mk β F' ω' (locs P) s').r := by
  induction P generalizing s s' s'' with
  | nil => exact ⟨hx, hz, hr⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    have e1 := step_add (β l) l op (F l).1 (F' l).1 (ω l) (ω' l) ⟨s.x, s.r⟩ ⟨s'.x, s'.r⟩
    have e2 := step_add (!β l) l op (F l).2 (F' l).2 (ω l) (ω' l)
      ⟨s.z, (step (β l) l op (F l).1 (ω l) ⟨s.x, s.r⟩).r⟩
      ⟨s'.z, (step (β l) l op (F' l).1 (ω' l) ⟨s'.x, s'.r⟩).r⟩
    have e1' : step (β l) l op ((F + F') l).1 ((ω + ω') l) ⟨s''.x, s''.r⟩ =
        step (β l) l op (F l).1 (ω l) ⟨s.x, s.r⟩ +
          step (β l) l op (F' l).1 (ω' l) ⟨s'.x, s'.r⟩ := by
      rw [← e1, hx, hr]; rfl
    refine ih _ _ _ ?_ ?_ ?_
    · simp only [exec]
      rw [e1', PSt.add_v, kill_add]
    · simp only [exec]
      rw [e1', hz, ← kill_add, ← PSt.add_v, ← e2]; rfl
    · simp only [exec]
      rw [e1', hz, ← PSt.add_r, ← e2]; rfl

/-- The last locations and the contexts of a list of locations do not depend on the bases, the
faults, the tape and the bits. -/
theorem arun_locs_last {β' : L → Bool} (P : List (L × Op Q)) (F F' : L → Fault) (ω ω' : L → Bool)
    (s s' : St Q L K) (h1 : s.last = s'.last) (h2 : s.ctx = s'.ctx) :
    (arun mk β F ω (locs P) s).last = (arun mk β' F' ω' (locs P) s').last ∧
      (arun mk β F ω (locs P) s).ctx = (arun mk β' F' ω' (locs P) s').ctx := by
  induction P generalizing s s' with
  | nil => exact ⟨h1, h2⟩
  | cons y P ih => exact ih _ _ (by simp only [exec, h1]) (by simp only [exec, h1, h2])

/-- The bits and the record of a list of locations do not depend on the bookkeeping. -/
theorem arun_locs_bits {K' : Type} {mk' : L → Bool → K'} (P : List (L × Op Q)) (s : St Q L K)
    (s' : St Q L K') (hx : s.x = s'.x) (hz : s.z = s'.z) (hr : s.r = s'.r) :
    (arun mk β F ω (locs P) s).x = (arun mk' β F ω (locs P) s').x ∧
      (arun mk β F ω (locs P) s).z = (arun mk' β F ω (locs P) s').z ∧
        (arun mk β F ω (locs P) s).r = (arun mk' β F ω (locs P) s').r := by
  induction P generalizing s s' with
  | nil => exact ⟨hx, hz, hr⟩
  | cons y P ih =>
    exact ih _ _ (by simp only [exec, hx, hr]) (by simp only [exec, hx, hz, hr])
      (by simp only [exec, hx, hz, hr])

/-- Runs with different faults and tapes agree if every location acts in the same way. -/
theorem arun_locs_congr {F' : L → Fault} {ω' : L → Bool} (P : List (L × Op Q))
    (h : ∀ x ∈ P, ∀ s : St Q L K, exec mk β F ω s (.loc x.1 x.2) =
      exec mk β F' ω' s (.loc x.1 x.2)) (s : St Q L K) :
    arun mk β F ω (locs P) s = arun mk β F' ω' (locs P) s := by
  induction P generalizing s with
  | nil => rfl
  | cons y P ih =>
    change arun mk β F ω (locs P) _ = arun mk β F' ω' (locs P) _
    rw [h y List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

/-- **Duality**: exchanging all bases and the two parts of the faults exchanges the pictures. -/
theorem arun_locs_dual (P : List (L × Op Q)) (s s' : St Q L K) (hx : s'.x = s.z) (hz : s'.z = s.x)
    (hr : s'.r = s.r) :
    (arun mk (fun l => !β l) (fun l => ((F l).2, (F l).1)) ω (locs P) s').x =
        (arun mk β F ω (locs P) s).z ∧
      (arun mk (fun l => !β l) (fun l => ((F l).2, (F l).1)) ω (locs P) s').z =
        (arun mk β F ω (locs P) s).x ∧
      (arun mk (fun l => !β l) (fun l => ((F l).2, (F l).1)) ω (locs P) s').r =
        (arun mk β F ω (locs P) s).r := by
  induction P generalizing s s' with
  | nil => exact ⟨hx, hz, hr⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    refine ih _ _ ?_ ?_ ?_ <;> cases hb : β l <;> cases op <;>
      simp [exec, step, kill, hb, hx, hz, hr]

/-- The `X` bits, and the records of the locations with basis `false`, depend only on the `X`
parts of the faults. -/
theorem arun_locs_x {F' : L → Fault} (hF : ∀ l, (F l).1 = (F' l).1) (P : List (L × Op Q))
    (s s' : St Q L K) (hx : s.x = s'.x) (hr : ∀ l, β l = false → s.r l = s'.r l) :
    (arun mk β F ω (locs P) s).x = (arun mk β F' ω (locs P) s').x ∧
      ∀ l, β l = false →
        (arun mk β F ω (locs P) s).r l = (arun mk β F' ω (locs P) s').r l := by
  induction P generalizing s s' with
  | nil => exact ⟨hx, hr⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    refine ih _ _ ?_ fun l' hl' => ?_
    · cases hb : β l <;> cases op <;> simp [exec, step, kill, hb, hx, hF]
    · by_cases hll : l' = l
      · subst hll
        cases op <;> simp [exec, step, hl', hx, hF, hr _ hl']
      · cases hb : β l <;> cases op <;> simp [exec, step, hb, hll, hr _ hl']

/-- The wires in use after a location: a preparation puts a wire in use. -/
def grow (D : Q → Bool) : Op Q → Q → Bool
  | .prep q => Function.update D q true
  | _ => D

/-- Does the location act only on wires in use? -/
def inUse (D : Q → Bool) : Op Q → Bool
  | .prep _ => true
  | .cnot a c _ => D a && D c
  | .meas q => D q
  | .wait q => D q

/-- Does every location of the list act only on wires in use? -/
def closed : (Q → Bool) → List (L × Op Q) → Bool
  | _, [] => true
  | D, x :: P => inUse D x.2 && closed (grow D x.2) P

/-- **A list of locations which prepares its wires** does not depend on their initial state. -/
theorem arun_locs_closed (P : List (L × Op Q)) (D : Q → Bool) (hD : closed D P = true)
    (s s' : St Q L K) (hw : ∀ u, D u = true → s.w u = s'.w u) (ho : ∀ l, s.o l = s'.o l) :
    (∀ u, P.foldl (fun D x => grow D x.2) D u = true →
      (arun mk β F ω (locs P) s).w u = (arun mk β F ω (locs P) s').w u) ∧
    ∀ l, (arun mk β F ω (locs P) s).o l = (arun mk β F ω (locs P) s').o l := by
  induction P generalizing s s' D with
  | nil => exact ⟨hw, ho⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    simp only [closed, Bool.and_eq_true] at hD
    have hprep : ∀ q, op = .prep q → (exec mk β F ω s (.loc l op)).w q =
        (exec mk β F ω s' (.loc l op)).w q ∧
        (exec mk β F ω s (.loc l op)).o l = (exec mk β F ω s' (.loc l op)).o l := by
      rintro q rfl
      have := (o_eq_iff.mp (ho l)).1
      cases hb : β l <;> simp [exec, step, kill, after, inputs, St.w, St.o, hb, this]
    have hsupp : (∃ q, op = .prep q) ∨ ∀ u ∈ op.supp, s.w u = s'.w u := by
      cases op with
      | prep q => exact .inl ⟨q, rfl⟩
      | cnot a c h =>
        simp only [inUse, Bool.and_eq_true] at hD
        refine .inr fun u hu => ?_
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hw _ hD.1.1
        · exact hw _ hD.1.2
      | _ q =>
        refine .inr fun u hu => ?_
        simp only [Op.supp, List.mem_singleton] at hu
        exact hu ▸ hw _ hD.1
    refine ih _ hD.2 _ _ (fun u hu => ?_) fun l' => ?_
    · by_cases hus : u ∈ op.supp
      · rcases hsupp with ⟨q, rfl⟩ | h
        · simp only [Op.supp, List.mem_singleton] at hus
          exact hus ▸ (hprep q rfl).1
        · exact exec_loc_w_congr h hus
      · rw [exec_loc_w_of_notMem hus, exec_loc_w_of_notMem hus]
        refine hw u ?_
        cases op with
        | prep q =>
          simp only [Op.supp, List.mem_singleton] at hus
          simpa [grow, hus] using hu
        | _ => exact hu
    · by_cases hl : l' = l
      · subst hl
        rcases hsupp with ⟨q, rfl⟩ | h
        · exact (hprep q rfl).2
        · exact exec_loc_o_congr h (ho _)
      · rw [exec_loc_o_of_ne hl, exec_loc_o_of_ne hl]
        exact ho l'

/-! ### Embedding a small program -/

section Embed

variable {Q₀ L₀ : Type} [DecidableEq Q₀] [DecidableEq L₀]

/-- The state seen through maps of wires and labels. -/
def St.pull (ι : Q₀ → Q) (lab : L₀ → L) (s : St Q L K) : St Q₀ L₀ K :=
  ⟨s.x ∘ ι, s.z ∘ ι, s.r ∘ lab, s.last ∘ ι, s.ctx ∘ lab⟩

theorem step_pull (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (hlab : Function.Injective lab) (b : Bool) (l : L₀) (op : Op Q₀) (f : PF) (w : Bool)
    (s : PSt Q L) :
    (⟨(step b (lab l) (op.map ι hι) f w s).v ∘ ι, (step b (lab l) (op.map ι hι) f w s).r ∘ lab⟩ :
      PSt Q₀ L₀) = step b l op f w ⟨s.v ∘ ι, s.r ∘ lab⟩ := by
  have h1 := step_map ι hι b (lab l) op f w s
  have h2 := step_relab lab hlab b l op f w (s.comap ι)
  rw [← h1] at h2
  exact h2

theorem exec_pull (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (hlab : Function.Injective lab) (l : L₀) (op : Op Q₀) (s : St Q L K) :
    (exec mk β F ω s (.loc (lab l) (op.map ι hι))).pull ι lab =
      exec (fun l => mk (lab l)) (β ∘ lab) (F ∘ lab) (ω ∘ lab) (s.pull ι lab) (.loc l op) := by
  have e1 := step_pull ι hι lab hlab (β (lab l)) l op (F (lab l)).1 (ω (lab l)) ⟨s.x, s.r⟩
  have e2 := step_pull ι hι lab hlab (!β (lab l)) l op (F (lab l)).2 (ω (lab l))
    ⟨s.z, (step (β (lab l)) (lab l) (op.map ι hι) (F (lab l)).1 (ω (lab l)) ⟨s.x, s.r⟩).r⟩
  have hk : ∀ v : Q → Bool, kill (op.map ι hι) v ∘ ι = kill op (v ∘ ι) := by
    intro v
    cases op <;> simp [kill, Op.map, Function.update_comp_eq_of_injective _ hι]
  simp only [exec, St.pull, Function.comp_apply]
  rw [← e1]
  simp only at e2 ⊢
  rw [← e2]
  ext u
  · exact congrFun (hk _) u
  · exact congrFun (hk _) u
  · rfl
  · cases op <;> simp [after, Op.map, Function.update_apply, hι.eq_iff]
  · cases op <;> simp [inputs, Op.map, Function.update_apply, hlab.eq_iff]
  · cases op <;> simp [inputs, Op.map, Function.update_apply, hlab.eq_iff]

/-- **Localization**: a list of locations moved along injective maps of wires and labels, seen
through these maps, is the original list. -/
theorem arun_pull (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (hlab : Function.Injective lab) (P : List (L₀ × Op Q₀)) (s : St Q L K) :
    (arun mk β F ω (P.map fun x => .loc (lab x.1) (x.2.map ι hι)) s).pull ι lab =
      arun (fun l => mk (lab l)) (β ∘ lab) (F ∘ lab) (ω ∘ lab) (locs P) (s.pull ι lab) := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, arun_cons, ih, exec_pull ι hι lab hlab]

omit [DecidableEq Q₀] [DecidableEq L₀] in
/-- The moved program leaves the wires outside the image alone. -/
theorem arun_map_w_of_notMem (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (P : List (L₀ × Op Q₀)) {u : Q} (hu : ∀ v, u ≠ ι v) (s : St Q L K) :
    (arun mk β F ω (P.map fun x => .loc (lab x.1) (x.2.map ι hι)) s).w u = s.w u := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [List.map_cons, arun_cons, ih, exec_loc_w_of_notMem]
    obtain ⟨l, op⟩ := x
    cases op <;> simp [Op.map, Op.supp, hu]

end Embed

end Defs

/-! ### Transversal steps on blocks of seven wires -/

section Transversal

variable {B L K : Type} [DecidableEq B] [DecidableEq L] {mk : L → Bool → K} {β : L → Bool}
  {F : L → Fault} {ω : L → Bool}

/-- **A transversal list of locations** acts on every position separately. -/
theorem arun_pos (lab : Fin 7 → L) (hlab : Function.Injective lab) (f : Fin 7 → Op (B × Fin 7))
    (hsupp : ∀ i, ∀ u ∈ (f i).supp, u.2 = i) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ s : St (B × Fin 7) L K,
      (∀ u, (arun mk β F ω (is.map fun i => .loc (lab i) (f i)) s).w u =
        if u.2 ∈ is then (exec mk β F ω s (.loc (lab u.2) (f u.2))).w u else s.w u) ∧
      ∀ i ∈ is, (arun mk β F ω (is.map fun i => .loc (lab i) (f i)) s).o (lab i) =
        (exec mk β F ω s (.loc (lab i) (f i))).o (lab i)
  | [], _, s => ⟨fun _ => by simp, fun _ h => by simp at h⟩
  | i :: is, hnd, s => by
    rw [List.nodup_cons] at hnd
    set s₁ := exec mk β F ω s (.loc (lab i) (f i)) with hs₁
    obtain ⟨ih1, ih2⟩ := arun_pos lab hlab f hsupp is hnd.2 s₁
    have hoff : ∀ u, u.2 ≠ i → s₁.w u = s.w u := fun u hu =>
      exec_loc_w_of_notMem fun h => hu (hsupp i u h)
    have hw : ∀ j ∈ is, ∀ u ∈ (f j).supp, s₁.w u = s.w u := fun j hj u hu =>
      hoff u (by rw [hsupp j u hu]; rintro rfl; exact hnd.1 hj)
    have hl : ∀ j ∈ is, s₁.o (lab j) = s.o (lab j) := fun j hj =>
      exec_loc_o_of_ne fun h => hnd.1 (hlab h ▸ hj)
    refine ⟨fun u => ?_, fun j hj => ?_⟩
    · rw [List.map_cons, arun_cons, ih1 u]
      by_cases h1 : u.2 ∈ is
      · rw [ite_eq_left h1, ite_eq_left (List.mem_cons_of_mem _ h1)]
        by_cases h2 : u ∈ (f u.2).supp
        · exact exec_loc_w_congr (hw _ h1) h2
        · rw [exec_loc_w_of_notMem h2, exec_loc_w_of_notMem h2]
          exact hoff u (by rintro h; exact hnd.1 (h ▸ h1))
      · rw [ite_eq_right h1]
        by_cases h2 : u.2 = i
        · rw [ite_eq_left (by simp [h2]), h2]
        · rw [ite_eq_right (by simp [h2, h1]), hoff u h2]
    · rw [List.map_cons, arun_cons]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [arun_o_of_notMem]
        rw [labels_map_loc]
        intro this
        obtain ⟨k, hk, he⟩ := List.mem_map.mp this
        exact hnd.1 (hlab he ▸ hk)
      · rw [ih2 j hj]
        exact exec_loc_o_congr (hw j hj) (hl j hj)

/-- The program of a transversal location. -/
abbrev tloc (lab : Fin 7 → L) (f : Fin 7 → Op (B × Fin 7)) : List (AStep (B × Fin 7) L) :=
  (List.finRange 7).map fun i => .loc (lab i) (f i)

theorem arun_tloc (lab : Fin 7 → L) (hlab : Function.Injective lab) (f : Fin 7 → Op (B × Fin 7))
    (hsupp : ∀ i, ∀ u ∈ (f i).supp, u.2 = i) (s : St (B × Fin 7) L K) :
    (∀ u, (arun mk β F ω (tloc lab f) s).w u =
      (exec mk β F ω s (.loc (lab u.2) (f u.2))).w u) ∧
    ∀ i, (arun mk β F ω (tloc lab f) s).o (lab i) =
      (exec mk β F ω s (.loc (lab i) (f i))).o (lab i) := by
  obtain ⟨h1, h2⟩ := arun_pos (mk := mk) (β := β) (F := F) (ω := ω) lab hlab f hsupp
    (List.finRange 7) (List.nodup_finRange 7) s
  exact ⟨fun u => by rw [h1 u, ite_eq_left (List.mem_finRange _)],
    fun i => h2 i (List.mem_finRange i)⟩

/-- **A transversal relabelling** exchanges two blocks. -/
theorem arun_tsel (b : B) (c : (L → Bool) → B) (s : St (B × Fin 7) L K) :
    let s' := arun mk β F ω ((List.finRange 7).map fun i => .sel (b, i) fun r => (c r, i)) s
    (∀ u i, s'.w (u, i) = s.w (Equiv.swap b (c s.r) u, i)) ∧ s'.r = s.r ∧ s'.ctx = s.ctx := by
  have key : ∀ is : List (Fin 7), is.Nodup → ∀ s : St (B × Fin 7) L K,
      let s' := arun mk β F ω (is.map fun i => .sel (b, i) fun r => (c r, i)) s
      (∀ u i, s'.w (u, i) = if i ∈ is then s.w (Equiv.swap b (c s.r) u, i) else s.w (u, i)) ∧
        s'.r = s.r ∧ s'.ctx = s.ctx := by
    intro is
    induction is with
    | nil => exact fun _ s => ⟨fun _ _ => by simp, rfl, rfl⟩
    | cons j is ih =>
      intro hnd s
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3⟩ := ih hnd.2 (exec mk β F ω s (.sel (b, j) fun r => (c r, j)))
      refine ⟨fun u i => ?_, h2, h3⟩
      have hsw : ∀ v : B, (exec mk β F ω s (.sel (b, j) fun r => (c r, j))).w (v, i) =
          if i = j then s.w (Equiv.swap b (c s.r) v, i) else s.w (v, i) := by
        intro v
        change s.w (Equiv.swap (b, j) (c s.r, j) (v, i)) = _
        by_cases hij : i = j
        · subst hij
          simp only [Equiv.swap_apply_def, Prod.mk.injEq, and_true, ite_true]
          split_ifs <;> rfl
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hij]) (by simp [hij]), ite_eq_right hij]
      have := h1 u i
      rw [List.map_cons, arun_cons, this]
      by_cases hi : i ∈ is
      · have hij : i ≠ j := by rintro rfl; exact hnd.1 hi
        rw [ite_eq_left hi, ite_eq_left (List.mem_cons_of_mem _ hi), hsw, ite_eq_right hij]
        rfl
      · rw [ite_eq_right hi, hsw]
        by_cases hij : i = j <;> simp [hij, hi]
  obtain ⟨h1, h2, h3⟩ := key (List.finRange 7) (List.nodup_finRange 7) s
  exact ⟨fun u i => by rw [h1 u i, ite_eq_left (List.mem_finRange i)], h2, h3⟩

/-- **A transversal correction** adds a word to a block. -/
theorem arun_tfix (b : B) (fx fz : (L → Bool) → W7) (s : St (B × Fin 7) L K) :
    let s' := arun mk β F ω
      ((List.finRange 7).map fun i => .fix (b, i) (fun r => fx r i) fun r => fz r i) s
    (∀ i, s'.x (b, i) = s.x (b, i) + fx s.r i) ∧ (∀ i, s'.z (b, i) = s.z (b, i) + fz s.r i) ∧
      (∀ u i, u ≠ b → s'.w (u, i) = s.w (u, i)) ∧ s'.r = s.r ∧ s'.last = s.last ∧
        s'.ctx = s.ctx := by
  have key : ∀ is : List (Fin 7), is.Nodup → ∀ s : St (B × Fin 7) L K,
      let s' := arun mk β F ω
        (is.map fun i => .fix (b, i) (fun r => fx r i) fun r => fz r i) s
      (∀ i, s'.x (b, i) = s.x (b, i) + if i ∈ is then fx s.r i else 0) ∧
        (∀ i, s'.z (b, i) = s.z (b, i) + if i ∈ is then fz s.r i else 0) ∧
        (∀ u i, u ≠ b → s'.w (u, i) = s.w (u, i)) ∧ s'.r = s.r ∧ s'.last = s.last ∧
          s'.ctx = s.ctx := by
    intro is
    induction is with
    | nil => exact fun _ s => ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ => rfl, rfl, rfl, rfl⟩
    | cons j is ih =>
      intro hnd s
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hnd.2
        (exec mk β F ω s (.fix (b, j) (fun r => fx r j) fun r => fz r j))
      refine ⟨fun i => ?_, fun i => ?_, fun u i hu => ?_, h4, h5, h6⟩
      · rw [List.map_cons, arun_cons, h1 i]
        by_cases hij : i = j
        · subst hij; simp [exec, hnd.1]
        · simp [exec, hij]
      · rw [List.map_cons, arun_cons, h2 i]
        by_cases hij : i = j
        · subst hij; simp [exec, hnd.1]
        · simp [exec, hij]
      · rw [List.map_cons, arun_cons, h3 u i hu]
        simp [exec, St.w, hu]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key (List.finRange 7) (List.nodup_finRange 7) s
  exact ⟨fun i => by rw [h1 i, ite_eq_left (List.mem_finRange i)],
    fun i => by rw [h2 i, ite_eq_left (List.mem_finRange i)], h3, h4, h5, h6⟩

end Transversal

end AGP
