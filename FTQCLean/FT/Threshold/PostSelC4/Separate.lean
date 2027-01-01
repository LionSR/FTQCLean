/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Good

/-!
# Faults far apart are reduced separately

Two faults `G₁` and `G₂` of `FT(C)` are *separated* when no site of one is near a site of the
other (`PostSelC4.Compile.Near`: both in one extended rectangle). Then every extended rectangle
meets at most one of them, so Procedure 14.1 flags a location for `G₁ + G₂` exactly as for the one
it meets (`DagExRec.Wiring.mem_badBy_union_iff`), and the predicted checks of `G₁` pass when those
of `G₁ + G₂` do. The reduced faults add up (`PostSelC4.Compile.accF_redF_add_of_sep`). At a
location whose extended rectangle meets only `G₁`, the frame of a link entering or leaving it is
that of `G₁` (`PostSelC4.Compile.phi_add_of_clean`): it depends on the flag of the other end of the
link, which may change only when the extended rectangle there meets `G₂`; then the error detection
of the link, which lies in both extended rectangles, has no fault, and the frame of a link with a
clean error detection vanishes for an accepted fault (`PostSelC4.Compile.phi_eq_zero_of_clean`).

## Main statements

* `DagExRec.Wiring.mem_badBy_union_iff`: Procedure 14.1 for two faults meeting no common exRec.
* `PostSelC4.Compile.phi_eq_zero_of_clean`, `PostSelC4.Compile.phi_add_of_clean`: the frames.
* `PostSelC4.Compile.accF_redF_add_of_sep`: separated faults are accepted and reduced separately.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§7–8 (the clusters of bad exRecs are treated
independently); D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Procedure 14.1.
-/

open Finset CSSTower

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : Wiring Loc Lk) [DecidableEq Loc]
  [Fintype Loc]

/-- **Procedure 14.1 for faults meeting no common exRec**: for a criterion that reads only the
faults of the truncated exRec, when no exRec meets both `A` and `B`, a location whose exRec does
not meet `B` is flagged for `A ∪ B` exactly when it is for `A`. -/
theorem mem_badBy_union_iff [DecidableEq (Site Lk Le Lg)] (B₀ : Loc → Finset (Site Lk Le Lg) → Prop)
    [∀ j S, Decidable (B₀ j S)] {A B : Finset (Site Lk Le Lg)}
    (hAB : ∀ y, ∀ a ∈ A, ∀ b ∈ B, W.inExRec y (fun _ => false) a = true →
      W.inExRec y (fun _ => false) b = false) (y : Loc)
    (hy : ∀ b ∈ B, W.inExRec y (fun _ => false) b = false) :
    y ∈ W.badBy (fun j _ => B₀ j) (A ∪ B) ↔ y ∈ W.badBy (fun j _ => B₀ j) A := by
  suffices h : ∀ n, ∀ y, W.depth - W.rk y = n → (∀ b ∈ B, W.inExRec y (fun _ => false) b = false) →
      (y ∈ W.badBy (fun j _ => B₀ j) (A ∪ B) ↔ y ∈ W.badBy (fun j _ => B₀ j) A) from
    h _ y rfl hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hn hy
  have hiff : ∀ s ∈ A, W.inExRec y (W.cutBy (fun j _ => B₀ j) (A ∪ B) y) s = true ↔
      W.inExRec y (W.cutBy (fun j _ => B₀ j) A y) s = true := by
    intro s hs
    rcases s with ⟨k, a⟩ | ⟨j, a⟩
    · change W.inExRec y _ (Site.ec k a) = true ↔ W.inExRec y _ (Site.ec k a) = true
      rw [W.inExRec_ec, W.inExRec_ec]
      by_cases hp : W.prod k = y
      · have hz : W.cons k ∈ W.badBy (fun j _ => B₀ j) (A ∪ B) ↔
            W.cons k ∈ W.badBy (fun j _ => B₀ j) A := by
          refine ih _ ?_ (W.cons k) rfl (hAB (W.cons k) _ hs · · ?_)
          · have := W.rk_lt k
            have := W.rk_lt_depth (W.cons k)
            rw [hp] at *
            omega
          · exact (W.inExRec_ec _ _ k a).mpr (Or.inl rfl)
        have h1 := W.cutBy_eq_true_iff (Bad := fun j _ => B₀ j) (Φ := A ∪ B) (j := y) (k := k)
        have h2 := W.cutBy_eq_true_iff (Bad := fun j _ => B₀ j) (Φ := A) (j := y) (k := k)
        have hc : W.cutBy (fun j _ => B₀ j) (A ∪ B) y k = W.cutBy (fun j _ => B₀ j) A y k := by
          rw [Bool.eq_iff_iff, h1, h2, hz]
        rw [hc]
      · simp [hp]
    · change W.inExRec y _ (Site.gad j a) = true ↔ W.inExRec y _ (Site.gad j a) = true
      rw [W.inExRec_gad, W.inExRec_gad]
  rw [W.mem_badBy_iff, W.mem_badBy_iff]
  have key : W.faultsIn (A ∪ B) y (W.cutBy (fun j _ => B₀ j) (A ∪ B) y) =
      W.faultsIn A y (W.cutBy (fun j _ => B₀ j) A y) := by
    ext s
    simp only [faultsIn, mem_filter, mem_union]
    constructor
    · rintro ⟨hs | hs, hin⟩
      · exact ⟨hs, (hiff s hs).mp hin⟩
      · exact absurd (hy s hs) (by rw [W.inExRec_mono hin]; decide)
    · rintro ⟨hs, hin⟩
      exact ⟨Or.inl hs, (hiff s hs).mpr hin⟩
  rw [key]

end DagExRec.Wiring

namespace PostSelC4.Compile

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-! ### Extended rectangles and neighbourhoods -/

theorem inExt_ec_iff {x : L} {k : EdLnk P} {e : Fin 28} :
    InExt x (DagExRec.Site.ec k e : Site P) ↔ k.cons = x ∨ k.val.1 = x :=
  Iff.rfl

theorem inExt_gad_iff {x j : L} {g : Fin (gadLen (P.lookup j))} :
    InExt x (gadS P j g) ↔ j = x :=
  Iff.rfl

theorem exists_inExt (s : Site P) : ∃ y, InExt y s := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · exact ⟨k.cons, Or.inl rfl⟩
  · exact ⟨j, rfl⟩

theorem near_of_inExt {y : L} {s s' : Site P} (h : InExt y s) (h' : InExt y s') : Near s s' :=
  ⟨y, h, h'⟩

theorem near_symm {s s' : Site P} (h : Near s s') : Near s' s := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, h2, h1⟩

/-- **Separated faults**: no site of `G₁` is near a site of `G₂`. -/
def Sep (G₁ G₂ : Site P → Fault) : Prop :=
  ∀ a b, G₁ a ≠ 0 → G₂ b ≠ 0 → ¬ Near a b

theorem Sep.symm {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂) : Sep G₂ G₁ :=
  fun a b ha hb hn => h b a hb ha (near_symm hn)

/-- Separated faults have no common site. -/
theorem Sep.eq_zero {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂) (s : Site P) (hs : G₁ s ≠ 0) :
    G₂ s = 0 := by
  by_contra h2
  obtain ⟨y, hy⟩ := exists_inExt s
  exact h s s hs h2 (near_of_inExt hy hy)

/-- An extended rectangle meets at most one of two separated faults. -/
theorem Sep.clean {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂) {x : L} {s₂ : Site P}
    (h₂ : InExt x s₂) (hs₂ : G₂ s₂ ≠ 0) (s : Site P) (hs : InExt x s) : G₁ s = 0 := by
  by_contra h1
  exact h s s₂ h1 hs₂ (near_of_inExt hs h₂)

/-! ### The flags of separated faults -/

section Flags

variable [Fintype Q] [Fintype L] (hP : (P.map Prod.fst).Nodup) (β : L → Bool)

theorem faultSupp_add_of_sep {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂) :
    faultSupp (G₁ + G₂) = faultSupp G₁ ∪ faultSupp G₂ := by
  ext s
  simp only [mem_union, mem_faultSupp, Pi.add_apply]
  by_cases h1 : G₁ s = 0
  · simp [h1]
  · simp [h1, h.eq_zero s h1]

theorem faultSupp_zero : faultSupp (0 : Site P → Fault) = ∅ := by
  ext s
  simp [mem_faultSupp]

open Classical in
/-- A location without faults in its extended rectangle is good. -/
theorem notMem_badSet_of_clean {G : Site P → Fault} {y : L} (h : ∀ s, InExt y s → G s = 0) :
    y ∉ badSet hP β G := by
  intro hy
  have hS : (edWiring P hP).faultsIn (faultSupp G) y
      ((edWiring P hP).cutBy (fun x _ => IsBadRect β x) (faultSupp G) y) = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact mem_faultSupp.mp hs1 (h s (inExt_of_inExRec hP hs2))
  rcases (mem_badSet_iff hP β).mp hy with h3 | ⟨p, m, kept, Ψ, hΨ, hf⟩
  · rw [hS] at h3
    simp at h3
  · rw [hS] at hΨ
    have h0 : Ψ = 0 := funext fun s => by
      by_contra hne
      simpa using hΨ s hne
    rw [h0, extFailAt_zero] at hf
    exact Bool.noConfusion hf

theorem badSet_zero : badSet hP β (0 : Site P → Fault) = ∅ :=
  eq_empty_of_forall_notMem fun _ => notMem_badSet_of_clean hP β fun _ _ => rfl

/-- **Flags of separated faults**: a location whose extended rectangle has no fault of `G₂` is
flagged for `G₁ + G₂` exactly when it is for `G₁`. -/
theorem mem_badSet_add_iff {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂) {y : L}
    (hy : ∀ s, InExt y s → G₂ s = 0) : y ∈ badSet hP β (G₁ + G₂) ↔ y ∈ badSet hP β G₁ := by
  classical
  rw [badSet, badSet, faultSupp_add_of_sep h]
  refine (edWiring P hP).mem_badBy_union_iff _ (fun z a ha b hb hza => ?_) y fun b hb => ?_
  · rw [Bool.eq_false_iff]
    intro hzb
    exact h a b (mem_faultSupp.mp ha) (mem_faultSupp.mp hb) (near_of_inExt
      ((inExRec_false_iff hP z a).mp hza) ((inExRec_false_iff hP z b).mp hzb))
  · rw [Bool.eq_false_iff]
    intro hyb
    exact mem_faultSupp.mp hb (hy b ((inExRec_false_iff hP y b).mp hyb))

end Flags

/-! ### Locality of the checks and of the reduced faults -/

/-- A fault is determined by its components in the two pictures. -/
theorem picF_inj {a b : Fault} (h : ∀ p, picF p a = picF p b) : a = b :=
  Prod.ext (h .X) (h .Z)

theorem pIn_eq_false_of_clean {p : AGP.Pic} {G : Site P → Fault} {v : L}
    (h : ∀ k : EdLnk P, k.cons = v → ∀ e, G (DagExRec.Site.ec k e) = 0) (q : Q) :
    pIn p G v q = false := by
  unfold pIn
  split_ifs with hk
  · exact (congrArg (edPar p) (edF_eq_zero (h _ hk.choose_spec.1))).trans (edPar_zero p)
  · rfl

section Congr

variable (β : L → Bool)

theorem pOut_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L} (q : Q)
    (h1 : pIn p G v = pIn p G' v) (h2 : gadF p G v = gadF p G' v) :
    pOut β p G v q = pOut β p G' v q := by
  unfold pOut
  rw [h1, h2]

/-- The check of an error detection depends only on the faults of the extended rectangle of its
source. -/
theorem chkEd_congr {p : AGP.Pic} {G G' : Site P → Fault} {k : EdLnk P}
    (h : ∀ s, InExt k.val.1 s → G s = G' s) : chkEd β p G k = chkEd β p G' k := by
  unfold chkEd
  rw [pOut_congr β _ (pIn_congr fun k' hk' e => h _ (Or.inl hk'))
    (gadF_congr fun g => h _ rfl), edF_congr fun e => h _ (Or.inr rfl)]

/-- The check of a measurement depends only on the faults of its extended rectangle. -/
theorem chkMeas_congr {G G' : Site P → Fault} {x : L} (h : ∀ s, InExt x s → G s = G' s) :
    chkMeas β G x = chkMeas β G' x := by
  unfold chkMeas
  rw [pIn_congr fun k' hk' e => h _ (Or.inl hk'), gadF_congr fun g => h _ rfl]

theorem lamQ_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L} (q : Q)
    (h : gadF p G v = gadF p G' v) : lamQ β p G v q = lamQ β p G' v q := by
  unfold lamQ
  rw [h]

theorem outF_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L} {q : Q}
    (h : ∀ h' : edAt P (v, q) = true, edF p G ⟨(v, q), h'⟩ = edF p G' ⟨(v, q), h'⟩) :
    outF p G v q = outF p G' v q := by
  funext lam
  unfold outF
  split_ifs with h'
  · rw [h h']
  · rfl

theorem outQ_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L} {q : Q}
    (hg : gadF p G v = gadF p G' v)
    (he : ∀ h' : edAt P (v, q) = true, edF p G ⟨(v, q), h'⟩ = edF p G' ⟨(v, q), h'⟩) :
    outQ β p G v q = outQ β p G' v q := by
  unfold outQ
  rw [lamQ_congr β q hg, outF_congr he]

/-- The simulated fault of a location depends only on the faults of its extended rectangle. -/
theorem simFP_congr {p : AGP.Pic} {G G' : Site P → Fault} {x : L}
    (h : ∀ s, InExt x s → G s = G' s) : simFP β p G x = simFP β p G' x := by
  have hg : gadF p G x = gadF p G' x := gadF_congr fun g => h _ rfl
  have ho : ∀ q, outF p G x q = outF p G' x q := fun q =>
    outF_congr fun h' => edF_congr fun e => h _ (Or.inr rfl)
  unfold simFP
  simp only [hg, ho]

/-! ### Separated faults -/

theorem chkEd_zero (p : AGP.Pic) (k : EdLnk P) : chkEd β p 0 k = false := by
  unfold chkEd
  rw [pOut_eq_false_of_clean β (fun _ => rfl) (fun _ _ _ => rfl),
    edF_eq_zero (fun _ => rfl), edSig_zero]
  rfl

theorem chkMeas_zero (x : L) : chkMeas β (0 : Site P → Fault) x = false := by
  have h1 : ∀ p q, pIn p (0 : Site P → Fault) x q = false := fun _ =>
    pIn_eq_false_of_clean fun _ _ _ => rfl
  have h2 : ∀ p, gadF p (0 : Site P → Fault) x = 0 := fun _ => gadF_eq_zero fun _ => rfl
  unfold chkMeas
  split
  · rw [h1, h2, measMu_zero]
    rfl
  · rfl

theorem accF_zero : AccF P β 0 :=
  ⟨fun k => ⟨chkEd_zero β _ k, chkEd_zero β _ k⟩, chkMeas_zero β⟩

/-- **Separated faults are accepted separately.** -/
theorem accF_of_sep {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂) (hA : AccF P β (G₁ + G₂)) :
    AccF P β G₁ := by
  have key : ∀ y, (∀ s, InExt y s → G₁ s = (G₁ + G₂) s) ∨ ∀ s, InExt y s → G₁ s = 0 := by
    intro y
    by_cases h2 : ∀ s, InExt y s → G₂ s = 0
    · exact Or.inl fun s hs => by simp [h2 s hs]
    · push Not at h2
      obtain ⟨s₂, hs₂, hne⟩ := h2
      exact Or.inr fun s hs => h.clean hs₂ hne s hs
  refine ⟨fun k => ?_, fun j => ?_⟩
  · rcases key k.val.1 with hk | hk
    · rw [chkEd_congr β hk, chkEd_congr β hk]
      exact hA.1 k
    · rw [chkEd_congr β (G' := 0) hk, chkEd_congr β (G' := 0) hk]
      exact ⟨chkEd_zero β _ k, chkEd_zero β _ k⟩
  · rcases key j with hj | hj
    · rw [chkMeas_congr β hj]
      exact hA.2 j
    · rw [chkMeas_congr β (G' := 0) hj]
      exact chkMeas_zero β j

/-- The links entering a location that is not a preparation carry error detections. -/
theorem edAt_of_nextUse {v x : L} {q : Q} {op : CSSTower.Op Q}
    (hq : q ∈ BitTower.outs (skel P) v) (hz : BitTower.nextUse (skel P) v q = some x)
    (hop : P.lookup x = some op) (hpr : op.isPrep = false) : edAt P (v, q) = true := by
  simp [edAt, hq, hz, hop, hpr]

/-- The coboundary of a frame at `x` depends only on the frame of the links leaving `x` and of the
links with an error detection entering it. -/
theorem cob_congr (hP : (P.map Prod.fst).Nodup) {b : L → Bool} {φ φ' : L × Q → Bool} {x : L}
    (hx : ∀ q, φ (x, q) = φ' (x, q)) (hin : ∀ k : EdLnk P, k.cons = x → φ k.val = φ' k.val) :
    cob b P φ x = cob b P φ' x := by
  unfold cob
  cases hop : P.lookup x with
  | none => rfl
  | some op =>
    refine congrArg₂ (· + ·) ?_ (outFlip_congr fun q _ => hx q)
    cases hpr : op.isPrep
    · refine undo_congr _ fun q _ => inFlip_congr hP fun v hv hvz => ?_
      have hed := edAt_of_nextUse hv hvz hop hpr
      exact hin ⟨(v, q), hed⟩
        (Option.some_injective _ ((EdLnk.nextUse_eq ⟨(v, q), hed⟩).symm.trans hvz))
    · cases op with
      | prep q => rfl
      | _ => simp [Op.isPrep] at hpr

end Congr

section Local

variable [Fintype Q] [Fintype L] (hP : (P.map Prod.fst).Nodup) (β : L → Bool)

theorem tIn_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L}
    (hG : ∀ k : EdLnk P, k.cons = v → ∀ e, G (DagExRec.Site.ec k e) = G' (DagExRec.Site.ec k e))
    (hf : ∀ k : EdLnk P, k.cons = v → (∃ e, G (DagExRec.Site.ec k e) ≠ 0) →
      (k.val.1 ∈ badSet hP β G ↔ k.val.1 ∈ badSet hP β G')) :
    tIn hP β p G v = tIn hP β p G' v := by
  funext q
  by_cases hk : ∃ k : EdLnk P, k.cons = v ∧ k.val.2 = q
  · obtain ⟨k, rfl, rfl⟩ := hk
    rw [tIn_eq, tIn_eq, edF_congr (hG k rfl)]
    by_cases he : ∃ e, G (DagExRec.Site.ec k e) ≠ 0
    · simp only [hf k rfl he]
    · push Not at he
      rw [← edF_congr (hG k rfl), edF_eq_zero he, edTau_zero]
      split_ifs <;> rfl
  · simp [tIn, hk]

theorem propAt_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L}
    (h : tIn hP β p G v = tIn hP β p G' v) : propAt hP β p G v = propAt hP β p G' v := by
  unfold propAt
  rw [h]

theorem phi_congr {p : AGP.Pic} {G G' : Site P → Fault} {w : L × Q}
    (hw : w.1 ∈ badSet hP β G ↔ w.1 ∈ badSet hP β G')
    (hc : ∀ h : edAt P w = true, (EdLnk.cons (⟨w, h⟩ : EdLnk P) ∈ badSet hP β G ↔
      EdLnk.cons (⟨w, h⟩ : EdLnk P) ∈ badSet hP β G') ∧ edF p G ⟨w, h⟩ = edF p G' ⟨w, h⟩)
    (hr : resQ hP β p G w.1 w.2 = resQ hP β p G' w.1 w.2) :
    phi hP β p G w = phi hP β p G' w := by
  unfold phi
  by_cases hed : edAt P w = true
  · simp only [hw, hed, ↓reduceDIte, (hc hed).1, (hc hed).2, hr]
  · simp only [hw, hed, Bool.false_eq_true, ↓reduceDIte, hr]

/-- Without faults nothing is reduced. -/
theorem redF_zero (hH : SimHyp P) : redF hP β 0 = 0 := by
  funext x
  refine redF_eq_zero_of_notMem_badSet hP β hH (accF_zero β) ?_
  rw [badSet_zero hP β]
  exact notMem_empty x

/-- **The frame of a link with a clean error detection vanishes** for an accepted fault: from a
good location it is the effect of that error detection or the residual effect, which vanishes
(`PostSelC4.Compile.resQ_eq_zero_of_clean`). -/
theorem phi_eq_zero_of_clean (hH : SimHyp P) {Φ : Site P → Fault} (hA : AccF P β Φ)
    (p : AGP.Pic) {w : L × Q} (hed : edAt P w = true)
    (hcl : ∀ e, Φ (DagExRec.Site.ec (⟨w, hed⟩ : EdLnk P) e) = 0) : phi hP β p Φ w = 0 := by
  obtain ⟨y, q⟩ := w
  unfold phi
  by_cases hy : y ∈ badSet hP β Φ
  · simp [hy]
  · simp only [hy, ↓reduceIte, hed, ↓reduceDIte]
    split_ifs
    · exact resQ_eq_zero_of_clean hP β hH hA hy hed hcl p
    · rw [edF_eq_zero hcl, edTau_zero]
      rfl

/-- **The frames of separated faults**: the frame of a link leaving a location whose extended
rectangle has no fault of `G₂` is the same for `G₁ + G₂` as for `G₁`. -/
theorem phi_add_of_clean (hH : SimHyp P) {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂)
    (hA : AccF P β (G₁ + G₂)) (hA1 : AccF P β G₁) (p : AGP.Pic) {y : L}
    (hy : ∀ s, InExt y s → G₂ s = 0) (q : Q) :
    phi hP β p (G₁ + G₂) (y, q) = phi hP β p G₁ (y, q) := by
  have hext : ∀ s, InExt y s → (G₁ + G₂) s = G₁ s := fun s hs => by simp [hy s hs]
  have htin : tIn hP β p (G₁ + G₂) y = tIn hP β p G₁ y := tIn_congr hP β
    (fun k hk e => hext _ (Or.inl hk)) fun k hk ⟨e, he⟩ => by
      have h1 : G₁ (DagExRec.Site.ec k e) ≠ 0 := by
        simpa [hy (DagExRec.Site.ec k e) (Or.inl hk)] using he
      exact mem_badSet_add_iff hP β h fun s hs =>
        h.symm.clean (x := k.val.1) (s₂ := DagExRec.Site.ec k e) (Or.inr rfl) h1 s hs
  have hres : resQ hP β p (G₁ + G₂) y q = resQ hP β p G₁ y q := by
    unfold resQ
    rw [outQ_congr β (gadF_congr fun g => hext _ rfl) fun h' => edF_congr fun e =>
      hext _ (Or.inr rfl), propAt_congr hP β htin]
  have hflag := mem_badSet_add_iff hP β h hy
  by_cases hed : edAt P (y, q) = true
  · by_cases hz : ∀ s, InExt (EdLnk.cons (⟨(y, q), hed⟩ : EdLnk P)) s → G₂ s = 0
    · exact phi_congr hP β hflag (fun _ => ⟨mem_badSet_add_iff hP β h hz,
        edF_congr fun e => hext _ (Or.inr rfl)⟩) hres
    · push Not at hz
      obtain ⟨s₂, hs₂, hne⟩ := hz
      have hcl1 : ∀ e, G₁ (DagExRec.Site.ec (⟨(y, q), hed⟩ : EdLnk P) e) = 0 :=
        fun e => h.clean hs₂ hne _ (Or.inl rfl)
      rw [phi_eq_zero_of_clean hP β hH hA p hed fun e => by
          simp [hcl1 e, hy (DagExRec.Site.ec (⟨(y, q), hed⟩ : EdLnk P) e) (Or.inr rfl)],
        phi_eq_zero_of_clean hP β hH hA1 p hed hcl1]
  · exact phi_congr hP β hflag (fun h' => absurd h' hed) hres

/-- Where the extended rectangle of `x` has no fault of `G₂`, the reduced fault of `G₁ + G₂` at `x`
is that of `G₁`, and that of `G₂` vanishes. -/
theorem redF_add_of_clean (hH : SimHyp P) {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂)
    (hA : AccF P β (G₁ + G₂)) (hA1 : AccF P β G₁) (hA2 : AccF P β G₂) {x : L}
    (hx : ∀ s, InExt x s → G₂ s = 0) :
    redF hP β (G₁ + G₂) x = redF hP β G₁ x ∧ redF hP β G₂ x = 0 := by
  refine ⟨picF_inj fun p => ?_, redF_eq_zero_of_notMem_badSet hP β hH hA2
    (notMem_badSet_of_clean hP β hx)⟩
  rw [picF_redF, picF_redF]
  refine congrArg₂ (· + ·) (simFP_congr β fun s hs => by simp [hx s hs])
    (cob_congr hP (fun q => phi_add_of_clean hP β hH h hA hA1 p hx q) fun k hk => ?_)
  by_cases hv : ∀ s, InExt k.val.1 s → G₂ s = 0
  · exact phi_add_of_clean hP β hH h hA hA1 p hv k.val.2
  · push Not at hv
    obtain ⟨s₂, hs₂, hne⟩ := hv
    have hcl1 : ∀ e, G₁ (DagExRec.Site.ec k e) = 0 := fun e => h.clean hs₂ hne _ (Or.inr rfl)
    rw [phi_eq_zero_of_clean hP β hH hA p k.property fun e => by
        simp [hcl1 e, hx (DagExRec.Site.ec k e) (Or.inl hk)],
      phi_eq_zero_of_clean hP β hH hA1 p k.property hcl1]

/-- **Separated faults are accepted and reduced separately.** -/
theorem accF_redF_add_of_sep (hH : SimHyp P) {G₁ G₂ : Site P → Fault} (h : Sep G₁ G₂)
    (hA : AccF P β (G₁ + G₂)) :
    AccF P β G₁ ∧ redF hP β (G₁ + G₂) = redF hP β G₁ + redF hP β G₂ := by
  have hA' : AccF P β (G₂ + G₁) := by
    rw [add_comm G₂ G₁]
    exact hA
  have hA1 := accF_of_sep β h hA
  have hA2 := accF_of_sep β h.symm hA'
  refine ⟨hA1, funext fun x => ?_⟩
  rw [Pi.add_apply]
  by_cases hx : ∀ s, InExt x s → G₂ s = 0
  · obtain ⟨e1, e2⟩ := redF_add_of_clean hP β hH h hA hA1 hA2 hx
    rw [e1, e2, add_zero]
  · push Not at hx
    obtain ⟨s₂, hs₂, hne⟩ := hx
    obtain ⟨e1, e2⟩ := redF_add_of_clean hP β hH h.symm hA' hA2 hA1 fun s hs =>
      h.clean hs₂ hne s hs
    rw [add_comm G₁, e1, e2, zero_add]

end Local

end PostSelC4.Compile
