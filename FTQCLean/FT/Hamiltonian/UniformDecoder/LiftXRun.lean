/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.LiftXGad
import FTQCLean.FT.Hamiltonian.UniformDecoder.Prepared

/-!
# Lemma 15.7: the exact frame of the simulation along the program

The lift of an operator of `C` to the blocks of `FT(C)` (`QHam.liftWords`) has the word `λ`
times the bits of the operator on the data blocks and the leftover words of the flips of the
measurements on their measured ancillas. By induction on the program, the blocks of the
locations pass the lift of the initial operator to the lift of the exact frame of `C` at the
end, and the exact frame of the simulation of `E` fixes its ideal run.

## Main statements

* `QHam.xpas_block`: the block of one location passes the lift.
* `QHam.xpas_ftProg`: the lift along the program of `FT(C)`.
* `QHam.exists_simFrame`: the lift of an exact frame of `E` to the simulation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The lift of an operator of `C` to the blocks of `FT(C)` -/

section Lift

variable {Q L Lk : Type} [DecidableEq Q] [DecidableEq L] [DecidableEq Lk]

/-- **The lift of the words of an operator**: the word `w q λ` on the data block of `q`, the
word `u l λ` on the first ancilla copy of the gadget of `l` (the measured ancilla), and nothing
elsewhere. -/
def liftWords (w : Q → Bool) (u : L → Bool) : BN Q L Lk → W7
  | Sum.inl q => lamB (w q)
  | Sum.inr (Sum.inl (l, k)) => if k = 0 then lamB (u l) else 0
  | Sum.inr (Sum.inr _) => 0

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Lk] in
@[simp]
theorem liftWords_inl (w : Q → Bool) (u : L → Bool) (q : Q) :
    liftWords (Lk := Lk) w u (Sum.inl q) = lamB (w q) :=
  rfl

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Lk] in
theorem liftWords_gb (w : Q → Bool) (u : L → Bool) (l : L) (c : Fin 3) :
    liftWords (Lk := Lk) w u (gb l c) = if c = 0 then lamB (u l) else 0 :=
  rfl

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Lk] in
/-- The lift vanishes on the ancillas of a gadget without a leftover word. -/
theorem liftWords_gb_eq_zero (w : Q → Bool) {u : L → Bool} {l : L} (hu : u l = false) (c : Fin 3) :
    liftWords (Lk := Lk) w u (gb l c) = 0 := by
  rw [liftWords_gb, hu]
  split_ifs <;> rfl

/-- The lift of a word updated on a qubit. -/
theorem liftWords_update_q (w : Q → Bool) (u : L → Bool) (q : Q) (v : Bool) :
    liftWords (Lk := Lk) (Function.update w q v) u =
      Function.update (liftWords w u) (Sum.inl q) (lamB v) := by
  funext b
  rcases b with q' | (⟨l, k⟩ | a)
  · by_cases hq : q' = q
    · subst hq
      simp [liftWords]
    · simp [liftWords, Function.update_of_ne hq]
  · rfl
  · rfl

/-- The lift of a leftover word updated on a location. -/
theorem liftWords_update_l (w : Q → Bool) (u : L → Bool) (l : L) (v : Bool) :
    liftWords (Lk := Lk) w (Function.update u l v) =
      Function.update (liftWords w u) (gb l 0) (lamB v) := by
  funext b
  rcases b with q' | (⟨l', k⟩ | a)
  · rfl
  · by_cases hb : (Sum.inr (Sum.inl (l', k)) : BN Q L Lk) = gb l 0
    · simp only [gb, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp [liftWords, gb]
    · rw [Function.update_of_ne hb]
      by_cases hl : l' = l
      · subst hl
        have hk : k ≠ 0 := fun e => hb (by rw [e]; rfl)
        simp [liftWords, hk]
      · simp [liftWords, Function.update_of_ne hl]
  · rfl

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Lk] in
/-- The lift has words of the Hamming code on the data blocks. -/
theorem syn_liftWords_inl (w : Q → Bool) (u : L → Bool) (q : Q) :
    syn (liftWords (Lk := Lk) w u (Sum.inl q)) = 0 :=
  syn_lamB _

end Lift

section FTBlock

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool) {F A K : Site P → Bool}

omit [Fintype Q] [Fintype L] in
/-- The locations of the EC gadgets of a location are locations of EC gadgets. -/
theorem exists_es_of_mem_ecsOf {l : L} {qs : List Q} {y : Site P × Op (FQ P)}
    (hy : y ∈ ecsOf P l qs) : ∃ k h g, y.1 = es P k h g := by
  simp only [ecsOf, List.mem_flatMap] at hy
  obtain ⟨q, -, hq⟩ := hy
  split_ifs at hq with hl
  · have hm := List.mem_map_of_mem (f := Prod.fst) hq
    rw [ecProg_fst, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨g, -, e⟩ | ⟨g, -, e⟩
    · exact ⟨_, false, g, e.symm⟩
    · exact ⟨_, true, g, e.symm⟩
  · simp at hq

/-- **The EC gadgets pass the lift of an operator**, with no flip and no sign on their cells. -/
theorem xpas_ecsOf_liftWords (hEC : ∀ k h g, F (es P k h g) = false ∧ A (es P k h g) = false)
    (l : L) (qs : List Q) (xb zb : Q → Bool) (ux uz : L → Bool) (φ : ZMod 4) :
    XPas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) F A K (ecsOf P l qs)
      (bw (liftWords xb ux) (liftWords zb uz) φ) (bw (liftWords xb ux) (liftWords zb uz) φ) := by
  refine (pas_ecsOf' β₀ had₀ ph₀ dg₀ l _ _ φ
    (fun q => ⟨syn_liftWords_inl _ _ q, syn_liftWords_inl _ _ q⟩)
    (fun k h c => ⟨rfl, rfl⟩) qs).toXPas fun y hy => ?_
  obtain ⟨k, h, g, e⟩ := exists_es_of_mem_ecsOf hy
  rw [e]
  exact hEC k h g

omit [Fintype Q] [Fintype L] in
/-- The cells of a gadget with no flip and no sign. -/
theorem gad_clean (l : L) (op : Op Q) (hop : ∀ w g, gadCell op w g = false) (w₁ w₂ : W7)
    (hF : ∀ g, F (gs P l g) = gadCell op w₁ g) (hA : ∀ g, A (gs P l g) = gadCell op w₂ g) :
    ∀ y ∈ gProg (gs P l) (gadOp (Lk := Lnk P) l op), F y.1 = false ∧ A y.1 = false := by
  intro y hy
  rw [gProg] at hy
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  exact ⟨(hF g).trans (hop _ _), (hA g).trans (hop _ _)⟩

end FTBlock

section FTBlockStep

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool) {F A K : Site P → Bool}

/-- **The block of a location passes the lift of the operator of `C`** to the lift of the operator
after the location: the gadget turns `X^(x λ) Z^(z λ)` on the data blocks into the lift of the
exact step of `C`, flipping and reading the cells of its gadget by the words `λ` of the flip, the
sign bit and the constant of the step, and leaving on the measured ancilla of a measurement the
word of its flip; the EC gadgets pass the lift. -/
theorem xpas_block (hnd : (P.map Prod.fst).Nodup) (y : L × Op Q) (hy : y ∈ P)
    (xb zb : Q → Bool) (φ : ZMod 4) (ux uz : L → Bool) (g : Bool) (hux : ux y.1 = false)
    (huz : uz y.1 = false) (Fy Ay Ky : Bool)
    (hst : (xStep (β₀ y.1) (had₀ y.1) (ph₀ y.1) (dg₀ y.1) g y.2 (bp xb zb φ)).2 = (Fy, Ay, Ky))
    (hF : ∀ g', F (gs P y.1 g') = gadCell y.2 (lamB Fy) g')
    (hA : ∀ g', A (gs P y.1 g') = gadCell y.2 (lamB Ay) g')
    (hK : ∀ g', A (gs P y.1 g') = true → K (gs P y.1 g') = Ky)
    (hEC : ∀ k h g', F (es P k h g') = false ∧ A (es P k h g') = false) :
    ∃ xb' zb' φ', (xStep (β₀ y.1) (had₀ y.1) (ph₀ y.1) (dg₀ y.1) g y.2 (bp xb zb φ)).1 =
        bp xb' zb' φ' ∧
      XPas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) F A K
        (blockProg P y) (bw (liftWords xb ux) (liftWords zb uz) φ)
        (bw (liftWords xb' (Function.update ux y.1 (isMeas y.2 && !β₀ y.1 && Fy)))
          (liftWords zb' (Function.update uz y.1 (isMeas y.2 && β₀ y.1 && Fy))) φ') := by
  obtain ⟨l, op⟩ := y
  dsimp only at hux huz hst hF hA hK ⊢
  have hg0 : ∀ c, liftWords xb ux (gb (Lk := Lnk P) l c) = 0 ∧
      liftWords zb uz (gb (Lk := Lnk P) l c) = 0 :=
    fun c => ⟨liftWords_gb_eq_zero _ hux c, liftWords_gb_eq_zero _ huz c⟩
  have hx0 : liftWords (Lk := Lnk P) xb ux (gb l 0) 0 = false := congrFun (hg0 0).1 0
  have hz0 : liftWords (Lk := Lnk P) zb uz (gb l 0) 0 = false := congrFun (hg0 0).2 0
  have hEc := xpas_ecsOf_liftWords β₀ had₀ ph₀ dg₀ (K := K) hEC l op.supp
  have eux : Function.update ux l false = ux := Function.update_eq_self_iff.mpr hux.symm
  have euz : Function.update uz l false = uz := Function.update_eq_self_iff.mpr huz.symm
  change ∃ xb' zb' φ', _ ∧ XPas _ _ _ _ F A K (gProg (gs P l) (gadOp l op) ++ ecsOf P l op.supp)
    _ _
  cases op with
  | prep q =>
    rw [xStep_prep_bp_gen] at hst ⊢
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    refine ⟨_, _, _, rfl, ?_⟩
    have h1 := xpas_gad_prep β₀ had₀ ph₀ dg₀ (F := F) (A := A) (K := K) l q (liftWords xb ux)
      (liftWords zb uz) φ (xb q) (zb q) g rfl rfl hg0 hF hA hK
    simp only [isMeas, Bool.false_and, eux, euz]
    rw [← liftWords_update_q, ← liftWords_update_q] at h1
    exact h1.append (hEc _ _ _ _ φ)
  | meas q =>
    rw [xStep_meas_bp_gen] at hst ⊢
    cases hb : β₀ l
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hst ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hst
      refine ⟨_, _, _, rfl, ?_⟩
      have h1 := xpas_gad_measZ β₀ had₀ ph₀ dg₀ (F := F) (A := A) (K := K) l q hb (liftWords xb ux)
        (liftWords zb uz) φ (xb q) (zb q) g rfl rfl hg0 hF hA hK
      simp only [isMeas, Bool.true_and, Bool.not_false, Bool.and_false, Bool.false_and, euz]
      rw [← liftWords_update_l, ← liftWords_update_q] at h1
      exact h1.append (hEc _ _ _ _ φ)
    · simp only [hb, ↓reduceIte, Prod.mk.injEq] at hst ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hst
      refine ⟨_, _, _, rfl, ?_⟩
      have h1 := xpas_gad_measX β₀ had₀ ph₀ dg₀ (F := F) (A := A) (K := K) l q hb (liftWords xb ux)
        (liftWords zb uz) φ (xb q) (zb q) g rfl rfl hg0 hF hA hK
      simp only [isMeas, Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_true, eux]
      rw [← liftWords_update_q, ← liftWords_update_l] at h1
      exact h1.append (hEc _ _ _ _ _)
  | cnot a c hac =>
    rw [xStep_cnot_bp] at hst ⊢
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    simp only [isMeas, Bool.false_and, eux, euz]
    have hcl := gad_clean (F := F) (A := A) l (.cnot a c hac) (fun _ _ => rfl) _ _ hF hA
    cases hb : β₀ l
    · refine ⟨_, _, _, rfl, ?_⟩
      have h1 := pas_gad_cnot' β₀ had₀ ph₀ dg₀ l a c hac a c (by rw [hb]; rfl) (liftWords xb ux)
        (liftWords zb uz) φ hx0 hz0
      simp only [liftWords_inl, ← lamB_add, ← liftWords_update_q] at h1
      exact (h1.toXPas hcl).append (hEc _ _ _ _ φ)
    · refine ⟨_, _, _, rfl, ?_⟩
      have h1 := pas_gad_cnot' β₀ had₀ ph₀ dg₀ l a c hac c a (by rw [hb]; rfl) (liftWords xb ux)
        (liftWords zb uz) φ hx0 hz0
      simp only [liftWords_inl, ← lamB_add, ← liftWords_update_q] at h1
      exact (h1.toXPas hcl).append (hEc _ _ _ _ φ)
  | wait q =>
    rw [xStep_wait_bp] at hst ⊢
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    simp only [isMeas, Bool.false_and, eux, euz]
    have hcl := gad_clean (F := F) (A := A) l (.wait q) (fun _ _ => rfl) _ _ hF hA
    have hph : isHAt P ph₀ l = ph₀ l := by rw [isHAt_of_mem hnd ph₀ hy]; simp [opWait]
    have hhd : isHAt P had₀ l = had₀ l := by rw [isHAt_of_mem hnd had₀ hy]; simp [opWait]
    cases hp : ph₀ l
    · cases hh : had₀ l
      · refine ⟨_, _, _, rfl, ?_⟩
        exact ((pas_gad_wait_id' β₀ had₀ ph₀ dg₀ l q (hph.trans hp) (hhd.trans hh) _ _ φ hx0
          hz0).toXPas hcl).append (hEc _ _ _ _ φ)
      · refine ⟨_, _, _, rfl, ?_⟩
        have h1 := pas_gad_wait_had' β₀ had₀ ph₀ dg₀ l q (hph.trans hp) (hhd.trans hh)
          (liftWords xb ux) (liftWords zb uz) φ (xb q) (zb q) rfl rfl hx0 hz0
        simp only [liftWords_inl, ← liftWords_update_q] at h1
        exact (h1.toXPas hcl).append (hEc _ _ _ _ _)
    · refine ⟨_, _, _, rfl, ?_⟩
      have h1 := pas_gad_wait_ph' β₀ had₀ ph₀ dg₀ l q (hph.trans hp) (liftWords xb ux)
        (liftWords zb uz) φ (xb q) rfl hx0 hz0
      simp only [liftWords_inl, ← lamB_add, ← liftWords_update_q] at h1
      exact (h1.toXPas hcl).append (hEc _ _ _ _ _)

end FTBlockStep

section FTRun

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool) {F A K : Site P → Bool}

omit [Fintype L] in
/-- The exact frame along a program does not change the cells of the other locations. -/
theorem xRun_of_notMem (β h p d g : L → Bool) (l : L) :
    ∀ (P' : List (L × Op Q)) (W : XFr L Q), l ∉ P'.map Prod.fst →
      (xRun β h p d g P' W).c l = W.c l ∧ (xRun β h p d g P' W).a l = W.a l ∧
        (xRun β h p d g P' W).k l = W.k l
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | y :: P', W, hl => by
    rw [List.map_cons, List.mem_cons, not_or] at hl
    obtain ⟨h1, h2, h3⟩ := xRun_of_notMem β h p d g l P' _ hl.2
    exact ⟨h1.trans (Function.update_of_ne hl.1 _ _), h2.trans (Function.update_of_ne hl.1 _ _),
      h3.trans (Function.update_of_ne hl.1 _ _)⟩

/-- **The lift along the program of `FT(C)`**: the blocks of the locations of `C` pass the lift
of the initial operator `Z^(z₀ λ)` to the lift of the exact frame of `C` at the end, with the
leftover words of the flips of the measurements on their measured ancillas, when the cells of
every gadget are flipped and read by the words `λ` of the flip, the sign bit and the constant of
its location in the exact frame of `C`, and the cells of the EC gadgets are neither flipped nor
read. -/
theorem xpas_ftProg (hnd : (P.map Prod.fst).Nodup) (g : L → Bool) (z₀ : Q → Bool)
    (mz mx : L → Bool) (hmz : ∀ y ∈ P, mz y.1 = (isMeas y.2 && !β₀ y.1))
    (hmx : ∀ y ∈ P, mx y.1 = (isMeas y.2 && β₀ y.1)) (W : XFr L Q)
    (hW : W = xRun β₀ had₀ ph₀ dg₀ g P ⟨0, 0, 0, bp 0 z₀ 0⟩)
    (hF : ∀ y ∈ P, ∀ g', F (gs P y.1 g') = gadCell y.2 (lamB (W.c y.1)) g')
    (hA : ∀ y ∈ P, ∀ g', A (gs P y.1 g') = gadCell y.2 (lamB (W.a y.1)) g')
    (hK : ∀ y ∈ P, ∀ g', A (gs P y.1 g') = true → K (gs P y.1 g') = W.k y.1)
    (hEC : ∀ k h g', F (es P k h g') = false ∧ A (es P k h g') = false) :
    ∃ xb zb φ, W.π = bp xb zb φ ∧
      XPas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) F A K
        (P.flatMap (blockProg P)) (bw (liftWords 0 0) (liftWords z₀ 0) 0)
        (bw (liftWords xb fun l => mz l && W.c l) (liftWords zb fun l => mx l && W.c l) φ) := by
  set V₀ : XFr L Q := ⟨0, 0, 0, bp 0 z₀ 0⟩
  suffices key : ∀ P₁ P₂, P = P₁ ++ P₂ → ∃ xb zb φ,
      (xRun β₀ had₀ ph₀ dg₀ g P₁ V₀).π = bp xb zb φ ∧
      XPas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) F A K
        (P₁.flatMap (blockProg P)) (bw (liftWords 0 0) (liftWords z₀ 0) 0)
        (bw (liftWords xb fun l => mz l && (xRun β₀ had₀ ph₀ dg₀ g P₁ V₀).c l)
          (liftWords zb fun l => mx l && (xRun β₀ had₀ ph₀ dg₀ g P₁ V₀).c l) φ) by
    rw [hW]
    exact key P [] (List.append_nil P).symm
  intro P₁
  induction P₁ using List.reverseRecOn with
  | nil =>
    intro P₂ _
    refine ⟨0, z₀, 0, rfl, ?_⟩
    have e : ∀ m : L → Bool, (fun l => m l && (xRun β₀ had₀ ph₀ dg₀ g [] V₀).c l) = 0 :=
      fun m => funext fun l => Bool.and_false _
    rw [e, e]
    exact XPas.nil _
  | append_singleton P₁ y ih =>
    intro P₂ hP
    have hP' : P = P₁ ++ y :: P₂ := by rw [hP, List.append_assoc, List.singleton_append]
    obtain ⟨xb, zb, φ, hπ, hX⟩ := ih (y :: P₂) hP'
    have hnd' := hnd
    rw [hP', List.map_append, List.map_cons, List.nodup_append] at hnd'
    have hy1 : y.1 ∉ P₁.map Prod.fst := fun h => hnd'.2.2 _ h _ List.mem_cons_self rfl
    have hy2 : y.1 ∉ P₂.map Prod.fst := (List.nodup_cons.mp hnd'.2.1).1
    have hy : y ∈ P := by rw [hP']; exact List.mem_append_right _ List.mem_cons_self
    set V := xRun β₀ had₀ ph₀ dg₀ g P₁ V₀ with hV
    have hVc : V.c y.1 = false := (xRun_of_notMem β₀ had₀ ph₀ dg₀ g y.1 P₁ V₀ hy1).1
    set st := xStep (β₀ y.1) (had₀ y.1) (ph₀ y.1) (dg₀ y.1) (g y.1) y.2 (bp xb zb φ) with hst
    have hWy : W.c y.1 = st.2.1 ∧ W.a y.1 = st.2.2.1 ∧ W.k y.1 = st.2.2.2 := by
      rw [hW, hP', xRun_append, xRun]
      obtain ⟨h1, h2, h3⟩ := xRun_of_notMem β₀ had₀ ph₀ dg₀ g y.1 P₂ _ hy2
      rw [h1, h2, h3]
      dsimp only
      rw [Function.update_self, Function.update_self, Function.update_self, ← hV, hπ]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨xb', zb', φ', hπ', hB⟩ := xpas_block β₀ had₀ ph₀ dg₀ (F := F) (A := A) (K := K) hnd y
      hy xb zb φ (fun l => mz l && V.c l) (fun l => mx l && V.c l) (g y.1)
      (by simp [hVc]) (by simp [hVc]) st.2.1 st.2.2.1 st.2.2.2 rfl
      (fun g' => hWy.1 ▸ hF y hy g') (fun g' => hWy.2.1 ▸ hA y hy g')
      (fun g' h => hWy.2.2 ▸ hK y hy g' h) hEC
    have hc : (xRun β₀ had₀ ph₀ dg₀ g (P₁ ++ [y]) V₀).c = Function.update V.c y.1 st.2.1 := by
      rw [xRun_append, xRun, xRun, ← hV, hπ]
    refine ⟨xb', zb', φ', ?_, ?_⟩
    · rw [xRun_append, xRun, xRun, ← hV, hπ]
      exact hπ'
    · rw [List.flatMap_append, List.flatMap_singleton]
      refine hX.append ?_
      convert hB using 4
      · rename_i l
        rw [hc]
        by_cases hl : l = y.1
        · subst hl
          rw [Function.update_self, Function.update_self, hmz y hy]
        · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      · rename_i l
        rw [hc]
        by_cases hl : l = y.1
        · subst hl
          rw [Function.update_self, Function.update_self, hmx y hy]
        · rw [Function.update_of_ne hl, Function.update_of_ne hl]

end FTRun

/-! ### The exact frame of the simulation -/

section SimFrame

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The cells of the gadgets read by a word for every location**: on the gadget of `l` the
cells `QHam.gadCell` of the operation `o l` and the word `w l`, and no cell of the EC
gadgets. -/
def gadFn (o : L → Op Q) (w : L → W7) : Site P → Bool :=
  Sum.elim (fun _ => false) fun s => gadCell (o s.1) (w s.1) s.2

/-- The constants of the cells of the gadgets: the constant `k l` on the gadget of `l`, none on
the EC gadgets. -/
def gadK (k : L → Bool) : Site P → Bool :=
  Sum.elim (fun _ => false) fun s => k s.1

/-- Every cell of the gadget of a location of the program is a location of `FT(C)`. -/
theorem gs_mem_ftProg {y : L × Op Q} (hy : y ∈ P) (g : HLoc) :
    gs P y.1 g ∈ (P.flatMap (blockProg P)).map Prod.fst := by
  refine List.mem_map.mpr ⟨(gs P y.1 g, gadOp y.1 y.2 g), List.mem_flatMap.mpr ⟨y, hy, ?_⟩, rfl⟩
  exact List.mem_append_left _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)

end SimFrame

/-- **The lift of an exact frame of `E` to the simulation without waits**: an exact frame of
the simulation fixes its ideal run, with the cells of every gadget flipped and read by the
words `λ` of the flip and of the sign bit of its location in the exact frame `xfr E g z₀` of
`E`, with the constant of that location, and with the lift of its operator and the leftover
words of the flips of the measurements on their measured ancillas. -/
theorem exists_simFrame (E : STower.Circuit Out) (hW : PrepFirstS ∅ E.prog) (g : E.L → Bool)
    (z₀ : E.Q → F2) :
    ∃ (U : PFrame (sft E.fixC).L (sft E.fixC).Q) (xb zb : E.Q → Bool) (φ : ZMod 4),
      U.act (runC (sft E.fixC).prog (idealM (sft E.fixC))) =
        runC (sft E.fixC).prog (idealM (sft E.fixC)) ∧
      (xfr E g z₀).π = bp xb zb φ ∧
      U.flip = gadFn (opOf E.fixC) (fun l => lamB ((xfr E g z₀).c l)) ∧
      (∀ s b, U.cph s b = F2.sign ℂ (F2.ofBool (gadFn (opOf E.fixC) (fun l => lamB ((xfr E g z₀).a
        l)) s &&
        (b + gadK (xfr E g z₀).k s)))) ∧
      U.pauli = bw (liftWords xb fun l => isMeas (opOf E.fixC l) && !E.basis l && (xfr E g z₀).c l)
        (liftWords zb fun l => isMeas (opOf E.fixC l) && E.basis l && (xfr E g z₀).c l) φ := by
  set C := E.fixC with hC
  set P := C.prog with hP
  have hPE : P = E.prog := fixC_prog_of_prepFirstS E hW
  set W := xfr E g z₀ with hWdef
  set F : Site P → Bool := gadFn (opOf C) fun l => lamB (W.c l) with hF
  set A : Site P → Bool := gadFn (opOf C) fun l => lamB (W.a l) with hA
  set K : Site P → Bool := gadK W.k with hK
  set zb₀ : E.Q → Bool := fun q => F2.toBool (z₀ q) with hzb₀
  have hπ₀ : bp 0 zb₀ 0 = ⟨0, z₀, 0⟩ := by
    ext r
    · rfl
    · exact F2.ofBool_decide (z₀ r)
    · rfl
  have hWr : W = xRun C.basis C.had C.ph C.dg g P ⟨0, 0, 0, bp 0 zb₀ 0⟩ := by
    have e : ∀ P' : List (E.L × Op E.Q), P' = E.prog →
        xRun E.basis E.had E.ph E.dg g P' ⟨0, 0, 0, bp 0 zb₀ 0⟩ = W := by
      rintro P' rfl
      rw [hπ₀]
      rfl
    exact (e P hPE).symm
  obtain ⟨xb, zb, φ, hπ, hX⟩ := xpas_ftProg C.basis C.had C.ph C.dg (F := F) (A := A) (K := K)
    C.nodup g zb₀ (fun l => isMeas (opOf C l) && !C.basis l)
    (fun l => isMeas (opOf C l) && C.basis l) (fun y hy => by rw [opOf_eq' C hy])
    (fun y hy => by rw [opOf_eq' C hy]) W hWr
    (fun y hy g' => by
      change gadCell (opOf C y.1) _ g' = _
      rw [opOf_eq' C hy])
    (fun y hy g' => by
      change gadCell (opOf C y.1) _ g' = _
      rw [opOf_eq' C hy])
    (fun y _ g' _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)
  obtain ⟨g', hg'⟩ := hX.exists_xRun (sft C).nodup
  set π₀ : Pauli (FQ P) := bw (liftWords 0 0) (liftWords zb₀ 0) 0 with hπ₀def
  obtain ⟨h1, h2, h3, h4, -⟩ := hg' ⟨0, 0, 0, π₀⟩ rfl
  have e : (⟨0, π₀.z, 0⟩ : Pauli (FQ P)) = π₀ := by
    ext r
    · change (0 : F2) = F2.ofBool (liftWords 0 0 r.1 r.2)
      rcases r with ⟨q | (⟨l, k⟩ | a), i⟩
      · rfl
      · change (0 : F2) = F2.ofBool ((if k = 0 then lamB false else 0) i)
        split_ifs <;> rfl
      · rfl
    · rfl
    · rfl
  have hW' : xfr (sft C) g' π₀.z = xRun (ftBasis P C.basis false) (ftHad P C.had)
      (ftHad P C.ph) (ftDg P C.dg) g' (P.flatMap (blockProg P)) ⟨0, 0, 0, π₀⟩ := by
    change xRun (ftBasis P C.basis false) (ftHad P C.had) (ftHad P C.ph) (ftDg P C.dg) g'
      (P.flatMap (blockProg P)) ⟨0, 0, 0, ⟨0, π₀.z, 0⟩⟩ = _
    rw [e]
  have hlab : ∀ s : Site P, s ∉ (P.flatMap (blockProg P)).map Prod.fst →
      F s = false ∧ A s = false := by
    rintro (s | ⟨l, g''⟩) hs
    · exact ⟨rfl, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (C.complete l)
      exact absurd (gs_mem_ftProg hy g'') hs
  have hc : ∀ s, (xfr (sft C) g' π₀.z).c s = F s := fun s => by
    refine (congrFun (congrArg XFr.c hW') s).trans ((h2 s).trans ?_)
    split_ifs with hs
    · rfl
    · exact (hlab s hs).1.symm
  have ha : ∀ s, (xfr (sft C) g' π₀.z).a s = A s := fun s => by
    refine (congrFun (congrArg XFr.a hW') s).trans ((h3 s).trans ?_)
    split_ifs with hs
    · rfl
    · exact (hlab s hs).2.symm
  have hk : ∀ s, A s = true → (xfr (sft C) g' π₀.z).k s = K s := fun s hAs => by
    refine (congrFun (congrArg XFr.k hW') s).trans (h4 s ?_ hAs)
    by_contra hs
    rw [(hlab s hs).2] at hAs
    exact Bool.false_ne_true hAs
  refine ⟨(xfr (sft C) g' π₀.z).toP, xb, zb, φ, ?_, hπ, funext hc, fun s b => ?_,
    (congrArg XFr.π hW').trans h1⟩
  · exact (stab_xfr (sft C) g' π₀.z).act_runC (Finset.empty_subset ∅) (idealM_mem_frames _ ∅)
  · change F2.sign ℂ (F2.ofBool ((xfr (sft C) g' π₀.z).a s && (b + (xfr (sft C) g' π₀.z).k s))) =
      F2.sign ℂ (F2.ofBool (A s && (b + K s)))
    rw [ha]
    cases hAs : A s
    · rfl
    · rw [hk s hAs]

end QHam
