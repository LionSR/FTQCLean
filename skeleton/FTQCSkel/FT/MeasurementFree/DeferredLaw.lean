/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MeasurementFree.Deferral

/-!
# The principle of deferred measurement for a level of the universal tower

Gottesman, Section 15.3.1 (p. 286-289). The measurement-free form `MFU.mfOf lv mg` of a level
`lv` of the universal tower has, for every assignment of Pauli faults to its gates, the outcome
distribution of the level with measurements and a noiseless classical controller
(`MTower.ILevel.physLaw`) for some assignment of Pauli faults to the locations of the level; a
location of the level is faulty only if one of the at most three gates replacing it is.

## Main statements

* `MFU.mfOf_nodup`: the gates of `mfOf` have distinct labels.
* `MFU.cqOf_liftVec`: before the first gate the cells hold the zero record.
* `MFU.cqOf_evol_mfOf`: after the last gate, the state of the qubits of the level on the record
  `r` is `∑_{m ↦ r} K_m ψψ† K_m†`, `K_m` the Kraus operators of the slice of the level on the
  decoded record.
* `MFU.lawFrom_mfOf`: the outcome distributions agree.
-/

open Matrix Finset

namespace MFU

open CSSTower HTower STower ATower MTower

section Keeps
variable {Q : Type}

/-- A matrix on the qubits `Q` leaves the qubit `w` unchanged: its entries between basis vectors
that differ at `w` vanish. -/
def Keeps (M : Matrix (Q → F2) (Q → F2) ℂ) (w : Q) : Prop :=
  ∀ u v : Q → F2, u w ≠ v w → M u v = 0

/-- The conjugate transpose of a matrix that leaves `w` unchanged leaves `w` unchanged. -/
theorem Keeps.conjTranspose {M : Matrix (Q → F2) (Q → F2) ℂ} {w : Q} (hM : Keeps M w) :
    Keeps Mᴴ w := fun u v h => by
  rw [conjTranspose_apply, hM v u (Ne.symm h), star_zero]

variable [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- The identity leaves every qubit unchanged. -/
theorem keeps_one (w : Q) : Keeps (1 : Matrix (Q → F2) (Q → F2) ℂ) w :=
  fun u v h => one_apply_ne fun huv => h (by rw [huv])

/-- A `CNOT` leaves every qubit except its target unchanged. -/
theorem keeps_cnot {c t w : Q} (hw : w ≠ t) : Keeps (Clifford.cnot c t) w := by
  intro u v h
  simp only [Clifford.cnot, of_apply]
  rw [ite_eq_right_iff]
  intro huv
  exact absurd (by rw [huv, Function.update_of_ne hw]) h


/-- A product of matrices that leave `w` unchanged leaves `w` unchanged. -/
theorem Keeps.mul {M N : Matrix (Q → F2) (Q → F2) ℂ} {w : Q} (hM : Keeps M w)
    (hN : Keeps N w) : Keeps (M * N) w := by
  intro u v h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : u w = x w
  · rw [hN x v (hx ▸ h), mul_zero]
  · rw [hM u x hx, zero_mul]

/-- A Pauli operator without `X` part at `w` leaves `w` unchanged. -/
theorem keeps_pmat {a : Q → F2} (b : Q → F2) {w : Q} (ha : a w = 0) : Keeps (pmat a b) w := by
  intro u v h
  rw [pmat_apply, ite_eq_right_iff]
  intro huv
  exact absurd (by rw [huv, Pi.add_apply, ha, add_zero]) h

/-- A one-qubit matrix on `j` leaves every other qubit unchanged. -/
theorem keeps_onSite {j w : Q} (hw : w ≠ j) (K : Matrix F2 F2 ℂ) : Keeps (Qubit.onSite j K) w := by
  intro u v h
  unfold Qubit.onSite
  rw [piKron_update_apply]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := w) (by simpa using hw) ?_)
  exact one_apply_ne h

/-- A single-qubit gate on `q` leaves every other qubit unchanged. -/
theorem keeps_g1 (g : G1) {q w : Q} (hw : w ≠ q) : Keeps (g.mat q) w := by
  cases g with
  | id => exact keeps_one w
  | x => exact keeps_pmat 0 (by simp [hw])
  | z => exact keeps_pmat _ rfl
  | h => exact keeps_onSite hw _
  | s => exact keeps_onSite hw _
  | sdg => exact (keeps_onSite hw _).conjTranspose

/-- A location with its fault leaves every qubit outside its fault support unchanged. -/
theorem keeps_kraus (g : Gate Q) (f : Flt Q) {w : Q} (hw : w ∉ g.fsupp false) :
    Keeps (g.kraus false f) w := by
  refine (keeps_pmat _ (by simp [maskTo, hw])).mul ?_
  cases g with
  | cx c t _ => exact keeps_cnot fun h => hw (by simp [Gate.fsupp, h])
  | mux S sel t _ _ =>
    intro u v h
    simp only [Gate.mat, of_apply]
    exact keeps_g1 (sel u) (by simpa [Gate.fsupp] using hw) u v h

/-- An evolution whose locations all have fault supports avoiding `w` leaves `w` unchanged. -/
theorem keeps_evol {L : Type} (F : L → Flt Q) {P : List (L × Gate Q)} {w : Q}
    (hP : ∀ y ∈ P, w ∉ y.2.fsupp false) : Keeps (evol false F P) w := by
  induction P using List.reverseRecOn with
  | nil => exact keeps_one w
  | append_singleton P y ih =>
    rw [evol_snoc]
    exact (keeps_kraus _ _ (hP y (by simp))).mul (ih fun z hz => hP z (by simp [hz]))

/-- A matrix that leaves `w` unchanged keeps a vector supported on `w = 0` supported there. -/
theorem Keeps.mulVec_eq_zero {M : Matrix (Q → F2) (Q → F2) ℂ} {w : Q} (hM : Keeps M w)
    {Ψ : (Q → F2) → ℂ} (hΨ : ∀ v, v w ≠ 0 → Ψ v = 0) {u : Q → F2} (hu : u w ≠ 0) :
    (M *ᵥ Ψ) u = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  change M u v * Ψ v = 0
  by_cases hv : u w = v w
  · rw [hΨ v (hv ▸ hu), mul_zero]
  · rw [hM u v hv, zero_mul]

end Keeps

/-- **Splitting off one coordinate**: a sum over the functions vanishing off `T ++ [l]` is the
sum over the value `b` at `l` and the functions vanishing off `T` (`l ∉ T`) updated at `l`. -/
theorem sum_off_snoc {L M : Type*} [Fintype L] [DecidableEq L] [AddCommMonoid M] (T : List L)
    {l : L} (hl : l ∉ T) (g : (L → Bool) → M) :
    ∑ m, (if ∀ t, t ∉ T ++ [l] → m t = false then g m else 0) =
      ∑ b : Bool, ∑ m, if ∀ t, t ∉ T → m t = false then g (Function.update m l b) else 0 := by
  rw [← Finset.sum_product' (f := fun b m =>
    if ∀ t, t ∉ T → m t = false then g (Function.update m l b) else 0)]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => Function.update p.2 l p.1) (fun _ _ _ => by simp)
    ?_ ?_ ?_
  · rintro ⟨b, m⟩ _ h₁ ⟨b', m'⟩ _ h₂ he
    have hm := (ite_ne_right_iff.mp h₁).1
    have hm' := (ite_ne_right_iff.mp h₂).1
    have hb : b = b' := by simpa using congrFun he l
    subst hb
    refine Prod.ext rfl (funext fun t => ?_)
    by_cases ht : t = l
    · subst ht; rw [hm t hl, hm' t hl]
    · simpa [Function.update_of_ne ht] using congrFun he t
  · intro m _ h
    have hm := (ite_ne_right_iff.mp h).1
    have hoff : ∀ t, t ∉ T → Function.update m l false t = false := by
      intro t ht
      by_cases htl : t = l
      · subst htl; simp
      · rw [Function.update_of_ne htl]; exact hm t (by simp [ht, htl])
    have hupd : Function.update (Function.update m l false) l (m l) = m := by simp
    refine ⟨(m l, Function.update m l false), by simp, ?_, hupd⟩
    rw [ite_eq_left hoff, hupd]
    exact (ite_ne_right_iff.mp h).2
  · rintro ⟨b, m⟩ _ h
    have hm := (ite_ne_right_iff.mp h).1
    have hoff : ∀ t, t ∉ T ++ [l] → Function.update m l b t = false := by
      intro t ht
      have htl : t ≠ l := by rintro rfl; simp at ht
      rw [Function.update_of_ne htl]; exact hm t fun h => ht (List.mem_append_left _ h)
    exact (ite_eq_left hm).trans (ite_eq_left hoff).symm

variable {Out : Type} {A : FCircuit Out} (lv : ILevel A)

/-- Every gate of the block of the location `l` carries a label `(l, i)`. -/
theorem fst_fst_of_mem_block {l : lv.B.L} {op : Op lv.B.Q}
    {y : (lv.B.L × Fin 3) × Gate (lv.B.Q ⊕ lv.B.L)} (hy : y ∈ block lv l op) : y.1.1 = l := by
  cases op <;> simp only [block] at hy <;> (try split_ifs at hy) <;> simp at hy <;> grind

/-- The gates of one block have distinct labels. -/
theorem nodup_block (l : lv.B.L) (op : Op lv.B.Q) : ((block lv l op).map Prod.fst).Nodup := by
  cases op <;> simp only [block] <;> (try split_ifs) <;> simp

/-- The gates of the measurement-free form of a level have distinct labels. -/
theorem mfOf_nodup (mg : Finset lv.B.Q) : (mfOf lv mg).Nodup := by
  unfold Circuit.Nodup mfOf
  simp only [List.map_flatMap]
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => nodup_block lv x.1 x.2, ?_⟩
  refine (List.pairwise_map.mp lv.B.nodup).imp fun {a b} hab => ?_
  intro z hza hzb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hza
  obtain ⟨y', hy', hyy⟩ := List.mem_map.mp hzb
  exact hab ((fst_fst_of_mem_block lv hy).symm.trans (hyy ▸ fst_fst_of_mem_block lv hy'))

/-- **Before the first gate** the cells hold the zero record. -/
theorem cqOf_liftVec (ψ : (lv.B.Q → F2) → ℂ) (r : lv.B.L → Bool) :
    cqOf lv (liftVec lv ψ) r = if r = 0 then vecMulVec ψ (star ψ) else 0 := by
  ext a b
  simp only [cqOf, of_apply]
  rw [Finset.sum_eq_single 0]
  · have h0 : recOf lv (Sum.elim a 0) = 0 := by
      funext l; simp [recOf]; rfl
    rw [h0]
    by_cases hr : r = 0
    · subst hr; simp [liftVec, vecMulVec_apply]
    · simp [hr, Ne.symm hr]
  · intro c _ hc
    obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
      by_contra h; push Not at h; exact hc (funext h)
    have : liftVec lv ψ (Sum.elim a c) = 0 := by
      simp only [liftVec]
      split_ifs with h
      · exact absurd (h l) hl
      · rfl
    simp [this]
  · simp

/-- The gates of the block of `l` act on no cell other than that of `l`. -/
theorem inr_notMem_fsupp_block {l t : lv.B.L} (ht : t ≠ l) (op : Op lv.B.Q) :
    ∀ y ∈ block lv l op, Sum.inr t ∉ y.2.fsupp false := by
  cases op <;> simp only [block] <;> (try split_ifs) <;>
    simp [Gate.fsupp, Gate.u1, waitGate, ht]

/-- The evolution of a program followed by another. -/
theorem evol_append {Q L : Type} [Fintype Q] [DecidableEq Q] (full : Bool) (F : L → Flt Q)
    (P P' : List (L × Gate Q)) : evol full F (P ++ P') = evol full F P' * evol full F P := by
  induction P' using List.reverseRecOn with
  | nil => simp [evol_nil]
  | append_singleton P' y ih =>
    rw [← List.append_assoc, evol_snoc, evol_snoc, ih, Matrix.mul_assoc]

/-- The operation at a location of the program is determined by its label. -/
theorem op_eq_of_mem {l : lv.B.L} {op op' : Op lv.B.Q} (h : (l, op) ∈ lv.B.prog)
    (h' : (l, op') ∈ lv.B.prog) : op = op' := by
  have := List.inj_on_of_nodup_map lv.B.nodup h h' rfl
  simpa using this

/-- The location `l` is a measurement in the sense of `isMeasAt` exactly when its operation
is. -/
theorem isMeasAt_eq {l : lv.B.L} {op : Op lv.B.Q} (h : (l, op) ∈ lv.B.prog) :
    isMeasAt lv l = isMeas op := by
  unfold isMeasAt
  cases hm : isMeas op
  · rw [List.any_eq_false]
    rintro ⟨l', op'⟩ hx
    by_cases hl : l' = l
    · subst hl; rw [op_eq_of_mem lv hx h, hm]; simp
    · simp [hl]
  · exact List.any_eq_true.mpr ⟨(l, op), h, by simp [hm]⟩

/-- A record updated by the location `l` is unchanged off `l`. -/
theorem qupd_of_ne {l t : lv.B.L} (op : Op lv.B.Q) (c : Bool) (r : lv.B.L → Bool) (ht : t ≠ l) :
    qupd l op c r t = r t := by
  cases op <;> simp [qupd, Function.update_of_ne ht]

/-- **One location of the induction, abstractly**: the conjugation of the branch sums of a
prefix `T` by the Kraus operators `Sl` of one more location `l` (with the record update `U`) is the
branch sum of the longer prefix, once the flags of the record before the location may be replaced
by those of the record after it (`hcong`). -/
theorem sum_step {L n : Type*} [Fintype L] [DecidableEq L] [Fintype n]
    (T : List L) {l : L} (hl : l ∉ T) (φ : Bool) (U : Bool → (L → Bool) → L → Bool)
    (hU : ∀ c r₀ t, t ≠ l → U c r₀ t = r₀ t) (qr : (L → Bool) → L → Bool)
    (hqr : ∀ m c, qr (Function.update m l c) = qr m) (hqrl : ∀ m, qr m l = false)
    (K : (L → Bool) → (L → Bool) → Matrix n n ℂ)
    (hK : ∀ r m c, K r (Function.update m l c) = K r m)
    (Sl : (L → Bool) → Bool → Matrix n n ℂ)
    (hcong : ∀ r₀ r, (∀ t, t ≠ l → r₀ t = r t) → Sl r₀ = Sl r ∧ K r₀ = K r)
    (ρ : Matrix n n ℂ) (r : L → Bool) :
    ∑ b, ∑ r₀, (if U (b + φ) r₀ = r ∧ r₀ l = false then
      Sl r₀ b * (∑ m, if (∀ t, t ∉ T → m t = false) ∧ qr m = r₀ then
        K r₀ m * ρ * (K r₀ m)ᴴ else 0) * (Sl r₀ b)ᴴ else 0) =
    ∑ m, if (∀ t, t ∉ T ++ [l] → m t = false) ∧ U (m l + φ) (qr m) = r then
      (Sl r (m l) * K r m) * ρ * (Sl r (m l) * K r m)ᴴ else 0 := by
  have hL : ∀ b, ∑ r₀, (if U (b + φ) r₀ = r ∧ r₀ l = false then
      Sl r₀ b * (∑ m, if (∀ t, t ∉ T → m t = false) ∧ qr m = r₀ then
        K r₀ m * ρ * (K r₀ m)ᴴ else 0) * (Sl r₀ b)ᴴ else 0) =
      ∑ m, if (∀ t, t ∉ T → m t = false) then (if U (b + φ) (qr m) = r then
        (Sl r b * K r m) * ρ * (Sl r b * K r m)ᴴ else 0) else 0 := by
    intro b
    have h1 : ∀ r₀, (if U (b + φ) r₀ = r ∧ r₀ l = false then
        Sl r₀ b * (∑ m, if (∀ t, t ∉ T → m t = false) ∧ qr m = r₀ then
          K r₀ m * ρ * (K r₀ m)ᴴ else 0) * (Sl r₀ b)ᴴ else 0) =
        ∑ m, if qr m = r₀ then (if (∀ t, t ∉ T → m t = false) then
          (if U (b + φ) (qr m) = r then (Sl r b * K r m) * ρ * (Sl r b * K r m)ᴴ else 0)
          else 0) else 0 := by
      intro r₀
      split_ifs with h
      · obtain ⟨hS, hK'⟩ := hcong r₀ r fun t ht => by rw [← h.1, hU _ _ _ ht]
        rw [hS, hK', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hc : (∀ t, t ∉ T → m t = false) <;> by_cases hm : qr m = r₀ <;>
          simp [hc, hm, h.1, conjTranspose_mul, Matrix.mul_assoc]
      · refine (Finset.sum_eq_zero fun m _ => ?_).symm
        rw [ite_eq_right_iff]
        rintro rfl
        rw [ite_eq_right_iff]
        intro _
        rw [ite_eq_right_iff]
        intro h2
        exact absurd ⟨h2, hqrl m⟩ h
    rw [Finset.sum_congr rfl fun r₀ _ => h1 r₀, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun b _ => hL b]
  simp only [ite_and]
  rw [sum_off_snoc T hl (fun m => if U (m l + φ) (qr m) = r then
    (Sl r (m l) * K r m) * ρ * (Sl r (m l) * K r m)ᴴ else 0)]
  simp only [Function.update_self, hqr, hK]

variable {lv}

/-- The flags at a location `s` not after `l` in rank are the same on two records that agree
off `l`. -/
theorem flags_dec_eq (hg : IGood A lv) {l s : lv.B.L}
    (hs : A.rk (lv.own s) ≤ A.rk (lv.own l)) {r r' : lv.B.L → Bool}
    (h : ∀ t, t ≠ l → r t = r' t) :
    lv.hadK (lv.dec r) s = lv.hadK (lv.dec r') s ∧ lv.phK (lv.dec r) s = lv.phK (lv.dec r') s :=
  hg.flags _ _ s fun i hi => ILevel.dec_congr hg i fun t ht => h t (by rintro rfl; omega)

/-- The state `ψ` with all cells in `|0⟩` vanishes where a cell is not `0`. -/
theorem liftVec_eq_zero (ψ : (lv.B.Q → F2) → ℂ) {t : lv.B.L} {u : lv.B.Q ⊕ lv.B.L → F2}
    (hu : u (Sum.inr t) ≠ 0) : liftVec lv ψ u = 0 := by
  simp only [liftVec]
  split_ifs with h
  · exact absurd (h t) hu
  · rfl

/-- **The invariant along the program**: after the blocks of a prefix `P` of the program of the
level, the state of the qubits of the level on the record `r` is the sum over the branches `m`
supported on the labels of `P` with record `r` of `K_m ψψ† K_m†`, `K_m` the Kraus operator of `P`
with the flags chosen on the decoded record `r`. -/
theorem cqOf_evol_prefix (hg : IGood A lv) (ψ : (lv.B.Q → F2) → ℂ)
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) (F : lv.B.L → Fault)
    (hF : ∀ l op, (l, op) ∈ lv.B.prog → ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ,
      (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) → ∀ r : lv.B.L → Bool,
        cqOf lv (evol false F' (block lv l op) *ᵥ Ψ) r =
          ∑ m : Bool, ∑ r₀ : lv.B.L → Bool,
            if qupd l op (m + flipOf (lv.B.basis l) (F l)) r₀ = r ∧ r₀ l = false then
              skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                  (lv.B.dg l) op (F l) m * cqOf lv Ψ r₀ *
                (skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                  (lv.B.dg l) op (F l) m)ᴴ
            else 0)
    (P S : List (lv.B.L × Op lv.B.Q)) (hPS : P ++ S = lv.B.prog) (r : lv.B.L → Bool) :
    cqOf lv (evol false F' (P.flatMap fun x => block lv x.1 x.2) *ᵥ liftVec lv ψ) r =
      ∑ m : lv.B.L → Bool, if (∀ t, t ∉ P.map Prod.fst → m t = false) ∧
          qrec lv.B.basis F P m = r then
        skprod lv.B.basis (lv.hadK (lv.dec r)) (lv.phK (lv.dec r)) lv.B.dg F P m *
            vecMulVec ψ (star ψ) *
          (skprod lv.B.basis (lv.hadK (lv.dec r)) (lv.phK (lv.dec r)) lv.B.dg F P m)ᴴ
      else 0 := by
  induction P using List.reverseRecOn generalizing S r with
  | nil =>
    simp only [List.flatMap_nil, evol_nil, one_mulVec, cqOf_liftVec, List.map_nil,
      List.not_mem_nil, not_false_eq_true, forall_const]
    rw [Finset.sum_eq_single 0]
    · by_cases hr : r = 0
      · subst hr; simp [qrec, skprod, bool_zero_eq]
      · simpa [Ne.symm hr, qrec] using fun h => absurd h hr
    · intro m _ hm
      rw [ite_eq_right_iff]
      intro h
      exact absurd (funext h.1) hm
    · simp
  | append_singleton P x ih =>
    obtain ⟨l, op⟩ := x
    have hPS' : P ++ (l, op) :: S = lv.B.prog := by simpa using hPS
    have hmem : (l, op) ∈ lv.B.prog := hPS' ▸ List.mem_append_right _ List.mem_cons_self
    have hn := lv.B.nodup
    rw [← hPS'] at hn
    have hl : l ∉ P.map Prod.fst := by
      simp only [List.map_append, List.map_cons, List.nodup_append] at hn
      exact fun h => hn.2.2 l h l List.mem_cons_self rfl
    have hsort := hg.sorted
    rw [← hPS'] at hsort
    have hrk : ∀ x ∈ P, A.rk (lv.own x.1) ≤ A.rk (lv.own l) :=
      fun x hx => (List.pairwise_append.mp hsort).2.2 x hx (l, op) List.mem_cons_self
    have hsupp : ∀ u, u (Sum.inr l) ≠ 0 →
        (evol false F' (P.flatMap fun x => block lv x.1 x.2) *ᵥ liftVec lv ψ) u = 0 := by
      intro u hu
      refine (keeps_evol F' fun y hy => ?_).mulVec_eq_zero
        (fun v hv => liftVec_eq_zero ψ hv) hu
      obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
      exact inr_notMem_fsupp_block lv (fun h => hl (by rw [h]; exact List.mem_map_of_mem hx))
        x.2 y hyx
    rw [List.flatMap_append, List.flatMap_singleton, evol_append, ← mulVec_mulVec,
      hF l op hmem _ hsupp r]
    simp only [ih _ hPS']
    rw [List.map_append]
    simp only [qrec_snoc, skprod_snoc]
    exact sum_step (P.map Prod.fst) hl (flipOf (lv.B.basis l) (F l)) (qupd l op)
      (fun c r₀ t ht => qupd_of_ne lv op c r₀ ht) (qrec lv.B.basis F P)
      (fun m c => qrec_update _ F hl m c) (fun m => qrec_notMem _ F hl m)
      (fun r m => skprod lv.B.basis (lv.hadK (lv.dec r)) (lv.phK (lv.dec r)) lv.B.dg F P m)
      (fun r m c => skprod_update _ _ _ _ F hl m c)
      (fun r b => skraus (lv.B.basis l) (lv.hadK (lv.dec r) l) (lv.phK (lv.dec r) l)
        (lv.B.dg l) op (F l) b)
      (fun r₀ r' h => by
        refine ⟨?_, ?_⟩
        · obtain ⟨h1, h2⟩ := flags_dec_eq hg le_rfl h
          rw [h1, h2]
        · funext m
          exact skprod_congr_flags _ _ F P m fun x hx => flags_dec_eq hg (hrk x hx) h)
      _ r

/-- **Deferred measurement, on operators**: for every assignment `F'` of Pauli faults to the
gates of the measurement-free form of a level there is an assignment `F` of Pauli faults to the
locations of the level, zero at a location unless a gate of its block is faulty, such that the
state of the qubits of the level on the record `r` at the end of the measurement-free circuit is
`∑_{m ↦ r} K_m ψψ† K_m†`, where `K_m` is the Kraus operator of the branch `m` of the level with
the flags chosen on the decoded record. -/
theorem cqOf_evol_mfOf (hg : IGood A lv) (mg : Finset lv.B.Q) (ψ : (lv.B.Q → F2) → ℂ)
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ F : lv.B.L → Fault, (∀ l, F l ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ r : lv.B.L → Bool,
        cqOf lv (evol false F' (mfOf lv mg).prog *ᵥ liftVec lv ψ) r =
          ∑ m : lv.B.L → Bool, if (lv.slice (lv.dec r)).qrecord F m = r then
            (lv.slice (lv.dec r)).krausOf F m * vecMulVec ψ (star ψ) *
              ((lv.slice (lv.dec r)).krausOf F m)ᴴ
          else 0 := by
  have hex : ∀ l, ∃ f : Fault, ∀ op, (l, op) ∈ lv.B.prog → (f ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ, (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) →
        ∀ r : lv.B.L → Bool,
          cqOf lv (evol false F' (block lv l op) *ᵥ Ψ) r =
            ∑ m : Bool, ∑ r₀ : lv.B.L → Bool,
              if qupd l op (m + flipOf (lv.B.basis l) f) r₀ = r ∧ r₀ l = false then
                skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                    (lv.B.dg l) op f m * cqOf lv Ψ r₀ *
                  (skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                    (lv.B.dg l) op f m)ᴴ
              else 0 := by
    intro l
    obtain ⟨⟨l', op⟩, hx, rfl⟩ := List.mem_map.mp (lv.B.complete l)
    obtain ⟨f, hf⟩ := cqOf_block lv l' op (isMeasAt_eq lv hx) F'
    exact ⟨f, fun op' hop' => by obtain rfl := op_eq_of_mem lv hx hop'; exact hf⟩
  choose F hF using hex
  refine ⟨F, fun l hl => ?_, fun r => ?_⟩
  · obtain ⟨⟨l', op⟩, hx, rfl⟩ := List.mem_map.mp (lv.B.complete l)
    exact (hF l' op hx).1 hl
  · refine (cqOf_evol_prefix hg ψ F' F (fun l op h => (hF l op h).2) lv.B.prog []
      (List.append_nil _) r).trans (Finset.sum_congr rfl fun m _ => ?_)
    have hall : ∀ t, t ∉ lv.B.prog.map Prod.fst → m t = false :=
      fun t ht => absurd (lv.B.complete t) ht
    simp only [and_iff_right hall]
    rfl

variable [DecidableEq Out]

/-- **The principle of deferred measurement for a level of the universal tower**: on a pure
input `ψ` of the level, the measurement-free form with the Pauli faults `F'` after its gates
(on the target only at the multiplexed gates) has the outcome distribution of the level with
measurements, a noiseless classical controller and Pauli faults `F` after its locations, where
`F` is zero at a location unless a gate of its block is faulty. -/
theorem lawFrom_mfOf (hg : IGood A lv) (mg : Finset lv.B.Q) (ψ : (lv.B.Q → F2) → ℂ)
    (hψ : lv.inp = vecMulVec ψ (star ψ)) (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ F : lv.B.L → Fault, (∀ l, F l ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      (mfOf lv mg).lawFrom false (liftVec lv ψ) F' = lv.physLaw F := by
  obtain ⟨F, hF0, hF⟩ := cqOf_evol_mfOf hg mg ψ F'
  refine ⟨F, hF0, funext fun x => ?_⟩
  set Ψ := evol false F' (mfOf lv mg).prog *ᵥ liftVec lv ψ
  have hrec : ∀ r, recDistI (lv.slice (lv.dec r)) lv.inp F r = (trace (cqOf lv Ψ r)).re := by
    intro r
    rw [hF r, hψ, recDistI, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have htr : ∀ r, (trace (cqOf lv Ψ r)).re =
      ∑ u, if recOf lv u = r then Complex.normSq (Ψ u) else 0 := by
    intro r
    rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
    simp only [trace, Matrix.diag, cqOf, of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk]
    split_ifs with h <;> simp [h, Complex.mul_conj]
  simp only [Circuit.lawFrom, ILevel.physLaw, hrec, htr]
  have h1 : ∀ r, (if A.C.readout (lv.dec r) = x then
      ∑ u, (if recOf lv u = r then Complex.normSq (Ψ u) else 0) else 0) =
      ∑ u, if recOf lv u = r then
        (if A.C.readout (lv.dec r) = x then Complex.normSq (Ψ u) else 0) else 0 :=
    fun r => by split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

end MFU
