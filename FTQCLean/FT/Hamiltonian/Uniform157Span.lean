/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.Hamiltonian.Coherent157

/-!
# Lemma 15.7: the fault runs are combinations of Pauli fault runs

A fault run of a Clifford circuit on a fault path `Φ` has, at every location of `Φ`, any
operators acting on the qubits of the location, one for each value of its cell. This file shows
that these runs are combinations of the runs in which every location of `Φ` is the ideal
location between two Pauli operators on its qubits, with its cell flipped or not
(`QHam.runC_mem_span_gpM`). The Pauli operator before the location is needed at the
preparations, whose ideal operators forget the state of the qubit; the flip of the cell is
needed at the gates, whose ideal operators never write `1`.

With it the statement that the logical image of a spacetime stabilizer fixes every fault run
(the field `fix` of `QHam.StarShift`) is a statement about Pauli faults, to which the Pauli
frames of Lemma 14.5 apply.

## Main definitions

* `QHam.GFault`: a Pauli operator before and after a location and a flip of its cell.
* `QHam.gpM`: the location operators of a pattern of such faults.
* `QHam.gSand`: the operators of one such fault around an instrument.

## Main statements

* `QHam.gpM_mem_frames`: a pattern supported on `Φ` is a fault run on `Φ`.
* `QHam.mem_span_gSand`: at one location, every pair of local operators is a combination of
  Pauli faults with flips around the ideal instrument, if a local Pauli operator absorbs each
  ideal operator with the sign of its bit.
* `QHam.runC_mem_span_gpM`: the fault runs on `Φ` are combinations of them.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Section 15.8.3, eq. (15.34) (the fault-path expansion).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **A Pauli fault of a location with a flip of its cell**: the bits of a Pauli operator
before the location, those of a Pauli operator after it, and a flip of the cell. -/
structure GFault (Q : Type) where
  /-- The `X` bits of the operator before the location. -/
  xb : Q → F2
  /-- The `Z` bits of the operator before the location. -/
  zb : Q → F2
  /-- The `X` bits of the operator after the location. -/
  xa : Q → F2
  /-- The `Z` bits of the operator after the location. -/
  za : Q → F2
  /-- The flip of the cell. -/
  flip : Bool

/-- The trivial fault. -/
def GFault.one (Q : Type) : GFault Q :=
  ⟨0, 0, 0, 0, false⟩

/-- **The location operators of a pattern of Pauli faults with flips**: at the location `l`,
writing the bit `b`, the ideal operator of the bit `b + flip` between the two Pauli operators
of the fault. -/
noncomputable def gpM (D : STower.Circuit Out) (G : D.L → GFault D.Q) :
    D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun l b => pmat (G l).xa (G l).za * idealM D l (b + (G l).flip) * pmat (G l).xb (G l).zb

/-- **A pattern supported on `Φ`**: trivial outside `Φ`, and at every location of `Φ` Pauli
operators on the qubits of the location. -/
def GSupp (D : STower.Circuit Out) (Φ : Finset D.L) (G : D.L → GFault D.Q) : Prop :=
  ∀ x ∈ D.prog, (x.1 ∉ Φ → G x.1 = GFault.one D.Q) ∧
    (x.1 ∈ Φ → (G x.1).xb ∈ supF (opSupp x.2) ∧ (G x.1).zb ∈ supF (opSupp x.2) ∧
      (G x.1).xa ∈ supF (opSupp x.2) ∧ (G x.1).za ∈ supF (opSupp x.2))

/-- **A pattern of Pauli faults with flips supported on `Φ` is a fault run on `Φ`.** -/
theorem gpM_mem_frames (D : STower.Circuit Out) {Φ : Finset D.L} {G : D.L → GFault D.Q}
    (hG : GSupp D Φ G) : gpM D G ∈ Frames D Φ := by
  intro x hx
  refine ⟨fun h => ?_, fun h b => ?_⟩
  · funext b
    simp only [gpM, (hG x hx).1 h, GFault.one, pmat_zero_zero, one_mul, mul_one, idealM_eq D hx]
    cases b <;> rfl
  · obtain ⟨h1, h2, h3, h4⟩ := (hG x hx).2 h
    simp only [gpM, idealM_eq D hx]
    exact ((isLocalMat_pmat h3 h4).mul (isLocalMat_skraus _ _ _ _ _ _)).mul (isLocalMat_pmat h1 h2)

/-! ### The expansion at one location -/

section Local

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The location operators of a Pauli fault with a flip around `K`**: on the bit `b`, the
operator `K (b + f)` between the Pauli operator before and the one after. -/
noncomputable def gSand (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (g : GFault Q) :
    Bool → Matrix (Q → F2) (Q → F2) ℂ :=
  fun b => pmat g.xa g.za * K (b + g.flip) * pmat g.xb g.zb

/-- The Pauli faults with flips whose four Pauli operators act on the qubits of `S`. -/
def gLocal (S : Finset Q) : Set (GFault Q) :=
  {g | g.xb ∈ supF S ∧ g.zb ∈ supF S ∧ g.xa ∈ supF S ∧ g.za ∈ supF S}

/-- **One operator on one bit**: if the Pauli operator `P_{r,s}` multiplies `K c` on the right
by the sign `(-1)^c`, the operator `P_{a,b} K(m)` on the bit `t` (and `0` on the other bit) is
`½ (P_{a,b} K(· + t + m)) + ½ (-1)^m (P_{a,b} K(· + t + m) P_{r,s})`. -/
theorem single_mem_span_gSand {S : Finset Q} {K : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {r s : Q → F2} (hr : r ∈ supF S) (hs : s ∈ supF S)
    (hR : ∀ c, K c * pmat r s = F2.sign ℂ (F2.ofBool c) • K c) {a b : Q → F2} (ha : a ∈ supF S)
    (hb : b ∈ supF S) (t m : Bool) :
    Pi.single t (pmat a b * K m) ∈ Submodule.span ℂ (gSand K '' gLocal S) := by
  have e : Pi.single t (pmat a b * K m) =
      (1 / 2 : ℂ) • gSand K ⟨0, 0, a, b, t + m⟩ +
        (F2.sign ℂ (F2.ofBool m) / 2) • gSand K ⟨r, s, a, b, t + m⟩ := by
    funext c
    simp only [gSand, Pi.add_apply, Pi.smul_apply, pmat_zero_zero, Matrix.mul_one,
      Matrix.mul_assoc, hR, Matrix.mul_smul]
    have htt : (true + true : Bool) = false := rfl
    cases c <;> cases t <;> cases m <;> simp [htt] <;> module
  rw [e]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ⟨zero_mem_supF S, zero_mem_supF S, ha, hb⟩, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨hr, hs, ha, hb⟩, rfl⟩))

/-- **Every pair of local operators is a combination of Pauli faults with flips** around the
instrument `K`, if `K` is local, complete, and multiplied on the right by a local Pauli operator
`P_{r,s}` with the sign `(-1)^c` of its bit `c`. -/
theorem mem_span_gSand {S : Finset Q} {K : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hK : ∀ c, IsLocalMat S (K c)) (hsum : ∑ c, (K c)ᴴ * K c = 1) {r s : Q → F2}
    (hr : r ∈ supF S) (hs : s ∈ supF S) (hR : ∀ c, K c * pmat r s = F2.sign ℂ (F2.ofBool c) • K c)
    {N : Bool → Matrix (Q → F2) (Q → F2) ℂ} (hN : ∀ b, IsLocalMat S (N b)) :
    N ∈ Submodule.span ℂ (gSand K '' gLocal S) := by
  rw [← Finset.univ_sum_single N]
  refine Submodule.sum_mem _ fun t _ => ?_
  have hT : N t ∈ Submodule.span ℂ {X | ∃ a ∈ supF S, ∃ b ∈ supF S, ∃ m, X = pmat a b * K m} := by
    have hdecomp : N t = ∑ m, N t * (K m)ᴴ * K m := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_sum, hsum, Matrix.mul_one]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun m _ => ?_
    have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.mulRight ℂ (K m))
      (mem_span_pmat ((hN t).mul (hK m).conjTranspose))
    refine Submodule.span_le.mpr ?_ h1
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a, ha, b, hb, m, rfl⟩
  have h1 := Submodule.apply_mem_span_image_of_mem_span
    (LinearMap.single ℂ (fun _ : Bool => Matrix (Q → F2) (Q → F2) ℂ) t) hT
  refine Submodule.span_le.mpr ?_ h1
  rintro _ ⟨_, ⟨a, ha, b, hb, m, rfl⟩, rfl⟩
  exact single_mem_span_gSand hr hs hR ha hb t m

/-- The projection of the measurement of `X` absorbs `X` with its sign. -/
theorem measProj_X_mul_pmat (q : Q) (b : F2) :
    Pauli.measProj (Pauli.X q) b * pmat (Pi.single q 1) 0 =
      F2.sign ℂ b • Pauli.measProj (Pauli.X q) b := by
  rw [measProj_X, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    CSSTower.pmat_mul_pmat, zero_dotProduct, F2.sign_zero, one_smul, F2.vec_add_self, add_zero,
      pmat_zero_zero]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp <;> module

/-- The projection of the measurement of `Z` absorbs `Z` with its sign. -/
theorem measProj_Z_mul_pmat (q : Q) (b : F2) :
    Pauli.measProj (Pauli.Z q) b * pmat 0 (Pi.single q 1) =
      F2.sign ℂ b • Pauli.measProj (Pauli.Z q) b := by
  rw [measProj_Z, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    CSSTower.pmat_mul_pmat, dotProduct_zero, F2.sign_zero, one_smul, F2.vec_add_self,
      F2.vec_add_self,
    pmat_zero_zero]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp <;> module

/-- **Every ideal instrument of a Clifford circuit has a sign Pauli**: a Pauli operator on the
qubits of the location that multiplies the ideal Kraus operator of the bit `c` on the right by
`(-1)^c` (`Z` or `X` at preparations and measurements, the identity at gates and waits). -/
theorem exists_pmat_skraus (β h p d : Bool) (op : Op Q) :
    ∃ r s, r ∈ supF (opSupp op) ∧ s ∈ supF (opSupp op) ∧
      ∀ c, skraus β h p d op 0 c * pmat r s = F2.sign ℂ (F2.ofBool c) • skraus β h p d op 0 c := by
  have hq : ∀ q : Q, (Pi.single q 1 : Q → F2) ∈ supF {q} := fun q =>
    single_mem_supF q 1 (Finset.mem_singleton_self q)
  cases op with
  | prep q =>
    cases β
    · refine ⟨0, Pi.single q 1, zero_mem_supF _, hq q, fun c => ?_⟩
      simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero,
        Matrix.one_mul, baseH, baseKraus, Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.mul_assoc, measProj_Z_mul_pmat, Matrix.mul_smul]
    · refine ⟨Pi.single q 1, 0, hq q, zero_mem_supF _, fun c => ?_⟩
      simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero,
        Matrix.one_mul, baseH, baseKraus, ↓reduceIte]
      rw [Matrix.mul_assoc, measProj_X_mul_pmat, Matrix.mul_smul]
  | meas q =>
    cases β
    · refine ⟨0, Pi.single q 1, zero_mem_supF _, hq q, fun c => ?_⟩
      simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero,
        Matrix.one_mul, baseH, baseKraus, Bool.false_eq_true, ↓reduceIte]
      exact measProj_Z_mul_pmat q _
    · refine ⟨Pi.single q 1, 0, hq q, zero_mem_supF _, fun c => ?_⟩
      simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero,
        Matrix.one_mul, baseH, baseKraus, ↓reduceIte]
      exact measProj_X_mul_pmat q _
  | cnot a c hac =>
    refine ⟨0, 0, zero_mem_supF _, zero_mem_supF _, fun m => ?_⟩
    rw [pmat_zero_zero, Matrix.mul_one]
    cases m
    · rw [bf_false, F2.sign_zero, one_smul]
    · simp [skraus, hkraus, baseH, baseKraus]
  | wait q =>
    refine ⟨0, 0, zero_mem_supF _, zero_mem_supF _, fun m => ?_⟩
    rw [pmat_zero_zero, Matrix.mul_one]
    cases m
    · rw [bf_false, F2.sign_zero, one_smul]
    · simp [skraus, hkraus, baseH, baseKraus]

end Local

/-! ### Multilinearity of the fault run -/

section Global

/-- **A location as a bilinear map**: the location writing its cell `l`, as a bilinear map of
its operators and of the amplitude vector it acts on. -/
noncomputable def slotCBil {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q] (l : L) :
    (Bool → Matrix (Q → F2) (Q → F2) ℂ) →ₗ[ℂ] (Cfg L Q → ℂ) →ₗ[ℂ] (Cfg L Q → ℂ) :=
  LinearMap.mk₂ ℂ (slotC l)
    (fun K K' ξ => by
      funext p
      simp [slotC, Matrix.add_apply, add_mul, sum_add_distrib])
    (fun c K ξ => by
      funext p
      simp [slotC, Matrix.smul_apply, mul_sum, mul_assoc])
    (fun K ξ ξ' => by
      funext p
      simp [slotC, mul_add, sum_add_distrib])
    (fun c K ξ => by
      funext p
      simp [slotC, mul_sum, mul_left_comm])

/-- The ideal instrument of a location of `D` with the trivial fault. -/
theorem gSand_one (D : STower.Circuit Out) (l : D.L) :
    gSand (idealM D l) (GFault.one D.Q) = idealM D l := by
  funext b
  simp only [gSand, GFault.one, pmat_zero_zero, Matrix.one_mul, Matrix.mul_one]
  cases b <;> rfl

/-- **The operators of a location of a fault run are combinations of Pauli faults with flips**:
the ideal instrument outside `Φ`, and Pauli faults on the qubits of the location on `Φ`. -/
theorem mem_span_gSand_frames (D : STower.Circuit Out) {Φ : Finset D.L}
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    M x.1 ∈ Submodule.span ℂ (gSand (idealM D x.1) ''
      {g | (x.1 ∉ Φ → g = GFault.one D.Q) ∧ (x.1 ∈ Φ → g ∈ gLocal (opSupp x.2))}) := by
  by_cases hxΦ : x.1 ∈ Φ
  · obtain ⟨r, s, hr, hs, hR⟩ := exists_pmat_skraus (D.basis x.1) (D.had x.1) (D.ph x.1)
      (D.dg x.1) x.2
    have hK : ∀ c, IsLocalMat (opSupp x.2) (idealM D x.1 c) := fun c => by
      rw [idealM_eq D hx]
      exact isLocalMat_skraus _ _ _ _ _ _
    have hsum : ∑ c, (idealM D x.1 c)ᴴ * idealM D x.1 c = 1 := by
      rw [idealM_eq D hx]
      exact ATower.sum_skraus_conj _ _ _ _ _ _
    have hR' : ∀ c, idealM D x.1 c * pmat r s = F2.sign ℂ (F2.ofBool c) • idealM D x.1 c := by
      rw [idealM_eq D hx]
      exact hR
    refine Submodule.span_mono ?_ (mem_span_gSand hK hsum hr hs hR' ((hM x hx).2 hxΦ))
    exact Set.image_mono fun g hg => ⟨fun h => absurd hxΦ h, fun _ => hg⟩
  · refine Submodule.subset_span ⟨GFault.one D.Q, ⟨fun _ => rfl, fun h => absurd h hxΦ⟩, ?_⟩
    rw [gSand_one, idealM_eq D hx, (hM x hx).1 hxΦ]

/-- **Prefix runs are combinations of Pauli fault runs**: for a prefix `P` of distinct
locations of the program, the run of `P` with a fault run on `Φ` lies in the span of the runs of
`P` with the patterns of Pauli faults with flips supported on `Φ`. -/
theorem runC_prefix_mem_span_gpM (D : STower.Circuit Out) (Φ : Finset D.L)
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ) :
    ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      runC P M ∈ Submodule.span ℂ {ξ | ∃ G, GSupp D Φ G ∧ runC P (gpM D G) = ξ} := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    refine fun _ _ => Submodule.subset_span ⟨fun _ => GFault.one D.Q, fun x _ =>
      ⟨fun _ => rfl, fun _ => ⟨zero_mem_supF _, zero_mem_supF _, zero_mem_supF _,
        zero_mem_supF _⟩⟩, rfl⟩
  | append_singleton P x ih =>
    intro hnd hP
    rw [List.map_append, List.nodup_append] at hnd
    have hx : x.1 ∉ P.map Prod.fst := fun h => hnd.2.2 _ h _ (List.mem_singleton_self _) rfl
    have hxp : x ∈ D.prog := hP x (List.mem_append_right _ (List.mem_singleton_self _))
    have hv := ih hnd.1 fun y hy => hP y (List.mem_append_left _ hy)
    have e : ∀ K : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ,
        runC (P ++ [x]) K = slotCBil x.1 (K x.1) (runC P K) := fun K => runC_snoc P x K
    have hab := Submodule.apply_mem_map₂ (slotCBil x.1) (mem_span_gSand_frames D hM hxp) hv
    rw [Submodule.map₂_span_span] at hab
    rw [e]
    refine Submodule.span_le.mpr ?_ hab
    rintro _ ⟨_, ⟨g, hg, rfl⟩, _, ⟨G, hG, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Function.update G x.1 g, fun y hy => ?_, ?_⟩
    · by_cases hyx : y.1 = x.1
      · obtain rfl := List.inj_on_of_nodup_map D.nodup hy hxp hyx
        simp only [Function.update_self]
        exact hg
      · rw [Function.update_of_ne hyx]
        exact hG y hy
    · have hP' : ∀ y ∈ P, gpM D (Function.update G x.1 g) y.1 = gpM D G y.1 := by
        intro y hy
        have hne : y.1 ≠ x.1 := fun h' => hx (h' ▸ List.mem_map_of_mem hy)
        funext b
        simp only [gpM, Function.update_of_ne hne]
      have hx' : gpM D (Function.update G x.1 g) x.1 = gSand (idealM D x.1) g := by
        funext b
        simp only [gpM, gSand, Function.update_self]
      rw [e, hx', runC_congr hP']

/-- **The fault runs on `Φ` are combinations of Pauli fault runs** (Lemma 15.7, eq. (15.63)):
every fault run of `D` on the fault path `Φ` is a combination of the runs of the patterns of
Pauli faults with flips supported on `Φ`. -/
theorem runC_mem_span_gpM (D : STower.Circuit Out) (Φ : Finset D.L)
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ) :
    runC D.prog M ∈ Submodule.span ℂ {ξ | ∃ G, GSupp D Φ G ∧ runC D.prog (gpM D G) = ξ} :=
  runC_prefix_mem_span_gpM D Φ hM D.prog D.nodup fun _ hx => hx

end Global

end QHam
