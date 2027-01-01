/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfWindow
import FTQCLean.FT.Noise.Models.ForcedFaults

/-!
# Independent noise contains a slow coarsened pattern

The edges are `Fin N ⊆ ℤ`, with independent errors of rate `p` (`faultWeight`). Window `i` is
`[i W, (i+1) W)` with `W = 2 (R + B) + 3 n^l`; it holds the coarsened pattern shifted by
`i W + R + B + n^l`, an error-free zone of width `D` around it and error-free buffers of width `B`
at its ends. If, in some window, the pattern's edges are errors, the zone and buffers are
error-free, and the rest of the window (the background) has local partners and is decoded alone
by time `T`, then the decoder is not finished at time `t₀` with `4 t₀ + 2 n^K + 8 ≤ n^l`.

The probability of this event is bounded below by the second-order Bonferroni inequality, given a
lower bound `1 - ε` for the background event under the forced rates (`hBG`), which is not proved
here.
-/

open Finset

namespace LakeInf

variable {n : ℕ}

/-- The width of a window. -/
def width (n l R B : ℕ) : ℕ := 2 * (R + B) + 3 * n ^ l

/-- The offset of the pattern in window `i`. -/
def off (n l R B i : ℕ) : ℤ := (i * width n l R B + R + B + n ^ l : ℕ)

/-- The pattern of window `i`. -/
def patt (n K l R B i : ℕ) : Finset ℤ := shift (off n l R B i) (coarse n K l)

/-- The left end of window `i`. -/
def wl (n l R B i : ℕ) : ℤ := (i * width n l R B : ℕ)

/-- The right end of window `i`. -/
def wr (n l R B i : ℕ) : ℤ := ((i + 1) * width n l R B : ℕ)

/-- The error-free zone of window `i`: the edges of the window, not in the pattern, within
distance `D` of the pattern or within `B` of the ends of the window. -/
def zone (n K l R B D i : ℕ) : Finset ℤ :=
  (Ico (wl n l R B i) (wr n l R B i)).filter fun e => e ∉ patt n K l R B i ∧
    ((∃ g ∈ patt n K l R B i, |e - g| ≤ D) ∨ e < wl n l R B i + B ∨ wr n l R B i - B ≤ e)

/-- The edges of `Fin N` as integers. -/
def emb {N : ℕ} (Φ : Finset (Fin N)) : Finset ℤ :=
  Φ.map ⟨fun e : Fin N => ((e : ℕ) : ℤ), fun _ _ h => Fin.ext (Int.ofNat_inj.1 h)⟩

/-- The edges of `Fin N` in a set of integers. -/
def toLoc (N : ℕ) (X : Finset ℤ) : Finset (Fin N) := univ.filter fun e => ((e : ℕ) : ℤ) ∈ X

/-- The background of window `i`: the errors in the window outside the pattern. -/
def bg {N : ℕ} (n K l R B i : ℕ) (Φ : Finset (Fin N)) : Finset ℤ :=
  (emb Φ).filter fun e => wl n l R B i ≤ e ∧ e < wr n l R B i ∧ e ∉ patt n K l R B i

/-- The errors outside window `i`. -/
def outside {N : ℕ} (n l R B i : ℕ) (Φ : Finset (Fin N)) : Finset ℤ :=
  (emb Φ).filter fun e => ¬ (wl n l R B i ≤ e ∧ e < wr n l R B i)

theorem mem_emb {N : ℕ} {Φ : Finset (Fin N)} {e : ℤ} :
    e ∈ emb Φ ↔ ∃ x ∈ Φ, ((x : ℕ) : ℤ) = e := by
  simp only [emb, mem_map]
  rfl

theorem patt_bounds (hn : 5 ≤ n) {K l R B i : ℕ} (hK : 1 ≤ K) (hKl : K ≤ l) {e : ℤ}
    (he : e ∈ patt n K l R B i) :
    wl n l R B i + R + B ≤ e ∧ e + R + B < wr n l R B i := by
  rw [patt, mem_shift] at he
  have := coarse_subset hn hK hKl he
  unfold wl wr off width at *
  push_cast at *
  constructor <;> nlinarith [this.1, this.2]

theorem mem_toLoc {N : ℕ} {X : Finset ℤ} {x : Fin N} : x ∈ toLoc N X ↔ ((x : ℕ) : ℤ) ∈ X := by
  simp [toLoc]

theorem wl_nonneg {l R B i : ℕ} : 0 ≤ wl n l R B i := by unfold wl; positivity

theorem wr_le {N l R B i : ℕ} (hN : (i + 1) * width n l R B ≤ N) : wr n l R B i ≤ N := by
  unfold wr; exact_mod_cast hN

/-- An integer of `[0, N)` comes from an edge of `Fin N`. -/
theorem exists_fin {N : ℕ} {e : ℤ} (h0 : 0 ≤ e) (hN : e < N) : ∃ x : Fin N, ((x : ℕ) : ℤ) = e :=
  ⟨⟨e.toNat, by omega⟩, by simp [Int.toNat_of_nonneg h0]⟩

/-- **The window event implies that the decoder is not finished.** -/
theorem not_decoded_of_window (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D T i : ℕ} {s : ℤ} (hN : (i + 1) * width n l R B ≤ N) {Φ : Finset (Fin N)}
    (hS : toLoc N (patt n K l R B i) ⊆ Φ) (hZ : Disjoint (toLoc N (zone n K l R B D i)) Φ)
    (hsl : ∀ t < T, HasPartner (step^[t] (bg n K l R B i Φ)) s)
    (hdec : anyons (step^[T] (bg n K l R B i Φ)) = ∅) (hTK : T ≤ tau n K) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D + 1) (hD2 : s + 2 * T + 3 ≤ D + 1)
    (hB : s + 2 * T + 3 ≤ B + 1) (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) :
    anyons (step^[t] (emb Φ)) ≠ ∅ := by
  have hwl := wl_nonneg (n := n) (l := l) (R := R) (B := B) (i := i)
  have hwr := wr_le (n := n) hN
  have hpb := fun {e : ℤ} (he : e ∈ patt n K l R B i) => patt_bounds hn hK hKl.le he
  -- the errors of the window's zone are absent
  have hzone : ∀ e ∈ emb Φ, e ∉ zone n K l R B D i := by
    intro e he hz
    obtain ⟨x, hx, rfl⟩ := mem_emb.1 he
    exact disjoint_left.1 hZ (mem_toLoc.2 hz) hx
  -- the decomposition
  have hsplit : emb Φ = patt n K l R B i ∪ bg n K l R B i Φ ∪ outside n l R B i Φ := by
    ext e
    simp only [mem_union, bg, outside, mem_filter]
    constructor
    · intro he
      by_cases hw : wl n l R B i ≤ e ∧ e < wr n l R B i
      · by_cases hp : e ∈ patt n K l R B i
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr ⟨he, hw.1, hw.2, hp⟩)
      · exact Or.inr ⟨he, hw⟩
    · rintro ((hp | ⟨he, -⟩) | ⟨he, -⟩)
      · obtain ⟨h1, h2⟩ := hpb hp
        obtain ⟨x, hx⟩ := exists_fin (N := N) (e := e) (by omega) (by omega)
        exact mem_emb.2 ⟨x, hS (mem_toLoc.2 (hx ▸ hp)), hx⟩
      · exact he
      · exact he
  have hPG : FarApart (patt n K l R B i) (bg n K l R B i Φ) (D + 1) := by
    intro e he f hf
    simp only [bg, mem_filter] at hf
    by_contra hc
    push Not at hc
    apply hzone f hf.1
    simp only [zone, mem_filter, mem_Ico]
    refine ⟨⟨hf.2.1, hf.2.2.1⟩, hf.2.2.2, Or.inl ⟨e, he, ?_⟩⟩
    rw [abs_sub_comm]; omega
  have hGO : FarApart (bg n K l R B i Φ) (outside n l R B i Φ) (B + 1) := by
    intro e he f hf
    simp only [bg, outside, mem_filter] at he hf
    have hnz := hzone e he.1
    simp only [zone, mem_filter, mem_Ico, not_and, not_or] at hnz
    have hnz' := hnz ⟨he.2.1, he.2.2.1⟩ he.2.2.2
    have h1 := hnz'.2.1
    have h2 := hnz'.2.2
    rcases abs_cases (e - f) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  have hPO : FarApart (patt n K l R B i) (outside n l R B i Φ) (R + B) := by
    intro e he f hf
    simp only [outside, mem_filter] at hf
    obtain ⟨h1, h2⟩ := hpb he
    rcases abs_cases (e - f) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  rw [hsplit]
  exact slow_with_background_shift hn hK hKl _ hTK hPG hPO hGO hsl hdec hs0 hD1 hD2 hB hR ht

/-- The edges of window `i` forced to be errors. -/
def Sw (N n K l R B i : ℕ) : Finset (Fin N) := toLoc N (patt n K l R B i)

/-- The edges of window `i` forced to be error-free. -/
def Zw (N n K l R B D i : ℕ) : Finset (Fin N) := toLoc N (zone n K l R B D i)

/-- The background event of window `i`. -/
def BGw {N : ℕ} (n K l R B T i : ℕ) (s : ℤ) (Φ : Finset (Fin N)) : Prop :=
  (∀ t < T, HasPartner (step^[t] (bg n K l R B i Φ)) s) ∧
    anyons (step^[T] (bg n K l R B i Φ)) = ∅

theorem mem_window_of_Sw (hn : 5 ≤ n) {N K l R B i : ℕ} (hK : 1 ≤ K) (hKl : K ≤ l)
    {x : Fin N} (hx : x ∈ Sw N n K l R B i) :
    wl n l R B i ≤ ((x : ℕ) : ℤ) ∧ ((x : ℕ) : ℤ) < wr n l R B i := by
  have := patt_bounds hn hK hKl (mem_toLoc.1 hx)
  constructor <;> omega

theorem mem_window_of_Zw {N K l R B D i : ℕ} {x : Fin N} (hx : x ∈ Zw N n K l R B D i) :
    wl n l R B i ≤ ((x : ℕ) : ℤ) ∧ ((x : ℕ) : ℤ) < wr n l R B i := by
  have := mem_toLoc.1 hx
  simp only [zone, mem_filter, mem_Ico] at this
  exact this.1

theorem disjoint_Sw_Zw {N K l R B D i : ℕ} : Disjoint (Sw N n K l R B i) (Zw N n K l R B D i) := by
  rw [disjoint_left]
  intro x hS hZ
  have := mem_toLoc.1 hZ
  simp only [zone, mem_filter] at this
  exact this.2.1 (mem_toLoc.1 hS)

theorem wr_le_wl {l R B i j : ℕ} (hij : i < j) : wr n l R B i ≤ wl n l R B j := by
  unfold wr wl
  have : (i + 1) * width n l R B ≤ j * width n l R B := Nat.mul_le_mul_right _ hij
  exact_mod_cast this

/-- Sets of locations in different windows are disjoint. -/
theorem disjoint_windows {N l R B i j : ℕ} (hij : i ≠ j) {X Y : Finset (Fin N)}
    (hX : ∀ x ∈ X, wl n l R B i ≤ ((x : ℕ) : ℤ) ∧ ((x : ℕ) : ℤ) < wr n l R B i)
    (hY : ∀ x ∈ Y, wl n l R B j ≤ ((x : ℕ) : ℤ) ∧ ((x : ℕ) : ℤ) < wr n l R B j) :
    Disjoint X Y := by
  rw [disjoint_left]
  intro x hxX hxY
  have h1 := hX x hxX
  have h2 := hY x hxY
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := wr_le_wl (n := n) (l := l) (R := R) (B := B) h; omega
  · have := wr_le_wl (n := n) (l := l) (R := R) (B := B) h; omega

/-- **Under independent noise, the decoder is slow with probability at least
`Σ f_i (1 - ε) - Σ_{i<j} f_i f_j`**, where `f_i` is the probability that window `i` has the
coarsened pattern and empty zones, and `1 - ε` bounds the background event under the forced rates
(`hBG`). -/
theorem prob_not_decoded (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D T m : ℕ} {s : ℤ} (hmN : m * width n l R B ≤ N) (hTK : T ≤ tau n K) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D + 1) (hD2 : s + 2 * T + 3 ≤ D + 1)
    (hB : s + 2 * T + 3 ≤ B + 1) (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [∀ i, DecidablePred (BGw (N := N) n K l R B T i s)]
    (hBG : ∀ i < m, 1 - ε ≤ ∑ Φ with BGw n K l R B T i s Φ,
      faultWeight (force (fun _ : Fin N => p) (Sw N n K l R B i) (Zw N n K l R B D i)) Φ) :
    ∑ i ∈ range m, (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p)) *
        (1 - ε) -
      ∑ j ∈ range m, ∑ i ∈ range j,
        ((∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p))) *
          ((∏ _x ∈ Sw N n K l R B j, p) * (∏ _x ∈ Zw N n K l R B D j, (1 - p))) ≤
      ∑ Φ with anyons (step^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ := by
  classical
  set w := faultWeight (fun _ : Fin N => p)
  have hw : ∀ Φ, 0 ≤ w Φ := faultWeight_nonneg (fun _ => hp0) (fun _ => hp1)
  set F : ℕ → Finset (Fin N) → Prop := fun i Φ =>
    Sw N n K l R B i ⊆ Φ ∧ Disjoint (Zw N n K l R B D i) Φ
  set A : ℕ → Finset (Fin N) → Prop := fun i Φ => F i Φ ∧ BGw n K l R B T i s Φ
  set f : ℕ → ℝ := fun i => (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p))
  have hf0 : ∀ i, 0 ≤ f i := fun i => mul_nonneg (prod_nonneg fun _ _ => hp0)
    (prod_nonneg fun _ _ => sub_nonneg.2 hp1)
  -- the events imply slowness
  have hmono : ∑ Φ with ∃ i < m, A i Φ, w Φ ≤
      ∑ Φ with anyons (step^[t] (emb Φ)) ≠ ∅, w Φ := by
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) (fun Φ _ _ => hw Φ)
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    obtain ⟨i, hi, ⟨hS, hZ⟩, hsl, hdec⟩ := hΦ
    have hN : (i + 1) * width n l R B ≤ N := (Nat.mul_le_mul_right _ hi).trans hmN
    exact not_decoded_of_window hn hK hKl hN hS hZ hsl hdec hTK hs0 hD1 hD2 hB hR ht
  -- one window
  have hone : ∀ i < m, f i * (1 - ε) ≤ ∑ Φ with A i Φ, w Φ := by
    intro i hi
    have := sum_faultWeight_forced_and (fun _ : Fin N => p) (disjoint_Sw_Zw (n := n) (K := K)
      (l := l) (R := R) (B := B) (D := D) (i := i)) (BGw n K l R B T i s)
    simp only [A, F]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hBG i hi) (hf0 i)
  -- two windows
  have htwo : ∀ j < m, ∀ i < j, ∑ Φ with A i Φ ∧ A j Φ, w Φ ≤ f i * f j := by
    intro j hj i hij
    have hSi := fun x (hx : x ∈ Sw N n K l R B i) => mem_window_of_Sw hn hK hKl.le hx
    have hSj := fun x (hx : x ∈ Sw N n K l R B j) => mem_window_of_Sw hn hK hKl.le hx
    have hZi := fun x (hx : x ∈ Zw N n K l R B D i) => mem_window_of_Zw hx
    have hZj := fun x (hx : x ∈ Zw N n K l R B D j) => mem_window_of_Zw hx
    have hne : i ≠ j := by omega
    have dSS := disjoint_windows hne hSi hSj
    have dZZ := disjoint_windows hne hZi hZj
    have dSZ : Disjoint (Sw N n K l R B i ∪ Sw N n K l R B j)
        (Zw N n K l R B D i ∪ Zw N n K l R B D j) := by
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨disjoint_Sw_Zw, disjoint_windows hne hSi hZj⟩,
        ⟨disjoint_windows hne.symm hSj hZi, disjoint_Sw_Zw⟩⟩
    calc ∑ Φ with A i Φ ∧ A j Φ, w Φ
        ≤ ∑ Φ with (Sw N n K l R B i ∪ Sw N n K l R B j) ⊆ Φ ∧
            Disjoint (Zw N n K l R B D i ∪ Zw N n K l R B D j) Φ, w Φ := by
          refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) (fun Φ _ _ => hw Φ)
          simp only [mem_filter, mem_univ, true_and, A, F] at hΦ ⊢
          exact ⟨union_subset hΦ.1.1.1 hΦ.2.1.1, disjoint_union_left.2 ⟨hΦ.1.1.2, hΦ.2.1.2⟩⟩
      _ = f i * f j := by
          rw [sum_faultWeight_forced _ dSZ, prod_union dSS, prod_union dZZ]
          simp only [f]; ring
  have hbon := sum_exists_ge_bonferroni m A w hw
  calc ∑ i ∈ range m, f i * (1 - ε) - ∑ j ∈ range m, ∑ i ∈ range j, f i * f j
      ≤ ∑ i ∈ range m, (∑ Φ with A i Φ, w Φ) -
          ∑ j ∈ range m, ∑ i ∈ range j, ∑ Φ with A i Φ ∧ A j Φ, w Φ := by
        refine sub_le_sub (sum_le_sum fun i hi => hone i (mem_range.1 hi))
          (sum_le_sum fun j hj => sum_le_sum fun i hi => htwo j (mem_range.1 hj) i
            (mem_range.1 hi))
    _ ≤ ∑ Φ with ∃ i < m, A i Φ, w Φ := hbon
    _ ≤ _ := hmono

theorem card_toLoc {N : ℕ} {X : Finset ℤ} (hX : ∀ e ∈ X, 0 ≤ e ∧ e < N) :
    (toLoc N X).card = X.card := by
  refine card_bij (s := toLoc N X) (t := X) (fun (x : Fin N) _ => ((x : ℕ) : ℤ)) ?_ ?_ ?_
  · intro x hx; exact mem_toLoc.1 hx
  · intro a _ b _ h; exact Fin.ext (Int.ofNat_inj.1 h)
  · intro e he
    obtain ⟨x, hx⟩ := exists_fin (hX e he).1 (hX e he).2
    exact ⟨x, mem_toLoc.2 (hx ▸ he), hx⟩

theorem card_shift (c : ℤ) (X : Finset ℤ) : (shift c X).card = X.card := card_map _

theorem off_eq {l R B i : ℕ} : off n l R B i = wl n l R B i + off n l R B 0 := by
  unfold off wl; push_cast; ring

theorem patt_eq_shift {K l R B i : ℕ} :
    patt n K l R B i = shift (wl n l R B i) (patt n K l R B 0) := by
  rw [patt, patt, shift_shift, off_eq]

theorem zone_eq_shift {K l R B D i : ℕ} :
    zone n K l R B D i = shift (wl n l R B i) (zone n K l R B D 0) := by
  have hwl : wl n l R B 0 = 0 := by simp [wl]
  have hwr : wr n l R B i = wl n l R B i + wr n l R B 0 := by unfold wr wl; push_cast; ring
  ext e
  rw [mem_shift]
  simp only [zone, mem_filter, mem_Ico, hwr, hwl, patt_eq_shift (i := i), mem_shift]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨by omega, by omega⟩, h3, ?_⟩
    rcases h4 with ⟨g, hg, hge⟩ | h4 | h4
    · refine Or.inl ⟨g - wl n l R B i, hg, ?_⟩
      rwa [show e - wl n l R B i - (g - wl n l R B i) = e - g by ring]
    · right; left; omega
    · right; right; omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨by omega, by omega⟩, h3, ?_⟩
    rcases h4 with ⟨g, hg, hge⟩ | h4 | h4
    · refine Or.inl ⟨g + wl n l R B i, by simpa using hg, ?_⟩
      rwa [show e - (g + wl n l R B i) = e - wl n l R B i - g by ring]
    · right; left; omega
    · right; right; omega

theorem card_Sw (hn : 5 ≤ n) {N K l R B i : ℕ} (hK : 1 ≤ K) (hKl : K ≤ l)
    (hN : (i + 1) * width n l R B ≤ N) : (Sw N n K l R B i).card = (coarse n K l).card := by
  have hwl := wl_nonneg (n := n) (l := l) (R := R) (B := B) (i := i)
  have hwr := wr_le (n := n) hN
  rw [Sw, card_toLoc (fun e he => by have := patt_bounds hn hK hKl he; constructor <;> omega),
    patt, card_shift]

theorem card_Zw {N K l R B D i : ℕ} (hN : (i + 1) * width n l R B ≤ N) :
    (Zw N n K l R B D i).card = (zone n K l R B D 0).card := by
  have hwl := wl_nonneg (n := n) (l := l) (R := R) (B := B) (i := i)
  have hwr := wr_le (n := n) hN
  rw [Zw, card_toLoc (fun e he => by
    simp only [zone, mem_filter, mem_Ico] at he; constructor <;> omega), zone_eq_shift,
    card_shift]

/-- **The decoder is slow with probability at least `1/4`** when the expected number `m f` of
windows holding the pattern lies in `[1/2, 1]` and the background event fails with probability at
most `1/4`. Here `f = p^{|coarse|} (1-p)^{|zone|}`. -/
theorem prob_not_decoded_ge (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D T m : ℕ} {s : ℤ} (hmN : m * width n l R B ≤ N) (hTK : T ≤ tau n K) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D + 1) (hD2 : s + 2 * T + 3 ≤ D + 1)
    (hB : s + 2 * T + 3 ≤ B + 1) (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [∀ i, DecidablePred (BGw (N := N) n K l R B T i s)]
    (hBG : ∀ i < m, 1 - ε ≤ ∑ Φ with BGw n K l R B T i s Φ,
      faultWeight (force (fun _ : Fin N => p) (Sw N n K l R B i) (Zw N n K l R B D i)) Φ)
    (hε : ε ≤ 1 / 4)
    (hmf : 1 / 2 ≤ m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ∧
      m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ≤ 1) :
    1 / 4 ≤ ∑ Φ with anyons (step^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ := by
  refine le_trans ?_ (prob_not_decoded hn hK hKl hmN hTK hs0 hD1 hD2 hB hR ht hp0 hp1 hBG)
  set f := p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card
  have hfi : ∀ i < m, (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p)) = f := by
    intro i hi
    have hN : (i + 1) * width n l R B ≤ N := (Nat.mul_le_mul_right _ hi).trans hmN
    rw [prod_const, prod_const, card_Sw hn hK hKl.le hN, card_Zw hN]
  have h1 : ∑ i ∈ range m, (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p)) *
      (1 - ε) = m * f * (1 - ε) := by
    rw [sum_congr rfl fun i hi => by rw [hfi i (mem_range.1 hi)], sum_const, card_range,
      nsmul_eq_mul]
    ring
  have h2 : ∑ j ∈ range m, ∑ i ∈ range j,
      ((∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p))) *
        ((∏ _x ∈ Sw N n K l R B j, p) * (∏ _x ∈ Zw N n K l R B D j, (1 - p))) =
      (∑ j ∈ range m, (j : ℝ)) * f ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_congr rfl fun i hi => by
      rw [hfi i (by have := mem_range.1 hi; have := mem_range.1 hj; omega),
        hfi j (mem_range.1 hj)], sum_const, card_range, nsmul_eq_mul]
    ring
  have hgauss : ∀ m : ℕ, (∑ j ∈ range m, (j : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring
  rw [h1, h2]
  have hf0 : 0 ≤ f := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)
  set x := (m : ℝ) * f
  have hsum : (∑ j ∈ range m, (j : ℝ)) * f ^ 2 ≤ x ^ 2 / 2 := by
    have : (∑ j ∈ range m, (j : ℝ)) = (m : ℝ) * (m - 1) / 2 := by linarith [hgauss m]
    rw [this]
    nlinarith [sq_nonneg f, hf0]
  nlinarith [hmf.1, hmf.2]

end LakeInf
