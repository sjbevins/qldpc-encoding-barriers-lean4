module

public import QLDPCEncodingBarriers.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit false

/-!
# Pillar 2: Finite-Depth Encoding Uncertainty & Grouped-Butterfly Bottleneck

Complete proofs of:
* `QLDPCEncodingBarriers.encoding_uncertainty_capped`
* `QLDPCEncodingBarriers.encoding_uncertainty_uncapped`
* `QLDPCEncodingBarriers.encoding_uncertainty_two_cut`
* `QLDPCEncodingBarriers.grouped_butterfly_bottleneck`
* `QLDPCEncodingBarriers.grouped_butterfly_classical_bottleneck`
-/
@[expose] public section
namespace QLDPCEncodingBarriers
open Matrix
open scoped ComplexOrder
noncomputable section

/-! ## Light-Cone Structure & Layer Recurrences -/

private lemma foldr_stepGate_mem {N : ℕ} (gs : List (Fin N × Fin N))
    (hnd : (gs.flatMap fun p => [p.1, p.2]).Nodup) (S : Finset (Fin N)) (w : Fin N) :
    w ∈ gs.foldr stepGate S ↔ w ∈ S ∨ ∃ p ∈ gs, (w = p.1 ∨ w = p.2) ∧ (p.1 ∈ S ∨ p.2 ∈ S) := by
  induction gs generalizing w with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨_hne12, hp1⟩, hp2, hrest⟩
    have hp1_iff : p.1 ∈ rest.foldr stepGate S ↔ p.1 ∈ S := by
      rw [ih hrest p.1]
      constructor
      · rintro (h | ⟨q, hq, heq, _⟩)
        · exact h
        · exfalso; exact hp1 (List.mem_flatMap.mpr ⟨q, hq, by simpa using heq⟩)
      · exact Or.inl
    have hp2_iff : p.2 ∈ rest.foldr stepGate S ↔ p.2 ∈ S := by
      rw [ih hrest p.2]
      constructor
      · rintro (h | ⟨q, hq, heq, _⟩)
        · exact h
        · exfalso; exact hp2 (List.mem_flatMap.mpr ⟨q, hq, by simpa using heq⟩)
      · exact Or.inl
    simp only [List.foldr_cons, stepGate]
    by_cases hpS : p.1 ∈ S ∨ p.2 ∈ S
    · have hpR : p.1 ∈ rest.foldr stepGate S ∨ p.2 ∈ rest.foldr stepGate S :=
        hpS.elim (fun h => Or.inl (hp1_iff.mpr h)) (fun h => Or.inr (hp2_iff.mpr h))
      rw [ite_eq_left hpR, Finset.mem_insert, Finset.mem_insert, ih hrest w]
      constructor
      · rintro (rfl | rfl | hS | ⟨q, hq, hw, hqS⟩)
        · exact Or.inr ⟨p, List.mem_cons_self .., Or.inl rfl, hpS⟩
        · exact Or.inr ⟨p, List.mem_cons_self .., Or.inr rfl, hpS⟩
        · exact Or.inl hS
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hw, hqS⟩
      · rintro (hS | ⟨q, hq, hw, hqS⟩)
        · exact Or.inr (Or.inr (Or.inl hS))
        · rcases List.mem_cons.mp hq with rfl | hqr
          · exact hw.elim Or.inl (Or.inr ∘ Or.inl)
          · exact Or.inr (Or.inr (Or.inr ⟨q, hqr, hw, hqS⟩))
    · have hpR : ¬ (p.1 ∈ rest.foldr stepGate S ∨ p.2 ∈ rest.foldr stepGate S) := by
        rintro (h | h); exact hpS (Or.inl (hp1_iff.mp h)); exact hpS (Or.inr (hp2_iff.mp h))
      rw [ite_eq_right hpR, ih hrest w]
      constructor
      · rintro (hS | ⟨q, hq, hw, hqS⟩)
        · exact Or.inl hS
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hw, hqS⟩
      · rintro (hS | ⟨q, hq, hw, hqS⟩)
        · exact Or.inl hS
        · rcases List.mem_cons.mp hq with rfl | hqr
          · exact absurd hqS hpS
          · exact Or.inr ⟨q, hqr, hw, hqS⟩

private lemma stepLayer_mem {N : ℕ} (L : EntanglingLayer N) (S : Finset (Fin N)) (w : Fin N) :
    w ∈ stepLayer L S ↔ w ∈ S ∨ ∃ p ∈ L.gates, (w = p.1 ∨ w = p.2) ∧ (p.1 ∈ S ∨ p.2 ∈ S) :=
  foldr_stepGate_mem L.gates L.nodup S w

private lemma subset_stepLayer {N : ℕ} (L : EntanglingLayer N) (S : Finset (Fin N)) :
    S ⊆ stepLayer L S := fun w hw => (stepLayer_mem L S w).mpr (Or.inl hw)

private lemma nodup_gate_unique {N : ℕ} (gs : List (Fin N × Fin N))
    (hnd : (gs.flatMap fun x => [x.1, x.2]).Nodup) {w : Fin N}
    {p q : Fin N × Fin N} (hp : p ∈ gs) (hq : q ∈ gs)
    (hwp : w = p.1 ∨ w = p.2) (hwq : w = q.1 ∨ w = q.2) : q = p := by
  induction gs with
  | nil => simp at hp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp hp with rfl | hpr <;>
      rcases List.mem_cons.mp hq with rfl | hqr
    · rfl
    · exfalso
      have hm : w ∈ rs.flatMap fun x => [x.1, x.2] :=
        List.mem_flatMap.mpr ⟨q, hqr, by simpa using hwq⟩
      rcases hwp with rfl | rfl
      · exact hnd.1.2 hm
      · exact hnd.2.1 hm
    · exfalso
      have hm : w ∈ rs.flatMap fun x => [x.1, x.2] :=
        List.mem_flatMap.mpr ⟨p, hpr, by simpa using hwp⟩
      rcases hwq with rfl | rfl
      · exact hnd.1.2 hm
      · exact hnd.2.1 hm
    · exact ih hnd.2.2 hpr hqr

private lemma stepLayer_gate_pair {N : ℕ} (L : EntanglingLayer N) (S : Finset (Fin N))
    {p : Fin N × Fin N} (hp : p ∈ L.gates) {w : Fin N} (hw : w = p.1 ∨ w = p.2) :
    w ∈ stepLayer L S ↔ p.1 ∈ S ∨ p.2 ∈ S := by
  rw [stepLayer_mem]
  constructor
  · rintro (hS | ⟨q, hq, hwq, hqS⟩)
    · exact hw.elim (fun h => Or.inl (h ▸ hS)) (fun h => Or.inr (h ▸ hS))
    · rw [nodup_gate_unique L.gates L.nodup hp hq hw hwq] at hqS; exact hqS
  · exact fun hpS => Or.inr ⟨p, hp, hw, hpS⟩

private lemma stepLayer_untouched {N : ℕ} (L : EntanglingLayer N) (S : Finset (Fin N))
    {w : Fin N} (hw : ∀ p ∈ L.gates, w ≠ p.1 ∧ w ≠ p.2) :
    w ∈ stepLayer L S ↔ w ∈ S := by
  rw [stepLayer_mem]
  constructor
  · rintro (h | ⟨p, hp, hwp, _⟩)
    · exact h
    · exfalso; rcases hwp with rfl | rfl
      · exact (hw p hp).1 rfl
      · exact (hw p hp).2 rfl
  · exact Or.inl

private lemma stepLayer_symm_iff {N : ℕ} (L : EntanglingLayer N) (S T : Finset (Fin N)) :
    (∃ w', w' ∈ stepLayer L S ∧ w' ∈ T) ↔ (∃ w, w ∈ S ∧ w ∈ stepLayer L T) := by
  constructor
  · rintro ⟨w', hw', hwT⟩
    rcases (stepLayer_mem L S w').mp hw' with hS | ⟨p, hp, hw'p, hpS⟩
    · exact ⟨w', hS, subset_stepLayer L T hwT⟩
    · rcases hpS with h1 | h2
      · exact ⟨p.1, h1, (stepLayer_mem L T p.1).mpr
          (Or.inr ⟨p, hp, Or.inl rfl, hw'p.elim (fun h => Or.inl (h ▸ hwT)) (fun h => Or.inr (h ▸ hwT))⟩)⟩
      · exact ⟨p.2, h2, (stepLayer_mem L T p.2).mpr
          (Or.inr ⟨p, hp, Or.inr rfl, hw'p.elim (fun h => Or.inl (h ▸ hwT)) (fun h => Or.inr (h ▸ hwT))⟩)⟩
  · rintro ⟨w, hwS, hw⟩
    rcases (stepLayer_mem L T w).mp hw with hT | ⟨p, hp, hwp, hpT⟩
    · exact ⟨w, subset_stepLayer L S hwS, hT⟩
    · rcases hpT with h1 | h2
      · exact ⟨p.1, (stepLayer_mem L S p.1).mpr
          (Or.inr ⟨p, hp, Or.inl rfl, hwp.elim (fun h => Or.inl (h ▸ hwS)) (fun h => Or.inr (h ▸ hwS))⟩), h1⟩
      · exact ⟨p.2, (stepLayer_mem L S p.2).mpr
          (Or.inr ⟨p, hp, Or.inr rfl, hwp.elim (fun h => Or.inl (h ▸ hwS)) (fun h => Or.inr (h ▸ hwS))⟩), h2⟩

private lemma layer_card_sum_le {N : ℕ} {α : Type*} [DecidableEq α]
    (L : EntanglingLayer N) (A A' : Fin N → Finset α) (cap : ℕ)
    (hgate : ∀ p ∈ L.gates, A' p.1 = A p.1 ∪ A p.2 ∧ A' p.2 = A p.1 ∪ A p.2)
    (hfix : ∀ w, (∀ p ∈ L.gates, w ≠ p.1 ∧ w ≠ p.2) → A' w = A w)
    (hcap : ∀ w, (A' w).card ≤ cap) :
    ∑ w : Fin N, (A' w).card ≤ ∑ w : Fin N, (A w).card + cap * L.gates.length := by
  let touched : List (Fin N) := L.gates.flatMap fun p => [p.1, p.2]
  have hnd : touched.Nodup := L.nodup
  let T : Finset (Fin N) := touched.toFinset
  have hsplit' : ∑ w : Fin N, (A' w).card =
      ∑ w ∈ T, (A' w).card + ∑ w ∈ Tᶜ, (A' w).card := (Finset.sum_add_sum_compl T _).symm
  have hsplit : ∑ w : Fin N, (A w).card =
      ∑ w ∈ T, (A w).card + ∑ w ∈ Tᶜ, (A w).card := (Finset.sum_add_sum_compl T _).symm
  have hcompl : ∑ w ∈ Tᶜ, (A' w).card = ∑ w ∈ Tᶜ, (A w).card := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hnot : w ∉ touched := by simpa [T] using hw
    rw [hfix w fun p hp => ⟨fun h1 => hnot (List.mem_flatMap.mpr ⟨p, hp, by simp [h1]⟩),
      fun h2 => hnot (List.mem_flatMap.mpr ⟨p, hp, by simp [h2]⟩)⟩]
  have hT_eq : ∀ (f : Fin N → ℕ), ∑ w ∈ T, f w = (touched.map f).sum := fun f =>
    List.sum_toFinset f hnd
  have hpair : ∀ (gs : List (Fin N × Fin N)), (∀ p ∈ gs, p ∈ L.gates) →
      ((gs.flatMap fun p => [p.1, p.2]).map fun w => (A' w).card).sum ≤
      ((gs.flatMap fun p => [p.1, p.2]).map fun w => (A w).card).sum + cap * gs.length := by
    intro gs hgs
    induction gs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.sum_cons, List.length_cons]
      have ⟨h1, h2⟩ := hgate p (hgs p (List.mem_cons_self ..))
      have hunion := Finset.card_union_add_card_inter (A p.1) (A p.2)
      have hcap_p : (A p.1 ∪ A p.2).card ≤ cap := h1 ▸ hcap p.1
      have hstep : (A' p.1).card + (A' p.2).card ≤ (A p.1).card + (A p.2).card + cap := by
        rw [h1, h2]; omega
      have hrest := ih (fun q hq => hgs q (List.mem_cons_of_mem _ hq))
      rw [Nat.mul_succ]; omega
  have hT_le : (touched.map fun w => (A' w).card).sum ≤
      (touched.map fun w => (A w).card).sum + cap * L.gates.length :=
    hpair L.gates (fun _ h => h)
  rw [hsplit', hsplit, hcompl, hT_eq, hT_eq]; omega

private def fwdAt {N : ℕ} (C : List (EntanglingLayer N)) (m : ℕ) (j : Fin N) : Finset (Fin N) :=
  (C.take m).foldl (fun S L => stepLayer L S) {j}

private def bwdAt {N : ℕ} (C : List (EntanglingLayer N)) (m : ℕ) (o : Fin N) : Finset (Fin N) :=
  (C.drop m).foldr (fun L S => stepLayer L S) {o}

private lemma fwdAt_zero {N : ℕ} (C : List (EntanglingLayer N)) (j : Fin N) :
    fwdAt C 0 j = {j} := rfl

private lemma fwdAt_end {N : ℕ} (C : List (EntanglingLayer N)) (j : Fin N) :
    fwdAt C C.length j = forwardCone C j := by
  unfold fwdAt forwardCone; rw [List.take_length]

private lemma fwdAt_succ {N : ℕ} (C : List (EntanglingLayer N)) {m : ℕ} (hm : m < C.length)
    (j : Fin N) : fwdAt C (m + 1) j = stepLayer C[m] (fwdAt C m j) := by
  unfold fwdAt
  rw [List.take_succ_eq_append_getElem hm, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma bwdAt_end {N : ℕ} (C : List (EntanglingLayer N)) (o : Fin N) :
    bwdAt C C.length o = {o} := by
  unfold bwdAt; rw [List.drop_eq_nil_of_le le_rfl, List.foldr_nil]

private lemma bwdAt_step {N : ℕ} (C : List (EntanglingLayer N)) {m : ℕ} (hm : m < C.length)
    (o : Fin N) : bwdAt C m o = stepLayer C[m] (bwdAt C (m + 1) o) := by
  unfold bwdAt; rw [List.drop_eq_getElem_cons hm, List.foldr_cons]

private lemma fwdAt_mem_self {N : ℕ} (C : List (EntanglingLayer N)) {m : ℕ} (hm : m ≤ C.length)
    (j : Fin N) : j ∈ fwdAt C m j := by
  induction m with
  | zero => simp [fwdAt]
  | succ m ih =>
    rw [fwdAt_succ C (by omega)]
    exact subset_stepLayer _ _ (ih (by omega))

private lemma card_stepLayer_le_two_mul {N : ℕ} (L : EntanglingLayer N) (S : Finset (Fin N)) :
    (stepLayer L S).card ≤ 2 * S.card := by
  let nbr : Fin N → Finset (Fin N) := fun u =>
    if h : ∃ p ∈ L.gates, u = p.1 ∨ u = p.2 then
      let p := Classical.choose h
      {p.1, p.2}
    else {u}
  have hsub : stepLayer L S ⊆ S.biUnion nbr := by
    intro w hw
    rcases (stepLayer_mem L S w).mp hw with hS | ⟨p, hp, hwp, hpS⟩
    · refine Finset.mem_biUnion.mpr ⟨w, hS, ?_⟩
      by_cases hex : ∃ q ∈ L.gates, w = q.1 ∨ w = q.2
      · have hnbr_eq : nbr w = {(Classical.choose hex).1, (Classical.choose hex).2} := dite_eq_left hex
        rw [hnbr_eq]
        rcases (Classical.choose_spec hex).2 with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2))
      · have hnbr_eq : nbr w = {w} := dite_eq_right hex
        rw [hnbr_eq]; exact Finset.mem_singleton_self w
    · rcases hpS with h1 | h2
      · refine Finset.mem_biUnion.mpr ⟨p.1, h1, ?_⟩
        have hex : ∃ q ∈ L.gates, p.1 = q.1 ∨ p.1 = q.2 := ⟨p, hp, Or.inl rfl⟩
        have hnbr_eq : nbr p.1 = {(Classical.choose hex).1, (Classical.choose hex).2} := dite_eq_left hex
        have hspec := Classical.choose_spec hex
        have heq := nodup_gate_unique L.gates L.nodup hspec.1 hp hspec.2 (Or.inl rfl)
        rw [hnbr_eq, ← heq]; rcases hwp with rfl | rfl <;> simp
      · refine Finset.mem_biUnion.mpr ⟨p.2, h2, ?_⟩
        have hex : ∃ q ∈ L.gates, p.2 = q.1 ∨ p.2 = q.2 := ⟨p, hp, Or.inr rfl⟩
        have hnbr_eq : nbr p.2 = {(Classical.choose hex).1, (Classical.choose hex).2} := dite_eq_left hex
        have hspec := Classical.choose_spec hex
        have heq := nodup_gate_unique L.gates L.nodup hspec.1 hp hspec.2 (Or.inr rfl)
        rw [hnbr_eq, ← heq]; rcases hwp with rfl | rfl <;> simp
  have hnbr : ∀ u : Fin N, (nbr u).card ≤ 2 := by
    intro u; simp only [nbr]; split_ifs
    · exact Finset.card_le_two
    · simp
  calc (stepLayer L S).card ≤ (S.biUnion nbr).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, (nbr u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum fun u _ => hnbr u
    _ = 2 * S.card := by simp [mul_comm]

private lemma card_fwdAt_le {N : ℕ} (C : List (EntanglingLayer N)) {m : ℕ} (hm : m ≤ C.length)
    (j : Fin N) : (fwdAt C m j).card ≤ 2 ^ m := by
  induction m with
  | zero => simp [fwdAt]
  | succ m ih =>
    rw [fwdAt_succ C (by omega)]
    calc (stepLayer C[m] (fwdAt C m j)).card ≤ 2 * (fwdAt C m j).card := card_stepLayer_le_two_mul _ _
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (m + 1) := by ring

private lemma cut_crossing {N : ℕ} (C : List (EntanglingLayer N)) {m : ℕ} (hm : m ≤ C.length)
    (j o : Fin N) :
    o ∈ forwardCone C j ↔ ∃ w : Fin N, w ∈ fwdAt C m j ∧ w ∈ bwdAt C m o := by
  have haux : ∀ k : ℕ, m + k ≤ C.length →
      ((∃ w : Fin N, w ∈ fwdAt C (m + k) j ∧ w ∈ bwdAt C (m + k) o) ↔
      (∃ w : Fin N, w ∈ fwdAt C m j ∧ w ∈ bwdAt C m o)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : m + k < C.length := by omega
      rw [show m + (k + 1) = (m + k) + 1 by omega, fwdAt_succ C hlt,
        stepLayer_symm_iff, ← bwdAt_step C hlt o, ih (by omega)]
  have h := haux (C.length - m) (by omega)
  rw [show m + (C.length - m) = C.length by omega, bwdAt_end, fwdAt_end] at h
  simpa only [Finset.mem_singleton, exists_eq_right] using h

private lemma card_fin_lt {N k : ℕ} (hkN : k ≤ N) :
    (Finset.univ.filter fun j : Fin N => j.val < k).card = k := by
  let f : Fin k ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkN⟩,
    fun a b h => Fin.ext (by have := congrArg Fin.val h; simpa using this)⟩
  have heq : (Finset.univ.filter fun j : Fin N => j.val < k) = Finset.univ.map f := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Layer gate count safely indexed by `ℕ`. -/
private def layerGates {N : ℕ} (C : List (EntanglingLayer N)) (t : ℕ) : ℕ :=
  if h : t < C.length then (C[t]'h).gates.length else 0

private lemma list_sum_eq_finset_Icc {N : ℕ} (L : List (EntanglingLayer N)) :
    (L.map (·.gates.length)).sum = ∑ t ∈ Finset.Icc 1 L.length, layerGates L (t - 1) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L x ih =>
    have hlen : (L ++ [x]).length = L.length + 1 := by simp
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih, hlen]
    have hIcc : Finset.Icc 1 (L.length + 1) = insert (L.length + 1) (Finset.Icc 1 L.length) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : L.length + 1 ∉ Finset.Icc 1 L.length),
      Nat.add_comm (layerGates (L ++ [x]) (L.length + 1 - 1))]
    refine congrArg₂ Nat.add ?_ ?_
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_Icc.mp ht
      have h1 : t - 1 < L.length := by omega
      have h2 : t - 1 < (L ++ [x]).length := by omega
      change (if h : t - 1 < L.length then (L[t - 1]'h).gates.length else 0) =
        (if h : t - 1 < (L ++ [x]).length then ((L ++ [x])[t - 1]'h).gates.length else 0)
      rw [dite_eq_left h1, dite_eq_left h2]
      exact (congrArg (fun l : EntanglingLayer N => l.gates.length)
        (List.getElem_append_left h1)).symm
    · have h2 : L.length < (L ++ [x]).length := by omega
      change x.gates.length =
        (if h : (L.length + 1) - 1 < (L ++ [x]).length then ((L ++ [x])[(L.length + 1) - 1]'h).gates.length else 0)
      have hsub : (L.length + 1) - 1 = L.length := Nat.add_sub_cancel _ _
      simp only [hsub, dite_eq_left h2]
      have hget : (L ++ [x])[L.length]'h2 = x := by
        rw [List.getElem_append_right le_rfl]; simp
      rw [hget]

private lemma list_sum_eq_finset_range {N : ℕ} (L : List (EntanglingLayer N)) :
    (L.map (·.gates.length)).sum = ∑ t ∈ Finset.range L.length, layerGates L t := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L x ih =>
    have hlen : (L ++ [x]).length = L.length + 1 := by simp
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih, hlen,
      Finset.sum_range_succ]
    refine congrArg₂ Nat.add ?_ ?_
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < L.length := Finset.mem_range.mp ht
      have h2 : t < (L ++ [x]).length := by omega
      change (if h : t < L.length then (L[t]'h).gates.length else 0) =
        (if h : t < (L ++ [x]).length then ((L ++ [x])[t]'h).gates.length else 0)
      rw [dite_eq_left ht', dite_eq_left h2]
      exact (congrArg (fun l : EntanglingLayer N => l.gates.length)
        (List.getElem_append_left ht')).symm
    · have h2 : L.length < (L ++ [x]).length := by omega
      change x.gates.length =
        (if h : L.length < (L ++ [x]).length then ((L ++ [x])[L.length]'h).gates.length else 0)
      rw [dite_eq_left h2]
      have hget : (L ++ [x])[L.length]'h2 = x := by
        rw [List.getElem_append_right le_rfl]; simp
      rw [hget]

/-- Unified light-cone cut summary. -/
private lemma lightcone_cuts {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N)
    (hcone : HasLightConeFloor C k n d) :
    let T := C.length
    let S : ℕ → ℝ := fun m => ∑ w : Fin N, ((Finset.univ.filter fun j : Fin N =>
      j.val < k ∧ w ∈ fwdAt C m j).card : ℝ)
    let F : ℕ → ℝ := fun m => ∑ w : Fin N, ((Finset.univ.filter fun o : Fin N =>
      o.val < n ∧ w ∈ bwdAt C m o).card : ℝ)
    S 0 = (k : ℝ) ∧ F T = (n : ℝ) ∧ d ≤ 2 ^ T ∧
    (∀ m ≤ T, (k : ℝ) ≤ S m) ∧
    (∀ m ≤ T, (k : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ (T - m) * S m) ∧
    (k : ℝ) * (d : ℝ) ≤ F 0 ∧
    (∀ m < T, S (m + 1) ≤ S m + min (k : ℝ) ((2 : ℝ) ^ (m + 1)) * (layerGates C m : ℝ)) ∧
    (∀ m < T, F m ≤ F (m + 1) + min (n : ℝ) ((2 : ℝ) ^ (T - m)) * (layerGates C m : ℝ)) := by
  intro T S F
  let bset : ℕ → Fin N → Finset (Fin N) := fun m w =>
    Finset.univ.filter fun j : Fin N => j.val < k ∧ w ∈ fwdAt C m j
  let fset : ℕ → Fin N → Finset (Fin N) := fun m w =>
    Finset.univ.filter fun o : Fin N => o.val < n ∧ w ∈ bwdAt C m o
  have hb_gate : ∀ m (hm : m < T) p (_hp : p ∈ (C[m]'hm).gates),
      bset (m + 1) p.1 = bset m p.1 ∪ bset m p.2 ∧
      bset (m + 1) p.2 = bset m p.1 ∪ bset m p.2 := by
    intro m hm p hp
    constructor <;> (ext j; simp only [bset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, fwdAt_succ C hm])
    · rw [stepLayer_gate_pair (C[m]'hm) _ hp (Or.inl rfl)]; tauto
    · rw [stepLayer_gate_pair (C[m]'hm) _ hp (Or.inr rfl)]; tauto
  have hb_fix : ∀ m (hm : m < T) w, (∀ p ∈ (C[m]'hm).gates, w ≠ p.1 ∧ w ≠ p.2) →
      bset (m + 1) w = bset m w := by
    intro m hm w hw; ext j
    simp only [bset, Finset.mem_filter, Finset.mem_univ, true_and, fwdAt_succ C hm,
      stepLayer_untouched (C[m]'hm) _ hw]
  have hb_cap : ∀ m ≤ T, ∀ w, (bset m w).card ≤ min k (2 ^ m) := by
    intro m hm w
    refine le_min ?_ ?_
    · calc (bset m w).card ≤ (Finset.univ.filter fun j : Fin N => j.val < k).card :=
            Finset.card_le_card (fun j hj => by simpa [bset] using (Finset.mem_filter.mp hj).2.1)
        _ = k := card_fin_lt (hkn.trans hnN)
    · induction m generalizing w with
      | zero =>
        have : (bset 0 w).card ≤ 1 := by
          calc (bset 0 w).card ≤ ({w} : Finset (Fin N)).card := by
                apply Finset.card_le_card; intro j hj
                simp [bset, fwdAt_zero] at hj; simp [hj.2]
            _ = 1 := Finset.card_singleton _
        simpa using this
      | succ m ih =>
        have hm' : m < T := by omega
        by_cases hex : ∃ p ∈ (C[m]'hm').gates, w = p.1 ∨ w = p.2
        · rcases hex with ⟨p, hp, hwp⟩
          have heq := hb_gate m hm' p hp
          have hbw : bset (m + 1) w = bset m p.1 ∪ bset m p.2 :=
            hwp.elim (fun h => h ▸ heq.1) (fun h => h ▸ heq.2)
          rw [hbw]
          calc (bset m p.1 ∪ bset m p.2).card ≤ (bset m p.1).card + (bset m p.2).card :=
                Finset.card_union_le _ _
            _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add (ih (by omega) p.1) (ih (by omega) p.2)
            _ = 2 ^ (m + 1) := by ring
        · have hfx : ∀ p ∈ (C[m]'hm').gates, w ≠ p.1 ∧ w ≠ p.2 := fun p hp =>
            ⟨fun h1 => hex ⟨p, hp, Or.inl h1⟩, fun h2 => hex ⟨p, hp, Or.inr h2⟩⟩
          rw [hb_fix m hm' w hfx]
          exact (ih (by omega) w).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
  have hf_gate : ∀ m (hm : m < T) p (_hp : p ∈ (C[m]'hm).gates),
      fset m p.1 = fset (m + 1) p.1 ∪ fset (m + 1) p.2 ∧
      fset m p.2 = fset (m + 1) p.1 ∪ fset (m + 1) p.2 := by
    intro m hm p hp
    constructor <;> (ext o; simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, bwdAt_step C hm])
    · rw [stepLayer_gate_pair (C[m]'hm) _ hp (Or.inl rfl)]; tauto
    · rw [stepLayer_gate_pair (C[m]'hm) _ hp (Or.inr rfl)]; tauto
  have hf_fix : ∀ m (hm : m < T) w, (∀ p ∈ (C[m]'hm).gates, w ≠ p.1 ∧ w ≠ p.2) →
      fset m w = fset (m + 1) w := by
    intro m hm w hw; ext o
    simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and, bwdAt_step C hm,
      stepLayer_untouched (C[m]'hm) _ hw]
  have hf_cap : ∀ m ≤ T, ∀ w, (fset m w).card ≤ min n (2 ^ (T - m)) := by
    intro m hm w
    refine le_min ?_ ?_
    · calc (fset m w).card ≤ (Finset.univ.filter fun o : Fin N => o.val < n).card :=
            Finset.card_le_card (fun o ho => by simpa [fset] using (Finset.mem_filter.mp ho).2.1)
        _ = n := card_fin_lt hnN
    · have haux : ∀ r ≤ T, ∀ w, (fset (T - r) w).card ≤ 2 ^ r := by
        intro r hr w
        induction r generalizing w with
        | zero =>
          have : (fset T w).card ≤ 1 := by
            calc (fset T w).card ≤ ({w} : Finset (Fin N)).card := by
                  apply Finset.card_le_card; intro o ho
                  have ho' := (Finset.mem_filter.mp ho).2.2
                  change w ∈ bwdAt C C.length o at ho'
                  rw [bwdAt_end, Finset.mem_singleton] at ho'
                  exact Finset.mem_singleton.mpr ho'.symm
              _ = 1 := Finset.card_singleton _
          simpa using this
        | succ r ih =>
          have hlt : T - (r + 1) < T := by omega
          have hsub : T - (r + 1) + 1 = T - r := by omega
          by_cases hex : ∃ p ∈ (C[T - (r + 1)]'hlt).gates, w = p.1 ∨ w = p.2
          · rcases hex with ⟨p, hp, hwp⟩
            have heq := hf_gate (T - (r + 1)) hlt p hp
            rw [hsub] at heq
            have hfw : fset (T - (r + 1)) w = fset (T - r) p.1 ∪ fset (T - r) p.2 :=
              hwp.elim (fun h => h ▸ heq.1) (fun h => h ▸ heq.2)
            rw [hfw]
            calc (fset (T - r) p.1 ∪ fset (T - r) p.2).card
                ≤ (fset (T - r) p.1).card + (fset (T - r) p.2).card := Finset.card_union_le _ _
              _ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add (ih (by omega) p.1) (ih (by omega) p.2)
              _ = 2 ^ (r + 1) := by ring
          · have hfx : ∀ p ∈ (C[T - (r + 1)]'hlt).gates, w ≠ p.1 ∧ w ≠ p.2 := fun p hp =>
              ⟨fun h1 => hex ⟨p, hp, Or.inl h1⟩, fun h2 => hex ⟨p, hp, Or.inr h2⟩⟩
            rw [hf_fix (T - (r + 1)) hlt w hfx, hsub]
            exact (ih (by omega) w).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
      have := haux (T - m) (by omega) w
      rwa [show T - (T - m) = m by omega] at this
  have hS0 : S 0 = (k : ℝ) := by
    have hnat : ∑ w : Fin N, (bset 0 w).card = k := by
      have : ∀ w : Fin N, (bset 0 w).card = if w.val < k then 1 else 0 := by
        intro w
        by_cases hw : w.val < k
        · have heq : bset 0 w = {w} := by
            ext j; simp only [bset, Finset.mem_filter, Finset.mem_univ, true_and, fwdAt_zero,
              Finset.mem_singleton]
            exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨hw, rfl⟩⟩
          rw [heq, Finset.card_singleton, ite_eq_left hw]
        · have heq : bset 0 w = ∅ := by
            ext j; simp only [bset, Finset.mem_filter, Finset.mem_univ, true_and, fwdAt_zero,
              Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨hj, h⟩; exact hw (h ▸ hj)
          rw [heq, Finset.card_empty, ite_eq_right hw]
      simp_rw [this, ← Finset.card_filter]
      exact card_fin_lt (hkn.trans hnN)
    change (∑ w : Fin N, ((bset 0 w).card : ℝ)) = (k : ℝ)
    rw [← Nat.cast_sum, hnat]
  have hFT : F T = (n : ℝ) := by
    have hnat : ∑ w : Fin N, (fset T w).card = n := by
      have : ∀ w : Fin N, (fset T w).card = if w.val < n then 1 else 0 := by
        intro w
        by_cases hw : w.val < n
        · have heq : fset T w = {w} := by
            ext o
            simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            change (o.val < n ∧ w ∈ bwdAt C C.length o) ↔ o = w
            rw [bwdAt_end, Finset.mem_singleton]
            exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨hw, rfl⟩⟩
          rw [heq, Finset.card_singleton, ite_eq_left hw]
        · have heq : fset T w = ∅ := by
            ext o
            simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            change ¬ (o.val < n ∧ w ∈ bwdAt C C.length o)
            rw [bwdAt_end, Finset.mem_singleton]
            rintro ⟨ho, h⟩; exact hw (h ▸ ho)
          rw [heq, Finset.card_empty, ite_eq_right hw]
      simp_rw [this, ← Finset.card_filter]
      exact card_fin_lt hnN
    change (∑ w : Fin N, ((fset T w).card : ℝ)) = (n : ℝ)
    rw [← Nat.cast_sum, hnat]
  have hd_pow : d ≤ 2 ^ T := by
    let j0 : Fin N := ⟨0, by omega⟩
    have h1 := hcone j0 (by show 0 < k; omega)
    have h2 : (Finset.univ.filter fun o : Fin N => o.val < n ∧ o ∈ forwardCone C j0).card ≤
        (fwdAt C T j0).card :=
      Finset.card_le_card fun o ho => by
        have := (Finset.mem_filter.mp ho).2.2
        rwa [← fwdAt_end C j0] at this
    exact h1.trans (h2.trans (card_fwdAt_le C le_rfl j0))
  have hS_ge_k : ∀ m ≤ T, (k : ℝ) ≤ S m := by
    intro m hm
    rw [← hS0]
    refine Finset.sum_le_sum fun w _ => ?_
    exact_mod_cast Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fwdAt_zero,
        Finset.mem_singleton] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, hj.2 ▸ fwdAt_mem_self C hm j⟩
  have hdouble : ∀ m ≤ T, k * d ≤ ∑ w : Fin N, (bset m w).card * (fset m w).card := by
    intro m hm
    let P := (Finset.univ.filter fun p : Fin N × Fin N =>
      p.1.val < k ∧ p.2.val < n ∧ p.2 ∈ forwardCone C p.1)
    let pairEmb (j : Fin N) : Fin N ↪ Fin N × Fin N :=
      ⟨fun o => (j, o), fun _ _ h => congrArg Prod.snd h⟩
    have hP_lo : k * d ≤ P.card := by
      calc k * d = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), d := by
            simp [card_fin_lt (hkn.trans hnN)]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              (Finset.univ.filter fun o : Fin N => o.val < n ∧ o ∈ forwardCone C j).card :=
            Finset.sum_le_sum fun j hj => hcone j (Finset.mem_filter.mp hj).2
        _ = P.card := by
            have heq : P = (Finset.univ.filter fun j : Fin N => j.val < k).biUnion fun j =>
                (Finset.univ.filter fun o : Fin N => o.val < n ∧ o ∈ forwardCone C j).map (pairEmb j) := by
              ext ⟨j, o⟩
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_map, pairEmb]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨j, h1, o, ⟨h2, h3⟩, rfl⟩,
                fun ⟨j', h1, o', ⟨h2, h3⟩, heq'⟩ => by
                  rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; exact ⟨h1, h2, h3⟩⟩
            rw [heq, Finset.card_biUnion]
            · simp [Finset.card_map]
            · intro j₁ _ j₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp₁ hp₂
              simp only [Finset.mem_map, pairEmb] at hp₁ hp₂
              rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩
              exact hne (congrArg Prod.fst h).symm
    have hP_hi : P.card ≤ ∑ w : Fin N, (bset m w).card * (fset m w).card := by
      have hsub : P ⊆ Finset.univ.biUnion fun w : Fin N => bset m w ×ˢ fset m w := by
        intro ⟨j, o⟩ hjo
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hjo
        rcases (cut_crossing C hm j o).mp hjo.2.2 with ⟨w, hw1, hw2⟩
        exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjo.1, hw1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjo.2.1, hw2⟩⟩⟩
      calc P.card ≤ (Finset.univ.biUnion fun w : Fin N => bset m w ×ˢ fset m w).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ w : Fin N, (bset m w ×ˢ fset m w).card := Finset.card_biUnion_le
        _ = ∑ w : Fin N, (bset m w).card * (fset m w).card := by simp [Finset.card_product]
    exact hP_lo.trans hP_hi
  have hkd_S : ∀ m ≤ T, (k : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ (T - m) * S m := by
    intro m hm
    have hnat : k * d ≤ 2 ^ (T - m) * ∑ w : Fin N, (bset m w).card := by
      calc k * d ≤ ∑ w : Fin N, (bset m w).card * (fset m w).card := hdouble m hm
        _ ≤ ∑ w : Fin N, (bset m w).card * 2 ^ (T - m) :=
            Finset.sum_le_sum fun w _ =>
              Nat.mul_le_mul_left _ ((hf_cap m hm w).trans (min_le_right _ _))
        _ = 2 ^ (T - m) * ∑ w : Fin N, (bset m w).card := by
            rw [← Finset.sum_mul, mul_comm]
    change (k : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ (T - m) * ∑ w : Fin N, ((bset m w).card : ℝ)
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  have hkd_F0 : (k : ℝ) * (d : ℝ) ≤ F 0 := by
    have hnat : k * d ≤ ∑ w : Fin N, (fset 0 w).card := by
      calc k * d ≤ ∑ w : Fin N, (bset 0 w).card * (fset 0 w).card := hdouble 0 (Nat.zero_le _)
        _ ≤ ∑ w : Fin N, 1 * (fset 0 w).card :=
            Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right _
              ((hb_cap 0 (Nat.zero_le _) w).trans (by simp))
        _ = ∑ w : Fin N, (fset 0 w).card := by simp
    change (k : ℝ) * (d : ℝ) ≤ ∑ w : Fin N, ((fset 0 w).card : ℝ)
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  have hS_step : ∀ m < T,
      S (m + 1) ≤ S m + min (k : ℝ) ((2 : ℝ) ^ (m + 1)) * (layerGates C m : ℝ) := by
    intro m hm
    have hnat := layer_card_sum_le (C[m]'hm) (bset m) (bset (m + 1)) (min k (2 ^ (m + 1)))
      (hb_gate m hm) (hb_fix m hm) (hb_cap (m + 1) (by omega))
    have hlg : layerGates C m = (C[m]'hm).gates.length := dite_eq_left hm
    rw [hlg]
    change (∑ w : Fin N, ((bset (m + 1) w).card : ℝ)) ≤
      (∑ w : Fin N, ((bset m w).card : ℝ)) + min (k : ℝ) ((2 : ℝ) ^ (m + 1)) * ((C[m]'hm).gates.length : ℝ)
    have hr : ((∑ w : Fin N, (bset (m + 1) w).card : ℕ) : ℝ) ≤
        ((∑ w : Fin N, (bset m w).card + min k (2 ^ (m + 1)) * (C[m]'hm).gates.length : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_sum, Nat.cast_min, Nat.cast_pow] using hr
  have hF_step : ∀ m < T,
      F m ≤ F (m + 1) + min (n : ℝ) ((2 : ℝ) ^ (T - m)) * (layerGates C m : ℝ) := by
    intro m hm
    have hnat := layer_card_sum_le (C[m]'hm) (fset (m + 1)) (fset m) (min n (2 ^ (T - m)))
      (hf_gate m hm) (hf_fix m hm) (hf_cap m (by omega))
    have hlg : layerGates C m = (C[m]'hm).gates.length := dite_eq_left hm
    rw [hlg]
    change (∑ w : Fin N, ((fset m w).card : ℝ)) ≤
      (∑ w : Fin N, ((fset (m + 1) w).card : ℝ)) + min (n : ℝ) ((2 : ℝ) ^ (T - m)) * ((C[m]'hm).gates.length : ℝ)
    have hr : ((∑ w : Fin N, (fset m w).card : ℕ) : ℝ) ≤
        ((∑ w : Fin N, (fset (m + 1) w).card + min n (2 ^ (T - m)) * (C[m]'hm).gates.length : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_sum, Nat.cast_min, Nat.cast_pow] using hr
  exact ⟨hS0, hFT, hd_pow, hS_ge_k, hkd_S, hkd_F0, hS_step, hF_step⟩

/-- Exact Abel summation identity on `Finset.Icc 1 T`. -/
private lemma abel_sum_eq (T : ℕ) (w g : ℕ → ℝ) (hw : ∀ t, 1 ≤ t → t ≤ T → w t ≠ 0) :
    let Y m := ∑ t ∈ Finset.Icc 1 m, w t * g t
    ∑ t ∈ Finset.Icc 1 T, g t =
      (if T = 0 then 0 else Y T / w T) +
        ∑ m ∈ Finset.Ico 1 T, Y m * (1 / w m - 1 / w (m + 1)) := by
  intro Y
  induction T with
  | zero => simp
  | succ T ih =>
    cases T with
    | zero =>
      have hw1 := hw 1 le_rfl le_rfl
      simp [Y, Finset.Icc_self, mul_div_cancel_left₀ _ hw1]
    | succ T' =>
      set k := T' + 1
      have hwk : w k ≠ 0 := hw k (by omega) (by omega)
      have hwk1 : w (k + 1) ≠ 0 := hw (k + 1) (by omega) le_rfl
      have hih := ih (fun t h1 h2 => hw t h1 (by omega))
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hYstep : Y (k + 1) = Y k + w (k + 1) * g (k + 1) := by
        simp only [Y, hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 1 k)]; ring
      rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 1 k), hih,
        ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k + 1 ≠ 0),
        hIco, Finset.sum_insert (by simp : k ∉ Finset.Ico 1 k), hYstep]
      field_simp [hwk, hwk1]; ring

private lemma abel_lower_bound {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N)
    (hcone : HasLightConeFloor C k n d)
    (w : ℕ → ℝ) (hw_pos : ∀ t, 1 ≤ t → 0 < w t)
    (hw_mono : ∀ t, 1 ≤ t → w t ≤ w (t + 1))
    (hw_ge : ∀ t, 1 ≤ t → min (k : ℝ) ((2 : ℝ) ^ t) ≤ w t) :
    (if C.length = 0 then 0 else bPlus k d C.length C.length / w C.length) +
      ∑ m ∈ Finset.Ico 1 C.length, bPlus k d C.length m * (1 / w m - 1 / w (m + 1)) ≤
    (gateCount C : ℝ) := by
  set T := C.length
  obtain ⟨hS0, _, _, _, hkd_S, _, hS_step, _⟩ := lightcone_cuts C hk hkn hnN hcone
  let g : ℕ → ℝ := fun t => if 1 ≤ t ∧ t ≤ T then (layerGates C (t - 1) : ℝ) else 0
  let S : ℕ → ℝ := fun m => ∑ w' : Fin N, ((Finset.univ.filter fun j : Fin N =>
    j.val < k ∧ w' ∈ fwdAt C m j).card : ℝ)
  let Y : ℕ → ℝ := fun m => ∑ t ∈ Finset.Icc 1 m, w t * g t
  have hY_ge : ∀ m ≤ T, bPlus k d T m ≤ Y m := by
    have htele : ∀ m ≤ T, S m - (k : ℝ) ≤ Y m := by
      intro m hm
      induction m with
      | zero => simp [Y, S, hS0]
      | succ m ih =>
        have hstep := hS_step m (by omega)
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hYm : Y (m + 1) = w (m + 1) * (layerGates C m : ℝ) + Y m := by
          simp only [Y, hIcc, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
          have : g (m + 1) = (layerGates C m : ℝ) := by simp [g, show 1 ≤ m + 1 ∧ m + 1 ≤ T by omega]
          rw [this]
        have hwg := mul_le_mul_of_nonneg_right (hw_ge (m + 1) (by omega)) (Nat.cast_nonneg (layerGates C m))
        linarith [ih (by omega)]
    intro m hm
    refine max_le ?_ ?_
    · exact Finset.sum_nonneg fun t ht =>
        mul_nonneg (le_of_lt (hw_pos t (Finset.mem_Icc.mp ht).1)) (by dsimp only [g]; split_ifs <;> positivity)
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ (T - m) := by positivity
      have hkd : (k * d : ℝ) / (2 : ℝ) ^ (T - m) ≤ S m := (div_le_iff₀ h2pos).mpr (by linarith [hkd_S m hm])
      linarith [htele m hm]
  have hsum_g : ∑ t ∈ Finset.Icc 1 T, g t = (gateCount C : ℝ) := by
    unfold gateCount; rw [list_sum_eq_finset_Icc C, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : 1 ≤ t ∧ t ≤ T := Finset.mem_Icc.mp ht
    exact ite_eq_left ht'
  rw [← hsum_g, abel_sum_eq T w g (fun t h1 _ => ne_of_gt (hw_pos t h1))]
  apply add_le_add
  · split_ifs with hT0
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (hY_ge T le_rfl) (le_of_lt (hw_pos T (by omega)))
  · refine Finset.sum_le_sum fun m hm => ?_
    have hm' := Finset.mem_Ico.mp hm
    exact mul_le_mul_of_nonneg_right (hY_ge m (by omega))
      (sub_nonneg.mpr (one_div_le_one_div_of_le (hw_pos m hm'.1) (hw_mono m hm'.1)))

private lemma clog_two_pos {d : ℕ} (hd : 2 ≤ d) : 1 ≤ Nat.clog 2 d := by
  by_contra h0
  have hcz : Nat.clog 2 d = 0 := by omega
  have hle := Nat.le_pow_clog (by norm_num : 1 < 2) d
  rw [hcz, pow_zero] at hle; omega

private lemma phiUncap_eq_abel (k d T : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (hdT : d ≤ 2 ^ T) :
    phiUncap k d T =
      (if T = 0 then 0 else bPlus k d T T / (2 : ℝ) ^ T) +
        ∑ m ∈ Finset.Ico 1 T, bPlus k d T m * (1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ (m + 1)) := by
  by_cases hd1 : d = 1
  · subst hd1
    have hb0 : ∀ m ≤ T, bPlus k 1 T m = 0 := fun m _ => by
      unfold bPlus
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (T - m) := one_le_pow₀ (by norm_num)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact max_eq_left (by simp only [Nat.cast_one, mul_one]; linarith [div_le_self hk0 h1])
    have hphi : phiUncap k 1 T = 0 := by simp [phiUncap]
    rw [hphi]; symm
    have h1 : (if T = 0 then (0 : ℝ) else bPlus k 1 T T / (2 : ℝ) ^ T) = 0 := by
      split_ifs <;> simp [hb0 T le_rfl]
    have h2 : ∑ m ∈ Finset.Ico 1 T, bPlus k 1 T m * (1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ (m + 1)) = 0 :=
      Finset.sum_eq_zero fun m hm => by simp [hb0 m (le_of_lt (Finset.mem_Ico.mp hm).2)]
    rw [h1, h2, add_zero]
  · have hd2 : 2 ≤ d := by omega
    set s := Nat.clog 2 d
    have hs_pos : 1 ≤ s := clog_two_pos hd2
    have hs_le_T : s ≤ T := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hdT
    have hT_pos : 1 ≤ T := hs_pos.trans hs_le_T
    have hpow_lt : 2 ^ (s - 1) < d := by
      by_contra hle; push Not at hle
      have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle; omega
    have hpow_ge : d ≤ 2 ^ s := Nat.le_pow_clog (by norm_num) d
    set m1 := T - s + 1
    have hm1_le : m1 ≤ T := by omega
    have hb_hi : ∀ m ∈ Finset.Ico m1 T,
        bPlus k d T m = (k * d : ℝ) / (2 : ℝ) ^ (T - m) - k := by
      intro m hm; have hm' := Finset.mem_Ico.mp hm; unfold bPlus; refine max_eq_right ?_
      have hpow_le : (2 : ℝ) ^ (T - m) ≤ (d : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (show T - m ≤ s - 1 by omega)).trans
          (le_of_lt hpow_lt)
      have hle : (k : ℝ) ≤ (k * d : ℝ) / (2 : ℝ) ^ (T - m) := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg k)
      linarith
    have hb_lo : ∀ m ∈ Finset.Ico 1 m1, bPlus k d T m = 0 := by
      intro m hm; have hm' := Finset.mem_Ico.mp hm; unfold bPlus; refine max_eq_left ?_
      have hpow_ge' : (d : ℝ) ≤ (2 : ℝ) ^ (T - m) := by
        exact_mod_cast hpow_ge.trans (Nat.pow_le_pow_right (by norm_num) (show s ≤ T - m by omega))
      have hle : (k * d : ℝ) / (2 : ℝ) ^ (T - m) ≤ (k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hpow_ge' (Nat.cast_nonneg k)
      linarith
    have hsplit : Finset.Ico 1 T = Finset.Ico 1 m1 ∪ Finset.Ico m1 T := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 m1) (Finset.Ico m1 T) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
    have hgeom : ∀ a b : ℕ, a ≤ b →
        ∑ m ∈ Finset.Ico a b, (1 / (2 : ℝ) ^ (m + 1)) = 1 / (2 : ℝ) ^ a - 1 / (2 : ℝ) ^ b := by
      intro a b hab
      induction b with
      | zero => simp [Nat.eq_zero_of_le_zero hab]
      | succ b ih =>
        by_cases h : a ≤ b
        · rw [Finset.sum_Ico_succ_top h, ih h]; ring
        · have : a = b + 1 := by omega
          subst this; simp
    have hdiff : ∀ m : ℕ, 1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ (m + 1) = 1 / (2 : ℝ) ^ (m + 1) := by
      intro m; ring
    have hbT : bPlus k d T T = (k * d : ℝ) - k := by
      unfold bPlus; simp only [Nat.sub_self, pow_zero, div_one]
      exact max_eq_right (by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
    rw [ite_eq_right (by omega : T ≠ 0), hbT, hsplit, Finset.sum_union hdisj]
    have hzero : ∑ m ∈ Finset.Ico 1 m1,
        bPlus k d T m * (1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ (m + 1)) = 0 :=
      Finset.sum_eq_zero fun m hm => by simp [hb_lo m hm]
    rw [hzero, zero_add]
    have hsum_hi : ∑ m ∈ Finset.Ico m1 T,
        bPlus k d T m * (1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ (m + 1)) =
        ((s : ℝ) - 1) * ((k * d : ℝ) / (2 : ℝ) ^ (T + 1)) -
          (k : ℝ) * (1 / (2 : ℝ) ^ m1 - 1 / (2 : ℝ) ^ T) := by
      calc ∑ m ∈ Finset.Ico m1 T, bPlus k d T m * (1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ (m + 1))
          = ∑ m ∈ Finset.Ico m1 T,
              ((k * d : ℝ) / (2 : ℝ) ^ (T + 1) - (k : ℝ) * (1 / (2 : ℝ) ^ (m + 1))) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hb_hi m hm, hdiff m, sub_mul]
            have hm' := Finset.mem_Ico.mp hm
            have hpow : (2 : ℝ) ^ (T - m) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (T + 1) := by
              rw [← pow_add]; congr 1; omega
            congr 1
            rw [mul_one_div, div_div, hpow]
        _ = ((Finset.Ico m1 T).card : ℝ) * ((k * d : ℝ) / (2 : ℝ) ^ (T + 1)) -
              (k : ℝ) * ∑ m ∈ Finset.Ico m1 T, (1 / (2 : ℝ) ^ (m + 1)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ = ((s : ℝ) - 1) * ((k * d : ℝ) / (2 : ℝ) ^ (T + 1)) -
              (k : ℝ) * (1 / (2 : ℝ) ^ m1 - 1 / (2 : ℝ) ^ T) := by
            rw [Nat.card_Ico, show T - m1 = s - 1 by omega, Nat.cast_sub hs_pos, Nat.cast_one,
              hgeom m1 T hm1_le]
    rw [hsum_hi]
    have hm1_pow : (2 : ℝ) ^ m1 * (2 : ℝ) ^ s = (2 : ℝ) ^ (T + 1) := by
      rw [← pow_add]; congr 1; omega
    have hinv_m1 : 1 / (2 : ℝ) ^ m1 = (2 : ℝ) ^ s / (2 : ℝ) ^ (T + 1) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
    have hinv_T : (1 : ℝ) / (2 : ℝ) ^ T = 2 / (2 : ℝ) ^ (T + 1) := by
      rw [pow_succ, div_eq_div_iff (by positivity) (by positivity)]; ring
    unfold phiUncap; rw [hinv_m1, hinv_T]
    have h2T : (2 : ℝ) ^ (T + 1) = (2 : ℝ) ^ T * 2 := pow_succ _ _
    rw [h2T]; field_simp; ring

/-- Convexity of `x ↦ x * log x` on `[1, 2]` (self-contained via `convexOn_of_deriv2_nonneg`). -/
private lemma mul_log_le_linear_on_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    t * Real.log t ≤ 2 * (t - 1) * Real.log 2 := by
  let f : ℝ → ℝ := fun x => x * Real.log x
  have hdiff1 : ∀ x ∈ Set.Icc (1 : ℝ) 2, HasDerivAt f (Real.log x + 1) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    exact ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)).congr_deriv (by
      rw [one_mul, id_eq, mul_inv_cancel₀ hx0, add_comm])
  have hdiff2 : ∀ x ∈ Set.Icc (1 : ℝ) 2, HasDerivAt (fun y => Real.log y + 1) x⁻¹ x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    simpa using (Real.hasDerivAt_log hx0).add_const (1 : ℝ)
  have hconv : ConvexOn ℝ (Set.Icc 1 2) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 1 2)
    · exact fun x hx => (hdiff1 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdiff1 x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 < x ∧ x < 2 := by rwa [interior_Icc] at hx
      have hd1 : deriv f =ᶠ[nhds x] fun y => Real.log y + 1 :=
        Filter.eventually_of_mem (Icc_mem_nhds hx'.1 hx'.2) fun y hy => (hdiff1 y hy).deriv
      exact ((hdiff2 x ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩).congr_of_eventuallyEq hd1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 < x ∧ x < 2 := by rwa [interior_Icc] at hx
      have hd1 : deriv f =ᶠ[nhds x] fun y => Real.log y + 1 :=
        Filter.eventually_of_mem (Icc_mem_nhds hx'.1 hx'.2) fun y hy => (hdiff1 y hy).deriv
      have hd2 : deriv (deriv f) x = x⁻¹ := by
        rw [Filter.EventuallyEq.deriv_eq hd1]; exact (hdiff2 x ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩).deriv
      change 0 ≤ deriv (deriv f) x
      rw [hd2]; exact inv_nonneg.mpr (by linarith)
  have h := hconv.2 (show (1 : ℝ) ∈ Set.Icc 1 2 by constructor <;> norm_num)
    (show (2 : ℝ) ∈ Set.Icc 1 2 by constructor <;> norm_num)
    (show 0 ≤ 2 - t by linarith) (show 0 ≤ t - 1 by linarith) (by ring)
  simp only [f, smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have hlin : (2 - t) * 1 + (t - 1) * 2 = t := by ring
  rw [hlin] at h; linarith

/-- Dyadic-chord inequality: `d * log₂ d ≤ (s* + 1) * d - 2^{s*}`. -/
private lemma mul_logb_le_dyadic_chord (d : ℕ) (hd : 1 ≤ d) :
    let s := Nat.clog 2 d
    (d : ℝ) * Real.logb 2 (d : ℝ) ≤ ((s : ℝ) + 1) * (d : ℝ) - (2 : ℝ) ^ s := by
  intro s
  by_cases hd1 : d = 1
  · subst hd1
    have hs0 : s = 0 := by show Nat.clog 2 1 = 0; simp
    simp [hs0]
  · have hd2 : 2 ≤ d := by omega
    have hs1 : 1 ≤ s := clog_two_pos hd2
    have hlo : (2 : ℝ) ^ (s - 1) ≤ (d : ℝ) := by
      have hlt : 2 ^ (s - 1) < d := by
        by_contra h; push Not at h
        have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h; omega
      exact_mod_cast le_of_lt hlt
    have hhi : (d : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.le_pow_clog (by norm_num) d
    set a : ℝ := (2 : ℝ) ^ (s - 1)
    have hapos : 0 < a := by positivity
    have h2a : (2 : ℝ) ^ s = 2 * a := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    set t : ℝ := (d : ℝ) / a
    have ht1 : 1 ≤ t := (one_le_div hapos).mpr hlo
    have ht2 : t ≤ 2 := (div_le_iff₀ hapos).mpr (by linarith [h2a])
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht_logb : t * Real.logb 2 t ≤ 2 * (t - 1) := by
      rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
      exact mul_log_le_linear_on_Icc ht1 ht2
    have hlogb_d : Real.logb 2 (d : ℝ) = ((s : ℝ) - 1) + Real.logb 2 t := by
      have hd_eq : (d : ℝ) = (2 : ℝ) ^ (s - 1) * t := by
        simp [t, a, mul_div_cancel₀ _ (ne_of_gt hapos)]
      rw [hd_eq, Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub hs1, Nat.cast_one]
    rw [hlogb_d, h2a]
    have hd_eq : (d : ℝ) = a * t := by simp [t, mul_div_cancel₀ _ (ne_of_gt hapos)]
    have hmul := mul_le_mul_of_nonneg_left ht_logb (le_of_lt hapos)
    nlinarith [hd_eq]

/-! ## Pillar 2 Main Theorems -/

/-- **Theorem IV.4 (Capped):** `d - 1 ≤ Φ_cap(k, d, T) ≤ G₂(C)`. -/
theorem encoding_uncertainty_capped {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d)
    (hcone : HasLightConeFloor C k n d) :
    phiCap k d C.length ≤ (gateCount C : ℝ) ∧ (d - 1 : ℝ) ≤ phiCap k d C.length := by
  obtain ⟨_, _, hdT, _, _, _, _, _⟩ := lightcone_cuts C hk hkn hnN hcone
  let w : ℕ → ℝ := fun t => min (k : ℝ) ((2 : ℝ) ^ t)
  have hw_pos : ∀ t, 1 ≤ t → 0 < w t := fun t _ => lt_min (by exact_mod_cast hk) (by positivity)
  have hw_mono : ∀ t, 1 ≤ t → w t ≤ w (t + 1) := fun t _ =>
    min_le_min_left _ (pow_le_pow_right₀ (by norm_num) (Nat.le_succ t))
  have hlo := abel_lower_bound C hk hkn hnN hcone w hw_pos hw_mono (fun _ _ => le_rfl)
  have hcap_le : phiCap k d C.length ≤ (gateCount C : ℝ) := by
    by_cases hT0 : C.length = 0
    · have hd1 : d = 1 := by simp [hT0] at hdT; omega
      subst hd1
      have : phiCap k 1 C.length = 0 := by simp [phiCap, hT0, bPlus]
      rw [this]; positivity
    · rw [ite_eq_right hT0] at hlo
      exact hlo
  have hge_d1 : (d - 1 : ℝ) ≤ phiCap k d C.length := by
    by_cases hkT : (k : ℝ) ≤ (2 : ℝ) ^ C.length
    · have hwT : w C.length = (k : ℝ) := min_eq_left hkT
      have hbT : bPlus k d C.length C.length = (k : ℝ) * ((d : ℝ) - 1) := by
        unfold bPlus; simp only [Nat.sub_self, pow_zero, div_one]
        have hnn : 0 ≤ (k * d : ℝ) - (k : ℝ) := by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
        rw [max_eq_right hnn]; ring
      have hterm0 : bPlus k d C.length C.length / w C.length = (d : ℝ) - 1 := by
        rw [hbT, hwT, mul_div_cancel_left₀ _ (by exact_mod_cast (by omega : k ≠ 0))]
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 C.length,
          bPlus k d C.length m * (1 / w m - 1 / w (m + 1)) :=
        Finset.sum_nonneg fun m hm =>
          mul_nonneg (le_max_left _ _)
            (sub_nonneg.mpr (one_div_le_one_div_of_le
              (hw_pos m (Finset.mem_Ico.mp hm).1) (hw_mono m (Finset.mem_Ico.mp hm).1)))
      unfold phiCap
      change (d : ℝ) - 1 ≤ bPlus k d C.length C.length / w C.length +
        ∑ m ∈ Finset.Ico 1 C.length, bPlus k d C.length m * (1 / w m - 1 / w (m + 1))
      linarith
    · push Not at hkT
      have heq_w : ∀ t ≤ C.length, w t = (2 : ℝ) ^ t := fun t ht =>
        min_eq_right ((pow_le_pow_right₀ (by norm_num) ht).trans (le_of_lt hkT))
      have hcap_eq : phiCap k d C.length = phiUncap k d C.length := by
        by_cases hT0 : C.length = 0
        · have hd1 : d = 1 := by simp [hT0] at hdT; omega
          subst hd1
          simp [phiCap, phiUncap, hT0, bPlus]
        · rw [phiUncap_eq_abel k d C.length hk hd hdT, ite_eq_right hT0]
          unfold phiCap
          change bPlus k d C.length C.length / w C.length +
            ∑ m ∈ Finset.Ico 1 C.length, bPlus k d C.length m * (1 / w m - 1 / w (m + 1)) = _
          rw [heq_w C.length le_rfl]
          congr 1; refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := Finset.mem_Ico.mp hm
          rw [heq_w m (by omega), heq_w (m + 1) (by omega)]
      rw [hcap_eq]; unfold phiUncap
      have hratio : (1 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ C.length :=
        (one_le_div (by positivity)).mpr (le_of_lt hkT)
      have hmid : (d : ℝ) - 1 ≤
          (((Nat.clog 2 d : ℝ) + 1) * (d : ℝ) - (2 : ℝ) ^ Nat.clog 2 d) / 2 := by
        by_cases hd1 : d = 1
        · subst hd1; simp
        · by_cases hd2 : d = 2
          · subst hd2; norm_num [show Nat.clog 2 2 = 1 by decide]
          · by_cases hd3 : d = 3
            · subst hd3; norm_num [show Nat.clog 2 3 = 2 by decide]
            · by_cases hd4 : d = 4
              · subst hd4; norm_num [show Nat.clog 2 4 = 2 by decide]
              · have hs3 : 3 ≤ Nat.clog 2 d := by
                  by_contra hlt; push Not at hlt
                  have hle := Nat.le_pow_clog (by norm_num : 1 < 2) d
                  have : 2 ^ Nat.clog 2 d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                have h2s : (2 : ℝ) ^ Nat.clog 2 d ≤ 2 * (d : ℝ) := by
                  have hlt : 2 ^ (Nat.clog 2 d - 1) < d := by
                    by_contra h; push Not at h
                    have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h; omega
                  have : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
                    conv_lhs => rw [show Nat.clog 2 d = (Nat.clog 2 d - 1) + 1 by omega]
                    rw [pow_succ, mul_comm]
                  exact_mod_cast (by omega : 2 ^ Nat.clog 2 d ≤ 2 * d)
                have hs3r : (3 : ℝ) ≤ (Nat.clog 2 d : ℝ) := by exact_mod_cast hs3
                nlinarith
      calc (d : ℝ) - 1
          ≤ 1 * (((Nat.clog 2 d : ℝ) + 1) * (d : ℝ) - (2 : ℝ) ^ Nat.clog 2 d) / 2 := by linarith
        _ ≤ ((k : ℝ) / (2 : ℝ) ^ C.length) *
              (((Nat.clog 2 d : ℝ) + 1) * (d : ℝ) - (2 : ℝ) ^ Nat.clog 2 d) / 2 := by
            have hnn : 0 ≤ ((Nat.clog 2 d : ℝ) + 1) * (d : ℝ) - (2 : ℝ) ^ Nat.clog 2 d := by
              linarith [show (0 : ℝ) ≤ (d : ℝ) - 1 by exact_mod_cast Nat.zero_le (d - 1)]
            linarith [mul_le_mul_of_nonneg_right hratio hnn]
        _ = (k : ℝ) * (((Nat.clog 2 d : ℝ) + 1) * (d : ℝ) - (2 : ℝ) ^ Nat.clog 2 d) /
              (2 : ℝ) ^ (C.length + 1) := by rw [pow_succ]; ring
  exact ⟨hcap_le, hge_d1⟩

/-- **Theorem IV.5 (Uncapped):** `k·d·log₂(d) / 2^(T+1) ≤ Φ_uncap(k, d, T) ≤ G₂(C)`. -/
theorem encoding_uncertainty_uncapped {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d)
    (hcone : HasLightConeFloor C k n d) :
    (k : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ) / (2 : ℝ) ^ (C.length + 1) ≤ phiUncap k d C.length ∧
    phiUncap k d C.length ≤ (gateCount C : ℝ) := by
  obtain ⟨_, _, hdT, _, _, _, _, _⟩ := lightcone_cuts C hk hkn hnN hcone
  constructor
  · unfold phiUncap
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_logb_le_dyadic_chord d hd) (Nat.cast_nonneg k)
  · rw [phiUncap_eq_abel k d C.length hk hd hdT]
    exact abel_lower_bound C hk hkn hnN hcone (fun t => (2 : ℝ) ^ t)
      (fun _ _ => by positivity)
      (fun t _ => pow_le_pow_right₀ (by norm_num) (Nat.le_succ t))
      (fun _ _ => min_le_right _ _)

/-- **Theorem IV.6 (Two-Cut):** Joint forward--backward uncertainty inequality. -/
theorem encoding_uncertainty_two_cut {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) (_hd : 1 ≤ d)
    (hcone : HasLightConeFloor C k n d) :
    ((d : ℝ) + (k : ℝ) * (d : ℝ) / (n : ℝ) - 2) /
      min 2 (1 + (2 : ℝ) ^ (C.length + 1) / ((k : ℝ) * (n : ℝ))) ≤ (gateCount C : ℝ) := by
  set T := C.length
  obtain ⟨hS0, hFT, _, _, hkd_S, hkd_F0, hS_step, hF_step⟩ :=
    lightcone_cuts C hk hkn hnN hcone
  let S : ℕ → ℝ := fun m => ∑ w : Fin N, ((Finset.univ.filter fun j : Fin N =>
    j.val < k ∧ w ∈ fwdAt C m j).card : ℝ)
  let F : ℕ → ℝ := fun m => ∑ w : Fin N, ((Finset.univ.filter fun o : Fin N =>
    o.val < n ∧ w ∈ bwdAt C m o).card : ℝ)
  let a : ℕ → ℝ := fun t => min 1 ((2 : ℝ) ^ (t + 1) / (k : ℝ))
  let b : ℕ → ℝ := fun t => min 1 ((2 : ℝ) ^ (T - t) / (n : ℝ))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hfwd : (d : ℝ) - 1 ≤ ∑ t ∈ Finset.range T, a t * (layerGates C t : ℝ) := by
    have htele : ∀ m ≤ T, S m - S 0 ≤
        ∑ t ∈ Finset.range m, min (k : ℝ) ((2 : ℝ) ^ (t + 1)) * (layerGates C t : ℝ) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [hS_step m (by omega), ih (by omega)]
    have hST : (k : ℝ) * (d : ℝ) ≤ S T := by
      have := hkd_S T le_rfl; rwa [Nat.sub_self, pow_zero, one_mul] at this
    have hsum : (k : ℝ) * ((d : ℝ) - 1) ≤
        ∑ t ∈ Finset.range T, min (k : ℝ) ((2 : ℝ) ^ (t + 1)) * (layerGates C t : ℝ) := by
      linarith [htele T le_rfl, hS0]
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hkpos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hkpos), Finset.sum_div] at hdiv
    refine hdiv.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    have hmin : min (k : ℝ) ((2 : ℝ) ^ (t + 1)) / (k : ℝ) = min 1 ((2 : ℝ) ^ (t + 1) / (k : ℝ)) := by
      have hdiv := min_div_div_right (le_of_lt hkpos) (k : ℝ) ((2 : ℝ) ^ (t + 1))
      rw [div_self (ne_of_gt hkpos)] at hdiv; exact hdiv.symm
    rw [mul_div_right_comm, hmin]
  have hbwd : (k : ℝ) * (d : ℝ) / (n : ℝ) - 1 ≤ ∑ t ∈ Finset.range T, b t * (layerGates C t : ℝ) := by
    have htele : ∀ m ≤ T, F (T - m) - F T ≤
        ∑ t ∈ Finset.Ico (T - m) T, min (n : ℝ) ((2 : ℝ) ^ (T - t)) * (layerGates C t : ℝ) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt : T - (m + 1) < T := by omega
        have hf := hF_step (T - (m + 1)) hlt
        rw [show T - (m + 1) + 1 = T - m by omega] at hf
        have hIco : Finset.Ico (T - (m + 1)) T =
            insert (T - (m + 1)) (Finset.Ico (T - m) T) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp; omega)]
        linarith [ih (by omega)]
    have hsum : (k : ℝ) * (d : ℝ) - (n : ℝ) ≤
        ∑ t ∈ Finset.range T, min (n : ℝ) ((2 : ℝ) ^ (T - t)) * (layerGates C t : ℝ) := by
      have := htele T le_rfl
      rw [Nat.sub_self, show Finset.Ico 0 T = Finset.range T from by ext; simp] at this
      linarith [hFT, hkd_F0]
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hnpos)
    rw [sub_div, div_self (ne_of_gt hnpos), Finset.sum_div] at hdiv
    refine hdiv.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    have hmin : min (n : ℝ) ((2 : ℝ) ^ (T - t)) / (n : ℝ) = min 1 ((2 : ℝ) ^ (T - t) / (n : ℝ)) := by
      have hdiv := min_div_div_right (le_of_lt hnpos) (n : ℝ) ((2 : ℝ) ^ (T - t))
      rw [div_self (ne_of_gt hnpos)] at hdiv; exact hdiv.symm
    rw [mul_div_right_comm, hmin]
  have hG : (gateCount C : ℝ) = ∑ t ∈ Finset.range T, (layerGates C t : ℝ) := by
    unfold gateCount; rw [list_sum_eq_finset_range C, Nat.cast_sum]
  set denom : ℝ := min 2 (1 + (2 : ℝ) ^ (T + 1) / ((k : ℝ) * (n : ℝ)))
  have hdenom_pos : 0 < denom := lt_min (by norm_num) (by positivity)
  rw [div_le_iff₀ hdenom_pos, hG, Finset.sum_mul]
  calc (d : ℝ) + (k : ℝ) * (d : ℝ) / (n : ℝ) - 2
      ≤ ∑ t ∈ Finset.range T, (a t + b t) * (layerGates C t : ℝ) := by
        simp_rw [add_mul, Finset.sum_add_distrib]; linarith
    _ ≤ ∑ t ∈ Finset.range T, (layerGates C t : ℝ) * denom := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hlt : t < T := Finset.mem_range.mp ht
        rw [mul_comm (layerGates C t : ℝ) denom]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have ha1 : a t ≤ 1 := min_le_left _ _
        have hb1 : b t ≤ 1 := min_le_left _ _
        have hb0 : 0 ≤ b t := le_min (by norm_num) (by positivity)
        refine le_min (by linarith) ?_
        have hab : a t * b t ≤ (2 : ℝ) ^ (T + 1) / ((k : ℝ) * (n : ℝ)) := by
          calc a t * b t ≤ ((2 : ℝ) ^ (t + 1) / (k : ℝ)) * ((2 : ℝ) ^ (T - t) / (n : ℝ)) :=
                mul_le_mul (min_le_right _ _) (min_le_right _ _) hb0 (by positivity)
            _ = (2 : ℝ) ^ (T + 1) / ((k : ℝ) * (n : ℝ)) := by
                rw [div_mul_div_comm, ← pow_add]; congr 2; omega
        nlinarith

/-! ## Grouped-Butterfly Bottlenecks -/

/-- Elementary pigeonhole: if `m < k`, some fiber of `grp : Fin k → Fin m` has size `≥ 2`. -/
private lemma exists_fiber_ge_two {k m : ℕ} (hkm : m < k) (grp : Fin k → Fin m) :
    ∃ g : Fin m, 2 ≤ (Finset.univ.filter fun j => grp j = g).card := by
  by_contra h; push Not at h
  have hsum : ∑ g : Fin m, (Finset.univ.filter fun j : Fin k => grp j = g).card = k := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  have hle : ∑ g : Fin m, (Finset.univ.filter fun j : Fin k => grp j = g).card ≤ m := by
    calc ∑ g : Fin m, (Finset.univ.filter fun j : Fin k => grp j = g).card
        ≤ ∑ _g : Fin m, 1 := Finset.sum_le_sum fun g _ => by have := h g; omega
      _ = m := by simp
  omega

/-- **Grouped-Butterfly Quantum Bottleneck.** -/
theorem grouped_butterfly_bottleneck {k m : ℕ} (hkm : m < k) (grp : Fin k → Fin m) :
    ∃ g : Fin m, let kg := (Finset.univ.filter fun j => grp j = g).card
      2 ≤ kg ∧
      ∀ (Φ : Matrix (Fin (2 ^ kg)) (Fin (2 ^ kg)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
        (∀ A, Φ Aᴴ = (Φ A)ᴴ) →
        ∃ ρ₁ ρ₂ : Matrix (Fin (2 ^ kg)) (Fin (2 ^ kg)) ℂ,
          ρ₁.PosSemidef ∧ ρ₂.PosSemidef ∧ ρ₁.trace = 1 ∧ ρ₂.trace = 1 ∧
          ρ₁ ≠ ρ₂ ∧ Φ ρ₁ = Φ ρ₂ := by
  obtain ⟨g, hgt⟩ := exists_fiber_ge_two hkm grp
  refine ⟨g, hgt, ?_⟩
  set kg := (Finset.univ.filter fun j => grp j = g).card
  intro Φ hstar
  let M := Matrix (Fin (2 ^ kg)) (Fin (2 ^ kg)) ℂ
  let L : M →ₗ[ℂ] (Matrix (Fin 2) (Fin 2) ℂ × ℂ) :=
    LinearMap.prod Φ (Matrix.traceLinearMap (Fin (2 ^ kg)) ℂ ℂ)
  have hdim_gt : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ × ℂ) < Module.finrank ℂ M := by
    have h1 : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ × ℂ) = 5 := by
      simp [Module.finrank_prod, Module.finrank_matrix]
    have h2 : Module.finrank ℂ M = 2 ^ kg * 2 ^ kg := by simp [M, Module.finrank_matrix]
    have h4 : 4 ≤ 2 ^ kg := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt
    rw [h1, h2]; nlinarith
  have hnot_inj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hdim_gt (LinearMap.finrank_le_finrank_of_injective hinj)
  have hne_ker : ∃ A : M, A ≠ 0 ∧ L A = 0 := by
    by_contra h; push Not at h
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro A hA; by_contra hne
    exact h A hne (LinearMap.mem_ker.mp hA)
  rcases hne_ker with ⟨A, hA_ne, hLA⟩
  have hΦA : Φ A = 0 := congrArg Prod.fst hLA
  have htrA : A.trace = 0 := congrArg Prod.snd hLA
  have hΦAH : Φ Aᴴ = 0 := by rw [hstar, hΦA, Matrix.conjTranspose_zero]
  have htrAH : Aᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, htrA, star_zero]
  have hexH : ∃ H : M, H ≠ 0 ∧ H.IsHermitian ∧ H.trace = 0 ∧ Φ H = 0 := by
    by_cases h1 : A + Aᴴ ≠ 0
    · refine ⟨A + Aᴴ, h1, ?_, ?_, ?_⟩
      · show (A + Aᴴ)ᴴ = A + Aᴴ
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
      · rw [Matrix.trace_add, htrA, htrAH, add_zero]
      · rw [map_add, hΦA, hΦAH, add_zero]
    · push Not at h1
      have h2 : Complex.I • (A - Aᴴ) ≠ 0 := by
        intro h0
        have hsub : A - Aᴴ = 0 := (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
        have h2A : (2 : ℂ) • A = 0 := by
          ext i j
          have e1 := congrFun (congrFun h1 i) j
          have e2 := congrFun (congrFun hsub i) j
          change A i j + Aᴴ i j = 0 at e1
          change A i j - Aᴴ i j = 0 at e2
          change (2 : ℂ) * A i j = 0
          linear_combination e1 + e2
        exact hA_ne ((smul_eq_zero.mp h2A).resolve_left (by norm_num))
      refine ⟨Complex.I • (A - Aᴴ), h2, ?_, ?_, ?_⟩
      · show (Complex.I • (A - Aᴴ))ᴴ = Complex.I • (A - Aᴴ)
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
          Complex.conj_I]
        change -Complex.I * (Aᴴ i j - A i j) = Complex.I * (A i j - Aᴴ i j)
        ring
      · rw [Matrix.trace_smul, Matrix.trace_sub, htrA, htrAH, sub_zero, smul_zero]
      · rw [map_smul, map_sub, hΦA, hΦAH, sub_zero, smul_zero]
  rcases hexH with ⟨H, hH_ne, hH, htrH, hΦH⟩
  let U : Matrix (Fin (2 ^ kg)) (Fin (2 ^ kg)) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let ev : Fin (2 ^ kg) → ℝ := hH.eigenvalues
  let dp : Fin (2 ^ kg) → ℝ := fun i => max (ev i) 0
  let dn : Fin (2 ^ kg) → ℝ := fun i => max (-ev i) 0
  let Δp : M := U * Matrix.diagonal (fun i => (dp i : ℂ)) * Uᴴ
  let Δn : M := U * Matrix.diagonal (fun i => (dn i : ℂ)) * Uᴴ
  have hspec : H = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  have hdiff : Δp - Δn = H := by
    rw [hspec]
    calc Δp - Δn = U * (Matrix.diagonal (fun i => (dp i : ℂ)) -
            Matrix.diagonal (fun i => (dn i : ℂ))) * Uᴴ := by
            simp only [Δp, Δn, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, dp, dn]
              exact_mod_cast (by by_cases h : 0 ≤ ev i <;> simp [h] :
                max (ev i) 0 - max (-ev i) 0 = ev i)
            · simp [hij]
  have hpsd_p : Δp.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (le_max_right (ev i) 0)).mul_mul_conjTranspose_same U
  have hpsd_n : Δn.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (le_max_right (-ev i) 0)).mul_mul_conjTranspose_same U
  have hUU : Uᴴ * U = 1 := by
    have hmem := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
    exact hmem
  have htr_p : Δp.trace = ∑ i, (dp i : ℂ) := by
    rw [show Δp = U * Matrix.diagonal (fun i => (dp i : ℂ)) * Uᴴ from rfl,
      Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_n : Δn.trace = ∑ i, (dn i : ℂ) := by
    rw [show Δn = U * Matrix.diagonal (fun i => (dn i : ℂ)) * Uᴴ from rfl,
      Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hsum_eq : ∑ i, dp i = ∑ i, dn i := by
    have hsub0 : (∑ i, (dp i : ℂ)) - (∑ i, (dn i : ℂ)) = 0 := by
      rw [← htr_p, ← htr_n, ← Matrix.trace_sub, hdiff, htrH]
    exact_mod_cast sub_eq_zero.mp hsub0
  set c : ℝ := ∑ i, dp i
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ c := Finset.sum_nonneg fun i _ => le_max_right _ _
    have hc0 : c = 0 := le_antisymm hle hnn
    have hdn0 : ∑ i, dn i = 0 := hsum_eq.symm.trans hc0
    have hdp_zero : ∀ i, dp i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right (ev j) 0).mp hc0 i (Finset.mem_univ i)
    have hdn_zero : ∀ i, dn i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right (-ev j) 0).mp hdn0 i (Finset.mem_univ i)
    have hev0 : ∀ i, ev i = 0 := fun i => by
      have h1 : ev i ≤ 0 := (max_le_iff.mp (le_of_eq (hdp_zero i))).1
      have h2 : -ev i ≤ 0 := (max_le_iff.mp (le_of_eq (hdn_zero i))).1
      linarith
    apply hH_ne; rw [hspec]
    have : Matrix.diagonal (fun i => (ev i : ℂ)) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hev0]
    simp [this]
  refine ⟨((c⁻¹ : ℝ) : ℂ) • Δp, ((c⁻¹ : ℝ) : ℂ) • Δn,
    hpsd_p.smul (by exact_mod_cast le_of_lt (inv_pos.mpr hc_pos)),
    hpsd_n.smul (by exact_mod_cast le_of_lt (inv_pos.mpr hc_pos)),
    ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_smul, htr_p, smul_eq_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt hc_pos), Complex.ofReal_one]
  · rw [Matrix.trace_smul, htr_n, smul_eq_mul, ← Complex.ofReal_sum, ← hsum_eq,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc_pos), Complex.ofReal_one]
  · intro heq
    have h0 : ((c⁻¹ : ℝ) : ℂ) • H = 0 := by rw [← hdiff, smul_sub, heq, sub_self]
    exact hH_ne ((smul_eq_zero.mp h0).resolve_left (by exact_mod_cast inv_ne_zero (ne_of_gt hc_pos)))
  · have h0 : Φ (((c⁻¹ : ℝ) : ℂ) • Δp - ((c⁻¹ : ℝ) : ℂ) • Δn) = 0 := by
      rw [← smul_sub, hdiff, map_smul, hΦH, smul_zero]
    rw [map_sub] at h0; exact sub_eq_zero.mp h0

/-- **Grouped-Butterfly Classical Bottleneck.** -/
theorem grouped_butterfly_classical_bottleneck {k m : ℕ} (hkm : m < k) (grp : Fin k → Fin m) :
    ∃ g : Fin m, let kg := (Finset.univ.filter fun j => grp j = g).card
      2 ≤ kg ∧ ∀ φ : (Fin kg → ZMod 2) → ZMod 2, ∃ x y, x ≠ y ∧ φ x = φ y := by
  obtain ⟨g, hgt⟩ := exists_fiber_ge_two hkm grp
  refine ⟨g, hgt, fun φ => ?_⟩
  apply Fintype.exists_ne_map_eq_of_card_lt φ
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt; omega

end
end QLDPCEncodingBarriers
end
