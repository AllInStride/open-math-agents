import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
Proof of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R2.H1`:
A. A. Markov's 1946 topologizability criterion for countable groups (Klyachko-Olshanskii-Osin
2013, Lemma 2.1).
Credit: @AllInStride
-/

namespace OMA.Markov1946

open Set Filter
open scoped Pointwise

def evalWord {G : Type} [Group G] (g : G) (w : FreeGroup (Option G)) : G :=
  FreeGroup.lift (fun o : Option G => o.getD g) w

def genStep {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) (k : ℕ) : Finset G :=
  ({1} : Finset G) ∪ (Finset.range (k + 1)).image e ∪ (Finset.range (k + 1)).image (fun i => (e i)⁻¹)

def conjBall {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) : ℕ → Finset G
  | 0 => {1}
  | k + 1 => conjBall e k ∪ (genStep e k).biUnion (fun a => (conjBall e k).image (fun b => a * b))

lemma conjBall_mono {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) :
    Monotone (conjBall e) :=
  monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)

lemma one_mem_conjBall {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) (k : ℕ) :
    (1 : G) ∈ conjBall e k :=
  conjBall_mono e (Nat.zero_le k) (Finset.mem_singleton_self 1)

lemma mul_mem_conjBall {G : Type} [Group G] [DecidableEq G] (e : ℕ → G)
    (he : Function.Surjective e) (a : G) :
    ∃ r : ℕ, ∀ j : ℕ, ∀ b ∈ conjBall e j, a * b ∈ conjBall e (j + r + 1) := by
  obtain ⟨r, rfl⟩ := he a
  refine ⟨r, fun j b hb => ?_⟩
  let m := max j r
  have ha : e r ∈ genStep e m := by
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right j r)), rfl⟩
  have hbm : b ∈ conjBall e m := conjBall_mono e (le_max_left j r) hb
  have hmem : e r * b ∈ conjBall e (m + 1) := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨e r, ha, Finset.mem_image.mpr ⟨b, hbm, rfl⟩⟩
  exact conjBall_mono e (by omega) hmem

def ValidEntry {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) (n : ℕ)
    (t : ℕ × ℕ × G × Bool) : Prop :=
  t.1 < n ∧ t.2.1 ≤ t.1 ∧ t.2.2.1 ∈ conjBall e t.2.1

def entryWeight (n : ℕ) (t : ℕ × ℕ × G × Bool) : ℕ :=
  2 ^ (n - (t.1 - t.2.1))

def listWeight (n : ℕ) (L : List (ℕ × ℕ × G × Bool)) : ℕ :=
  (L.map (entryWeight n)).sum

def evalEntry {G : Type} [Group G] (x : ℕ → G) (t : ℕ × ℕ × G × Bool) : G :=
  t.2.2.1 * (if t.2.2.2 then x t.1 else (x t.1)⁻¹) * t.2.2.1⁻¹

def evalList {G : Type} [Group G] (x : ℕ → G) (L : List (ℕ × ℕ × G × Bool)) : G :=
  (L.map (evalEntry x)).prod

def entryToWord {G : Type} [Group G] (x : ℕ → G) (n : ℕ)
    (t : ℕ × ℕ × G × Bool) : FreeGroup (Option G) :=
  if t.1 < n then
    FreeGroup.of (some (evalEntry x t))
  else
    FreeGroup.of (some t.2.2.1) *
      (if t.2.2.2 then FreeGroup.of none else (FreeGroup.of none)⁻¹) *
      (FreeGroup.of (some t.2.2.1))⁻¹

def listToWord {G : Type} [Group G] (x : ℕ → G) (n : ℕ)
    (L : List (ℕ × ℕ × G × Bool)) (g : G) : FreeGroup (Option G) :=
  (L.map (entryToWord x n)).prod * (FreeGroup.of (some g))⁻¹

lemma evalWord_one_entryToWord {G : Type} [Group G] (x : ℕ → G) (n : ℕ)
    (t : ℕ × ℕ × G × Bool) :
    evalWord (1 : G) (entryToWord x n t) = if t.1 < n then evalEntry x t else 1 := by
  unfold entryToWord evalWord
  by_cases h1 : t.1 < n
  · simp [h1]
  · cases t.2.2.2 <;> simp [h1]

lemma evalWord_one_listToWord {G : Type} [Group G] (x : ℕ → G) (n : ℕ)
    (L : List (ℕ × ℕ × G × Bool)) (g : G) :
    evalWord (1 : G) (listToWord x n L g) =
      evalList x (L.filter (fun t => decide (t.1 < n))) * g⁻¹ := by
  unfold listToWord evalList
  have hprod : evalWord (1 : G) (L.map (entryToWord x n)).prod =
      ((L.filter (fun t => decide (t.1 < n))).map (evalEntry x)).prod := by
    induction L with
    | nil => simp [evalWord]
    | cons t ts ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      have hmul : evalWord (1 : G) (entryToWord x n t * (ts.map (entryToWord x n)).prod) =
          evalWord (1 : G) (entryToWord x n t) * evalWord (1 : G) (ts.map (entryToWord x n)).prod :=
        map_mul _ _ _
      rw [hmul, evalWord_one_entryToWord, ih]
      by_cases ht : t.1 < n
      · simp [ht]
      · simp [ht]
  have hmul : evalWord (1 : G) ((L.map (entryToWord x n)).prod * (FreeGroup.of (some g))⁻¹) =
      evalWord (1 : G) (L.map (entryToWord x n)).prod * evalWord (1 : G) ((FreeGroup.of (some g))⁻¹) :=
    map_mul _ _ _
  rw [hmul, hprod]
  simp [evalWord]

lemma evalWord_ext_listToWord {G : Type} [Group G] (x : ℕ → G) (n : ℕ) (xn : G)
    (L : List (ℕ × ℕ × G × Bool)) (g : G) (hL : ∀ t ∈ L, t.1 < n + 1) :
    evalWord xn (listToWord x n L g) =
      evalList (fun i => if i < n then x i else xn) L * g⁻¹ := by
  unfold listToWord evalList
  have hprod : evalWord xn (L.map (entryToWord x n)).prod =
      (L.map (evalEntry (fun i => if i < n then x i else xn))).prod := by
    induction L with
    | nil => simp [evalWord]
    | cons t ts ih =>
      simp only [List.map_cons, List.prod_cons]
      have hmul : evalWord xn (entryToWord x n t * (ts.map (entryToWord x n)).prod) =
          evalWord xn (entryToWord x n t) * evalWord xn (ts.map (entryToWord x n)).prod :=
        map_mul _ _ _
      rw [hmul, ih (fun u hu => hL u (List.mem_cons_of_mem t hu))]
      congr 1
      unfold entryToWord evalEntry evalWord
      by_cases h1 : t.1 < n
      · simp [h1]
      · cases t.2.2.2 <;> simp [h1]
  have hmul : evalWord xn ((L.map (entryToWord x n)).prod * (FreeGroup.of (some g))⁻¹) =
      evalWord xn (L.map (entryToWord x n)).prod * evalWord xn ((FreeGroup.of (some g))⁻¹) :=
    map_mul _ _ _
  rw [hmul, hprod]
  simp [evalWord]

def validEntries {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) (n : ℕ) :
    Finset (ℕ × ℕ × G × Bool) :=
  (Finset.range n).biUnion fun i =>
    (Finset.range (i + 1)).biUnion fun j =>
      (conjBall e j).biUnion fun b =>
        ({true, false} : Finset Bool).image fun s => (i, j, b, s)

lemma mem_validEntries {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) (n : ℕ)
    (t : ℕ × ℕ × G × Bool) :
    t ∈ validEntries e n ↔ ValidEntry e n t := by
  rcases t with ⟨i, j, b, s⟩
  simp only [validEntries, ValidEntry, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', b', hb', s', _, rfl, rfl, rfl, rfl⟩
    exact ⟨hi', Nat.lt_succ_iff.mp hj', hb'⟩
  · rintro ⟨hi, hj, hb⟩
    refine ⟨i, hi, j, Nat.lt_succ_of_le hj, b, hb, s, ?_, rfl, rfl, rfl, rfl⟩
    cases s <;> simp

def listsUpTo {α : Type} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | m + 1 => listsUpTo A m ∪ A.biUnion (fun a => (listsUpTo A m).image (fun L => a :: L))

lemma mem_listsUpTo {α : Type} [DecidableEq α] (A : Finset α) :
    ∀ m (L : List α), L ∈ listsUpTo A m ↔ L.length ≤ m ∧ ∀ a ∈ L, a ∈ A := by
  intro m
  induction m with
  | zero =>
    intro L
    cases L with
    | nil => simp [listsUpTo]
    | cons a ts => simp [listsUpTo]
  | succ m ih =>
    intro L
    simp only [listsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro (⟨hlen, hall⟩ | ⟨a, ha, L', ⟨hlen, hall⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hlen, hall⟩
      · refine ⟨Nat.succ_le_succ hlen, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hall x hx'
    · rintro ⟨hlen, hall⟩
      cases L with
      | nil => left; exact ⟨Nat.zero_le m, fun _ h => nomatch h⟩
      | cons a ts =>
        right
        refine ⟨a, hall a (List.mem_cons_self), ts,
          ⟨Nat.le_of_succ_le_succ hlen, fun x hx => hall x (List.mem_cons_of_mem a hx)⟩, rfl⟩

lemma listWeight_scale {G : Type} [Group G] (n m : ℕ) (hnm : n ≤ m)
    (L : List (ℕ × ℕ × G × Bool)) (hL : ∀ t ∈ L, t.1 < n) :
    listWeight m L = 2 ^ (m - n) * listWeight n L := by
  induction L with
  | nil => simp [listWeight]
  | cons t ts ih =>
    have ht : t.1 < n := hL t (List.mem_cons_self)
    have hts : ∀ u ∈ ts, u.1 < n := fun u hu => hL u (List.mem_cons_of_mem t hu)
    simp only [listWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hts, mul_add]
    congr 1
    unfold entryWeight
    have hsub : m - (t.1 - t.2.1) = (m - n) + (n - (t.1 - t.2.1)) := by omega
    rw [hsub, pow_add]

lemma listWeight_filter_le {G : Type} [Group G] (n : ℕ) (p : (ℕ × ℕ × G × Bool) → Bool)
    (L : List (ℕ × ℕ × G × Bool)) :
    listWeight n (L.filter p) ≤ listWeight n L := by
  induction L with
  | nil => simp [listWeight]
  | cons t ts ih =>
    simp only [listWeight, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    cases p t <;> simp <;> omega

lemma length_le_of_listWeight {G : Type} [Group G] (n : ℕ)
    (L : List (ℕ × ℕ × G × Bool)) (hL : ∀ t ∈ L, t.1 < n + 1)
    (hwt : listWeight (n + 1) L < 2 ^ (n + 1)) :
    L.length ≤ 2 ^ n := by
  have h2len : 2 * L.length ≤ listWeight (n + 1) L := by
    clear hwt
    induction L with
    | nil => simp [listWeight]
    | cons t ts ih =>
      have ht : t.1 < n + 1 := hL t List.mem_cons_self
      have hts := ih (fun u hu => hL u (List.mem_cons_of_mem t hu))
      simp only [listWeight, List.map_cons, List.sum_cons, List.length_cons] at hts ⊢
      have hge2 : 2 ≤ entryWeight (n + 1) t := by
        unfold entryWeight
        have hexp : 1 ≤ n + 1 - (t.1 - t.2.1) := by omega
        calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (n + 1 - (t.1 - t.2.1)) := Nat.pow_le_pow_right (by omega) hexp
      omega
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

def Inv {G : Type} [Group G] [DecidableEq G] (e : ℕ → G) (n : ℕ) (x : ℕ → G) : Prop :=
  ∀ k < n, e k ≠ 1 → ∀ L : List (ℕ × ℕ × G × Bool),
    (∀ t ∈ L, ValidEntry e n t) →
    listWeight n L < 2 ^ (n - k) →
    evalList x L ≠ e k

lemma inv_step {G : Type} [Group G] [DecidableEq G] (e : ℕ → G)
    (hM : ∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, evalWord (1 : G) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, evalWord g w ≠ 1)
    (n : ℕ) (x : ℕ → G) (hInv : Inv e n x) :
    ∃ xn : G, xn ≠ 1 ∧ Inv e (n + 1) (fun i => if i < n then x i else xn) := by
  classical
  let S : Finset (FreeGroup (Option G)) :=
    ((Finset.range (n + 1)).filter (fun k => e k ≠ 1)).biUnion fun k =>
      ((listsUpTo (validEntries e (n + 1)) (2 ^ n)).filter
        (fun L => listWeight (n + 1) L < 2 ^ (n + 1 - k))).image
        (fun L => listToWord x n L (e k))
  have hS1 : ∀ w ∈ S, evalWord (1 : G) w ≠ 1 := by
    intro w hw
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hw
    rcases hw with ⟨k, ⟨hk_lt, hk_ne⟩, L, ⟨hLmem, hLwt⟩, rfl⟩
    rw [evalWord_one_listToWord]
    have hLvalid : ∀ t ∈ L, ValidEntry e (n + 1) t := fun t ht =>
      (mem_validEntries e (n + 1) t).mp (((mem_listsUpTo _ _ _).mp hLmem).2 t ht)
    intro heq
    let L' := L.filter (fun t => decide (t.1 < n))
    have hprod_eq : evalList x L' = e k := mul_inv_eq_one.mp heq
    have hL'valid : ∀ t ∈ L', ValidEntry e n t := by
      intro t ht
      rw [List.mem_filter, decide_eq_true_eq] at ht
      exact ⟨ht.2, (hLvalid t ht.1).2.1, (hLvalid t ht.1).2.2⟩
    have hL'wt_le : listWeight (n + 1) L' ≤ listWeight (n + 1) L :=
      listWeight_filter_le (n + 1) _ L
    by_cases hkn : k = n
    · subst k
      have hlt2 : listWeight (n + 1) L' < 2 := by
        have h1 : n + 1 - n = 1 := by omega
        rw [h1, pow_one] at hLwt
        omega
      cases hL'eq : L' with
      | nil =>
        rw [hL'eq] at hprod_eq
        simp [evalList] at hprod_eq
        exact hk_ne hprod_eq.symm
      | cons t ts =>
        have ht : ValidEntry e n t := hL'valid t (hL'eq ▸ List.mem_cons_self)
        have hge4 : 4 ≤ entryWeight (n + 1) t := by
          unfold entryWeight
          have hexp : 2 ≤ n + 1 - (t.1 - t.2.1) := by have := ht.1; omega
          calc 4 = 2 ^ 2 := by ring
          _ ≤ 2 ^ (n + 1 - (t.1 - t.2.1)) := Nat.pow_le_pow_right (by omega) hexp
        rw [hL'eq] at hlt2
        simp only [listWeight, List.map_cons, List.sum_cons] at hlt2
        omega
    · have hk_lt_n : k < n := by omega
      have hscale : listWeight (n + 1) L' = 2 * listWeight n L' := by
        have hs := listWeight_scale n (n + 1) (Nat.le_succ n) L' (fun t ht => (hL'valid t ht).1)
        simpa using hs
      have hpow : 2 ^ (n + 1 - k) = 2 * 2 ^ (n - k) := by
        have hexp : n + 1 - k = (n - k) + 1 := by omega
        rw [hexp, pow_succ, mul_comm]
      have hL'wt : listWeight n L' < 2 ^ (n - k) := by omega
      exact hInv k hk_lt_n hk_ne L' hL'valid hL'wt hprod_eq
  obtain ⟨xn, hxn1, hxnS⟩ := hM S hS1
  refine ⟨xn, hxn1, ?_⟩
  intro k hk_lt hk_ne L hLvalid hLwt hprod
  have hwt_lt : listWeight (n + 1) L < 2 ^ (n + 1) := by
    calc listWeight (n + 1) L < 2 ^ (n + 1 - k) := hLwt
    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlen : L.length ≤ 2 ^ n :=
    length_le_of_listWeight n L (fun t ht => (hLvalid t ht).1) hwt_lt
  have hLmem : L ∈ listsUpTo (validEntries e (n + 1)) (2 ^ n) :=
    (mem_listsUpTo _ _ _).mpr ⟨hlen, fun t ht => (mem_validEntries e (n + 1) t).mpr (hLvalid t ht)⟩
  have hwS : listToWord x n L (e k) ∈ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨k, ⟨hk_lt, hk_ne⟩, L, ⟨hLmem, hLwt⟩, rfl⟩
  have hne := hxnS _ hwS
  rw [evalWord_ext_listToWord x n xn L (e k) (fun t ht => (hLvalid t ht).1)] at hne
  exact hne (by rw [hprod, mul_inv_cancel])

lemma evalList_congr {G : Type} [Group G] (x y : ℕ → G) (n : ℕ)
    (hxy : ∀ i < n, x i = y i) (L : List (ℕ × ℕ × G × Bool)) (hL : ∀ t ∈ L, t.1 < n) :
    evalList x L = evalList y L := by
  unfold evalList
  congr 1
  apply List.map_congr_left
  intro t ht
  unfold evalEntry
  rw [hxy t.1 (hL t ht)]

lemma evalList_reverse_flip {G : Type} [Group G] (x : ℕ → G) (L : List (ℕ × ℕ × G × Bool)) :
    evalList x (L.reverse.map (fun t => (t.1, t.2.1, t.2.2.1, !t.2.2.2))) = (evalList x L)⁻¹ := by
  induction L with
  | nil => simp [evalList]
  | cons t ts ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      evalList, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih]
    congr 1
    rcases t with ⟨i, j, b, s⟩
    cases s <;> simp [evalEntry] <;> group

lemma evalList_conj {G : Type} [Group G] (x : ℕ → G) (a : G) (r : ℕ)
    (L : List (ℕ × ℕ × G × Bool)) :
    evalList x (L.map (fun t => (t.1, t.2.1 + r + 1, a * t.2.2.1, t.2.2.2))) =
      a * evalList x L * a⁻¹ := by
  induction L with
  | nil => simp [evalList]
  | cons t ts ih =>
    simp only [List.map_cons, evalList, List.prod_cons] at ih ⊢
    rw [ih]
    unfold evalEntry
    cases t.2.2.2 <;> group

end OMA.Markov1946

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2.H1 := by
  intro G _ hcnt hM
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  -- Construct tower of sequences satisfying `Inv e n`
  let tower : ∀ n : ℕ, {f : ℕ → G // OMA.Markov1946.Inv e n f ∧ ∀ i < n, f i ≠ 1} :=
    Nat.rec
      ⟨fun _ => 1, fun k hk => (Nat.not_lt_zero k hk).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩
      (fun m cur =>
        let hex := OMA.Markov1946.inv_step e hM m cur.1 cur.2.1
        let xm := Classical.choose hex
        let hxm := Classical.choose_spec hex
        ⟨fun i => if i < m then cur.1 i else xm, hxm.2, fun i hi => by
          by_cases him : i < m
          · simpa [him] using cur.2.2 i him
          · simpa [him] using hxm.1⟩)
  have htower_agree : ∀ m n i, i < m → m ≤ n → (tower n).1 i = (tower m).1 i := by
    intro m n i him hmn
    induction hmn with
    | refl => rfl
    | @step k hmk ih =>
      have hik : i < k := lt_of_lt_of_le him hmk
      dsimp only [tower]
      rw [if_pos hik]
      exact ih
  let x : ℕ → G := fun i => (tower (i + 1)).1 i
  have hx_eq : ∀ n i, i < n → (tower n).1 i = x i := fun n i hin =>
    htower_agree (i + 1) n i (Nat.lt_succ_self i) hin
  have hx_ne : ∀ i : ℕ, x i ≠ 1 := fun i => (tower (i + 1)).2.2 i (Nat.lt_succ_self i)
  have hx_inv : ∀ n : ℕ, OMA.Markov1946.Inv e n x := by
    intro n k hk hne L hLvalid hLwt
    have hcongr := OMA.Markov1946.evalList_congr (tower n).1 x n (hx_eq n) L (fun t ht => (hLvalid t ht).1)
    rw [← hcongr]
    exact (tower n).2.1 k hk hne L hLvalid hLwt
  -- Define neighborhood base sets `U k`
  let U : ℕ → Set G := fun k =>
    {g : G | ∃ (n : ℕ) (L : List (ℕ × ℕ × G × Bool)),
      k ≤ n ∧
      (∀ t ∈ L, OMA.Markov1946.ValidEntry e n t) ∧
      OMA.Markov1946.listWeight n L < 2 ^ (n - k) ∧
      OMA.Markov1946.evalList x L = g}
  have hU_anti : Antitone U := by
    intro k₁ k₂ hk g ⟨n, L, hkn, hvalid, hwt, hprod⟩
    refine ⟨n, L, le_trans hk hkn, hvalid, ?_, hprod⟩
    exact lt_of_lt_of_le hwt (Nat.pow_le_pow_right (by omega) (by omega))
  let B : GroupFilterBasis G :=
    { sets := Set.range U
      nonempty := ⟨U 0, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨U (max k₁ k₂), ⟨max k₁ k₂, rfl⟩,
          Set.subset_inter (hU_anti (le_max_left k₁ k₂)) (hU_anti (le_max_right k₁ k₂))⟩
      one' := by
        rintro _ ⟨k, rfl⟩
        exact ⟨k, [], le_rfl, (fun _ h => nomatch h), by simp [OMA.Markov1946.listWeight],
          by simp [OMA.Markov1946.evalList]⟩
      mul' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨U (k + 1), ⟨k + 1, rfl⟩, ?_⟩
        intro z hz
        rcases Set.mem_mul.mp hz with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
        rcases hg₁ with ⟨n₁, L₁, hk₁, hv₁, hw₁, hp₁⟩
        rcases hg₂ with ⟨n₂, L₂, hk₂, hv₂, hw₂, hp₂⟩
        let n := max n₁ n₂
        have hn₁ : n₁ ≤ n := le_max_left n₁ n₂
        have hn₂ : n₂ ≤ n := le_max_right n₁ n₂
        have hkn : k + 1 ≤ n := le_trans hk₁ hn₁
        refine ⟨n, L₁ ++ L₂, by omega, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_append.mp ht with ht₁ | ht₂
          · exact ⟨lt_of_lt_of_le (hv₁ t ht₁).1 hn₁, (hv₁ t ht₁).2.1, (hv₁ t ht₁).2.2⟩
          · exact ⟨lt_of_lt_of_le (hv₂ t ht₂).1 hn₂, (hv₂ t ht₂).2.1, (hv₂ t ht₂).2.2⟩
        · have hs₁ : OMA.Markov1946.listWeight n L₁ < 2 ^ (n - (k + 1)) := by
            rw [OMA.Markov1946.listWeight_scale n₁ n hn₁ L₁ (fun t ht => (hv₁ t ht).1)]
            have hexp : n - (k + 1) = (n - n₁) + (n₁ - (k + 1)) := by omega
            rw [hexp, pow_add]
            exact Nat.mul_lt_mul_of_pos_left hw₁ (Nat.two_pow_pos _)
          have hs₂ : OMA.Markov1946.listWeight n L₂ < 2 ^ (n - (k + 1)) := by
            rw [OMA.Markov1946.listWeight_scale n₂ n hn₂ L₂ (fun t ht => (hv₂ t ht).1)]
            have hexp : n - (k + 1) = (n - n₂) + (n₂ - (k + 1)) := by omega
            rw [hexp, pow_add]
            exact Nat.mul_lt_mul_of_pos_left hw₂ (Nat.two_pow_pos _)
          have happ : OMA.Markov1946.listWeight n (L₁ ++ L₂) =
              OMA.Markov1946.listWeight n L₁ + OMA.Markov1946.listWeight n L₂ := by
            simp [OMA.Markov1946.listWeight]
          have hpow : 2 ^ (n - k) = 2 ^ (n - (k + 1)) + 2 ^ (n - (k + 1)) := by
            have hexp : n - k = (n - (k + 1)) + 1 := by omega
            rw [hexp, pow_succ]; ring
          omega
        · rw [← hp₁, ← hp₂]
          simp [OMA.Markov1946.evalList]
      inv' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨U k, ⟨k, rfl⟩, ?_⟩
        intro g hg
        rcases hg with ⟨n, L, hkn, hv, hw, hp⟩
        change g⁻¹ ∈ U k
        refine ⟨n, L.reverse.map (fun t => (t.1, t.2.1, t.2.2.1, !t.2.2.2)), hkn, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
          exact hv u (List.mem_reverse.mp hu)
        · have heq : OMA.Markov1946.listWeight n (L.reverse.map (fun t => (t.1, t.2.1, t.2.2.1, !t.2.2.2))) =
              OMA.Markov1946.listWeight n L := by
            simp only [OMA.Markov1946.listWeight, List.map_map, Function.comp_def,
              List.map_reverse, List.sum_reverse]
            rfl
          rwa [heq]
        · rw [OMA.Markov1946.evalList_reverse_flip, hp]
      conj' := by
        rintro a _ ⟨k, rfl⟩
        obtain ⟨r, hr⟩ := OMA.Markov1946.mul_mem_conjBall e he a
        refine ⟨U (k + r + 1), ⟨k + r + 1, rfl⟩, ?_⟩
        intro g hg
        rcases hg with ⟨n, L, hkn, hv, hw, hp⟩
        change a * g * a⁻¹ ∈ U k
        have hsub : ∀ u ∈ L, u.2.1 + r + 1 ≤ u.1 := by
          intro u hu
          have hu_wt : OMA.Markov1946.entryWeight n u ≤ OMA.Markov1946.listWeight n L :=
            List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hu)
          have hu_lt : 2 ^ (n - (u.1 - u.2.1)) < 2 ^ (n - (k + r + 1)) := lt_of_le_of_lt hu_wt hw
          have hexp_lt : n - (u.1 - u.2.1) < n - (k + r + 1) := by
            by_contra hge
            push Not at hge
            exact not_le_of_gt hu_lt (Nat.pow_le_pow_right (by omega) hge)
          have hu1 := (hv u hu).1
          have hu2 := (hv u hu).2.1
          omega
        refine ⟨n, L.map (fun t => (t.1, t.2.1 + r + 1, a * t.2.2.1, t.2.2.2)), by omega, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
          have hu_valid := hv u hu
          exact ⟨hu_valid.1, hsub u hu, hr u.2.1 u.2.2.1 hu_valid.2.2⟩
        · have hscale_conj : OMA.Markov1946.listWeight n
              (L.map (fun t => (t.1, t.2.1 + r + 1, a * t.2.2.1, t.2.2.2))) =
              2 ^ (r + 1) * OMA.Markov1946.listWeight n L := by
            clear hp hw
            induction L with
            | nil => simp [OMA.Markov1946.listWeight]
            | cons u us ih =>
              have hu := hsub u List.mem_cons_self
              have huv := hv u List.mem_cons_self
              have ih' := ih (fun v hv' => hv v (List.mem_cons_of_mem u hv'))
                (fun v hv' => hsub v (List.mem_cons_of_mem u hv'))
              simp only [OMA.Markov1946.listWeight, List.map_cons, List.sum_cons] at ih' ⊢
              rw [ih', mul_add]
              congr 1
              unfold OMA.Markov1946.entryWeight
              have hexp : n - (u.1 - (u.2.1 + r + 1)) = (r + 1) + (n - (u.1 - u.2.1)) := by
                have := huv.1; have := huv.2.1; omega
              rw [hexp, pow_add]
          rw [hscale_conj]
          have hpow : 2 ^ (n - k) = 2 ^ (r + 1) * 2 ^ (n - (k + r + 1)) := by
            have hexp : n - k = (r + 1) + (n - (k + r + 1)) := by omega
            rw [hexp, pow_add]
          rw [hpow]
          exact Nat.mul_lt_mul_of_pos_left hw (Nat.two_pow_pos _)
        · rw [OMA.Markov1946.evalList_conj, hp] }
  let : TopologicalSpace G := B.topology
  have : IsTopologicalGroup G := B.isTopologicalGroup
  have hT2 : T2Space G := by
    rw [IsTopologicalGroup.t2Space_iff_one_closed, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro a ha
    have ha1 : a ≠ 1 := by simpa using ha
    have hainv1 : a⁻¹ ≠ 1 := inv_ne_one.mpr ha1
    obtain ⟨k, hk⟩ := he a⁻¹
    have hUk : U k ∈ nhds (1 : G) := by
      rw [B.nhds_one_eq, FilterBasis.mem_filter_iff]
      exact ⟨U k, ⟨k, rfl⟩, Set.Subset.rfl⟩
    have hcont : ContinuousAt (fun y : G => a⁻¹ * y) a := (continuous_const_mul a⁻¹).continuousAt
    have hpre : (fun y : G => a⁻¹ * y) ⁻¹' (U k) ∈ nhds a := by
      have h1 : a⁻¹ * a = 1 := inv_mul_cancel a
      exact hcont.preimage_mem_nhds (h1.symm ▸ hUk)
    refine Filter.mem_of_superset hpre ?_
    intro y hy hy1
    have hy1' : y = 1 := Set.mem_singleton_iff.mp hy1
    rw [Set.mem_preimage, hy1', mul_one] at hy
    rcases hy with ⟨n, L, hkn, hv, hw, hp⟩
    have hvalid' : ∀ t ∈ L, OMA.Markov1946.ValidEntry e (n + 1) t := fun t ht =>
      ⟨Nat.lt_succ_of_lt (hv t ht).1, (hv t ht).2.1, (hv t ht).2.2⟩
    have hwt' : OMA.Markov1946.listWeight (n + 1) L < 2 ^ (n + 1 - k) := by
      rw [OMA.Markov1946.listWeight_scale n (n + 1) (Nat.le_succ n) L (fun t ht => (hv t ht).1)]
      have h1 : n + 1 - n = 1 := by omega
      have hexp : n + 1 - k = 1 + (n - k) := by omega
      rw [h1, hexp, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hw (Nat.two_pow_pos 1)
    exact hx_inv (n + 1) k (by omega) (hk.symm ▸ hainv1) L hvalid' hwt' (hp.trans hk.symm)
  have hnd : ¬ DiscreteTopology G := by
    intro hdisc
    have h1 : ({1} : Set G) ∈ nhds (1 : G) := by
      rw [nhds_discrete G]
      exact Filter.mem_pure.mpr rfl
    rw [B.nhds_one_eq, FilterBasis.mem_filter_iff] at h1
    rcases h1 with ⟨_, ⟨k, rfl⟩, hsub⟩
    have hxmem : x (k + 1) ∈ U k := by
      refine ⟨k + 2, [(k + 1, 0, 1, true)], by omega, ?_, ?_, ?_⟩
      · intro t ht
        rw [List.mem_singleton.mp ht]
        exact ⟨by omega, Nat.zero_le _, OMA.Markov1946.one_mem_conjBall e 0⟩
      · simp [OMA.Markov1946.listWeight, OMA.Markov1946.entryWeight]
      · simp [OMA.Markov1946.evalList, OMA.Markov1946.evalEntry]
    exact hx_ne (k + 1) (Set.mem_singleton_iff.mp (hsub hxmem))
  exact ⟨B.topology, B.isTopologicalGroup, hT2, hnd⟩
