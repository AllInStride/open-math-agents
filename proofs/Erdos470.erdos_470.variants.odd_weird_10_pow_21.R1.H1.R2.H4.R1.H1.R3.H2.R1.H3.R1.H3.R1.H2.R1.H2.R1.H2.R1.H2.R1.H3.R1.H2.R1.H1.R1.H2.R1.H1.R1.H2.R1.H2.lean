import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @AllInStride
/-! A subcase of Fang's bound on odd weird numbers (https://arxiv.org/abs/2207.12906).
   The 3, 7, 19 prefix supplies a finite interval of divisor sums.
   Abundance bounds the fourth prime by 88. Extending the interval over
   the remaining prime powers leaves five possible even excesses, which
   are excluded by the odd cofactor search. -/


/-
# Small-excess coverage for the 3, 7, 19 prefix

The proper divisors of 3591 cover the interval from 46 through 2763.
Below 46, the only positive even gaps are 2, 6, 14, 18 and 42.
Taking complements turns a represented excess into a pseudoperfect sum.

The complementary-divisor argument is adapted from work by `bdolan02` in
the following Open Math Agents proofs:

* https://github.com/lefttosolve2/open-math-agents/pull/235310
* https://github.com/lefttosolve2/open-math-agents/pull/235023

In particular, see the `pseudoperfect_of_complement` lemma reused by the
later 3/7-branch proof at
https://github.com/lefttosolve2/open-math-agents/blob/823c119b334d39c521ba9383ccf6c8c97cb6f1af/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.lean
-/

namespace Erdos470Wide

open Finset ArithmeticFunction

/-- A subset of the proper divisors whose sum is the excess complements to a
subset summing to `n`.  This is the small specialization of the cited
`bdolan02` complement argument. -/
private lemma pseudoperfect_of_excess_subset {n E : ℕ}
    (hn : 0 < n)
    (hproper : (∑ d ∈ n.properDivisors, d) = n + E)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors) (hsum : ∑ d ∈ s, d = E) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hsplit := sum_sdiff (f := fun d : ℕ => d) hsub
  omega

def Represented (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ d ∈ s, d = x

def prefixDivisors : List ℕ :=
  [1, 3, 7, 9, 19, 21, 27, 57, 63, 133]

/-- Capped subset-sum dynamic program.  Capping keeps the executable
certificate linear in the target interval rather than exponential in the
number of divisors. -/
private def reachable (cap : ℕ) : List ℕ → Finset ℕ
  | [] => {0}
  | d :: ds =>
      let old := reachable cap ds
      old ∪ (old.image (d + ·)).filter (· ≤ cap)

private lemma mem_reachable_is_represented {cap x : ℕ} {ds : List ℕ}
    (hnd : ds.Nodup) (hx : x ∈ reachable cap ds) :
    Represented ds.toFinset x := by
  induction ds generalizing x with
  | nil =>
      simp only [reachable, mem_singleton] at hx
      subst x
      exact ⟨∅, empty_subset _, by simp⟩
  | cons d ds ih =>
      have hdmem : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hnd' : ds.Nodup := (List.nodup_cons.mp hnd).2
      simp only [reachable, mem_union, mem_filter, mem_image] at hx
      rcases hx with hx | ⟨⟨y, hy, rfl⟩, _⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hx
        exact ⟨s, hs.trans (by simp), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hy
        have hdnot : d ∉ s := fun h => hdmem (List.mem_toFinset.mp (hs h))
        refine ⟨insert d s, ?_, ?_⟩
        · simpa only [List.toFinset_cons] using insert_subset_insert d hs
        · rw [sum_insert hdnot, hsum]

set_option maxHeartbeats 1200000 in
private lemma prefix_check :
    ∀ x ∈ Finset.Icc 46 294, x ∈ reachable 294 prefixDivisors := by
  decide +kernel

private lemma represented_mono {S T : Finset ℕ} {x : ℕ}
    (hST : S ⊆ T) (hx : Represented S x) : Represented T x := by
  obtain ⟨s, hs, hsum⟩ := hx
  exact ⟨s, hs.trans hST, hsum⟩

/-- Append one coin to an already covered interval.  The inequality on `a`
is precisely what makes the translated old interval overlap the old one. -/
private lemma represented_insert_interval {S : Finset ℕ} {L U a : ℕ}
    (hcov : ∀ x, L ≤ x → x ≤ U → Represented S x)
    (hLpos : 0 < L) (hLU : L ≤ U) (ha : a ∉ S) (haU : a ≤ U - L + 1) :
    ∀ x, L ≤ x → x ≤ U + a → Represented (insert a S) x := by
  intro x hxL hxU
  by_cases hxold : x ≤ U
  · exact represented_mono (subset_insert a S) (hcov x hxL hxold)
  · have hale : a ≤ x := by omega
    have hxaL : L ≤ x - a := by omega
    have hxaU : x - a ≤ U := by omega
    obtain ⟨s, hs, hsum⟩ := hcov (x - a) hxaL hxaU
    have hanot : a ∉ s := fun h => ha (hs h)
    refine ⟨insert a s, insert_subset_insert a hs, ?_⟩
    rw [sum_insert hanot, hsum]
    omega

theorem cover_seed :
    ∀ x, 46 ≤ x → x ≤ 294 → Represented prefixDivisors.toFinset x := by
  intro x hx46 hx294
  exact mem_reachable_is_represented (by decide : prefixDivisors.Nodup)
    (prefix_check x (Finset.mem_Icc.mpr ⟨hx46, hx294⟩))

/-- Every representable excess gives a pseudoperfect sum by complementation. -/
theorem excess_le_forty_five {n E : ℕ}
    (hw : n.Weird) (hsigma : sigma 1 n = 2 * n + E)
    (hbase : 46 ≤ E → Represented n.properDivisors E) : E ≤ 45 := by
  by_contra hE
  have hproper : (∑ d ∈ n.properDivisors, d) = n + E := by
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply, hsigma] at hdiv
    omega
  obtain ⟨s, hsS, hsum⟩ := hbase (by omega)
  exact hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper hsS hsum)

private lemma small_check :
    ∀ k ∈ Finset.Icc 1 22, k + k = 2 ∨ k + k = 6 ∨ k + k = 14 ∨
      k + k = 18 ∨ k + k = 42 ∨ k + k ∈ reachable 44 prefixDivisors := by
  decide +kernel

theorem excess_mem_of_small_even {n E : ℕ}
    (hd : 3591 ∣ n) (hn : 3591 < n)
    (hw : n.Weird)
    (hsigma : sigma 1 n = 2 * n + E)
    (hEpos : 0 < E)
    (hEle : E ≤ 45)
    (hEven : Even E) :
    E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18 ∨ E = 42 := by
  have hproper : (∑ d ∈ n.properDivisors, d) = n + E := by
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply, hsigma] at hdiv
    omega
  have hprefix : prefixDivisors.toFinset ⊆ n.properDivisors := by
    intro d hdm
    have hdD := (by decide : ∀ j ∈ prefixDivisors.toFinset, j ∣ 3591) d hdm
    exact Nat.mem_properDivisors.mpr
      ⟨hdD.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hdD) hn⟩
  obtain ⟨k, rfl⟩ := hEven
  have hc := small_check k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  by_contra hbad
  have hmem : k + k ∈ reachable 44 prefixDivisors := by
    rcases hc with h | h | h | h | h | h
    · exact (hbad (.inl h)).elim
    · exact (hbad (.inr (.inl h))).elim
    · exact (hbad (.inr (.inr (.inl h)))).elim
    · exact (hbad (.inr (.inr (.inr (.inl h))))).elim
    · exact (hbad (.inr (.inr (.inr (.inr h))))).elim
    · exact h
  obtain ⟨s, hs, hsum⟩ :=
    mem_reachable_is_represented (by decide : prefixDivisors.Nodup) hmem
  exact hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper (hs.trans hprefix) hsum)

end Erdos470Wide


namespace W470

def Bad (n s : ℕ) : Prop :=
  s = 2 * n + 2 ∨ s = 2 * n + 6 ∨ s = 2 * n + 14 ∨ s = 2 * n + 18 ∨ s = 2 * n + 42

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => geo p j * p + 1

def number (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => x.1 ^ x.2).prod

def total (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => geo x.1 x.2).prod

private theorem geo_pos (p e : ℕ) : 0 < geo p e := by
  cases e <;> simp [geo]

private theorem pow_pos_of {p e : ℕ} (hp : 0 < p) : 0 < p ^ e := by
  positivity

private theorem geo_ge_pow {p e : ℕ} (_hp : 0 < p) : p ^ e ≤ geo p e := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, pow_succ]
      exact Nat.mul_le_mul_right p ih |>.trans (Nat.le_add_right _ _)

private theorem geo_gt_pow {p e : ℕ} (hp : 0 < p) (he : 0 < e) :
    p ^ e < geo p e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [geo, pow_succ]
  have h := geo_ge_pow (p := p) (e := j) hp
  nlinarith

private theorem geo_tel {p e : ℕ} (hp : 0 < p) :
    geo p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [geo, Nat.sub_add_cancel hp]
  | succ e ih =>
      rw [geo, pow_succ]
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
      nlinarith

private theorem geo_ratio {p e lo : ℕ} (hl : 2 ≤ lo) (hp : lo ≤ p) (_he : 0 < e) :
    geo p e * (lo - 1) < p ^ e * lo := by
  have hp0 : 0 < p := by omega
  have hlo0 : 0 < lo := by omega
  have hbasic : geo p e * (p - 1) < p ^ e * p := by
    have ht := geo_tel (p := p) (e := e) hp0
    rw [pow_succ] at ht
    omega
  have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm lo p]
    omega
  have h1 := Nat.mul_le_mul_left (geo p e) hcross
  have h2 := Nat.mul_lt_mul_of_pos_left hbasic hlo0
  have h3 : geo p e * (p * (lo - 1)) < p ^ e * (p * lo) := by
    nlinarith
  have h3' : p * (geo p e * (lo - 1)) < p * (p ^ e * lo) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using h3
  exact (Nat.mul_lt_mul_left hp0).mp h3'

private theorem total_pos (fs : List (ℕ × ℕ)) : 0 < total fs := by
  induction fs with
  | nil => simp [total]
  | cons x fs ih =>
      simp only [total, List.map_cons, List.prod_cons]
      exact Nat.mul_pos (geo_pos _ _) ih

private theorem number_pos (fs : List (ℕ × ℕ))
    (hp : ∀ x ∈ fs, 0 < x.1) : 0 < number fs := by
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      simp only [number, List.map_cons, List.prod_cons]
      exact Nat.mul_pos (pow_pos_of (hp x (by simp)))
        (ih (fun y hy => hp y (by simp [hy])))

private theorem total_ge_number (fs : List (ℕ × ℕ))
    (hp : ∀ x ∈ fs, 0 < x.1) : number fs ≤ total fs := by
  induction fs with
  | nil => simp [number, total]
  | cons x fs ih =>
      simp only [number, total, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (geo_ge_pow (hp x (by simp)))
        (ih (fun y hy => hp y (by simp [hy])))

private theorem total_gt_number (fs : List (ℕ × ℕ)) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, 0 < x.1 ∧ 0 < x.2) : number fs < total fs := by
  cases fs with
  | nil => contradiction
  | cons x fs =>
      simp only [number, total, List.map_cons, List.prod_cons]
      have hx := hp x (by simp)
      have htailp : ∀ y ∈ fs, 0 < y.1 := fun y hy => (hp y (by simp [hy])).1
      have htail := total_ge_number fs htailp
      have hpos := number_pos fs htailp
      have hfirst := Nat.mul_lt_mul_of_pos_right (geo_gt_pow hx.1 hx.2) hpos
      have hsecond := Nat.mul_le_mul_left (geo x.1 x.2) htail
      exact hfirst.trans_le hsecond

private theorem ratio_list (fs : List (ℕ × ℕ)) {lo : ℕ} (hl : 2 ≤ lo)
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2) (hne : fs ≠ []) :
    total fs * (lo - 1) ^ fs.length < number fs * lo ^ fs.length := by
  cases fs with
  | nil => contradiction
  | cons x fs =>
      have hx := hp x (by simp)
      have hf := geo_ratio hl hx.1 hx.2
      have htail : total fs * (lo - 1) ^ fs.length ≤
          number fs * lo ^ fs.length := by
        by_cases hempty : fs = []
        · subst fs
          simp [number, total]
        · exact (ratio_list fs hl (fun y hy => hp y (by simp [hy])) hempty).le
      have htpos : 0 < total fs * (lo - 1) ^ fs.length := by
        exact Nat.mul_pos (total_pos fs) (pow_pos (by omega) _)
      have hfirst := Nat.mul_lt_mul_of_pos_right hf htpos
      have hsecond := Nat.mul_le_mul_left (x.1 ^ x.2 * lo) htail
      have hstep := hfirst.trans_le hsecond
      simpa [number, total, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hstep

private theorem lo_pow_le_number (fs : List (ℕ × ℕ)) {lo : ℕ} (hl : 1 ≤ lo)
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2) :
    lo ^ fs.length ≤ number fs := by
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      rcases x with ⟨p, e⟩
      have hx := hp (p, e) (by simp)
      cases e with
      | zero => omega
      | succ j =>
          have hpow : lo ≤ p ^ (j + 1) := by
            rw [pow_succ]
            have hj : 1 ≤ p ^ j := one_le_pow₀ (by omega)
            nlinarith
          have htail := ih (fun y hy => hp y (by simp [hy]))
          have hm : lo ^ fs.length * lo ≤ number fs * p ^ (j + 1) :=
            Nat.mul_le_mul htail hpow
          simpa [number, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hm

theorem prune {N S lo : ℕ} (fs : List (ℕ × ℕ)) (hn : 22 ≤ N) (hs : 43 ≤ S)
    (ha : 27 ∣ N) (hl : 33 ≤ lo) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2)
    (hb : Bad (N * number fs) (S * total fs)) :
    ¬ 27 ∣ S ∧ S < 2 * N ∧
      2 * N * (lo - 1) ^ fs.length < S * lo ^ fs.length ∧
      N * lo ^ fs.length ≤ N * number fs := by
  have hp0 : ∀ x ∈ fs, 0 < x.1 := fun x hx => by have := (hp x hx).1; omega
  have hPpos := number_pos fs hp0
  have hTP := total_gt_number fs hne (fun x hx => ⟨hp0 x hx, (hp x hx).2⟩)
  have hratio := ratio_list fs (by omega) hp hne
  have hloP := lo_pow_le_number fs (by omega) hp
  simp only [Bad] at hb
  have hbase : 27 ∣ 2 * (N * number fs) := by
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha (number fs)) 2
  have hnS : ¬ 27 ∣ S := by
    intro hS
    have hleft : 27 ∣ S * total fs := dvd_mul_of_dvd_left hS _
    rcases hb with h | h | h | h | h <;> rw [h] at hleft
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
  have hbadgt : 2 * N * number fs < S * total fs := by
    rcases hb with h | h | h | h | h <;> rw [h] <;> simp [mul_assoc]
  have hSN : S < 2 * N := by
    by_contra h
    have hmul := Nat.mul_le_mul_right (total fs) (show 2 * N ≤ S by omega)
    have hone : number fs + 1 ≤ total fs := by omega
    have hgap := Nat.mul_le_mul_left (2 * N) hone
    have hlarge := hgap.trans (hmul)
    simp only [mul_add, mul_one] at hlarge
    rcases hb with h | h | h | h | h <;> nlinarith
  have hmain : 2 * N * (lo - 1) ^ fs.length < S * lo ^ fs.length := by
    have hpowpos : 0 < (lo - 1) ^ fs.length := pow_pos (by omega) _
    have h1 := Nat.mul_lt_mul_of_pos_right hbadgt hpowpos
    have h2 := Nat.mul_lt_mul_of_pos_left hratio (by omega : 0 < S)
    have h2' : S * total fs * (lo - 1) ^ fs.length <
        S * number fs * lo ^ fs.length := by
      simpa [mul_assoc] using h2
    have h3raw := h1.trans h2'
    have h3 : (2 * N * (lo - 1) ^ fs.length) * number fs <
        (S * lo ^ fs.length) * number fs := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h3raw
    exact (Nat.mul_lt_mul_right hPpos).mp h3
  exact ⟨hnS, hSN, hmain, Nat.mul_le_mul_left N hloP⟩



private def badB (n s : ℕ) : Bool :=
  decide (s = 2*n+2 ∨ s = 2*n+6 ∨ s = 2*n+14 ∨ s = 2*n+18 ∨ s = 2*n+42)

private def bound : ℕ := 10^21

private def linearOK (N S : ℕ) : Bool :=
  let d := 2*N-S
  decide ((S-2) % d ≠ 0 ∧ (S-6) % d ≠ 0 ∧
    (S-14) % d ≠ 0 ∧ (S-18) % d ≠ 0 ∧ (S-42) % d ≠ 0)

/-- A deliberately fuel-bounded scan.  It succeeds only after reaching the
square size cutoff, so exhausting the fuel can never certify a gap. -/
private def scan (N S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, p =>
      if N*p^2 < bound then
        !badB (N*p^2) (S*geo p 2) && scan N S fuel (p+1)
      else true

def guardLast (N S lo : ℕ) : Bool :=
  decide (S < 2*N) && linearOK N S &&
    (decide (bound ≤ N*lo^2) ||
      (decide (bound ≤ N*lo^3) && scan N S 4096 lo))

private theorem scan_ok {N S q p fuel : ℕ} (hqp : q ≤ p)
    (hsmall : N*p^2 < bound) (hscan : scan N S fuel q = true) :
    ¬ Bad (N*p^2) (S*geo p 2) := by
  induction fuel generalizing q with
  | zero => simp [scan] at hscan
  | succ fuel ih =>
      rw [scan] at hscan
      split at hscan
      next hqsmall =>
        rw [Bool.and_eq_true] at hscan
        by_cases heq : q = p
        · subst q
          simpa [badB, Bad] using hscan.1
        · have hqp' : q < p := lt_of_le_of_ne hqp heq
          exact ih hqp'.succ_le hscan.2
      next hqbig =>
        have hpow : q^2 ≤ p^2 := Nat.pow_le_pow_left hqp 2
        have hmul := Nat.mul_le_mul_left N hpow
        have hcut : bound ≤ N*q^2 := Nat.le_of_not_gt hqbig
        exact (not_lt_of_ge (hcut.trans hmul) hsmall).elim

private theorem linear_dvd {N S p c : ℕ} (hc : c ≤ S) (_hSN : S ≤ 2*N)
    (h : S*(p+1) = 2*(N*p)+c) : 2*N-S ∣ S-c := by
  refine ⟨p, ?_⟩
  have heq : S*p+S = 2*N*p+c := by
    calc
      S*p+S = S*(p+1) := by ring
      _ = 2*(N*p)+c := h
      _ = 2*N*p+c := by ring
  rw [Nat.sub_mul]
  omega

private theorem pow_two_le {p j : ℕ} (hp : 0 < p) (hj : 2 ≤ j) : p^2 ≤ p^j := by
  exact Nat.pow_le_pow_right hp hj

private theorem pow_three_le {lo p j : ℕ} (hlo : 0 < lo) (hp : lo ≤ p) (hj : 3 ≤ j) :
    lo^3 ≤ p^j := by
  exact (Nat.pow_le_pow_left hp 3).trans (Nat.pow_le_pow_right (by omega) hj)

theorem guardLast_ok {N S lo p j : ℕ} (_hn : 22 ≤ N) (hs : 43 ≤ S)
    (hl : 33 ≤ lo) (hp : lo ≤ p) (hj : 0 < j)
    (hlt : N * p^j < 10^21) (hcheck : guardLast N S lo = true) :
    ¬ Bad (N*p^j) (S*geo p j) := by
  have hlt' : N*p^j < bound := by simpa [bound] using hlt
  simp only [guardLast, Bool.and_eq_true, Bool.or_eq_true] at hcheck
  rcases hcheck with ⟨⟨hSN, hlinear⟩, hhigh⟩
  have hSN' : S < 2*N := of_decide_eq_true hSN
  by_cases hj1 : j = 1
  · subst j
    have hlin : (S-2) % (2*N-S) ≠ 0 ∧ (S-6) % (2*N-S) ≠ 0 ∧
        (S-14) % (2*N-S) ≠ 0 ∧ (S-18) % (2*N-S) ≠ 0 ∧ (S-42) % (2*N-S) ≠ 0 := by
      simpa [linearOK] using hlinear
    intro hbad
    simp only [Bad, geo, pow_one, one_mul] at hbad
    rcases hbad with hbad | hbad | hbad | hbad | hbad
    · apply hlin.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.2.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.2.2.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.2.2.2
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
  · have hj2 : 2 ≤ j := by omega
    rcases hhigh with hsquare | hscan
    · have hsquare' : bound ≤ N*lo^2 := of_decide_eq_true hsquare
      have hlo2 : lo^2 ≤ p^j :=
        (Nat.pow_le_pow_left hp 2).trans (pow_two_le (by omega) hj2)
      have := Nat.mul_le_mul_left N hlo2
      exact (not_lt_of_ge (hsquare'.trans this) hlt').elim
    · rcases hscan with ⟨hcube, hscan⟩
      have hcube' : bound ≤ N*lo^3 := of_decide_eq_true hcube
      have hjlt : j < 3 := by
        by_contra! hj3
        have hpow := pow_three_le (by omega) hp (by omega : 3 ≤ j)
        have := Nat.mul_le_mul_left N hpow
        exact (not_lt_of_ge (hcube'.trans this) hlt').elim
      have hjeq : j = 2 := by omega
      subst j
      exact scan_ok hp hlt' hscan

/-- Unit-step scan for exponents.  Exhaustion fails. -/
def scanTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanTo stop accept fuel (i+1))

theorem scanTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanTo] at ok
  | succ fuel ih =>
    simp only [scanTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · exact ih ok.2 hx (fun i hi => hn i (by omega))

/-- Prime scan specialized to odd positions.  The free-prime cutoff is odd. -/
def scanOddTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanOddTo stop accept fuel (i+2))

theorem scanOddTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanOddTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hlo : Odd lo) (hxo : Odd x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanOddTo] at ok
  | succ fuel ih =>
    simp only [scanOddTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · have hx2 : lo + 2 ≤ x := by
        rcases hlo with ⟨a, ha⟩
        rcases hxo with ⟨b, hb⟩
        omega
      have hlo2 : Odd (lo + 2) := by
        rcases hlo with ⟨a, ha⟩
        use a + 1
        omega
      exact ih ok.2 hx2 hlo2 (fun i hi => hn i (by omega))

def skip (p : ℕ) : Bool :=
  p%3 == 0 || p%5 == 0 || p%7 == 0 || p%11 == 0 || p%13 == 0

lemma skip_prime {p : ℕ} (hp : p.Prime) (h : 33 ≤ p) : skip p = false := by
  have q (j : ℕ) (h1 : 2 ≤ j) (h2 : j < 33) : p%j ≠ 0 := by
    intro hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega
  simp [skip,q 3 (by decide) (by decide),q 5 (by decide) (by decide),
        q 7 (by decide) (by decide),q 11 (by decide) (by decide),
        q 13 (by decide) (by decide)]

def doneBox (t N S lo : ℕ) : Bool :=
  decide (10^21 ≤ N * lo^t) || decide (S * lo^t ≤ 2*N*(lo-1)^t)


/-- A bounded Euclidean witness. The certificate is sound for every coefficient,
including the zero returned when the fuel runs out. -/
private def coefficient (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, x, b, y =>
    if b == 0 then x
    else coefficient m fuel b y (a%b) ((x + m - ((a/b)*y)%m)%m)

/-- For S ∣ m*k + C, the gcd must divide C. After scaling by u, a positive
sum of remainders strictly below S is impossible. -/
private def emptyOddClass (S d u span C : ℕ) : Bool :=
  let r := u*C % S
  decide (¬d ∣ C ∨ (0 < r ∧ span + r < S))

/-- With odd lower bound A, write the odd cofactor as A + 2*k.
Each possible excess forces S ∣ (4*N)*k + (2*N*A + E). -/
private def impossibleOdd (N S A : ℕ) : Bool :=
  let m := 4*N
  let d := Nat.gcd m S
  let u := coefficient S 96 S 0 (m%S) 1
  let span := (u*m % S) * (((bound-1)/N - A)/2)
  let c := 2*N*A
  (emptyOddClass S d u span (c+2) && emptyOddClass S d u span (c+6)) &&
    (emptyOddClass S d u span (c+14) &&
      (emptyOddClass S d u span (c+18) && emptyOddClass S d u span (c+42)))

def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, N, S, lo =>
      S%27 == 0 || decide (2*N ≤ S) || doneBox 1 N S lo || guardLast N S lo
  | t+2, N, S, lo =>
      S%27 == 0 || decide (2*N ≤ S) || doneBox (t+2) N S lo ||
      impossibleOdd N S (lo^(t+2)) ||
      scanOddTo (doneBox (t+2) N S) (fun p => skip p ||
        scanTo (fun j => decide (10^21 ≤ N * p^j * p^(t+1)))
          (fun j => walk (t+1) (N*p^j) (S*geo p j) (p+2)) 10 1) 5300 lo

def fixed : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], N, S => walk 7 N S 33
  | (p,m)::xs, N,S =>
      scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 33^7))
        (fun j => fixed xs (N*p^j) (S*geo p j)) 18 m


def slots : List (ℕ × ℕ) := [(3,3),(7,1),(19,1)]

def Ready : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | lo, (p,j)::xs => lo ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < j ∧ Ready (p+2) xs

lemma ready_all {lo z : ℕ} {fs : List (ℕ × ℕ)} (hr : Ready lo fs) (hz : z ≤ lo) :
    ∀ x ∈ fs, z ≤ x.1 ∧ 0 < x.2 := by
  induction fs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    obtain ⟨hp,_,_,hj,ht⟩ := hr
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨hz.trans hp,hj⟩
    · exact ih ht (by omega) x hx

lemma n_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    number ((p,j)::fs) = p^j * number fs := by simp [number]

lemma s_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    total ((p,j)::fs) = geo p j * total fs := by simp [total]

lemma not_done {N S lo : ℕ} {fs : List (ℕ × ℕ)} (hn : 22 ≤ N) (hs : 43 ≤ S)
    (ha : 27 ∣ N) (hl : 33 ≤ lo) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2)
    (hlt : N * number fs < 10^21) (hb : Bad (N * number fs) (S * total fs)) :
    doneBox fs.length N S lo = false := by
  obtain ⟨_,_,hj,hv⟩ := prune fs hn hs ha (by omega) hne hp hb
  rw [doneBox, decide_eq_false (Nat.not_le.mpr (hv.trans_lt hlt)),
    decide_eq_false (Nat.not_le.mpr hj)]
  rfl

private theorem oddClass_possible {m S C k cap : ℕ} (u : ℕ)
    (hk : k ≤ cap) (hd : S ∣ m*k + C) :
    emptyOddClass S (Nat.gcd m S) u ((u*m % S) * cap) C = false := by
  have hg : Nat.gcd m S ∣ C :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left m S) k)).mp
      ((Nat.gcd_dvd_right m S).trans hd)
  unfold emptyOddClass
  apply decide_eq_false
  rintro (h | ⟨hr, hs⟩)
  · exact h hg
  have hdiv : S ∣ (u*m % S)*k + u*C % S := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (((Nat.mod_modEq (u*m) S).mul_right k).add (Nat.mod_modEq (u*C) S)).trans ?_
    rw [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd u)
  have hlt : (u*m % S)*k + u*C % S < S :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _).trans_lt hs
  exact Nat.not_le.mpr hlt (Nat.le_of_dvd (by omega) hdiv)

private theorem possibleOdd {N S R T A : ℕ} (hn : 0 < N)
    (ha : Odd A) (hr : Odd R) (hl : A ≤ R)
    (hlt : N * R < bound) (hb : Bad (N * R) (S * T)) :
    impossibleOdd N S A = false := by
  have hcap : R ≤ (bound-1)/N := by
    apply (Nat.le_div_iff_mul_le hn).2
    rw [Nat.mul_comm]
    omega
  obtain ⟨a, ha⟩ := ha
  obtain ⟨r, hr⟩ := hr
  let k := r - a
  have he : R = A + 2*k := by dsimp [k]; omega
  have hk : k ≤ ((bound-1)/N - A)/2 := by omega
  let u := coefficient S 96 S 0 ((4*N)%S) 1
  have gap {E : ℕ} (heq : S*T = 2*(N*R)+E) :
      S ∣ (4*N)*k + (2*N*A + E) := by
    refine ⟨T, ?_⟩
    rw [heq, he]
    ring
  apply Bool.eq_false_iff.mpr
  intro hg
  simp only [impossibleOdd, Bool.and_eq_true] at hg
  rcases hb with h | h | h | h | h
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.1.1
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.1.2
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.2.1
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.2.2.1
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.2.2.2

private theorem ready_odd {lo : ℕ} {fs : List (ℕ × ℕ)}
    (hr : Ready lo fs) : Odd (number fs) := by
  induction fs generalizing lo with
  | nil => exact odd_one
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    obtain ⟨_,_,hop,_,ht⟩ := hr
    rw [n_cons]
    exact hop.pow.mul (ih ht)

theorem walk_ok {N S lo : ℕ} (fs : List (ℕ × ℕ))
    (hn : 22 ≤ N) (hs : 43 ≤ S) (ha : 27 ∣ N) (hl : 33 ≤ lo)
    (ho : Odd lo) (hr : Ready lo fs) (hlt : N * number fs < 10^21)
    (ok : walk fs.length N S lo = true) : ¬ Bad (N * number fs) (S * total fs) := by
  intro hb
  induction fs generalizing N S lo with
  | nil => simp [walk] at ok
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    have hne : (p,j)::xs ≠ [] := List.cons_ne_nil _ _
    have hA := ready_all hr le_rfl
    have hOdd := ready_odd hr
    obtain ⟨h27,hsn,_,_⟩ := prune _ hn hs ha (by omega) hne hA hb
    have h27' : S % 27 ≠ 0 := fun he => h27 (Nat.dvd_of_mod_eq_zero he)
    obtain ⟨hlo,hp,hop,hj,hrest⟩ := hr
    have h49 := hl.trans hlo
    have hcut (i : ℕ) (hi : lo ≤ i) (hpi : i ≤ p) :
        doneBox ((p,j)::xs).length N S i = false := by
      apply not_done hn hs ha (hl.trans hi) hne _ hlt hb
      exact ready_all
        (show Ready i ((p,j)::xs) from ⟨hpi,hp,hop,hj,hrest⟩) le_rfl
    cases xs with
    | nil =>
      have hzero := hcut lo le_rfl hlo
      rw [List.length_cons, List.length_nil] at ok hzero
      rw [walk] at ok
      simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at ok
      have hoc : guardLast N S lo = true := by
        rcases ok with ((h|h)|h)|h
        · exact (h27' h).elim
        · exact (Nat.not_le.mpr hsn h).elim
        · simp [hzero] at h
        · exact h
      simp only [n_cons, s_cons, show number [] = 1 by rfl,
        show total [] = 1 by rfl, Nat.mul_one] at hlt hb
      exact guardLast_ok hn hs (by omega) hlo hj hlt hoc hb
    | cons y ys =>
      have hnn : 22 ≤ N * p^j :=
        hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
      have hss : 43 ≤ S * geo p j :=
        hs.trans (Nat.le_mul_of_pos_right _ (geo_pos p j))
      have haa : 27 ∣ N * p^j := dvd_mul_of_dvd_left ha _
      have hll : 33 ≤ p+2 := by omega
      have hop2 : Odd (p+2) := by
        rcases hop with ⟨a, ha⟩
        use a+1
        omega
      have hL := lo_pow_le_number _ (show 1 ≤ lo by omega) hA
      have hg := possibleOdd (show 0 < N by omega) ho.pow hOdd hL hlt hb
      rw [n_cons, ← Nat.mul_assoc] at hlt hb
      rw [s_cons, ← Nat.mul_assoc] at hb
      have hzero := hcut lo le_rfl hlo
      rw [List.length_cons,List.length_cons] at hzero
      rw [List.length_cons,List.length_cons,walk,hzero,Bool.or_false] at ok
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      rcases ok with ((h|h)|h)|ok
      · exact h27' h
      · exact Nat.not_le.mpr hsn h
      · exact Bool.eq_false_iff.mp hg h
      have step := scanOddTo_hit ok hlo ho hop hcut
      rw [skip_prime hp h49, Bool.false_or] at step
      have hpAll := ready_all hrest (show p ≤ p+2 by omega)
      have hpow :=
        (prune (y::ys) hnn hss haa (by omega) (List.cons_ne_nil _ _) hpAll hb).2.2.2
      have hjcut := hpow.trans_lt hlt
      rw [List.length_cons] at hjcut
      have step2 := scanTo_hit step hj (by
        intro i _ hi
        have hi' := Nat.mul_le_mul_left N (Nat.pow_le_pow_right hp.pos hi)
        have hi'' := (Nat.mul_le_mul_right (p^(ys.length+1)) hi').trans_lt hjcut
        exact decide_eq_false (Nat.not_le.mpr hi''))
      exact ih hnn hss haa hll hop2 hrest hlt step2 hb

def Fits (s x : ℕ × ℕ) : Prop := s.1 = x.1 ∧ 1 ≤ x.1 ∧ s.2 ≤ x.2

lemma fits_bound {ds xs : List (ℕ × ℕ)} (h : List.Forall₂ Fits ds xs) :
    number ds ≤ number xs := by
  induction h with
  | nil => exact le_rfl
  | @cons x y ds xs hf _ ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq,he⟩ := hf
    change p = q at hp
    subst q
    rw [n_cons,n_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq he) ih

theorem fixed_ok {N S : ℕ} {ds xs ys : List (ℕ × ℕ)}
    (hfit : List.Forall₂ Fits ds xs) (hr : Ready 33 ys) (hy : ys.length = 7)
    (hn : 22 ≤ N * number xs) (hs : 43 ≤ S * total xs)
    (ha : 27 ∣ N * number xs)
    (hlt : N * number xs * number ys < 10^21)
    (ok : fixed ds N S = true) :
    ¬ Bad (N * number xs * number ys) (S * total xs * total ys) := by
  intro hb
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hbound :=
    (prune ys hn hs ha (show 33 ≤ 33 by decide) hne
      (ready_all hr le_rfl) hb).2.2.2
  rw [hy] at hbound
  have hsize := hbound.trans_lt hlt
  clear hbound
  induction hfit generalizing N S with
  | nil =>
    simp only [show number [] = 1 by rfl, show total [] = 1 by rfl,
      Nat.mul_one] at *
    rw [fixed, ← hy] at ok
    exact walk_ok ys hn hs ha le_rfl (by decide) hr hlt ok hb
  | @cons x y ds xs hf ht ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq,he⟩ := hf
    change p = q at hp
    subst q
    change m ≤ e at he
    simp only [n_cons,s_cons,← Nat.mul_assoc] at hn hs ha hlt hb hsize
    rw [fixed] at ok
    have step := scanTo_hit ok he (by
      intro i _ hi
      have hstep := Nat.mul_le_mul
        (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hq hi)) (fits_bound ht)
      exact decide_eq_false
        (Nat.not_le.mpr ((Nat.mul_le_mul_right (33^7) hstep).trans_lt hsize)))
    exact ih hn hs ha hlt step hb hsize

private theorem geo_eq_sum (p e : ℕ) :
    geo p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, geom_sum_succ, ← ih]
      ac_rfl

private theorem coprime_tail {p e : ℕ} (hp : p.Prime) :
    ∀ (fs : List (ℕ × ℕ)),
      (∀ x ∈ fs, x.1.Prime ∧ p < x.1) →
      Nat.Coprime (p^e) (number fs) := by
  intro fs
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      intro h
      have hx := h x (List.mem_cons_self ..)
      have htail : ∀ y ∈ fs, y.1.Prime ∧ p < y.1 :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [number, List.map_cons, List.prod_cons]
      exact ((Nat.coprime_primes hp hx.1).mpr (by omega)).pow e x.2 |>.mul_right (ih htail)

theorem sigma_list (fs : List (ℕ × ℕ))
    (h : ∀ x ∈ fs, x.1.Prime)
    (hp : fs.Pairwise (fun x y => x.1 < y.1)) :
    ArithmeticFunction.sigma 1 (number fs) = total fs := by
  induction fs with
  | nil => simp [number, total]
  | cons x fs ih =>
      have hx : x.1.Prime := h x (List.mem_cons_self ..)
      have hpair := List.pairwise_cons.mp hp
      have htail : ∀ y ∈ fs, y.1.Prime :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hcop : Nat.Coprime (x.1^x.2) (number fs) :=
        coprime_tail hx fs (fun y hy => ⟨htail y hy, hpair.1 y hy⟩)
      change ArithmeticFunction.sigma 1 (x.1^x.2 * number fs) =
        geo x.1 x.2 * total fs
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ih htail hpair.2, ArithmeticFunction.sigma_one_apply_prime_pow hx,
        geo_eq_sum]



open ArithmeticFunction

private theorem deficient_sigma_lt {d : ℕ} (h : d.Deficient) :
    sigma 1 d < 2*d := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simpa [two_mul] using Nat.add_lt_add_right h d

private theorem sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, geom_sum_succ]

theorem modest {n E p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp31 : 31 ≤ p)
    (hd : p ∣ n) (hmin : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : sigma 1 n = 2*n + E) : 15 * E < n := by
  let e := n.factorization p
  let m := ordCompl[p] n
  have hepos : 0 < e := hp.factorization_pos_of_dvd hn.ne' hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
  have hsplit : p^(k+1) * m = n := by
    simpa [e, hk, m] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hmpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm
    have hz : n = 0 := by rw [← hsplit, hm, mul_zero]
    omega
  let d := p^k * m
  have hdpos : 0 < d := Nat.mul_pos (pow_pos hp.pos k) hmpos
  have hnform : p*d = n := by
    rw [← hsplit]
    simp only [d, pow_succ]
    ring
  have hdn : d ∣ n := ⟨p, by rw [← hnform, mul_comm]⟩
  have hdlt : d < n := by
    have hh := Nat.mul_lt_mul_of_pos_right hp.one_lt hdpos
    simpa [hnform] using hh
  have hdef : d.Deficient := hmin d (Nat.mem_properDivisors.mpr ⟨hdn, hdlt⟩)
  have hsigDlt : sigma 1 d < 2*d := deficient_sigma_lt hdef
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hn.ne'
  have hsigN : sigma 1 n = sigma 1 (p^(k+1)) * sigma 1 m := by
    rw [← hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k+1))
  have hsigD : sigma 1 d = sigma 1 (p^k) * sigma 1 m := by
    dsimp only [d]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)
  have hsigpk : 1 ≤ sigma 1 (p^k) :=
    sigma_pos 1 _ (pow_ne_zero k hp.ne_zero)
  have hlocal : sigma 1 (p^(k+1)) ≤ (p+1) * sigma 1 (p^k) := by
    rw [sigma_prime_pow_succ hp]
    nlinarith
  have hsigle : sigma 1 n ≤ (p+1) * sigma 1 d := by
    rw [hsigN, hsigD]
    calc
      _ ≤ ((p+1) * sigma 1 (p^k)) * sigma 1 m :=
        Nat.mul_le_mul_right _ hlocal
      _ = _ := by ring
  have hE : E < 2*d := by
    rw [he] at hsigle
    have hstrict := hsigle.trans_lt (Nat.mul_lt_mul_of_pos_left hsigDlt (by omega))
    rw [← hnform] at hstrict
    nlinarith
  calc
    15*E < 15*(2*d) := Nat.mul_lt_mul_of_pos_left hE (by omega)
    _ = 30*d := by ring
    _ < p*d := Nat.mul_lt_mul_of_pos_right (by omega) hdpos
    _ = n := hnform



open Finset Erdos470Wide

private def coinSum (s : Finset ℕ) := ∑ d ∈ s, d
private def seedSet : Finset ℕ := prefixDivisors.toFinset
private def initialSet : Finset ℕ :=
  insert 1197 (insert 513 (insert 399 (insert 189 (insert 171 seedSet))))

/-- A duplicate insertion is harmless. This lets the same growth argument
handle both new primes and further copies of old primes. -/
private inductive CoinReach : Finset ℕ → Prop
  | seed : CoinReach seedSet
  | step {s : Finset ℕ} {d : ℕ} (hs : CoinReach s) (hd : d + 91 ≤ coinSum s) :
      CoinReach (insert d s)

def Good (m S : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ m.properDivisors ∧ CoinReach s ∧ S ≤ coinSum s

private lemma coinSum_mono {s t : Finset ℕ} (h : s ⊆ t) : coinSum s ≤ coinSum t :=
  Finset.sum_le_sum_of_subset h

private lemma coinSum_lower {s : Finset ℕ} (h : CoinReach s) : 340 ≤ coinSum s := by
  induction h with
  | seed => decide +kernel
  | @step s d _ _ ih => exact ih.trans (coinSum_mono (Finset.subset_insert d s))

private lemma coin_cover {s : Finset ℕ} (h : CoinReach s) :
    ∀ x, 46 ≤ x → x + 46 ≤ coinSum s → Represented s x := by
  induction h with
  | seed =>
    intro x hx hu
    have hm : coinSum seedSet = 340 := by decide +kernel
    exact cover_seed x hx (by omega)
  | @step s d hs hd ih =>
    intro x hx hu
    by_cases hmem : d ∈ s
    · rw [Finset.insert_eq_of_mem hmem] at hu ⊢
      exact ih x hx hu
    have hm : coinSum (insert d s) = d + coinSum s := by
      simp only [coinSum, Finset.sum_insert hmem]
    have hlo := coinSum_lower hs
    have hc : ∀ y, 46 ≤ y → y ≤ coinSum s - 46 → Represented s y :=
      fun y hy hy' => ih y hy (by omega)
    exact Erdos470Wide.represented_insert_interval hc (by decide) (by omega)
      hmem (by omega) x hx (by omega)

theorem good_cover {m S x : ℕ} (h : Good m S) (hx : 46 ≤ x) (hup : x + 46 ≤ S) :
    Represented m.properDivisors x := by
  obtain ⟨s, hsub, hs, hm⟩ := h
  exact Erdos470Wide.represented_mono hsub (coin_cover hs x hx (hup.trans hm))

private def scaledCoins (v : ℕ) (s : Finset ℕ) : Finset ℕ := s.image (v * ·)

private lemma scaled_sum {v : ℕ} (hv : 0 < v) (s : Finset ℕ) :
    coinSum (scaledCoins v s) = v * coinSum s := by
  unfold coinSum scaledCoins
  rw [Finset.sum_image, Finset.mul_sum]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hv h

private lemma scaled_insert (t s : Finset ℕ) (v d : ℕ) :
    t ∪ scaledCoins v (insert d s) = insert (v * d) (t ∪ scaledCoins v s) := by
  unfold scaledCoins
  rw [Finset.image_insert, Finset.union_insert]

/-- Once the scaled seed has been covered, every remaining step is inherited
from the original sequence. The scaled set alone supplies enough mass. -/
private lemma copy_coins {t s : Finset ℕ} {v : ℕ} (hv : 0 < v)
    (hseed : CoinReach (t ∪ scaledCoins v seedSet)) (hs : CoinReach s) :
    CoinReach (t ∪ scaledCoins v s) := by
  induction hs with
  | seed => exact hseed
  | @step s d _ hd ih =>
    rw [scaled_insert]
    apply CoinReach.step ih
    have hsub : coinSum (scaledCoins v s) ≤ coinSum (t ∪ scaledCoins v s) :=
      coinSum_mono Finset.subset_union_right
    rw [scaled_sum hv] at hsub
    have hmul := Nat.mul_le_mul_left v hd
    rw [Nat.mul_add] at hmul
    omega

private lemma good_combine {m S v : ℕ} {s : Finset ℕ}
    (hsub : s ⊆ m.properDivisors) (hs : CoinReach s) (hm : S ≤ coinSum s)
    (hv : 0 < v) (hseed : CoinReach (s ∪ scaledCoins v seedSet)) :
    Good (m * v) (S * v) := by
  refine ⟨s ∪ scaledCoins v s, ?_, copy_coins hv hseed hs, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp (hsub hx)
      exact Nat.mem_properDivisors.mpr
        ⟨hd.trans (dvd_mul_right m v), hlt.trans_le (Nat.le_mul_of_pos_right _ hv)⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp (hsub hy)
      rw [Nat.mul_comm v y]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hd v, Nat.mul_lt_mul_of_pos_right hlt hv⟩
  · have hsub' : coinSum (scaledCoins v s) ≤ coinSum (s ∪ scaledCoins v s) :=
      coinSum_mono Finset.subset_union_right
    rw [scaled_sum hv] at hsub'
    rw [Nat.mul_comm S v]
    exact (Nat.mul_le_mul_left v hm).trans hsub'

private lemma bounded_copy {t : Finset ℕ} {v : ℕ} (ht : CoinReach t)
    (hsmall : 133 * v + 91 ≤ coinSum t) (s : Finset ℕ) :
    (∀ d ∈ s, d ≤ 133) → CoinReach (t ∪ scaledCoins v s) := by
  induction s using Finset.induction_on with
  | empty => intro _; simpa [scaledCoins] using ht
  | @insert d s _ ih =>
    intro hbound
    rw [scaled_insert]
    apply CoinReach.step (ih (fun x hx => hbound x (Finset.mem_insert_of_mem hx)))
    have hm : coinSum t ≤ coinSum (t ∪ scaledCoins v s) :=
      coinSum_mono Finset.subset_union_left
    have hd := Nat.mul_le_mul_left v (hbound d (Finset.mem_insert_self d s))
    rw [Nat.mul_comm v 133] at hd
    omega

theorem grow_good_pow {m S v : ℕ} (h : Good m S) (hv : 0 < v)
    (hsmall : 133 * v + 91 ≤ S) (e : ℕ) : Good (m * v ^ e) (S * v ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    simp only [pow_succ, ← Nat.mul_assoc]
    obtain ⟨s, hsub, hs, hm⟩ := ih
    have hv' : S ≤ S * v ^ e := Nat.le_mul_of_pos_right _ (pow_pos hv e)
    exact good_combine hsub hs hm hv
      (bounded_copy hs (hsmall.trans (hv'.trans hm)) seedSet (by decide +kernel))

private lemma initial_reach : CoinReach initialSet := by
  unfold initialSet
  refine CoinReach.step ?_ (by decide +kernel)
  refine CoinReach.step ?_ (by decide +kernel)
  refine CoinReach.step ?_ (by decide +kernel)
  refine CoinReach.step ?_ (by decide +kernel)
  exact CoinReach.step CoinReach.seed (by decide +kernel)

private lemma initial_subset : initialSet ⊆ (3591 : ℕ).properDivisors := by
  have h : ∀ d ∈ initialSet, d ∣ 3591 ∧ d < 3591 := by decide +kernel
  intro d hd
  exact Nat.mem_properDivisors.mpr (h d hd)

private lemma initial_sum : coinSum initialSet = 2809 := by decide +kernel

/-- The unscaled seed also admits an ordering with each entry bounded by
the preceding sum plus three. This gives the sharper first growth step. -/
private inductive SeedOrder : Finset ℕ → Prop
  | empty : SeedOrder ∅
  | step {s : Finset ℕ} {d : ℕ} (hs : SeedOrder s) (hd : d ≤ coinSum s + 3) :
      SeedOrder (insert d s)

private lemma seed_order : SeedOrder seedSet := by
  have he : seedSet =
      insert 133 (insert 63 (insert 57 (insert 27 (insert 21 (insert 19
        (insert 9 (insert 7 (insert 3 (insert 1 (∅ : Finset ℕ)))))))))) := by
    decide +kernel
  rw [he]
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  refine SeedOrder.step ?_ (by decide +kernel)
  exact SeedOrder.step SeedOrder.empty (by decide +kernel)

private lemma initial_disjoint {g : ℕ} (hnd : ¬ g ∣ 3591) (s : Finset ℕ) :
    Disjoint initialSet (scaledCoins g s) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
  exact hnd ((dvd_mul_right g y).trans (Nat.mem_properDivisors.mp (initial_subset hx)).1)

private lemma initial_copy {g : ℕ} (hg : 0 < g) (hmax : g ≤ 88) (hnd : ¬ g ∣ 3591)
    {s : Finset ℕ} (hs : SeedOrder s) : CoinReach (initialSet ∪ scaledCoins g s) := by
  induction hs with
  | empty => simpa [scaledCoins] using initial_reach
  | @step s d _ hd ih =>
    rw [scaled_insert]
    apply CoinReach.step ih
    have hm : coinSum (initialSet ∪ scaledCoins g s) =
        coinSum initialSet + coinSum (scaledCoins g s) :=
      Finset.sum_union (initial_disjoint hnd s)
    rw [hm, initial_sum, scaled_sum hg]
    have hmul := Nat.mul_le_mul_left g hd
    rw [Nat.mul_add] at hmul
    omega

theorem start_good {g : ℕ} (pg : g.Prime) (hg : 37 ≤ g) (hmax : g ≤ 88) :
    Good (3591 * g) (2809 * g) := by
  have hnd : ¬ g ∣ 3591 := by
    intro hd
    rw [show 3591 = 27 * 7 * 19 by decide, pg.dvd_mul, pg.dvd_mul] at hd
    rcases hd with (h | h) | h
    · have := Nat.le_of_dvd (by decide : 0 < 27) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 19) h
      omega
  exact good_combine initial_subset initial_reach initial_sum.ge pg.pos
    (initial_copy pg.pos hmax hnd seed_order)


open Erdos470Wide

/-- K is the lower bound available for the next extension. -/
private def Carried (K m : ℕ) : Prop :=
  ∃ S, Good m S ∧ K ≤ S ∧ 3591 * S = 2809 * m

private lemma carry_pow {K m p e L : ℕ} (h : Carried K m)
    (hp : 0 < p) (hsmall : 133 * p + 91 ≤ K) (hl : L ≤ p^e) :
    Carried (K*L) (m*p^e) := by
  obtain ⟨S, hS, hK, heq⟩ := h
  refine ⟨S*p^e, grow_good_pow hS hp (hsmall.trans hK) e, Nat.mul_le_mul hK hl, ?_⟩
  rw [← Nat.mul_assoc, heq, Nat.mul_assoc]

private lemma carry_large {K m p e : ℕ} (h : Carried K m)
    (hp : 37 ≤ p) (hsmall : 133 * p + 91 ≤ K) (he : 1 ≤ e) :
    Carried (K*37) (m*p^e) := by
  apply carry_pow h (by omega) hsmall
  have hs := Nat.pow_le_pow_right (by omega : 0 < p) he
  rw [pow_one] at hs
  exact hp.trans hs

private lemma carry_extra {K m p : ℕ} (h : Carried K m)
    (hp : 0 < p) (hsmall : 133 * p + 91 ≤ K) (e : ℕ) :
    Carried K (m*p^e) := by
  simpa only [Nat.mul_one] using
    carry_pow h hp hsmall (show 1 ≤ p^e from pow_pos hp e)

set_option maxHeartbeats 3000000 in
lemma covered_number {n g h p q r t u a z b c f i j k l m : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hg : 37 ≤ g) (hgh : g < h) (hhp : h < p) (hpq : p < q) (hqr : q < r)
    (hrt : r < t) (htu : t < u) (pg : g.Prime) (gmax : g ≤ 88)
    (hn : n = 3^a * 7^z * 19^b * g^c * h^f *
      p^i * q^j * r^k * t^l * u^m)
    (hlt : n < 10^21) :
    3591 ∣ n ∧ 3591 < n ∧ u ∣ n ∧
      ∀ x, 46 ≤ x → 15*x ≤ n → Represented n.properDivisors x := by
  have hbase : 3591*g*h*p*q*r*t*u ≤ n := by
    rw [hn]
    have step :
        3^3 * 7^1 * 19^1 * g^1 * h^1 * p^1 * q^1 * r^1 * t^1 * u^1 ≤
        3^a * 7^z * 19^b * g^c * h^f * p^i * q^j * r^k * t^l * u^m := by
      gcongr <;> omega
    simpa only [pow_one, show 3^3 * 7 * 19 = (3591:ℕ) by decide] using step
  have hmax : h ≤ 500 := by
    by_contra! hbig
    have hlarge : 3591 * 37 * 500 * 500 * 500 * 500 * 500 * 500 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have pmax : p ≤ 1000 := by
    by_contra! hbig
    have hlarge : 3591 * 37 * 37 * 1000 * 1000 * 1000 * 1000 * 1000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have qmax : q ≤ 2000 := by
    by_contra! hbig
    have hlarge : 3591 * 37 * 37 * 37 * 2000 * 2000 * 2000 * 2000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have rmax : r ≤ 10000 := by
    by_contra! hbig
    have hlarge : 3591 * 37 * 37 * 37 * 37 * 10000 * 10000 * 10000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have tmax : t ≤ 100000 := by
    by_contra! hbig
    have hlarge : 3591 * 37 * 37 * 37 * 37 * 37 * 100000 * 100000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have umax : u ≤ 200000000 := by
    by_contra! hbig
    have hlarge : 3591 * 37 * 37 * 37 * 37 * 37 * 37 * 200000000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have hnlarge : 3591 * 37 * 37 * 37 * 37 * 37 * 37 * 37 ≤ n := by
    apply le_trans _ hbase
    gcongr <;> omega
  have hdiv : u ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self u (by omega)) _
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  have hshape : n =
      3591*g*h^f*p^i*q^j*r^k*t^l*u^m*3^a*7^z*19^b*g^c := by
    rw [hn]
    simp only [pow_add, pow_one]
    ring
  have hx : 3591 ∣ n := by
    rw [hshape]
    exact ⟨g*h^f*p^i*q^j*r^k*t^l*u^m*3^a*7^z*19^b*g^c, by ring⟩
  refine ⟨hx, by omega, hdiv, ?_⟩
  have d0 : Carried (2809*37) (3591*g) :=
    ⟨2809*g, start_good pg hg gmax, by omega, by ring⟩
  have d1 := carry_large d0 (by omega : 37 ≤ h) (by omega) hf
  have d2 := carry_large d1 (by omega : 37 ≤ p) (by omega) hi
  have d3 := carry_large d2 (by omega : 37 ≤ q) (by omega) hj
  have d4 := carry_large d3 (by omega : 37 ≤ r) (by omega) hk
  have d5 := carry_large d4 (by omega : 37 ≤ t) (by omega) hl
  have d6 := carry_large d5 (by omega : 37 ≤ u) (by omega) hm
  have d7 := carry_extra d6 (by decide : 0 < 3) (by decide) a
  have d8 := carry_extra d7 (by decide : 0 < 7) (by decide) z
  have d9 := carry_extra d8 (by decide : 0 < 19) (by decide) b
  have d10 := carry_extra d9 pg.pos (by omega) c
  rw [← hshape] at d10
  obtain ⟨S, hS, _, heq⟩ := d10
  intro x hx46 hxn
  exact good_cover hS hx46 (by omega)

private lemma geo_one_even {p : ℕ} (hp : Odd p) : Even (geo p 1) := by
  simpa [geo] using hp.add_one

set_option maxHeartbeats 600000 in
lemma tail_even {n g h p q r t u a z b c f i j k l m : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hm : 1 ≤ m)
    (hg : 33 ≤ g) (hh : 33 ≤ h) (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t)
    (htu : t < u)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime) (pu : u.Prime)
    (hn : n = 3^a * 7^z * 19^b * g^c * h^f * p^i * q^j * r^k * t^l * u^m)
    (hlt : n < 10^21) :
    Even (total [(3,a),(7,z),(19,b),(g,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]) := by
  have hq33 : 33 ≤ q := by omega
  have hr33 : 33 ≤ r := by omega
  have ht33 : 33 ≤ t := by omega
  have hu33 : 33 ≤ u := by omega
  have hone : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1 := by
    by_contra hnone
    have hi2 : 2 ≤ i := by omega
    have hj2 : 2 ≤ j := by omega
    have hk2 : 2 ≤ k := by omega
    have hl2 : 2 ≤ l := by omega
    have hm2 : 2 ≤ m := by omega
    have hbig : 3910599 * 33^10 ≤ n := by
      rw [hn]
      have hs :
          3^3 * 7^1 * 19^1 * 33^1 * 33^1 *
              33^2 * 33^2 * 33^2 * 33^2 * 33^2 ≤
            3^a * 7^z * 19^b * g^c * h^f *
              p^i * q^j * r^k * t^l * u^m := by
        gcongr <;> omega
      norm_num [pow_succ] at hs ⊢
      exact hs
    norm_num at hbig hlt
    omega
  rcases hone with hi1 | hj1 | hk1 | hl1 | hm1
  · have he : Even (geo p i) := by
      rw [hi1]
      exact geo_one_even (pp.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo g c * geo h f
    let B := geo q j * geo r k * geo t l * geo u m
    have hev : Even (A * geo p i * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo q j) := by
      rw [hj1]
      exact geo_one_even (pq.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo g c * geo h f * geo p i
    let B := geo r k * geo t l * geo u m
    have hev : Even (A * geo q j * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo r k) := by
      rw [hk1]
      exact geo_one_even (pr.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo g c * geo h f *
      geo p i * geo q j
    let B := geo t l * geo u m
    have hev : Even (A * geo r k * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo t l) := by
      rw [hl1]
      exact geo_one_even (pt.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo g c * geo h f *
      geo p i * geo q j * geo r k
    have hev : Even (A * geo t l * geo u m) := (he.mul_left A).mul_right (geo u m)
    simpa [total, A, mul_assoc] using hev
  · have he : Even (geo u m) := by
      rw [hm1]
      exact geo_one_even (pu.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo g c * geo h f *
      geo p i * geo q j * geo r k * geo t l
    have hev : Even (A * geo u m) := he.mul_left A
    simpa [total, A, mul_assoc] using hev

open ArithmeticFunction Erdos470Wide

/-- Multiply two upper bounds for divisor sums, keeping the denominators
explicit so the final comparison is a closed natural-number inequality. -/
private lemma ratio_prepend {p e a b x y : ℕ} {fs : List (ℕ × ℕ)}
    (head : geo p e * b ≤ p^e * a)
    (tail : total fs * y ≤ number fs * x) :
    total ((p,e)::fs) * (b*y) ≤ number ((p,e)::fs) * (a*x) := by
  rw [s_cons, n_cons]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul head tail

private lemma ratio_at_most_two {N S U D : ℕ}
    (h : S * D ≤ N * U) (hd : 0 < D) (hu : U ≤ 2 * D) :
    S ≤ 2 * N := by
  refine Nat.le_of_mul_le_mul_right ?_ hd
  calc
    S * D ≤ N * U := h
    _ ≤ N * (2 * D) := Nat.mul_le_mul_left _ hu
    _ = 2 * N * D := by rw [← Nat.mul_assoc, Nat.mul_comm N 2]

set_option maxHeartbeats 450000 in
/-- The bound (133/72) · (89/88)^7 < 2 excludes a fourth prime above 88. -/
private lemma abundance_cut {g h p q r t u a z b c f i j k l m : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hgh : g < h) (hhp : h < p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (hav : 2 * number [(3,a),(7,z),(19,b),(g,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)] <
      total [(3,a),(7,z),(19,b),(g,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]) :
    g ≤ 88 := by
  by_contra! hg89
  let ys : List (ℕ × ℕ) := [(g,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]
  have htail : total ys * 88^7 ≤ number ys * 89^7 :=
    (ratio_list ys (show 2 ≤ 89 by decide) (by simp [ys]; omega) (by simp [ys])).le
  have h19 := ratio_prepend (geo_ratio (by decide : 2 ≤ 19) le_rfl hb).le htail
  have h7 := ratio_prepend (geo_ratio (by decide : 2 ≤ 7) le_rfl hz).le h19
  have h3 := ratio_prepend
    (geo_ratio (by decide : 2 ≤ 3) le_rfl (by omega : 0 < a)).le h7
  exact (not_le_of_gt hav) (ratio_at_most_two h3 (by decide) (by decide))

set_option maxHeartbeats 3100000 in
theorem exclude_row {g h p q r t u a z b c f i j k l m : ℕ}
    (cert : fixed slots 1 1 = true)
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hg : 33 ≤ g) (hgh : g < h)
    (hhp : h < p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (pg : g.Prime) (ph : h.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (pt : t.Prime) (pu : u.Prime) :
    let fs : List (ℕ × ℕ) :=
      [(3,a),(7,z),(19,b),(g,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]
    let n := number fs
    (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1) →
    n < 10^21 → n.Weird → (∀ v ∈ n.properDivisors, v.Deficient) → False := by
  intro fs n hpw hlt hw hmin
  have hn : n =
      3^a * 7^z * 19^b * g^c * h^f * p^i * q^j * r^k * t^l * u^m := by
    simp [n,fs,number,mul_assoc]
  have hsig : sigma 1 n = total fs := sigma_list fs hpw.1 hpw.2
  have hav : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  have hav' : 2 * n < total fs := by rw [← hsig]; exact hav
  have hg37 : 37 ≤ g := by
    by_contra! hsmall
    exact (by decide : ∀ d ∈ Finset.Icc (33:ℕ) 36, ¬ d.Prime)
      g (Finset.mem_Icc.mpr ⟨hg, by omega⟩) pg
  have hmax := abundance_cut ha hz hb hc hf hi hj hk hl hm hgh hhp hpq hqr hrt htu hav'
  obtain ⟨hbase,hbig,hudiv,hcov⟩ :=
    covered_number ha hz hb hc hf hi hj hk hl hm hg37 hgh hhp hpq hqr hrt htu pg hmax hn hlt
  obtain ⟨E,heq⟩ := Nat.exists_eq_add_of_le hav.le
  have hE : 0 < E := by omega
  have hEv : Even E := by
    have htot : Even (total fs) :=
      tail_even ha hz hb hc hf hi hj hk hl hm hg (by omega) (by omega)
        hpq hqr hrt htu pp pq pr pt pu hn hlt
    obtain ⟨w,hw'⟩ := htot
    rw [hsig] at heq
    exact ⟨w-n, by omega⟩
  have og := pg.odd_of_ne_two (by omega)
  have oh := ph.odd_of_ne_two (by omega)
  have op := pp.odd_of_ne_two (by omega)
  have oq := pq.odd_of_ne_two (by omega)
  have orr := pr.odd_of_ne_two (by omega)
  have ot := pt.odd_of_ne_two (by omega)
  have ou := pu.odd_of_ne_two (by omega)
  have gap {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y) : x+2 ≤ y := by
    obtain ⟨aaa,rfl⟩ := hx
    obtain ⟨bbb,rfl⟩ := hy
    omega
  have hu31 : 31 ≤ u := by omega
  have hsize := modest hw.1.pos pu hu31 hudiv hmin heq
  have hem := Erdos470Wide.excess_le_forty_five hw heq
    (fun h46 => hcov E h46 hsize.le)
  have hbad : Bad n (sigma 1 n) := by
    rcases Erdos470Wide.excess_mem_of_small_even hbase hbig hw heq hE hem hEv with
      h | h | h | h | h
    · exact .inl (heq.trans (congrArg (2*n + ·) h))
    · exact .inr (.inl (heq.trans (congrArg (2*n + ·) h)))
    · exact .inr (.inr (.inl (heq.trans (congrArg (2*n + ·) h))))
    · exact .inr (.inr (.inr (.inl (heq.trans (congrArg (2*n + ·) h)))))
    · exact .inr (.inr (.inr (.inr (heq.trans (congrArg (2*n + ·) h)))))
  let xs : List (ℕ × ℕ) := [(3,a),(7,z),(19,b)]
  let ys : List (ℕ × ℕ) := [(g,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]
  have hfit : List.Forall₂ Fits slots xs :=
    .cons ⟨rfl,by norm_num,ha⟩ (.cons ⟨rfl,by norm_num,hz⟩
      (.cons ⟨rfl,by norm_num,hb⟩ .nil))
  have hready : Ready 33 ys :=
    ⟨hg,pg,og,hc,gap og oh hgh,ph,oh,hf,gap oh op hhp,pp,op,hi,
      gap op oq hpq,pq,oq,hj,gap oq orr hqr,pr,orr,hk,
      gap orr ot hrt,pt,ot,hl,gap ot ou htu,pu,ou,hm,trivial⟩
  have nn : n = 1 * number xs * number ys := by simp [n,fs,number,xs,ys,mul_assoc]
  have ss : sigma 1 n = 1 * total xs * total ys := by
    rw [hsig]
    simp [total,fs,xs,ys,mul_assoc]
  have h189 : 189 ∣ number xs := by
    have h3 : 27 ∣ 3^a := pow_dvd_pow 3 (by omega : 3 ≤ a)
    have h7 : 7 ∣ 7^z := dvd_pow_self 7 (by omega)
    exact Nat.mul_dvd_mul h3 (dvd_mul_of_dvd_left h7 (number [(19,b)]))
  have h27 : 27 ∣ number xs := dvd_trans (by decide : 27 ∣ 189) h189
  have hpos := number_pos xs (by simp [xs])
  have hsize189 := Nat.le_of_dvd hpos h189
  have nlo : 22 ≤ 1 * number xs := by omega
  have slo : 43 ≤ 1 * total xs := by
    have hs' := total_gt_number xs (by simp [xs]) (by simp [xs]; omega)
    omega
  have nh : 27 ∣ 1 * number xs := dvd_mul_of_dvd_right h27 _
  rw [ss,nn] at hbad
  rw [nn] at hlt
  exact fixed_ok hfit hready rfl nlo slo nh hlt cert hbad

end W470

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem cert : W470.fixed W470.slots 1 1 = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro xs ys h hpw
  obtain ⟨hs,ht,hL⟩ := h
  rcases xs with _ | ⟨⟨p0,a⟩, _ | ⟨⟨p1,z⟩, _ | ⟨⟨p2,b⟩, _ | ⟨_,_⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨p3p,rfl,ha⟩,⟨p7p,rfl,hz⟩,⟨p19p,rfl,hb⟩⟩ := hs
  rcases ys with _ | ⟨⟨g,c⟩, _ | ⟨⟨h,f⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ |
    ⟨⟨t,l⟩, _ | ⟨⟨u,m⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hL
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hg,_,pg,_,hc,hh,_,ph,_,hf,hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,
    htt,_,pt,_,hl,hu,_,pu,_,hm,_⟩ := ht
  exact W470.exclude_row cert ha hz hb hc hf hi hj hk hl hm hg (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) pg ph pp pq pr pt pu hpw
