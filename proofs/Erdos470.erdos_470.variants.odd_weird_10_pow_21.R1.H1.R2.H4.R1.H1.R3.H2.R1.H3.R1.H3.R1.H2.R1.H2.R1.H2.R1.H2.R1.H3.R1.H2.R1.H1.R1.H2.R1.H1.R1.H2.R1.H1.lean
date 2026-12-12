import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @AllInStride
/-! A subcase of Fang's bound on odd weird numbers (https://arxiv.org/abs/2207.12906).
   For the 3, 7, 19, 29 prefix with six further primes, abundance gives
   either a second 7 or a fifth prime at most 92. In either case chains
   of divisors bound the excess. A finite search excludes the possibilities. -/


/-
# Small-excess coverage for the common 3, 7, 19, 29 prefix

The fixed prefix contains `3^3 * 7`, hence `189 ∣ n`.  If the divisor-sum
excess `E` is positive, even, and at most `18`, then the only values which
are not subset sums of the four proper divisors `1, 3, 7, 9` are
`2, 6, 14, 18`.  Every represented excess makes `n` pseudoperfect by
taking the complementary proper divisors, contradicting `n.Weird`.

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

/-- Greedy coverage engine.  A finite checked prefix plus a divisor between
half of `x` and `x - 19` for every larger `x` covers the whole interval.
The strict half bound makes successive chosen divisors strictly decrease,
so the resulting sum really is a finset sum. -/
theorem represented_of_dense_descent {S : Finset ℕ} {X : ℕ}
    (hbase : ∀ x, 19 ≤ x → x < 550 → Represented S x)
    (hdense : ∀ x, 550 ≤ x → x ≤ X →
      ∃ d ∈ S, d ≤ x - 19 ∧ x - d < d) :
    ∀ x, 19 ≤ x → x ≤ X → Represented S x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      intro hx19 hxX
      by_cases hx550 : x < 550
      · exact hbase x hx19 hx550
      · obtain ⟨d, hdS, hdtop, hdhalf⟩ := hdense x (by omega) hxX
        have hdr19 : 19 ≤ x - d := by omega
        have hdrx : x - d < x := by
          have hdpos : 0 < d := by omega
          omega
        obtain ⟨s, hsS, hsum⟩ := ih (x - d) hdrx hdr19 (by omega)
        have hdnot : d ∉ s := by
          intro hds
          have hdle : d ≤ ∑ a ∈ s, a :=
            Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) hds
          omega
        refine ⟨insert d s, insert_subset hdS hsS, ?_⟩
        rw [sum_insert hdnot, hsum]
        omega

private def prefixDivisors : List ℕ :=
  [1, 3, 7, 9, 19, 21, 27, 29, 57, 63]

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

private lemma prefix_check :
    ∀ x ∈ Finset.Icc 19 211, x ∈ reachable 211 prefixDivisors := by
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

/-- The fixed divisor prefix covers every sum from `19` through `549`.
The kernel certificate checks the capped interval through `211`, and four
interval insertions transport it beyond the requested endpoint. -/
theorem cover_prefix {n : ℕ} (hd : 104139 ∣ n) (hn : 104139 < n) :
    ∀ x, 19 ≤ x → x < 550 → Represented n.properDivisors x := by
  let S0 := prefixDivisors.toFinset
  let S1 := insert 87 S0
  let S2 := insert 133 S1
  let S3 := insert 171 S2
  let S4 := insert 189 S3
  have hprefix : S4 ⊆ n.properDivisors := by
    intro d hdm
    have hdD : d ∣ 104139 := by
      simp only [S4, S3, S2, S1, S0, prefixDivisors, mem_insert,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact Nat.mem_properDivisors.mpr
      ⟨hdD.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hdD) hn⟩
  have h0 : ∀ x, 19 ≤ x → x ≤ 211 → Represented S0 x := by
    intro x hx19 hx252
    exact mem_reachable_is_represented (by decide : prefixDivisors.Nodup)
      (prefix_check x (Finset.mem_Icc.mpr ⟨hx19, hx252⟩))
  have h1 : ∀ x, 19 ≤ x → x ≤ 298 → Represented S1 x := by
    exact represented_insert_interval (S := S0) (L := 19) (U := 211) (a := 87)
      h0 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h2 : ∀ x, 19 ≤ x → x ≤ 431 → Represented S2 x := by
    exact represented_insert_interval (S := S1) (L := 19) (U := 298) (a := 133)
      h1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h3 : ∀ x, 19 ≤ x → x ≤ 602 → Represented S3 x := by
    exact represented_insert_interval (S := S2) (L := 19) (U := 431) (a := 171)
      h2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h4 : ∀ x, 19 ≤ x → x ≤ 791 → Represented S4 x := by
    exact represented_insert_interval (S := S3) (L := 19) (U := 602) (a := 189)
      h3 (by norm_num) (by norm_num) (by decide) (by norm_num)
  intro x hx19 hx550
  exact represented_mono hprefix (h4 x hx19 (by omega))

/-- Once a divisor-density certificate is available, this packages the
greedy coverage and complement argument into the desired strict excess
bound.  `S` is normally a checked family of divisors generated from the
fixed prefix. -/
theorem excess_le_eighteen_of_dense_divisors {n E : ℕ} {S : Finset ℕ}
    (hw : n.Weird)
    (hsigma : sigma 1 n = 2 * n + E)
    (hS : S ⊆ n.properDivisors)
    (hbase : ∀ x, 19 ≤ x → x < 550 → Represented S x)
    (hdense : ∀ x, 550 ≤ x → x ≤ E →
      ∃ d ∈ S, d ≤ x - 19 ∧ x - d < d) :
    E ≤ 18 := by
  by_contra hE
  have hn : 0 < n := hw.1.pos
  have hproper : (∑ d ∈ n.properDivisors, d) = n + E := by
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply, hsigma] at hdiv
    omega
  obtain ⟨s, hsS, hsum⟩ :=
    represented_of_dense_descent hbase hdense E (by omega) le_rfl
  apply hw.2
  exact pseudoperfect_of_excess_subset hn hproper (hsS.trans hS) hsum

private lemma small_divisors_are_proper {n : ℕ} (h189 : 189 ∣ n) (hn : 0 < n) :
    ({1, 3, 7, 9} : Finset ℕ) ⊆ n.properDivisors := by
  obtain ⟨k, rfl⟩ := h189
  have hk : 0 < k := by omega
  intro d hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨by omega, by nlinarith⟩
  · exact Nat.mem_properDivisors.mpr ⟨by omega, by nlinarith⟩
  · exact Nat.mem_properDivisors.mpr ⟨by omega, by nlinarith⟩

/-- Coverage lemma for the remaining even excesses.  The arithmetic/sieve part only has to provide
the exact excess equation, positivity, evenness, and the sharp upper bound
`E ≤ 18`; the slot data supplies `189 ∣ n`. -/
theorem excess_mem_of_small_even {n E : ℕ}
    (h189 : 189 ∣ n)
    (hw : n.Weird)
    (hsigma : sigma 1 n = 2 * n + E)
    (hEpos : 0 < E)
    (hEle : E ≤ 18)
    (hEven : Even E) :
    E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18 := by
  have hn : 0 < n := hw.1.pos
  have hproper : (∑ d ∈ n.properDivisors, d) = n + E := by
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply, hsigma] at hdiv
    omega
  have hsmall := small_divisors_are_proper h189 hn
  have notPseudo := hw.2
  rcases hEven with ⟨k, hk⟩
  by_contra hexceptional
  have hcases : E = 4 ∨ E = 8 ∨ E = 10 ∨ E = 12 ∨ E = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {1, 3}) hn hproper
      ((by decide : ({1, 3} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {1, 7}) hn hproper
      ((by decide : ({1, 7} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {1, 9}) hn hproper
      ((by decide : ({1, 9} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {3, 9}) hn hproper
      ((by decide : ({3, 9} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {7, 9}) hn hproper
      ((by decide : ({7, 9} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)

end Erdos470Wide





namespace W470

def Bad (n s : ℕ) : Prop :=
  s = 2 * n + 2 ∨ s = 2 * n + 6 ∨ s = 2 * n + 14 ∨ s = 2 * n + 18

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

theorem prune {N S lo : ℕ} (fs : List (ℕ × ℕ)) (hn : 10 ≤ N) (hs : 20 ≤ S)
    (ha : 27 ∣ N) (hl : 31 ≤ lo) (hne : fs ≠ [])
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
    rcases hb with h | h | h | h <;> rw [h] at hleft
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
  have hbadgt : 2 * N * number fs < S * total fs := by
    rcases hb with h | h | h | h <;> rw [h] <;> simp [mul_assoc]
  have hSN : S < 2 * N := by
    by_contra h
    have hmul := Nat.mul_le_mul_right (total fs) (show 2 * N ≤ S by omega)
    have hone : number fs + 1 ≤ total fs := by omega
    have hgap := Nat.mul_le_mul_left (2 * N) hone
    have hlarge := hgap.trans (hmul)
    simp only [mul_add, mul_one] at hlarge
    rcases hb with h | h | h | h <;> nlinarith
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
  decide (s = 2*n+2 ∨ s = 2*n+6 ∨ s = 2*n+14 ∨ s = 2*n+18)

private def bound : ℕ := 10^21

private def linearOK (N S : ℕ) : Bool :=
  let d := 2*N-S
  decide ((S-2) % d ≠ 0 ∧ (S-6) % d ≠ 0 ∧
    (S-14) % d ≠ 0 ∧ (S-18) % d ≠ 0)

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

theorem guardLast_ok {N S lo p j : ℕ} (_hn : 10 ≤ N) (hs : 20 ≤ S)
    (hl : 31 ≤ lo) (hp : lo ≤ p) (hj : 0 < j)
    (hlt : N * p^j < 10^21) (hcheck : guardLast N S lo = true) :
    ¬ Bad (N*p^j) (S*geo p j) := by
  have hlt' : N*p^j < bound := by simpa [bound] using hlt
  simp only [guardLast, Bool.and_eq_true, Bool.or_eq_true] at hcheck
  rcases hcheck with ⟨⟨hSN, hlinear⟩, hhigh⟩
  have hSN' : S < 2*N := of_decide_eq_true hSN
  by_cases hj1 : j = 1
  · subst j
    have hlin : (S-2) % (2*N-S) ≠ 0 ∧ (S-6) % (2*N-S) ≠ 0 ∧
        (S-14) % (2*N-S) ≠ 0 ∧ (S-18) % (2*N-S) ≠ 0 := by
      simpa [linearOK] using hlinear
    intro hbad
    simp only [Bad, geo, pow_one, one_mul] at hbad
    rcases hbad with hbad | hbad | hbad | hbad
    · apply hlin.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.2.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.2.2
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

lemma skip_prime {p : ℕ} (hp : p.Prime) (h : 31 ≤ p) : skip p = false := by
  have q (j : ℕ) (h1 : 2 ≤ j) (h2 : j < 31) : p%j ≠ 0 := by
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
    (emptyOddClass S d u span (c+14) && emptyOddClass S d u span (c+18))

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
  | [], N, S => walk 6 N S 31
  | (p,m)::xs, N,S =>
      scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 31^6))
        (fun j => fixed xs (N*p^j) (S*geo p j)) 18 m


def slots : List (ℕ × ℕ) := [(3,3),(7,1),(19,1),(29,1)]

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

lemma not_done {N S lo : ℕ} {fs : List (ℕ × ℕ)} (hn : 10 ≤ N) (hs : 20 ≤ S)
    (ha : 27 ∣ N) (hl : 31 ≤ lo) (hne : fs ≠ [])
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
  rcases hb with h | h | h | h
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.1.1
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.1.2
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.2.1
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.2.2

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
    (hn : 10 ≤ N) (hs : 20 ≤ S) (ha : 27 ∣ N) (hl : 31 ≤ lo)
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
      have hnn : 10 ≤ N * p^j :=
        hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
      have hss : 20 ≤ S * geo p j :=
        hs.trans (Nat.le_mul_of_pos_right _ (geo_pos p j))
      have haa : 27 ∣ N * p^j := dvd_mul_of_dvd_left ha _
      have hll : 31 ≤ p+2 := by omega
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
    (hfit : List.Forall₂ Fits ds xs) (hr : Ready 31 ys) (hy : ys.length = 6)
    (hn : 10 ≤ N * number xs) (hs : 20 ≤ S * total xs)
    (ha : 27 ∣ N * number xs)
    (hlt : N * number xs * number ys < 10^21)
    (ok : fixed ds N S = true) :
    ¬ Bad (N * number xs * number ys) (S * total xs * total ys) := by
  intro hb
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hbound :=
    (prune ys hn hs ha (show 31 ≤ 31 by decide) hne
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
        (Nat.not_le.mpr ((Nat.mul_le_mul_right (31^6) hstep).trans_lt hsize)))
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

theorem even_total (fs : List (ℕ × ℕ)) (h : (7,1) ∈ fs) : Even (total fs) := by
  induction fs with
  | nil => simp at h
  | cons x fs ih =>
      rw [List.mem_cons] at h
      simp only [total, List.map_cons, List.prod_cons]
      rcases h with rfl | h
      · exact (by norm_num [geo] : Even (geo 7 1)).mul_right _
      · exact (ih h).mul_left _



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



def DenseFrom (L n : ℕ) : Prop :=
  ∀ x u : ℕ, L * u ≤ x → 57 * x ≤ n * u →
    ∃ d : ℕ, d ∣ n ∧ d * u ≤ x ∧ 14 * x ≤ 27 * (d * u)

abbrev Dense (n : ℕ) : Prop := DenseFrom 57 n

private def GoodChain (n : ℕ) : List ℕ → Prop
  | [] => False
  | [d] => d ∣ n
  | d :: e :: ds => d ∣ n ∧ 14 * e ≤ 27 * d ∧ GoodChain n (e :: ds)

private def lastD (d : ℕ) : List ℕ → ℕ
  | [] => d
  | e :: ds => lastD e ds

private theorem chain_cover {n x u d : ℕ} (ds : List ℕ)
    (hg : GoodChain n (d :: ds)) (hlo : d * u ≤ x)
    (hhi : x ≤ lastD d ds * u) :
    ∃ q : ℕ, q ∣ n ∧ q * u ≤ x ∧ 14 * x ≤ 27 * (q * u) := by
  induction ds generalizing d with
  | nil =>
      simp only [GoodChain, lastD] at hg hhi
      exact ⟨d, hg, hlo, by nlinarith⟩
  | cons e ds ih =>
      simp only [GoodChain] at hg
      by_cases hnow : 14 * x ≤ 27 * (d * u)
      · exact ⟨d, hg.1, hlo, hnow⟩
      · apply ih (d := e) hg.2.2
        · have hlink := Nat.mul_le_mul_right u hg.2.1
          have hlink' : 14 * (e * u) ≤ 27 * (d * u) := by
            simpa [mul_assoc] using hlink
          have hstrict : 27 * (d * u) < 14 * x := by omega
          have := hlink'.trans_lt hstrict
          omega
        · exact hhi

lemma p_ge_37_of_31 {h p : ℕ} (hh : 31 ≤ h) (hhp : h < p) (pp : p.Prime) :
    37 ≤ p := by
  have hgap : ∀ d ∈ Finset.Icc (32 : ℕ) 36, ¬ d.Prime := by decide
  by_contra! hsmall
  exact hgap p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) pp

private def baseChain : List ℕ := [57, 87, 133, 203, 261, 399, 609, 783, 1197, 1827]

private theorem base_dense : Dense 104139 := by
  have hc : GoodChain 104139 baseChain := by norm_num [baseChain, GoodChain]
  intro x u hlo hhi
  have hend : x ≤ 1827 * u := by omega
  exact chain_cover (n := 104139) (d := 57) baseChain.tail hc hlo hend

private def sevenChain : List ℕ :=
  [19, 27, 49, 87, 147, 261, 441, 783, 1421, 1827, 2793, 4959, 8379, 12789]

set_option maxHeartbeats 500000 in
private theorem seven_dense : DenseFrom 19 728973 := by
  have hc : GoodChain 728973 sevenChain := by norm_num [sevenChain, GoodChain]
  intro x u hlo hhi
  have hend : x ≤ 12789 * u := by omega
  exact chain_cover (n := 728973) (d := 19) sevenChain.tail hc hlo hend

/- Cover the two copies of the old chain, leaving only the gap between
   its last divisor and the first divisor multiplied by p. -/
private theorem splice_dense {L n p : ℕ} (h : DenseFrom L n)
    (bridge : ∀ x u : ℕ, n * u < 57 * x → x < L * (p * u) →
      ∃ d : ℕ, d ∣ n * p ∧ d * u ≤ x ∧ 14 * x ≤ 27 * (d * u)) :
    DenseFrom L (n * p) := by
  intro x u hlo hhi
  by_cases hlarge : L * (p * u) ≤ x
  · have hupp : 57 * x ≤ n * (p * u) := by
      simpa [mul_assoc] using hhi
    obtain ⟨d, hd, hdx, hr⟩ := h x (p * u) hlarge hupp
    refine ⟨d * p, Nat.mul_dvd_mul_right hd p, ?_, ?_⟩
    · simpa [mul_assoc] using hdx
    · simpa [mul_assoc] using hr
  by_cases hsmall : 57 * x ≤ n * u
  · obtain ⟨d, hd, hdx, hr⟩ := h x u hlo hsmall
    exact ⟨d, hd.trans (dvd_mul_right n p), hdx, hr⟩
  exact bridge x u (by omega) (by omega)

private theorem grow_from {L n p : ℕ} (h : DenseFrom L n)
    (hsmall : 57 * L * p ≤ n) : DenseFrom L (n * p) := by
  apply splice_dense h
  intro x u hgt hlt
  have hup : 57 * x ≤ n * u := by
    calc
      57 * x ≤ 57 * (L * (p * u)) := Nat.mul_le_mul_left 57 hlt.le
      _ = 57 * L * p * u := by simp only [mul_assoc]
      _ ≤ n * u := Nat.mul_le_mul_right u hsmall
  exact (Nat.not_le_of_gt hgt hup).elim

theorem grow_dense {n p : ℕ} (h : Dense n) (hsmall : 3249 * p ≤ n) :
    Dense (n * p) :=
  grow_from (L := 57) h hsmall

/- Connect 1827 to 57h, using two extra divisors exactly when the
   direct link is too long. There is no prime between 61 and 65. -/
private theorem bridge_dense {h : ℕ} (ph : h.Prime) (hmax : h ≤ 92) :
    Dense (104139 * h) := by
  apply splice_dense (L := 57) base_dense
  intro x u hlo hhi
  have hleft : 1827 * u ≤ x := by omega
  have hright : x ≤ (57 * h) * u := by simpa only [mul_assoc] using hhi.le
  have d1 : 1827 ∣ 104139 * h := dvd_mul_of_dvd_left (by decide : 1827 ∣ 104139) h
  have d2 : 57 * h ∣ 104139 * h := Nat.mul_dvd_mul_right (by decide : 57 ∣ 104139) h
  by_cases hcut : h ≤ 61
  · have hc : GoodChain (104139 * h) [1827, 57 * h] :=
      ⟨d1, by omega, d2⟩
    exact chain_cover (n := 104139 * h) (d := 1827) [57 * h] hc hleft hright
  · have h65 : 65 ≤ h := by
      have hgap : ∀ d ∈ Finset.Icc (62 : ℕ) 64, ¬ d.Prime := by decide
      by_contra! hsmall
      exact hgap h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ph
    have d29 : 29 * h ∣ 104139 * h := Nat.mul_dvd_mul_right (by decide : 29 ∣ 104139) h
    have d3 : 3591 ∣ 104139 * h := dvd_mul_of_dvd_left (by decide : 3591 ∣ 104139) h
    have hc : GoodChain (104139 * h) [1827, 29 * h, 3591, 57 * h] :=
      ⟨d1, by omega, d29, by omega, d3, by omega, d2⟩
    exact chain_cover (n := 104139 * h) (d := 1827) [29 * h, 3591, 57 * h]
      hc hleft hright

/- Use n/57 beyond the chain, then n/29 when x is large enough to
   leave a remainder of at least 19. -/
theorem dense_step {n x : ℕ} (h : Dense n) (h57 : 57 ∣ n) (h29 : 29 ∣ n)
    (hbig : 104139 < n) (hx : 550 ≤ x) (hb : 15 * x ≤ n) :
    ∃ d ∈ n.properDivisors, d ≤ x - 19 ∧ x - d < d := by
  by_cases ha : 57 * (x - 19) ≤ n
  · have hlo : 57 * 1 ≤ x - 19 := by omega
    have hhi : 57 * (x - 19) ≤ n * 1 := by omega
    obtain ⟨d, hd, hdx, hr⟩ := h (x - 19) 1 hlo hhi
    simp only [mul_one] at hd hdx hr
    exact ⟨d, Nat.mem_properDivisors.mpr ⟨hd, by omega⟩, hdx, by omega⟩
  by_cases hm : 29 * (x - 19) ≤ n
  · obtain ⟨d,rfl⟩ := h57
    exact ⟨d, Nat.mem_properDivisors.mpr ⟨dvd_mul_left d 57, by omega⟩, by omega, by omega⟩
  · obtain ⟨d,rfl⟩ := h29
    exact ⟨d, Nat.mem_properDivisors.mpr ⟨dvd_mul_left d 29, by omega⟩, by omega, by omega⟩



private lemma dense_pow {n p : ℕ} (hd : Dense n) (hp : 0 < p)
    (hsmall : 3249 * p ≤ n) (e : ℕ) : Dense (n * p^e) := by
  induction e with
  | zero => simpa using hd
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    apply grow_dense ih
    exact hsmall.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e))

private lemma grow_power {K n p : ℕ} (hd : Dense n) (hk : K ≤ n) (hp : 0 < p)
    (hsmall : 3249 * p ≤ K) (e : ℕ) : Dense (n * p^e) ∧ K ≤ n * p^e :=
  ⟨dense_pow hd hp (hsmall.trans hk) e, hk.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e))⟩

/- z is the number of sevens remaining after extracting 3³ · 7 · 19 · 29. -/
private lemma first_pair {h p z : ℕ} (hh : 31 ≤ h) (hp : 37 ≤ p)
    (hmax : h ≤ 533) (pmax : p ≤ 900) (ph : h.Prime) (hcase : h ≤ 92 ∨ 1 ≤ z) :
    Dense (104139 * 7^z * h * p) := by
  cases z with
  | zero =>
    rw [pow_zero, mul_one]
    exact grow_dense (p := p) (bridge_dense ph (by omega)) (by omega)
  | succ z =>
    have d1 := grow_from (L := 19) (p := h) seven_dense (by omega)
    have d2 : Dense (728973 * h) := by
      intro x u hlo hhi
      exact d1 x u (by omega) hhi
    have d3 := grow_dense (p := p) d2 (by omega)
    have hbig : 728973 * h ≤ 728973 * h * p := Nat.le_mul_of_pos_right _ (by omega)
    have d4 := dense_pow d3 (by decide : 0 < 7) (by omega) z
    rw [show 104139 * 7^(z+1) * h * p = 728973 * h * p * 7^z by rw [pow_succ]; ring]
    exact d4

private lemma power_lower {k p e : ℕ} (hk : k ≤ p) (hp : 0 < p) (he : 1 ≤ e) :
    k ≤ p^e := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [show 1+v=v+1 by omega, pow_succ]
  exact hk.trans (Nat.le_mul_of_pos_left _ (pow_pos hp v))

set_option maxHeartbeats 2500000 in
lemma covered_number {n h p q r t u a z b c f i j k l m : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hh : 31 ≤ h) (hhp : h < p) (hpq : p < q) (hqr : q < r)
    (hrt : r < t) (htu : t < u) (ph : h.Prime) (pp : p.Prime)
    (hcase : h ≤ 92 ∨ 2 ≤ z)
    (hn : n = 3^a * 7^z * 19^b * 29^c * h^f *
      p^i * q^j * r^k * t^l * u^m)
    (hlt : n < 10^21) :
    104139 ∣ n ∧ 104139 < n ∧ u ∣ n ∧ Dense n := by
  have hp37 := p_ge_37_of_31 hh hhp pp
  have hq' : 0 < q := by omega
  have hr' : 0 < r := by omega
  have ht' : 0 < t := by omega
  have hu' : 0 < u := by omega
  have hbase : 104139*h*p*q*r*t*u ≤ n := by
    rw [hn]
    have step :
        3^3 * 7^1 * 19^1 * 29^1 * h^1 * p^1 * q^1 * r^1 * t^1 * u^1 ≤
        3^a * 7^z * 19^b * 29^c * h^f * p^i * q^j * r^k * t^l * u^m := by
      gcongr <;> omega
    simpa only [pow_one,
      show 3^3 * 7 * 19 * 29 = (104139:ℕ) by decide] using step
  have hmax : h ≤ 533 := by
    by_contra! hhbig
    have hlarge : 104139 * 534 * 534 * 534 * 534 * 534 * 534 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have pmax : p ≤ 900 := by
    by_contra! hpbig
    have hlarge : 104139 * 31 * 900 * 900 * 900 * 900 * 900 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have qmax : q ≤ 2000 := by
    by_contra! hqbig
    have hlarge : 104139 * 31 * 37 * 2000 * 2000 * 2000 * 2000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have rmax : r ≤ 10000 := by
    by_contra! hrbig
    have hlarge : 104139 * 31 * 37 * 38 * 10000 * 10000 * 10000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have tmax : t ≤ 100000 := by
    by_contra! htbig
    have hlarge : 104139 * 31 * 37 * 38 * 39 * 100000 * 100000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have umax : u ≤ 150000000 := by
    by_contra! hubig
    have hlarge : 104139 * 31 * 37 * 38 * 39 * 40 * 150000000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have hnlarge : 104139 * 31 * 37 * 38 * 39 * 40 * 41 ≤ n := by
    apply le_trans _ hbase
    gcongr <;> omega
  have hdiv : u ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self u (by omega)) _
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hshape : n =
      104139*7^z*h*p*3^a*19^b*29^c*h^f*p^i*q^j*r^k*t^l*u^m := by
    rw [hn]
    simp only [pow_add, pow_one]
    ring
  have hx : 104139 ∣ n := by
    rw [hshape]
    exact ⟨7^z*h*p*3^a*19^b*29^c*h^f*p^i*q^j*r^k*t^l*u^m, by ring⟩
  refine ⟨hx, by omega, hdiv, ?_⟩
  have d0 := first_pair (z := z) hh hp37 hmax pmax ph (by omega)
  have b0 : 119447433 ≤ 104139 * 7^z * h * p := by
    have h7 : 104139 ≤ 104139 * 7^z := Nat.le_mul_of_pos_right _ (pow_pos (by decide) z)
    exact Nat.mul_le_mul (Nat.mul_le_mul h7 hh) hp37
  obtain ⟨d1,b1⟩ := grow_power d0 b0 (by decide : 0 < 3) (by decide) a
  obtain ⟨d2,b2⟩ := grow_power d1 b1 (by decide : 0 < 19) (by decide) b
  obtain ⟨d3,b3⟩ := grow_power d2 b2 (by decide : 0 < 29) (by decide) c
  obtain ⟨d4,b4⟩ := grow_power d3 b3 ph.pos (by omega) f
  obtain ⟨d5,b5⟩ := grow_power d4 b4 pp.pos (by omega) i
  obtain ⟨d6,b6⟩ := grow_power d5 b5 hq' (by omega) j
  have d7 := dense_pow d6 hr' ((show 3249 * r ≤ 119447433 by omega).trans b6) k
  have hqj : 38 ≤ q^j := power_lower (by omega) hq' hj
  have hrk : 39 ≤ r^k := power_lower (by omega) hr' hk
  have b7 := Nat.mul_le_mul (Nat.mul_le_mul b5 hqj) hrk
  have d8 := dense_pow d7 ht' ((show 3249 * t ≤ 119447433 * 38 * 39 by omega).trans b7) l
  have htl : 40 ≤ t^l := power_lower (by omega) ht' hl
  have b8 := Nat.mul_le_mul b7 htl
  have d9 := dense_pow d8 hu' ((show 3249 * u ≤ 119447433 * 38 * 39 * 40 by omega).trans b8) m
  rw [hshape]
  exact d9

private lemma geo_one_even {p : ℕ} (hp : Odd p) : Even (geo p 1) := by
  simpa [geo] using hp.add_one

set_option maxHeartbeats 600000 in
lemma tail_even {n h p q r t u a z b c f i j k l m : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hm : 1 ≤ m)
    (hh : 31 ≤ h) (hp : 31 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t)
    (htu : t < u)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime) (pu : u.Prime)
    (hn : n = 3^a * 7^z * 19^b * 29^c * h^f * p^i * q^j * r^k * t^l * u^m)
    (hlt : n < 10^21) :
    Even (total [(3,a),(7,z),(19,b),(29,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]) := by
  have hq31 : 31 ≤ q := by omega
  have hr31 : 31 ≤ r := by omega
  have ht31 : 31 ≤ t := by omega
  have hu31 : 31 ≤ u := by omega
  have hone : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1 := by
    by_contra hnone
    have hi2 : 2 ≤ i := by omega
    have hj2 : 2 ≤ j := by omega
    have hk2 : 2 ≤ k := by omega
    have hl2 : 2 ≤ l := by omega
    have hm2 : 2 ≤ m := by omega
    have hbig : 3228309 * 31^10 ≤ n := by
      rw [hn]
      have hs :
          3^3 * 7^1 * 19^1 * 29^1 * 31^1 *
              31^2 * 31^2 * 31^2 * 31^2 * 31^2 ≤
            3^a * 7^z * 19^b * 29^c * h^f *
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
    let A := geo 3 a * geo 7 z * geo 19 b * geo 29 c * geo h f
    let B := geo q j * geo r k * geo t l * geo u m
    have hev : Even (A * geo p i * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo q j) := by
      rw [hj1]
      exact geo_one_even (pq.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 29 c * geo h f * geo p i
    let B := geo r k * geo t l * geo u m
    have hev : Even (A * geo q j * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo r k) := by
      rw [hk1]
      exact geo_one_even (pr.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 29 c * geo h f *
      geo p i * geo q j
    let B := geo t l * geo u m
    have hev : Even (A * geo r k * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo t l) := by
      rw [hl1]
      exact geo_one_even (pt.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 29 c * geo h f *
      geo p i * geo q j * geo r k
    have hev : Even (A * geo t l * geo u m) := (he.mul_left A).mul_right (geo u m)
    simpa [total, A, mul_assoc] using hev
  · have he : Even (geo u m) := by
      rw [hm1]
      exact geo_one_even (pu.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 29 c * geo h f *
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

/-- When 7 occurs once, (551/294) · (93/92)^6 < 2 rules out h ≥ 93. -/
private lemma abundance_cut {h p q r t u a z b c f i j k l m : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hhp : h < p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (hav : 2 * number [(3,a),(7,z),(19,b),(29,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)] <
      total [(3,a),(7,z),(19,b),(29,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]) :
    h ≤ 92 ∨ 2 ≤ z := by
  by_contra hfail
  have hh93 : 93 ≤ h := by omega
  have hz1 : z = 1 := by omega
  subst z
  let ys : List (ℕ × ℕ) := [(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]
  have htail : total ys * 92^6 ≤ number ys * 93^6 :=
    (ratio_list ys (show 2 ≤ 93 by decide) (by simp [ys]; omega) (by simp [ys])).le
  have h29 := ratio_prepend (geo_ratio (by decide : 2 ≤ 29) le_rfl hc).le htail
  have h19 := ratio_prepend (geo_ratio (by decide : 2 ≤ 19) le_rfl hb).le h29
  have h7 := ratio_prepend (by decide : geo 7 1 * 7 ≤ 7^1 * 8) h19
  have h3 := ratio_prepend
    (geo_ratio (by decide : 2 ≤ 3) le_rfl (by omega : 0 < a)).le h7
  exact (not_le_of_gt hav) (ratio_at_most_two h3 (by decide) (by decide))

set_option maxHeartbeats 3100000 in
theorem exclude_row {h p q r t u a z b c f i j k l m : ℕ}
    (cert : fixed slots 1 1 = true)
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hh : 31 ≤ h) (hhp : h < p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (ph : h.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime) (pu : u.Prime) :
    let fs : List (ℕ × ℕ) :=
      [(3,a),(7,z),(19,b),(29,c),(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]
    let n := number fs
    (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1) →
    n < 10^21 → n.Weird → (∀ v ∈ n.properDivisors, v.Deficient) → False := by
  intro fs n hpw hlt hw hmin
  have hn : n =
      3^a * 7^z * 19^b * 29^c * h^f * p^i * q^j * r^k * t^l * u^m := by
    simp [n,fs,number,mul_assoc]
  have hsig : sigma 1 n = total fs := sigma_list fs hpw.1 hpw.2
  have hav : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  have hav' : 2 * n < total fs := by rw [← hsig]; exact hav
  have hcase := abundance_cut ha hz hb hc hf hi hj hk hl hm hhp hpq hqr hrt htu hav'
  obtain ⟨hbase,hbig,hudiv,hden⟩ :=
    covered_number ha hz hb hc hf hi hj hk hl hm hh hhp hpq hqr hrt htu ph pp hcase hn hlt
  obtain ⟨E,heq⟩ := Nat.exists_eq_add_of_le hav.le
  have hE : 0 < E := by omega
  have hEv : Even E := by
    have htot : Even (total fs) :=
      tail_even ha (by omega) hb hc hf hi hj hk hl hm (by omega) (by omega)
        hpq hqr hrt htu pp pq pr pt pu hn hlt
    obtain ⟨w,hw'⟩ := htot
    rw [hsig] at heq
    exact ⟨w-n, by omega⟩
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
  have h57 : 57 ∣ n := dvd_trans (by decide : 57 ∣ 104139) hbase
  have h29 : 29 ∣ n := dvd_trans (by decide : 29 ∣ 104139) hbase
  have hem := Erdos470Wide.excess_le_eighteen_of_dense_divisors hw heq
    (Finset.Subset.refl _) (Erdos470Wide.cover_prefix hbase hbig)
    (fun x hx hxE => W470.dense_step hden h57 h29 hbig hx (by omega))
  have h189 : 189 ∣ n := dvd_trans (by decide : 189 ∣ 104139) hbase
  have hbad : Bad n (sigma 1 n) := by
    rcases Erdos470Wide.excess_mem_of_small_even h189 hw heq hE hem hEv with
      h | h | h | h
    · exact .inl (heq.trans (congrArg (2*n + ·) h))
    · exact .inr (.inl (heq.trans (congrArg (2*n + ·) h)))
    · exact .inr (.inr (.inl (heq.trans (congrArg (2*n + ·) h))))
    · exact .inr (.inr (.inr (heq.trans (congrArg (2*n + ·) h))))
  let xs : List (ℕ × ℕ) := [(3,a),(7,z),(19,b),(29,c)]
  let ys : List (ℕ × ℕ) := [(h,f),(p,i),(q,j),(r,k),(t,l),(u,m)]
  have hfit : List.Forall₂ Fits slots xs :=
    .cons ⟨rfl,by norm_num,ha⟩ (.cons ⟨rfl,by norm_num,hz⟩
      (.cons ⟨rfl,by norm_num,hb⟩ (.cons ⟨rfl,by norm_num,hc⟩ .nil)))
  have hready : Ready 31 ys :=
    ⟨hh,ph,oh,hf,gap oh op hhp,pp,op,hi,gap op oq hpq,pq,oq,hj,gap oq orr hqr,pr,orr,hk,
      gap orr ot hrt,pt,ot,hl,gap ot ou htu,pu,ou,hm,trivial⟩
  have nn : n = 1 * number xs * number ys := by simp [n,fs,number,xs,ys,mul_assoc]
  have ss : sigma 1 n = 1 * total xs * total ys := by
    rw [hsig]
    simp [total,fs,xs,ys,mul_assoc]
  have h27 : 27 ∣ number xs := by
    have h3 : 27 ∣ 3^a := pow_dvd_pow 3 (by omega : 3 ≤ a)
    exact dvd_mul_of_dvd_left h3 (number [(7,z),(19,b),(29,c)])
  have hpos := number_pos xs (by simp [xs])
  have hsize27 := Nat.le_of_dvd hpos h27
  have nlo : 10 ≤ 1 * number xs := by omega
  have slo : 20 ≤ 1 * total xs := by
    have hs' := total_gt_number xs (by simp [xs]) (by simp [xs]; omega)
    omega
  have nh : 27 ∣ 1 * number xs := dvd_mul_of_dvd_right h27 _
  rw [ss,nn] at hbad
  rw [nn] at hlt
  exact fixed_ok hfit hready rfl nlo slo nh hlt cert hbad

end W470

namespace W470

private def split201FixedScan (p : ℕ) (xs : List (ℕ × ℕ)) (N S : ℕ) :
    ℕ → ℕ → Bool :=
  scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 31^6))
    (fun j => fixed xs (N*p^j) (S*geo p j))

private def split201ExpScan (t N S p : ℕ) : ℕ → ℕ → Bool :=
  scanTo (fun j => decide (10^21 ≤ N*p^j * p^t))
    (fun j => walk t (N*p^j) (S*geo p j) (p+2))

private def split201Prime (t N S p : ℕ) : Bool :=
  skip p || split201ExpScan t N S p 10 1

private def split201OddScan (t N S : ℕ) : ℕ → ℕ → Bool :=
  scanOddTo (doneBox (t+1) N S) (split201Prime t N S)

private theorem split201FixedStep (p : ℕ) (xs : List (ℕ × ℕ))
    (N S fuel nextFuel j nextJ : ℕ)
    (hfuel : nextFuel + 1 = fuel) (hj : j + 1 = nextJ)
    (h : fixed xs (N*p^j) (S*geo p j) = true)
    (ht : split201FixedScan p xs N S nextFuel nextJ = true) :
    split201FixedScan p xs N S fuel j = true := by
  rw [← hfuel]
  rw [← hj] at ht
  change scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 31^6))
    (fun j => fixed xs (N*p^j) (S*geo p j)) nextFuel (j+1) = true at ht
  simp only [split201FixedScan, scanTo, h, ht, Bool.true_and, Bool.or_true]

private theorem split201FixedRoot (p j : ℕ) (xs : List (ℕ × ℕ)) (N S : ℕ)
    (h : split201FixedScan p xs N S 18 j = true) :
    fixed ((p,j)::xs) N S = true := by
  rw [fixed]
  exact h

private theorem split201FixedNil (N S : ℕ) (h : walk 6 N S 31 = true) :
    fixed [] N S = true := by
  rw [fixed]
  exact h

private theorem split201ExpStep (t N S p fuel nextFuel j nextJ : ℕ)
    (hfuel : nextFuel + 1 = fuel) (hj : j + 1 = nextJ)
    (h : walk t (N*p^j) (S*geo p j) (p+2) = true)
    (ht : split201ExpScan t N S p nextFuel nextJ = true) :
    split201ExpScan t N S p fuel j = true := by
  rw [← hfuel]
  rw [← hj] at ht
  change scanTo (fun j => decide (10^21 ≤ N*p^j * p^t))
    (fun j => walk t (N*p^j) (S*geo p j) (p+2)) nextFuel (j+1) = true at ht
  simp only [split201ExpScan, scanTo, h, ht, Bool.true_and, Bool.or_true]

private theorem split201PrimeOK (t N S p : ℕ)
    (h : split201ExpScan t N S p 10 1 = true) : split201Prime t N S p = true := by
  simp only [split201Prime, h, Bool.or_true]

private theorem split201Skip (t N S p : ℕ) (h : skip p = true) :
    split201Prime t N S p = true := by
  simp only [split201Prime, h, Bool.true_or]

private theorem split201OddStep (t N S fuel nextFuel p nextP : ℕ)
    (hfuel : nextFuel + 1 = fuel) (hp : p + 2 = nextP)
    (h : split201Prime t N S p = true)
    (ht : split201OddScan t N S nextFuel nextP = true) :
    split201OddScan t N S fuel p = true := by
  rw [← hfuel]
  rw [← hp] at ht
  change scanOddTo (doneBox (t+1) N S) (split201Prime t N S) nextFuel (p+2) = true at ht
  simp only [split201OddScan, scanOddTo, h, ht, Bool.true_and, Bool.or_true]

private theorem split201WalkRoot (t remaining tail N S lo : ℕ)
    (hr : t+2 = remaining) (ht : t+1 = tail)
    (h : split201OddScan tail N S 5300 lo = true) :
    walk remaining N S lo = true := by
  rw [← hr, walk]
  rw [← ht] at h
  change (S%27 == 0 || decide (2*N ≤ S) || doneBox (t+2) N S lo || impossibleOdd N S (lo^(t+2)) ||
    split201OddScan (t+1) N S 5300 lo) = true
  simp only [h, Bool.or_true]

private theorem split201FixedArgs (xs : List (ℕ × ℕ)) {N S N' S' : ℕ}
    (hn : N = N') (hs : S = S') (h : fixed xs N' S' = true) : fixed xs N S = true := by
  rw [hn, hs]
  exact h

private theorem split201WalkArgs (t lo : ℕ) {N S N' S' : ℕ}
    (hn : N = N') (hs : S = S') (h : walk t N' S' lo = true) : walk t N S lo = true := by
  rw [hn, hs]
  exact h

/- 3253 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part0 : fixed [] 104139 192000 = true := by decide +kernel

/- 1217 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part1 : split201FixedScan 29 [] 3591 6400 17 2 = true := by decide +kernel

private theorem split201Part2 : split201FixedScan 29 [] 3591 6400 18 1 = true := split201FixedStep 29 [] 3591 6400 18 17 1 2 rfl rfl (split201FixedArgs [] (N := 3591*29^1) (S := 6400*geo 29 1) (N' := 104139) (S' := 192000) (by decide +kernel) (by decide +kernel) split201Part0) split201Part1

private theorem split201Part3 : fixed [(29,1)] 3591 6400 = true := split201FixedRoot 29 1 [] 3591 6400 split201Part2

/- 2205 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part4 : split201FixedScan 19 [(29,1)] 189 320 17 2 = true := by decide +kernel

private theorem split201Part5 : split201FixedScan 19 [(29,1)] 189 320 18 1 = true := split201FixedStep 19 [(29,1)] 189 320 18 17 1 2 rfl rfl (split201FixedArgs [(29,1)] (N := 189*19^1) (S := 320*geo 19 1) (N' := 3591) (S' := 6400) (by decide +kernel) (by decide +kernel) split201Part3) split201Part4

private theorem split201Part6 : fixed [(19,1),(29,1)] 189 320 = true := split201FixedRoot 19 1 [(29,1)] 189 320 split201Part5

/- 0 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part7 : fixed [(19,1),(29,1)] 1323 2280 = true := by decide +kernel

/- 1755 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part8 : split201ExpScan 5 5102811 9600000 31 10 1 = true := by decide +kernel

/- 1868 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part9 : split201OddScan 5 5102811 9600000 5299 33 = true := by decide +kernel

private theorem split201Part10 : split201OddScan 5 5102811 9600000 5300 31 = true := split201OddStep 5 5102811 9600000 5300 5299 31 33 rfl rfl (split201PrimeOK 5 5102811 9600000 31 split201Part8) split201Part9

private theorem split201Part11 : walk 6 5102811 9600000 31 = true := split201WalkRoot 4 6 5 5102811 9600000 31 rfl rfl split201Part10

private theorem split201Part12 : fixed [] 5102811 9600000 = true := split201FixedNil 5102811 9600000 split201Part11

/- 358 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part13 : split201FixedScan 29 [] 175959 320000 17 2 = true := by decide +kernel

private theorem split201Part14 : split201FixedScan 29 [] 175959 320000 18 1 = true := split201FixedStep 29 [] 175959 320000 18 17 1 2 rfl rfl (split201FixedArgs [] (N := 175959*29^1) (S := 320000*geo 29 1) (N' := 5102811) (S' := 9600000) (by decide +kernel) (by decide +kernel) split201Part12) split201Part13

private theorem split201Part15 : fixed [(29,1)] 175959 320000 = true := split201FixedRoot 29 1 [] 175959 320000 split201Part14

/- 510 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part16 : split201FixedScan 19 [(29,1)] 9261 16000 17 2 = true := by decide +kernel

private theorem split201Part17 : split201FixedScan 19 [(29,1)] 9261 16000 18 1 = true := split201FixedStep 19 [(29,1)] 9261 16000 18 17 1 2 rfl rfl (split201FixedArgs [(29,1)] (N := 9261*19^1) (S := 16000*geo 19 1) (N' := 175959) (S' := 320000) (by decide +kernel) (by decide +kernel) split201Part15) split201Part16

private theorem split201Part18 : fixed [(19,1),(29,1)] 9261 16000 = true := split201FixedRoot 19 1 [(29,1)] 9261 16000 split201Part17

/- 2230 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part19 : split201FixedScan 7 [(19,1),(29,1)] 27 40 15 4 = true := by decide +kernel

private theorem split201Part20 : split201FixedScan 7 [(19,1),(29,1)] 27 40 16 3 = true := split201FixedStep 7 [(19,1),(29,1)] 27 40 16 15 3 4 rfl rfl (split201FixedArgs [(19,1),(29,1)] (N := 27*7^3) (S := 40*geo 7 3) (N' := 9261) (S' := 16000) (by decide +kernel) (by decide +kernel) split201Part18) split201Part19

private theorem split201Part21 : split201FixedScan 7 [(19,1),(29,1)] 27 40 17 2 = true := split201FixedStep 7 [(19,1),(29,1)] 27 40 17 16 2 3 rfl rfl (split201FixedArgs [(19,1),(29,1)] (N := 27*7^2) (S := 40*geo 7 2) (N' := 1323) (S' := 2280) (by decide +kernel) (by decide +kernel) split201Part7) split201Part20

private theorem split201Part22 : split201FixedScan 7 [(19,1),(29,1)] 27 40 18 1 = true := split201FixedStep 7 [(19,1),(29,1)] 27 40 18 17 1 2 rfl rfl (split201FixedArgs [(19,1),(29,1)] (N := 27*7^1) (S := 40*geo 7 1) (N' := 189) (S' := 320) (by decide +kernel) (by decide +kernel) split201Part6) split201Part21

private theorem split201Part23 : fixed [(7,1),(19,1),(29,1)] 27 40 = true := split201FixedRoot 7 1 [(19,1),(29,1)] 27 40 split201Part22

/- 0 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part24 : split201ExpScan 4 9684927 18585600 37 10 1 = true := by decide +kernel

/- 99 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part25 : split201ExpScan 4 9684927 18585600 41 10 1 = true := by decide +kernel

/- 2767 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part26 : split201ExpScan 4 9684927 18585600 43 10 1 = true := by decide +kernel

/- 2461 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part27 : split201OddScan 4 9684927 18585600 5294 45 = true := by decide +kernel

private theorem split201Part28 : split201OddScan 4 9684927 18585600 5295 43 = true := split201OddStep 4 9684927 18585600 5295 5294 43 45 rfl rfl (split201PrimeOK 4 9684927 18585600 43 split201Part26) split201Part27

private theorem split201Part29 : split201OddScan 4 9684927 18585600 5296 41 = true := split201OddStep 4 9684927 18585600 5296 5295 41 43 rfl rfl (split201PrimeOK 4 9684927 18585600 41 split201Part25) split201Part28

private theorem split201Part30 : split201OddScan 4 9684927 18585600 5297 39 = true := split201OddStep 4 9684927 18585600 5297 5296 39 41 rfl rfl (split201Skip 4 9684927 18585600 39 (by decide +kernel)) split201Part29

private theorem split201Part31 : split201OddScan 4 9684927 18585600 5298 37 = true := split201OddStep 4 9684927 18585600 5298 5297 37 39 rfl rfl (split201PrimeOK 4 9684927 18585600 37 split201Part24) split201Part30

private theorem split201Part32 : split201OddScan 4 9684927 18585600 5299 35 = true := split201OddStep 4 9684927 18585600 5299 5298 35 37 rfl rfl (split201Skip 4 9684927 18585600 35 (by decide +kernel)) split201Part31

private theorem split201Part33 : split201OddScan 4 9684927 18585600 5300 33 = true := split201OddStep 4 9684927 18585600 5300 5299 33 35 rfl rfl (split201Skip 4 9684927 18585600 33 (by decide +kernel)) split201Part32

private theorem split201Part34 : walk 5 9684927 18585600 33 = true := split201WalkRoot 3 5 4 9684927 18585600 33 rfl rfl split201Part33

/- 488 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part35 : split201ExpScan 5 312417 580800 31 9 2 = true := by decide +kernel

private theorem split201Part36 : split201ExpScan 5 312417 580800 31 10 1 = true := split201ExpStep 5 312417 580800 31 10 9 1 2 rfl rfl (split201WalkArgs 5 33 (N := 312417*31^1) (S := 580800*geo 31 1) (N' := 9684927) (S' := 18585600) (by decide +kernel) (by decide +kernel) split201Part34) split201Part35

/- 2409 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part37 : split201OddScan 5 312417 580800 5299 33 = true := by decide +kernel

private theorem split201Part38 : split201OddScan 5 312417 580800 5300 31 = true := split201OddStep 5 312417 580800 5300 5299 31 33 rfl rfl (split201PrimeOK 5 312417 580800 31 split201Part36) split201Part37

private theorem split201Part39 : walk 6 312417 580800 31 = true := split201WalkRoot 4 6 5 312417 580800 31 rfl rfl split201Part38

private theorem split201Part40 : fixed [] 312417 580800 = true := split201FixedNil 312417 580800 split201Part39

/- 1369 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part41 : split201FixedScan 29 [] 10773 19360 17 2 = true := by decide +kernel

private theorem split201Part42 : split201FixedScan 29 [] 10773 19360 18 1 = true := split201FixedStep 29 [] 10773 19360 18 17 1 2 rfl rfl (split201FixedArgs [] (N := 10773*29^1) (S := 19360*geo 29 1) (N' := 312417) (S' := 580800) (by decide +kernel) (by decide +kernel) split201Part40) split201Part41

private theorem split201Part43 : fixed [(29,1)] 10773 19360 = true := split201FixedRoot 29 1 [] 10773 19360 split201Part42

/- 1631 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part44 : split201FixedScan 19 [(29,1)] 567 968 17 2 = true := by decide +kernel

private theorem split201Part45 : split201FixedScan 19 [(29,1)] 567 968 18 1 = true := split201FixedStep 19 [(29,1)] 567 968 18 17 1 2 rfl rfl (split201FixedArgs [(29,1)] (N := 567*19^1) (S := 968*geo 19 1) (N' := 10773) (S' := 19360) (by decide +kernel) (by decide +kernel) split201Part43) split201Part44

private theorem split201Part46 : fixed [(19,1),(29,1)] 567 968 = true := split201FixedRoot 19 1 [(29,1)] 567 968 split201Part45

/- 0 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part47 : fixed [(19,1),(29,1)] 3969 6897 = true := by decide +kernel

/- 1928 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part48 : split201ExpScan 5 15308433 29040000 31 10 1 = true := by decide +kernel

/- 2490 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part49 : split201OddScan 5 15308433 29040000 5299 33 = true := by decide +kernel

private theorem split201Part50 : split201OddScan 5 15308433 29040000 5300 31 = true := split201OddStep 5 15308433 29040000 5300 5299 31 33 rfl rfl (split201PrimeOK 5 15308433 29040000 31 split201Part48) split201Part49

private theorem split201Part51 : walk 6 15308433 29040000 31 = true := split201WalkRoot 4 6 5 15308433 29040000 31 rfl rfl split201Part50

private theorem split201Part52 : fixed [] 15308433 29040000 = true := split201FixedNil 15308433 29040000 split201Part51

/- 387 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part53 : split201FixedScan 29 [] 527877 968000 17 2 = true := by decide +kernel

private theorem split201Part54 : split201FixedScan 29 [] 527877 968000 18 1 = true := split201FixedStep 29 [] 527877 968000 18 17 1 2 rfl rfl (split201FixedArgs [] (N := 527877*29^1) (S := 968000*geo 29 1) (N' := 15308433) (S' := 29040000) (by decide +kernel) (by decide +kernel) split201Part52) split201Part53

private theorem split201Part55 : fixed [(29,1)] 527877 968000 = true := split201FixedRoot 29 1 [] 527877 968000 split201Part54

/- 364 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part56 : split201FixedScan 19 [(29,1)] 27783 48400 17 2 = true := by decide +kernel

private theorem split201Part57 : split201FixedScan 19 [(29,1)] 27783 48400 18 1 = true := split201FixedStep 19 [(29,1)] 27783 48400 18 17 1 2 rfl rfl (split201FixedArgs [(29,1)] (N := 27783*19^1) (S := 48400*geo 19 1) (N' := 527877) (S' := 968000) (by decide +kernel) (by decide +kernel) split201Part55) split201Part56

private theorem split201Part58 : fixed [(19,1),(29,1)] 27783 48400 = true := split201FixedRoot 19 1 [(29,1)] 27783 48400 split201Part57

/- 1006 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part59 : split201FixedScan 7 [(19,1),(29,1)] 81 121 15 4 = true := by decide +kernel

private theorem split201Part60 : split201FixedScan 7 [(19,1),(29,1)] 81 121 16 3 = true := split201FixedStep 7 [(19,1),(29,1)] 81 121 16 15 3 4 rfl rfl (split201FixedArgs [(19,1),(29,1)] (N := 81*7^3) (S := 121*geo 7 3) (N' := 27783) (S' := 48400) (by decide +kernel) (by decide +kernel) split201Part58) split201Part59

private theorem split201Part61 : split201FixedScan 7 [(19,1),(29,1)] 81 121 17 2 = true := split201FixedStep 7 [(19,1),(29,1)] 81 121 17 16 2 3 rfl rfl (split201FixedArgs [(19,1),(29,1)] (N := 81*7^2) (S := 121*geo 7 2) (N' := 3969) (S' := 6897) (by decide +kernel) (by decide +kernel) split201Part47) split201Part60

private theorem split201Part62 : split201FixedScan 7 [(19,1),(29,1)] 81 121 18 1 = true := split201FixedStep 7 [(19,1),(29,1)] 81 121 18 17 1 2 rfl rfl (split201FixedArgs [(19,1),(29,1)] (N := 81*7^1) (S := 121*geo 7 1) (N' := 567) (S' := 968) (by decide +kernel) (by decide +kernel) split201Part46) split201Part61

private theorem split201Part63 : fixed [(7,1),(19,1),(29,1)] 81 121 = true := split201FixedRoot 7 1 [(19,1),(29,1)] 81 121 split201Part62

/- 829 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part64 : fixed [(7,1),(19,1),(29,1)] 243 364 = true := by decide +kernel

/- 2949 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part65 : fixed [(29,1)] 96957 174880 = true := by decide +kernel

/- 1000 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part66 : split201FixedScan 19 [(29,1)] 5103 8744 17 2 = true := by decide +kernel

private theorem split201Part67 : split201FixedScan 19 [(29,1)] 5103 8744 18 1 = true := split201FixedStep 19 [(29,1)] 5103 8744 18 17 1 2 rfl rfl (split201FixedArgs [(29,1)] (N := 5103*19^1) (S := 8744*geo 19 1) (N' := 96957) (S' := 174880) (by decide +kernel) (by decide +kernel) split201Part65) split201Part66

private theorem split201Part68 : fixed [(19,1),(29,1)] 5103 8744 = true := split201FixedRoot 19 1 [(29,1)] 5103 8744 split201Part67

/- 912 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part69 : split201FixedScan 7 [(19,1),(29,1)] 729 1093 17 2 = true := by decide +kernel

private theorem split201Part70 : split201FixedScan 7 [(19,1),(29,1)] 729 1093 18 1 = true := split201FixedStep 7 [(19,1),(29,1)] 729 1093 18 17 1 2 rfl rfl (split201FixedArgs [(19,1),(29,1)] (N := 729*7^1) (S := 1093*geo 7 1) (N' := 5103) (S' := 8744) (by decide +kernel) (by decide +kernel) split201Part68) split201Part69

private theorem split201Part71 : fixed [(7,1),(19,1),(29,1)] 729 1093 = true := split201FixedRoot 7 1 [(19,1),(29,1)] 729 1093 split201Part70

/- 2983 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part72 : fixed [(7,1),(19,1),(29,1)] 2187 3280 = true := by decide +kernel

/- 3343 odd scan positions. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem split201Part73 : split201FixedScan 3 [(7,1),(19,1),(29,1)] 1 1 13 8 = true := by decide +kernel

private theorem split201Part74 : split201FixedScan 3 [(7,1),(19,1),(29,1)] 1 1 14 7 = true := split201FixedStep 3 [(7,1),(19,1),(29,1)] 1 1 14 13 7 8 rfl rfl (split201FixedArgs [(7,1),(19,1),(29,1)] (N := 1*3^7) (S := 1*geo 3 7) (N' := 2187) (S' := 3280) (by decide +kernel) (by decide +kernel) split201Part72) split201Part73

private theorem split201Part75 : split201FixedScan 3 [(7,1),(19,1),(29,1)] 1 1 15 6 = true := split201FixedStep 3 [(7,1),(19,1),(29,1)] 1 1 15 14 6 7 rfl rfl (split201FixedArgs [(7,1),(19,1),(29,1)] (N := 1*3^6) (S := 1*geo 3 6) (N' := 729) (S' := 1093) (by decide +kernel) (by decide +kernel) split201Part71) split201Part74

private theorem split201Part76 : split201FixedScan 3 [(7,1),(19,1),(29,1)] 1 1 16 5 = true := split201FixedStep 3 [(7,1),(19,1),(29,1)] 1 1 16 15 5 6 rfl rfl (split201FixedArgs [(7,1),(19,1),(29,1)] (N := 1*3^5) (S := 1*geo 3 5) (N' := 243) (S' := 364) (by decide +kernel) (by decide +kernel) split201Part64) split201Part75

private theorem split201Part77 : split201FixedScan 3 [(7,1),(19,1),(29,1)] 1 1 17 4 = true := split201FixedStep 3 [(7,1),(19,1),(29,1)] 1 1 17 16 4 5 rfl rfl (split201FixedArgs [(7,1),(19,1),(29,1)] (N := 1*3^4) (S := 1*geo 3 4) (N' := 81) (S' := 121) (by decide +kernel) (by decide +kernel) split201Part63) split201Part76

private theorem split201Part78 : split201FixedScan 3 [(7,1),(19,1),(29,1)] 1 1 18 3 = true := split201FixedStep 3 [(7,1),(19,1),(29,1)] 1 1 18 17 3 4 rfl rfl (split201FixedArgs [(7,1),(19,1),(29,1)] (N := 1*3^3) (S := 1*geo 3 3) (N' := 27) (S' := 40) (by decide +kernel) (by decide +kernel) split201Part23) split201Part77

private theorem split201Part79 : fixed [(3,3),(7,1),(19,1),(29,1)] 1 1 = true := split201FixedRoot 3 3 [(7,1),(19,1),(29,1)] 1 1 split201Part78

theorem split201Certificate : fixed slots 1 1 = true := by
  rw [slots]
  exact split201Part79

end W470

private theorem cert : W470.fixed W470.slots 1 1 = true := W470.split201Certificate

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys h hpw
  obtain ⟨hs,ht,hL⟩ := h
  rcases xs with _ | ⟨⟨p0,a⟩, _ | ⟨⟨p1,z⟩, _ | ⟨⟨p2,b⟩, _ |
    ⟨⟨p3,c⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨p3p,rfl,ha⟩,⟨p7p,rfl,hz⟩,⟨p19p,rfl,hb⟩,
    ⟨p29p,rfl,hc⟩⟩ := hs
  rcases ys with _ | ⟨⟨h,f⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ |
    ⟨⟨t,l⟩, _ | ⟨⟨u,m⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at hL
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hh,_,ph,_,hf,hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,
    htt,_,pt,_,hl,hu,_,pu,_,hm,_⟩ := ht
  exact W470.exclude_row cert ha hz hb hc hf hi hj hk hl hm (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) ph pp pq pr pt pu hpw
