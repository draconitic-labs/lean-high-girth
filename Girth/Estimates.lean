module

public import Girth.Count

/-! Numerical estimates for the two exceptional sets. -/

@[expose] public section

namespace Girth
open Finset

lemma choose_bound (N x : ℕ) (hx : 0 < x) :
    (N.choose x : ℝ) ≤ (3 * N / (x : ℝ)) ^ x := by
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h : (x : ℝ)^x / x.factorial ≤ 3^x := by
    apply (Real.pow_div_factorial_le_exp x (by positivity : (0 : ℝ) ≤ x) x).trans
    simpa only [mul_one] using
      (show Real.exp ((x : ℝ) * 1) ≤ 3^x by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le h3 _)
  refine (Nat.choose_le_pow_div x N).trans ?_
  rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
  calc
    _ = ((x : ℝ)^x / x.factorial) * (N : ℝ)^x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

lemma shrink_cost {x P A m : ℕ} (hx : 0 < x) (hp : x ≤ P) (ha : 0 < A)
    (hscale : A^10 * x ≤ P^11) (hm : 11*x ≤ 10*m) :
    ((x : ℝ)/P)^m ≤ ((x : ℝ)/A)^x := by
  have hpx := hx.trans_le hp
  have hρ : (x : ℝ)/P ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hp)
  have h1 : ((x : ℝ)/P)^11 ≤ ((x : ℝ)/A)^10 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show x^11 * A^10 ≤ x^10 * P^11 by
      rw [pow_succ, mul_assoc, mul_comm x (A^10)]
      exact Nat.mul_le_mul_left _ hscale)
  apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
  rw [← pow_mul, ← pow_mul, mul_comm m, mul_comm x, pow_mul _ 10 x]
  exact (pow_le_pow_of_le_one (by positivity) hρ hm).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 _)

lemma sparse_cost (x N B C : ℕ) (hx : 0 < x) (hn : 0 < N) (hb : 0 < B) :
    (N.choose x : ℝ) * ((2 : ℝ)^(x*C) * ((x : ℝ)/↑(B * 2^C * 3 * N))^x) ≤
      (1 / (B : ℝ))^x := by
  refine (mul_le_mul_of_nonneg_right (choose_bound N x hx) (by positivity :
      (0 : ℝ) ≤ (2 : ℝ)^(x*C) * ((x : ℝ)/↑(B * 2^C * 3 * N))^x)).trans ?_
  rw [mul_comm x C, pow_mul, ← mul_pow, ← mul_pow]
  apply le_of_eq
  congr 1
  push_cast
  field_simp

lemma geom_sum {B : ℕ} (hB : 1 < B) (n : ℕ) :
    ∑ k ∈ range n, (1 / (B : ℝ))^(k+1) ≤ 1 / ((B : ℝ) - 1) := by
  have hb : 1 < (B : ℝ) := by exact_mod_cast hB
  have hh : 0 < (B : ℝ) - 1 := sub_pos.mpr hb
  have hh' : 0 < (B : ℝ) := by linarith
  let r := 1 / (B : ℝ)
  have h : (∑ k ∈ range n, r^(k+1)) * ((B : ℝ) - 1) = 1 - r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      dsimp [r]
      field_simp
      ring
  rw [le_div_iff₀ hh, h]
  exact sub_le_self _ (by dsimp [r]; positivity)


lemma ratio_pow {q : ℕ} (hq : 0 < q) :
    ((q : ℝ) / (q + 1)) ^ q ≤ 1/2 := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hh := one_add_mul_le_pow (by linarith [show 0 ≤ 1 / (q : ℝ) by positivity] :
    (-2 : ℝ) ≤ 1 / (q : ℝ)) q
  rw [show (q : ℝ) * (1 / (q : ℝ)) = 1 by field_simp,
      show (1 : ℝ) + 1 / (q : ℝ) = ((q : ℝ) + 1) / q by field_simp,
      div_pow, le_div_iff₀ (by positivity)] at hh
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma rare {q n m : ℕ} (hq : 0 < q) (hm : q * (6 * n) ≤ m) :
    ((q : ℝ) / (q + 1)) ^ m ≤ (1/2 : ℝ) ^ (6*n) := by
  have hq' : (q : ℝ) / (q + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  apply (pow_le_pow_of_le_one (by positivity) hq' hm).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (ratio_pow hq) _

lemma dense_cost {C n : ℕ} (hC : 0 < C) (hn : C ≤ n) :
    (2 : ℝ)^(2*n) * (1/2 : ℝ)^(6*n) ≤ 1 / (4 * C) := by
  rw [pow_mul, pow_mul, ← mul_pow, show (2 : ℝ)^2 * (1/2)^6 = 1/16 by norm_num,
    div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : 4 * C ≤ 4^n * 4^n :=
    Nat.mul_le_mul (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 4) (hC.trans_le hn) :
      4 ^ 1 ≤ 4 ^ n)) (hn.trans (Nat.lt_pow_self (by decide : 1 < 4)).le)
  rw [← mul_pow] at h1
  exact_mod_cast h1

end Girth
