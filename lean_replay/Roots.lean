import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

-- 互素分解：若 a*b = c^k，则 gcd(a,c)^k = gcd(a^k,a*b) = a。
private theorem commonPower (a b : ℕ) (k : ℕ) :
    a.gcd b ^ k = (a^k).gcd (b^k) := by
  obtain ⟨u,v,h,ha,hb⟩ := Nat.exists_coprime a b
  have aux (g : ℕ) : g^k = ((u*g)^k).gcd ((v*g)^k) := by
    rw [mul_pow, mul_pow, Nat.gcd_mul_right, ((h.pow_left k).pow_right k).gcd_eq_one, one_mul]
  exact (aux (a.gcd b)).trans (by rw [←ha, ←hb])

private theorem factorRoot (a b c : ℤ) (k : ℕ) (hk : k ≠ 0) (ha : 0 < a)
    (cop : Nat.Coprime a.natAbs b.natAbs) (eq : a*b = c^k) :
    ∃ u : ℤ, 0 < u ∧ u^k = a := by
  have h := congrArg Int.natAbs eq
  rw [Int.natAbs_mul, Int.natAbs_pow] at h
  have root : (a.natAbs.gcd c.natAbs)^k = a.natAbs := by
    rw [commonPower, ← h]
    cases k with
    | zero => contradiction
    | succ n =>
      rw [pow_succ', Nat.gcd_mul_left, (cop.pow_left n).gcd_eq_one, mul_one]
  have heq : (↑(a.natAbs.gcd c.natAbs) : ℤ)^k = a := by
    rw [← Int.natCast_pow, root, Int.natAbs_of_nonneg ha.le]
  refine ⟨_, ?_, heq⟩
  by_contra bad
  have zero : (a.natAbs.gcd c.natAbs) = 0 := by omega
  rw [zero, Int.natCast_zero, zero_pow hk] at heq
  omega

private theorem positivePowEq (a b : ℤ) (k : ℕ) (hk : k ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (eq : a^k = b^k) : a = b := by
  have h := congrArg Int.natAbs eq
  rw [Int.natAbs_pow, Int.natAbs_pow, Nat.pow_left_inj hk] at h
  omega

private theorem coprimeByLinear (a b u v : ℤ) (eq : u*a + v*b = 1) :
    Nat.Coprime a.natAbs b.natAbs := by
  obtain ⟨s,hs⟩ := Int.gcd_dvd_left a b
  obtain ⟨t,ht⟩ := Int.gcd_dvd_right a b
  have dvd : (Int.gcd a b : ℤ) ∣ 1 := by
    use u*s+v*t
    linarith only [eq, congrArg (fun z => u*z) hs, congrArg (fun z => v*z) ht]
  have le := Int.le_of_dvd (by decide : (0 : ℤ) < 1) dvd
  have nz : (Int.gcd a b : ℤ) ≠ 0 := by
    intro e
    rw [e] at dvd
    norm_num at dvd
  have h : (Int.gcd a b : ℤ) = 1 := by omega
  rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def]
  omega
