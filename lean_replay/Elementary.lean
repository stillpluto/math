import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Positivity.Basic

set_option autoImplicit false

macro "elementary_arith" : tactic =>
  `(tactic| first | assumption | rfl | ring1 | (norm_num; done) | omega | positivity | linarith | nlinarith)

-- 与正因子定义一致。整数变量的符号条件在蕴含的前件中给出。
def ElementaryPrime (p : ℤ) : Prop :=
  1 < p ∧ ∀ u v : ℤ, 0 < u → 0 < v → p = u*v → u = 1 ∨ v = 1

private theorem gcdLeft {a b d : ℤ} (h : (Int.gcd a b : ℤ) = d) : d ∣ a :=
  h ▸ Int.gcd_dvd_left a b

private theorem gcdRight {a b d : ℤ} (h : (Int.gcd a b : ℤ) = d) : d ∣ b :=
  h ▸ Int.gcd_dvd_right a b

-- 只用整数带余除法构造系数。归纳度量是第二分量的绝对值。
private theorem euclidRows (a b : ℤ) :
    ∃ s t : ℤ, (Int.gcd a b : ℤ) = a*s + b*t := by
  generalize measure : b.natAbs = n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    by_cases zero : b = 0
    · subst b
      rw [Int.gcd_zero_right]
      by_cases sign : 0 ≤ a
      · exact ⟨1, 0, by omega⟩
      · exact ⟨-1, 0, by omega⟩
    have nonneg := Int.emod_nonneg a zero
    have smaller := Int.emod_lt a zero
    obtain ⟨s,t,eq⟩ := ih (a % b).natAbs (by omega) b (a % b) rfl
    refine ⟨t, s - a / b * t, ?_⟩
    rw [Int.gcd_comm b, Int.gcd_emod] at eq
    have div := congrArg (fun z => z * t) (Int.emod_add_ediv a b)
    linarith only [eq, div]
