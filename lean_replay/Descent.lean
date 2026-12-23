-- 与 Elementary.lean 和 Roots.lean 一起导出。各步只使用整数等式和正性。
private abbrev RelPrime (a b : ℤ) := Nat.Coprime a.natAbs b.natAbs

private theorem copPowers {a b : ℤ} (h : RelPrime a b) (i j : ℕ) :
    RelPrime (a^i) (b^j) := by
  unfold RelPrime
  rw [Int.natAbs_pow, Int.natAbs_pow]
  exact (h.pow_left i).pow_right j

private theorem copBase (a : ℤ) {b : ℤ} (n : ℕ) (hn : n ≠ 0)
    (cp : RelPrime (a^n) b) : RelPrime a b := by
  unfold RelPrime at *
  rw [Int.natAbs_pow] at cp
  have d := Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left a.natAbs b.natAbs)
    (dvd_pow_self a.natAbs hn)) (Nat.gcd_dvd_right a.natAbs b.natAbs)
  rw [cp.gcd_eq_one] at d
  exact Nat.eq_one_of_dvd_one d

-- a,b 都是 x,y 的整数线性组合，因而 x,y 的公因子也整除 a,b。
private theorem copLinear {a b : ℤ} (h : RelPrime a b) (x y p q r s : ℤ)
    (ha : a = p*x + q*y) (hb : b = r*x + s*y) : RelPrime x y := by
  obtain ⟨m, n, eq⟩ := euclidRows a b
  rw [Int.gcd_def, h.gcd_eq_one, ha, hb] at eq
  norm_num at eq
  apply coprimeByLinear x y (m*p+n*r) (m*q+n*s)
  linarith only [eq]

private theorem squareMod (a : ℤ) : a^2 % 4 = a % 2 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℤ, a = 2*k ∨ a = 2*k+1 := ⟨a/2, by omega⟩ <;>
    ring_nf <;> omega

private theorem oddBase (a : ℤ) (n : ℕ) (hn : n ≠ 0) (h : a^n % 2 = 1) :
    a % 2 = 1 := by
  by_contra bad
  have even : (2 : ℤ) ∣ a := by omega
  have : (2 : ℤ) ∣ a^n := dvd_trans even (dvd_pow_self a hn)
  omega

private theorem legParity {a b c : ℤ} (h : RelPrime a b) (eq : a^2+b^2=c^2) :
    (a%2 = 1 ∧ b%2 = 0 ∨ b%2 = 1 ∧ a%2 = 0) ∧ c%2 = 1 := by
  have notBoth : ¬ (a%2 = 0 ∧ b%2 = 0) := by
    obtain ⟨m, n, e⟩ := euclidRows a b
    rw [Int.gcd_def, h.gcd_eq_one] at e
    intro both
    have da : (2 : ℤ) ∣ a := by omega
    have db : (2 : ℤ) ∣ b := by omega
    have := dvd_add (dvd_mul_of_dvd_left da m) (dvd_mul_of_dvd_left db n)
    omega
  have := squareMod a
  have := squareMod b
  have := squareMod c
  omega

-- 除掉一个同次幂公因子，同时保留正整数商及其定义式。
private theorem dividePower (d z t : ℤ) (k : ℕ) (hk : k ≠ 0)
    (hd : 0 < d) (hz : 0 < z) (eq : d^k*t = z^k) :
    ∃ w : ℤ, 0 < w ∧ d*w = z ∧ t = w^k := by
  have div : d^k ∣ z^k := ⟨t, eq.symm⟩
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_pow,
      Nat.pow_dvd_pow_iff hk, Int.natAbs_dvd_natAbs] at div
  obtain ⟨w, hw⟩ := div
  refine ⟨w, pos_of_mul_pos_right (hw ▸ hz : 0 < d*w) hd.le, hw.symm, ?_⟩
  rw [hw, mul_pow] at eq
  exact mul_left_cancel₀ (pow_ne_zero k hd.ne') eq

-- 对两因式 (c-a)/2 与 (c+a)/2 分别构造平方根。
private theorem halfRoots (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (cp : RelPrime a b) (odd : a%2 = 1) (eq : a^2+b^2=c^2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u^2+a=v^2 ∧ u^2+v^2=c ∧ 2*u*v=b ∧
      RelPrime u v ∧ RelPrime a u ∧ RelPrime c u ∧ RelPrime c v := by
  have parity := legParity cp eq
  have lt : a < c := (sq_lt_sq₀ ha.le hc.le).mp (by nlinarith)
  let x := (c-a)/2
  let y := (c+a)/2
  let z := b/2
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have h1 : x+y = c := by omega
  have h2 : y-x = a := by omega
  have h3 : 2*z = b := by omega
  have prod : x*y = z^2 := by rw [← h1, ← h2, ← h3] at eq; linarith only [eq]
  have ca : RelPrime c a := by
    apply copLinear (copPowers cp 1 2) c a 0 1 c (-a) <;> linarith only [eq]
  have xy := copLinear ca x y 1 1 (-1) 1 (by omega) (by omega)
  obtain ⟨u, hu, eu⟩ := factorRoot x y z 2 (by decide) hx xy prod
  obtain ⟨v, hv, ev⟩ := factorRoot y x z 2 (by decide) hy xy.symm (by rw [mul_comm, prod])
  have uv : u*v = z := by
    apply positivePowEq _ _ 2 (by decide) (by positivity) hz
    rw [mul_pow, eu, ev, prod]
  rw [← eu, ← ev] at h1 h2
  refine ⟨u,v,hu,hv,by omega,h1,by rw [mul_assoc, uv, h3], ?_, ?_, ?_, ?_⟩
  · exact copLinear xy u v u 0 0 v (by linarith only [eu]) (by linarith only [ev])
  · exact copLinear xy a u 0 u 1 u (by linarith only [eu]) (by linarith only [ev,h2])
  · exact copLinear xy c u 0 u 1 (-u) (by linarith only [eu]) (by linarith only [ev,h1])
  · exact copLinear xy c v 1 (-v) 0 v (by linarith only [eu,h1]) (by linarith only [ev])

-- 只按第三坐标下降。每个叶子必须交付同一关系的严格更小正整数解。
private theorem descendThird (P : ℤ → ℤ → ℤ → Prop)
    (step : ∀ x y z, 0 < x → 0 < y → 0 < z → P x y z →
      (∀ u v w, 0 < u → 0 < v → 0 < w → P u v w → w < z → False) → False)
    (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (eq : P x y z) : False := by
  generalize measure : z.natAbs = n
  induction n using Nat.strongRecOn generalizing x y z with
  | ind n ih =>
    apply step x y z hx hy hz eq
    intro u v w hu hv hw hp lt
    exact ih w.natAbs (by omega) u v w hu hv hw hp rfl
