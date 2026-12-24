-- 与 Elementary.lean 合并编译。若 a ≡ 3 (mod 4) 且 a ∣ 1+t²，
-- 选取 t 或 -t 的偶剩余 r，得到更小的同类正因子 (1+r²)/a。
private theorem noSquareNegOne (a t : ℤ) (ha : 0 < a) (hm : a % 4 = 3)
    (hd : a ∣ 1+t^2) : False := by
  generalize measure : a.toNat = n
  induction n using Nat.strongRecOn generalizing a t with
  | ind n ih =>
    let s := t % a
    have hs : 0 ≤ s := Int.emod_nonneg t ha.ne'
    have lt : s < a := Int.emod_lt_of_pos t ha
    have ds : a ∣ 1+s^2 := by
      obtain ⟨u, hu⟩ := hd
      have e : t = s + a*(t/a) := (Int.emod_add_ediv t a).symm
      refine ⟨u - (t/a)*(t+s), ?_⟩
      linarith only [hu, congrArg (fun x => x*(t+s)) e]
    obtain ⟨r, hr, hlt, even, div⟩ :
        ∃ r : ℤ, 0 ≤ r ∧ r < a ∧ r%2 = 0 ∧ a ∣ 1+r^2 := by
      by_cases h : s%2 = 0
      · exact ⟨s, hs, lt, h, ds⟩
      obtain ⟨u, hu⟩ := ds
      exact ⟨a-s, by omega, by omega, by omega, u+a-2*s, by linarith only [hu]⟩
    obtain ⟨b, hb⟩ := div
    have pos : 0 < b := pos_of_mul_pos_right (by rw [← hb]; positivity : 0 < a*b) ha.le
    have small : b < a := by
      apply lt_of_mul_lt_mul_left _ ha.le
      rw [← hb]
      nlinarith [show 3 ≤ a by omega, show r+1 ≤ a by omega]
    have modB : b%4 = 3 := by
      obtain ⟨k,hk⟩ : ∃ k : ℤ, a = 4*k+3 := ⟨a/4, by omega⟩
      obtain ⟨m,he⟩ : ∃ m : ℤ, r = 2*m := ⟨r/2, by omega⟩
      rw [hk, he] at hb
      ring_nf at hb
      omega
    exact ih b.toNat (by omega) b r pos modB ⟨a, by rw [hb, mul_comm]⟩ rfl

-- 互素给出 u*s+v*t=1。两平方和乘积恒等式把问题化到 1+w²。
private theorem squareDivisor (a u v : ℤ) (ha : 0 < a) (hm : a % 4 = 3)
    (cop : (Int.gcd u v : ℤ) = 1) (hd : a ∣ u^2+v^2) : False := by
  obtain ⟨s,t,e⟩ := euclidRows u v
  rw [cop] at e
  apply noSquareNegOne a (u*t-v*s) ha hm
  have eq : 1 + (u*t-v*s)^2 = (u^2+v^2)*(s^2+t^2) := by
    linarith only [congrArg (fun z => z^2) e]
  rw [eq]
  exact dvd_mul_of_dvd_left hd _
