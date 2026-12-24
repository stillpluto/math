-- 与 Elementary.lean 合并编译。有限列表计数：无重复自然数列表若元素都小于 k，
-- 则长度不超过 k（对 k 归纳，删去值 k 至多删一项）；由此映射到 [0,k) 的
-- 超长无重复列表必有两不同元素同像。只用列表归纳与整数带余除法，
-- 不调用 Finset/基数鸽巢定理。辅助引理只用 List 核心 API。

private theorem finiteCount_nodup_append_tail {s l : List ℕ} :
    (s ++ l).Nodup → l.Nodup := by
  induction s with
  | nil => intro h; exact h
  | cons a s ih => intro h; exact ih (List.nodup_cons.mp h).2

private theorem finiteCount_disjoint_append {s l : List ℕ} :
    (s ++ l).Nodup → ∀ x ∈ s, x ∉ l := by
  induction s with
  | nil => intro _ x hx; simp at hx
  | cons a s ih =>
    intro h x hx
    rw [List.mem_cons] at hx
    have hnd := List.nodup_cons.mp h
    rcases hx with rfl | hx
    · intro ha
      exact hnd.1 (List.mem_append_right _ ha)
    · exact ih hnd.2 x hx

private theorem finiteCount_nodup_append_remove {s t : List ℕ} {k : ℕ} :
    (s ++ k :: t).Nodup → (s ++ t).Nodup := by
  induction s with
  | nil => intro h; exact (List.nodup_cons.mp h).2
  | cons a s ih =>
    intro h
    have hnd := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro ha
      apply hnd.1
      rcases List.mem_append.mp ha with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem k h1)
    · exact ih hnd.2

private theorem finiteCount_length_le (k : ℕ) (l : List ℕ) (hnd : l.Nodup)
    (hb : ∀ x ∈ l, x < k) : l.length ≤ k := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons a t =>
      have ha := hb a (by simp)
      omega
  | succ k ih =>
    by_cases hmem : k ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hmem
      have hks : k ∉ s := fun hk =>
        finiteCount_disjoint_append hnd k hk (by simp)
      have hkt : k ∉ t :=
        (List.nodup_cons.mp (finiteCount_nodup_append_tail hnd)).1
      have hlen := ih (s ++ t) (finiteCount_nodup_append_remove hnd) (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have hxlt := hb x (List.mem_append_left _ hx)
          have hxk : x ≠ k := fun e => hks (e ▸ hx)
          omega
        · have hxlt := hb x (List.mem_append_right _
            (List.mem_cons_of_mem k hx))
          have hxk : x ≠ k := fun e => hkt (e ▸ hx)
          omega)
      have hlength : (s ++ t).length = (s ++ k :: t).length - 1 := by
        simp [List.length_append]
      omega
    · apply Nat.le_succ_of_le
      apply ih l hnd
      intro x hx
      have hxlt := hb x hx
      have hxk : x ≠ k := fun hxe => hmem (hxe ▸ hx)
      omega

private theorem finiteCount_nodup_map {f : ℕ → ℕ} {l : List ℕ}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    l.Nodup → (l.map f).Nodup := by
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hab : a = b := hinj a (by simp) b (by simp [hb]) hfb.symm
      subst hab
      exact (List.nodup_cons.mp hnd).1 hb
    · exact ih (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y
        (List.mem_cons_of_mem a hy) h) (List.nodup_cons.mp hnd).2

private theorem finiteCount_collision {k : ℕ} {f : ℕ → ℕ} {l : List ℕ}
    (hnd : l.Nodup) (hb : ∀ x ∈ l, f x < k) (hsize : k < l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ f a = f b := by
  by_contra hcon
  have hmapnd : (l.map f).Nodup := by
    apply finiteCount_nodup_map _ hnd
    intro a ha b hb hfab
    by_contra hne
    exact hcon ⟨a, ha, b, hb, hne, hfab⟩
  have hle := finiteCount_length_le k (l.map f) hmapnd (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hb x hx)
  rw [List.length_map] at hle
  omega

private theorem finiteCount_interval_collision (U K : ℕ) (F : ℕ → ℤ)
    (hK : 0 < K) (hKU : K ≤ U) :
    ∃ a b : ℕ, a ≤ U ∧ b ≤ U ∧ a ≠ b ∧ (K : ℤ) ∣ F b - F a := by
  have hKz : (0 : ℤ) < (K : ℤ) := by omega
  have hKne : (K : ℤ) ≠ 0 := by omega
  have hcol := finiteCount_collision (l := List.range (U + 1)) (k := K)
    (f := fun x => ((F x) % (K : ℤ)).toNat) List.nodup_range (by
      intro x _
      show ((F x) % (K : ℤ)).toNat < K
      have hnn := Int.emod_nonneg (F x) hKne
      have hlt := Int.emod_lt_of_pos (F x) hKz
      omega) (by simp [List.length_range]; omega)
  obtain ⟨a, ha, b, hb, hne, heq⟩ := hcol
  have heq : ((F a) % (K : ℤ)).toNat = ((F b) % (K : ℤ)).toNat := heq
  rw [List.mem_range] at ha hb
  refine ⟨a, b, by omega, by omega, hne, ?_⟩
  have hmod : F a % (K : ℤ) = F b % (K : ℤ) := by
    have n1 := Int.emod_nonneg (F a) hKne
    have n2 := Int.emod_nonneg (F b) hKne
    omega
  have e1 := Int.emod_add_ediv (F a) (K : ℤ)
  have e2 := Int.emod_add_ediv (F b) (K : ℤ)
  have key : F b - F a = (K : ℤ) * (F b / (K : ℤ) - F a / (K : ℤ)) := by
    linarith only [e1, e2, hmod]
  exact ⟨F b / (K : ℤ) - F a / (K : ℤ), key⟩
