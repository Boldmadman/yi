import HuTi

/-!
# 互体参数族：2m 位窗口互体的一般定理

把六爻互体推广到 2m 位（位 0 为最低位）：H 在 k < m 处取 v_{k+1}，
在 k ≥ m 处取 v_{k-1}，即去掉首尾两位、中段 2m-2 位折半互换。

一般定理（纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内）：

1. 核：m ≥ 2 时核由两端自由位 (a, b) ∈ Bool² 参数化，共 4 个
   （kernel_bij_bool）；m = 1 时核平凡（kernel_one）。
2. 像：m ≥ 2 时像由 y_{m-2} = y_m、y_{m-1} = y_{m+1} 刻画
   （hutiV_image_iff），并与 Fin (2m-2) → Bool 一一对应，
   |im H| = 2^(2m-2)（image_bij）。
3. 平方像：m ≥ 3 时平方像由 y_{m-3} = y_{m-1} = y_{m+1}、
   y_{m-2} = y_m = y_{m+2} 刻画（hutiV2_image_iff），并与
   Fin (2m-4) → Bool 一一对应，|im H²| = 2^(2m-4)（image2_bij）；
   m = 2 时 im H² = {y | y0 = y2, y1 = y3}，共 4 个（huti2_two_iff）。
4. 幂等范围：H⁴ = H² 当且仅当 m ≤ 3（huti4_iff）；
   m ≥ 4 反例：v = e2 时 H²(e2) = e0，H⁴(e2) = 0 ≠ e0
   （huti2_e2、huti2_e0、huti4_ne_huti2）。
5. n = 6 特例：m = 3 的广义 Nat 编码 hutiG 3 与 HuTi.huti 在 0..63 上
   逐值一致（hutiG_three），像恰为 huti16（hutiG_three_image），
   平方像恰为 [0, 21, 42, 63]（hutiG_three_image2），
   且 H⁴ = H²（hutiG_three_idem）。

相关工作：arXiv:2610.33676 先占了错/综方向，互体参数族未见同题。
依赖 HuTi（进而 KingWen、GuoGua）。
-/

namespace HuTiParam
abbrev Vec (m : Nat) := Fin (2 * m) → Bool
def hutiV (m : Nat) : Vec m → Vec m :=
  fun v k => by
    by_cases h : k.val < m
    · exact v ⟨k.val + 1, by omega⟩
    · exact v ⟨k.val - 1, by omega⟩
def zeroV (m : Nat) : Vec m := fun _ => false
theorem hutiV_apply_lt (m : Nat) (v : Vec m) (k : Fin (2*m)) (h : k.val < m) :
    hutiV m v k = v ⟨k.val + 1, by omega⟩ := by
  simp [hutiV, h]
theorem hutiV_apply_ge (m : Nat) (v : Vec m) (k : Fin (2*m)) (h : ¬ k.val < m) :
    hutiV m v k = v ⟨k.val - 1, by omega⟩ := by
  simp [hutiV, h]

theorem hutiV_eq_zero_iff (m : Nat) (hm : 2 ≤ m) (v : Vec m) :
    hutiV m v = zeroV m ↔ ∀ i : Fin (2*m), 1 ≤ i.val → i.val ≤ 2*m - 2 → v i = false := by
  constructor
  · intro h i h1 h2
    have hz : ∀ k : Fin (2*m), hutiV m v k = false := fun k => congrFun h k
    by_cases hlt : i.val < m
    · have hk : (⟨i.val - 1, by omega⟩ : Fin (2*m)).val < m := by simp; omega
      have hh := hz ⟨i.val - 1, by omega⟩
      rw [hutiV_apply_lt m v _ hk] at hh
      have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (2*m)) = i := Fin.ext (by simp; omega)
      rwa [heq] at hh
    · have hk : ¬ (⟨i.val + 1, by omega⟩ : Fin (2*m)).val < m := by simp; omega
      have hh := hz ⟨i.val + 1, by omega⟩
      rw [hutiV_apply_ge m v _ hk] at hh
      have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (2*m)) = i := Fin.ext (by simp)
      rwa [heq] at hh
  · intro h
    funext k
    by_cases hk : k.val < m
    · rw [hutiV_apply_lt m v k hk]
      have h1 : 1 ≤ k.val + 1 := by omega
      have h2 : k.val + 1 ≤ 2*m - 2 := by omega
      exact h ⟨k.val + 1, by omega⟩ (by simp) (by simpa using h2)
    · rw [hutiV_apply_ge m v k hk]
      have h1 : 1 ≤ k.val - 1 := by omega
      have h2 : k.val - 1 ≤ 2*m - 2 := by omega
      exact h ⟨k.val - 1, by omega⟩ h1 (by simpa using h2)

def kerV (m : Nat) (a b : Bool) : Vec m :=
  fun i => if i.val = 0 then a else if i.val = 2*m - 1 then b else false

theorem kernel_bij_bool (m : Nat) (hm : 2 ≤ m) :
    (∀ v : Vec m, hutiV m v = zeroV m ↔ ∃ a b : Bool, v = kerV m a b) ∧
    (∀ a b a' b' : Bool, kerV m a b = kerV m a' b' → a = a' ∧ b = b') := by
  constructor
  · intro v
    rw [hutiV_eq_zero_iff m hm v]
    constructor
    · intro h
      refine ⟨v ⟨0, by omega⟩, v ⟨2*m - 1, by omega⟩, ?_⟩
      funext i
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi0]; simp [kerV]
      · by_cases h1 : i.val = 2*m - 1
        · have hi1 : i = ⟨2*m - 1, by omega⟩ := Fin.ext (by simp; omega)
          have hne : 2*m - 1 ≠ 0 := by omega
          rw [hi1]; simp [kerV, hne]
        · have hlo : 1 ≤ i.val := by omega
          have hhi : i.val ≤ 2*m - 2 := by omega
          have := h i hlo hhi
          rw [this]
          simp [kerV, h0, h1]
    · intro h
      rcases h with ⟨a, b, rfl⟩
      intro i h1 h2
      have h0 : i.val ≠ 0 := by omega
      have hne : i.val ≠ 2*m - 1 := by omega
      simp [kerV, h0, hne]
  · intro a b a' b' h
    have h0 := congrFun h ⟨0, by omega⟩
    have h1 := congrFun h ⟨2*m - 1, by omega⟩
    have hne : 2*m - 1 ≠ 0 := by omega
    simp [kerV, hne] at h0 h1
    exact ⟨h0, h1⟩

def preV (m : Nat) (y : Vec m) : Vec m :=
  fun i =>
    if h0 : i.val = 0 then false
    else if h1 : i.val = 2*m - 1 then false
    else if hlt : i.val < m then y ⟨i.val - 1, by omega⟩
    else y ⟨i.val + 1, by omega⟩

theorem hutiV_image_iff (m : Nat) (hm : 2 ≤ m) (y : Vec m) :
    (∃ v : Vec m, hutiV m v = y) ↔
      y ⟨m - 2, by omega⟩ = y ⟨m, by omega⟩ ∧
      y ⟨m - 1, by omega⟩ = y ⟨m + 1, by omega⟩ := by
  constructor
  · intro h
    rcases h with ⟨v, rfl⟩
    constructor
    · rw [hutiV_apply_lt m v ⟨m - 2, by omega⟩ (by simp; omega)]
      rw [hutiV_apply_ge m v ⟨m, by omega⟩ (by simp)]
      exact congrArg v (Fin.ext (by simp; omega))
    · rw [hutiV_apply_lt m v ⟨m - 1, by omega⟩ (by simp; omega)]
      rw [hutiV_apply_ge m v ⟨m + 1, by omega⟩ (by simp)]
      exact congrArg v (Fin.ext (by simp; omega))
  · intro h
    refine ⟨preV m y, ?_⟩
    funext k
    by_cases hk : k.val < m
    · rw [hutiV_apply_lt m (preV m y) k hk]
      have hk1 : k.val + 1 ≠ 0 := by omega
      have hk2 : k.val + 1 ≠ 2*m - 1 := by omega
      by_cases hlt : k.val + 1 < m
      · have hpre : preV m y ⟨k.val + 1, by omega⟩ = y ⟨k.val, by omega⟩ := by
          simp [preV, hk2, hlt]
        rw [hpre]
      · have hkm : k = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hpre : preV m y ⟨k.val + 1, by omega⟩ = y ⟨m + 1, by omega⟩ := by
          have hx : k.val + 1 = m := by omega
          have hm0 : m ≠ 0 := by omega
          have hm1 : m ≠ 2*m - 1 := by omega
          simp [preV, hx, hm0, hm1]
        rw [hpre]
        exact h.2.symm.trans (congrArg y hkm.symm)
    · rw [hutiV_apply_ge m (preV m y) k hk]
      have hk1 : k.val - 1 ≠ 0 := by omega
      have hk2 : k.val - 1 ≠ 2*m - 1 := by omega
      by_cases hlt : k.val - 1 < m
      · have hkm : k = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
        have hpre : preV m y ⟨k.val - 1, by omega⟩ = y ⟨m - 2, by omega⟩ := by
          have hx : k.val - 1 = m - 1 := by omega
          have hm0 : m - 1 ≠ 0 := by omega
          have hm1 : m - 1 ≠ 2*m - 1 := by omega
          have hml : m - 1 < m := by omega
          simp [preV, hx, hm0, hm1, hml]
          exact congrArg y (Fin.ext (by simp; omega))
        rw [hpre]
        exact h.1.trans (congrArg y hkm.symm)
      · have hpre : preV m y ⟨k.val - 1, by omega⟩ = y ⟨k.val, by omega⟩ := by
          simp [preV, hk1, hk2, hlt]
          exact congrArg y (Fin.ext (by simp; omega))
        rw [hpre]

theorem hutiV2_apply (m : Nat) (hm : 2 ≤ m) (v : Vec m) (k : Fin (2*m)) :
    hutiV m (hutiV m v) k =
      if h1 : k.val ≤ m - 2 then v ⟨k.val + 2, by omega⟩
      else if h2 : k.val = m - 1 then v ⟨m - 1, by omega⟩
      else if h3 : k.val = m then v ⟨m, by omega⟩
      else v ⟨k.val - 2, by omega⟩ := by
  by_cases hk : k.val < m
  · rw [hutiV_apply_lt m (hutiV m v) k hk]
    by_cases hk2 : k.val + 1 < m
    · rw [hutiV_apply_lt m v ⟨k.val + 1, by omega⟩ (by simp; omega)]
      have hle : k.val ≤ m - 2 := by omega
      rw [dite_eq_left hle]
    · rw [hutiV_apply_ge m v ⟨k.val + 1, by omega⟩ (by simp; omega)]
      have hkeq : k.val = m - 1 := by omega
      have hnle : ¬ (k.val ≤ m - 2) := by omega
      rw [dite_eq_right hnle, dite_eq_left hkeq]
      exact congrArg v (Fin.ext (by simp; omega))
  · rw [hutiV_apply_ge m (hutiV m v) k hk]
    by_cases hk2 : k.val - 1 < m
    · rw [hutiV_apply_lt m v ⟨k.val - 1, by omega⟩ (by simp; omega)]
      have hkeq : k.val = m := by omega
      have hnle : ¬ (k.val ≤ m - 2) := by omega
      have hn2 : ¬ (k.val = m - 1) := by omega
      rw [dite_eq_right hnle, dite_eq_right hn2, dite_eq_left hkeq]
      exact congrArg v (Fin.ext (by simp; omega))
    · rw [hutiV_apply_ge m v ⟨k.val - 1, by omega⟩ (by simp; omega)]
      have hnle : ¬ (k.val ≤ m - 2) := by omega
      have h1 : ¬ (k.val = m - 1) := by omega
      have h2 : ¬ (k.val = m) := by omega
      rw [dite_eq_right hnle, dite_eq_right h1, dite_eq_right h2]
      exact congrArg v (Fin.ext (by simp; omega))

def pre2V (m : Nat) (y : Vec m) : Vec m :=
  fun i =>
    if h0 : i.val < 2 then false
    else if h1 : i.val ≤ m then y ⟨i.val - 2, by omega⟩
    else if h2 : i.val ≤ 2*m - 3 then y ⟨i.val + 2, by omega⟩
    else false

theorem hutiV2_image_iff (m : Nat) (hm : 3 ≤ m) (y : Vec m) :
    (∃ v : Vec m, hutiV m (hutiV m v) = y) ↔
      y ⟨m - 3, by omega⟩ = y ⟨m - 1, by omega⟩ ∧
      y ⟨m - 1, by omega⟩ = y ⟨m + 1, by omega⟩ ∧
      y ⟨m - 2, by omega⟩ = y ⟨m, by omega⟩ ∧
      y ⟨m, by omega⟩ = y ⟨m + 2, by omega⟩ := by
  have hm2 : 2 ≤ m := by omega
  constructor
  · intro h
    rcases h with ⟨v, rfl⟩
    constructor
    · rw [hutiV2_apply m hm2 v ⟨m - 3, by omega⟩]
      rw [hutiV2_apply m hm2 v ⟨m - 1, by omega⟩]
      rw [dite_eq_left (show (⟨m - 3, by omega⟩ : Fin (2*m)).val ≤ m - 2 from by simp; try omega)]
      rw [dite_eq_right (show ¬ ((⟨m - 1, by omega⟩ : Fin (2*m)).val ≤ m - 2) from by simp; try omega)]
      rw [dite_eq_left (show (⟨m - 1, by omega⟩ : Fin (2*m)).val = m - 1 from by simp)]
      exact congrArg v (Fin.ext (by simp; try omega))
    constructor
    · rw [hutiV2_apply m hm2 v ⟨m - 1, by omega⟩]
      rw [hutiV2_apply m hm2 v ⟨m + 1, by omega⟩]
      rw [dite_eq_right (show ¬ ((⟨m - 1, by omega⟩ : Fin (2*m)).val ≤ m - 2) from by simp; try omega)]
      rw [dite_eq_left (show (⟨m - 1, by omega⟩ : Fin (2*m)).val = m - 1 from by simp)]
      rw [dite_eq_right (show ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val ≤ m - 2) from by simp; try omega)]
      rw [dite_eq_right (show ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val = m - 1) from by simp; try omega)]
      rw [dite_eq_right (show ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val = m) from by simp; try omega)]
      exact congrArg v (Fin.ext (by simp; try omega))
    constructor
    · rw [hutiV2_apply m hm2 v ⟨m - 2, by omega⟩]
      rw [hutiV2_apply m hm2 v ⟨m, by omega⟩]
      rw [dite_eq_left (show (⟨m - 2, by omega⟩ : Fin (2*m)).val ≤ m - 2 from by simp)]
      rw [dite_eq_right (show ¬ ((⟨m, by omega⟩ : Fin (2*m)).val ≤ m - 2) from by simp; try omega)]
      rw [dite_eq_right (show ¬ ((⟨m, by omega⟩ : Fin (2*m)).val = m - 1) from by simp; try omega)]
      rw [dite_eq_left (show (⟨m, by omega⟩ : Fin (2*m)).val = m from by simp)]
      exact congrArg v (Fin.ext (by simp; try omega))
    · rw [hutiV2_apply m hm2 v ⟨m, by omega⟩]
      rw [hutiV2_apply m hm2 v ⟨m + 2, by omega⟩]
      rw [dite_eq_right (show ¬ ((⟨m, by omega⟩ : Fin (2*m)).val ≤ m - 2) from by simp; try omega)]
      rw [dite_eq_right (show ¬ ((⟨m, by omega⟩ : Fin (2*m)).val = m - 1) from by simp; try omega)]
      rw [dite_eq_left (show (⟨m, by omega⟩ : Fin (2*m)).val = m from by simp)]
      rw [dite_eq_right (show ¬ ((⟨m + 2, by omega⟩ : Fin (2*m)).val ≤ m - 2) from by simp; try omega)]
      rw [dite_eq_right (show ¬ ((⟨m + 2, by omega⟩ : Fin (2*m)).val = m - 1) from by simp; try omega)]
      rw [dite_eq_right (show ¬ ((⟨m + 2, by omega⟩ : Fin (2*m)).val = m) from by simp; try omega)]
      exact congrArg v (Fin.ext (by simp; try omega))
  · intro h
    rcases h with ⟨h1, h2, h3, h4⟩
    refine ⟨pre2V m y, ?_⟩
    funext k
    rw [hutiV2_apply m hm2 (pre2V m y) k]
    by_cases hk1 : k.val ≤ m - 2
    · rw [dite_eq_left hk1]
      have hlt2 : ¬ (k.val + 2 < 2) := by omega
      have hle : k.val + 2 ≤ m := by omega
      have hpre : pre2V m y ⟨k.val + 2, by omega⟩ = y ⟨k.val, by omega⟩ := by
        simp [pre2V, hlt2, hle]
      rw [hpre]
    · rw [dite_eq_right hk1]
      by_cases hk2 : k.val = m - 1
      · rw [dite_eq_left hk2]
        have hk : k = ⟨m - 1, by omega⟩ := Fin.ext (by simp; try omega)
        have hlt2 : ¬ (m - 1 < 2) := by omega
        have hle : m - 1 ≤ m := by omega
        have hpre : pre2V m y ⟨m - 1, by omega⟩ = y ⟨m - 3, by omega⟩ := by
          simp [pre2V, hlt2, hle]
          exact congrArg y (Fin.ext (by simp; try omega))
        rw [hpre]
        exact h1.trans (congrArg y hk.symm)
      · rw [dite_eq_right hk2]
        by_cases hk3 : k.val = m
        · rw [dite_eq_left hk3]
          have hk : k = ⟨m, by omega⟩ := Fin.ext (by simp; try omega)
          have hlt2 : ¬ (m < 2) := by omega
          have hpre : pre2V m y ⟨m, by omega⟩ = y ⟨m - 2, by omega⟩ := by
            simp [pre2V, hlt2]
          rw [hpre]
          exact h3.trans (congrArg y hk.symm)
        · rw [dite_eq_right hk3]
          have hkge : m + 1 ≤ k.val := by omega
          have hkle : k.val ≤ 2*m - 1 := by omega
          have hlt2 : ¬ (k.val - 2 < 2) := by omega
          by_cases hk4 : k.val = m + 1
          · have hk : k = ⟨m + 1, by omega⟩ := Fin.ext (by simp; try omega)
            rw [hk]
            have hpre : pre2V m y ⟨m + 1 - 2, by omega⟩ = y ⟨m - 3, by omega⟩ := by
              have hx : m + 1 - 2 = m - 1 := by omega
              have hlt2' : ¬ (m - 1 < 2) := by omega
              have hle' : m - 1 ≤ m := by omega
              simp [pre2V, hlt2', hle', hx]
              exact congrArg y (Fin.ext (by rw [Fin.val_mk, Fin.val_mk]; omega))
            rw [hpre]
            exact h1.trans h2
          · by_cases hk5 : k.val = m + 2
            · have hk : k = ⟨m + 2, by omega⟩ := Fin.ext (by simp; try omega)
              rw [hk]
              have hpre : pre2V m y ⟨m + 2 - 2, by omega⟩ = y ⟨m - 2, by omega⟩ := by
                have hx : m + 2 - 2 = m := by omega
                have hlt2' : ¬ (m < 2) := by omega
                have hle' : m ≤ m := by omega
                simp [pre2V, hlt2', hx]
              rw [hpre]
              exact h3.trans h4
            · have hkge3 : m + 3 ≤ k.val := by omega
              have hle : ¬ (k.val - 2 ≤ m) := by omega
              have hle2 : k.val - 2 ≤ 2*m - 3 := by omega
              have hpre : pre2V m y ⟨k.val - 2, by omega⟩ = y ⟨k.val, by omega⟩ := by
                simp [pre2V, hlt2, hle, hle2]
                exact congrArg y (Fin.ext (by rw [Fin.val_mk, Fin.val_mk]; omega))
              rw [hpre]

/-! ## 像空间：H 的像与 2m-2 个自由坐标双射 -/

/-- 像空间自由坐标的嵌入：跳过被约束决定的坐标 m、m+1。 -/
def embCoord (m : Nat) (j : Fin (2*m - 2)) : Fin (2*m) :=
  if h : j.val < m then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩

/-- 由 2m-2 个自由坐标按像约束延拓成完整向量。 -/
def extendV (m : Nat) (hm : 2 ≤ m) (g : Fin (2*m - 2) → Bool) : Vec m :=
  fun i =>
    if h1 : i.val < m then g ⟨i.val, by omega⟩
    else if h2 : i.val = m then g ⟨m - 2, by omega⟩
    else if h3 : i.val = m + 1 then g ⟨m - 1, by omega⟩
    else g ⟨i.val - 2, by omega⟩

theorem extendV_mem (m : Nat) (hm : 2 ≤ m) (g : Fin (2*m - 2) → Bool) :
    ∃ v : Vec m, hutiV m v = extendV m hm g := by
  rw [hutiV_image_iff m hm]
  constructor
  · have hlt : (⟨m - 2, by omega⟩ : Fin (2*m)).val < m := by simp; omega
    have hnlt : ¬ ((⟨m, by omega⟩ : Fin (2*m)).val < m) := by simp
    have heq : (⟨m, by omega⟩ : Fin (2*m)).val = m := by simp
    simp [extendV, hlt, hnlt]
  · have hlt : (⟨m - 1, by omega⟩ : Fin (2*m)).val < m := by simp; omega
    have hnlt : ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val < m) := by simp
    have hne : ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val = m) := by simp
    have heq : (⟨m + 1, by omega⟩ : Fin (2*m)).val = m + 1 := by simp
    simp [extendV, hlt, hnlt]

theorem extendV_comp_emb (m : Nat) (hm : 2 ≤ m) (g : Fin (2*m - 2) → Bool) (j : Fin (2*m - 2)) :
    extendV m hm g (embCoord m j) = g j := by
  by_cases h : j.val < m
  · have he : embCoord m j = ⟨j.val, by omega⟩ := by
      apply Fin.ext; simp [embCoord, h]
    rw [he]
    simp [extendV, h]
  · have he : embCoord m j = ⟨j.val + 2, by omega⟩ := by
      apply Fin.ext; simp [embCoord, h]
    rw [he]
    have hnlt : ¬ (j.val + 2 < m) := by omega
    have hne1 : j.val + 2 ≠ m := by omega
    have hne2 : j.val + 2 ≠ m + 1 := by omega
    simp [extendV, hnlt, hne1, hne2]

theorem image_key (m : Nat) (hm : 2 ≤ m) (y : Vec m)
    (hy : ∃ v : Vec m, hutiV m v = y) :
    y = extendV m hm (fun j => y (embCoord m j)) := by
  have hc := (hutiV_image_iff m hm y).mp hy
  funext i
  by_cases h1 : i.val < m
  · have hpre : extendV m hm (fun j => y (embCoord m j)) i
        = y (embCoord m ⟨i.val, by omega⟩) := by
      simp [extendV, h1]
    rw [hpre]
    have he : embCoord m ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
      apply Fin.ext; simp [embCoord, h1]
    rw [he]
  · by_cases h2 : i.val = m
    · have hpre : extendV m hm (fun j => y (embCoord m j)) i
          = y (embCoord m ⟨m - 2, by omega⟩) := by
        simp [extendV, h2]
      rw [hpre]
      have he : embCoord m ⟨m - 2, by omega⟩ = ⟨m - 2, by omega⟩ := by
        have hlt : m - 2 < m := by omega
        apply Fin.ext; simp [embCoord, hlt]
      rw [he]
      have hi : i = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
      exact (congrArg y hi).trans hc.1.symm
    · by_cases h3 : i.val = m + 1
      · have hpre : extendV m hm (fun j => y (embCoord m j)) i
            = y (embCoord m ⟨m - 1, by omega⟩) := by
          have hnlt : ¬ (m + 1 < m) := by omega
          have hne : ¬ (m + 1 = m) := by omega
          simp [extendV, h3, hnlt]
        rw [hpre]
        have he : embCoord m ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
          have hlt : m - 1 < m := by omega
          apply Fin.ext; simp [embCoord, hlt]
        rw [he]
        have hi : i = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
        exact (congrArg y hi).trans hc.2.symm
      · have hge : m + 2 ≤ i.val := by omega
        have hpre : extendV m hm (fun j => y (embCoord m j)) i
            = y (embCoord m ⟨i.val - 2, by omega⟩) := by
          simp [extendV, h1, h2, h3]
        rw [hpre]
        have he : embCoord m ⟨i.val - 2, by omega⟩ = ⟨i.val, by omega⟩ := by
          apply Fin.ext
          have hnot : ¬ (i.val - 2 < m) := by omega
          simp [embCoord, hnot]
          omega
        rw [he]

theorem image_inj (m : Nat) (hm : 2 ≤ m) (y y' : Vec m)
    (hy : ∃ v, hutiV m v = y) (hy' : ∃ v, hutiV m v = y')
    (h : ∀ j : Fin (2*m - 2), y (embCoord m j) = y' (embCoord m j)) : y = y' := by
  rw [image_key m hm y hy, image_key m hm y' hy']
  congr 1
  funext j
  exact h j


/-- H 的像与 `Fin (2m-2) → Bool` 一一对应（像维 2m-2）。 -/
theorem image_bij (m : Nat) (hm : 2 ≤ m) :
    (∀ g : Fin (2*m - 2) → Bool, ∃ y : Vec m,
      (∃ v : Vec m, hutiV m v = y) ∧ (fun j => y (embCoord m j)) = g) ∧
    (∀ y y' : Vec m, (∃ v, hutiV m v = y) → (∃ v, hutiV m v = y') →
      (∀ j, y (embCoord m j) = y' (embCoord m j)) → y = y') := by
  constructor
  · intro g
    refine ⟨extendV m hm g, extendV_mem m hm g, ?_⟩
    funext j
    exact extendV_comp_emb m hm g j
  · intro y y' hy hy' h
    exact image_inj m hm y y' hy hy' h

/-! ## 平方像：H² 的像与 2m-4 个自由坐标双射（m ≥ 3） -/

/-- 平方像自由坐标的嵌入：跳过被约束决定的坐标 m-1、m、m+1、m+2。 -/
def emb2Coord (m : Nat) (j : Fin (2*m - 4)) : Fin (2*m) :=
  if h : j.val < m - 1 then ⟨j.val, by omega⟩ else ⟨j.val + 4, by omega⟩

/-- 由 2m-4 个自由坐标按平方像约束延拓成完整向量。 -/
def extend2V (m : Nat) (hm : 3 ≤ m) (g : Fin (2*m - 4) → Bool) : Vec m :=
  fun i =>
    if h1 : i.val < m - 1 then g ⟨i.val, by omega⟩
    else if h2 : i.val = m - 1 then g ⟨m - 3, by omega⟩
    else if h3 : i.val = m then g ⟨m - 2, by omega⟩
    else if h4 : i.val = m + 1 then g ⟨m - 3, by omega⟩
    else if h5 : i.val = m + 2 then g ⟨m - 2, by omega⟩
    else g ⟨i.val - 4, by omega⟩

theorem extend2V_mem (m : Nat) (hm : 3 ≤ m) (g : Fin (2*m - 4) → Bool) :
    ∃ v : Vec m, hutiV m (hutiV m v) = extend2V m hm g := by
  rw [hutiV2_image_iff m hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hA : (⟨m - 3, by omega⟩ : Fin (2*m)).val < m - 1 := by simp; omega
    have hB : ¬ ((⟨m - 1, by omega⟩ : Fin (2*m)).val < m - 1) := by simp
    have hC : (⟨m - 1, by omega⟩ : Fin (2*m)).val = m - 1 := by simp
    simp [extend2V, hA, hB]
  · have hA : ¬ ((⟨m - 1, by omega⟩ : Fin (2*m)).val < m - 1) := by simp
    have hB : (⟨m - 1, by omega⟩ : Fin (2*m)).val = m - 1 := by simp
    have hC : ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val < m - 1) := by simp; omega
    have hD : ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val = m - 1) := by simp; omega
    have hE : ¬ ((⟨m + 1, by omega⟩ : Fin (2*m)).val = m) := by simp
    have hF : (⟨m + 1, by omega⟩ : Fin (2*m)).val = m + 1 := by simp
    simp [extend2V, hA, hC, hD]
  · have hA : (⟨m - 2, by omega⟩ : Fin (2*m)).val < m - 1 := by simp; omega
    have hB : ¬ ((⟨m, by omega⟩ : Fin (2*m)).val < m - 1) := by simp
    have hC : ¬ ((⟨m, by omega⟩ : Fin (2*m)).val = m - 1) := by simp; omega
    have hD : (⟨m, by omega⟩ : Fin (2*m)).val = m := by simp
    simp [extend2V, hA, hB, hC]
  · have hA : ¬ ((⟨m, by omega⟩ : Fin (2*m)).val < m - 1) := by simp
    have hB : ¬ ((⟨m, by omega⟩ : Fin (2*m)).val = m - 1) := by simp; omega
    have hC : (⟨m, by omega⟩ : Fin (2*m)).val = m := by simp
    have hD : ¬ ((⟨m + 2, by omega⟩ : Fin (2*m)).val < m - 1) := by simp; omega
    have hE : ¬ ((⟨m + 2, by omega⟩ : Fin (2*m)).val = m - 1) := by simp; omega
    have hF : ¬ ((⟨m + 2, by omega⟩ : Fin (2*m)).val = m) := by simp
    have hG : ¬ ((⟨m + 2, by omega⟩ : Fin (2*m)).val = m + 1) := by simp
    have hH : (⟨m + 2, by omega⟩ : Fin (2*m)).val = m + 2 := by simp
    simp [extend2V, hA, hB, hD, hE]

theorem extend2V_comp_emb2 (m : Nat) (hm : 3 ≤ m) (g : Fin (2*m - 4) → Bool)
    (j : Fin (2*m - 4)) :
    extend2V m hm g (emb2Coord m j) = g j := by
  by_cases h : j.val < m - 1
  · have he : emb2Coord m j = ⟨j.val, by omega⟩ := by
      apply Fin.ext; simp [emb2Coord, h]
    rw [he]
    simp [extend2V, h]
  · have he : emb2Coord m j = ⟨j.val + 4, by omega⟩ := by
      apply Fin.ext; simp [emb2Coord, h]
    rw [he]
    have hnlt : ¬ (j.val + 4 < m - 1) := by omega
    have hne1 : j.val + 4 ≠ m - 1 := by omega
    have hne2 : j.val + 4 ≠ m := by omega
    have hne3 : j.val + 4 ≠ m + 1 := by omega
    have hne4 : j.val + 4 ≠ m + 2 := by omega
    simp [extend2V, hnlt, hne1, hne2, hne3, hne4]

theorem image2_key (m : Nat) (hm : 3 ≤ m) (y : Vec m)
    (hy : ∃ v : Vec m, hutiV m (hutiV m v) = y) :
    y = extend2V m hm (fun j => y (emb2Coord m j)) := by
  rcases (hutiV2_image_iff m hm y).mp hy with ⟨hc1, hc2, hc3, hc4⟩
  funext i
  by_cases h1 : i.val < m - 1
  · have hpre : extend2V m hm (fun j => y (emb2Coord m j)) i
        = y (emb2Coord m ⟨i.val, by omega⟩) := by
      simp [extend2V, h1]
    rw [hpre]
    have he : emb2Coord m ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
      apply Fin.ext; simp [emb2Coord, h1]
    rw [he]
  · by_cases h2 : i.val = m - 1
    · have hpre : extend2V m hm (fun j => y (emb2Coord m j)) i
          = y (emb2Coord m ⟨m - 3, by omega⟩) := by
        simp [extend2V, h2]
      rw [hpre]
      have he : emb2Coord m ⟨m - 3, by omega⟩ = ⟨m - 3, by omega⟩ := by
        have hlt : m - 3 < m - 1 := by omega
        apply Fin.ext; simp [emb2Coord, hlt]
      rw [he]
      have hi : i = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
      exact (congrArg y hi).trans hc1.symm
    · by_cases h3 : i.val = m
      · have hpre : extend2V m hm (fun j => y (emb2Coord m j)) i
            = y (emb2Coord m ⟨m - 2, by omega⟩) := by
          have e1 : ¬ (m < m - 1) := by omega
          have e2 : ¬ (m = m - 1) := by omega
          simp [extend2V, h3, e1, e2]
        rw [hpre]
        have he : emb2Coord m ⟨m - 2, by omega⟩ = ⟨m - 2, by omega⟩ := by
          have hlt : m - 2 < m - 1 := by omega
          apply Fin.ext; simp [emb2Coord, hlt]
        rw [he]
        have hi : i = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
        exact (congrArg y hi).trans hc3.symm
      · by_cases h4 : i.val = m + 1
        · have hpre : extend2V m hm (fun j => y (emb2Coord m j)) i
              = y (emb2Coord m ⟨m - 3, by omega⟩) := by
            have e1 : ¬ (m + 1 < m - 1) := by omega
            have e2 : ¬ (m + 1 = m - 1) := by omega
            have e3 : ¬ (m + 1 = m) := by omega
            simp [extend2V, h4, e1, e2]
          rw [hpre]
          have he : emb2Coord m ⟨m - 3, by omega⟩ = ⟨m - 3, by omega⟩ := by
            have hlt : m - 3 < m - 1 := by omega
            apply Fin.ext; simp [emb2Coord, hlt]
          rw [he]
          have hi : i = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
          exact (congrArg y hi).trans (hc2.symm.trans hc1.symm)
        · by_cases h5 : i.val = m + 2
          · have hpre : extend2V m hm (fun j => y (emb2Coord m j)) i
                = y (emb2Coord m ⟨m - 2, by omega⟩) := by
              have e1 : ¬ (m + 2 < m - 1) := by omega
              have e2 : ¬ (m + 2 = m - 1) := by omega
              have e3 : ¬ (m + 2 = m) := by omega
              have e4 : ¬ (m + 2 = m + 1) := by omega
              simp [extend2V, h5, e1, e2]
            rw [hpre]
            have he : emb2Coord m ⟨m - 2, by omega⟩ = ⟨m - 2, by omega⟩ := by
              have hlt : m - 2 < m - 1 := by omega
              apply Fin.ext; simp [emb2Coord, hlt]
            rw [he]
            have hi : i = ⟨m + 2, by omega⟩ := Fin.ext (by simp; omega)
            exact (congrArg y hi).trans (hc4.symm.trans hc3.symm)
          · have hge : m + 3 ≤ i.val := by omega
            have hpre : extend2V m hm (fun j => y (emb2Coord m j)) i
                = y (emb2Coord m ⟨i.val - 4, by omega⟩) := by
              simp [extend2V, h1, h2, h3, h4, h5]
            rw [hpre]
            have he : emb2Coord m ⟨i.val - 4, by omega⟩ = ⟨i.val, by omega⟩ := by
              apply Fin.ext
              have hnot : ¬ (i.val - 4 < m - 1) := by omega
              simp [emb2Coord, hnot]
              omega
            rw [he]

theorem image2_inj (m : Nat) (hm : 3 ≤ m) (y y' : Vec m)
    (hy : ∃ v, hutiV m (hutiV m v) = y) (hy' : ∃ v, hutiV m (hutiV m v) = y')
    (h : ∀ j : Fin (2*m - 4), y (emb2Coord m j) = y' (emb2Coord m j)) : y = y' := by
  rw [image2_key m hm y hy, image2_key m hm y' hy']
  congr 1
  funext j
  exact h j

/-- H² 的像与 `Fin (2m-4) → Bool` 一一对应（平方像维 2m-4，m ≥ 3）。 -/
theorem image2_bij (m : Nat) (hm : 3 ≤ m) :
    (∀ g : Fin (2*m - 4) → Bool, ∃ y : Vec m,
      (∃ v : Vec m, hutiV m (hutiV m v) = y) ∧ (fun j => y (emb2Coord m j)) = g) ∧
    (∀ y y' : Vec m, (∃ v, hutiV m (hutiV m v) = y) → (∃ v, hutiV m (hutiV m v) = y') →
      (∀ j, y (emb2Coord m j) = y' (emb2Coord m j)) → y = y') := by
  constructor
  · intro g
    refine ⟨extend2V m hm g, extend2V_mem m hm g, ?_⟩
    funext j
    exact extend2V_comp_emb2 m hm g j
  · intro y y' hy hy' h
    exact image2_inj m hm y y' hy hy' h

/-! ## 幂等范围：H⁴ = H² 当且仅当 m ≤ 3 -/

/-- m = 1：H 是换位，H² = id。 -/
theorem huti2_one (v : Vec 1) : hutiV 1 (hutiV 1 v) = v := by
  funext k
  have hk := k.isLt
  by_cases h : k.val < 1
  · rw [hutiV_apply_lt 1 (hutiV 1 v) k h]
    have hge : ¬ (⟨k.val + 1, by omega⟩ : Fin (2*1)).val < 1 := by simp
    rw [hutiV_apply_ge 1 v ⟨k.val + 1, by omega⟩ hge]
    exact congrArg v (Fin.ext (by simp))
  · rw [hutiV_apply_ge 1 (hutiV 1 v) k h]
    have hlt : (⟨k.val - 1, by omega⟩ : Fin (2*1)).val < 1 := by simp; omega
    rw [hutiV_apply_lt 1 v ⟨k.val - 1, by omega⟩ hlt]
    exact congrArg v (Fin.ext (by simp; omega))

/-- m = 2：H⁴ = H²（四点逐点核验）。 -/
theorem huti4_two (v : Vec 2) :
    hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) = hutiV 2 (hutiV 2 v) := by
  funext k
  have hk := k.isLt
  have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases hc with h | h | h | h
  · have e : k = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) k
        = hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) ⟨0, by omega⟩ := congrArg _ e
      _ = hutiV 2 (hutiV 2 v) ⟨0, by omega⟩ := by simp [hutiV]
      _ = hutiV 2 (hutiV 2 v) k := (congrArg _ e).symm
  · have e : k = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) k
        = hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) ⟨1, by omega⟩ := congrArg _ e
      _ = hutiV 2 (hutiV 2 v) ⟨1, by omega⟩ := by simp [hutiV]
      _ = hutiV 2 (hutiV 2 v) k := (congrArg _ e).symm
  · have e : k = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) k
        = hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) ⟨2, by omega⟩ := congrArg _ e
      _ = hutiV 2 (hutiV 2 v) ⟨2, by omega⟩ := by simp [hutiV]
      _ = hutiV 2 (hutiV 2 v) k := (congrArg _ e).symm
  · have e : k = ⟨3, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) k
        = hutiV 2 (hutiV 2 (hutiV 2 (hutiV 2 v))) ⟨3, by omega⟩ := congrArg _ e
      _ = hutiV 2 (hutiV 2 v) ⟨3, by omega⟩ := by simp [hutiV]
      _ = hutiV 2 (hutiV 2 v) k := (congrArg _ e).symm

/-- m = 3：H⁴ = H²（六点逐点核验）。 -/
theorem huti4_three (v : Vec 3) :
    hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) = hutiV 3 (hutiV 3 v) := by
  funext k
  have hk := k.isLt
  have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
  rcases hc with h | h | h | h | h | h
  · have e : k = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) k
        = hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) ⟨0, by omega⟩ := congrArg _ e
      _ = hutiV 3 (hutiV 3 v) ⟨0, by omega⟩ := by simp [hutiV]
      _ = hutiV 3 (hutiV 3 v) k := (congrArg _ e).symm
  · have e : k = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) k
        = hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) ⟨1, by omega⟩ := congrArg _ e
      _ = hutiV 3 (hutiV 3 v) ⟨1, by omega⟩ := by simp [hutiV]
      _ = hutiV 3 (hutiV 3 v) k := (congrArg _ e).symm
  · have e : k = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) k
        = hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) ⟨2, by omega⟩ := congrArg _ e
      _ = hutiV 3 (hutiV 3 v) ⟨2, by omega⟩ := by simp [hutiV]
      _ = hutiV 3 (hutiV 3 v) k := (congrArg _ e).symm
  · have e : k = ⟨3, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) k
        = hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) ⟨3, by omega⟩ := congrArg _ e
      _ = hutiV 3 (hutiV 3 v) ⟨3, by omega⟩ := by simp [hutiV]
      _ = hutiV 3 (hutiV 3 v) k := (congrArg _ e).symm
  · have e : k = ⟨4, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) k
        = hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) ⟨4, by omega⟩ := congrArg _ e
      _ = hutiV 3 (hutiV 3 v) ⟨4, by omega⟩ := by simp [hutiV]
      _ = hutiV 3 (hutiV 3 v) k := (congrArg _ e).symm
  · have e : k = ⟨5, by omega⟩ := Fin.ext (by simp; omega)
    calc hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) k
        = hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) ⟨5, by omega⟩ := congrArg _ e
      _ = hutiV 3 (hutiV 3 v) ⟨5, by omega⟩ := by simp [hutiV]
      _ = hutiV 3 (hutiV 3 v) k := (congrArg _ e).symm

def e2V (m : Nat) : Vec m := fun i => decide (i.val = 2)
def e0V (m : Nat) : Vec m := fun i => decide (i.val = 0)

/-- m ≥ 4 反例：H² 把 e2 送到 e0。 -/
theorem huti2_e2 (m : Nat) (hm : 4 ≤ m) :
    hutiV m (hutiV m (e2V m)) = e0V m := by
  funext k
  rw [hutiV2_apply m (by omega) (e2V m) k]
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · have hle : k.val ≤ m - 2 := by omega
    rw [dite_eq_left hle]
    have hx : k.val + 2 = 2 := by omega
    simp [e2V, e0V, h0]
  · by_cases hle : k.val ≤ m - 2
    · rw [dite_eq_left hle]
      have hx : ¬ (k.val + 2 = 2) := by omega
      simp [e2V, e0V, h0]
    · rw [dite_eq_right hle]
      by_cases h1 : k.val = m - 1
      · rw [dite_eq_left h1]
        have hx : ¬ (m - 1 = 2) := by omega
        simp [e2V, e0V, h0, hx]
      · rw [dite_eq_right h1]
        by_cases h2 : k.val = m
        · rw [dite_eq_left h2]
          have hx : ¬ (m = 2) := by omega
          simp [e2V, e0V, h0, hx]
        · rw [dite_eq_right h2]
          have hx : ¬ (k.val - 2 = 2) := by omega
          simp [e2V, e0V, h0, hx]

/-- m ≥ 2：H² 把 e0 送到零。 -/
theorem huti2_e0 (m : Nat) (hm : 2 ≤ m) :
    hutiV m (hutiV m (e0V m)) = zeroV m := by
  funext k
  rw [hutiV2_apply m hm (e0V m) k]
  have hk := k.isLt
  by_cases hle : k.val ≤ m - 2
  · rw [dite_eq_left hle]
    have hx : ¬ (k.val + 2 = 0) := by omega
    simp [e0V, zeroV]
  · rw [dite_eq_right hle]
    by_cases h1 : k.val = m - 1
    · rw [dite_eq_left h1]
      have hx : ¬ (m - 1 = 0) := by omega
      simp [e0V, zeroV, hx]
    · rw [dite_eq_right h1]
      by_cases h2 : k.val = m
      · rw [dite_eq_left h2]
        have hx : ¬ (m = 0) := by omega
        simp [e0V, zeroV, hx]
      · rw [dite_eq_right h2]
        have hx : ¬ (k.val - 2 = 0) := by omega
        simp [e0V, zeroV, hx]

/-- m ≥ 4：H⁴ ≠ H²（取 v = e2，H²(e2) = e0，H⁴(e2) = 0）。 -/
theorem huti4_ne_huti2 (m : Nat) (hm : 4 ≤ m) :
    ¬ (∀ v : Vec m, hutiV m (hutiV m (hutiV m (hutiV m v))) = hutiV m (hutiV m v)) := by
  intro h
  have hc := h (e2V m)
  rw [huti2_e2 m hm, huti2_e0 m (by omega)] at hc
  have h0 := congrFun hc ⟨0, by omega⟩
  simp [zeroV, e0V] at h0

/-- 幂等范围：H⁴ = H² 当且仅当 m ≤ 3。 -/
theorem huti4_iff (m : Nat) (hm : 1 ≤ m) :
    (∀ v : Vec m, hutiV m (hutiV m (hutiV m (hutiV m v))) = hutiV m (hutiV m v)) ↔ m ≤ 3 := by
  constructor
  · intro h
    by_cases hle : m ≤ 3
    · exact hle
    · exact absurd h (huti4_ne_huti2 m (by omega))
  · intro hle
    have hmc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hmc with rfl | rfl | rfl
    · intro v
      rw [huti2_one v]
      exact huti2_one v
    · intro v
      exact huti4_two v
    · intro v
      exact huti4_three v

/-- m = 2 的平方像：H²v = (v2, v1, v2, v1)，像由 y0 = y2、y1 = y3 刻画（4 个）。 -/
theorem huti2_two_iff (y : Vec 2) :
    (∃ v : Vec 2, hutiV 2 (hutiV 2 v) = y) ↔
      y ⟨0, by omega⟩ = y ⟨2, by omega⟩ ∧ y ⟨1, by omega⟩ = y ⟨3, by omega⟩ := by
  constructor
  · intro h
    rcases h with ⟨v, rfl⟩
    constructor <;> simp [hutiV]
  · intro h
    refine ⟨y, ?_⟩
    funext k
    have hk := k.isLt
    have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
    rcases hc with hk0 | hk1 | hk2 | hk3
    · have e : k = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
      have hc0 : hutiV 2 (hutiV 2 y) ⟨0, by omega⟩ = y ⟨0, by omega⟩ := by
        simp [hutiV]
        exact h.1.symm
      calc hutiV 2 (hutiV 2 y) k
          = hutiV 2 (hutiV 2 y) ⟨0, by omega⟩ := congrArg _ e
        _ = y ⟨0, by omega⟩ := hc0
        _ = y k := (congrArg y e).symm
    · have e : k = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
      have hc1 : hutiV 2 (hutiV 2 y) ⟨1, by omega⟩ = y ⟨1, by omega⟩ := by
        simp [hutiV]
      calc hutiV 2 (hutiV 2 y) k
          = hutiV 2 (hutiV 2 y) ⟨1, by omega⟩ := congrArg _ e
        _ = y ⟨1, by omega⟩ := hc1
        _ = y k := (congrArg y e).symm
    · have e : k = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
      have hc2 : hutiV 2 (hutiV 2 y) ⟨2, by omega⟩ = y ⟨2, by omega⟩ := by
        simp [hutiV]
      calc hutiV 2 (hutiV 2 y) k
          = hutiV 2 (hutiV 2 y) ⟨2, by omega⟩ := congrArg _ e
        _ = y ⟨2, by omega⟩ := hc2
        _ = y k := (congrArg y e).symm
    · have e : k = ⟨3, by omega⟩ := Fin.ext (by simp; omega)
      have hc3 : hutiV 2 (hutiV 2 y) ⟨3, by omega⟩ = y ⟨3, by omega⟩ := by
        simp [hutiV]
        exact h.2
      calc hutiV 2 (hutiV 2 y) k
          = hutiV 2 (hutiV 2 y) ⟨3, by omega⟩ := congrArg _ e
        _ = y ⟨3, by omega⟩ := hc3
        _ = y k := (congrArg y e).symm

/-- m = 1 的核平凡：H 是换位，只有零向量被送到零。 -/
theorem kernel_one (v : Vec 1) : hutiV 1 v = zeroV 1 ↔ v = zeroV 1 := by
  constructor
  · intro h
    funext k
    have hk := k.isLt
    have h0 : hutiV 1 v ⟨0, by omega⟩ = v ⟨1, by omega⟩ := by simp [hutiV]
    have h1 : hutiV 1 v ⟨1, by omega⟩ = v ⟨0, by omega⟩ := by simp [hutiV]
    have hz0 := congrFun h ⟨0, by omega⟩
    have hz1 := congrFun h ⟨1, by omega⟩
    rw [h0] at hz0
    rw [h1] at hz1
    have hc : k.val = 0 ∨ k.val = 1 := by omega
    rcases hc with hk0 | hk1
    · have e : k = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
      calc v k = v ⟨0, by omega⟩ := congrArg v e
        _ = false := hz1
        _ = zeroV 1 k := by simp [zeroV]
    · have e : k = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
      calc v k = v ⟨1, by omega⟩ := congrArg v e
        _ = false := hz0
        _ = zeroV 1 k := by simp [zeroV]
  · intro h
    rw [h]
    funext k
    have hk := k.isLt
    have hc : k.val = 0 ∨ k.val = 1 := by omega
    rcases hc with hk0 | hk1
    · have e : k = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
      have : hutiV 1 (zeroV 1) ⟨0, by omega⟩ = zeroV 1 ⟨1, by omega⟩ := by simp [hutiV]
      calc hutiV 1 (zeroV 1) k = hutiV 1 (zeroV 1) ⟨0, by omega⟩ := congrArg _ e
        _ = zeroV 1 ⟨1, by omega⟩ := this
        _ = zeroV 1 k := by simp [zeroV]
    · have e : k = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
      have : hutiV 1 (zeroV 1) ⟨1, by omega⟩ = zeroV 1 ⟨0, by omega⟩ := by simp [hutiV]
      calc hutiV 1 (zeroV 1) k = hutiV 1 (zeroV 1) ⟨1, by omega⟩ := congrArg _ e
        _ = zeroV 1 ⟨0, by omega⟩ := this
        _ = zeroV 1 k := by simp [zeroV]

/-! ## n = 6 特例：m = 3 落回 HuTi 模块 -/

/-- 广义 Nat 编码：把 2m 位向量按 H 作用写成自然数。 -/
def hutiG (m v : Nat) : Nat :=
  (v / 2 % 2^m) + (v / 2^(m-1) % 2^m) * 2^m

/-- m = 3 的广义编码与 HuTi.huti 在 0..63 上逐值一致。 -/
theorem hutiG_three_eq : (List.range 64).all (fun n => hutiG 3 n == huti n) = true := by
  decide

theorem hutiG_three (n : Nat) (hn : n < 64) : hutiG 3 n = huti n := by
  have h := (List.all_eq_true.mp hutiG_three_eq) n (List.mem_range.mpr hn)
  simpa using h

/-- m = 3 的像恰为 HuTi.huti16 的十六个互卦。 -/
theorem hutiG_three_image :
    ((List.range 64).map (hutiG 3)).eraseDups = huti16 := by
  decide

/-- m = 3 的平方像恰为乾坤既济未济四卦。 -/
theorem hutiG_three_image2 :
    ((List.range 64).map (fun n => hutiG 3 (hutiG 3 n))).eraseDups = [0, 21, 42, 63] := by
  decide

/-- m = 3 上 H⁴ = H²（与 HuTi.huti4_stable 同义）。 -/
theorem hutiG_three_idem :
    (List.range 64).all (fun n =>
      decide (hutiG 3 (hutiG 3 (hutiG 3 (hutiG 3 n))) = hutiG 3 (hutiG 3 n))) = true := by
  decide

/-- m = 1 的像：H 是换位，满射（像为全部 4 个向量）。 -/
theorem image_one (y : Vec 1) : ∃ v : Vec 1, hutiV 1 v = y :=
  ⟨hutiV 1 y, huti2_one y⟩

/-- n = 6 特例的汇总：核 4、像 16、平方像 4、H⁴ = H²。 -/
theorem six_summary :
    (∀ v : Vec 3, hutiV 3 v = zeroV 3 ↔ ∃ a b : Bool, v = kerV 3 a b) ∧
    (∀ g : Fin (2*3 - 2) → Bool, ∃ y : Vec 3,
      (∃ v : Vec 3, hutiV 3 v = y) ∧ (fun j => y (embCoord 3 j)) = g) ∧
    (∀ g : Fin (2*3 - 4) → Bool, ∃ y : Vec 3,
      (∃ v : Vec 3, hutiV 3 (hutiV 3 v) = y) ∧ (fun j => y (emb2Coord 3 j)) = g) ∧
    (∀ v : Vec 3, hutiV 3 (hutiV 3 (hutiV 3 (hutiV 3 v))) = hutiV 3 (hutiV 3 v)) := by
  refine ⟨(kernel_bij_bool 3 (by omega)).1, ?_, ?_, huti4_three⟩
  · exact (image_bij 3 (by omega)).1
  · exact (image2_bij 3 (by omega)).1

end HuTiParam

