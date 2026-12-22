import KingWen

/-!
# 策数模块：二篇之策 11520

系辞上：「乾之策二百一十有六，坤之策百四十有四，凡三百六十，当期之日。
二篇之策，万有一千五百二十，当万物之数也。」

钉死命题：
1. 乾之策 216、坤之策 144、凡 360（纯计算）。
2. 卦序完备性推论：任何覆盖全部 64 卦（与 range 64 置换等价）的序列，
   阳爻总数必为 192，总策必为 11520——文本断言在文王卦序下严格成立。
3. kingWen 本身的直接计算交叉验证。

纯 core Lean 4.36，零 sorry。依赖 KingWen 模块。
-/

set_option maxRecDepth 50000

/-- 六位中的阳爻数（bit0..bit5，自下而上，阳=1） -/
def yangCount (n : Nat) : Nat :=
  (List.range 6).filter (fun b => (n >>> b) % 2 == 1) |>.length

/-- 一爻策数：阳爻三十六策，阴爻二十四策 -/
def ceShu (n : Nat) : Nat := 36 * yangCount n + 24 * (6 - yangCount n)

/-- 卦序列的总阳爻数 -/
def totalYang (l : List Nat) : Nat := (l.map yangCount).sum

/-- 卦序列的总策数 -/
def totalCe (l : List Nat) : Nat := (l.map ceShu).sum

/-! ## 基本界与恒等式 -/

theorem yangCount_le (n : Nat) : yangCount n ≤ 6 := by
  unfold yangCount
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; omega)

/-- 策数的线性形式：ceShu n = 144 + 12·阳爻数 -/
theorem ceShu_eq (n : Nat) : ceShu n = 144 + 12 * yangCount n := by
  have h := yangCount_le n
  unfold ceShu
  omega

/-! ## 求和引理（纯 core） -/

theorem map_ext (f g : Nat → Nat) (h : ∀ x, f x = g x) :
    ∀ l : List Nat, l.map f = l.map g
  | [] => rfl
  | a :: t => by rw [List.map_cons, List.map_cons, h a, map_ext f g h t]

theorem sum_map_add (f g : Nat → Nat) : ∀ l : List Nat,
    (l.map (fun n => f n + g n)).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, List.sum_cons]
      rw [sum_map_add f g t]
      omega

theorem sum_map_const (k : Nat) : ∀ l : List Nat,
    (l.map (fun _ => k)).sum = k * l.length
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, List.sum_cons]
      rw [sum_map_const k t, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem sum_map_mul_const (k : Nat) (f : Nat → Nat) : ∀ l : List Nat,
    (l.map (fun n => k * f n)).sum = k * (l.map f).sum
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, List.sum_cons]
      rw [sum_map_mul_const k f t, ← Nat.mul_add]

/-- 求和的置换不变性 -/
theorem sum_map_perm (f : Nat → Nat) : ∀ {l₁ l₂ : List Nat},
    l₁.Perm l₂ → (l₁.map f).sum = (l₂.map f).sum := by
  intro l₁ l₂ h
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; rw [ih]
  | swap a b t => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-! ## 覆盖性推论 -/

/-- range 64 的总阳爻：每个爻位恰有 32 卦为阳，6 × 32 = 192。 -/
theorem range_yang : totalYang (List.range 64) = 192 := by decide

/-- 一般定理：任何覆盖全部 64 卦的序列，总阳爻必为 192。 -/
theorem full_coverage_yang {l : List Nat} (h : l.Perm (List.range 64)) :
    totalYang l = 192 := by
  unfold totalYang
  rw [sum_map_perm yangCount h]
  exact range_yang

/-- 总策的线性分解 -/
theorem totalCe_eq (l : List Nat) : totalCe l = 144 * l.length + 12 * totalYang l := by
  unfold totalCe totalYang
  rw [map_ext ceShu (fun n => 144 + 12 * yangCount n) (fun x => ceShu_eq x) l,
      sum_map_add (fun _ => 144) (fun n => 12 * yangCount n) l,
      sum_map_const 144 l,
      sum_map_mul_const 12 yangCount l]

/-- 一般定理：任何覆盖全部 64 卦的序列，总策必为 11520。 -/
theorem full_coverage_11520 {l : List Nat} (h : l.Perm (List.range 64)) :
    totalCe l = 11520 := by
  rw [totalCe_eq l, full_coverage_yang h, h.length_eq, List.length_range]

/-! ## 文王卦序的具体实例 -/

/-- kingWen 覆盖全部 64 卦（与 range 64 置换等价）。 -/
theorem kingWen_perm_range : kingWen.Perm (List.range 64) := by decide

/-- 推论：文王卦序总阳爻 192。 -/
theorem kingWen_yang_192 : totalYang kingWen = 192 :=
  full_coverage_yang kingWen_perm_range

/-- 推论：二篇之策 11520（经一般定理）。 -/
theorem kingWen_11520 : totalCe kingWen = 11520 :=
  full_coverage_11520 kingWen_perm_range

/-- 交叉验证：直接计算同样得到 11520。 -/
theorem kingWen_11520_direct : totalCe kingWen = 11520 := by decide

/-! ## 乾之策、坤之策、凡三百六十 -/

/-- 乾之策二百一十有六（六爻皆阳，36 × 6）。 -/
theorem qian_ce : ceShu 63 = 216 := rfl

/-- 坤之策百四十有四（六爻皆阴，24 × 6）。 -/
theorem kun_ce : ceShu 0 = 144 := rfl

/-- 凡三百六十，当期之日。 -/
theorem qian_kun_360 : ceShu 63 + ceShu 0 = 360 := rfl

/-- 阴爻总数亦为 192（384 爻 = 192 阳 + 192 阴）。 -/
theorem kingWen_yin_192 : 6 * kingWen.length - totalYang kingWen = 192 := by
  rw [kingWen_full, kingWen_yang_192]
