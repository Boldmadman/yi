/-!
# 洛书模块：三阶幻方唯一性

洛书九宫：戴九履一，左三右七，二四为肩，六八为足。
三阶幻方：1..9 排成三三方阵，任一行、列、对角线之和皆为 15。

钉死命题：
1. 洛书本身是幻方（八线幻和 15）。
2. 中心必为 5：四条过心线之和 60 = 全盘 45 + 3×中心，纯算术，不靠枚举。
3. 唯一性：1..9 的任何排列，只要八线皆为 15，必是洛书的 8 个旋转/翻转之一。
   证法：八线方程把其余六位由首行两角 (a, c) 纯算术决定——
   b = 15−a−c，i = 10−a，g = 10−c，d = 15−a−g，f = 10−d，h = 10−b——
   对 (a, c) 的 9×9 = 81 种取值逐支定案：不合法的由取值范围与两两不同判死，
   合法的恰是洛书的 8 个变体。

纯 core Lean 4.36，零 sorry。独立模块，不依赖 KingWen。
-/

/-- 八线判定（下标取值；不足九元的位记 0，必不幻） -/
def isMagicB (l : List Nat) : Bool :=
  l[0]! + l[1]! + l[2]! == 15 && l[3]! + l[4]! + l[5]! == 15 && l[6]! + l[7]! + l[8]! == 15 &&
    l[0]! + l[3]! + l[6]! == 15 && l[1]! + l[4]! + l[7]! == 15 && l[2]! + l[5]! + l[8]! == 15 &&
    l[0]! + l[4]! + l[8]! == 15 && l[2]! + l[4]! + l[6]! == 15

/-- 九元列表的分解 -/
theorem nine_destruct : ∀ (l : List Nat), l.length = 9 →
    ∃ a b c d e f g h i, l = [a, b, c, d, e, f, g, h, i] := by
  intro l hlen
  cases l with
  | nil => simp at hlen
  | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons b l =>
          cases l with
          | nil => simp at hlen
          | cons c l =>
              cases l with
              | nil => simp at hlen
              | cons d l =>
                  cases l with
                  | nil => simp at hlen
                  | cons e l =>
                      cases l with
                      | nil => simp at hlen
                      | cons f l =>
                          cases l with
                          | nil => simp at hlen
                          | cons g l =>
                              cases l with
                              | nil => simp at hlen
                              | cons h l =>
                                  cases l with
                                  | nil => simp at hlen
                                  | cons i l =>
                                      cases l with
                                      | nil => exact ⟨a, b, c, d, e, f, g, h, i, rfl⟩
                                      | cons j l => simp at hlen

/-- 中心必为 5：四条过心线之和 60 = 全盘 45 + 3×中心，纯算术 -/
theorem center_five (l : List Nat) (hlen : l.length = 9) (hm : isMagicB l = true) :
    l[4]! = 5 := by
  obtain ⟨a, b, c, d, e, f, g, h, i, hl⟩ := nine_destruct l hlen
  subst hl
  simp [isMagicB] at hm ⊢
  omega

theorem nodup_cons_neq {x : Nat} {l : List Nat} (hnd : (x :: l).Nodup) (y : Nat) (hy : y ∈ l) :
    x ≠ y := by
  intro he
  exact (List.nodup_cons.mp hnd).1 (he ▸ hy)

/-- 九元无重复列表的两两不同 -/
theorem nine_distinct {a b c d e f g h i : Nat} (hnd : [a, b, c, d, e, f, g, h, i].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g ∧ a ≠ h ∧ a ≠ i ∧
    b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g ∧ b ≠ h ∧ b ≠ i ∧
    c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ c ≠ g ∧ c ≠ h ∧ c ≠ i ∧
    d ≠ e ∧ d ≠ f ∧ d ≠ g ∧ d ≠ h ∧ d ≠ i ∧
    e ≠ f ∧ e ≠ g ∧ e ≠ h ∧ e ≠ i ∧
    f ≠ g ∧ f ≠ h ∧ f ≠ i ∧
    g ≠ h ∧ g ≠ i ∧ h ≠ i := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  have h4n := List.nodup_cons.mp h3.2
  have h5 := List.nodup_cons.mp h4n.2
  have h6 := List.nodup_cons.mp h5.2
  have h7 := List.nodup_cons.mp h6.2
  have h8 := List.nodup_cons.mp h7.2
  have n1 := nodup_cons_neq hnd
  have n2 := nodup_cons_neq h1.2
  have n3 := nodup_cons_neq h2.2
  have n4 := nodup_cons_neq h3.2
  have n5 := nodup_cons_neq h4n.2
  have n6 := nodup_cons_neq h5.2
  have n7 := nodup_cons_neq h6.2
  have n8 := nodup_cons_neq h7.2
  refine ⟨n1 b (by simp), n1 c (by simp), n1 d (by simp), n1 e (by simp), n1 f (by simp),
    n1 g (by simp), n1 h (by simp), n1 i (by simp),
    n2 c (by simp), n2 d (by simp), n2 e (by simp), n2 f (by simp), n2 g (by simp), n2 h (by simp),
    n2 i (by simp),
    n3 d (by simp), n3 e (by simp), n3 f (by simp), n3 g (by simp), n3 h (by simp), n3 i (by simp),
    n4 e (by simp), n4 f (by simp), n4 g (by simp), n4 h (by simp), n4 i (by simp),
    n5 f (by simp), n5 g (by simp), n5 h (by simp), n5 i (by simp),
    n6 g (by simp), n6 h (by simp), n6 i (by simp),
    n7 h (by simp), n7 i (by simp),
    n8 i (by simp)⟩

/-- 成员界：落在 1..9 里 -/
theorem mem_iota9_bounds (v : Nat) (h : v ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9]) : 1 ≤ v ∧ v ≤ 9 := by
  have h9 : [1, 2, 3, 4, 5, 6, 7, 8, 9] = List.range' 1 9 := rfl
  rw [h9, List.mem_range'] at h
  omega

/-- 成员分案：1..9 逐个取值 -/
theorem mem_iota9_cases (v : Nat) (h : v ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9]) :
    v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by
  have h9 : [1, 2, 3, 4, 5, 6, 7, 8, 9] = List.range' 1 9 := rfl
  rw [h9, List.mem_range'] at h
  omega

/-- 洛书 -/
def luoshu : List Nat := [4, 9, 2, 3, 5, 7, 8, 1, 6]

/-- 洛书的 8 个旋转/翻转变体 -/
def variants : List (List Nat) :=
  [[4, 9, 2, 3, 5, 7, 8, 1, 6], [8, 3, 4, 1, 5, 9, 6, 7, 2],
   [6, 1, 8, 7, 5, 3, 2, 9, 4], [2, 7, 6, 9, 5, 1, 4, 3, 8],
   [2, 9, 4, 7, 5, 3, 6, 1, 8], [4, 3, 8, 9, 5, 1, 2, 7, 6],
   [8, 1, 6, 3, 5, 7, 4, 9, 2], [6, 7, 2, 1, 5, 9, 8, 3, 4]]

/-- 洛书是幻方 -/
theorem luoshu_magic : isMagicB luoshu = true := by decide

/-- 八个变体个个是幻方 -/
theorem variants_magic : (variants.all fun v => isMagicB v) = true := by decide

/-- 唯一性主定理：任何幻方必是洛书的 8 个变体之一 -/
theorem luoshu_uniqueness : ∀ l : List Nat,
    l.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9] → isMagicB l = true → l ∈ variants := by
  intro l hp hm
  obtain ⟨a, b, c, d, e, f, g, h, i, hl⟩ := nine_destruct l (by rw [hp.length_eq]; rfl)
  subst hl
  simp [isMagicB] at hm
  have h4 : e = 5 := by omega
  subst h4
  have m0 : a ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp List.mem_cons_self
  have m1 : b ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp (by simp)
  have m2 : c ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp (by simp)
  have m3 : d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp (by simp)
  have m5 : f ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp (by simp)
  have m6 : g ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp (by simp)
  have m7 : h ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp (by simp)
  have m8 : i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := (List.Perm.mem_iff hp).mp (by simp)
  have ba := mem_iota9_bounds a m0
  have bb := mem_iota9_bounds b m1
  have bc := mem_iota9_bounds c m2
  have bd := mem_iota9_bounds d m3
  have bf := mem_iota9_bounds f m5
  have bg := mem_iota9_bounds g m6
  have bh := mem_iota9_bounds h m7
  have bi := mem_iota9_bounds i m8
  have hnd : [a, b, c, d, 5, f, g, h, i].Nodup := (List.Perm.nodup_iff hp).mpr (by decide)
  have hdist := nine_distinct hnd
  rcases mem_iota9_cases a m0 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
  rcases mem_iota9_cases c m2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
  first
    | exfalso; omega
    | (have hb : b = 15 - a - c := by omega
       have hi : i = 10 - a := by omega
       have hg : g = 10 - c := by omega
       have hd : d = 15 - a - g := by omega
       have hf : f = 10 - d := by omega
       have hh : h = 10 - b := by omega
       subst hb
       subst hi
       subst hg
       subst hd
       subst hf
       subst hh
       subst h0
       subst h2
       decide)
