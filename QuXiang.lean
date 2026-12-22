import GuoGua

/-!
# 取象表模块：八卦之象

三爻成卦：下起三位，阳=1 阴=0。八卦即 0..7，各居其一：
乾7 坤0 震1 坎2 兑3 艮4 离5 巽6。

钉死命题：
1. 八卦完备：八个三爻卦恰为 0..7，无重复。
2. 卦形口诀逐条核对：乾三连、坤六断、震仰盂、艮覆碗、
   离中虚、坎中满、兑上缺、巽下断。
3. 父母六子：一阳之卦为男（震1坎2艮4），一阴之卦为女（兑3离5巽6），
   长中少以独爻之位定。
4. 说卦取象与家人二表：八卦各居其一，无重复无遗漏。
5. 六十四卦 = 上卦×8 + 下卦，分解存在且唯一。
6. 综在卦上：上下互换，各卦自综；自综当且仅当上卦即下卦之综。
7. 错在卦上：上下各错。

纯 core Lean 4.36，零 sorry。依赖 KingWen 模块。
-/

/-- 三爻卦三位：下起。 -/
def tri0 (t : Nat) : Nat := t % 2
def tri1 (t : Nat) : Nat := t / 2 % 2
def tri2 (t : Nat) : Nat := t / 4 % 2

/-- 三爻自综：三位反转。 -/
def revTri (t : Nat) : Nat := (t / 4 % 2) + (t / 2 % 2) * 2 + (t % 2) * 4

/-- 三爻自错：三位全反。 -/
def flipTri (t : Nat) : Nat := 7 - t

/-- 八卦：乾坤震坎兑艮离巽。 -/
def bagua : List Nat := [7, 0, 1, 2, 3, 4, 5, 6]

/-- 八卦完备：恰为 0..7，无重复。 -/
theorem bagua_full :
    bagua.length = 8 ∧ (bagua.all fun t => t < 8) ∧ bagua.eraseDups.length = 8 := by
  decide

/-- 乾三连：三爻皆阳。 -/
theorem qian_solid : tri0 7 = 1 ∧ tri1 7 = 1 ∧ tri2 7 = 1 := by decide

/-- 坤六断：三爻皆阴。 -/
theorem kun_broken : tri0 0 = 0 ∧ tri1 0 = 0 ∧ tri2 0 = 0 := by decide

/-- 震仰盂：阳独居初。 -/
theorem zhen_bowl : tri0 1 = 1 ∧ tri1 1 = 0 ∧ tri2 1 = 0 := by decide

/-- 艮覆碗：阳独居上。 -/
theorem gen_covered : tri0 4 = 0 ∧ tri1 4 = 0 ∧ tri2 4 = 1 := by decide

/-- 离中虚：中爻独阴。 -/
theorem li_hollow : tri0 5 = 1 ∧ tri1 5 = 0 ∧ tri2 5 = 1 := by decide

/-- 坎中满：中爻独阳。 -/
theorem kan_full : tri0 2 = 0 ∧ tri1 2 = 1 ∧ tri2 2 = 0 := by decide

/-- 兑上缺：上爻独阴。 -/
theorem dui_open : tri0 3 = 1 ∧ tri1 3 = 1 ∧ tri2 3 = 0 := by decide

/-- 巽下断：初爻独阴。 -/
theorem xun_cut : tri0 6 = 0 ∧ tri1 6 = 1 ∧ tri2 6 = 1 := by decide

/-- 一阳之卦为男：震1坎2艮4。 -/
theorem sons_yang :
    (List.range 8).filter (fun t => (tri0 t + tri1 t + tri2 t) == 1) = [1, 2, 4] := by
  decide

/-- 一阴之卦为女：兑3离5巽6。 -/
theorem daughters_yin :
    (List.range 8).filter (fun t => (tri0 t + tri1 t + tri2 t) == 2) = [3, 5, 6] := by
  decide

/-- 长中少以独爻之位定：男卦独阳居初中上，女卦独阴居初中上。 -/
theorem positions :
    (tri0 1 = 1 ∧ tri1 1 = 0 ∧ tri2 1 = 0) ∧
    (tri0 2 = 0 ∧ tri1 2 = 1 ∧ tri2 2 = 0) ∧
    (tri0 4 = 0 ∧ tri1 4 = 0 ∧ tri2 4 = 1) ∧
    (tri0 6 = 0 ∧ tri1 6 = 1 ∧ tri2 6 = 1) ∧
    (tri0 5 = 1 ∧ tri1 5 = 0 ∧ tri2 5 = 1) ∧
    (tri0 3 = 1 ∧ tri1 3 = 1 ∧ tri2 3 = 0) := by
  decide

/-- 说卦取象：乾天坤地震雷巽风坎水离火艮山兑泽。 -/
def xiang : List (Nat × String) :=
  [(7, "天"), (0, "地"), (1, "雷"), (6, "风"), (2, "水"), (5, "火"), (4, "山"), (3, "泽")]

/-- 说卦家人：乾父坤母，震长男坎中男艮少男，巽长女离中女兑少女。 -/
def jia : List (Nat × String) :=
  [(7, "父"), (0, "母"), (1, "长男"), (2, "中男"), (4, "少男"),
   (6, "长女"), (5, "中女"), (3, "少女")]

/-- 二表八卦各居其一，无重复无遗漏。 -/
theorem tables_full :
    xiang.length = 8 ∧ (xiang.map Prod.fst).eraseDups.length = 8 ∧
    jia.length = 8 ∧ (jia.map Prod.fst).eraseDups.length = 8 := by
  decide

/-- 六十四卦 = 上卦×8 + 下卦：分解存在。 -/
theorem hex_exists (n : Nat) (h : n < 64) : n / 8 < 8 ∧ n % 8 < 8 := by
  omega

/-- 分解唯一：上八下八，各归其位。 -/
theorem hex_unique (a b a' b' : Nat) (_ha : a < 8) (hb : b < 8) (_ha' : a' < 8) (hb' : b' < 8)
    (he : a * 8 + b = a' * 8 + b') : a = a' ∧ b = b' := by
  omega

/-- 综在卦上：上下互换，各卦自综。 -/
theorem rev6_tri :
    (List.range 64).all (fun n =>
      decide (rev6 n = revTri (n % 8) * 8 + revTri (n / 8))) = true := by
  decide

/-- 自综当且仅当上卦即下卦之综。 -/
theorem self_rev_iff :
    (List.range 64).all (fun n =>
      decide ((rev6 n = n) ↔ (n / 8 = revTri (n % 8)))) = true := by
  decide

/-- 错在卦上：上下各错。 -/
theorem flip6_tri :
    (List.range 64).all (fun n =>
      decide (flip6 n = flipTri (n / 8) * 8 + flipTri (n % 8))) = true := by
  decide
