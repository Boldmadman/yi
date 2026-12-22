import QiMenDi

/-!
# 奇门击刑与从化模块

《奇门枢要》破刑篇、期应篇。

钉死命题：
1. 刑关系：无礼（子卯互刑）、恃势（寅巳申循环）、无恩（丑戌未循环）、自刑四支（午酉辰亥）。
2. 击刑非死表：旬首支所刑之支恰在一宫，其宫即击刑宫——
   甲子震三、甲戌坤二、甲申艮八、甲午离九、甲辰巽四、甲寅巽四，皆由刑关系推出。
3. 从化：四立之宫当令则化（立春艮木、立夏巽火、立秋坤金、立冬乾水），
   非当令本为（艮坤土、乾金、巽木）；化必有变，四正宫不与焉。
4. 五行定数：金四九、木三八、水一六、火二七、五十土（河图数）。

纯 core Lean 4.36，零 sorry。依赖 QiMenDi 模块。
-/

/-- 九宫之地支：坎一子，坤二未申，震三卯，巽四辰巳，中五无，乾六戌亥，兑七酉，艮八丑寅，离九午。 -/
def gongZhi : List (List Nat) :=
  [[0], [7, 8], [3], [4, 5], [], [10, 11], [9], [1, 2], [6]]

def gongZhiAt (g : Nat) : List Nat := gongZhi.getD (g - 1) []

/-- 刑关系：a 刑 b。无礼子卯，恃势寅巳申，无恩丑戌未，自刑午酉辰亥。
    刑取无序对：寅巳申三支两两互刑，丑戌未同。 -/
def xing (a b : Nat) : Bool :=
  (min a b == 0 && max a b == 3) || (min a b == 2 && max a b == 5) ||
  (min a b == 5 && max a b == 8) || (min a b == 2 && max a b == 8) ||
  (min a b == 1 && max a b == 10) || (min a b == 7 && max a b == 10) ||
  (min a b == 1 && max a b == 7) ||
  (a == b && (a == 6 || a == 9 || a == 4 || a == 11))

/-- 刑是对合：a 刑 b 则 b 刑 a。 -/
theorem xing_invol :
    (List.range 12).all (fun a => (List.range 12).all (fun b =>
      !xing a b || xing b a)) = true := by
  decide

/-- 方向刑：击刑所用。子刑卯；寅刑巳、巳刑申、申刑寅；丑刑戌、戌刑未、未刑丑；自刑午酉辰亥。 -/
def xingDir (a b : Nat) : Bool :=
  (a == 0 && b == 3) ||
  (a == 2 && b == 5) || (a == 5 && b == 8) || (a == 8 && b == 2) ||
  (a == 1 && b == 10) || (a == 10 && b == 7) || (a == 7 && b == 1) ||
  (a == 6 && b == 6) || (a == 9 && b == 9) || (a == 4 && b == 4) || (a == 11 && b == 11)

/-- 方向刑不出于刑：a 方向刑 b 则 a 刑 b。 -/
theorem xingDir_le_xing :
    (List.range 12).all (fun a => (List.range 12).all (fun b =>
      !xingDir a b || xing a b)) = true := by
  decide

/-- 六甲旬首支：甲子0、甲戌10、甲申8、甲午6、甲辰4、甲寅2。 -/
def xunZhi (f : Nat) : Nat := [0, 10, 8, 6, 4, 2].getD f 0

/-- 击刑宫：甲子震三、甲戌坤二、甲申艮八、甲午离九、甲辰巽四、甲寅巽四。 -/
def jiXingGong (f : Nat) : Nat := [3, 2, 8, 9, 4, 4].getD f 0

/-- 击刑由刑推出：旬首支方向刑所及之支恰在击刑宫，他宫皆无。 -/
theorem jixing_from_xing :
    (List.range 6).all (fun f =>
      (gongZhiAt (jiXingGong f)).any (fun z => xingDir (xunZhi f) z) &&
        (List.range 9).all (fun g =>
          g + 1 == jiXingGong f ||
            !((gongZhiAt (g + 1)).any (fun z => xingDir (xunZhi f) z)))) = true := by
  decide

/-- 五行：金0 木1 水2 火3 土4。四维宫本为：坤二土、乾六金、艮八土、巽四木。 -/
def benWei (g : Nat) : Nat :=
  if g = 2 then 4 else if g = 6 then 0 else if g = 8 then 4 else if g = 4 then 1 else 9

/-- 从化：立春艮木、立夏巽火、立秋坤金、立冬乾水；非当令本为。 -/
def congHua (g jie : Nat) : Nat :=
  if g = 8 then if jie < 3 then 1 else benWei g
  else if g = 4 then if 6 ≤ jie ∧ jie < 9 then 3 else benWei g
  else if g = 2 then if 12 ≤ jie ∧ jie < 15 then 0 else benWei g
  else if g = 6 then if 18 ≤ jie ∧ jie < 21 then 2 else benWei g
  else 9

/-- 化必有变：四立之宫当令从化，所得五行皆异于本为。 -/
theorem hua_bi_you_bian :
    (congHua 8 0 = 1 ∧ benWei 8 = 4) ∧ (congHua 4 6 = 3 ∧ benWei 4 = 1) ∧
    (congHua 2 12 = 0 ∧ benWei 2 = 4) ∧ (congHua 6 18 = 2 ∧ benWei 6 = 0) := by
  decide

/-- 从化只认四立三气：令外之期，四维宫皆本为。 -/
theorem hua_dang_ling :
    (List.range 24).all (fun j =>
      !((Nat.ble 3 j && Nat.ble j 5) || (Nat.ble 9 j && Nat.ble j 11) ||
        (Nat.ble 15 j && Nat.ble j 17) || (Nat.ble 21 j && Nat.ble j 23)) ||
        ((congHua 8 j == 4) && (congHua 4 j == 1) && (congHua 2 j == 4) &&
          (congHua 6 j == 0))) = true := by
  decide

/-- 四正宫不与从化：坎离震兑中五，永无化称。 -/
theorem si_zheng_no_hua :
    (List.range 24).all (fun j =>
      (congHua 1 j == 9) && (congHua 9 j == 9) && (congHua 3 j == 9) &&
        (congHua 7 j == 9) && (congHua 5 j == 9)) = true := by
  decide

/-- 五行定数（河图）：金四九、木三八、水一六、火二七、土五十。 -/
def wuXingShu : List (Nat × Nat × Nat) :=
  [(0, 4, 9), (1, 3, 8), (2, 1, 6), (3, 2, 7), (4, 5, 10)]

/-- 生数成数之差皆五。 -/
theorem sheng_cheng_cha :
    (wuXingShu.all fun t => decide (t.2.2 = t.2.1 + 5)) = true := by
  decide
