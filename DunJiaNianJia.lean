import QiMenJu

/-!
# 遁甲演义 · 年家月家日家起例

《遁甲演义》卷一「年家奇门」：
「上元一宫起甲子，中元四宫起甲子，下元七宫起甲子。俱逆飞六仪，顺布三奇。」
「上元六十年，以阴遁一局加之。中元六十年，以阴遁四局加之。下元六十年，以阴遁七局加之。」

「月家奇门」：
「三元分局，甲己遇四孟，为上元，在一宫起甲子。甲己遇四仲，为中元，在七宫起甲子。
甲己遇四季，为下元，在四宫起甲子。俱逆布六仪，顺布三奇。每一元管五年。」

「日家奇门」：
「分阴阳二遁，按节推排，三日一局。顺行六甲，周而复始。」
「自坎宫起甲子，每三日一换顺，飞八方，不入中五。」

钉死命题：
1. 年家三元各六十年，局 [1,4,7]，俱阴遁；一百八十年一周。
2. 月家以甲己年支分三元：四孟→一宫、四仲→七宫、四季→四宫；
   十二支恰分三组各四支，局值只取 {1,4,7}；每元管五年。
3. 日家：宫序 [1,2,3,4,6,7,8,9]（不入中五），三日一移；六十日表与书逐日 60/60 全合。
4. 疑点：纯顺推第 61 日（i=60）当落乾六，而书云「甲子、乙丑、丙寅，又复自坎宫起」；
   即 60 日周期与 24 日（八宫×三日）周期不闭合，书以纪日归甲子另起。

纯 core Lean 4.36，零 sorry。依赖 QiMenJu 模块。
-/

/-! ### 年家 -/

/-- 年家三元局：上元一宫、中元四宫、下元七宫，俱阴遁。 -/
def nianJuSanYuan : List Nat := [1, 4, 7]

/-- 年家起例：甲子起第 i 年（0 起）之局，六十年一元。 -/
def nianJu (i : Nat) : Nat := nianJuSanYuan.getD ((i / 60) % 3) 0

/-- 年家三元各六十年：上元 1、中元 4、下元 7。 -/
theorem nian_sanYuan :
    nianJu 0 = 1 ∧ nianJu 59 = 1 ∧ nianJu 60 = 4 ∧ nianJu 119 = 4 ∧
    nianJu 120 = 7 ∧ nianJu 179 = 7 ∧ nianJu 180 = 1 := by
  decide

/-- 年家一百八十年一周。 -/
theorem nian_180_cycle :
    (List.range 180).all (fun i => nianJu (i + 180) == nianJu i) = true := by
  decide

/-- 年家六十年内局不变：一元之内同一局。 -/
theorem nian_within_yuan :
    (List.range 3).all (fun y =>
      (List.range 60).all (fun i =>
        nianJu (y * 60 + i) == nianJuSanYuan.getD y 0)) = true := by
  decide

/-! ### 月家 -/

/-- 月家三元：甲己遇四孟上元一宫、四仲中元七宫、四季下元四宫（按年支 0 子起）。 -/
def yueJu : List Nat := [7, 4, 1, 7, 4, 1, 7, 4, 1, 7, 4, 1]

/-- 月家三元局值只取 {1,4,7}。 -/
theorem yueJu_vals :
    yueJu.all (fun j => j == 1 || j == 4 || j == 7) = true := by
  decide

/-- 四孟（寅2 巳5 申8 亥11）皆一宫。 -/
theorem yueJu_siMeng :
    [2, 5, 8, 11].all (fun z => yueJu.getD z 0 == 1) = true := by
  decide

/-- 四仲（子0 卯3 午6 酉9）皆七宫。 -/
theorem yueJu_siZhong :
    [0, 3, 6, 9].all (fun z => yueJu.getD z 0 == 7) = true := by
  decide

/-- 四季（辰4 未7 戌10 丑1）皆四宫。 -/
theorem yueJu_siJi :
    [4, 7, 10, 1].all (fun z => yueJu.getD z 0 == 4) = true := by
  decide

/-- 十二支恰分三组：每组四支。 -/
theorem yueJu_partition :
    (List.range 12).all (fun z =>
      ((List.range 3).filter (fun y =>
        yueJu.getD z 0 == [1, 7, 4].getD y 0)).length == 1) = true := by
  decide

/-- 每一元管五年。 -/
def yueYuanYears : Nat := 5

/-- 月家三元共十五年一轮。 -/
theorem yue_sanYuan_years :
    yueYuanYears * 3 = 15 := by
  decide

/-! ### 日家 -/

/-- 日家宫序：坎1 坤2 震3 巽4 乾6 兑7 艮8 离9（不入中五）。 -/
def riJiaSeq : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

/-- 日家起例：甲子起第 i 日（0 起），三日一移。 -/
def riJia (i : Nat) : Nat := riJiaSeq.getD ((i / 3) % 8) 0

/-- 书列六十日表：二十组，每组三日同宫。 -/
def riJiaBook60 : List Nat :=
  [1, 2, 3, 4, 6, 7, 8, 9, 1, 2, 3, 4, 6, 7, 8, 9, 1, 2, 3, 4].flatMap (fun g => [g, g, g])

/-- 六十日表逐日全合（60/60）。 -/
theorem riJia_60_match :
    (List.range 60).all (fun i => riJia i == riJiaBook60.getD i 0) = true := by
  decide

/-- 六十日表首尾：甲子乙丑丙寅在坎一，辛酉壬戌癸亥在巽四。 -/
theorem riJia_60_ends :
    riJia 0 = 1 ∧ riJia 2 = 1 ∧ riJia 57 = 4 ∧ riJia 59 = 4 := by
  decide

/-- 疑点：纯顺推第 61 日（i=60）当落乾六，而书云甲子又复自坎宫起。 -/
theorem riJia_61_breaks :
    riJia 60 = 6 ∧ riJia 0 = 1 := by
  decide
