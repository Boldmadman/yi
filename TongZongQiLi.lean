import DunJiaSuanLi

/-!
# 奇门遁甲统宗 · 符使起例、值符加时干、值使加时支与八神

《奇门遁甲统宗》卷二：
「以旬首取符使法：……假如阳遁一局甲子在坎宫，天蓬为本旬值符，休门为本旬值使。
  至癸酉十时又换符使甲戌在坤宫，天芮为本旬值符，死门为本旬值使……甲申在震宫，
  天冲……伤门……甲午在巽宫，天辅为符，杜门为使。甲辰在中宫，寄于坤二，天禽为符，
  死门为使；甲寅在乾，天心为符，开门为使。」
「值符加时干法：……阳遁一局……若用乙丑时，则地盘乙在九宫，即以天盘加九宫。
  丙寅时则地盘丙在八宫……丁卯时则地盘丁在七宫。」
「值使加时支：……阳遁一局，甲子时子在一宫……丑时则休门加于二宫，寅时则加三宫，
  卯时则加四宫……阴遁须用逆布，如九局甲子时子在九宫，景门即在九宫；丑时在八宫，
  寅时在七宫。」
「八神：一值符、二腾蛇、三太阴、四六合、五勾陈、六朱雀、七九地、八九天，此谓阳遁也。
  阴遁则一值符、二九天、三九地、四朱雀、五勾陈、六六合、七太阴、八腾蛇
  （朱雀下有玄武，勾陈下又白虎）。」
卷十「八将会门」例：「假如阳二局乙庚日戊寅时，甲戌值符加二宫，伤门值使加七宫，
  上临腾蛇，是腾蛇会伤门。」

钉死命题：
1. 阳一局六旬符使表与《遁甲演义》逐项相同（蓬休、芮死、冲伤、辅杜、禽死、心开）。
2. 值符加时干：阳一局乙丑、丙寅、丁卯三时，值符落九、八、七宫。
3. 值使加时支：阳一局丑、寅、卯三时落二、三、四宫；阴九局甲子、丑、寅落九、八、七宫。
4. 统宗八神阳遁序之尾恰为阴遁序之尾之倒序（值符不动）；与演义八神名异者唯
   第五、第六位（勾陈、朱雀 代 白虎、玄武）。
5. 八神行转盘环：阳二局戊寅时值符在二宫，腾蛇在七宫（环上一步）；若走九宫飞则为三宫，不合。
6. 八将会门例全盘合：值符宫三、时干戊泊二宫、值使伤门加七宫、腾蛇临七宫 → 腾蛇会伤门。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 阳一局六旬符使（统宗原文）：(星名, 门名)。 -/
def tzYang1LiuXun : List (String × String) :=
  [("蓬","休"), ("芮","死"), ("冲","伤"), ("辅","杜"), ("禽","死"), ("心","开")]

/-- 阳一局六旬符使与《遁甲演义》同。 -/
theorem tz_yang1_eq :
    ((List.range 6).map (fun f => (zfXingYang 1 f, zfMenYang 1 f))) = tzYang1LiuXun := by
  decide

/-- 值符加时干：阳一局乙丑、丙寅、丁卯三时，地盘乙丙丁所临即值符落宫。 -/
theorem tz_zhiFu_jiaShiGan :
    gongOfGanYang 1 1 = 9 ∧ gongOfGanYang 1 2 = 8 ∧ gongOfGanYang 1 3 = 7 := by
  decide

/-- 值使加时支（阳一局）：丑加二、寅加三、卯加四。 -/
theorem tz_zhiShi_yang1 :
    zhiShiGongYang 1 0 1 = 2 ∧ zhiShiGongYang 1 0 2 = 3 ∧ zhiShiGongYang 1 0 3 = 4 := by
  decide

/-- 值使加时支（阴九局逆布）：甲子九、丑八、寅七。 -/
theorem tz_zhiShi_yin9 :
    zhiShiGongYin 9 0 0 = 9 ∧ zhiShiGongYin 9 0 1 = 8 ∧ zhiShiGongYin 9 0 2 = 7 := by
  decide

/-- 统宗阳遁八神序：值符 腾蛇 太阴 六合 勾陈 朱雀 九地 九天。 -/
def tzShenYang : List String :=
  ["值符", "腾蛇", "太阴", "六合", "勾陈", "朱雀", "九地", "九天"]

/-- 统宗阴遁八神序：值符 九天 九地 朱雀 勾陈 六合 太阴 腾蛇。 -/
def tzShenYin : List String :=
  ["值符", "九天", "九地", "朱雀", "勾陈", "六合", "太阴", "腾蛇"]

/-- 阴遁序 = 值符不动 + 阳遁其余七神倒序。 -/
theorem tz_shen_yin_rev :
    tzShenYin = tzShenYang.headD "" :: tzShenYang.tail.reverse := by
  decide

/-- 统宗八神序与演义八神序：相异三处——二位「腾/螣」异体，五位勾陈代白虎，六位朱雀代玄武。 -/
theorem tz_shen_vs_yanYi :
    (List.range 8).filter (fun i => decide (tzShenYang.getD i "" ≠ baShen.getD i "")) = [1, 4, 5] ∧
    tzShenYang.getD 1 "" = "腾蛇" ∧ baShen.getD 1 "" = "螣蛇" ∧
    tzShenYang.getD 4 "" = "勾陈" ∧ baShen.getD 4 "" = "白虎" ∧
    tzShenYang.getD 5 "" = "朱雀" ∧ baShen.getD 5 "" = "玄武" := by
  decide

/-- 阳二局甲戌旬值符宫三（天冲）、时干戊泊二宫。 -/
theorem tz_yang2_fuShi :
    zfGongYang 2 1 = 3 ∧ zfXingYang 2 1 = "冲" ∧ zfMenYang 2 1 = "伤" ∧
    gongOfGanYang 2 4 = 2 := by
  decide

/-- 阳二局戊寅时：值使伤门加七宫（甲戌旬第五时，九宫飞四步）。 -/
theorem tz_yang2_zhiShi :
    zhiShiGongYang 2 1 4 = 7 := by
  decide

/-- 八神行转盘环：值符在二宫，腾蛇在七宫（环上一步）；九宫飞则得三宫，不合。 -/
theorem tz_shen_ring :
    rstep 2 1 = 7 ∧ (2 % 9 + 1) = 3 ∧ rstep 2 1 ≠ (2 % 9 + 1) := by
  decide

/-- 八将会门例：阳二局戊寅时腾蛇临七宫，与伤门同宫 → 腾蛇会伤门。 -/
theorem tz_baJiangHuiMen :
    rstep (zfGongYang 2 1) 0 = 3 ∧ zhiShiGongYang 2 1 4 = 7 ∧
    rstep (gongOfGanYang 2 4) 1 = 7 := by
  decide

/-- 八神落宫：阳遁顺行环 i 步、阴遁逆行环 i 步（统宗「阳顺阴逆」）。 -/
theorem tz_shen_step :
    (List.range 8).all (fun i =>
      decide (shenGong 2 true i = rstep 2 i ∧ shenGong 2 false i = rstep 2 (8 - i % 8))) = true := by
  decide
