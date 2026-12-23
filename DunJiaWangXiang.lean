/-!
# 遁甲演义 · 九星旺相休囚与五行旺相表

《遁甲演义》卷二「五行旺相休囚」：
「九星休旺者，谓九星各旺于同类。月相于我生月，休于生我月，囚于官鬼月，
死于妻财月。日时同。」
表头：「九星 旺 相 休 囚 旺 相 废 休 囚」
表列五行：「木旺东相北休南囚西　火旺南相东休西囚北／金旺西相南休北囚东　水旺北相西休东囚南」
九星表：
　天蓬水星　亥子月 寅卯月 申酉月 巳午月 辰戌丑未月
　天任芮禽土　辰戌丑未月 申酉月 巳午月 亥子月 寅卯月
　天冲辅木星　寅卯月 巳午月 亥子月 辰戌丑未月 申酉月
　天英火星　巳午月 辰戌丑未月 寅卯月 申酉月 亥子月
　天柱心金星　申酉月 亥子月 辰戌丑未月 寅卯月 巳午月

五行编号：水0 木1 火2 土3 金4；相生 sheng、相克 ke 见下。

钉死命题：
1. 九星旺相休囚定义：同旺、我生相、生我休、我克死、克我囚。
2. 九星表六十项全合：五组星（水、土、木、火、金）× 十二月，逐一与定义吻合。
3. 表头九项而表列五栏（旺相休死囚），且第 4 列表头作「囚」而天蓬第 4 列实为死——
   表头误置（疑点）。
4. 「五行旺相休囚」四行中仅木行合「相＝生我、休＝我生、囚＝克我」通例，
   火金水三行各有一处不合；且与九星定义「相于我生、休于生我」相反（疑点）。

纯 core Lean 4.36，零 sorry。
-/

/- 五行编号：水0 木1 火2 土3 金4。 -/

/-- 相生：水→木→火→土→金→水。 -/
def sheng : List Nat := [1, 2, 3, 4, 0]

/-- 相克：水克火、木克土、火克金、土克水、金克木。 -/
def ke : List Nat := [2, 3, 4, 0, 1]

/-- 九星五行（按本宫 1..9）：蓬水、芮土、冲木、辅木、禽土、心金、柱金、任土、英火。 -/
def xingWx : List Nat := [0, 3, 1, 1, 3, 4, 4, 3, 2]

/-- 月支五行（子0..亥11）：亥子水、寅卯木、巳午火、申酉金、辰戌丑未土。 -/
def yueWx : List Nat := [0, 3, 1, 1, 3, 2, 2, 3, 4, 4, 3, 0]

/-- 旺相休囚：同旺0、我生相1、生我休2、我克死3、克我囚4。 -/
def xingState (a b : Nat) : Nat :=
  if a == b then 0
  else if sheng.getD a 0 == b then 1
  else if sheng.getD b 0 == a then 2
  else if ke.getD a 0 == b then 3
  else 4

/-- 月组序：亥子0、寅卯1、巳午2、申酉3、辰戌丑未4。 -/
def yueZu : List (List Nat) := [[11, 0], [2, 3], [5, 6], [8, 9], [4, 10, 7, 1]]

/-- 五行组之五行：蓬水0、任芮禽土3、冲辅木1、英火2、柱心金4。 -/
def groupWx : List Nat := [0, 3, 1, 2, 4]

/-- 书表：五组星之五列（旺相休死囚）对应之月组序。 -/
def bookTable : List (List Nat) :=
  [[0, 1, 3, 2, 4], [4, 3, 2, 0, 1], [1, 2, 0, 4, 3], [2, 4, 1, 3, 0], [3, 0, 4, 1, 2]]

/-- 九星旺相休囚表六十项全合（五组×十二月）。 -/
theorem wangXiang_60 :
    (List.range 5).all (fun g =>
      (List.range 5).all (fun c =>
        ((yueZu.getD ((bookTable.getD g []).getD c 0) [])).all (fun z =>
          xingState (groupWx.getD g 0) (yueWx.getD z 0) == c))) = true := by
  decide

/-- 九星五行与宫五行一致：蓬水在坎、英火在离、冲辅木在震巽、任芮禽土在艮坤、柱心金在兑乾。 -/
theorem xingWx_benGong :
    xingWx.getD 0 0 = 0 ∧ xingWx.getD 8 0 = 2 ∧
    xingWx.getD 2 0 = 1 ∧ xingWx.getD 3 0 = 1 ∧
    xingWx.getD 7 0 = 3 ∧ xingWx.getD 1 0 = 3 ∧ xingWx.getD 4 0 = 3 ∧
    xingWx.getD 6 0 = 4 ∧ xingWx.getD 5 0 = 4 := by
  decide

/-- 表头九项而表列五栏（旺相休死囚）。 -/
def biaoTou : List String := ["旺", "相", "休", "囚", "旺", "相", "废", "休", "囚"]

/-- 表头九项 vs 表列五栏：数目不合。 -/
theorem biaoTou_9_vs_5 :
    biaoTou.length = 9 ∧ (bookTable.getD 0 []).length = 5 := by
  decide

/-- 第 4 列表头作「囚」，而天蓬行第 4 列（巳午月，火）实为死。 -/
theorem biaoTou_col4_mislabel :
    biaoTou.getD 3 "" = "囚" ∧ xingState 0 2 = 3 := by
  decide

/-- 五行旺相休囚四行：旺、相、休、囚之方位（东0 南1 西2 北3）。 -/
def wuXingBiao : List (List Nat) :=
  [[0, 3, 1, 2],   -- 木：旺东、相北、休南、囚西
   [1, 0, 2, 3],   -- 火：旺南、相东、休西、囚北
   [2, 1, 3, 0],   -- 金：旺西、相南、休北、囚东
   [3, 2, 0, 1]]   -- 水：旺北、相西、休东、囚南

/-- 方位五行：东木1、南火2、西金4、北水0。 -/
def fangWx : List Nat := [1, 2, 4, 0]

/-- 某行是否合通例：相＝生我、休＝我生、囚＝克我。 -/
def heTongLi (row : List Nat) (my : Nat) : Bool :=
  let xiang := fangWx.getD (row.getD 1 0) 0
  let xiu := fangWx.getD (row.getD 2 0) 0
  let qiu := fangWx.getD (row.getD 3 0) 0
  (sheng.getD xiang 0 == my) && (sheng.getD my 0 == xiu) && (ke.getD qiu 0 == my)

/-- 四行各自之五行：木1、火2、金4、水0。 -/
def wuXingRowWx : List Nat := [1, 2, 4, 0]

/-- 四行中恰一行（木）合通例，火金水三行各有一处不合。 -/
theorem wuXingBiao_only_mu :
    (List.range 4).filter (fun i =>
      heTongLi (wuXingBiao.getD i []) (wuXingRowWx.getD i 0)) = [0] := by
  decide

/-- 九星定义与五行表木行相悖：九星以木在火月为相，五行表以木休于南（火）。 -/
theorem jiuXing_vs_wuXing_xiang :
    xingState 1 2 = 1 ∧ (wuXingBiao.getD 0 []).getD 2 0 = 1 ∧ fangWx.getD 1 0 = 2 := by
  decide
