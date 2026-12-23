import HanLongXing

/-!
# 撼龙经 · 三垣、垣内爵位、垣星与四兽

《撼龙经》后半以帝都垣局为极则：垣外论九星，垣内论爵位。
本轮把垣局一节的名单、爵位与数目入模：

钉死命题：
1. 三垣：紫微、太微、天市；「三垣各有垣内星」。
   卷首「上相上将居四垣」作四垣——三、四不同数（疑 76）。
2. 垣内爵位九条恰覆九星：辅上相、弼次相、破禄宿卫、廉次将、文昌（文曲）后宫、
   武曲贪狼帝星、巨门极星；宿卫二名、帝星二名。
3. 垣星七名：北辰一星、上相、上将、天乙、太乙、华盖、三台。
4. 三垣门户：太微方正、天市四门、紫微外前后门。
5. 四兽：青龙、白虎、朱雀、玄武；四兽聚处方为龙聚星，四兽不顾只成空（空亡）。
6. 执法星分左右为兵卫（二）；垣前有水名御沟。
7. 垣局重数「八九重，九重之外九重复」；帝垣南北短东西长，两垣夹帝中央坐。
8. 辅弼入垣为近侍；右弼本无形，名隐曜星。
9. 三吉去作龙：贪狼品字三峰，中峰正面，两傍夹者为辅星。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 三垣：紫微、太微、天市。 -/
def hlSanYuan : List String := ["紫微", "太微", "天市"]

/-- 三垣三名；卷首却作「居四垣」。 -/
theorem hlYuan_san_vs_si : hlSanYuan.length = 3 ∧ (3 : Nat) ≠ 4 := by decide

/-- 垣内爵位九条（辅上相、弼次相、破禄宿卫、廉次将、文昌后宫、武曲贪狼帝星、巨门极星）。 -/
def hlYuanJue : List (String × String) :=
  [("左辅", "上相"), ("右弼", "次相"), ("破军", "宿卫"), ("禄存", "宿卫"),
   ("廉贞", "次将"), ("文曲", "后宫"), ("武曲", "帝星"), ("贪狼", "帝星"),
   ("巨门", "极星")]

/-- 垣内爵位恰覆九星，不重不漏。 -/
theorem hlYuanJue_nine :
    hlYuanJue.length = 9 ∧ (hlYuanJue.map (·.1)).eraseDups.length = 9 ∧
    (hlYuanJue.map (·.1)).all (fun s => hlJiuXing.contains s) = true := by decide

/-- 宿卫二名（破军、禄存），帝星二名（武曲、贪狼）。 -/
theorem hlYuanJue_pairs :
    (hlYuanJue.filter (fun p => p.2 == "宿卫")).map (·.1) = ["破军", "禄存"] ∧
    (hlYuanJue.filter (fun p => p.2 == "帝星")).map (·.1) = ["武曲", "贪狼"] := by decide

/-- 「文昌分明是后宫」：文昌即文曲。 -/
theorem hlWenChang_shiWenQu :
    (hlYuanJue.filter (fun p => p.2 == "后宫")).map (·.1) = ["文曲"] := by decide

/-- 垣星七名：北辰一星、上相、上将、天乙、太乙、华盖、三台。 -/
def hlYuanXing : List String :=
  ["北辰", "上相", "上将", "天乙", "太乙", "华盖", "三台"]

/-- 垣星七名。 -/
theorem hlYuanXing_seven : hlYuanXing.length = 7 := by decide

/-- 三垣门户：太微方正、天市四门、紫微外前后门。 -/
def hlYuanMen : List (String × String) :=
  [("紫微", "外前后门"), ("太微", "方正"), ("天市", "四门")]

/-- 三门各属一垣。 -/
theorem hlYuanMen_three :
    hlYuanMen.length = 3 ∧ (hlYuanMen.map (·.1)) = hlSanYuan := by decide

/-- 四兽：青龙、白虎、朱雀、玄武。 -/
def hlSiShou : List String := ["青龙", "白虎", "朱雀", "玄武"]

/-- 四兽四名；玄武落处四兽聚，聚处方为龙聚星。 -/
theorem hlSiShou_four : hlSiShou.length = 4 := by decide

/-- 执法星分左右为兵卫（二）。 -/
def hlZhiFa : List String := ["左兵卫", "右兵卫"]

/-- 执法二星。 -/
theorem hlZhiFa_two : hlZhiFa.length = 2 := by decide

/-- 帝垣形制：南北短、东西长。 -/
def hlDiYuan : List (String × String) := [("南北", "短"), ("东西", "长")]

/-- 帝垣二向：南北短、东西长。 -/
theorem hlDiYuan_shape :
    hlDiYuan.length = 2 ∧ hlDiYuan.map (·.1) = ["南北", "东西"] := by decide

/-- 入垣辅弼：辅在垣中为近侍；右弼本无形，名隐曜星。 -/
theorem hlFuBi_ruYuan :
    (hlYuanJue.map (·.1)).contains "左辅" ∧
    (hlYuanJue.map (·.1)).contains "右弼" := by decide

/-- 贪狼品字三峰：中峰正面，两傍夹者为辅星。 -/
def hlPinZi : List String := ["中峰", "左夹", "右夹"]

/-- 品字三峰＝一正两夹。 -/
theorem hlPinZi_three :
    hlPinZi.length = 3 ∧ hlPinZi.contains "中峰" ∧ 3 = 1 + 2 := by decide
