/-!
# 撼龙经 · 九星名号、五行、吉凶、次序与形类数表

《撼龙经》（题唐杨筠松）通篇七言，九星为骨：贪狼、巨门、禄存、文曲、廉贞、武曲、破军、左辅、右弼。
本轮只取书中可点数、可对照的断言入模；证明只用 `rfl` 与结构论证，不在 String 上跑 `decide`（六内核回放安全）。

钉死命题：
1. 九星九名；「三吉」＝贪狼、巨门、武曲；「三吉之余有辅弼」→ 五吉五名；
   五吉 ∪ 四凶（禄文廉破）恰为九星，不重不漏。
2. 七星五行（木一、土二、金二、水一、火一）共七条；金、土各跨吉凶 →
   五行不决定吉凶（武曲金吉、破军金凶；巨门土吉、禄存土凶）。
3. 七星形歌配数：金作「一金」「二金」，土两见皆作「一土」——数序不齐。
4. 九星次序三版并存：卷首「贪巨武星并辅弼，禄文廉破地中行」九名、
   「六曜星」列举七名（贪巨禄文廉武辅）、剥换次第「自贪至破」七名（贪巨禄文廉武破）。
5. 贪狼十二样＝正形五（尖圆平直小）＋变七（欹斜侧岩倒破空），数自洽；
   七变释文只六条（欹、破、斜、侧、空、倒），「岩」无释。
6. 禄存九形九条，逐条形制与用途（顿鼓—州县、肋扇—神坛、高顶—八贵龙、落花—罗星水口）。
7. 九星作穴表只八条（弼无穴形），且禄存、廉贞同作「梳齿犁铧头」。
8. 破军九变只列七条（缺文曲破军、破军本变），次第亦乱：武曲在廉贞前。
9. 「九星皆有鬼，相类相如各有四。四九三十六鬼形」→ 9×4＝36；
   鬼形实举五条（贪武巨弼辅），廉文破禄「不必问他穴后尾」。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 依赖锚：各表都经此包装，使 `String.ofList` 与 `Char.ofNat` 进入各声明的依赖闭包。
    导出重放（`--from-export`）时，内核归约字符串字面量需要这两个常量已在环境中；
    取值上 `hlTbl xs = xs`，不改变任何内容。 -/
def hlTbl {α : Type} (xs : List α) : List α :=
  (fun (_ : Nat) => xs) (String.ofList ['a']).length

/-- 九星（撼龙经次第：贪巨禄文廉武破辅弼）。 -/
def hlJiuXing : List String :=
  hlTbl ["贪狼", "巨门", "禄存", "文曲", "廉贞", "武曲", "破军", "左辅", "右弼"]

/-- 九星九名。 -/
theorem hlJiuXing_len : hlJiuXing.length = 9 ∧ hlJiuXing.eraseDups.length = 9 := ⟨rfl, rfl⟩

/-- 三吉：贪狼、巨门、武曲。 -/
def hlSanJi : List String := hlTbl ["贪狼", "巨门", "武曲"]

/-- 「九星人言有三吉」。 -/
theorem hlSanJi_len : hlSanJi.length = 3 := rfl

/-- 五吉：三吉之余有辅弼。 -/
def hlWuJi : List String := hlTbl ["贪狼", "巨门", "武曲", "左辅", "右弼"]

/-- 五吉恰是三吉加辅弼。 -/
theorem hlWuJi_eq : hlWuJi = hlSanJi ++ ["左辅", "右弼"] := rfl

/-- 四凶：禄文廉破（「禄文廉破地中行」）。 -/
def hlSiXiong : List String := hlTbl ["禄存", "文曲", "廉贞", "破军"]

/-- 五吉 ∪ 四凶恰为九星，不重不漏。 -/
theorem hlJiXiong_partition :
    (hlWuJi ++ hlSiXiong).length = 9 ∧
    (hlWuJi ++ hlSiXiong).eraseDups.length = 9 ∧
    (hlWuJi.filter (fun x => hlSiXiong.contains x)).length = 0 := ⟨rfl, rfl, rfl⟩

/-- 卷首次序：「贪巨武星并辅弼，禄文廉破地中行」。 -/
def hlOrderA : List String :=
  hlTbl ["贪狼", "巨门", "武曲", "左辅", "右弼", "禄存", "文曲", "廉贞", "破军"]

/-- 六曜次序：「然后生出六曜星，贪巨禄文廉武辅」——名六而列七。 -/
def hlOrderB : List String :=
  hlTbl ["贪狼", "巨门", "禄存", "文曲", "廉贞", "武曲", "左辅"]

/-- 剥换次第：「自贪至破为次第」——贪巨禄文廉武破。 -/
def hlOrderC : List String :=
  hlTbl ["贪狼", "巨门", "禄存", "文曲", "廉贞", "武曲", "破军"]

/-- 卷首次序与剥换次第不是一套。 -/
theorem hlOrderA_ne_C : hlOrderA ≠ hlOrderC := by
  intro h
  have hlen : hlOrderA.length = hlOrderC.length := congrArg List.length h
  exact absurd hlen (by decide)

/-- 「六曜星」实列七名。 -/
theorem hlLiuYao_seven : hlOrderB.length = 7 := rfl

/-- 六曜前五名与剥换次第前五名相同（贪巨禄文廉）。 -/
theorem hlOrderB_prefix : hlOrderB.take 5 = hlOrderC.take 5 := rfl

/-- 七星五行（形法歌「贪狼一木」至「破军二金」，辅弼无五行，常随七星转）。 -/
def hlWuXing : List (String × String) :=
  hlTbl [("贪狼", "木"), ("巨门", "土"), ("禄存", "土"), ("文曲", "水"), ("廉贞", "火"),
   ("武曲", "金"), ("破军", "金")]

/-- 七星五行七条。 -/
theorem hlWuXing_len : hlWuXing.length = 7 := rfl

/-- 五行计数：木一、土二、金二、水一、火一。 -/
theorem hlWuXing_counts :
    (hlWuXing.filter (fun p => p.2 == "木")).length = 1 ∧
    (hlWuXing.filter (fun p => p.2 == "土")).length = 2 ∧
    (hlWuXing.filter (fun p => p.2 == "金")).length = 2 ∧
    (hlWuXing.filter (fun p => p.2 == "水")).length = 1 ∧
    (hlWuXing.filter (fun p => p.2 == "火")).length = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 五行不决定吉凶：金分武曲（吉）破军（凶），土分巨门（吉）禄存（凶）。 -/
theorem hlWuXing_not_jiXiong :
    (hlWuXing.filter (fun p => p.2 == "金")).map (·.1) = ["武曲", "破军"] ∧
    (hlWuXing.filter (fun p => p.2 == "土")).map (·.1) = ["巨门", "禄存"] ∧
    hlWuJi.contains "武曲" ∧ hlSiXiong.contains "破军" ∧
    hlWuJi.contains "巨门" ∧ hlSiXiong.contains "禄存" := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 七星形歌配数：贪狼一木、巨门一土、武曲一金、禄存一土、文曲一水、廉贞火、破军二金。 -/
def hlPeiShu : List (String × String) :=
  hlTbl [("贪狼", "一木"), ("巨门", "一土"), ("武曲", "一金"), ("禄存", "一土"),
   ("文曲", "一水"), ("廉贞", "火"), ("破军", "二金")]

/-- 配数不齐：金作一金二金，土两见皆作「一土」。 -/
theorem hlPeiShu_buQi :
    (hlPeiShu.filter (fun p => p.2 == "一土")).map (·.1) = ["巨门", "禄存"] ∧
    (hlPeiShu.filter (fun p => p.2 == "一金")).map (·.1) = ["武曲"] ∧
    (hlPeiShu.filter (fun p => p.2 == "二金")).map (·.1) = ["破军"] := ⟨rfl, rfl, rfl⟩

/-- 贪狼十二样之正形五：尖、圆、平、直、小。 -/
def hlTanLangZheng : List String := hlTbl ["尖", "圆", "平", "直", "小"]

/-- 贪狼十二样之变七：欹、斜、侧、岩、倒、破、空。 -/
def hlTanLangBian : List String := hlTbl ["欹", "斜", "侧", "岩", "倒", "破", "空"]

/-- 十二样释文六条：欹、破、斜、侧、空、倒。 -/
def hlTanLangShi : List String := hlTbl ["欹", "破", "斜", "侧", "空", "倒"]

/-- 五正＋七变＝十二样。 -/
theorem hlTanLang_twelve :
    hlTanLangZheng.length + hlTanLangBian.length = 12 ∧
    (hlTanLangZheng ++ hlTanLangBian).eraseDups.length = 12 := ⟨rfl, rfl⟩

/-- 「七者未是贪狼龙」：七变中有释者恰六，独「岩」无释。 -/
theorem hlTanLang_yan_noShi :
    (hlTanLangBian.filter (fun x => hlTanLangShi.contains x)).length = 6 ∧
    hlTanLangBian.contains "岩" ∧ (hlTanLangShi.contains "岩") = false := ⟨rfl, rfl, rfl⟩

/-- 禄存九形：顿鼓、覆釜、鹤爪、肋扇、悬鹑、落平洋、长蛇、高顶、落花。 -/
def hlLuCunJiu : List String :=
  hlTbl ["顿鼓", "覆釜", "鹤爪", "肋扇", "悬鹑", "落平洋", "长蛇", "高顶", "落花"]

/-- 禄存九形九条不重。 -/
theorem hlLuCunJiu_len : hlLuCunJiu.length = 9 ∧ hlLuCunJiu.eraseDups.length = 9 := ⟨rfl, rfl⟩

/-- 禄存九形用途（第一州县、第二威权巨富、第三低小有穴、第四神坛、第五平行、
    第六平洋、第七贵龙从、第八八贵龙、第九罗星水口）。 -/
def hlLuCunYong : List (String × String) :=
  hlTbl [("顿鼓", "州县"), ("覆釜", "威权巨富"), ("鹤爪", "低小有穴"), ("肋扇", "神坛"),
   ("悬鹑", "平行"), ("落平洋", "平洋"), ("长蛇", "贵龙从"), ("高顶", "八贵龙"),
   ("落花", "罗星水口")]

/-- 九形各有用途，一形一用途。 -/
theorem hlLuCunYong_len : hlLuCunYong.length = 9 ∧
    (hlLuCunYong.map (·.1)).eraseDups.length = 9 := ⟨rfl, rfl⟩

/-- 九星作穴：贪乳头、巨窝、武钗钳、禄廉梳齿犁铧、文坪里掌心、破戈矛、辅燕巢灯鸡巢。 -/
def hlZuoXue : List (String × String) :=
  hlTbl [("贪狼", "乳头"), ("巨门", "窝"), ("武曲", "钗钳"), ("禄存", "梳齿犁铧"),
   ("廉贞", "梳齿犁铧"), ("文曲", "坪里掌心"), ("破军", "戈矛"), ("左辅", "燕巢灯鸡巢")]

/-- 作穴表只八条，弼星无穴形；禄、廉同穴。 -/
theorem hlZuoXue_eight :
    hlZuoXue.length = 8 ∧
    (hlJiuXing.filter (fun s => !((hlZuoXue.map (·.1)).contains s))) = ["右弼"] ∧
    (hlZuoXue.filter (fun p => p.2 == "梳齿犁铧")).map (·.1) = ["禄存", "廉贞"] := ⟨rfl, rfl, rfl⟩

/-- 破军九变所举七条：贪狼天梯、巨门裂十字、禄存平顶、武曲破橱柜、廉贞高崔嵬、
    左辅幞头、右弼鲤跃。 -/
def hlPoJunBian : List (String × String) :=
  hlTbl [("贪狼", "天梯"), ("巨门", "裂十字"), ("禄存", "平顶"), ("武曲", "破橱柜"),
   ("廉贞", "高崔嵬"), ("左辅", "幞头"), ("右弼", "鲤跃")]

/-- 破军九变只列七，缺文曲、破军本变。 -/
theorem hlPoJunBian_que :
    hlPoJunBian.length = 7 ∧
    (hlJiuXing.filter (fun s => !((hlPoJunBian.map (·.1)).contains s))) = ["文曲", "破军"] := ⟨rfl, rfl⟩

/-- 破军九变次第乱：武曲排在廉贞之前（九星次第作廉贞、武曲）。 -/
theorem hlPoJunBian_luan :
    hlPoJunBian.map (·.1) = ["贪狼", "巨门", "禄存", "武曲", "廉贞", "左辅", "右弼"] ∧
    hlOrderC.map id = ["贪狼", "巨门", "禄存", "文曲", "廉贞", "武曲", "破军"] := ⟨rfl, rfl⟩

/-- 九星鬼形：四九三十六；实举五条（贪狼尖小、武曲枝叶少、巨门坠珠玉枕、弼星围屏、辅星独节）。 -/
def hlGuiXing : List (String × String) :=
  hlTbl [("贪狼", "尖小"), ("武曲", "枝叶少"), ("巨门", "坠珠玉枕"), ("右弼", "围屏"),
   ("左辅", "独节")]

/-- 九星各有四鬼，九四三十六。 -/
theorem hlGuiXing_36 : hlJiuXing.length * 4 = 36 := rfl

/-- 鬼形只举五条，廉文破禄四条「不必问他穴后尾」。 -/
theorem hlGuiXing_que :
    hlGuiXing.length = 5 ∧
    (hlJiuXing.filter (fun s => !((hlGuiXing.map (·.1)).contains s))) =
      ["禄存", "文曲", "廉贞", "破军"] := ⟨rfl, rfl⟩

/-- 九星皆有破禄文：九星 × 三变＝二十七，书未列目。 -/
theorem hlPoLuWen_27 : hlJiuXing.length * 3 = 27 := rfl

/-- 三吉之星（贪巨武）之外，书又举「五吉」（加辅弼）与「三吉不常生」。 -/
theorem hlSanJi_in_wuJi :
    hlSanJi.all (fun s => hlWuJi.contains s) = true ∧
    hlWuJi.length - hlSanJi.length = 2 := ⟨rfl, rfl⟩
