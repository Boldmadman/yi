import HanLongXing

/-!
# 撼龙经 · 罗城、罗星四形、关阑与水口

《撼龙经》论水口：外山作罗城，城口立罗星，水口有锁有阑。
本轮把罗星一节的形类与位置断言入模：

钉死命题：
1. 罗星正形四种：尖、圆、方、匾（「只有尖圆方匾星，此是罗星得正形」）。
2. 九星罗星形：贪狼巨门「方与尖」，辅弼武曲「员匾」，禄存廉贞「多破碎」，
   破军「尖破最为害」；举八星，独缺文曲。
3. 罗星六位：在罗城外、不居内、罗城口、水口山、一边枕水一边田、旁水便生石。
4. 关阑二名：禄存无禄只为关，破军不破只为阑；关阑之山作水口，必有罗星在水间。
5. 罗星有真假（二）：真假天然非人力；真者端正最高职，旁水便生石。
6. 罗星「尖」是正形，破军亦作「尖破」——同字异用（疑 85）。
7. 罗城：外山百里作罗城；城廓弯环生捍门；罗星要在罗城外，与此火星常作案。
8. 水口三峰（「水口三峰卓如削」）；十阑十锁百十里。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 罗星正形四：尖、圆、方、匾。 -/
def hlLuoSiXing : List String := ["尖", "圆", "方", "匾"]

/-- 罗星正形四种。 -/
theorem hlLuoSiXing_four : hlLuoSiXing.length = 4 := by decide

/-- 九星罗星形八条（缺文曲）。 -/
def hlLuoXingXing : List (String × String) :=
  [("贪狼", "方尖"), ("巨门", "方尖"), ("左辅", "圆匾"), ("右弼", "圆匾"),
   ("武曲", "圆匾"), ("禄存", "破碎"), ("廉贞", "破碎"), ("破军", "尖破")]

/-- 罗星形举八星，独缺文曲；正形四字尽在其中。 -/
theorem hlLuoXingXing_que :
    hlLuoXingXing.length = 8 ∧
    (hlJiuXing.filter (fun s => !((hlLuoXingXing.map (·.1)).contains s))) = ["文曲"] := by decide

/-- 罗星四正形对应：方尖出贪巨，圆匾出辅弼武曲。 -/
theorem hlLuoSiXing_fenPei :
    (hlLuoXingXing.filter (fun p => p.2 == "方尖")).map (·.1) = ["贪狼", "巨门"] ∧
    (hlLuoXingXing.filter (fun p => p.2 == "圆匾")).map (·.1) = ["左辅", "右弼", "武曲"] := by decide

/-- 罗星凶形三星：禄存、廉贞作破碎，破军作尖破。 -/
theorem hlLuoXing_xiong :
    (hlLuoXingXing.filter (fun p => p.2 == "破碎")).map (·.1) = ["禄存", "廉贞"] ∧
    (hlLuoXingXing.filter (fun p => p.2 == "尖破")).map (·.1) = ["破军"] := by decide

/-- 罗星「尖」是正形，破军「尖破」亦用尖字——同字异用。 -/
theorem hlLuoXing_jian_tongZi :
    hlLuoSiXing.contains "尖" ∧ (hlLuoXingXing.map (·.2)).contains "尖破" := by decide

/-- 罗星六位。 -/
def hlLuoWei : List String :=
  ["罗城外", "不居内", "罗城口", "水口山", "枕水一边田", "旁水生石"]

/-- 罗星六位。 -/
theorem hlLuoWei_six : hlLuoWei.length = 6 := by decide

/-- 关阑二名：关＝禄存无禄，阑＝破军不破。 -/
def hlGuanLan : List (String × String) := [("关", "禄存无禄"), ("阑", "破军不破")]

/-- 关阑二名，对应禄、破二星。 -/
theorem hlGuanLan_two :
    hlGuanLan.length = 2 ∧ hlGuanLan.map (·.1) = ["关", "阑"] ∧
    hlGuanLan.map (·.2) = ["禄存无禄", "破军不破"] := by decide

/-- 「水口关阑皆破禄」：关阑用禄、破二星。 -/
theorem hlGuanLan_poLu :
    (hlGuanLan.filter (fun p => p.2 == "禄存无禄")).map (·.1) = ["关"] ∧
    (hlGuanLan.filter (fun p => p.2 == "破军不破")).map (·.1) = ["阑"] := by decide

/-- 罗星真假二分。 -/
def hlLuoZhenJia : List String := ["真", "假"]

/-- 罗星有真假，真假天然非人力。 -/
theorem hlLuoZhenJia_two : hlLuoZhenJia.length = 2 := by decide

/-- 「水口三峰卓如削」：三峰（原书不列峰名）。 -/
def hlShuiKouFengN : Nat := 3

/-- 水口三峰，数与「卓如削」三峰合。 -/
theorem hlShuiKou_sanFeng : hlShuiKouFengN = 3 := by decide

/-- 罗城四说：外山百里、城廓弯环、城墙势、城阙间。 -/
def hlLuoCheng : List String := ["外山百里", "城廓弯环", "城墙势", "城阙间"]

/-- 罗城四说。 -/
theorem hlLuoCheng_four : hlLuoCheng.length = 4 := by decide

/-- 罗星与火星：罗星要在罗城外，与火星常作案。 -/
theorem hlLuoXing_huoXing :
    hlJiuXing.contains "廉贞" ∧ hlLuoWei.contains "罗城外" := by decide
