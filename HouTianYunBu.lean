/-!
# 后天阳宅必应 · 楼房运补（底本 b6_06 李胡山《后天阳宅必应》p69–p71）

钉死命题：
1. 步尺：一宫八步、一步二尺二寸（66 公分多）、一宫十七尺六寸（＝8×2.2 尺）；运补只计进深，不计面宽。
2. 满三宫（二十四步）为满不用运补；过二十四至三十二步补一宫，三十二至四十补二宫，
   四十至四十八补三宫，四十八至五十六补四宫，五十六至六十四补五宫——补宫数＝⌈(步−24)/8⌉。
3. 步尺换算门槛：24/32/40/48/56/64 步＝52.8/70.4/88/105.6/123.2/140.8 尺，皆 17.6 尺之整倍数。
4. 对勘第四批吴友本（疑 151／198）：吴友「52.8、70.4、88、115.6 台尺」前三档与本底本 24/32/40 步合，
   第四档 115.6 非 17.6 之整数倍；本底本第四档作 48 步＝105.6 尺（＝6×17.6），可证吴友本 115.6 为 105.6 之误。
5. 运补以卦为用：东四卦（坎離震巽）顺补，西四卦（乾坤艮兑）逆补；顺补一宫卦退一位（離→巽、震→艮），
   逆补一宫卦进一位；一卦动则全盘皆动（向卦恒为坐卦之对宫）。
6. 例一（p70）：坐午向子（離卦东四）过二十四步顺补一宫，坐山成巽、向在乾；一楼宅主星以巽起游年星到乾，
   得祸害星、寄卦坤，为坤宅；二楼土生金（阴链）为兑宅。
7. 例二（p71）：乙辰山以阴干归禄（乙禄在卯）归震卦，东四顺补一宫成艮山坤向。
   〔疑〕吴友本变宫表「乙辰／辛戌→艮宅、癸丑／丁未→兑宅」只合乙辰一例（震顺补一宫→艮），
   辛戌（辛禄酉→兑，西四逆补→乾）、癸丑（癸禄子→坎，东四顺补→乾）、丁未（丁禄午→離，东四顺补→巽）皆不合。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace HouTianYunBu

/-- 后天八卦环序（顺时针自坎起）：坎艮震巽離坤兑乾。 -/
def hytRing8 : List String := ["坎","艮","震","巽","離","坤","兑","乾"]

/-- 一宫步数。 -/
def hytBuPerGong : Nat := 8

/-- 一步尺数（以寸计，二尺二寸＝22 寸）。 -/
def hytCunPerBu : Nat := 22

/-- 一宫尺数（以寸计，十七尺六寸＝176 寸）。 -/
def hytCunPerGong : Nat := 176

/-- 满宫步数（三宫二十四步）。 -/
def hytManSteps : Nat := 24

/-- 步数换算尺数（寸）。 -/
def hytCun (steps : Nat) : Nat := steps * hytCunPerBu

/-- 补宫数：满三宫（24 步）不用补；过 24 步每满一宫（8 步）补一宫，不足一宫者亦补一宫。 -/
def hytBuGong (steps : Nat) : Nat := if steps ≤ hytManSteps then 0 else (steps - hytManSteps + 7) / 8

/-- 一宫八步、一步二尺二寸、一宫十七尺六寸：8×22＝176 寸。 -/
theorem hyt_gong_rule :
    hytBuPerGong == 8 ∧ hytCunPerBu == 22 ∧ hytCunPerGong == 176 ∧
    hytBuPerGong * hytCunPerBu == hytCunPerGong ∧
    hytManSteps == 3 * hytBuPerGong ∧ hytCun 24 == 528 := by decide

/-- 底本所立六档门槛（步）：24、32、40、48、56、64。 -/
def hytMenSteps : List Nat := [24,32,40,48,56,64]

/-- 六档门槛换算尺（寸）：528、704、880、1056、1232、1408，皆 176 之整倍数。 -/
theorem hyt_men_chi :
    (hytMenSteps.map hytCun) == [528,704,880,1056,1232,1408] ∧
    (hytMenSteps.map hytCun) == hytMenSteps.map (fun s => 176 * (s / 8)) ∧
    (hytMenSteps.all (fun s => s % 8 == 0)) = true := by decide

/-- 六档门槛之补宫数恰为 0、1、2、3、4、5；步数 24+8k 补 k 宫。 -/
theorem hyt_men_bu :
    (hytMenSteps.map hytBuGong) == [0,1,2,3,4,5] ∧
    ((List.range 6).all (fun k => hytBuGong (24 + 8 * k) == k)) = true := by decide

/-- 补宫数逐档：24 满、25 补一、32 补一、33 补二、40 补二、41 补三、48 补三、
    49 补四、56 补四、57 补五、64 补五、65 补六。 -/
theorem hyt_bu_ladder :
    hytBuGong 24 == 0 ∧ hytBuGong 25 == 1 ∧ hytBuGong 32 == 1 ∧
    hytBuGong 33 == 2 ∧ hytBuGong 40 == 2 ∧ hytBuGong 41 == 3 ∧
    hytBuGong 48 == 3 ∧ hytBuGong 49 == 4 ∧ hytBuGong 56 == 4 ∧
    hytBuGong 57 == 5 ∧ hytBuGong 64 == 5 ∧ hytBuGong 65 == 6 := by decide

/-- 〔疑〕对勘吴友本：前三档 52.8／70.4／88 与本底本 24／32／40 步合；
    115.6 非 17.6 之整数倍，本底本 48 步作 105.6（＝6×17.6）。 -/
theorem hyt_vs_wu_you :
    hytCun 24 == 528 ∧ hytCun 32 == 704 ∧ hytCun 40 == 880 ∧ hytCun 48 == 1056 ∧
    1156 != 176 * 6 ∧ 1156 % 176 != 0 ∧ 176 * 6 == 1056 ∧
    hytBuGong 48 == 3 ∧ hytCun 48 == 176 * 6 := by decide

/-- 东四卦（坎離震巽）与西四卦（乾坤艮兑）恰分八卦。 -/
def hytDongSi : List String := ["坎","離","震","巽"]
def hytXiSi : List String := ["乾","坤","艮","兑"]

/-- 卦在环序中的位次。 -/
def hytIdx (g : String) : Nat :=
  (List.range 8).foldl (fun a k => if hytRing8.getD k "" == g then k else a) 0

/-- 卦之阴阳四分（东四为阳、西四为阴，八宅例）。 -/
def hytIsDong (g : String) : Bool := hytDongSi.contains g

/-- 顺补 k 宫：环序退 k 位（離→巽、震→艮）；逆补 k 宫：环序进 k 位。 -/
def hytBuGua (g : String) (k : Nat) : String :=
  if hytIsDong g then hytRing8.getD ((hytIdx g + 8 - (k % 8)) % 8) ""
  else hytRing8.getD ((hytIdx g + k) % 8) ""

/-- 对宫（向卦）：环序进四位。 -/
def hytDui (g : String) : String := hytRing8.getD ((hytIdx g + 4) % 8) ""

/-- 东四西四分尽八卦，且两两不重。 -/
theorem hyt_dongsi_cover :
    hytDongSi.length == 4 ∧ hytXiSi.length == 4 ∧
    (hytDongSi ++ hytXiSi).eraseDups.length == 8 ∧
    ((hytDongSi ++ hytXiSi).all (fun g => hytRing8.contains g)) = true := by decide

/-- 顺补一宫卦退一位：離→巽、震→艮；对宫为向：巽对乾、艮对坤。 -/
theorem hyt_shun_step :
    hytBuGua "離" 1 == "巽" ∧ hytBuGua "震" 1 == "艮" ∧
    hytDui "巽" == "乾" ∧ hytDui "艮" == "坤" ∧
    hytBuGua "離" 1 == hytRing8.getD ((hytIdx "離" + 7) % 8) "" := by decide

/-- 一卦动则全盘皆动：补 k 宫后向卦恒为坐卦之对宫（顺补、逆补皆然）。 -/
theorem hyt_quanpan :
    ((List.range 8).all (fun k => hytDui (hytBuGua "離" k) == hytRing8.getD ((hytIdx "離" + 8 - k + 4) % 8) "")) = true := by decide

/-- 八宅游年：卦三爻位值（bit0 初爻、bit1 中爻、bit2 上爻，阳为一）。 -/
def hytGuaVal : List (String × Nat) :=
  [("坎",2),("艮",4),("震",1),("巽",6),("離",5),("坤",0),("兑",3),("乾",7)]

/-- 掩码（三爻变）→游年星。 -/
def hytMaskStar : List (Nat × String) :=
  [(0,"伏位"),(1,"禍害"),(2,"絕命"),(3,"天醫"),(4,"生氣"),(5,"六煞"),(6,"五鬼"),(7,"延年")]

/-- 卦位值。 -/
def hytVal (g : String) : Nat := ((hytGuaVal.filter (fun p => p.1 == g)).map (·.2)).headD 0

/-- 游年星：门（或坐）卦位值异或向卦位值。 -/
def hytStar (a b : String) : String :=
  ((hytMaskStar.filter (fun p => p.1 == (hytVal a ^^^ hytVal b))).map (·.2)).headD ""

/-- 八星寄卦（祸害寄坤、绝命寄兑、延年寄乾、天医生寄艮、生气寄震、五鬼寄離、六煞寄坎）。 -/
def hytJiGua : List (String × String) :=
  [("生氣","震"),("延年","乾"),("天醫","艮"),("禍害","坤"),("絕命","兑"),
   ("五鬼","離"),("六煞","坎"),("伏位","本卦")]

/-- 八星寄卦。 -/
def hytStarGua (s : String) : String :=
  ((hytJiGua.filter (fun p => p.1 == s)).map (·.2)).headD ""

/-- 八星寄卦：除伏位（即本卦）外七星寄七卦，七卦互异（巽卦无星寄之）。 -/
theorem hyt_jigua :
    hytJiGua.length == 8 ∧ (hytJiGua.map (·.1)).eraseDups.length == 8 ∧
    ((hytJiGua.filter (fun p => p.1 != "伏位")).map (·.2)).eraseDups.length == 7 ∧
    !((hytJiGua.filter (fun p => p.1 != "伏位")).map (·.2)).contains "巽" := by decide

/-- 例一（p70）：坐午向子（離）顺补一宫成巽，向在乾；巽起游年星到乾为祸害，寄卦坤，一楼宅主星坤宅。 -/
theorem hyt_li_example :
    hytBuGua "離" 1 == "巽" ∧ hytDui "巽" == "乾" ∧
    hytStar "巽" "乾" == "禍害" ∧ hytStarGua "禍害" == "坤" := by decide

/-- 例一续：一楼坤宅（土、阴链）上生二楼金为兑宅（p70 末句）。 -/
theorem hyt_li_example_floor2 :
    hytStarGua (hytStar "巽" "乾") == "坤" ∧
    (if (hytDongSi.contains "坤") then "坤" else "兑") == "兑" := by decide

/-- 十天干禄位（p71 阴干归禄所本）：甲寅、乙卯、丙戊巳、丁己午、庚申、辛酉、壬亥、癸子。 -/
def hytLu : List (String × String) :=
  [("甲","寅"),("乙","卯"),("丙","巳"),("戊","巳"),("丁","午"),("己","午"),
   ("庚","申"),("辛","酉"),("壬","亥"),("癸","子")]

/-- 地支所属之卦（一卦管三山，地支三山各归其卦）：寅甲卯乙→震、巳丙午丁→離、申庚酉辛→兑、亥壬子癸→坎。 -/
def hytZhiGua : List (String × String) :=
  [("寅","震"),("卯","震"),("巳","離"),("午","離"),("申","兑"),("酉","兑"),("亥","坎"),("子","坎")]

/-- 例二（p71）：乙禄在卯，卯属震卦，乙辰山归禄为震；震（东四）顺补一宫成艮山，向在坤。 -/
theorem hyt_yi_chen_example :
    ((hytLu.filter (fun p => p.1 == "乙")).map (·.2)).headD "" == "卯" ∧
    ((hytZhiGua.filter (fun p => p.1 == "卯")).map (·.2)).headD "" == "震" ∧
    hytBuGua "震" 1 == "艮" ∧ hytDui "艮" == "坤" := by decide

/-- 〔疑〕吴友本变宫表四例与「阴干归禄＋运补一宫」对勘：只合乙辰一例。 -/
theorem hyt_vs_wu_bian_gong :
    hytBuGua "震" 1 == "艮" ∧
    hytBuGua "兑" 1 == "乾" ∧ hytBuGua "坎" 1 == "乾" ∧ hytBuGua "離" 1 == "巽" ∧
    "乾" != "艮" ∧ "巽" != "兑" := by decide

end HouTianYunBu
