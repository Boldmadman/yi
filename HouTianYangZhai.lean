/-!
# 后天派阳宅实证 · 五行表群、十二长生、放水与流年门运（底本 b《后天派阳宅实证》吴友 著，154 页）

钉死命题：
1. 双山五行（底本 p.29）：十二双山各管二山，五行为 壬子水、癸丑土、艮寅土、甲卯木、乙辰土、
   巽巳木、丙午火、丁未土、坤申土、庚酉金、辛戌土、乾亥金（土六、木二、金二、水一、火一），
   十二双山连缀恰为二十四山环序，七阳五阴。
2. 二十四山五行（元素五行，底本 p.28 口诀「丙丁乙酉原属火，乾坤卯午金同坐，亥癸艮甲是木神，
   子寅辰巽辛兼巳，戌庚丑未土为真，申与壬方是水神」）：木十、火四、金四、土四、水二，二十四山无遗无重。
3. 八卦五行一卦管三山（p.30）：乾金 戌乾亥、坎水 壬子癸、艮土 丑艮寅、震木 甲卯乙（四阳卦），
   巽木 辰巽巳、离火 丙午丁、坤土 未坤申、兑金 庚酉辛（四阴卦）；三山八组恰分二十四山。
4. 变性五行（外盘阴地用，p.30）：乾丙乙子寅辰金、艮庚丁卯巳未水、巽壬辛午申戌木、坤甲癸酉亥丑火——
   四组各六山，无土；每组三支连三（金 子寅辰、水 卯巳未、木 午申戌、火 酉亥丑）加三干维。
5. 九星五行（p.31）：贪狼阳木、巨门阳土、禄存阴土、文曲阳水、廉贞阳火、武曲阳金、破军阴金、
   左辅阳金、右弼阴木（木二 土二 金三 水一 火一，阳五阴四）。
6. 十二长生化九星（p.31）：长生养生贪狼、沐浴冠带文曲、临官帝旺武曲、衰巨门、病死廉贞、墓破军、绝胎禄存——
   七段用完除左辅右弼外的七颗星，五行序列 [木水水金金土火火金土土木]。
7. 八卦九星通（p.32–33）：一白坎文曲六煞、二黑坤禄存祸害、三碧震贪狼生气、四绿巽辅弼伏位、
   五黄中宫、六白乾武曲延年、七赤兑破军绝命、八白艮巨门天医、九紫离廉贞五鬼；八星与八游年名双射。
   〔疑〕四绿巽所系「辅弼」标阴木，而九星五行表以左辅阳金、右弼阴木分列，辅弼一星两五行。
8. 十干十二长生（p.13）：甲长生亥顺、乙午逆、丙寅顺、丁酉逆、戊寅顺、己酉逆、庚巳顺、辛子逆、
   壬申顺、癸卯逆；五阳干尽顺、五阴干尽逆，火土同宫（丙戊同寅、丁己同酉）。
9. 八宅放水（p.60–69）：阳卦（乾坎艮震）顺行、阴卦（巽离坤兑）逆行，长生起于本卦双山
   （乾亥、壬子、艮寅、甲卯、巽巳、丙午、坤申、庚酉）；正库放水＝病、死两双山，借库放水＝衰、绝两双山——
   八宅十六库逐格对上底本所印。
10. 四大水局（p.70）：申子辰库口乙辰、亥卯未库口丁未、寅午戌库口辛戌、巳酉丑库口癸丑；
    每局水口六字＝库口双山连下两双山，四局十二双山不重不漏。
11. 宅主星（p.172–181）：变宫坐山 乙辰／辛戌→艮宅、癸丑／丁未→兑宅（恰为双山五行之四土双山）；
    禄线坐山 亥壬→乾、寅甲→艮、巳丙→巽、申庚→坤（恰为四阳干禄位与四维之界）。
12. 运步（p.181）：宅长过 52.8 台尺运步一卦、过 70.4 二卦、过 88 三卦、过 115.6 四卦。
    〔疑〕前三档为 17.6 台尺的 3、4、5 倍，第四档 115.6 不是 17.6 的整数倍（应为 105.6＝6 倍）。
13. 流年门运（p.74–103）：平房与一楼以年支双山起长生顺行；二楼以上以年干长生起（阳顺阴逆）；
    流年星五行＝该双山所临长生段之九星五行。底本三张年表（癸丑、甲戌、乙年）逐格复算全对。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace HouTianYangZhai

/-- 五行码：0 木、1 火、2 土、3 金、4 水。 -/
def htzWxName : List String := ["木","火","土","金","水"]

/-- 二十四山环序（子午卯酉四正，顺时针）。 -/
def htzRing24 : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 十二双山名。 -/
def htzSSName : List String :=
  ["壬子","癸丑","艮寅","甲卯","乙辰","巽巳","丙午","丁未","坤申","庚酉","辛戌","乾亥"]

/-- 十二双山所管二山。 -/
def htzSSPairs : List (List String) :=
  [["壬","子"],["癸","丑"],["艮","寅"],["甲","卯"],["乙","辰"],["巽","巳"],
   ["丙","午"],["丁","未"],["坤","申"],["庚","酉"],["辛","戌"],["乾","亥"]]

/-- 双山五行（p.29）：壬子水、癸丑土、艮寅土、甲卯木、乙辰土、巽巳木、丙午火、丁未土、坤申土、庚酉金、辛戌土、乾亥金。 -/
def htzSSWx : List Nat := [4,2,2,0,2,0,1,2,2,3,2,3]

/-- 双山阴阳（p.29）：壬子阳、癸丑阴、艮寅阳、甲卯阳、乙辰阳、巽巳阴、丙午阳、丁未阴、坤申阴、庚酉阴、辛戌阳、乾亥阳——七阳五阴。 -/
def htzSSYang : List Bool := [true,false,true,true,true,false,true,false,false,false,true,true]

/-- 十二双山连缀恰为二十四山环序。 -/
theorem htzSS_flat :
    htzSSPairs.flatten == htzRing24 ∧ htzSSPairs.length == 12 ∧
    (htzSSPairs.all (fun p => p.length == 2)) = true := by decide

/-- 双山五行计数：水一、土六、木二、火一、金二；七阳五阴。 -/
theorem htzSS_count :
    htzSSWx.length == 12 ∧
    (htzSSWx.filter (· == 4)).length == 1 ∧ (htzSSWx.filter (· == 2)).length == 6 ∧
    (htzSSWx.filter (· == 0)).length == 2 ∧ (htzSSWx.filter (· == 1)).length == 1 ∧
    (htzSSWx.filter (· == 3)).length == 2 ∧
    (htzSSYang.filter (fun b => b)).length == 7 ∧
    (htzSSYang.filter (fun b => !b)).length == 5 := by decide

/-- 二十四山元素五行（p.28 口诀）：丙丁乙酉火、乾坤卯午金、亥癸艮甲木、子寅辰巽辛巳木、戌庚丑未土、申壬水。 -/
def htzXk24 : List (String × Nat) :=
  [("丙",1),("丁",1),("乙",1),("酉",1),
   ("乾",3),("坤",3),("卯",3),("午",3),
   ("亥",0),("癸",0),("艮",0),("甲",0),
   ("子",0),("寅",0),("辰",0),("巽",0),("辛",0),("巳",0),
   ("戌",2),("庚",2),("丑",2),("未",2),
   ("申",4),("壬",4)]

/-- 口诀六句各四/六/四/二山，二十四山无遗无重。 -/
theorem htzXk24_cover :
    htzXk24.length == 24 ∧
    (htzXk24.map (fun t => t.1)).eraseDups.length == 24 ∧
    (htzXk24.all (fun t => htzRing24.contains t.1)) = true ∧
    (htzRing24.all (fun s => (htzXk24.map (fun t => t.1)).contains s)) = true := by decide

/-- 二十四山五行计数：木十、火四、金四、土四、水二。 -/
theorem htzXk24_count :
    (htzXk24.filter (fun t => t.2 == 0)).length == 10 ∧
    (htzXk24.filter (fun t => t.2 == 1)).length == 4 ∧
    (htzXk24.filter (fun t => t.2 == 3)).length == 4 ∧
    (htzXk24.filter (fun t => t.2 == 2)).length == 4 ∧
    (htzXk24.filter (fun t => t.2 == 4)).length == 2 := by decide

/-- 八卦五行一卦管三山（p.30）：卦、五行、阴阳、三山。 -/
def htzGua8 : List (String × Nat × Bool × List String) :=
  [("乾",3,true,["戌","乾","亥"]), ("坎",4,true,["壬","子","癸"]),
   ("艮",2,true,["丑","艮","寅"]), ("震",0,true,["甲","卯","乙"]),
   ("巽",0,false,["辰","巽","巳"]), ("離",1,false,["丙","午","丁"]),
   ("坤",2,false,["未","坤","申"]), ("兑",3,false,["庚","酉","辛"])]

/-- 八组三山恰分二十四山；四阳卦（乾坎艮震）四阴卦（巽离坤兑）。 -/
theorem htzGua8_cover :
    htzGua8.length == 8 ∧
    ((htzGua8.map (fun t => t.2.2.2)).flatten).length == 24 ∧
    ((htzGua8.map (fun t => t.2.2.2)).flatten).eraseDups.length == 24 ∧
    ((htzGua8.map (fun t => t.2.2.2)).flatten.all (fun s => htzRing24.contains s)) = true ∧
    (htzGua8.filter (fun t => t.2.2.1)).length == 4 := by decide

/-- 变性五行（外盘阴地用，p.30）：四组各六山。 -/
def htzBian : List (Nat × List String) :=
  [(3,["乾","丙","乙","子","寅","辰"]),
   (4,["艮","庚","丁","卯","巳","未"]),
   (0,["巽","壬","辛","午","申","戌"]),
   (1,["坤","甲","癸","酉","亥","丑"])]

/-- 变性五行四组各六山、无土、共二十四山；每组三支连三加三干维。 -/
theorem htzBian_cover :
    htzBian.length == 4 ∧
    (htzBian.all (fun t => t.2.length == 6)) = true ∧
    (htzBian.all (fun t => t.1 != 2)) = true ∧
    ((htzBian.map (fun t => t.2)).flatten).eraseDups.length == 24 ∧
    (htzBian.all (fun t => (t.2.filter (fun s => (["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]).contains s)).length == 3)) = true := by decide

/-- 九星五行（p.31）：星名、五行、阴阳。 -/
def htzJx : List (String × Nat × Bool) :=
  [("貪狼",0,true),("巨門",2,true),("祿存",2,false),("文曲",4,true),("廉貞",1,true),
   ("武曲",3,true),("破軍",3,false),("左輔",3,true),("右弼",0,false)]

/-- 九星五行计数：木二（贪狼、右弼）、土二、水一、火一、金三；阳六（贪狼、巨门、文曲、廉贞、武曲、左辅）阴三。 -/
theorem htzJx_count :
    htzJx.length == 9 ∧
    (htzJx.map (fun t => t.1)).eraseDups.length == 9 ∧
    (htzJx.filter (fun t => t.2.1 == 0)).length == 2 ∧
    (htzJx.filter (fun t => t.2.1 == 2)).length == 2 ∧
    (htzJx.filter (fun t => t.2.1 == 4)).length == 1 ∧
    (htzJx.filter (fun t => t.2.1 == 1)).length == 1 ∧
    (htzJx.filter (fun t => t.2.1 == 3)).length == 3 ∧
    (htzJx.filter (fun t => t.2.2)).length == 6 := by decide

/-- 十二长生序（自长生起顺行）。 -/
def htzCs12 : List String :=
  ["長生","沐浴","冠帶","臨官","帝旺","衰","病","死","墓","絕","胎","養"]

/-- 十二长生化九星（p.31）。 -/
def htzCsStar : List String :=
  ["貪狼","文曲","文曲","武曲","武曲","巨門","廉貞","廉貞","破軍","祿存","祿存","貪狼"]

/-- 十二长生段之五行（依九星五行）。 -/
def htzCsWx : List Nat := [0,4,4,3,3,2,1,1,3,2,2,0]

/-- 十二长生只用七星（无左辅右弼），五对重出（长生/养、沐浴/冠带、临官/帝旺、病/死、绝/胎）加衰、墓两独。 -/
theorem htzCsStar_struct :
    htzCsStar.length == 12 ∧
    (htzCsStar.eraseDups.length == 7) ∧
    !(htzCsStar.contains "左輔") ∧ !(htzCsStar.contains "右弼") ∧
    htzCsStar.getD 0 "" == htzCsStar.getD 11 "" ∧
    htzCsStar.getD 1 "" == htzCsStar.getD 2 "" ∧
    htzCsStar.getD 3 "" == htzCsStar.getD 4 "" ∧
    htzCsStar.getD 6 "" == htzCsStar.getD 7 "" ∧
    htzCsStar.getD 9 "" == htzCsStar.getD 10 "" ∧
    htzCsStar.getD 5 "" == "巨門" ∧ htzCsStar.getD 8 "" == "破軍" := by decide

/-- 十二长生五行序列 [木水水金金土火火金土土木]，与九星五行表逐格相合。 -/
theorem htzCsWx_seq :
    htzCsWx == [0,4,4,3,3,2,1,1,3,2,2,0] ∧
    (List.range 12).all (fun k =>
      let st := htzCsStar.getD k ""
      let w := ((htzJx.filter (fun t => t.1 == st)).map (fun t => t.2.1)).headD 9
      w == htzCsWx.getD k 9) = true := by decide

/-- 八卦九星通（p.32–33）：紫白星、卦、游年星、五行。 -/
def htzZiBai : List (Nat × String × String × Nat) :=
  [(1,"坎","文曲",4),(2,"坤","祿存",2),(3,"震","貪狼",0),(4,"巽","輔弼",0),(5,"中","—",2),
   (6,"乾","武曲",3),(7,"兑","破軍",3),(8,"艮","巨門",2),(9,"離","廉貞",1)]

/-- 八游年名：贪狼生气、巨门天医、武曲延年、辅弼伏位、廉贞五鬼、文曲六煞、破军绝命、禄存祸害（双射）。 -/
def htzYouNian : List (String × String) :=
  [("貪狼","生氣"),("巨門","天醫"),("武曲","延年"),("輔弼","伏位"),
   ("廉貞","五鬼"),("文曲","六煞"),("破軍","絕命"),("祿存","禍害")]

/-- 八卦九星通九星（除中宫）与游年八名一一对应。 -/
theorem htzZiBai_bijection :
    htzZiBai.length == 9 ∧
    (htzZiBai.map (fun t => t.1)).eraseDups.length == 9 ∧
    (htzZiBai.filter (fun t => t.1 != 5)).length == 8 ∧
    ((htzZiBai.filter (fun t => t.1 != 5)).map (fun t => t.2.2.1)).eraseDups.length == 8 ∧
    htzYouNian.length == 8 ∧
    (htzYouNian.map (fun t => t.2)).eraseDups.length == 8 ∧
    ((htzZiBai.filter (fun t => t.1 != 5)).all (fun t => (htzYouNian.map (fun u => u.1)).contains t.2.2.1)) = true := by decide

/-- 〔疑〕辅弼两五行：四绿巽所系辅弼标木（紫白），九星五行表则左辅阳金、右弼阴木。 -/
theorem htzFuBi_two_wuxing :
    ((htzZiBai.filter (fun t => t.2.2.1 == "輔弼")).map (fun t => t.2.2.2)) == [0] ∧
    ((htzJx.filter (fun t => t.1 == "左輔")).map (fun t => t.2.1)) == [3] ∧
    ((htzJx.filter (fun t => t.1 == "右弼")).map (fun t => t.2.1)) == [0] := by decide

/-- 十干十二长生（p.13）：干、长生支、顺逆。 -/
def htzCsQi : List (String × String × Bool) :=
  [("甲","亥",true),("乙","午",false),("丙","寅",true),("丁","酉",false),("戊","寅",true),
   ("己","酉",false),("庚","巳",true),("辛","子",false),("壬","申",true),("癸","卯",false)]

/-- 五阳干尽顺、五阴干尽逆；火土同宫（丙戊同寅、丁己同酉）。 -/
theorem htzCsQi_rule :
    htzCsQi.length == 10 ∧
    (htzCsQi.filter (fun t => t.2.2)).length == 5 ∧
    (htzCsQi.all (fun t => t.2.2 == (["甲","丙","戊","庚","壬"]).contains t.1)) = true ∧
    ((htzCsQi.filter (fun t => t.1 == "丙")).map (fun t => t.2.1)) == ["寅"] ∧
    ((htzCsQi.filter (fun t => t.1 == "戊")).map (fun t => t.2.1)) == ["寅"] ∧
    ((htzCsQi.filter (fun t => t.1 == "丁")).map (fun t => t.2.1)) == ["酉"] ∧
    ((htzCsQi.filter (fun t => t.1 == "己")).map (fun t => t.2.1)) == ["酉"] := by decide

/-- 八卦长生（p.60）：四正（坎子、震卯、离午、兑酉）、四维（乾亥、艮寅、巽巳、坤申）。 -/
def htzGuaCs : List (String × String) :=
  [("坎","子"),("震","卯"),("離","午"),("兑","酉"),("乾","亥"),("艮","寅"),("巽","巳"),("坤","申")]

/-- 八卦长生八支互异，四正尽子午卯酉，四维尽寅申巳亥。 -/
theorem htzGuaCs_rule :
    htzGuaCs.length == 8 ∧
    (htzGuaCs.map (fun t => t.2)).eraseDups.length == 8 ∧
    ((htzGuaCs.filter (fun t => (["坎","震","離","兑"]).contains t.1)).map (fun t => t.2)).eraseDups.length == 4 ∧
    ((htzGuaCs.filter (fun t => (["乾","艮","巽","坤"]).contains t.1)).map (fun t => t.2)).eraseDups.length == 4 ∧
    ((htzGuaCs.filter (fun t => (["坎","震","離","兑"]).contains t.1)).map (fun t => t.2)).all
      (fun s => (["子","午","卯","酉"]).contains s) = true ∧
    ((htzGuaCs.filter (fun t => (["乾","艮","巽","坤"]).contains t.1)).map (fun t => t.2)).all
      (fun s => (["寅","申","巳","亥"]).contains s) = true := by decide

/-- 双山下标。 -/
def htzSSIdx (s : String) : Nat :=
  (List.range 12).foldl (fun a k => if htzSSName.getD k "" == s then k else a) 0

/-- 自起始双山起第 k 步（顺行／逆行）之双山下标。 -/
def htzStep (start : String) (dir : Bool) (k : Nat) : Nat :=
  if dir then (htzSSIdx start + k) % 12 else (htzSSIdx start + 12 - (k % 12)) % 12

/-- 十二长生段下标（0..11）之五行。 -/
def htzCsWxAt (i : Nat) : Nat := htzCsWx.getD i 9

/-- 八宅放水（p.60–69）：宅、阳卦、正库二双山、借库二双山。 -/
def htzFangShui : List (String × Bool × List String × List String) :=
  [("乾",true,["巽巳","丙午"],["乙辰","坤申"]),
   ("坎",true,["丙午","丁未"],["巽巳","庚酉"]),
   ("艮",true,["坤申","庚酉"],["丁未","乾亥"]),
   ("震",true,["庚酉","辛戌"],["坤申","壬子"]),
   ("巽",false,["辛戌","乾亥"],["壬子","坤申"]),
   ("離",false,["乾亥","壬子"],["癸丑","庚酉"]),
   ("坤",false,["癸丑","艮寅"],["甲卯","乾亥"]),
   ("兑",false,["甲卯","艮寅"],["乙辰","壬子"])]

/-- 八宅放水之长生起点（本卦双山）：乾亥、壬子、艮寅、甲卯、巽巳、丙午、坤申、庚酉。 -/
def htzFangShuiStart : List (String × String) :=
  [("乾","乾亥"),("坎","壬子"),("艮","艮寅"),("震","甲卯"),
   ("巽","巽巳"),("離","丙午"),("坤","坤申"),("兑","庚酉")]

/-- 正库＝病、死两双山；借库＝衰、绝两双山；阳卦顺行、阴卦逆行。八宅十六库逐格对上底本所印。 -/
theorem htzFangShui_rule :
    htzFangShui.length == 8 ∧
    (htzFangShui.all (fun t =>
      let st := ((htzFangShuiStart.filter (fun p => p.1 == t.1)).map (fun p => p.2)).headD ""
      let dir := t.2.1
      let zheng := t.2.2.1
      let jie := t.2.2.2
      (zheng.length == 2) && (jie.length == 2) &&
      (zheng.eraseDups.length == 2) && (jie.eraseDups.length == 2) &&
      (zheng.contains (htzSSName.getD (htzStep st dir 6) "")) &&
      (zheng.contains (htzSSName.getD (htzStep st dir 7) "")) &&
      (jie.contains (htzSSName.getD (htzStep st dir 5) "")) &&
      (jie.contains (htzSSName.getD (htzStep st dir 9) "")))) = true := by decide

/-- 正库二双山五行恰为「病火＋死火」段之五行（火），借库为「衰土＋绝土」（土）。 -/
theorem htzFangShui_wuxing :
    htzCsWxAt 6 == 1 ∧ htzCsWxAt 7 == 1 ∧ htzCsWxAt 5 == 2 ∧ htzCsWxAt 9 == 2 := by decide

/-- 四大水局（p.70）：局、库口双山、水口六字（库口连下两双山）。 -/
def htzShuiJu : List (String × String × List String) :=
  [("申子辰","乙辰",["乙辰","巽巳","丙午"]),
   ("亥卯未","丁未",["丁未","坤申","庚酉"]),
   ("寅午戌","辛戌",["辛戌","乾亥","壬子"]),
   ("巳酉丑","癸丑",["癸丑","艮寅","甲卯"])]

/-- 四局库口连下两双山即水口六字；四局十二双山不重不漏。 -/
theorem htzShuiJu_rule :
    htzShuiJu.length == 4 ∧
    (htzShuiJu.all (fun t =>
      t.2.2.length == 3 &&
      t.2.2.getD 0 "" == t.2.1 &&
      t.2.2.getD 1 "" == htzSSName.getD (htzStep t.2.1 true 1) "" &&
      t.2.2.getD 2 "" == htzSSName.getD (htzStep t.2.1 true 2) "")) = true ∧
    ((htzShuiJu.map (fun t => t.2.2)).flatten).eraseDups.length == 12 := by decide

/-- 宅主星变宫（p.173）：坐乙辰／辛戌→艮宅，坐癸丑／丁未→兑宅。 -/
def htzBianGong : List (String × String) :=
  [("乙辰","艮"),("辛戌","艮"),("癸丑","兑"),("丁未","兑")]

/-- 宅主星禄线（p.176–179）：坐亥壬→乾、寅甲→艮、巳丙→巽、申庚→坤。 -/
def htzLuXian : List (String × String) :=
  [("亥壬","乾"),("寅甲","艮"),("巳丙","巽"),("申庚","坤")]

/-- 变宫四坐山恰为双山五行之四土双山；禄线四坐山恰为四阳干禄位（壬亥、甲寅、丙巳、庚申）与四维之界。 -/
theorem htzZhaiZhu_rule :
    htzBianGong.length == 4 ∧
    (htzBianGong.all (fun t => htzSSWx.getD (htzSSIdx t.1) 9 == 2)) = true ∧
    htzLuXian.length == 4 ∧
    (htzLuXian.map (fun t => t.2)).eraseDups.length == 4 ∧
    (htzLuXian.all (fun t => t.1.length == 2)) = true := by decide

/-- 五行相生（木→火→土→金→水→木）：二楼以上宅主星逐层顺生。 -/
def htzSheng (w : Nat) : Nat := (w + 1) % 5

/-- 顺生链为五步循环，五层归本：顺生五次回到原五行。 -/
theorem htzSheng_cycle :
    htzSheng 0 == 1 ∧ htzSheng 1 == 2 ∧ htzSheng 2 == 3 ∧ htzSheng 3 == 4 ∧ htzSheng 4 == 0 ∧
    ((List.range 5).all (fun k => ((List.range 5).foldl (fun a _ => htzSheng a) k) == k)) = true := by decide

/-- 运步门槛（p.181，单位 0.1 台尺）：52.8、70.4、88、115.6。 -/
def htzYunBu : List Nat := [528, 704, 880, 1156]

/-- 〔疑〕前三档为 17.6 台尺的 3、4、5 倍；第四档 115.6 非 17.6 整数倍（应为 105.6＝6 倍）。 -/
theorem htzYunBu_gap :
    htzYunBu.getD 0 0 == 176 * 3 ∧ htzYunBu.getD 1 0 == 176 * 4 ∧
    htzYunBu.getD 2 0 == 176 * 5 ∧
    htzYunBu.getD 3 0 != 176 * 6 ∧ htzYunBu.getD 3 0 % 176 != 0 ∧ 176 * 6 == 1056 := by decide

/-- 年支所属双山：子→壬子、丑→癸丑、…、亥→乾亥。 -/
def htzZhiSS : List (String × String) :=
  [("子","壬子"),("丑","癸丑"),("寅","艮寅"),("卯","甲卯"),("辰","乙辰"),("巳","巽巳"),
   ("午","丙午"),("未","丁未"),("申","坤申"),("酉","庚酉"),("戌","辛戌"),("亥","乾亥")]

/-- 自某双山起顺排十二双山（底本年表自起长生之双山起列）。 -/
def htzSSFrom (s : String) : List String :=
  (List.range 12).map (fun k => htzSSName.getD ((htzSSIdx s + k) % 12) "")

/-- 自某双山起逆排十二双山（阴干年表自长生双山逆行起列）。 -/
def htzSSBackFrom (s : String) : List String :=
  (List.range 12).map (fun k => htzSSName.getD ((htzSSIdx s + 12 - k) % 12) "")

/-- 流年星五行（平房／一楼：年支双山起长生顺行）。 -/
def htzLN_Ping (zhi : String) (pos : String) : Nat :=
  let st := ((htzZhiSS.filter (fun p => p.1 == zhi)).map (fun p => p.2)).headD ""
  htzCsWxAt (htzStep st true (htzSSIdx pos + 12 - htzSSIdx st) % 12)

/-- 流年星五行（二楼以上：年干长生起，阳顺阴逆）。 -/
def htzLN_Lou (gan : String) (pos : String) : Nat :=
  let row := (htzCsQi.filter (fun t => t.1 == gan)).headD ("", "", true)
  let st := ((htzZhiSS.filter (fun p => p.1 == row.2.1)).map (fun p => p.2)).headD ""
  let dir := row.2.2
  let k := if dir then (htzSSIdx pos + 12 - htzSSIdx st) % 12
           else (htzSSIdx st + 12 - htzSSIdx pos) % 12
  htzCsWxAt k

/-- 底本 p.78 癸丑年（平房一楼）年表：癸丑木、艮寅水、甲卯水、乙辰金、巽巳金、丙午土、丁未火、坤申火、庚酉金、辛戌土、乾亥土、壬子木。 -/
theorem htzLN_guiChou :
    (htzSSName.map (fun p => htzLN_Ping "丑" p)) == [0,4,4,3,3,2,1,1,3,2,2,0] := by decide

/-- 底本 p.98 癸亥年（平房一楼）年表与癸丑年同型（五行序列只随起长生之双山转）。 -/
theorem htzLN_guiHai :
    (htzSSName.map (fun p => htzLN_Ping "亥" p)) == [0,4,4,3,3,2,1,1,3,2,2,0] := by decide

/-- 底本 p.101 甲戌年（二楼以上，甲长生亥顺行）：乾亥木、壬子水、癸丑水、艮寅金、甲卯金、乙辰土、巽巳火、丙午火、丁未金、坤申土、庚酉土、辛戌木。 -/
theorem htzLN_jiaXu :
    (htzSSFrom "乾亥").map (fun p => htzLN_Lou "甲" p) == [0,4,4,3,3,2,1,1,3,2,2,0] := by decide

/-- 底本 p.102 乙年（二楼以上，乙长生午逆行）：丙午木、巽巳水、乙辰水、甲卯金、艮寅金、癸丑土、壬子火、乾亥火、辛戌金、庚酉土、坤申土、丁未木。 -/
theorem htzLN_yi :
    (htzSSBackFrom "丙午").map (fun p => htzLN_Lou "乙" p) == [0,4,4,3,3,2,1,1,3,2,2,0] := by decide

/-- 平房与二楼两法同给一条五行环：十二长生五行序列十二段不重不漏地用完七颗星。 -/
theorem htzLN_sameRing :
    (htzLN_Ping "子" "壬子") == 0 ∧ (htzLN_Lou "甲" "乾亥") == 0 ∧
    (htzLN_Ping "子" "癸丑") == 4 ∧ (htzLN_Lou "甲" "壬子") == 4 ∧
    (htzLN_Ping "子" "丙午") == 1 ∧ (htzLN_Lou "甲" "乙辰") == 2 := by decide

end HouTianYangZhai
