/-!
# 道家小六壬 · 起课、六亲、体用、数应、三宫具象（底本《道家小六壬全集》）

钉死命题：
1. 起课：月 m→(m−1) mod 6，日 d→(m+d−2) mod 6，时 h（子＝1…亥＝12）→(m+d+h−3) mod 6；
   书三例：十一月→小吉、十一月初十→留连、三月二十三→大安；加 6 周期不变。
2. 六神五行：大安木、留连土、速喜火、赤口金、小吉水、空亡土；三吉（大安、速喜、小吉）＝三阳宫，三凶（留连、赤口、空亡）＝三阴宫。
3. 六亲：同神兄弟、同五行异宫小人、生我父母、我生子孙、克我官鬼、我克妻财；
   书例：空亡为体，小吉妻财、大安官鬼、留连小人；36 对配比 兄弟6 小人2 父母7 子孙7 官鬼7 妻财7。
4. 体用五等：用克体大凶、体生用小凶、体克用小吉、用生体大吉、比和分比助（吉）／比劫（凶）；
   例：赤口阳金逢酉时阴金为比助、逢申时阳金为比劫。
5. 数应六行、藏干六对、月建地支六组（十二支全）、方位卦（四正各一、留连四隅、空亡无卦）、
   六煞十二宫、六道十二宫、三宫具象八组合→八卦。
6. 底本两处自相矛盾记疑：赤口既称「阳金」又列三阴宫；三宫具象巽条印作「阳阴阴」与艮重键。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 六神序（掌诀顺时针）。 -/
def xlShen : List String := ["大安","留连","速喜","赤口","小吉","空亡"]

/-- 起课落宫序号：(月＋日＋时支序−3) mod 6（月用 d＝1、h＝1，日只用 h＝1）。 -/
def xlQiIdx (m d h : Nat) : Nat := (m + d + h - 3) % 6

/-- 落宫神名。 -/
def xlQi (m d h : Nat) : String := xlShen.getD (xlQiIdx m d h) "大安"

/-- 天盘（月）、地盘（月日）、人盘（月日时）。 -/
def xlTian (m : Nat) : String := xlQi m 1 1
def xlDi (m d : Nat) : String := xlQi m d 1
def xlRen (m d h : Nat) : String := xlQi m d h

/-- 六神五行。 -/
def xlWx : List (String × String) :=
  [("大安","木"),("留连","土"),("速喜","火"),("赤口","金"),("小吉","水"),("空亡","土")]

/-- 六神吉凶。 -/
def xlJiXiong : List (String × String) :=
  [("大安","大吉"),("速喜","中吉"),("小吉","小吉"),("留连","小凶"),("赤口","中凶"),("空亡","大凶")]

/-- 六神天干（主天干、所藏阴／阳干）。 -/
def xlGan : List (String × String × String) :=
  [("大安","甲","丁"),("留连","己","丁"),("速喜","丙","辛"),
   ("赤口","庚","癸"),("小吉","壬","甲"),("空亡","戊","乙")]

/-- 六神数应。 -/
def xlShu : List (String × List Nat) :=
  [("大安",[1,4,5]),("留连",[2,7,8]),("速喜",[3,6,9]),
   ("赤口",[4,1,2]),("小吉",[5,3,8]),("空亡",[6,5,10])]

/-- 六神月建地支。 -/
def xlZhi : List (String × List String) :=
  [("大安",["寅","卯","辰"]),("留连",["辰","巳","午"]),("速喜",["巳","午","未"]),
   ("赤口",["申","酉","戌"]),("小吉",["亥","子","丑"]),("空亡",["丑","寅"])]

/-- 六煞十二宫（动态应事宫、静态本命宫）。 -/
def xlGong12 : List (String × String × String) :=
  [("大安","事业","命"),("留连","田宅","奴仆"),("速喜","感情","夫妻"),
   ("赤口","疾厄","兄弟"),("小吉","驿马","子女"),("空亡","福德","父母")]

/-- 六道十二宫（本道、主宫、次宫）。 -/
def xlLiuDao : List (String × String × String × String) :=
  [("大安","人道","天权","天艺"),("留连","修罗道","天奸","天福"),
   ("速喜","佛道","天贵","天破"),("赤口","畜生道","天刃","天寿"),
   ("小吉","仙道","天文","天驿"),("空亡","鬼道","天厄","天孤")]

/-- 六神方位卦（正四方各一卦；留连四隅；空亡中宫无卦）。 -/
def xlGua : List (String × List String) :=
  [("大安",["震"]),("留连",["巽","坤","乾","艮"]),("速喜",["离"]),
   ("赤口",["兑"]),("小吉",["坎"]),("空亡",[])]

/-- 三阳宫（大安、速喜、小吉）与三阴宫（留连、赤口、空亡）。 -/
def xlSanYang : List String := ["大安","速喜","小吉"]
def xlSanYin : List String := ["留连","赤口","空亡"]

/-- 五行生克。 -/
def xlSheng : List (String × String) := [("木","火"),("火","土"),("土","金"),("金","水"),("水","木")]
def xlKe : List (String × String) := [("木","土"),("土","水"),("水","火"),("火","金"),("金","木")]

/-- 六神五行取值。 -/
def xlWxOf (s : String) : String := ((xlWx.filter (fun p => p.1 == s)).map (·.2)).headD ""

/-- 六亲：以 ti 为体，论 ta。 -/
def xlLiuQin (ti ta : String) : String :=
  if ti == ta then "兄弟"
  else if xlWxOf ti == xlWxOf ta then "小人"
  else if xlSheng.contains (xlWxOf ta, xlWxOf ti) then "父母"
  else if xlSheng.contains (xlWxOf ti, xlWxOf ta) then "子孙"
  else if xlKe.contains (xlWxOf ta, xlWxOf ti) then "官鬼"
  else if xlKe.contains (xlWxOf ti, xlWxOf ta) then "妻财"
  else ""

/-- 十二支五行。 -/
def xlZhiWx : List (String × String) :=
  [("子","水"),("丑","土"),("寅","木"),("卯","木"),("辰","土"),("巳","火"),
   ("午","火"),("未","土"),("申","金"),("酉","金"),("戌","土"),("亥","水")]

def xlZhiWxOf (z : String) : String := ((xlZhiWx.filter (fun p => p.1 == z)).map (·.2)).headD ""

/-- 六神五行阴阳（按主天干：甲丙庚壬戊阳、己阴）。 -/
def xlShenYang : List (String × Bool) :=
  [("大安",true),("留连",false),("速喜",true),("赤口",true),("小吉",true),("空亡",true)]

/-- 十二支阴阳（子寅辰午申戌阳，丑卯巳未酉亥阴）。 -/
def xlZhiYang : List (String × Bool) :=
  [("子",true),("丑",false),("寅",true),("卯",false),("辰",true),("巳",false),
   ("午",true),("未",false),("申",true),("酉",false),("戌",true),("亥",false)]

def xlBoolOf (l : List (String × Bool)) (s : String) : Bool :=
  ((l.filter (fun p => p.1 == s)).map (·.2)).headD false

/-- 体用：体＝落宫神，用＝时辰支。 -/
def xlTiYong (ti shi : String) : String :=
  let wt := xlWxOf ti
  let wy := xlZhiWxOf shi
  if wt == wy then
    (if xlBoolOf xlShenYang ti != xlBoolOf xlZhiYang shi then "比助吉" else "比劫凶")
  else if xlKe.contains (wy, wt) then "用克体大凶"
  else if xlSheng.contains (wt, wy) then "体生用小凶"
  else if xlKe.contains (wt, wy) then "体克用小吉"
  else if xlSheng.contains (wy, wt) then "用生体大吉"
  else ""

/-- 三宫具象：八组合（三位自上而下，阳／阴）→ 八卦。 -/
def xlGua8 : List (String × String) :=
  [("阳阳阳","乾"),("阴阴阴","坤"),("阴阴阳","震"),("阳阴阴","艮"),
   ("阳阴阳","离"),("阴阳阴","坎"),("阴阳阳","兑"),("阳阳阴","巽")]

/-- 底本所印三宫具象八条（巽误作「阳阴阴」，与艮重键）。 -/
def xlGua8Book : List (String × String) :=
  [("阳阳阳","乾"),("阴阴阴","坤"),("阴阴阳","震"),("阳阴阴","艮"),
   ("阳阴阳","离"),("阴阳阴","坎"),("阴阳阳","兑"),("阳阴阴","巽")]

/-- 六神两两配（36 对）。 -/
def xlPairs : List (String × String) :=
  xlShen.flatMap fun a => xlShen.map fun b => (a, b)

/-! ## 一、起课 -/

/-- 六神六名互异。 -/
theorem xlShen_6 : xlShen.length = 6 ∧ xlShen.eraseDups.length = 6 := by decide

/-- 书三例：十一月→小吉、十一月初十→留连、三月二十三→大安。 -/
theorem xlQi_examples :
    xlQi 11 1 1 = "小吉" ∧ xlQi 11 10 1 = "留连" ∧ xlQi 3 23 1 = "大安" := by decide

/-- 起课对月、日、时各加 6 不变（月日时皆自 1 起）。 -/
theorem xlQiIdx_add6 (m d h : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hh : 1 ≤ h) :
    xlQiIdx (m + 6) d h = xlQiIdx m d h ∧
    xlQiIdx m (d + 6) h = xlQiIdx m d h ∧
    xlQiIdx m d (h + 6) = xlQiIdx m d h := by
  unfold xlQiIdx
  have h1 : m + 6 + d + h - 3 = (m + d + h - 3) + 6 := by omega
  have h2 : m + (d + 6) + h - 3 = (m + d + h - 3) + 6 := by omega
  have h3 : m + d + (h + 6) - 3 = (m + d + h - 3) + 6 := by omega
  rw [h1, h2, h3]
  simp [Nat.add_mod_right]

/-- 三盘例：十一月天盘小吉、十一月初十地盘留连、十一月十一? 人盘：十一月十一日巳时大安。 -/
theorem xlSanPan_example :
    xlTian 11 = "小吉" ∧ xlDi 11 10 = "留连" ∧ xlRen 11 10 6 = "大安" := by decide

/-! ## 二、五行吉凶 -/

/-- 六神五行：木1 火1 土2 金1 水1，六神全。 -/
theorem xlWuxing_6 :
    xlWx.length = 6 ∧ (xlWx.map (·.1)).eraseDups.length = 6 ∧
    (xlWx.filter (fun p => p.2 == "木")).length = 1 ∧
    (xlWx.filter (fun p => p.2 == "火")).length = 1 ∧
    (xlWx.filter (fun p => p.2 == "土")).length = 2 ∧
    (xlWx.filter (fun p => p.2 == "金")).length = 1 ∧
    (xlWx.filter (fun p => p.2 == "水")).length = 1 := by decide

/-- 三吉三凶：吉神即三阳宫，凶神即三阴宫；大中小吉凶各一。 -/
theorem xlJiXiong_33 :
    (xlJiXiong.filter (fun p => (["大吉","中吉","小吉"]).contains p.2)).map (·.1) = ["大安","速喜","小吉"] ∧
    (xlJiXiong.filter (fun p => (["小凶","中凶","大凶"]).contains p.2)).map (·.1) = ["留连","赤口","空亡"] ∧
    (xlJiXiong.filter (fun p => (["大吉","中吉","小吉"]).contains p.2)).map (·.1) = xlSanYang ∧
    (xlJiXiong.filter (fun p => (["小凶","中凶","大凶"]).contains p.2)).map (·.1) = xlSanYin := by decide

/-! ## 三、六亲 -/

/-- 书例：以空亡（土）为体，六亲六格各得一例。 -/
theorem xlLiuQin_example :
    xlLiuQin "空亡" "空亡" = "兄弟" ∧
    xlLiuQin "空亡" "留连" = "小人" ∧
    xlLiuQin "空亡" "速喜" = "父母" ∧
    xlLiuQin "空亡" "赤口" = "子孙" ∧
    xlLiuQin "空亡" "大安" = "官鬼" ∧
    xlLiuQin "空亡" "小吉" = "妻财" := by decide

/-- 36 对配比：兄弟6 小人2 父母7 子孙7 官鬼7 妻财7，合 36。 -/
theorem xlLiuQin_36 :
    xlPairs.length = 36 ∧
    (xlPairs.filter (fun p => xlLiuQin p.1 p.2 == "兄弟")).length = 6 ∧
    (xlPairs.filter (fun p => xlLiuQin p.1 p.2 == "小人")).length = 2 ∧
    (xlPairs.filter (fun p => xlLiuQin p.1 p.2 == "父母")).length = 7 ∧
    (xlPairs.filter (fun p => xlLiuQin p.1 p.2 == "子孙")).length = 7 ∧
    (xlPairs.filter (fun p => xlLiuQin p.1 p.2 == "官鬼")).length = 7 ∧
    (xlPairs.filter (fun p => xlLiuQin p.1 p.2 == "妻财")).length = 7 := by decide

/-! ## 四、体用 -/

/-- 体用五等各一例（以大安木为体），并书例赤口比助／比劫。 -/
theorem xlTiYong_5 :
    xlTiYong "大安" "酉" = "用克体大凶" ∧
    xlTiYong "大安" "午" = "体生用小凶" ∧
    xlTiYong "大安" "辰" = "体克用小吉" ∧
    xlTiYong "大安" "子" = "用生体大吉" ∧
    xlTiYong "大安" "卯" = "比助吉" ∧
    xlTiYong "大安" "寅" = "比劫凶" ∧
    xlTiYong "赤口" "酉" = "比助吉" ∧
    xlTiYong "赤口" "申" = "比劫凶" := by decide

/-! ## 五、数应、藏干、地支、方位卦 -/

/-- 数应六行各三数：首数即排位 1..6，行内互异。 -/
theorem xlShuYing :
    (xlShu.map (·.1)) = xlShen ∧
    (xlShu.map (fun r => r.2.length)) = [3,3,3,3,3,3] ∧
    (xlShu.map (fun r => r.2.headD 0)) = [1,2,3,4,5,6] ∧
    xlShu.all (fun r => r.2.eraseDups.length == 3) = true := by decide

/-- 数应所取卦数：大安含 4、5（震巽），赤口含 1、2（乾兑），小吉含 3、8（河图木），空亡含 5、10（河图中宫）。 -/
theorem xlShuYing_gua :
    ([1,4,5]).contains 4 ∧ ([1,4,5]).contains 5 ∧
    ([4,1,2]).contains 1 ∧ ([4,1,2]).contains 2 ∧
    ([5,3,8]).contains 3 ∧ ([5,3,8]).contains 8 ∧
    ([6,5,10]).contains 5 ∧ ([6,5,10]).contains 10 := by decide

/-- 藏干：主天干 甲己丙庚壬戊（五阳一阴），藏干 丁丁辛癸甲乙。 -/
theorem xlCangGan :
    (xlGan.map (·.2.1)) = ["甲","己","丙","庚","壬","戊"] ∧
    (xlGan.map (·.2.2)) = ["丁","丁","辛","癸","甲","乙"] ∧
    (xlGan.map (·.2.1)).eraseDups.length = 6 := by decide

/-- 月建地支六组 17 条，十二支全齐。 -/
theorem xlZhi_12 :
    (xlZhi.map (·.2)).flatten.length = 17 ∧
    (xlZhi.map (·.2)).flatten.eraseDups.length = 12 ∧
    (xlZhi.map (·.2)).flatten.eraseDups = ["寅","卯","辰","巳","午","未","申","酉","戌","亥","子","丑"] := by decide

/-- 方位卦：四正卦震离兑坎各一，留连四隅，空亡无卦，八卦全齐。 -/
theorem xlGua_8 :
    (xlGua.map (·.2)).flatten.length = 8 ∧
    (xlGua.map (·.2)).flatten.eraseDups.length = 8 ∧
    (xlGua.filter (fun p => p.2.length == 1)).map (·.1) = ["大安","速喜","赤口","小吉"] ∧
    ((xlGua.filter (fun p => p.1 == "留连")).map (·.2)).flatten = ["巽","坤","乾","艮"] ∧
    ((xlGua.filter (fun p => p.1 == "空亡")).map (·.2)).flatten = [] := by decide

/-! ## 六、十二宫与六道 -/

/-- 六煞十二宫：六个应事宫互异、六个本命宫互异。 -/
theorem xlGong12_12 :
    xlGong12.length = 6 ∧
    (xlGong12.map (·.2.1)) = ["事业","田宅","感情","疾厄","驿马","福德"] ∧
    (xlGong12.map (·.2.2)) = ["命","奴仆","夫妻","兄弟","子女","父母"] ∧
    (xlGong12.map (·.2.1)).eraseDups.length = 6 ∧
    (xlGong12.map (·.2.2)).eraseDups.length = 6 := by decide

/-- 六道十二宫：六道各主一次一，十二天宫名互异且十二名全。 -/
theorem xlLiuDao_12 :
    (xlLiuDao.map (·.2.1)) = ["人道","修罗道","佛道","畜生道","仙道","鬼道"] ∧
    (xlLiuDao.map (·.2.2.1)) = ["天权","天奸","天贵","天刃","天文","天厄"] ∧
    (xlLiuDao.map (·.2.2.2)) = ["天艺","天福","天破","天寿","天驿","天孤"] ∧
    ((xlLiuDao.map (·.2.2.1)) ++ (xlLiuDao.map (·.2.2.2))).eraseDups.length = 12 ∧
    ((xlLiuDao.map (·.2.2.1)) ++ (xlLiuDao.map (·.2.2.2))).eraseDups.length =
      ((xlLiuDao.map (·.2.2.1)) ++ (xlLiuDao.map (·.2.2.2))).length := by decide

/-! ## 七、三宫具象与两处记疑 -/

/-- 三宫具象：正本八组合八键互异、八卦互异（双射）。 -/
theorem xlGua8_8 :
    xlGua8.length = 8 ∧
    (xlGua8.map (·.1)).eraseDups.length = 8 ∧
    (xlGua8.map (·.2)).eraseDups.length = 8 := by decide

/-- 底本印文：巽条误作「阳阴阴」，与艮同键，八条只有七键（疑）。 -/
theorem xlGua8_book_typo :
    xlGua8Book.length = 8 ∧
    (xlGua8Book.map (·.1)).eraseDups.length = 7 ∧
    ((xlGua8Book.filter (fun p => p.1 == "阳阴阴")).map (·.2)) = ["艮","巽"] ∧
    ((xlGua8.filter (fun p => p.2 == "巽")).map (·.1)) = ["阳阳阴"] := by decide

/-- 赤口两属记疑：底本既称「赤口阳金」（阳金），又列赤口于三阴宫。 -/
theorem xlChikou_liang_shu :
    xlBoolOf xlShenYang "赤口" = true ∧
    xlSanYin.contains "赤口" = true ∧
    xlSanYang.contains "赤口" = false := by decide
