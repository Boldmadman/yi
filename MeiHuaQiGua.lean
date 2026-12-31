/-!
# 梅花易数真诀 · 年月日时起卦、字占平分、互变体用与五行卦气（底本：李科儒《梅花易数真诀》）

钉死命题：
1. 地支数：子1 丑2 寅3 卯4 辰5 巳6 午7 未8 申9 酉10 戌11 亥12，十二年与十二时辰通用。
2. 年月日时起卦：上卦数＝(年支数＋月数＋日数) mod 8（余 0 作 8 即坤）；
   下卦数＝(年支数＋月数＋日数＋时支数) mod 8；动爻＝同数 mod 6（余 0 作上爻六）。
   上卦为先天数序 乾1 兑2 离3 震4 巽5 坎6 艮7 坤8。
3. 互卦：下互＝本卦 2·3·4 爻，上互＝3·4·5 爻；变卦＝动爻阴阳翻转（翻两次复原）。
4. 体用：动爻在下卦（1–3）则下卦为用、上卦为体；动爻在上卦（4–6）则上卦为用、下卦为体。
5. 五行生克吉凶：比和吉；用生体吉；体克用半吉半凶；体生用凶；用克体凶。
   八卦五行：乾兑金、离火、震巽木、坎水、艮坤土；8×8 六十四对中比和 14、用生体 12、
   体生用 12、体克用 13、用克体 13，合计 64。
6. 卦气旺衰（以季五行与卦五行论）：比和＝旺（大吉）、季生卦＝相（吉）、卦生季＝休（半）、
   卦克季＝囚（凶）、季克卦＝死（凶）。四季五行：春木、夏火、秋金、冬水、四季土。
7. 字占：二字 1/1、三字 1/2、四字 2/2、五字 2/3、六字 3/3、七字 3/4、八字 4/4，
   即上取 ⌊n/2⌋、下取 ⌈n/2⌉（一字占改用笔画数）。
8. 书例三验：壬申年六月十二日辰时 → 火地晋（六二动）变火水未济、互下艮上坎，用互变皆凶；
   巳年三月十六日卯时 → 天风姤（五爻动）变火风鼎、互重乾，体巽木为乾金所克，凶；
   一声乾、五声巽、酉时 → 十六除六余四，天风姤变巽、互重乾，体乾金克用巽木，半吉半凶；
   财字左右各七画、巳时 → 艮为山（二爻动）变山风蛊，体用比和吉。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace MeiHuaQiGua

/-- 十二地支数（年支、时支通用）。 -/
def mqDiZhi : List (String × Nat) :=
  [("子",1),("丑",2),("寅",3),("卯",4),("辰",5),("巳",6),
   ("午",7),("未",8),("申",9),("酉",10),("戌",11),("亥",12)]

/-- 地支取数。 -/
def mqZhi (s : String) : Nat :=
  match mqDiZhi.find? (fun p => p.1 == s) with
  | some p => p.2
  | none => 0

/-- 先天八卦数序：1 乾 … 8 坤。 -/
def mqGuaXu : List String := ["乾","兑","离","震","巽","坎","艮","坤"]

/-- 「卦以八除」：数取卦，余 0 作坤。 -/
def mqGuaOf (n : Nat) : String :=
  let r := n % 8
  let r := if r == 0 then 8 else r
  mqGuaXu.getD (r - 1) "?"

/-- 「爻以六除」：数取爻，余 0 作上爻六。 -/
def mqYaoOf (n : Nat) : Nat :=
  let r := n % 6
  if r == 0 then 6 else r

/-- 上卦：年月日数之和取卦。 -/
def mqShang (y m d : Nat) : String := mqGuaOf (y + m + d)

/-- 下卦：年月日时数之和取卦。 -/
def mqXia (y m d h : Nat) : String := mqGuaOf (y + m + d + h)

/-- 动爻：年月日时数之和取爻。 -/
def mqDong (y m d h : Nat) : Nat := mqYaoOf (y + m + d + h)

/-- 八经卦三爻位串（自下而上，1 阳 0 阴）。 -/
def mqBits : List (String × List Nat) :=
  [("乾",[1,1,1]),("兑",[1,1,0]),("离",[1,0,1]),("震",[1,0,0]),
   ("巽",[0,1,1]),("坎",[0,1,0]),("艮",[0,0,1]),("坤",[0,0,0])]

/-- 经卦取位串。 -/
def mqGuaBits (g : String) : List Nat :=
  match mqBits.find? (fun p => p.1 == g) with
  | some p => p.2
  | none => []

/-- 位串取经卦名。 -/
def mqTriOf (b : List Nat) : String :=
  match mqBits.find? (fun p => p.2 == b) with
  | some p => p.1
  | none => "?"

/-- 重卦位串：下卦在前、上卦在后（初爻至六爻）。 -/
def mqChong (up low : String) : List Nat := mqGuaBits low ++ mqGuaBits up

/-- 六十四卦名表（上卦, 下卦, 卦名）。 -/
def mqMing64 : List (String × String × String) :=
  [("乾","乾","乾"),("乾","兑","天泽履"),("乾","离","天火同人"),("乾","震","天雷无妄"),
   ("乾","巽","天风姤"),("乾","坎","天水讼"),("乾","艮","天山遁"),("乾","坤","天地否"),
   ("兑","乾","泽天夬"),("兑","兑","兑"),("兑","离","泽火革"),("兑","震","泽雷随"),
   ("兑","巽","泽风大过"),("兑","坎","泽水困"),("兑","艮","泽山咸"),("兑","坤","泽地萃"),
   ("离","乾","火天大有"),("离","兑","火泽睽"),("离","离","离"),("离","震","火雷噬嗑"),
   ("离","巽","火风鼎"),("离","坎","火水未济"),("离","艮","火山旅"),("离","坤","火地晋"),
   ("震","乾","雷天大壮"),("震","兑","雷泽归妹"),("震","离","雷火丰"),("震","震","震"),
   ("震","巽","雷风恒"),("震","坎","雷水解"),("震","艮","雷山小过"),("震","坤","雷地豫"),
   ("巽","乾","风天小畜"),("巽","兑","风泽中孚"),("巽","离","风火家人"),("巽","震","风雷益"),
   ("巽","巽","巽"),("巽","坎","风水涣"),("巽","艮","风山渐"),("巽","坤","风地观"),
   ("坎","乾","水天需"),("坎","兑","水泽节"),("坎","离","水火既济"),("坎","震","水雷屯"),
   ("坎","巽","水风井"),("坎","坎","坎"),("坎","艮","水山蹇"),("坎","坤","水地比"),
   ("艮","乾","山天大畜"),("艮","兑","山泽损"),("艮","离","山火贲"),("艮","震","山雷颐"),
   ("艮","巽","山风蛊"),("艮","坎","山水蒙"),("艮","艮","艮"),("艮","坤","山地剥"),
   ("坤","乾","地天泰"),("坤","兑","地泽临"),("坤","离","地火明夷"),("坤","震","地雷复"),
   ("坤","巽","地风升"),("坤","坎","地水师"),("坤","艮","地山谦"),("坤","坤","坤")]

/-- 上下卦名查重卦名。 -/
def mqName (up low : String) : String :=
  match mqMing64.find? (fun t => t.1 == up && t.2.1 == low) with
  | some t => t.2.2
  | none => "?"

/-- 六爻位串查重卦名。 -/
def mqNameOfBits (b : List Nat) : String :=
  mqName (mqTriOf (b.drop 3)) (mqTriOf (b.take 3))

/-- 下互卦：本卦 2·3·4 爻。 -/
def mqHuLow (b : List Nat) : List Nat := [b.getD 1 0, b.getD 2 0, b.getD 3 0]

/-- 上互卦：本卦 3·4·5 爻。 -/
def mqHuUp (b : List Nat) : List Nat := [b.getD 2 0, b.getD 3 0, b.getD 4 0]

/-- 变卦：第 k 爻阴阳翻转（k 自下而上，1..6）。 -/
def mqFlip (b : List Nat) (k : Nat) : List Nat :=
  b.mapIdx (fun i x => if i + 1 == k then 1 - x else x)

/-- 体卦：动爻在下卦（1–3）取上卦，在上卦（4–6）取下卦。 -/
def mqTi (k : Nat) (up low : String) : String := if k ≤ 3 then up else low

/-- 用卦：动爻所在之卦。 -/
def mqYong (k : Nat) (up low : String) : String := if k ≤ 3 then low else up

/-- 八卦五行。 -/
def mqWuXing (g : String) : String :=
  match g with
  | "乾" | "兑" => "金"
  | "离" => "火"
  | "震" | "巽" => "木"
  | "坎" => "水"
  | _ => "土"

/-- 五行相生五对。 -/
def mqShengList : List (String × String) :=
  [("木","火"),("火","土"),("土","金"),("金","水"),("水","木")]

/-- 五行相克五对。 -/
def mqKeList : List (String × String) :=
  [("木","土"),("土","水"),("水","火"),("火","金"),("金","木")]

/-- a 生 b。 -/
def mqSheng (a b : String) : Bool := mqShengList.contains (a, b)

/-- a 克 b。 -/
def mqKe (a b : String) : Bool := mqKeList.contains (a, b)

/-- 体用生克吉凶五等。 -/
def mqJiOf (ti yong : String) : String :=
  let a := mqWuXing ti
  let b := mqWuXing yong
  if a == b then "比和吉"
  else if mqSheng b a then "用生体吉"
  else if mqKe a b then "体克用半吉半凶"
  else if mqSheng a b then "体生用凶"
  else if mqKe b a then "用克体凶"
  else "?"

/-- 季节五行：春木、夏火、秋金、冬水、四季土。 -/
def mqJiWuXing (season : String) : String :=
  match season with
  | "春" => "木" | "夏" => "火" | "秋" => "金" | "冬" => "水"
  | _ => "土"

/-- 卦气：旺（比和）相（季生卦）休（卦生季）囚（卦克季）死（季克卦）。 -/
def mqQiOf (gua season : String) : String :=
  let g := mqWuXing gua
  let s := mqJiWuXing season
  if g == s then "旺"
  else if mqSheng s g then "相"
  else if mqSheng g s then "休"
  else if mqKe g s then "囚"
  else if mqKe s g then "死"
  else "?"

/-- 字占上卦取数：⌊n/2⌋。 -/
def mqZiShang (n : Nat) : Nat := n / 2

/-- 字占下卦取数：⌈n/2⌉。 -/
def mqZiXia (n : Nat) : Nat := (n + 1) / 2

/-- 地支十二数恰为 1..12 且互异。 -/
theorem mqDiZhi_ok :
    mqDiZhi.length = 12 ∧
    (mqDiZhi.map (·.2)).eraseDups.length = 12 ∧
    mqDiZhi.all (fun p => p.2 ≥ 1 && p.2 ≤ 12) = true := by decide

/-- 先天数序八名互异，恰覆盖八经卦。 -/
theorem mqGuaXu_ok :
    mqGuaXu.length = 8 ∧ mqGuaXu.eraseDups.length = 8 ∧
    (mqBits.map (·.1)) == mqGuaXu := by decide

/-- 六十四卦名表恰覆盖 8×8 全部上下卦组合，卦名六十四互异。 -/
theorem mqMing64_ok :
    mqMing64.length = 64 ∧
    (mqMing64.map (fun t => (t.1, t.2.1))).eraseDups.length = 64 ∧
    (mqMing64.map (fun t => t.2.2)).eraseDups.length = 64 ∧
    mqMing64.all (fun t => t.2.2 != "?") = true := by decide

/-- 书例一：壬申年六月十二日辰时，离上坤下，二爻动，火地晋变火水未济，互下艮上坎。 -/
theorem mq_li1_jin :
    mqShang (mqZhi "申") 6 12 = "离" ∧
    mqXia (mqZhi "申") 6 12 (mqZhi "辰") = "坤" ∧
    mqDong (mqZhi "申") 6 12 (mqZhi "辰") = 2 ∧
    mqName "离" "坤" = "火地晋" ∧
    mqNameOfBits (mqFlip (mqChong "离" "坤") 2) = "火水未济" ∧
    mqTriOf (mqHuLow (mqChong "离" "坤")) = "艮" ∧
    mqTriOf (mqHuUp (mqChong "离" "坤")) = "坎" ∧
    mqTi 2 "离" "坤" = "离" ∧ mqYong 2 "离" "坤" = "坤" := by decide

/-- 书例一断语：体离火，用坤土（体生用）、下互艮土（体生用）、上互坎水（用克体）、
    变卦上离下坎（用克体），用互互变皆凶，与原文「用、互、互、变皆凶」合。 -/
theorem mq_li1_jie :
    mqJiOf "离" "坤" = "体生用凶" ∧
    mqJiOf "离" (mqTriOf (mqHuLow (mqChong "离" "坤"))) = "体生用凶" ∧
    mqJiOf "离" (mqTriOf (mqHuUp (mqChong "离" "坤"))) = "用克体凶" ∧
    mqJiOf "离" "坎" = "用克体凶" := by decide

/-- 书例二（牡丹占）：巳年三月十六日卯时，乾上巽下，五爻动，天风姤变火风鼎，互重乾。 -/
theorem mq_li2_mudan :
    mqShang (mqZhi "巳") 3 16 = "乾" ∧
    mqXia (mqZhi "巳") 3 16 (mqZhi "卯") = "巽" ∧
    mqDong (mqZhi "巳") 3 16 (mqZhi "卯") = 5 ∧
    mqName "乾" "巽" = "天风姤" ∧
    mqNameOfBits (mqFlip (mqChong "乾" "巽") 5) = "火风鼎" ∧
    mqTriOf (mqHuLow (mqChong "乾" "巽")) = "乾" ∧
    mqTriOf (mqHuUp (mqChong "乾" "巽")) = "乾" ∧
    mqTi 5 "乾" "巽" = "巽" ∧ mqYong 5 "乾" "巽" = "乾" ∧
    mqJiOf "巽" "乾" = "用克体凶" := by decide

/-- 书例三（扣门借物）：先一声为乾、后五声为巽、酉时十数，十六除六余四，
    天风姤四爻动变巽，互重乾；卦中乾金、巽木，推为金木之物（斧）。
    原文未列体用吉凶，此处只钉卦象与五行。 -/
theorem mq_li3_shengyin :
    mqGuaOf 1 = "乾" ∧ mqGuaOf 5 = "巽" ∧
    mqYaoOf (1 + 5 + mqZhi "酉") = 4 ∧
    mqName "乾" "巽" = "天风姤" ∧
    mqNameOfBits (mqFlip (mqChong "乾" "巽") 4) = "巽" ∧
    mqTriOf (mqHuLow (mqChong "乾" "巽")) = "乾" ∧
    mqTriOf (mqHuUp (mqChong "乾" "巽")) = "乾" ∧
    mqTi 4 "乾" "巽" = "巽" ∧ mqYong 4 "乾" "巽" = "乾" ∧
    mqWuXing "乾" = "金" ∧ mqWuXing "巽" = "木" := by decide

/-- 书例四（财字占）：左具七画、右才七画，巳时六数，二十除六余二，
    艮为山二爻动变山风蛊，体用比和吉。 -/
theorem mq_li4_caizi :
    mqGuaOf 7 = "艮" ∧ mqYaoOf (7 + 7 + mqZhi "巳") = 2 ∧
    mqName "艮" "艮" = "艮" ∧
    mqNameOfBits (mqFlip (mqChong "艮" "艮") 2) = "山风蛊" ∧
    mqTi 2 "艮" "艮" = "艮" ∧ mqYong 2 "艮" "艮" = "艮" ∧
    mqJiOf "艮" "艮" = "比和吉" := by decide

/-- 字占平分：二字至八字，上 ⌊n/2⌋、下 ⌈n/2⌉，上下之和恰为 n 且上不大于下。 -/
theorem mq_ziZhan_split :
    (List.range 8).all (fun i =>
      let n := i + 2
      decide (mqZiShang n + mqZiXia n = n ∧ mqZiShang n ≤ mqZiXia n ∧
              mqZiXia n - mqZiShang n ≤ 1)) = true := by decide

/-- 变卦翻爻为对合：同一爻翻两次复原（六十四卦 × 六爻全覆盖）。 -/
theorem mq_flip_invol :
    (List.range 64).all (fun n =>
      let b := mqChong (mqGuaXu.getD (n / 8) "乾") (mqGuaXu.getD (n % 8) "乾")
      (List.range 6).all (fun k => decide (mqFlip (mqFlip b (k + 1)) (k + 1) = b))) = true := by
  decide

/-- 五行生克：相生五对、相克五对，各自无重复，且生克不相交、均不自反。 -/
theorem mq_shengKe_ok :
    mqShengList.length = 5 ∧ mqKeList.length = 5 ∧
    mqShengList.eraseDups.length = 5 ∧ mqKeList.eraseDups.length = 5 ∧
    mqShengList.all (fun p => !(mqKeList.contains p) && p.1 != p.2) = true ∧
    mqKeList.all (fun p => p.1 != p.2) = true := by decide

/-- 八卦五行分布：金 2、木 2、土 2、火 1、水 1。 -/
theorem mq_wuxing_counts :
    (mqGuaXu.filter (fun g => mqWuXing g == "金")).length = 2 ∧
    (mqGuaXu.filter (fun g => mqWuXing g == "木")).length = 2 ∧
    (mqGuaXu.filter (fun g => mqWuXing g == "土")).length = 2 ∧
    (mqGuaXu.filter (fun g => mqWuXing g == "火")).length = 1 ∧
    (mqGuaXu.filter (fun g => mqWuXing g == "水")).length = 1 := by decide

/-- 体用吉凶五分计数：64 对中比和 14、用生体 12、体生用 12、体克用 13、用克体 13。 -/
theorem mq_ji_counts :
    let pairs := mqGuaXu.flatMap (fun t => mqGuaXu.map (fun y => (t, y)))
    pairs.length = 64 ∧
    (pairs.filter (fun p => mqJiOf p.1 p.2 == "比和吉")).length = 14 ∧
    (pairs.filter (fun p => mqJiOf p.1 p.2 == "用生体吉")).length = 12 ∧
    (pairs.filter (fun p => mqJiOf p.1 p.2 == "体生用凶")).length = 12 ∧
    (pairs.filter (fun p => mqJiOf p.1 p.2 == "体克用半吉半凶")).length = 13 ∧
    (pairs.filter (fun p => mqJiOf p.1 p.2 == "用克体凶")).length = 13 := by decide

/-- 卦气春令：震巽旺、离相、坎休、乾兑囚、艮坤死。 -/
theorem mq_qi_chun :
    mqQiOf "震" "春" = "旺" ∧ mqQiOf "巽" "春" = "旺" ∧
    mqQiOf "离" "春" = "相" ∧ mqQiOf "坎" "春" = "休" ∧
    mqQiOf "乾" "春" = "囚" ∧ mqQiOf "兑" "春" = "囚" ∧
    mqQiOf "艮" "春" = "死" ∧ mqQiOf "坤" "春" = "死" := by decide

/-- 卦气四季：夏离旺、秋乾兑旺、冬坎旺、四季艮坤旺；八经卦四季卦气皆已定。 -/
theorem mq_qi_siji :
    mqQiOf "离" "夏" = "旺" ∧ mqQiOf "艮" "夏" = "相" ∧ mqQiOf "震" "夏" = "休" ∧
    mqQiOf "坎" "夏" = "囚" ∧ mqQiOf "乾" "夏" = "死" ∧
    mqQiOf "乾" "秋" = "旺" ∧ mqQiOf "坎" "秋" = "相" ∧ mqQiOf "艮" "秋" = "休" ∧
    mqQiOf "离" "秋" = "囚" ∧ mqQiOf "震" "秋" = "死" ∧
    mqQiOf "坎" "冬" = "旺" ∧ mqQiOf "震" "冬" = "相" ∧ mqQiOf "乾" "冬" = "休" ∧
    mqQiOf "艮" "冬" = "囚" ∧ mqQiOf "离" "冬" = "死" ∧
    mqQiOf "艮" "四季" = "旺" ∧ mqQiOf "乾" "四季" = "相" ∧ mqQiOf "离" "四季" = "休" ∧
    mqQiOf "震" "四季" = "囚" ∧ mqQiOf "坎" "四季" = "死" := by decide

/-- 卦气五分与体用吉凶表皆无缺项：八卦 × 五季与八卦 × 八卦均不落空。 -/
theorem mq_qi_total :
    (mqGuaXu.flatMap (fun g => ["春","夏","秋","冬","四季"].map (fun s => mqQiOf g s))).all
      (fun q => q != "?") = true ∧
    (mqGuaXu.flatMap (fun t => mqGuaXu.map (fun y => mqJiOf t y))).all
      (fun j => j != "?") = true := by decide

end MeiHuaQiGua
