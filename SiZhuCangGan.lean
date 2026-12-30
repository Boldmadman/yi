/-!
# 四柱 · 支藏人元、十神定名与四时旺衰

底本《四柱八字基础知识大全》（846 页合订本，文字层 96 万字）
  · 第八章第一节「支藏人元」：子癸、丑己辛癸、寅甲丙戊、卯乙、辰戊癸乙、巳丙庚戊、
    午丁己、未己乙丁、申庚壬戊、酉辛、戌戊丁辛、亥壬甲；势力 60/25/15（午 70/30、亥 70/30、四正 100）
  · 第八章第二节「四时五行旺衰」：春木旺火相土死金囚水休 …
  · 第十一章第一节「日干生克定六神名称」：十神 10×10 表
  · 第十一章第一节「阴阳生克」：阳生阴、阴生阳为正印，阳同阳、阴同阴为比肩 …

钉死命题：
1. 十神 10×10 表（一百格）逐格与底本表全同：以「日干五行 + 阴阳」定名。
2. 十神五组各二：同我比劫、我生食伤、我克才财、克我官杀、生我印枭；每干十神十名互异（双射）。
3. 支藏人元十二支：本气/中气/余气，势力合计各 100；一干者三（子卯酉）、二干者二（午亥）、
   三干者七（寅辰巳未申戌丑）；本气之五行必与地支五行同。
4. 四时旺衰：当令者旺、我生者相、我克者死、克我者囚、生我者休——五字诀逐格复出底本
   「春木旺火相土死金囚水休」等五行（四季土同法），每季恰一旺一相一休一囚一死。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace SiZhuCangGan

/-- 天干名：0 甲 … 9 癸。 -/
def ganNames : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 地支名：0 子 … 11 亥。 -/
def zhiNames : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 天干五行：0 木 1 火 2 土 3 金 4 水（相生即 +1 mod 5，相克即 +2 mod 5）。 -/
def ganWx : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2
  | 5 => 2 | 6 => 3 | 7 => 3 | 8 => 4 | 9 => 4 | _ => 99

/-- 天干阴阳：阳干为甲丙戊庚壬（偶数位）。 -/
def ganYang (g : Nat) : Bool := g % 2 == 0

/-- 地支五行：子水、丑土、寅木、卯木、辰土、巳火、午火、未土、申金、酉金、戌土、亥水。 -/
def zhiWx : Nat → Nat
  | 0 => 4 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 1
  | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 3 | 10 => 2 | 11 => 4 | _ => 99

/-- 十神定名：日干 `ri` 与所论之干 `tgt`。
    同我→比肩/劫财；我生→食神/伤官；我克→偏财/正财；克我→七杀/正官；生我→偏印/正印；
    阴阳相同取「比、食、偏、七、偏」，阴阳相异取「劫、伤、正、正、正」。 -/
def shiShen (ri tgt : Nat) : String :=
  let rw := ganWx ri
  let tw := ganWx tgt
  let same := ganYang ri == ganYang tgt
  if rw == tw then (if same then "比肩" else "劫财")
  else if (rw + 1) % 5 == tw then (if same then "食神" else "伤官")
  else if (rw + 2) % 5 == tw then (if same then "偏财" else "正财")
  else if (tw + 2) % 5 == rw then (if same then "七杀" else "正官")
  else (if same then "偏印" else "正印")

/-- 十神全表：行＝日主（甲…癸），列＝所论之干（甲…癸）。 -/
def shiShenTable : List (List String) :=
  (List.range 10).map (fun r => (List.range 10).map (fun c => shiShen r c))

/-- 底本第十一章第一节「十干日主的六神对应名称综合表」（逐行抄录）。 -/
def shiShenBook : List (List String) :=
  [ ["比肩","劫财","食神","伤官","偏财","正财","七杀","正官","偏印","正印"],
    ["劫财","比肩","伤官","食神","正财","偏财","正官","七杀","正印","偏印"],
    ["偏印","正印","比肩","劫财","食神","伤官","偏财","正财","七杀","正官"],
    ["正印","偏印","劫财","比肩","伤官","食神","正财","偏财","正官","七杀"],
    ["七杀","正官","偏印","正印","比肩","劫财","食神","伤官","偏财","正财"],
    ["正官","七杀","正印","偏印","劫财","比肩","伤官","食神","正财","偏财"],
    ["偏财","正财","七杀","正官","偏印","正印","比肩","劫财","食神","伤官"],
    ["正财","偏财","正官","七杀","正印","偏印","劫财","比肩","伤官","食神"],
    ["食神","伤官","偏财","正财","七杀","正官","偏印","正印","比肩","劫财"],
    ["伤官","食神","正财","偏财","正官","七杀","正印","偏印","劫财","比肩"] ]

/-- 十神表一百格逐格合于底本表。 -/
theorem shiShen_table :
    shiShenTable == shiShenBook := by decide

/-- 每干十神十名互异：日主一列恰是十个不同名目（双射）。 -/
def allDistinct (l : List String) : Bool := l.eraseDups.length == l.length

theorem shiShen_perm :
    ((List.range 10).map (fun r => allDistinct ((List.range 10).map (fun c => shiShen r c)))).all (· == true) = true := by decide

/-- 五组各二：同我、我生、我克、克我、生我，每类恰二名。 -/
def countOf (l : List String) (s : String) : Nat := l.count s

theorem shiShen_groups :
    ((List.range 10).map (fun r =>
      let row := (List.range 10).map (fun c => shiShen r c)
      (countOf row "比肩" + countOf row "劫财" == 2) &&
      (countOf row "食神" + countOf row "伤官" == 2) &&
      (countOf row "偏财" + countOf row "正财" == 2) &&
      (countOf row "七杀" + countOf row "正官" == 2) &&
      (countOf row "偏印" + countOf row "正印" == 2))).all (· == true) = true := by decide

/-- 比肩即同干自见：日主见本干必为比肩。 -/
theorem bijian_self :
    ((List.range 10).map (fun r => shiShen r r == "比肩")).all (· == true) = true := by decide

/-- 甲日主例（底本第十一章举例）：甲见甲比肩、乙劫财、丙食神、丁伤官、戊偏财、己正财、
    庚七杀、辛正官、壬偏印、癸正印。 -/
theorem jia_example :
    (List.range 10).map (fun c => shiShen 0 c) ==
      ["比肩","劫财","食神","伤官","偏财","正财","七杀","正官","偏印","正印"] := by decide

/-- 支藏人元（正字本）：地支 → ［（干，势力）］，本气居首。 -/
def cangGan : List (List (Nat × Nat)) :=
  [ [(9,100)],                    -- 子：癸
    [(5,60),(9,25),(7,15)],       -- 丑：己 癸 辛
    [(0,60),(2,25),(4,15)],       -- 寅：甲 丙 戊
    [(1,100)],                    -- 卯：乙
    [(4,60),(1,25),(9,15)],       -- 辰：戊 乙 癸
    [(2,60),(6,25),(4,15)],       -- 巳：丙 庚 戊
    [(3,70),(5,30)],              -- 午：丁 己
    [(5,60),(3,25),(1,15)],       -- 未：己 丁 乙
    [(6,60),(8,25),(4,15)],       -- 申：庚 壬 戊
    [(7,100)],                    -- 酉：辛
    [(4,60),(7,25),(3,15)],       -- 戌：戊 辛 丁
    [(8,70),(0,30)] ]             -- 亥：壬 甲

/-- 十二支藏干势力合计各 100。 -/
theorem cangGan_sum :
    (cangGan.map (fun l => ((l.map (·.2)).sum == 100))).all (· == true) = true := by decide

/-- 藏干支数分布：一干者三（子卯酉）、二干者二（午亥）、三干者七。 -/
theorem cangGan_shape :
    ((cangGan.map (·.length)).filter (· == 1)).length = 3 ∧
    ((cangGan.map (·.length)).filter (· == 2)).length = 2 ∧
    ((cangGan.map (·.length)).filter (· == 3)).length = 7 := by decide

/-- 藏干本气之五行与地支五行相合（十二支全验）。 -/
theorem cangGan_benqi :
    ((List.range 12).map (fun b =>
      match (cangGan.getD b []).head? with
      | some p => ganWx p.1 == zhiWx b
      | none => false)).all (· == true) = true := by decide

/-- 四正四支所藏独一干（子癸、卯乙、午丁己、酉辛）与长生歌诀「子宫癸水…卯宫乙木…酉宫辛金」合：
    子、卯、酉各一干，午兼丁己。 -/
theorem cangGan_sizheng :
    (cangGan.getD 0 []).map (·.1) == [9] ∧
    (cangGan.getD 3 []).map (·.1) == [1] ∧
    (cangGan.getD 6 []).map (·.1) == [3,5] ∧
    (cangGan.getD 9 []).map (·.1) == [7] := by decide

/-- 四时旺衰：以当令五行为准，旺＝当令、相＝我生、死＝我克、囚＝克我、休＝生我。 -/
def wangShuaiOf (dangLing : Nat) : List (Nat × String) :=
  (List.range 5).map (fun w =>
    (w, if w == dangLing then "旺"
        else if w == (dangLing + 1) % 5 then "相"
        else if w == (dangLing + 2) % 5 then "死"
        else if w == (dangLing + 3) % 5 then "囚"
        else "休"))

/-- 底本「四时五行旺衰表」（列序 木火土金水）：春、夏、秋、冬、季。 -/
def wangShuaiBook : List (List String) :=
  [ ["旺","相","死","囚","休"],   -- 春（木旺）
    ["休","旺","相","死","囚"],   -- 夏（火旺）
    ["死","囚","休","旺","相"],   -- 秋（金旺）
    ["相","死","囚","休","旺"],   -- 冬（水旺）
    ["囚","休","旺","相","死"] ]  -- 季（土旺）

/-- 四时旺衰五行次序：春木0、夏火1、秋金3、冬水4、季土2。 -/
def seasonDangLing : List Nat := [0, 1, 3, 4, 2]

/-- 五字诀逐季复出底本旺衰表（五季 × 五行全格）。 -/
theorem wangShuai_table :
    (seasonDangLing.map (fun w => (wangShuaiOf w).map (·.2))) == wangShuaiBook := by decide

/-- 每季恰一旺一相一休一囚一死。 -/
theorem wangShuai_perm :
    (seasonDangLing.map (fun w => allDistinct ((wangShuaiOf w).map (·.2)))).all (· == true) = true := by decide

/-- 春木例（底本直读）：木旺、火相、土死、金囚、水休。 -/
theorem chun_example :
    wangShuaiOf 0 == [(0,"旺"),(1,"相"),(2,"死"),(3,"囚"),(4,"休")] := by decide

/-- 十神相生五环（底本《四柱预测学入门》第六章第一节）：
    比劫生食伤、食伤生财、财生官杀、官杀生印、印生比劫。 -/
def shiShenRing : List (List String) :=
  [["比肩","劫财"],["食神","伤官"],["偏财","正财"],["七杀","正官"],["偏印","正印"]]

/-- 十神相生环恰五组，各组二名，组名互异。 -/
theorem shiShenRing_shape :
    shiShenRing.length = 5 ∧
    (shiShenRing.map (·.length)).all (· == 2) = true ∧
    (shiShenRing.map (·.head!)).eraseDups.length = 5 := by decide

end SiZhuCangGan
