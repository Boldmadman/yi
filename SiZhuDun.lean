/-!
# 四柱 · 五虎遁月、五鼠遁时、早子夜子与大运起运

底本《四柱八字基础知识大全》
  · 第九章第二节「五虎遁」：甲己丙作首，乙庚戊为头，丙辛寻庚起，丁壬壬位流，戊癸甲寅求
  · 第十章第一节 四例排八字、第三节 早子夜子（甲己早子甲子、夜子丙子 …）
  · 第十二章第二节「大运的排列及大运年龄之计算」：阳男阴女顺排、阴男阳女逆排；
    三日折一岁、一日折四月、一时辰折十天；四例起运岁数

钉死命题：
1. 五虎遁：寅月干＝2·(年干 mod 5)＋2 (mod 10)，十二月干顺行；十干十二支 120 格。
   其「寅月干」正是年干五合化神之母（化神之生我者），故曰「甲己丙作首」。
2. 五鼠遁：子时干＝2·(日干 mod 5) (mod 10)，十二时干顺行；十干十二支 120 格。
   五虎遁与五鼠遁同出一则：五虎遁寅月干＝五鼠遁子时干＋2 (mod 10)。
3. 夜子时干＝次日早子时干＝本日早子时干＋2 (mod 10)（底本「甲己日早子甲子、夜子丙子」等五条）。
4. 大运：阳年男、阴年女顺排；阴年男、阳年女逆排；自月柱起，每步进（退）一干支，各管十年。
5. 起运折算：三日＝一岁、一日＝四月、一时辰＝十天；日×4 月＋时×10 天，满三十天进一月、
   满十二月进一岁——底本四例（三岁七月、二十天、五岁三月二十天、十岁二十天）逐例复出。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace SiZhuDun

/-- 天干名：0 甲 … 9 癸。 -/
def ganNames : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 地支名：0 子 … 11 亥。 -/
def zhiNames : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 月序：0 寅 … 11 丑（正月建寅）。 -/
def yueZhi : List Nat := [2,3,4,5,6,7,8,9,10,11,0,1]

/-- 时序：0 子 … 11 亥。 -/
def shiZhi : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11]

/-- 五虎遁：年干 → 寅月天干。甲己丙(2)、乙庚戊(4)、丙辛庚(6)、丁壬壬(8)、戊癸甲(0)。 -/
def yinYueGan (yearGan : Nat) : Nat := (2 * (yearGan % 5) + 2) % 10

/-- 五虎遁：年干 + 月序（0 寅）→ 月干。 -/
def yueGan (yearGan m : Nat) : Nat := (yinYueGan yearGan + m) % 10

/-- 五虎遁十二月干支表（十行）。 -/
def yueTable : List (List String) :=
  (List.range 10).map (fun g => (List.range 12).map (fun m =>
    ganNames.getD (yueGan g m) "" ++ zhiNames.getD (yueZhi.getD m 0) ""))

/-- 底本五虎遁十二月表（甲年起丙寅，乙年起戊寅 …）。 -/
def yueBook : List (List String) :=
  [ ["丙寅","丁卯","戊辰","己巳","庚午","辛未","壬申","癸酉","甲戌","乙亥","丙子","丁丑"],
    ["戊寅","己卯","庚辰","辛巳","壬午","癸未","甲申","乙酉","丙戌","丁亥","戊子","己丑"],
    ["庚寅","辛卯","壬辰","癸巳","甲午","乙未","丙申","丁酉","戊戌","己亥","庚子","辛丑"],
    ["壬寅","癸卯","甲辰","乙巳","丙午","丁未","戊申","己酉","庚戌","辛亥","壬子","癸丑"],
    ["甲寅","乙卯","丙辰","丁巳","戊午","己未","庚申","辛酉","壬戌","癸亥","甲子","乙丑"],
    ["丙寅","丁卯","戊辰","己巳","庚午","辛未","壬申","癸酉","甲戌","乙亥","丙子","丁丑"],
    ["戊寅","己卯","庚辰","辛巳","壬午","癸未","甲申","乙酉","丙戌","丁亥","戊子","己丑"],
    ["庚寅","辛卯","壬辰","癸巳","甲午","乙未","丙申","丁酉","戊戌","己亥","庚子","辛丑"],
    ["壬寅","癸卯","甲辰","乙巳","丙午","丁未","戊申","己酉","庚戌","辛亥","壬子","癸丑"],
    ["甲寅","乙卯","丙辰","丁巳","戊午","己未","庚申","辛酉","壬戌","癸亥","甲子","乙丑"] ]

/-- 五虎遁十二月表 120 格全合底本。 -/
theorem yue_table : yueTable == yueBook := by decide

/-- 五虎遁歌五句：甲己丙作首、乙庚戊为头、丙辛寻庚起、丁壬壬位流、戊癸甲寅求。 -/
theorem yue_ge :
    (List.range 10).map yinYueGan == [2,4,6,8,0,2,4,6,8,0] := by decide

/-- 年干五合化神（五行码 0 木 1 火 2 土 3 金 4 水）：甲己土、乙庚金、丙辛水、丁壬木、戊癸火。 -/
def huaShen : List Nat := [2,3,4,0,1,2,3,4,0,1]

/-- 寅月干恰为化神之母（化神之生我者，其阳干）：故「甲己丙作首」——五虎遁即五合化神之反用。 -/
theorem yue_is_huashen_mu :
    ((List.range 10).map (fun g => yinYueGan g == 2 * ((huaShen.getD g 0 + 4) % 5))).all (· == true) = true := by decide

/-- 五鼠遁：日干 → 子时天干。甲己甲(0)、乙庚丙(2)、丙辛戊(4)、丁壬庚(6)、戊癸壬(8)。 -/
def ziShiGan (dayGan : Nat) : Nat := (2 * (dayGan % 5)) % 10

/-- 五鼠遁：日干 + 时序（0 子）→ 时干。 -/
def shiGan (dayGan h : Nat) : Nat := (ziShiGan dayGan + h) % 10

/-- 五鼠遁十二时干支表（十行）。 -/
def shiTable : List (List String) :=
  (List.range 10).map (fun g => (List.range 12).map (fun h =>
    ganNames.getD (shiGan g h) "" ++ zhiNames.getD (shiZhi.getD h 0) ""))

/-- 底本五鼠遁十二时表（甲日起甲子，乙日起丙子 …）。 -/
def shiBook : List (List String) :=
  [ ["甲子","乙丑","丙寅","丁卯","戊辰","己巳","庚午","辛未","壬申","癸酉","甲戌","乙亥"],
    ["丙子","丁丑","戊寅","己卯","庚辰","辛巳","壬午","癸未","甲申","乙酉","丙戌","丁亥"],
    ["戊子","己丑","庚寅","辛卯","壬辰","癸巳","甲午","乙未","丙申","丁酉","戊戌","己亥"],
    ["庚子","辛丑","壬寅","癸卯","甲辰","乙巳","丙午","丁未","戊申","己酉","庚戌","辛亥"],
    ["壬子","癸丑","甲寅","乙卯","丙辰","丁巳","戊午","己未","庚申","辛酉","壬戌","癸亥"],
    ["甲子","乙丑","丙寅","丁卯","戊辰","己巳","庚午","辛未","壬申","癸酉","甲戌","乙亥"],
    ["丙子","丁丑","戊寅","己卯","庚辰","辛巳","壬午","癸未","甲申","乙酉","丙戌","丁亥"],
    ["戊子","己丑","庚寅","辛卯","壬辰","癸巳","甲午","乙未","丙申","丁酉","戊戌","己亥"],
    ["庚子","辛丑","壬寅","癸卯","甲辰","乙巳","丙午","丁未","戊申","己酉","庚戌","辛亥"],
    ["壬子","癸丑","甲寅","乙卯","丙辰","丁巳","戊午","己未","庚申","辛酉","壬戌","癸亥"] ]

/-- 五鼠遁十二时表 120 格全合底本。 -/
theorem shi_table : shiTable == shiBook := by decide

/-- 五虎遁与五鼠遁同出一则：寅月干＝子时干＋2 (mod 10)。 -/
theorem yue_shi_tong_yuan :
    ((List.range 10).map (fun g => yinYueGan g == (ziShiGan g + 2) % 10)).all (· == true) = true := by decide

/-- 早子时干＝本日子时干；夜子时干＝次日早子时干＝本日早子时干＋2 (mod 10)。 -/
def yeZiGan (dayGan : Nat) : Nat := (ziShiGan ((dayGan + 1) % 10)) % 10

/-- 底本第三节五条：甲己日早子甲子夜子丙子；乙庚丙/戊；丙辛戊/庚；丁壬庚/壬；戊癸壬/甲。 -/
theorem zi_two_zi :
    ((List.range 5).map (fun k =>
      (ziShiGan k == ziShiGan (k + 5)) &&
      (yeZiGan k == (ziShiGan k + 2) % 10) &&
      (yeZiGan k == ziShiGan ((k + 1) % 10)))).all (· == true) = true := by decide

/-- 六十甲子：干 i mod 10、支 i mod 12。 -/
def jiaziGan (i : Nat) : Nat := i % 10
def jiaziZhi (i : Nat) : Nat := i % 12

/-- 干支（干 g、支 b）在六十甲子中之序位（须同阴阳）；闭式解。 -/
def jiaziIdx (g b : Nat) : Nat :=
  let d := (g + 10 - b) % 10
  let t := (d / 2) % 5
  (b + 12 * t) % 60

/-- 六十甲子闭式解合：六十对干支，序位之干、支恰为本身。 -/
theorem jiaziIdx_ok :
    ((List.range 60).map (fun i =>
      (jiaziIdx (jiaziGan i) (jiaziZhi i) == i) &&
      (jiaziGan (jiaziIdx (jiaziGan i) (jiaziZhi i)) == jiaziGan i) &&
      (jiaziZhi (jiaziIdx (jiaziGan i) (jiaziZhi i)) == jiaziZhi i))).all (· == true) = true := by decide

/-- 大运顺逆：阳年男、阴年女顺排（true）；阴年男、阳年女逆排（false）。 -/
def shunPai (yearGan : Nat) (male : Bool) : Bool := (yearGan % 2 == 0) == male

/-- 大运一步：自月柱序位进（顺）或退（逆）一位。 -/
def daYunStep (yue : Nat) (shun : Bool) (k : Nat) : Nat :=
  if shun then (yue + k) % 60 else (yue + 60 - k % 60) % 60

/-- 干支序位成字。 -/
def jiaziName (i : Nat) : String :=
  ganNames.getD (jiaziGan i) "" ++ zhiNames.getD (jiaziZhi i) ""

/-- 大运四步：自月柱起，顺排或逆排。 -/
def daYun4 (yue : Nat) (shun : Bool) : List String :=
  (List.range 4).map (fun k => jiaziName (daYunStep yue shun (k + 1)))

/-- 底本第十二章四例：月柱与大运四步（乙未／己酉／丁丑／乙卯）。 -/
theorem daYun_examples :
    daYun4 (jiaziIdx 1 7) (shunPai 2 true)  == ["丙申","丁酉","戊戌","己亥"] ∧
    daYun4 (jiaziIdx 5 9) (shunPai 3 false) == ["庚戌","辛亥","壬子","癸丑"] ∧
    daYun4 (jiaziIdx 3 1) (shunPai 1 true)  == ["丙子","乙亥","甲戌","癸酉"] ∧
    daYun4 (jiaziIdx 1 3) (shunPai 4 false) == ["甲寅","癸丑","壬子","辛亥"] := by decide

/-- 起运折算：日×4 月＋时×10 天；满 30 天进 1 月，满 12 月进 1 岁。返回（岁，月，日）。 -/
def qiYun (days hours : Nat) : Nat × Nat × Nat :=
  let months := days * 4 + (hours * 10) / 30
  let dd := (hours * 10) % 30
  (months / 12, months % 12, dd)

/-- 三日折一岁、一日折四月、一时辰折十天。 -/
theorem qiYun_rules :
    qiYun 3 0 == (1, 0, 0) ∧ qiYun 1 0 == (0, 4, 0) ∧ qiYun 0 1 == (0, 0, 10) := by decide

/-- 底本四例起运：十日九时→三岁七月；二时→二十天；十五日十一时→五岁三月二十天；三十日二时→十岁二十天。 -/
theorem qiYun_examples :
    qiYun 10 9 == (3, 7, 0) ∧ qiYun 0 2 == (0, 0, 20) ∧
    qiYun 15 11 == (5, 3, 20) ∧ qiYun 30 2 == (10, 0, 20) := by decide

/-- 底本排八字四例（丙子乙未辛亥壬辰／丁卯己酉丙子甲午／乙酉丁丑庚寅丁亥／戊戌乙卯壬子丁未）。 -/
theorem paZi_examples :
    (jiaziName (jiaziIdx 2 0) == "丙子" ∧ jiaziName (jiaziIdx (yueGan 2 5) (yueZhi.getD 5 0)) == "乙未" ∧
      jiaziName (jiaziIdx 7 11) == "辛亥" ∧ jiaziName (jiaziIdx (shiGan 7 4) 4) == "壬辰") ∧
    (jiaziName (jiaziIdx 3 3) == "丁卯" ∧ jiaziName (jiaziIdx (yueGan 3 7) (yueZhi.getD 7 0)) == "己酉" ∧
      jiaziName (jiaziIdx 2 0) == "丙子" ∧ jiaziName (jiaziIdx (shiGan 2 6) 6) == "甲午") ∧
    (jiaziName (jiaziIdx 1 9) == "乙酉" ∧ jiaziName (jiaziIdx 3 1) == "丁丑" ∧
      jiaziName (jiaziIdx 6 2) == "庚寅" ∧ jiaziName (jiaziIdx (shiGan 6 11) 11) == "丁亥") ∧
    (jiaziName (jiaziIdx 4 10) == "戊戌" ∧ jiaziName (jiaziIdx (yueGan 4 1) (yueZhi.getD 1 0)) == "乙卯" ∧
      jiaziName (jiaziIdx 8 0) == "壬子" ∧ jiaziName (jiaziIdx (shiGan 8 7) 7) == "丁未") := by decide

/-- 例三「乙酉年 丁丑月」与五虎遁不自洽：乙年丑月当为己丑（序 25），底本之丁丑（序 13）
    实为甲年丑月——系换年之后月干仍用旧年干甲（冬至换年说之破绽，入疑点清单）。 -/
theorem example3_yue_inconsistent :
    yueGan 1 11 == 5 ∧ jiaziIdx 3 1 == 13 ∧ jiaziIdx (yueGan 1 11) 1 == 25 ∧
    jiaziIdx (yueGan 0 11) 1 == 13 ∧ jiaziName 13 == "丁丑" ∧ jiaziName 25 == "己丑" := by decide

/-- 五合化神表（甲己土 … 戊癸火）与五虎遁起首同源：化神之母即寅月干。 -/
theorem huaShen_five :
    huaShen == [2,3,4,0,1,2,3,4,0,1] ∧ huaShen.getD 0 0 == huaShen.getD 5 0 := by decide

end SiZhuDun
