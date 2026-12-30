/-!
# 四柱 · 十天干十二生死历程（阳顺阴逆）

底本《四柱八字基础知识大全》第七章第二节「十天干的十二生死历程」及其总表；
同书第十一章第一节「禄」「羊刃」二表；第十五章第三节「羊刃」条（阴干羊刃改取帝旺之议）。

钉死命题：
1. 十二宫次序：长生、沐浴、冠带、临官、帝旺、衰、病、死、墓、绝、胎、养。
2. 十干长生位：甲亥、乙午、丙寅、丁酉、戊寅、己酉、庚巳、辛子、壬申、癸卯；
   五阳干（甲丙戊庚壬）顺行，五阴干（乙丁己辛癸）逆行——十干十二宫 120 格逐格合底本总表。
3. 五阳干长生落四生（寅申巳亥），五阴干长生落四正（子午卯酉）。
4. 临官即禄：十干临官之位与「甲禄寅、乙禄卯、丙戊禄巳、丁己禄午、庚禄申、辛禄酉、壬禄亥、癸禄子」全同。
5. 帝旺即羊刃（底本第十五章改定之说明）：甲卯、乙寅、丙午、丁巳、戊午、己巳、庚酉、辛申、壬子、癸亥。
6. 《星平会海》旧诀「禄前一辰为羊刃」于阳干恰为帝旺，于阴干落冠带——故旧诀五阴干（乙辰、丁未、
   己未、辛戌、癸丑）非帝旺，底本改从帝旺，与「阳顺阴逆」自洽（记入疑点）。
7. 五行长生（火寅、金巳、水土申、木亥）只取阳干；十干之「土」戊长生于寅（火土同宫）、
   己长生于酉，与五行「水土同宫申」不合，两说并存（记入疑点）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace SiZhuChangSheng

/-- 十二宫名（0 长生 … 11 养）。 -/
def gongName : Nat → String
  | 0 => "长生" | 1 => "沐浴" | 2 => "冠带" | 3 => "临官" | 4 => "帝旺" | 5 => "衰"
  | 6 => "病" | 7 => "死" | 8 => "墓" | 9 => "绝" | 10 => "胎" | 11 => "养" | _ => ""

/-- 十二宫名表。 -/
def gongNames : List String :=
  ["长生","沐浴","冠带","临官","帝旺","衰","病","死","墓","绝","胎","养"]

/-- 天干长生位（地支码 0 子 … 11 亥）：甲亥、乙午、丙寅、丁酉、戊寅、己酉、庚巳、辛子、壬申、癸卯。 -/
def changShengStart : List Nat := [11, 6, 2, 9, 2, 9, 5, 0, 8, 3]

/-- 阳干（甲丙戊庚壬，偶数位）顺行；阴干逆行。 -/
def isYang (g : Nat) : Bool := g % 2 == 0

/-- 某干某支所值之宫（0..11）。 -/
def gongOf (g b : Nat) : Nat :=
  let s := changShengStart.getD g 0
  if isYang g then (b + 12 - s) % 12 else (s + 12 - b) % 12

/-- 底本总表（行序 长生…养；列序 甲…癸）逐行抄录。 -/
def bookTable : List (List String) :=
  [ ["长生","亥","午","寅","酉","寅","酉","巳","子","申","卯"],
    ["沐浴","子","巳","卯","申","卯","申","午","亥","酉","寅"],
    ["冠带","丑","辰","辰","未","辰","未","未","戌","戌","丑"],
    ["临官","寅","卯","巳","午","巳","午","申","酉","亥","子"],
    ["帝旺","卯","寅","午","巳","午","巳","酉","申","子","亥"],
    ["衰",  "辰","丑","未","辰","未","辰","戌","未","丑","戌"],
    ["病",  "巳","子","申","卯","申","卯","亥","午","寅","酉"],
    ["死",  "午","亥","酉","寅","酉","寅","子","巳","卯","申"],
    ["墓",  "未","戌","戌","丑","戌","丑","丑","辰","辰","未"],
    ["绝",  "申","酉","亥","子","亥","子","寅","卯","巳","午"],
    ["胎",  "酉","申","子","亥","子","亥","卯","寅","午","巳"],
    ["养",  "戌","未","丑","戌","丑","戌","辰","丑","未","辰"] ]

/-- 支名表。 -/
def zhiNames : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 宫名按宫序（0..11）。 -/
theorem gongName_table :
    ((List.range 12).map gongName) == gongNames := by decide

/-- 十干十二宫全表与底本总表全同：按宫序取十干所值之支，逐行合。 -/
theorem changSheng_book :
    ((List.range 12).map (fun k =>
      gongName k :: (List.range 10).map (fun g =>
        zhiNames.getD ((changShengStart.getD g 0 + (if isYang g then k else (12 - k) % 12)) % 12) "")))
    == bookTable := by decide

/-- 长生位表逐干合书：甲亥、乙午、丙寅、丁酉、戊寅、己酉、庚巳、辛子、壬申、癸卯。 -/
theorem changShengStart_table :
    (changShengStart.map (fun b => zhiNames.getD b "")) ==
      ["亥","午","寅","酉","寅","酉","巳","子","申","卯"] := by decide

/-- 五阳干长生落四生（寅申巳亥），五阴干长生落四正（子午卯酉）。 -/
theorem yin_yang_changSheng :
    ((List.range 10).map (fun g =>
      let s := changShengStart.getD g 0
      if isYang g then (s == 2 || s == 5 || s == 8 || s == 11)
      else (s == 0 || s == 3 || s == 6 || s == 9))).all (· == true) = true := by decide

/-- 每干十二支所值十二宫互异（十二支一周恰走遍十二宫）。 -/
theorem gong_bijection :
    ((List.range 10).map (fun g =>
      (((List.range 12).map (fun b => gongOf g b)).eraseDups.length == 12))).all (· == true) = true := by decide

/-- 十干禄位（支码）：甲寅2、乙卯3、丙巳5、丁午6、戊巳5、己午6、庚申8、辛酉9、壬亥11、癸子0。 -/
def luZhi : List Nat := [2, 3, 5, 6, 5, 6, 8, 9, 11, 0]

/-- 禄即临官：十干禄位所在之宫必为临官（第 3 宫）。 -/
theorem lu_is_linGuan :
    ((List.range 10).map (fun g => gongOf g (luZhi.getD g 0) == 3)).all (· == true) = true := by decide

/-- 十干羊刃（底本第十五章改定）：甲卯3、乙寅2、丙午6、丁巳5、戊午6、己巳5、庚酉9、辛申8、壬子0、癸亥11。 -/
def renZhi : List Nat := [3, 2, 6, 5, 6, 5, 9, 8, 0, 11]

/-- 羊刃即帝旺：十干羊刃所在之宫必为帝旺（第 4 宫）。 -/
theorem ren_is_diWang :
    ((List.range 10).map (fun g => gongOf g (renZhi.getD g 0) == 4)).all (· == true) = true := by decide

/-- 《星平会海》旧诀「禄前一辰为羊刃」：阳干恰是帝旺，阴干落冠带（第 2 宫）——旧诀五阴干非帝旺。 -/
theorem jiuJue_ren :
    ((List.range 10).map (fun g =>
      let pos := (luZhi.getD g 0 + 1) % 12
      if isYang g then gongOf g pos == 4 else gongOf g pos == 2)).all (· == true) = true := by decide

/-- 五行长生只取阳干：木甲亥、火丙寅、金庚巳、水壬申。 -/
theorem wuxing_changSheng :
    changShengStart.getD 0 0 == 11 ∧ changShengStart.getD 2 0 == 2 ∧
    changShengStart.getD 6 0 == 5 ∧ changShengStart.getD 8 0 == 8 := by decide

/-- 土之两说：五行「水土同宫申」以壬（申8）为则，而十干戊长生于寅（2）、己长生于酉（9），
    火土同宫，与水土同宫不合。 -/
theorem tu_two_shuo :
    changShengStart.getD 8 0 == 8 ∧ changShengStart.getD 4 0 == 2 ∧ changShengStart.getD 5 0 == 9 := by decide

/-- 四正（子午卯酉）为五阴干长生，四生（寅申巳亥）为五阳干长生。 -/
theorem siZheng_siSheng :
    (changShengStart.getD 1 0 == 6) ∧ (changShengStart.getD 3 0 == 9) ∧
    (changShengStart.getD 5 0 == 9) ∧ (changShengStart.getD 7 0 == 0) ∧
    (changShengStart.getD 9 0 == 3) := by decide

/-- 别名：沐浴亦称咸池、临官亦称禄、帝旺亦称羊刃、墓亦称库。 -/
def gongAlias : List (String × String) :=
  [("沐浴","咸池"),("临官","禄"),("帝旺","羊刃"),("墓","库")]

theorem gongAlias_four :
    gongAlias.length = 4 ∧ (gongAlias.map (·.2)).eraseDups.length = 4 := by decide

end SiZhuChangSheng
