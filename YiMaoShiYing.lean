/-
  YiMaoShiYing.lean · 《易冒》世应章第八（兼成卦章八宫次序）
  底本：「八纯六世，八生十六之因也；三应，四生八之由也。重之为六，故世居六；
        不重则三，故应居三。」「自乾六世，姤一世，遁二世，否三世，观四世，剥五世，
        ……晋四世，大有三世。」「五星降位，乾六世而起镇星……一世继于太白，
        二世继于太阴，太阴继岁星，岁星继荧惑，荧惑复继镇，而生生相续以循
        震坎艮坤巽离兑归妹，而岁星终焉。」
        注：「乾壬戌持世，坤癸酉持世……土生金则姤辛丑降次太白，金生水则遁丙午降次太阴，
        水生木则否乙卯降次岁星，木生火则观辛未降次荧惑，火生土则剥丙子复降次镇星，
        土生金则晋己酉复降次太白，金生水则大有甲辰复降次太阴，水生木则震庚戌降次岁星。」
        「经星聚世，参宿起乾，实沈晋地，乃乾之方……以乾震坎艮坤巽离兑为次，
        顺布六十四卦之世爻。」

  钉死：
  ① 世位：本宫 6、一世 1 … 五世 5、游魂 4、归魂 3；应位恒去世三位；
  ② 五星持世：以宫序 乾→震→坎→艮→坤→巽→离→兑 排 64 卦，第 k 卦（k=8·宫序+卦序）
     持 k mod 5 之五星（镇→太白→太阴→岁星→荧惑），五星五行恰成相生循环；
     书举九例（乾姤遁否观剥晋大有震）与归妹「岁星终」全部吻合；
  ③ 经星持世：参宿起乾，同一次序顺布，第 k 卦持 k mod 28 之宿。
  疑 34：「一世继于太白，二世继于太阴，太阴继岁星」——「太阴继岁星」当为「三世继岁星」。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

set_option maxRecDepth 100000

namespace YiMaoShiYing

/-- 八卦：0乾 1兑 2离 3震 4巽 5坎 6艮 7坤；64 卦序 = 宫 × 8 + 卦序。 -/
def trigramBits : Nat → Nat
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 0 | _ => 99

def flipMask : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | 6 => 23 | 7 => 16 | _ => 0

def guaBits (g : Nat) : Nat :=
  let t := trigramBits (g / 8)
  (t + 8 * t) ^^^ flipMask (g % 8)

/-! ### 世应 -/

/-- 世位（1..6）：本宫 6，一世 1，二世 2，三世 3，四世 4，五世 5，游魂 4，归魂 3。 -/
def shiPos (r : Nat) : Nat :=
  match r with
  | 0 => 6 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 4 | 7 => 3 | _ => 0

/-- 应位：恒去世三位。 -/
def yingPos (r : Nat) : Nat := ((shiPos r + 2) % 6) + 1

/-- 64 卦的世位分布：六世 8、一世 8、二世 8、三世 16（三世＋归魂）、四世 16（四世＋游魂）、五世 8。 -/
theorem shi_dist :
    ([1, 2, 3, 4, 5, 6].map (fun s =>
      ((List.range 64).map (fun g => shiPos (g % 8))).countP (fun x => x == s))) ==
      [8, 8, 16, 16, 8, 8] := by decide

/-- 世应相去三位（|世−应| ≡ 3 mod 6），无一处例外。 -/
theorem shi_ying_gap :
    (List.range 8).all (fun r =>
      (shiPos r + 12 - yingPos r) % 6 == 3 || (yingPos r + 12 - shiPos r) % 6 == 3) = true := by
  decide

/-- 本宫纯卦世六应三（「八卦之首世六当」）。 -/
theorem ben_gong_6_3 : shiPos 0 == 6 && yingPos 0 == 3 := by decide

/-- 游魂四世、归魂三世，应皆在初、六。 -/
theorem you_gui : shiPos 6 == 4 && shiPos 7 == 3 && yingPos 6 == 1 && yingPos 7 == 6 := by decide

/-! ### 五星持世 -/

/-- 五星：0 镇星（土） 1 太白（金） 2 太阴（水） 3 岁星（木） 4 荧惑（火）。 -/
def wuXingOfStar : Nat → Nat
  | 0 => 4 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 3 | _ => 9

/-- 五行相生（金→水→木→火→土→金）。 -/
def sheng : Nat → Nat
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 0 | _ => 9

/-- 五星次序：镇→太白→太阴→岁星→荧惑→镇，五行恰相生。 -/
theorem star_sheng :
    (List.range 5).all (fun s => sheng (wuXingOfStar s) == wuXingOfStar ((s + 1) % 5)) = true := by
  decide

/-- 宫序：乾→震→坎→艮→坤→巽→离→兑（「循震坎艮坤巽离兑归妹而岁星终」）。 -/
def gongIdx : Nat → Nat
  | 0 => 0 | 3 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 4 => 5 | 2 => 6 | 1 => 7 | _ => 0

/-- 第 g 卦在五星经星序列中的序号 k：宫序 × 8 + 卦序。 -/
def kOf (g : Nat) : Nat := 8 * gongIdx (g / 8) + g % 8

/-- 五星持世：k mod 5。 -/
def starOf (g : Nat) : Nat := kOf g % 5

/-- 书举九例：乾镇、姤太白、遁太阴、否岁星、观荧惑、剥镇、晋太白、大有太阴、震岁星。 -/
theorem star_nine :
    [starOf 0, starOf 1, starOf 2, starOf 3, starOf 4,
     starOf 5, starOf 6, starOf 7, starOf 24] == [0, 1, 2, 3, 4, 0, 1, 2, 3] := by decide

/-- 归妹（兑宫归魂，卦序 15）在序列第 63 位，持岁星——「及归妹丁丑而岁星终焉」。 -/
theorem star_guimei : kOf 15 == 63 && starOf 15 == 3 := by decide

/-- 64 卦五星分布：前四星各 13 卦，荧惑 12 卦。 -/
theorem star_dist :
    ([0, 1, 2, 3, 4].map (fun s =>
      ((List.range 64).map starOf).countP (fun x => x == s))) == [13, 13, 13, 13, 12] := by
  decide

/-! ### 经星持世 -/

/-- 二十八宿序：参 0，井 1，鬼 2，柳 3，星 4，张 5，翼 6，轸 7，角 8，亢 9，氐 10，房 11，
    心 12，尾 13，箕 14，斗 15，牛 16，女 17，虚 18，危 19，室 20，壁 21，奎 22，娄 23，
    胃 24，昴 25，毕 26，觜 27。 -/
def xiuName : Nat → String
  | 0 => "参" | 1 => "井" | 2 => "鬼" | 3 => "柳" | 4 => "星" | 5 => "张" | 6 => "翼"
  | 7 => "轸" | 8 => "角" | 9 => "亢" | 10 => "氐" | 11 => "房" | 12 => "心" | 13 => "尾"
  | 14 => "箕" | 15 => "斗" | 16 => "牛" | 17 => "女" | 18 => "虚" | 19 => "危" | 20 => "室"
  | 21 => "壁" | 22 => "奎" | 23 => "娄" | 24 => "胃" | 25 => "昴" | 26 => "毕" | 27 => "觜"
  | _ => ""

/-- 经星持世：参宿起乾，顺布 64 卦，第 k 卦持 k mod 28 之宿。 -/
def xiuOf (g : Nat) : Nat := kOf g % 28

/-- 乾世起参（0），姤世起井（1）。 -/
theorem xiu_start : xiuOf 0 == 0 && xiuOf 1 == 1 := by decide

/-- 64 卦经星分布：前 8 宿各 3 卦，余 20 宿各 2 卦。 -/
theorem xiu_dist :
    ([0, 1, 2, 3, 4, 5, 6, 7].all (fun x =>
      ((List.range 64).map xiuOf).countP (fun y => y == x) == 3) &&
     ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
      (fun x => ((List.range 64).map xiuOf).countP (fun y => y == x) == 2))) = true := by
  decide

/-- 疑 34：注列五星降位九项，按「土生金、金生水、水生木、木生火」逐项，第三世否当为岁星
    （正文「太阴继岁星」脱「三世」二字）。 -/
theorem wuxing_three_shi :
    wuXingOfStar (starOf 3) == 1 && wuXingOfStar (starOf 2) == 2 := by decide

end YiMaoShiYing
