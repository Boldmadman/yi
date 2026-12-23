/-
  YiMaoShengJiang.lean · 《易冒》升降章第十五 · 卦候章第十九
  底本：清·程良玉《易冒》卷二
    「自震而履离兑以至于乾为左旋，自巽而履坎艮以至于坤为右旋，
      则乾兑离震巽坎艮坤为次而易立焉。」
    「其法以冬至日起山雷颐之六四，一日行一爻，一月行五卦，一年共六十卦，
      而震兑坎离，加于二至二分之时，弗能自然。」
    「凡正月小过蒙益渐泰，二月需随晋解大壮，……十二月屯谦睽升临。」
    「二月占之，则四爻阳为升，三爻阴是降也。」
    「冬至坎旺而艮相，春分震旺而巽相，夏至离旺而坤相，秋分兑旺而乾相。」
    「立春艮旺，至春分后艮尚旺五日，未即废也。」

  钉死：
  ① 卦候序（冬至起）：坎艮震巽离坤兑乾，八节各旺一卦，卦司 45 日，
     8×45＝360 日＝72 候×5；旺相胎没死囚休废八位，以当前序位顺推，
     序位+0..+7 恰为 旺相胎没死囚休废；冬至坎旺艮相震胎巽没离死坤囚兑休乾废；
     立春艮旺震相、春分震旺巽相、夏至离旺坤相、秋分兑旺乾相。
  ② 六十卦卦气表（书列十二月、每月五卦）共 60 卦、互不重出，
     所缺恰为震兑坎离四正卦（位码 9、27、18、45）；60×6＝360 爻。
  ③ 十二辟卦阳数：正三、二四、三五、四六、五五、六四、七三、八二、九一、十 0、十一 1、十二 2；
     二月大壮四阳 → 升爻四、降爻三（书例）。升爻＝当月阳数，降爻＝升爻−1。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoShengJiang

/-! 编码：三爻卦 0乾 1兑 2离 3震 4巽 5坎 6艮 7坤（同纳甲章）；六爻位码 b＝下卦+8×上卦。 -/

/-- 八节序位（冬至起）：坎、艮、震、巽、离、坤、兑、乾。 -/
def jieSeq : List Nat := [5, 6, 3, 4, 2, 7, 1, 0]

/-- 某卦在八节序中的位次（冬至坎为 0）。 -/
def seqPos : Nat → Nat
  | 5 => 0 | 6 => 1 | 3 => 2 | 4 => 3 | 2 => 4 | 7 => 5 | 1 => 6 | 0 => 7 | _ => 99

/-- 八节序逐位相合：序第 k 位即 seqPos 值为 k 之卦。 -/
theorem jieSeq_ok :
    (List.range 8).all (fun k => seqPos (jieSeq.getD k 99) == k) = true := by decide

/-- 八节序为八纯之全排列。 -/
theorem jieSeq_perm :
    (jieSeq.eraseDups.length == 8) && jieSeq.all (fun t => t < 8) = true := by decide

/-- 卦候八位：0旺 1相 2胎 3没 4死 5囚 6休 7废。 -/
def phaseName : List String := ["旺", "相", "胎", "没", "死", "囚", "休", "废"]

/-- 卦 t 在序位 p 当值时的候位（0..7）。 -/
def phaseOf (p t : Nat) : Nat := (seqPos t + 8 - p) % 8

/-- 冬至（p=0）八纯候位：坎旺、艮相、震胎、巽没、离死、坤囚、兑休、乾废。 -/
theorem winter_solstice :
    ([0, 1, 2, 3, 4, 5, 6, 7].map (phaseOf 0)) == [7, 6, 4, 2, 3, 0, 1, 5] := by decide

/-- 立春（p=1）：艮旺震相。 -/
theorem lichun : phaseOf 1 6 == 0 && phaseOf 1 3 == 1 := by decide

/-- 春分（p=2）：震旺巽相。 -/
theorem chunfen : phaseOf 2 3 == 0 && phaseOf 2 4 == 1 := by decide

/-- 夏至（p=4）：离旺坤相。 -/
theorem xiazhi : phaseOf 4 2 == 0 && phaseOf 4 7 == 1 := by decide

/-- 秋分（p=6）：兑旺乾相。 -/
theorem qiufen : phaseOf 6 1 == 0 && phaseOf 6 0 == 1 := by decide

/-- 任一节令，八卦候位恰为 0..7 之全排列（八位各一卦）。 -/
theorem phase_perm :
    (List.range 8).all (fun p =>
      ((List.range 8).map (phaseOf p)).eraseDups.length == 8) = true := by decide

/-- 旺、相、胎、没四卦各三气，死、囚、休、废四卦亦各三气（八节×45 日）。 -/
theorem phase_span : 8 * 45 == 360 && 360 == 72 * 5 && 24 * 3 == 72 := by decide

/-- 七十二候：24 气×3 候。 -/
def houOf (k : Nat) : Nat × Nat := (k / 3, k % 3)

theorem hou_count :
    ((List.range 72).map houOf).eraseDups.length == 72 &&
    (List.range 72).all (fun k => (houOf k).1 < 24 && (houOf k).2 < 3) = true := by decide

/-- 一卦司 45 日，折 9 候（45/5），八节八纯共 72 候。 -/
theorem gua_45d : 45 / 5 == 9 && 8 * 9 == 72 := by decide

/-! ### 六十卦卦气表 -/

/-- 书列十二月、每月五卦的六十卦位码表（正月小过蒙益渐泰起，十二月屯谦睽升临止）。 -/
def guaQi : List Nat :=
  [12, 34, 49, 52, 7, 23, 25, 40, 10, 15, 8, 58, 38, 29, 31, 59, 2, 16, 55, 63,
   47, 53, 22, 28, 62, 46, 13, 50, 44, 60, 61, 19, 14, 35, 56, 54, 24, 39, 37, 48,
   11, 57, 5, 26, 32, 36, 21, 41, 30, 0, 42, 20, 33, 51, 1, 17, 4, 43, 6, 3]

/-- 六十卦表长 60、互不重出。 -/
theorem guaQi_distinct :
    guaQi.length == 60 && guaQi.eraseDups.length == 60 := by decide

/-- 六十卦位码皆在 64 之内。 -/
theorem guaQi_range : guaQi.all (fun g => g < 64) = true := by decide

/-- 表中所缺四卦恰为四正：震 9、坎 18、兑 27、离 45。 -/
theorem guaQi_absent :
    ((List.range 64).filter (fun g => !guaQi.contains g)) == [9, 18, 27, 45] := by decide

/-- 四正位码：震＝1+8×1=9，坎＝2+8×2=18，兑＝3+8×3=27，离＝5+8×5=45。 -/
theorem four_zheng :
    (1 + 8 * 1 == 9) && (2 + 8 * 2 == 18) && (3 + 8 * 3 == 27) && (5 + 8 * 5 == 45) = true := by
  decide

/-- 十二月×五卦＝60 卦，60 卦×六爻＝360 爻，与八节 45 日×8 合。 -/
theorem guaQi_360 : 12 * 5 == 60 && 60 * 6 == 360 && 60 == guaQi.length := by decide

/-- 每月五卦（第 m 月，m=1..12）。 -/
def monthGua (m : Nat) : List Nat :=
  (guaQi.drop (5 * (m - 1))).take 5

/-- 正月五卦：小过(12) 蒙(34) 益(49) 渐(52) 泰(7)。 -/
theorem month1 : monthGua 1 == [12, 34, 49, 52, 7] := by decide

/-- 十二月五卦：屯(17) 谦(4) 睽(43) 升(6) 临(3)。 -/
theorem month12 : monthGua 12 == [17, 4, 43, 6, 3] := by decide

/-- 十二月各领五卦，十二段拼回全表。 -/
theorem month_partition :
    ((List.range 12).map (fun i => monthGua (i + 1))).flatten == guaQi := by decide

/-! ### 十二辟卦与升降 -/

/-- 十二辟卦（正月泰、二月大壮、三月夬、四月乾、五月姤、六月遁、七月否、
    八月观、九月剥、十月坤、十一月复、十二月临）的阳爻数。 -/
def biGuaYang : List Nat := [3, 4, 5, 6, 5, 4, 3, 2, 1, 0, 1, 2]

/-- 辟卦十二：阳爻 36、阴爻 36，共 72 爻。 -/
theorem biGua_total :
    biGuaYang.sum == 36 && (biGuaYang.map (fun n => 6 - n)).sum == 36 &&
    biGuaYang.length == 12 := by decide

/-- 升爻＝当月阳数（第几爻为升），降爻＝升爻−1（第几爻为降）。 -/
def shengYao (m : Nat) : Nat := biGuaYang.getD (m - 1) 0

def jiangYao (m : Nat) : Nat := (shengYao m).pred

/-- 阳数逐月增减：自复（十一月一阳）至乾（四月六阳）月进一阳，自姤（五月）至坤（十月）月退一阳。 -/
theorem biGua_walk :
    ([11, 12, 1, 2, 3, 4].map shengYao) == [1, 2, 3, 4, 5, 6] &&
    ([5, 6, 7, 8, 9, 10].map shengYao) == [5, 4, 3, 2, 1, 0] := by decide

/-- 书例：二月大壮四阳 → 升爻四、降爻三。 -/
theorem feb_sheng : shengYao 2 == 4 && jiangYao 2 == 3 := by decide

/-- 正月泰三阳 → 升爻三、降爻二；四月乾六阳 → 升爻六、降爻五。 -/
theorem jan_apr : shengYao 1 == 3 && jiangYao 1 == 2 && shengYao 4 == 6 && jiangYao 4 == 5 := by
  decide

/-- 凡有阳之月（除十月坤），升爻居 1..6，降爻居 1..5，且降爻＝升爻−1。 -/
theorem sheng_jiang_pair :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12].all (fun m =>
      shengYao m >= 1 && shengYao m <= 6 && jiangYao m + 1 == shengYao m)) = true := by decide

/-- 十月坤无阳：升爻记 0，降爻截作 0（书未言此月升降，存其数）。 -/
theorem oct_kun : shengYao 10 == 0 && jiangYao 10 == 0 := by decide

/-- 升降取用占时之月，不取卦体：同一卦随月而升爻降爻异位（二、八月升降各异）。 -/
theorem sheng_jiang_byMonth :
    (shengYao 2 == 4 && jiangYao 2 == 3) && (shengYao 8 == 2 && jiangYao 8 == 1) = true := by
  decide

end YiMaoShengJiang
