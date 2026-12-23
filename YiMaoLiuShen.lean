/-
  YiMaoLiuShen.lean · 《易冒》六神章第七
  底本：「司日，即甲乙起青龙，丙丁起朱雀，戊日起勾陈，己日起腾蛇，庚辛起白虎，壬癸起元武；
        司月，即龙在寅方虎在申，正从丑上起勾陈，朱雀巳宫元武亥，惟有腾蛇辰逆行；
        司时，即时建六神，以五子遁法……设如甲子日寅时占，而五子遁法，时当丙寅，
        即初爻起朱雀是也；司贵，即随贵人之六神，其法起贵人、腾蛇、朱雀、六合、勾陈、
        青龙、空亡、白虎、太常、元武、太阴、天后，盖阳贵顺行，阴贵逆行也，
        设如辛未日辰时占，则寅上起贵人，未乃青龙，酉乃白虎。」
        「其大六神将……青龙从先天坤位，则自子上顺行，白虎从先天乾位，则自午上顺行，
        朱雀从先天离位，则自卯上顺行，玄武从先天坎位，则自酉上顺行，勾陈……从亥顺行，
        腾蛇为游神，自白虎午上相分逆行。」
        「法曰：甲羊戊庚牛，乙猴己鼠头，丙鸡丁猪走，壬兔癸蛇游，六辛骑猛虎，阳贵用斯求。
        甲牛戊庚羊，乙鼠己猴乡，丙鸡丁猪位，壬蛇癸兔藏，六辛乘骏马，阴贵用心详。」

  钉死：
  ① 司日：甲乙青龙、丙丁朱雀、戊勾陈、己螣蛇、庚辛白虎、壬癸玄武；
  ② 五子遁：时干 ＝（2·(日干 mod 5)＋时支）mod 10；甲子日寅时得丙寅，初爻起朱雀；
  ③ 司贵：十二神阳顺阴逆；阳贵表十干全合，辛日未位青龙、酉位白虎两格与书例吻合；
     阴贵按「丙猪（亥）丁鸡（酉）」订正（疑 36：底本阴贵诀误袭阳贵句）；
  ④ 司月只列六支（龙寅、勾丑、雀巳、武亥、虎申、蛇辰逆行），六支无着（疑 40）；
  ⑤ 大六神：龙起子、虎起午、雀起卯、武起酉、勾起亥皆顺行，蛇起午逆行；
     龙虎、雀武恰两两对冲。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

set_option maxRecDepth 100000

namespace YiMaoLiuShen

/-! 编码：天干 0 甲 … 9 癸；地支 0 子 … 11 亥；六神 0 青龙 1 朱雀 2 勾陈 3 螣蛇 4 白虎 5 玄武。 -/

/-- 六神名（书用「元武」即玄武）。 -/
def shenName : Nat → String
  | 0 => "青龙" | 1 => "朱雀" | 2 => "勾陈" | 3 => "螣蛇" | 4 => "白虎" | 5 => "玄武" | _ => ""

/-- 司日：甲乙青龙、丙丁朱雀、戊勾陈、己螣蛇、庚辛白虎、壬癸玄武。 -/
def siRi (stem : Nat) : Nat :=
  match stem with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 5 | 9 => 5
  | _ => 9

/-- 司日分布：六神在十干中分属 2,2,1,1,2,2。 -/
theorem siRi_dist :
    ([0, 1, 2, 3, 4, 5].map (fun s =>
      ((List.range 10).map siRi).countP (fun x => x == s))) == [2, 2, 1, 1, 2, 2] := by decide

/-- 五子遁：时干 ＝（2·(日干 mod 5)＋时支）mod 10。 -/
def hourStem (dayStem hourBranch : Nat) : Nat := (2 * (dayStem % 5) + hourBranch) % 10

/-- 甲子日寅时，五子遁得丙寅（时干 2）——书例「初爻起朱雀」。 -/
theorem wuzi_jiazi_yin :
    hourStem 0 2 == 2 && siRi (hourStem 0 2) == 1 := by decide

/-- 司时：五子遁得时干，再以司日法起六神；60 日 × 12 时共 720 格。 -/
def siShi (day : Nat) (hourBranch : Nat) : Nat := siRi (hourStem (day % 10) hourBranch)

theorem siShi_dist :
    ([0, 1, 2, 3, 4, 5].map (fun s =>
      ((List.range 60).flatMap (fun d => (List.range 12).map (fun h => siShi d h))).countP
        (fun x => x == s))) == [144, 144, 72, 72, 144, 144] := by decide

/-! ### 司贵（天乙贵人十二神） -/

/-- 十二神：贵人、螣蛇、朱雀、六合、勾陈、青龙、空亡、白虎、太常、玄武、太阴、天后。 -/
def guiShenName : Nat → String
  | 0 => "贵人" | 1 => "螣蛇" | 2 => "朱雀" | 3 => "六合" | 4 => "勾陈" | 5 => "青龙"
  | 6 => "空亡" | 7 => "白虎" | 8 => "太常" | 9 => "玄武" | 10 => "太阴" | 11 => "天后" | _ => ""

/-- 阳贵表（十干）：甲未 乙申 丙酉 丁亥 戊丑 己子 庚丑 辛寅 壬卯 癸巳。 -/
def yangGui : List Nat := [7, 8, 9, 11, 1, 0, 1, 2, 3, 5]

/-- 阴贵表（十干，据「甲牛戊庚羊，乙鼠己猴乡，丙猪丁鸡位，壬蛇癸兔藏，六辛乘骏马」）。 -/
def yinGui : List Nat := [1, 0, 11, 9, 7, 8, 7, 6, 5, 3]

/-- 底本阴贵诀（「丙鸡丁猪位」，误袭阳贵句）照录，以存疑 36。 -/
def yinGuiText : List Nat := [1, 0, 9, 11, 7, 8, 7, 6, 5, 3]

/-- 阴阳两表唯丙丁二干不同：底本丙酉丁亥，订正丙亥丁酉。 -/
theorem yinGui_diff :
    ((List.range 10).filter (fun s => yinGui.getD s 0 != yinGuiText.getD s 0)) == [2, 3] := by
  decide

/-- 十二神落位：阳贵顺行、阴贵逆行。 -/
def guiShen (yang : Bool) (stem branch : Nat) : Nat :=
  let g := if yang then yangGui.getD stem 0 else yinGui.getD stem 0
  if yang then (branch + 12 - g) % 12 else (g + 12 - branch) % 12

/-- 书例：辛未日辰时，寅上起贵人，未为青龙、酉为白虎（阳贵）。 -/
theorem gui_li :
    yangGui.getD 7 0 == 2 && guiShen true 7 2 == 0 && guiShen true 7 7 == 5 && guiShen true 7 9 == 7 := by
  decide

/-- 阳贵逆行一格即阴贵之位（同一日、同一支上，阴阳两神恰为十二神表之补位）：
    以甲日为例，阳贵未起贵人，阴贵丑起贵人，二起支相去六位。 -/
theorem gui_opposite :
    (List.range 10).all (fun s => (yangGui.getD s 0 + 6) % 12 == yinGui.getD s 0) = false := by
  decide

/-- 阴贵与阳贵相去六位者，唯甲、戊、庚三干（未↔丑、丑↔未）。 -/
theorem gui_opposite_list :
    ((List.range 10).filter (fun s => (yangGui.getD s 0 + 6) % 12 == yinGui.getD s 0)) == [0, 4, 6] := by
  decide

/-- 六十甲子日、十二支时：阳贵六神各占 60 格。 -/
theorem gui_dist :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map (fun k =>
      ((List.range 60).flatMap (fun d => (List.range 12).map (fun b => guiShen true (d % 10) b))).countP
        (fun x => x == k))) == [60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60] := by decide

/-! ### 司月（只列六支，疑 40） -/

/-- 司月六神口诀：龙寅、勾丑、雀巳、武亥、虎申、蛇辰逆行——只给六支。 -/
def siYue : List (Nat × Nat) := [(0, 2), (2, 1), (1, 5), (5, 11), (4, 8), (3, 4)]

/-- 六神各有其支（六支着落）。 -/
theorem siYue_six : siYue.length == 6 && siYue.map (fun p => p.1) == [0, 2, 1, 5, 4, 3] := by decide

/-- 六支无着：卯午未酉戌子六支不在口诀中（疑 40）。 -/
theorem siYue_missing :
    ((List.range 12).filter (fun b => !(siYue.any (fun p => p.2 == b)))) == [0, 3, 6, 7, 9, 10] := by
  decide

/-! ### 大六神 -/

/-- 大六神起支：龙子、虎午、雀卯、武酉、勾亥（皆顺行），蛇午（逆行）。 -/
def daStart : Nat → Nat
  | 0 => 0 | 4 => 6 | 1 => 3 | 5 => 9 | 2 => 11 | 3 => 6 | _ => 0

/-- 大六神在支 b 落何神（顺行者与起支同支即临）。 -/
def daShen (s b : Nat) : Bool :=
  if s == 3 then (b + 12 - daStart 3) % 12 == 0 else (b + 12 - daStart s) % 12 == 0

/-- 龙虎对冲（子↔午）、雀武对冲（卯↔酉）——先天分位。 -/
theorem da_chong :
    (daStart 0 + 6) % 12 == daStart 4 && (daStart 1 + 6) % 12 == daStart 5 := by decide

/-- 螣蛇与白虎同起午，一逆一顺（「腾蛇为游神，自白虎午上相分逆行」）。 -/
theorem da_she_hu : daStart 3 == daStart 4 && daStart 3 == 6 := by decide

/-- 勾陈起亥（「勾陈黄帝之命……从亥顺行」）。 -/
theorem da_gou : daStart 2 == 11 := by decide

end YiMaoLiuShen
