/-
  BuShiBaGong.lean · 《卜筮正宗》八宫卦序 · 安世应诀 · 六十四卦名
  底本：启蒙节要「八卦象例」「八宫所属」「安世应诀」「六十四卦名（装卦表）」
        「八卦相配」

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死：
  ① 八宫生成：本宫纯卦起，一世至五世逐爻翻（翻 1..k），游魂翻 1,2,3,5，
     归魂翻 5——64 卦一一对应、无重无漏；
  ② 安世应诀：八卦之首世六当（本宫世 6），以下初爻轮上扬（一世 1、二世 2、
     三世 3、四世 4、五世 5），游魂八宫四爻立（世 4），归魂八卦三爻详（世 3）；
     应位恒与世位相去三位；
  ③ 卦名＝上卦象＋下卦象（八纯作「某为某」），与 02 装卦表 64 名逐卦相合。
-/

namespace BuShiBaGong

/-- 八卦编码：0 乾，1 兑，2 离，3 震，4 巽，5 坎，6 艮，7 坤。 -/
abbrev GUA := Nat

/-- 三爻位（自下而上，阳 1 阴 0）：乾7 兑3 离5 震1 巽6 坎2 艮4 坤0。 -/
def trigramBits : GUA → Nat
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 0 | _ => 99

/-- 卦名用象：乾天、兑泽、离火、震雷、巽风、坎水、艮山、坤地。 -/
def xiangChar : GUA → String
  | 0 => "天" | 1 => "泽" | 2 => "火" | 3 => "雷"
  | 4 => "风" | 5 => "水" | 6 => "山" | 7 => "地" | _ => ""

/-- 卦本名：乾、兑、离、震、巽、坎、艮、坤。 -/
def guaChar : GUA → String
  | 0 => "乾" | 1 => "兑" | 2 => "离" | 3 => "震"
  | 4 => "巽" | 5 => "坎" | 6 => "艮" | 7 => "坤" | _ => ""

/-- 卦序（64 卦）：宫序（乾兑离震巽坎艮坤）× 卦序（本宫、一世…五世、游魂、归魂）。 -/
def palaceOf (g : Nat) : Nat := g / 8
def rankOf (g : Nat) : Nat := g % 8

/-- 卦序名：本宫、一世、二世、三世、四世、五世、游魂、归魂。 -/
def rankName : Nat → String
  | 0 => "本宫" | 1 => "一世" | 2 => "二世" | 3 => "三世"
  | 4 => "四世" | 5 => "五世" | 6 => "游魂" | 7 => "归魂" | _ => ""

/-- 翻爻掩码：k 世翻 1..k（位 0 为初爻）；游魂翻 1,2,3,5；归魂翻 5。 -/
def flipMask : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | 4 => 15
  | 5 => 31
  | 6 => 23    -- 1,2,3,5 位（1+2+4+16）
  | 7 => 16    -- 第 5 位
  | _ => 0

/-- 本宫纯卦：下卦与上卦同（三爻位重复两次）。 -/
def pureBits (t : GUA) : Nat := trigramBits t + 8 * trigramBits t

/-- 六爻位码（位 0 为初爻，阳 1 阴 0）。 -/
def guaBits (g : Nat) : Nat := pureBits (palaceOf g) ^^^ flipMask (rankOf g)

/-- 64 卦位码两两不同（八宫生成是一一对应）。 -/
theorem guaBits_bij :
    (List.range 64).all (fun g =>
      (List.range 64).countP (fun h => guaBits h == guaBits g) == 1) = true := by decide

/-- 本宫纯卦即八纯：上下卦相同。 -/
theorem pure_is_self :
    (List.range 8).all (fun t => guaBits (8 * t) == pureBits t) = true := by decide

/-- 游魂、归魂掩码：游魂 = 五世（翻 1..5）再翻回第 4 爻；归魂 = 本宫只翻第 5 爻。 -/
theorem you_hun_mask :
    flipMask 6 == (flipMask 5 ^^^ 8) && flipMask 7 == 16 := by decide

/-! ### 安世应诀 -/

/-- 世位（爻位 1..6，依卦序）：本宫 6，一世 1，二世 2，三世 3，四世 4，五世 5，
    游魂 4，归魂 3——「八卦之首世六当，以下初爻轮上扬，游魂八宫四爻立，归魂八卦三爻详」。 -/
def shiPos (r : Nat) : Nat :=
  match r with
  | 0 => 6 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 4 | 7 => 3 | _ => 0

/-- 应位：与世位相去三位（1↔4、2↔5、3↔6）。 -/
def yingPos (r : Nat) : Nat :=
  if shiPos r > 3 then shiPos r - 3 else shiPos r + 3

/-- 世应恒相去三位，且世位序列为书出 6/1/2/3/4/5/4/3。 -/
theorem shi_ying_rule :
    [shiPos 0, shiPos 1, shiPos 2, shiPos 3, shiPos 4, shiPos 5, shiPos 6, shiPos 7]
      = [6, 1, 2, 3, 4, 5, 4, 3] ∧
    (List.range 8).all (fun r =>
      (shiPos r > 3 && yingPos r == shiPos r - 3) ||
      (shiPos r <= 3 && yingPos r == shiPos r + 3)) = true := by decide

/-- 世位随卦序：本宫 6 世，逐世下移至 5 世，游魂复回 4，归魂 3。 -/
theorem shi_walk :
    (List.range 8).all (fun r => shiPos r >= 1 && shiPos r <= 6) = true := by decide

/-! ### 六十四卦名（02 装卦表，逐卦入表） -/

/-- 02 装卦表 64 卦名（宫序 乾兑离震巽坎艮坤，每宫本宫、一世…归魂）。 -/
def tblNames : List String :=
  ["乾为天", "天风姤", "天山遯", "天地否", "风地观", "山地剥", "火地晋", "火天大有",
   "兑为泽", "泽水困", "泽地萃", "泽山咸", "水山蹇", "地山谦", "雷山小过", "雷泽归妹",
   "离为火", "火山旅", "火风鼎", "火水未济", "山水蒙", "风水涣", "天水讼", "天火同人",
   "震为雷", "雷地豫", "雷水解", "雷风恒", "地风升", "水风井", "泽风大过", "泽雷随",
   "巽为风", "风天小畜", "风火家人", "风雷益", "天雷无妄", "火雷噬嗑", "山雷颐", "山风蛊",
   "坎为水", "水泽节", "水雷屯", "水火既济", "泽火革", "雷火丰", "地火明夷", "地水师",
   "艮为山", "山火贲", "山天大畜", "山泽损", "火泽睽", "天泽履", "风泽中孚", "风山渐",
   "坤为地", "地雷复", "地泽临", "地天泰", "雷天大壮", "泽天夬", "水天需", "水地比"]

/-- 由上、下卦（三爻位码）拼六爻位码。 -/
def bitsOfPair (up low : Nat) : Nat := low + 8 * up

/-- 三爻位码反查卦：7 乾、3 兑、5 离、1 震、6 巽、2 坎、4 艮、0 坤。 -/
def trigramOfBits : Nat → Nat
  | 7 => 0 | 3 => 1 | 5 => 2 | 1 => 3 | 6 => 4 | 2 => 5 | 4 => 6 | 0 => 7 | _ => 99

/-- 卦象名：八纯作「某为某」（如 乾为天），余作「上象＋下象」（如 天风）。 -/
def guaXiangName (g : Nat) : String :=
  let b := guaBits g
  let lo := trigramOfBits (b % 8)
  let up := trigramOfBits (b / 8)
  if lo == up then guaChar lo ++ "为" ++ xiangChar lo
  else xiangChar up ++ xiangChar lo

/-- 64 卦名皆三至四字（如 天风姤、雷天大壮）。 -/
theorem tblNames_len :
    tblNames.all (fun s => s.toList.length == 3 || s.toList.length == 4) = true := by decide

/-- 本宫（卦序 0）即八纯：上卦象＝下卦象。 -/
theorem pure_rank_zero :
    (List.range 64).all (fun g =>
      (palaceOf g == palaceOf g && (rankOf g == 0) ==
        (trigramOfBits ((guaBits g) % 8) == trigramOfBits ((guaBits g) / 8)))) = true := by decide

/-- 卦名与 02 装卦表相合：本宫八纯三字全同（某为某），余卦前二字＝上象下象。 -/
theorem guaXiangName_matches_table :
    (List.range 64).all (fun g =>
      let n := (tblNames.getD g "").toList
      let p := (guaXiangName g).toList
      if rankOf g == 0 then n == p else n.take 2 == p) = true := by decide

/-- 八宫归属自洽：64 名无重。 -/
theorem tblNames_nodup :
    tblNames.all (fun s => tblNames.count s == 1) = true := by decide

end BuShiBaGong
