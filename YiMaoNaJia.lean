/-
  YiMaoNaJia.lean · 《易冒》纳甲章第四
  底本：「十干之所纳，乾阳也，纳阳干之首尾，下甲而上壬；坤阴也，纳阴干之首尾，
        内乙而外癸。」「震巽以长而纳位乎上，坎离以次而纳位乎中，艮兑以少而纳位乎下。」
        「二老时迁，三少不变，则干支六十，可得而具焉。」「十二支所纳，阳顺阴逆，
        故乾起子而及戌，长子袭之，中男袭其中爻，三男袭其上爻也。」
        注：「冬至后下纳甲乙，上纳壬癸，夏至后下纳壬癸，上纳甲乙，而后交互变化，甲子咸备。」

  钉死：
  ① 八纯内外三爻干支（乾甲壬／坤乙癸／震庚／巽辛／坎戊／离己／艮丙／兑丁），
     外三爻支恒为内三爻支各进六位（对冲）；
  ② 阳卦（乾震坎艮）用阳干、支顺行隔位 +2；阴卦用阴干、支逆行隔位 −2；
  ③ 二老时迁：冬至乾下甲上壬、坤下乙上癸；夏至乾下壬上甲、坤下癸上乙。
     六子 36 位 ＋ 二老冬 12 位 ＋ 二老夏 12 位，恰得全部 60 甲子，无重无漏；
  ④ 64 卦 384 爻：下三爻取下卦内纳甲，上三爻取上卦外纳甲；384 支中十二支各 32 次。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

set_option maxRecDepth 100000

namespace YiMaoNaJia

/-! 编码：八卦 0乾 1兑 2离 3震 4巽 5坎 6艮 7坤；天干 0甲…9癸；地支 0子…11亥。 -/

/-- 三爻位码（自下而上，阳 1 阴 0）：乾7 兑3 离5 震1 巽6 坎2 艮4 坤0。 -/
def trigramBits : Nat → Nat
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 0 | _ => 99

/-- 位码反查卦。 -/
def trigramOfBits : Nat → Nat
  | 7 => 0 | 3 => 1 | 5 => 2 | 1 => 3 | 6 => 4 | 2 => 5 | 4 => 6 | 0 => 7 | _ => 99

/-- 翻爻掩码（八宫生成）：本宫 0；k 世翻 1..k；游魂翻 1,2,3,5；归魂翻 5。 -/
def flipMask : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | 6 => 23 | 7 => 16 | _ => 0

/-- 六爻位码（位 0 为初爻）。 -/
def guaBits (g : Nat) : Nat :=
  let t := trigramBits (g / 8)
  (t + 8 * t) ^^^ flipMask (g % 8)

/-- 内卦纳甲（下三爻，干,支 自下而上）。 -/
def naJiaInner : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (0, 2), (0, 4)]        -- 乾：甲子 甲寅 甲辰
  | 1 => [(3, 5), (3, 3), (3, 1)]        -- 兑：丁巳 丁卯 丁丑
  | 2 => [(5, 3), (5, 1), (5, 11)]       -- 离：己卯 己丑 己亥
  | 3 => [(6, 0), (6, 2), (6, 4)]        -- 震：庚子 庚寅 庚辰
  | 4 => [(7, 1), (7, 11), (7, 9)]       -- 巽：辛丑 辛亥 辛酉
  | 5 => [(4, 2), (4, 4), (4, 6)]        -- 坎：戊寅 戊辰 戊午
  | 6 => [(2, 4), (2, 6), (2, 8)]        -- 艮：丙辰 丙午 丙申
  | 7 => [(1, 7), (1, 5), (1, 3)]        -- 坤：乙未 乙巳 乙卯
  | _ => []

/-- 外卦纳甲（上三爻，干,支 自下而上）。 -/
def naJiaOuter : Nat → List (Nat × Nat)
  | 0 => [(8, 6), (8, 8), (8, 10)]       -- 乾：壬午 壬申 壬戌
  | 1 => [(3, 11), (3, 9), (3, 7)]       -- 兑：丁亥 丁酉 丁未
  | 2 => [(5, 9), (5, 7), (5, 5)]        -- 离：己酉 己未 己巳
  | 3 => [(6, 6), (6, 8), (6, 10)]       -- 震：庚午 庚申 庚戌
  | 4 => [(7, 7), (7, 5), (7, 3)]        -- 巽：辛未 辛巳 辛卯
  | 5 => [(4, 8), (4, 10), (4, 0)]       -- 坎：戊申 戊戌 戊子
  | 6 => [(2, 10), (2, 0), (2, 2)]       -- 艮：丙戌 丙子 丙寅
  | 7 => [(9, 1), (9, 11), (9, 9)]       -- 坤：癸丑 癸亥 癸酉
  | _ => []

/-! ### 纳甲自身的规律 -/

/-- 外三爻支＝内三爻支各进六位（对冲）。 -/
theorem naJia_outer_branch :
    (List.range 8).all (fun t =>
      (naJiaOuter t).map (fun x => x.2) ==
      (naJiaInner t).map (fun x => (x.2 + 6) % 12)) = true := by decide

/-- 阳卦（乾震坎艮）纳阳干、阴卦纳阴干；十干恰各司一卦（乾壬、坤癸各为其外干）。 -/
theorem naJia_stem :
    (List.range 8).all (fun t =>
      let b := trigramBits t
      let cnt := (b % 2) + ((b / 2) % 2) + (b / 4)
      let odd := cnt % 2 == 1
      let stems := (naJiaInner t).map (fun x => x.1) ++ (naJiaOuter t).map (fun x => x.1)
      stems.all (fun s => (s % 2 == 0) == odd)) = true := by decide

/-- 阳卦三爻支顺行隔位 +2，阴卦逆行隔位 −2。 -/
theorem naJia_branch_step :
    (List.range 8).all (fun t =>
      let b := trigramBits t
      let cnt := (b % 2) + ((b / 2) % 2) + (b / 4)
      let bs := (naJiaInner t).map (fun x => x.2)
      match bs with
      | [a, c, d] =>
        if cnt % 2 == 1 then c == (a + 2) % 12 && d == (a + 4) % 12
        else c == (a + 10) % 12 && d == (a + 8) % 12
      | _ => false) = true := by decide

/-- 八卦所纳天干（内干，外干）：乾(甲,壬) 兑(丁,丁) 离(己,己) 震(庚,庚)
    巽(辛,辛) 坎(戊,戊) 艮(丙,丙) 坤(乙,癸)。 -/
def naStems (t : Nat) : Nat × Nat :=
  ((naJiaInner t).head!.1, (naJiaOuter t).head!.1)

/-- 内干八项恰为甲乙丙丁戊己庚辛（0..7），外干八项恰为丙丁戊己庚辛壬癸（2..9）。 -/
theorem naJia_ten_stems :
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun t => (naStems t).1)) == [0, 3, 5, 6, 7, 4, 2, 1] &&
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun t => (naStems t).2)) == [8, 3, 5, 6, 7, 4, 2, 9] := by
  decide

/-! ### 二老时迁：干支六十乃备 -/

/-- 六子（长中少三男三女）：震巽坎离艮兑。 -/
def sixZi : List Nat := [3, 4, 5, 2, 6, 1]

/-- 冬至后二老之纳：乾下甲上壬，坤下乙上癸（即常表）。 -/
def laoWinter : List (Nat × Nat) :=
  naJiaInner 0 ++ naJiaOuter 0 ++ naJiaInner 7 ++ naJiaOuter 7

/-- 夏至后二老之纳：乾下壬上甲，坤下癸上乙。 -/
def laoSummer : List (Nat × Nat) :=
  [(8, 0), (8, 2), (8, 4), (0, 6), (0, 8), (0, 10),
   (9, 7), (9, 5), (9, 3), (1, 1), (1, 11), (1, 9)]

/-- 全数：六子 36 位 ＋ 二老冬 12 位 ＋ 二老夏 12 位。 -/
def naJiaAll : List (Nat × Nat) :=
  (sixZi.flatMap (fun t => naJiaInner t ++ naJiaOuter t)) ++ laoWinter ++ laoSummer

/-- 六十甲子咸备：naJiaAll 长 60、两两不同、且含全部 60 对干支。 -/
theorem naJia_60 :
    naJiaAll.length == 60 &&
    naJiaAll.all (fun p => naJiaAll.countP (fun q => q == p) == 1) &&
    (List.range 60).all (fun n => naJiaAll.contains (n % 10, n % 12)) = true := by decide

/-- 六子 36 位本身两两不同（不靠二老补缺）。 -/
theorem sixZi_36 :
    let l := sixZi.flatMap (fun t => naJiaInner t ++ naJiaOuter t)
    l.length == 36 && l.all (fun p => l.countP (fun q => q == p) == 1) = true := by decide

/-! ### 六十四卦装卦（384 爻） -/

/-- 64 卦六爻纳甲支（自下而上）：下三爻取下卦内纳甲，上三爻取上卦外纳甲。 -/
def guaBranches (g : Nat) : List Nat :=
  let b := guaBits g
  let lo := trigramOfBits (b % 8)
  let up := trigramOfBits (b / 8)
  (naJiaInner lo ++ naJiaOuter up).map (fun p => p.2)

/-- 384 爻中十二支各出现 32 次。 -/
theorem gua384_balance :
    (List.range 12).all (fun z =>
      ((List.range 64).map guaBranches).flatten.countP (fun x => x == z) == 32) = true := by
  decide

/-- 384 爻的干支对：64 × 6。 -/
theorem gua384_shape :
    ((List.range 64).map guaBranches).all (fun l => l.length == 6) = true := by decide

end YiMaoNaJia
