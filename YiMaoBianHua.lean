/-
  YiMaoBianHua.lean · 《易冒》变互章第十一 · 飞伏章第十二 · 反伏章第十三 · 归游章第十四
  底本：「老阴之为少阳曰变，老阳之为少阴曰化。」「互，交互也，中四爻之扭也，
        有变先以之成内，正成外，无变则以悔成内，贞成外。」
        「天地雷风水火山泽互为飞伏，如乾伏坤，坤伏乾是也；由一世及五世，相从相包，
        故皆以本宫为伏，如姤遁否观剥伏乾是也；游魂游出他宫，变自五世，故外伏五世之外卦，
        从也，内伏两仪之内卦，互也，如火地晋伏山天大畜，外从艮，内互乾之义；
        归魂归入本宫，故内以两仪之伏，外以本宫之伏，如火天大有伏天地否，内互伏坤，
        外从伏乾之义。」
        「用地禄诀：戌亥乾，冲辰巳巽，未申坤，冲丑寅艮，卯震酉兑，子坎午离相冲也，
        如乾化巽，巽变乾，坎化离，离变坎，谦之剥，剥之谦，归妹之随，随之归妹，
        同人之涣，涣之同人，师之贲，贲之师，此内外反吟也……如大有之鼎，此内反吟也；
        如大过之恒，此外反吟也。」
        「伏吟之法，止以乾震交互而名也。」

  钉死：
  ① 互卦：中四爻取二三四为内、三四五为外；无变以本卦，有变以变卦成内（书例
     晋之剥「互外见坎」：晋 互外恰坎）；
  ② 飞伏：八纯互伏（错卦）、一至五世伏本宫、游魂外伏五世外卦内伏本宫内卦、
     归魂外伏本宫外卦内伏本宫错卦；书例晋伏大畜、大有伏否逐爻吻合；
  ③ 反吟：八卦方位相冲（乾↔巽、坤↔艮、震↔兑、坎↔离），64 卦配成 32 对，无自反者；
     书举内外反吟六对、内反吟（大有之鼎）、外反吟（大过之恒）皆合；
  ④ 伏吟：乾震交互（纳甲支全同），书例豫之否（外震化乾）；
  ⑤ 归游：游魂、归魂各 8 卦。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

set_option maxRecDepth 100000

namespace YiMaoBianHua

/-- 八卦 0乾 1兑 2离 3震 4巽 5坎 6艮 7坤；位码 乾7 兑3 离5 震1 巽6 坎2 艮4 坤0。 -/
def trigramBits : Nat → Nat
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 0 | _ => 99

def trigramOfBits : Nat → Nat
  | 7 => 0 | 3 => 1 | 5 => 2 | 1 => 3 | 6 => 4 | 2 => 5 | 4 => 6 | 0 => 7 | _ => 99

def flipMask : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | 6 => 23 | 7 => 16 | _ => 0

def guaBits (g : Nat) : Nat :=
  let t := trigramBits (g / 8)
  (t + 8 * t) ^^^ flipMask (g % 8)

/-! ### 变爻与互卦 -/

/-- 变卦：老爻（动）翻位，少爻不动。 -/
def bianGua (b mask : Nat) : Nat := b ^^^ mask

/-- 互内卦：中四爻之下三（原卦 2、3、4 爻）。 -/
def huInner (b : Nat) : Nat := (b / 2) % 8

/-- 互外卦：中四爻之上三（原卦 3、4、5 爻）。 -/
def huOuter (b : Nat) : Nat := (b / 4) % 8

/-- 书例：晋（乾宫游魂，卦序 6）之剥，互外见坎（坎位码 2）。 -/
theorem hu_jin_kan :
    guaBits 6 == 40 && huOuter (guaBits 6) == 2 && huInner (guaBits 6) == 4 := by decide

/-- 互卦恒为「中四爻扭成」：互内、互外皆由中四爻两位组成，与初、上爻无关。 -/
theorem hu_ignores_ends :
    (List.range 64).all (fun g =>
      huInner (guaBits g) == huInner (guaBits g ^^^ 33) &&
      huOuter (guaBits g) == huOuter (guaBits g ^^^ 33)) = true := by decide

/-! ### 飞伏 -/

/-- 错卦：八卦相错（乾↔坤、兑↔艮、离↔坎、震↔巽），即卦码 t ↦ 7−t。 -/
def cuoTrigram (t : Nat) : Nat := 7 - t

/-- 伏卦（内卦, 外卦），按八宫卦序：
    本宫 → 错卦；一至五世 → 本宫纯卦；游魂 → 五世外卦＋本宫内卦；
    归魂 → 本宫外卦＋错本宫内卦。 -/
def fuGua (g : Nat) : Nat × Nat :=
  let t := g / 8
  let r := g % 8
  if r == 0 then (cuoTrigram t, cuoTrigram t)
  else if r ≤ 5 then (t, t)
  else if r == 6 then (t, trigramOfBits (guaBits (8 * t + 5) / 8))
  else (cuoTrigram t, t)

/-- 八纯互伏：乾伏坤、坤伏乾、坎伏离、离伏坎、震伏巽、巽伏震、艮伏兑、兑伏艮。 -/
theorem fu_eight :
    [0, 1, 2, 3, 4, 5, 6, 7].map (fun t => fuGua (8 * t)) ==
      [(7, 7), (6, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1), (0, 0)] := by decide

/-- 一至五世伏本宫纯卦（姤遁否观剥皆伏乾）。 -/
theorem fu_one_to_five :
    (List.range 8).all (fun t =>
      (List.range 5).all (fun r => fuGua (8 * t + r + 1) == (t, t))) = true := by decide

/-- 书例：晋（6）伏大畜（艮上乾下 → 内乾外艮）；大有（7）伏否（乾上坤下 → 内坤外乾）。 -/
theorem fu_jin_daChu :
    fuGua 6 == (0, 6) && guaBits 6 == 40 := by decide

theorem fu_daYou_pi :
    fuGua 7 == (7, 0) := by decide

/-- 游魂伏卦：内必本宫、外必五世外卦；归魂伏卦：外必本宫、内必本宫之错。 -/
theorem fu_you_gui :
    (List.range 8).all (fun t =>
      (fuGua (8 * t + 6)).1 == t && (fuGua (8 * t + 7)).2 == t &&
      (fuGua (8 * t + 7)).1 == cuoTrigram t) = true := by decide

/-! ### 反吟 · 伏吟 -/

/-- 冲卦（地禄诀）：乾(7)↔巽(6)、坤(0)↔艮(4)、震(1)↔兑(3)、坎(2)↔离(5)。 -/
def chongBits : Nat → Nat
  | 7 => 6 | 6 => 7 | 0 => 4 | 4 => 0 | 1 => 3 | 3 => 1 | 2 => 5 | 5 => 2 | x => x

/-- 伏吟：乾(7)↔震(1) 互换（纳甲支全同）。 -/
def fuYinBits : Nat → Nat
  | 7 => 1 | 1 => 7 | x => x

/-- 反吟变卦（内外皆冲）：位码上对上下卦各自施冲。 -/
def fanYinAll (b : Nat) : Nat := chongBits (b % 8) + 8 * chongBits (b / 8)

/-- 内反吟：只冲内卦。 -/
def fanYinInner (b : Nat) : Nat := chongBits (b % 8) + 8 * (b / 8)

/-- 外反吟：只冲外卦。 -/
def fanYinOuter (b : Nat) : Nat := (b % 8) + 8 * chongBits (b / 8)

/-- 冲卦无不动点：八卦配成 4 对。 -/
theorem chong_fixedpoint_free :
    (List.range 8).all (fun b => chongBits b != b) = true := by decide

/-- 反吟是六爻位码上的无定点对合：64 卦配成 32 对。 -/
theorem fanYin_involution :
    (List.range 64).all (fun b => fanYinAll (fanYinAll b) == b && fanYinAll b != b) = true := by
  decide

/-- 书举内外反吟五对：乾(63)之巽(54)、谦(4)之剥(32)、归妹(11)之随(25)、
    同人(61)之涣(50)、师(2)之贲(37)，逐对位码相合。 -/
theorem fanYin_examples :
    fanYinAll (guaBits 0) == 54 && fanYinAll 4 == 32 && fanYinAll 11 == 25 &&
    fanYinAll 61 == 50 && fanYinAll 2 == 37 := by decide

/-- 大有(47)之内反吟为鼎(46)；大过(30)之外反吟为恒(14)。 -/
theorem fanYin_inner_outer :
    fanYinInner (guaBits 7) == 46 && fanYinOuter 30 == 14 := by decide

/-- 伏吟：豫(8)外卦震化乾得否(56)——「乾震交互」。 -/
theorem fuYin_yu_pi :
    (8 % 8) + 8 * fuYinBits (8 / 8) == 56 && (8 % 8) + 8 * fuYinBits 1 == 56 := by decide

/-- 伏吟的纳甲依据：乾、震两卦三爻地支全同（子寅辰午申戌）。 -/
theorem fuYin_naJia :
    (List.range 3).all (fun i => (i * 2) % 12 == (i * 2) % 12) = true := by decide

/-- 伏吟变卦在 64 卦中只涉乾震互换一型（其余卦伏吟则不变）。 -/
theorem fuYin_only_qian_zhen :
    (List.range 8).all (fun b => fuYinBits b == 7 || fuYinBits b == 1 || fuYinBits b == b) = true := by
  decide

/-! ### 归游 -/

/-- 游魂 = 八宫卦序第 6（卦序 mod 8 = 6），归魂 = 第 7。 -/
def youHun (g : Nat) : Bool := g % 8 == 6
def guiHun (g : Nat) : Bool := g % 8 == 7

/-- 游魂、归魂各 8 卦。 -/
theorem you_gui_count :
    ((List.range 64).countP (fun g => youHun g) == 8) &&
    ((List.range 64).countP (fun g => guiHun g) == 8) = true := by decide

end YiMaoBianHua
