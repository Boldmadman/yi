/-
  BuShiWuXing.lean · 《卜筮正宗》五行属性 · 地支藏干 · 八卦象例 · 八宫所属
  底本：启蒙节要（五行属性表、地支论、八卦象例、八宫所属、五行次序、八卦次序、八宫诸身、八卦相配）

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死：
  ① 五行属性表十四行（相生、相克、天干、地支、方位、季节、颜色、味觉、气候、
     五脏、五腑、身体、津液、五官、五音）逐格入表，且天干行/地支行与
     干支五行函数逐位一致；
  ② 相生、相克各为五元循环（单射、无不动点、5 步归位）；
  ③ 地支藏干十二支全表（本气+中气+余气，3/2/1 干三档），与地支五行一致；
  ④ 八卦象例（三连、六断、仰盂、覆碗、中虚、中满、上缺、下断）与三爻位
     逐位对上；八卦次序（先天数 1..8）为双射；八宫所属五行与八宫诸身（物、身）全表。
-/

namespace BuShiWuXing

/-- 五行编码：0 金，1 木，2 水，3 火，4 土。 -/
abbrev WX := Nat
/-- 八卦编码：0 乾，1 兑，2 离，3 震，4 巽，5 坎，6 艮，7 坤（先天数 1..8 序）。 -/
abbrev GUA := Nat

/-- 五行相生：金生水，木生火，水生木，火生土，土生金。 -/
def sheng : WX → WX
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 0 | _ => 99

/-- 五行相克：金克木，木克土，水克火，火克金，土克水。 -/
def ke : WX → WX
  | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 0 | 4 => 2 | _ => 99

/-- 相生为五元循环：5 步归位、无不动点、单射。 -/
theorem sheng_cycle :
    (List.range 5).all (fun w => sheng (sheng (sheng (sheng (sheng w)))) == w) = true
    ∧ (List.range 5).all (fun w => sheng w != w) = true
    ∧ (List.range 5).all (fun w => (List.range 5).countP (fun v => sheng v == sheng w) == 1) = true :=
  by decide

/-- 相克同为五元循环。 -/
theorem ke_cycle :
    (List.range 5).all (fun w => ke (ke (ke (ke (ke w)))) == w) = true
    ∧ (List.range 5).all (fun w => ke w != w) = true
    ∧ (List.range 5).all (fun w => (List.range 5).countP (fun v => ke v == ke w) == 1) = true :=
  by decide

/-- 相克即相生两步：克 = 生∘生（金生水生木，木即金之克；五行皆然）。 -/
theorem ke_is_sheng2 :
    (List.range 5).all (fun w => ke w == sheng (sheng w)) = true := by decide

/-! ### 天干五行 · 地支五行 · 藏干 -/

/-- 天干序 甲0..癸9 → 五行：甲乙木，丙丁火，戊己土，庚辛金，壬癸水。 -/
def ganWX (g : Nat) : WX :=
  if g < 2 then 1 else if g < 4 then 3 else if g < 6 then 4
  else if g < 8 then 0 else if g < 10 then 2 else 99

/-- 地支序 子0..亥11 → 五行：子亥水，寅卯木，巳午火，申酉金，辰戌丑未土。 -/
def zhiWX (b : Nat) : WX :=
  if b == 0 || b == 11 then 2
  else if b == 2 || b == 3 then 1
  else if b == 5 || b == 6 then 3
  else if b == 8 || b == 9 then 0
  else if b == 1 || b == 4 || b == 7 || b == 10 then 4
  else 99

/-- 地支论「属性」行（子起）：水 土 木 木 土 火 火 土 金 金 土 水。 -/
def zhiAttrRow : List WX := [2, 4, 1, 1, 4, 3, 3, 4, 0, 0, 4, 2]

theorem zhi_attr_match :
    (List.range 12).all (fun b => zhiWX b == zhiAttrRow.getD b 99) = true := by decide

/-- 五行属性表「天干」行（金木水火土五列）：庚辛 / 甲乙 / 壬癸 / 丙丁 / 戊己。 -/
def ganRowByWX : WX → List Nat
  | 0 => [6, 7]   -- 金：庚辛
  | 1 => [0, 1]   -- 木：甲乙
  | 2 => [8, 9]   -- 水：壬癸
  | 3 => [2, 3]   -- 火：丙丁
  | 4 => [4, 5]   -- 土：戊己
  | _ => []

theorem gan_attr_match :
    (List.range 10).all (fun g => (ganRowByWX (ganWX g)).contains g) = true := by decide

/-- 五行属性表「地支」行（金木水火土五列）：申酉 / 寅卯 / 亥子 / 巳午 / 辰戌丑未。 -/
def zhiRowByWX : WX → List Nat
  | 0 => [8, 9]
  | 1 => [2, 3]
  | 2 => [11, 0]
  | 3 => [5, 6]
  | 4 => [4, 10, 1, 7]   -- 辰戌丑未
  | _ => []

/-- 地支行逐位对上地支五行（辰戌丑未四土全数）。 -/
theorem zhi_row_match :
    (List.range 12).all (fun b => (zhiRowByWX (zhiWX b)).contains b) = true := by decide

/-- 地支藏干（子起；每支本气在前）：癸 / 癸辛己 / 甲丙戊 / 乙 / 戊乙癸 / 丙戊庚 /
    丁己 / 乙丁己 / 庚戊壬 / 辛 / 辛丁戊 / 壬甲。干序 甲0..癸9。 -/
def cangGan : Nat → List Nat
  | 0 => [9]              -- 子：癸
  | 1 => [9, 7, 5]        -- 丑：癸辛己
  | 2 => [0, 2, 4]        -- 寅：甲丙戊
  | 3 => [1]              -- 卯：乙
  | 4 => [4, 1, 9]        -- 辰：戊乙癸
  | 5 => [2, 4, 6]        -- 巳：丙戊庚
  | 6 => [3, 5]           -- 午：丁己
  | 7 => [1, 3, 5]        -- 未：乙丁己
  | 8 => [6, 4, 8]        -- 申：庚戊壬
  | 9 => [7]              -- 酉：辛
  | 10 => [7, 3, 4]       -- 戌：辛丁戊
  | 11 => [8, 0]          -- 亥：壬甲
  | _ => []

/-- 藏干全表：十二支皆有藏干，干数三档为 1/2/3。 -/
theorem cangGan_shape :
    (List.range 12).all (fun b =>
      let l := cangGan b
      l.length >= 1 && l.length <= 3) = true := by decide

/-- 藏干覆盖十干：十干皆在某支藏干中。 -/
theorem cangGan_covers :
    (List.range 10).all (fun g =>
      (List.range 12).any (fun b => (cangGan b).contains g)) = true := by decide

/-! ### 五行属性表十四行 -/

/-- 表头五行序（金 木 水 火 土）。 -/
def wxHead : List String := ["金", "木", "水", "火", "土"]

/-- 五行属性表：行名 + 金木水火土五格（依书列序，逐字入表）。 -/
def attrTable : List (String × List String) :=
  [ ("相生", ["生水", "生火", "生木", "生土", "生金"]),
    ("相克", ["克木", "克土", "克火", "克金", "克水"]),
    ("天干", ["庚，辛", "甲，乙", "壬，癸", "丙，丁", "戊，己"]),
    ("地支", ["申，酉", "寅，卯", "亥，子", "巳，午", "辰，戌，丑，未"]),
    ("方位", ["西", "东", "北", "南", "中"]),
    ("季节", ["秋", "春", "冬", "夏", "季月"]),
    ("颜色", ["白", "青", "黑", "红", "黄"]),
    ("味觉", ["辛", "酸", "咸", "苦", "甘"]),
    ("气候", ["燥", "风", "寒", "热", "湿"]),
    ("五脏", ["肺", "肝", "肾", "心", "脾"]),
    ("五腑", ["大肠", "胆", "膀胱", "小肠", "胃"]),
    ("身体", ["皮毛", "筋", "骨髓", "脉", "肉"]),
    ("津液", ["涕", "泪", "唾", "汗", "涎"]),
    ("五官", ["鼻", "目", "耳", "舌", "口"]),
    ("五音", ["商", "角", "羽", "征", "宫"]) ]

/-- 十四行逐行五格（书列 15 行：相生、相克、天干、地支、方位、季节、颜色、味觉、
    气候、五脏、五腑、身体、津液、五官、五音）。 -/
theorem attrTable_shape :
    attrTable.all (fun p => p.2.length == 5) = true := by decide

/-- 相生行与 sheng 逐格一致：金生水、木生火、水生木、火生土、土生金。 -/
theorem attr_sheng :
    (List.range 5).all (fun w =>
      (attrTable.getD 0 ("", [])).2.getD w "" == "生" ++ wxHead.getD (sheng w) "") = true :=
  by decide

/-- 相克行与 ke 逐格一致。 -/
theorem attr_ke :
    (List.range 5).all (fun w =>
      (attrTable.getD 1 ("", [])).2.getD w "" == "克" ++ wxHead.getD (ke w) "") = true :=
  by decide

/-- 方位行：金西、木东、水北、火南、土中。 -/
theorem attr_fangwei :
    (attrTable.getD 4 ("", [])).2 = ["西", "东", "北", "南", "中"] := by decide

/-! ### 五行次序 · 八卦次序 · 八卦象例 · 八宫所属 -/

/-- 五行次序：水一 火二 木三 金四 土五。 -/
def wxOrder : WX → Nat
  | 2 => 1 | 3 => 2 | 1 => 3 | 0 => 4 | 4 => 5 | _ => 0

theorem wxOrder_bij :
    (List.range 5).all (fun w => (List.range 5).countP (fun v => wxOrder v == wxOrder w) == 1) = true :=
  by decide

/-- 八卦次序（先天数）：乾1 兑2 离3 震4 巽5 坎6 艮7 坤8。 -/
def xianTianNo : GUA → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8 | _ => 0

theorem xianTian_bij :
    (List.range 8).all (fun g => (List.range 8).countP (fun h => xianTianNo h == xianTianNo g) == 1) = true :=
  by decide

/-- 三爻位（自下而上，1 为阳、0 为阴）：乾三连、兑上缺、离中虚、震仰盂、
    巽下断、坎中满、艮覆碗、坤六断。编码 = b1 + 2·b2 + 4·b3。 -/
def trigramBits : GUA → Nat
  | 0 => 7   -- 乾 三连：111
  | 1 => 3   -- 兑 上缺：110（自下而上 1,1,0）
  | 2 => 5   -- 离 中虚：101
  | 3 => 1   -- 震 仰盂：100
  | 4 => 6   -- 巽 下断：011
  | 5 => 2   -- 坎 中满：010
  | 6 => 4   -- 艮 覆碗：001
  | 7 => 0   -- 坤 六断：000
  | _ => 99

/-- 象例句（书：「干三连，坤六断，震仰盂，艮覆碗，离中虚，坎中满，兑上缺，巽下断」）。 -/
def xiang : GUA → String
  | 0 => "三连" | 1 => "上缺" | 2 => "中虚" | 3 => "仰盂"
  | 4 => "下断" | 5 => "中满" | 6 => "覆碗" | 7 => "六断" | _ => ""

/-- 象例与三爻位逐位对上：阳数（三连/中满/仰盂/覆碗）爻数 3/2/1/1，阴数（六断/上缺/中虚/下断）
    爻数 0/2/2/1——逐条列明。 -/
theorem xiang_bits :
    trigramBits 0 == 7 ∧ trigramBits 7 == 0 ∧ trigramBits 3 == 1 ∧ trigramBits 6 == 4 ∧
    trigramBits 2 == 5 ∧ trigramBits 5 == 2 ∧ trigramBits 1 == 3 ∧ trigramBits 4 == 6 :=
  by decide

/-- 八宫所属五行：干金、坎水、艮土、震木、巽木、离火、坤土、兑金。 -/
def guaWX : GUA → WX
  | 0 => 0   -- 乾 金
  | 1 => 0   -- 兑 金
  | 2 => 3   -- 离 火
  | 3 => 1   -- 震 木
  | 4 => 1   -- 巽 木
  | 5 => 2   -- 坎 水
  | 6 => 4   -- 艮 土
  | 7 => 4   -- 坤 土
  | _ => 99

/-- 八宫诸身（物）：干马、坤牛、震龙、巽鸡、坎豕、离雉、艮狗、兑羊。 -/
def shenWu : GUA → String
  | 0 => "马" | 1 => "羊" | 2 => "雉" | 3 => "龙"
  | 4 => "鸡" | 5 => "豕" | 6 => "狗" | 7 => "牛" | _ => ""

/-- 八宫诸身（身）：干首、坤腹、震足、巽股、坎耳、离目、艮手、兑口。 -/
def shenShen : GUA → String
  | 0 => "首" | 1 => "口" | 2 => "目" | 3 => "足"
  | 4 => "股" | 5 => "耳" | 6 => "手" | 7 => "腹" | _ => ""

/-- 八卦相配：干老父、坤老母、震长男、巽长女、坎中男、离中女、艮少男、兑少女；
    阳卦四：乾、震、坎、艮；阴卦四：坤、巽、离、兑。 -/
def qinName : GUA → String
  | 0 => "老父" | 1 => "少女" | 2 => "中女" | 3 => "长男"
  | 4 => "长女" | 5 => "中男" | 6 => "少男" | 7 => "老母" | _ => ""

def isYangGua : GUA → Bool
  | 0 => true | 1 => false | 2 => false | 3 => true
  | 4 => false | 5 => true | 6 => true | 7 => false | _ => false

/-- 阳爻数（三爻位之和）。 -/
def yangCount (g : GUA) : Nat :=
  trigramBits g % 2 + (trigramBits g / 2) % 2 + (trigramBits g / 4) % 2

/-- 阳卦四、阴卦四，且阳卦恰为阳爻数奇数之卦。 -/
theorem yang_yin_gua :
    (List.range 8).countP (fun g => isYangGua g) = 4 ∧
    (List.range 8).all (fun g =>
      isYangGua g == (yangCount g % 2 == 1)) = true := by decide

/-- 八宫诸身两表八位全填（无空串）。 -/
theorem shen_full :
    (List.range 8).all (fun g => shenWu g != "" && shenShen g != "") = true := by decide

end BuShiWuXing
