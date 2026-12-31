/-!
# 易缘真传阳宅风水玄机 · 二十四山挨星图（底本 b6_10 p26–p37，二十四图）——起例破解

钉死命题：
1. 二十四山挨星图共二十四幅（p26–p37，双页合拍六页，每页四幅），每幅环列二十四山、
   外环八宫神数，每三山同数，即八宫各一神数。图以**南在上**（午在顶，箭头指向「向」），
   读图须按南上定位；每幅八数皆 1 至 8 各一见，无 9（九神数之「9 同八」故不入图）。
2. **起例（本轮破解）＝地母翻卦（辅星卦）**：自坐山本卦起，依次变上、中、下、中、上、中、下爻，
   七变所得七卦配贪狼 1、巨门 2、禄存 3、文曲 4、廉贞 5、武曲 6、破军 7，本卦配辅弼 8。
   此即八宅游年九星之翻卦起例，底本「元运衰旺用法在面授弟子班中点破玄机」所指者，
   其方位吉凶之数并不随元运变（底本 p25 明言「上中下三元均可通用，吉凶方位永远不变」）。
3. 二十四图逐图读出的八宫数，与按第 2 条起例复算者 **24×8＝192 格全同**（`yax_tu_match`）。
4. 二十四山按「一卦三山」分为八组（壬子癸坎、丑艮寅艮、甲卯乙震、辰巽巳巽、
   丙午丁离、未坤申坤、庚酉辛兑、戌乾亥乾），故二十四图实只八种图，每种三山共用（`yax_eight`）。
5. 断语所引神数合图：壬山丙向「门在辰方为 1 数」（辰在巽宫，巽＝1）、「灶在艮方为 2 数」（艮＝2）、
   「东南方位属一数」（巽＝东南＝1）；甲山庚向「开庚门为七数」（庚在兑宫，兑＝7）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace YiYuanAiXing

/-- 八卦三爻（初、中、上；1 阳、0 阴）。 -/
def yaxYao : List (String × List Nat) :=
  [("乾",[1,1,1]),("兑",[1,1,0]),("离",[1,0,1]),("震",[1,0,0]),
   ("巽",[0,1,1]),("坎",[0,1,0]),("艮",[0,0,1]),("坤",[0,0,0])]

/-- 卦之三爻。 -/
def yaxYaoOf (g : String) : List Nat :=
  ((yaxYao.filter (fun t => t.1 == g)).map (·.2)).headD [0,0,0]

/-- 三爻之卦名。 -/
def yaxNameOf (v : List Nat) : String :=
  ((yaxYao.filter (fun t => t.2 == v)).map (·.1)).headD ""

/-- 变第 pos 爻（0 初、1 中、2 上）。 -/
def yaxFlip (v : List Nat) (pos : Nat) : List Nat :=
  v.set pos (1 - v.getD pos 0)

/-- 地母翻卦七变之位次：上、中、下、中、上、中、下。 -/
def yaxFanSeq : List Nat := [2,1,0,1,2,1,0]

/-- 一卦之八宫挨星（翻卦起例）：自本卦起七变，得贪狼 1 至破军 7，本卦为辅弼 8。 -/
def yaxFan (g : String) : List (String × Nat) :=
  let v0 := yaxYaoOf g
  let v1 := yaxFlip v0 2
  let v2 := yaxFlip v1 1
  let v3 := yaxFlip v2 0
  let v4 := yaxFlip v3 1
  let v5 := yaxFlip v4 2
  let v6 := yaxFlip v5 1
  let v7 := yaxFlip v6 0
  [(yaxNameOf v1,1),(yaxNameOf v2,2),(yaxNameOf v3,3),(yaxNameOf v4,4),
   (yaxNameOf v5,5),(yaxNameOf v6,6),(yaxNameOf v7,7),(g,8)]

/-- 八宫（后天八卦，自坎起：坎艮震巽离坤兑乾）。 -/
def yaxGong : List String := ["坎","艮","震","巽","离","坤","兑","乾"]

/-- 翻卦所定：坐山卦 g 之下，宫 x 所得神数。 -/
def yaxNum (g x : String) : Nat :=
  ((yaxFan g).filter (fun t => t.1 == x)).map (·.2) |>.headD 0

/-- 二十四山归八宫（一卦三山）。 -/
def yaxShanGong : List (String × String) :=
  [("壬","坎"),("子","坎"),("癸","坎"),
   ("丑","艮"),("艮","艮"),("寅","艮"),
   ("甲","震"),("卯","震"),("乙","震"),
   ("辰","巽"),("巽","巽"),("巳","巽"),
   ("丙","离"),("午","离"),("丁","离"),
   ("未","坤"),("坤","坤"),("申","坤"),
   ("庚","兑"),("酉","兑"),("辛","兑"),
   ("戌","乾"),("乾","乾"),("亥","乾")]

/-- 坐山之卦。 -/
def yaxGuaOf (s : String) : String :=
  ((yaxShanGong.filter (fun t => t.1 == s)).map (·.2)).headD ""

/-- 按翻卦起例复算之八宫数（依 坎艮震巽离坤兑乾 序）。 -/
def yaxCalc (s : String) : List Nat :=
  let g := yaxGuaOf s
  yaxGong.map (fun x => yaxNum g x)

/-- 二十四山挨星图（底本 p26–p37 影印逐图读出的八宫神数，依 坎艮震巽离坤兑乾 序）。
    图以午（南）在上；每幅环列二十四山，每三山同数。 -/
def yaxTu : List (String × List Nat) :=
  [("壬",[8,2,6,1,3,7,5,4]),("子",[8,2,6,1,3,7,5,4]),("癸",[8,2,6,1,3,7,5,4]),
   ("丑",[2,8,4,7,5,1,3,6]),("艮",[2,8,4,7,5,1,3,6]),("寅",[2,8,4,7,5,1,3,6]),
   ("甲",[6,4,8,3,1,5,7,2]),("卯",[6,4,8,3,1,5,7,2]),("乙",[6,4,8,3,1,5,7,2]),
   ("辰",[1,7,3,8,6,2,4,5]),("巽",[1,7,3,8,6,2,4,5]),("巳",[1,7,3,8,6,2,4,5]),
   ("丙",[3,5,1,6,8,4,2,7]),("午",[3,5,1,6,8,4,2,7]),("丁",[3,5,1,6,8,4,2,7]),
   ("未",[7,1,5,2,4,8,6,3]),("坤",[7,1,5,2,4,8,6,3]),("申",[7,1,5,2,4,8,6,3]),
   ("庚",[5,3,7,4,2,6,8,1]),("酉",[5,3,7,4,2,6,8,1]),("辛",[5,3,7,4,2,6,8,1]),
   ("戌",[4,6,2,5,7,3,1,8]),("乾",[4,6,2,5,7,3,1,8]),("亥",[4,6,2,5,7,3,1,8])]

/-- 二十四图逐图读出的八宫数，与按地母翻卦起例复算者 24×8＝192 格全同。 -/
theorem yax_tu_match :
    yaxTu.length == 24 ∧
    (yaxTu.map (·.1)).eraseDups.length == 24 ∧
    (yaxTu.all (fun t => t.2.length == 8)) = true ∧
    (yaxTu.all (fun t => t.2 == yaxCalc t.1)) = true := by decide

/-- 八卦翻卦各有八数，恰为 1 至 8 各一见（无 9、无重）。 -/
theorem yax_fan_bijection :
    (yaxGong.all (fun g => (yaxFan g).length == 8)) = true ∧
    (yaxGong.all (fun g => ((yaxFan g).map (·.2)).eraseDups.length == 8)) = true ∧
    (yaxGong.all (fun g => ((yaxFan g).map (·.2)).all (fun n => n ≥ 1 && n ≤ 8))) = true ∧
    (yaxTu.all (fun t => !(t.2.contains 9))) = true := by decide

/-- 二十四图实只八种图：每卦三山同图，八种图互异。 -/
theorem yax_eight :
    (yaxTu.map (·.2)).eraseDups.length == 8 ∧
    (yaxGong.all (fun g => (yaxTu.filter (fun t => yaxGuaOf t.1 == g)).length == 3)) = true ∧
    (yaxShanGong.length == 24) ∧
    (yaxShanGong.map (·.1)).eraseDups.length == 24 ∧
    (yaxGong.all (fun g => (yaxShanGong.filter (fun t => t.2 == g)).length == 3)) = true := by decide

/-- 一卦三山之图全同（以八宅八种图对照二十四山）。 -/
theorem yax_tu_by_gua :
    (["壬","子","癸"].all (fun s => yaxCalc s == [8,2,6,1,3,7,5,4])) = true ∧
    (["丑","艮","寅"].all (fun s => yaxCalc s == [2,8,4,7,5,1,3,6])) = true ∧
    (["甲","卯","乙"].all (fun s => yaxCalc s == [6,4,8,3,1,5,7,2])) = true ∧
    (["辰","巽","巳"].all (fun s => yaxCalc s == [1,7,3,8,6,2,4,5])) = true ∧
    (["丙","午","丁"].all (fun s => yaxCalc s == [3,5,1,6,8,4,2,7])) = true ∧
    (["未","坤","申"].all (fun s => yaxCalc s == [7,1,5,2,4,8,6,3])) = true ∧
    (["庚","酉","辛"].all (fun s => yaxCalc s == [5,3,7,4,2,6,8,1])) = true ∧
    (["戌","乾","亥"].all (fun s => yaxCalc s == [4,6,2,5,7,3,1,8])) = true := by decide

/-- 断语所引神数合图（p20–p26）：壬山丙向 辰方 1 数（巽宫）、艮方 2 数（艮宫）、东南（巽）1 数；
    甲山庚向 庚门 7 数（兑宫）。 -/
theorem yax_duan_he_tu :
    yaxNum "坎" "巽" == 1 ∧ yaxNum "坎" "艮" == 2 ∧
    yaxNum "震" "兑" == 7 ∧
    (yaxCalc "壬").getD 3 0 == 1 ∧ (yaxCalc "壬").getD 1 0 == 2 ∧
    (yaxCalc "甲").getD 6 0 == 7 := by decide

/-- 翻卦七变次第如底本所称「地母翻卦／辅星卦」：本卦为 8，七变依次得 1 至 7，
    且第七变后恰归本卦（八变一周）。 -/
theorem yax_fan_cycle :
    yaxFanSeq == [2,1,0,1,2,1,0] ∧
    (yaxGong.all (fun g =>
      let v0 := yaxYaoOf g
      let v1 := yaxFlip v0 2
      let v2 := yaxFlip v1 1
      let v3 := yaxFlip v2 0
      let v4 := yaxFlip v3 1
      let v5 := yaxFlip v4 2
      let v6 := yaxFlip v5 1
      let v7 := yaxFlip v6 0
      let v8 := yaxFlip v7 1
      v8 == v0 && yaxNameOf v7 != g && yaxNameOf v1 != g)) = true := by decide

end YiYuanAiXing
