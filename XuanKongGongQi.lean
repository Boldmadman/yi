/-!
# 玄空下卦·山向飞星九运盘（底本 b7_02《玄空阳宅实例》「廿四山九运宫气图」读图补证）

底本：张渊理《玄空阳宅实例》书 99–125「廿四山九运宫气图」二十四幅。每山一页：上方大圆图
（外环二十四山、次环九星、内环运数阴阳），圆心嵌当运盘；下方八小格为余八运，每格首行为
运星汉字，格内每宫上为山星、下为向星两位数字。

本模块钉死：
1. 下卦排盘法（书页自证，与通行法同）：运星入中顺飞（中→乾→兑→艮→离→坎→坤→震→巽）；
   山星＝坐山宫之运盘星入中，向星＝向宫（对宫同元龙）之运盘星入中；顺逆取「该星本宫中
   与山（向）同元龙之山」之阴阳（天元 乾坤艮巽阳／子午卯酉阴；地元 甲庚丙壬阳／辰戌丑未阴；
   人元 寅申巳亥阳／癸乙辛丁阴）；运盘星为 5 则改用本山（向）自身阴阳。
2. 子山午向（书 99）九运 × 九宫 × 山/向 共 162 数，与复算逐格相符。
3. 癸山丁向（书 100）八小格与子山午向全同；天元、人元同宫八对山九运盘皆同 → 二十四山只十六种盘。
4. 丑山未向（书 101）整页错位一宫：所印每格之数即复算盘顺时针下一宫之数（运星同步错位），
   中宫不动；二十四山中无一山盘与之相符 → 图错位而规则不误。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace XuanKongGongQi

/-- 九宫格位序（读数序）：0 巽、1 离、2 坤、3 震、4 中、5 兑、6 艮、7 坎、8 乾。 -/
def xkFlight : List Nat := [4, 8, 5, 6, 1, 7, 2, 3, 0]

/-- 格位在顺飞序中之位次（0 起），即 `xkFlight` 之逆表。 -/
def xkPos : List Nat := [8, 4, 6, 7, 0, 2, 3, 5, 1]

/-- 宫序（0 坎、1 艮、2 震、3 巽、4 离、5 坤、6 兑、7 乾）→ 格位序。 -/
def xkGongCell : List Nat := [7, 6, 3, 0, 1, 2, 5, 8]

/-- 运盘（格位序）：运星 y 入中顺飞。 -/
def xkYunPan (y : Nat) : List Nat :=
  (List.range 9).map (fun i => ((y - 1 + xkPos.getD i 0) % 9) + 1)

/-- 运盘在某宫（宫序）之星。 -/
def xkYun (y g : Nat) : Nat := (xkYunPan y).getD (xkGongCell.getD g 0) 0

/-- 二十四山：山名、宫序、元龙（0 地元、1 天元、2 人元）、阴阳（true 阳）。 -/
def xkShan : List (String × Nat × Nat × Bool) :=
  [ ("壬",0,0,true), ("子",0,1,false), ("癸",0,2,false)
  , ("丑",1,0,false), ("艮",1,1,true), ("寅",1,2,true)
  , ("甲",2,0,true), ("卯",2,1,false), ("乙",2,2,false)
  , ("辰",3,0,false), ("巽",3,1,true), ("巳",3,2,true)
  , ("丙",4,0,true), ("午",4,1,false), ("丁",4,2,false)
  , ("未",5,0,false), ("坤",5,1,true), ("申",5,2,true)
  , ("庚",6,0,true), ("酉",6,1,false), ("辛",6,2,false)
  , ("戌",7,0,false), ("乾",7,1,true), ("亥",7,2,true) ]

/-- 二十四山名（各一见）。 -/
def xkShanNames : List String := xkShan.map (·.1)

/-- 某宫某元龙之山（名、阴阳）。 -/
def xkShanOf (g y : Nat) : String × Bool :=
  ((xkShan.filter (fun p => p.2.1 == g && p.2.2.1 == y)).map (fun p => (p.1, p.2.2.2))).headD ("", false)

/-- 某山（宫、元龙、阴阳）。 -/
def xkLookup (s : String) : Nat × Nat × Bool :=
  ((xkShan.filter (fun p => p.1 == s)).map (fun p => (p.2.1, p.2.2.1, p.2.2.2))).headD (0, 0, false)

/-- 九星本宫（宫序，下标＝星数−1；五黄无宫，记 9 为占位）。 -/
def xkStarGong : List Nat := [0, 5, 2, 3, 9, 7, 6, 1, 4]

/-- 入中之星顺逆：取山（向）之元龙，查该星本宫中同元龙之山阴阳；星为 5 则用本山（向）阴阳。 -/
def xkForward (star yuan : Nat) (own : Bool) : Bool :=
  if star == 5 then own else (xkShanOf (xkStarGong.getD (star - 1) 0) yuan).2

/-- 飞星盘（格位序）：star 入中，顺（true）／逆（false）飞。 -/
def xkFly (star : Nat) (fwd : Bool) : List Nat :=
  (List.range 9).map (fun i =>
    let k := xkPos.getD i 0
    if fwd then ((star - 1 + k) % 9) + 1 else ((star - 1 + 9 - k) % 9) + 1)

/-- 山星盘：坐山 s、运 y。 -/
def xkShanPan (s : String) (y : Nat) : List Nat :=
  let l := xkLookup s
  let star := xkYun y l.1
  xkFly star (xkForward star l.2.1 l.2.2)

/-- 向星盘：向＝对宫同元龙（宫序 +4 模 8）。 -/
def xkXiangPan (s : String) (y : Nat) : List Nat :=
  let l := xkLookup s
  let g := (l.1 + 4) % 8
  let star := xkYun y g
  xkFly star (xkForward star l.2.1 (xkShanOf g l.2.1).2)

/-- 一山一运之盘（每宫「山星·向星」两位数，格位序）。 -/
def xkNumChart (s : String) (y : Nat) : List Nat :=
  ((xkShanPan s y).zip (xkXiangPan s y)).map (fun p => p.1 * 10 + p.2)

/-- 书 99（子山午向）页所印九运表：每运九宫之「山星·向星」。 -/
def xkZiTable : List (List (Nat × Nat)) :=
  [ [(5,6), (1,1), (3,8), (4,7), (6,5), (8,3), (9,2), (2,9), (7,4)]
  , [(8,5), (3,1), (1,3), (9,4), (7,6), (5,8), (4,9), (2,2), (6,7)]
  , [(7,8), (3,3), (5,1), (6,9), (8,7), (1,5), (2,4), (4,2), (9,6)]
  , [(1,7), (5,3), (3,5), (2,6), (9,8), (7,1), (6,2), (4,4), (8,9)]
  , [(2,1), (6,5), (4,3), (3,2), (1,9), (8,7), (7,6), (5,4), (9,8)]
  , [(1,2), (6,6), (8,4), (9,3), (2,1), (4,8), (5,7), (7,5), (3,9)]
  , [(4,1), (8,6), (6,8), (5,9), (3,2), (1,4), (9,5), (7,7), (2,3)]
  , [(3,4), (8,8), (1,6), (2,5), (4,3), (6,1), (7,9), (9,7), (5,2)]
  , [(6,3), (1,8), (8,1), (7,2), (5,4), (3,6), (2,7), (9,9), (4,5)] ]

/-- 书 99 页八小格之运序（上排 四三二一、下排 九七六五），圆心为八运。 -/
def xkZiSmall : List Nat := [4, 3, 2, 1, 9, 7, 6, 5]

/-- 天元、人元同宫之八对山。 -/
def xkPairSame : List (String × String) :=
  [ ("子","癸"), ("艮","寅"), ("卯","乙"), ("巽","巳")
  , ("午","丁"), ("坤","申"), ("酉","辛"), ("乾","亥") ]

/-- 顺时针下一宫（格位序）：巽→离→坤→兑→乾→坎→艮→震→巽，中宫不动。 -/
def xkCw : List Nat := [1, 2, 5, 0, 4, 8, 3, 6, 7]

/-- 按顺时针下一宫取数（错位一宫之置换）。 -/
def xkShift (ls : List Nat) : List Nat :=
  (List.range 9).map (fun i => ls.getD (xkCw.getD i 0) 0)

/-- 书 101（丑山未向）页圆心格所印八运数字（格位序，每格两位）。 -/
def xkChouPrint8 : List Nat := [71, 58, 93, 36, 25, 14, 47, 82, 69]

/-- 书 101 页圆心格所印运星（格位序）。 -/
def xkChouYun8 : List Nat := [3, 5, 1, 7, 8, 9, 6, 2, 4]

/-- 顺飞序与格位逆表互证。 -/
theorem xk_pos_flight :
    (List.range 9).all (fun i => xkFlight.getD (xkPos.getD i 0) 0 == i) = true := by decide

/-- 八运运盘（格位序）：七三五／六八一／二四九。 -/
theorem xk_yunpan_8 : xkYunPan 8 = [7, 3, 5, 6, 8, 1, 2, 4, 9] := by decide

/-- 二十四山恰二十四、名各一见，元龙各八。 -/
theorem xk_shan_24 :
    xkShanNames.length = 24 ∧ xkShanNames.eraseDups.length = 24 ∧
    (xkShan.filter (fun p => p.2.2.1 == 0)).length = 8 ∧
    (xkShan.filter (fun p => p.2.2.1 == 1)).length = 8 ∧
    (xkShan.filter (fun p => p.2.2.1 == 2)).length = 8 ∧
    (xkShan.filter (fun p => p.2.2.2)).length = 12 := by decide

/-- 子山午向九运表（162 数）与复算逐格相符。 -/
theorem xk_zi_162 :
    xkZiTable.length = 9 ∧
    (List.range 9).all (fun k =>
      (xkShanPan "子" (k+1)).zip (xkXiangPan "子" (k+1)) == xkZiTable.getD k []) = true := by
  decide

/-- 表为九运 × 九宫，共 81 宫、162 数。 -/
theorem xk_zi_count :
    (xkZiTable.map (fun r => r.length)) = [9,9,9,9,9,9,9,9,9] ∧
    (xkZiTable.map (fun r => r.length)).foldl (· + ·) 0 = 81 := by decide

/-- 书 99 页图式：八小格之运序加圆心八运，恰为九运各一见。 -/
theorem xk_zi_page :
    (xkZiSmall ++ [8]).length = 9 ∧ (xkZiSmall ++ [8]).eraseDups.length = 9 ∧
    (xkZiSmall ++ [8]).all (fun n => 1 ≤ n && n ≤ 9) = true := by decide

/-- 九运子山午向含五黄之例：坎宫运盘得五，山星入中为 5，改用本山（子，阴）逆飞。 -/
theorem xk_zi_9_wu :
    xkYun 9 0 = 5 ∧ xkForward 5 1 false = false ∧
    (xkShanPan "子" 9)[4]! = 5 ∧ (xkShanPan "子" 9)[0]! = 6 := by decide

/-- 癸山丁向（书 100）八小格与子山午向全同：天元、人元同宫八对山九运盘皆同。 -/
theorem xk_tian_ren_same :
    xkPairSame.all (fun p => (List.range 9).all (fun k =>
      xkShanPan p.1 (k+1) == xkShanPan p.2 (k+1) &&
      xkXiangPan p.1 (k+1) == xkXiangPan p.2 (k+1))) = true := by decide

/-- 每运二十四山只得十六种盘（天元＝人元，八宫 × 地元／天人元二类）。 -/
theorem xk_charts_16 :
    (List.range 9).all (fun k =>
      (xkShanNames.map (fun s => xkShanPan s (k+1) ++ xkXiangPan s (k+1))).eraseDups.length == 16) = true := by
  decide

/-- 丑山未向八运复算盘（格位序）：36 71 58／47 25 93／82 69 14。 -/
theorem xk_chou_calc :
    xkNumChart "丑" 8 = [36, 71, 58, 47, 25, 93, 82, 69, 14] := by decide

/-- 书 101 页错位一宫：所印数字与运星皆＝复算盘顺时针下一宫之数（中宫不动）。 -/
theorem xk_chou_shift :
    xkChouPrint8 = xkShift (xkNumChart "丑" 8) ∧
    xkChouYun8 = xkShift (xkYunPan 8) ∧
    xkNumChart "丑" 8 != xkChouPrint8 := by decide

/-- 所印之盘非他山：二十四山八运盘无一与之相符（知为错位，非山名误标）。 -/
theorem xk_chou_not_other :
    xkShanNames.all (fun s => !(xkNumChart s 8 == xkChouPrint8)) = true := by decide

end XuanKongGongQi
