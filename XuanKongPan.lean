/-!
# 玄空飞星排盘 · 二十四山、三元龙、山向飞星（底本《第五篇 阳宅运用篇》）

钉死命题：
1. 二十四山分八宫（每宫三山：地元、天元、人元），三元龙各八山，阴阳各十二山。
2. 运盘：y 运入中顺飞，九宫为 1..9 的排列；七运盘 [6,2,4,5,7,9,1,3,8]、八运盘 [7,3,5,6,8,1,2,4,9]。
3. 山星／向星：该宫运星 n 入中；n≠5 时取运星所配之卦，在卦宫找与坐／向同元龙之山，阳顺阴逆；
   n＝5 五黄无卦，直接用本山阴阳（七运卯山逆飞、甲山顺飞，两例皆核）。
4. 书内四张盘逐格全同：七运午山子向、巽山乾向、卯山酉向、丁山癸向。
5. 双星会向（七运午山子向：山星 7、向星 7 同到向首坎宫）；上山下水（七运巽山乾向：山星 7 到乾、向星 7 到巽）。
6. 合十：七运丁山癸向，运盘与向星九宫逐格相加皆 10。
7. 八卦配九星五行：乾武曲金、坤巨门土、震禄存木、巽文曲木、坎贪狼水、离右弼火、艮左辅土、兑七赤金（金二木二土二水火各一）。
8. 五行通关：凡 a 克 b，必有唯一 c 使 a 生 c 且 c 生 b。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 紫白飞星布序：中—乾—兑—艮—离—坎—坤—震—巽。 -/
def xkFei : List String := ["中","乾","兑","艮","离","坎","坤","震","巽"]

/-- 书内九宫格输出序（上排巽离坤、中排震中兑、下排艮坎乾）。 -/
def xkGrid : List String := ["巽","离","坤","震","中","兑","艮","坎","乾"]

/-- 表内下标。 -/
def xkIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + xkIdx s t

/-- 查表取值（键为 String）。 -/
def xkVal (l : List (String × Nat)) (p : String) : Nat :=
  match l with
  | [] => 0
  | (a, v) :: t => if a == p then v else xkVal t p

/-- 飞星：自 startPos 起沿飞星序布数，startVal 起，up 顺飞、否则逆飞；返回「宫→数」表。 -/
def xkFeiAt (startPos : String) (startVal : Nat) (up : Bool) : List (String × Nat) :=
  let k0 := xkIdx startPos xkFei
  (List.range 9).map fun k =>
    let pos := xkFei.getD ((k0 + k) % 9) "中"
    let v := ((startVal - 1 + (if up then k else (9 - k) % 9)) % 9) + 1
    (pos, v)

/-- 按九宫格序取数。 -/
def xkPan (startPos : String) (startVal : Nat) (up : Bool) : List Nat :=
  let d := xkFeiAt startPos startVal up
  xkGrid.map (xkVal d)

/-- 二十四山：山、宫、元龙（0 地元 / 1 天元 / 2 人元）、阴阳（true 阳）。 -/
def xkShan : List (String × String × Nat × Bool) :=
  [("壬","坎",0,true),("子","坎",1,false),("癸","坎",2,false),
   ("丑","艮",0,false),("艮","艮",1,true),("寅","艮",2,true),
   ("甲","震",0,true),("卯","震",1,false),("乙","震",2,false),
   ("辰","巽",0,false),("巽","巽",1,true),("巳","巽",2,true),
   ("丙","离",0,true),("午","离",1,false),("丁","离",2,false),
   ("未","坤",0,false),("坤","坤",1,true),("申","坤",2,true),
   ("庚","兑",0,true),("酉","兑",1,false),("辛","兑",2,false),
   ("戌","乾",0,false),("乾","乾",1,true),("亥","乾",2,true)]

/-- 取一山的表行。 -/
def xkRow (s : String) : String × String × Nat × Bool :=
  (xkShan.filter (fun r => r.1 == s)).head!

def xkGong (s : String) : String := (xkRow s).2.1
def xkYuan (s : String) : Nat := (xkRow s).2.2.1
def xkYangOf (s : String) : Bool := (xkRow s).2.2.2

/-- 某宫某元龙之山。 -/
def xkShanAt (g : String) (yuan : Nat) : String :=
  (xkShan.filter (fun r => r.2.1 == g && r.2.2.1 == yuan)).head!.1

/-- 运星配卦：一坎二坤三震四巽六乾七兑八艮九离；五黄无卦（返回空串）。 -/
def xkGuaOfNum (n : Nat) : String :=
  match n with
  | 1 => "坎" | 2 => "坤" | 3 => "震" | 4 => "巽" | 6 => "乾" | 7 => "兑" | 8 => "艮" | 9 => "离" | _ => ""

/-- 运盘：y 运入中顺飞。 -/
def xkYun (y : Nat) : List Nat := xkPan "中" y true

/-- 山星／向星盘：以 dir 宫运星入中，按 dir 同元龙在运卦宫所取之山的阴阳定顺逆；五黄无卦则用本山阴阳。 -/
def xkStarPan (y : Nat) (dir : String) : List Nat :=
  let yp := xkYun y
  let n := xkVal (xkGrid.zip yp) (xkGong dir)
  let up := if n == 5 then xkYangOf dir
            else xkYangOf (xkShanAt (xkGuaOfNum n) (xkYuan dir))
  xkPan "中" n up

/-! ## 一、二十四山与三元龙 -/

/-- 二十四山：24 名互异，每宫 3 山，三元龙各 8，阴阳各 12。 -/
theorem xkShan_24 :
    xkShan.length = 24 ∧
    (xkShan.map (·.1)).eraseDups.length = 24 ∧
    (xkShan.filter (fun r => r.2.2.1 == 0)).length = 8 ∧
    (xkShan.filter (fun r => r.2.2.1 == 1)).length = 8 ∧
    (xkShan.filter (fun r => r.2.2.1 == 2)).length = 8 ∧
    (xkShan.filter (fun r => r.2.2.2 == true)).length = 12 ∧
    (xkShan.filter (fun r => r.2.2.2 == false)).length = 12 := by decide

/-- 阳十二山即 乾坤艮巽甲庚丙壬寅申巳亥，阴十二山即 子午卯酉辰戌丑未乙辛丁癸。 -/
theorem xkShan_yinyang :
    (xkShan.filter (fun r => r.2.2.2 == true)).map (·.1) =
      ["壬","艮","寅","甲","巽","巳","丙","坤","申","庚","乾","亥"] ∧
    (xkShan.filter (fun r => r.2.2.2 == false)).map (·.1) =
      ["子","癸","丑","卯","乙","辰","午","丁","未","酉","辛","戌"] := by decide

/-! ## 二、运盘 -/

/-- 运盘九宫为 1..9 的排列，且中宫恰为运数。 -/
theorem xkYun_perm :
    (List.range 9).all (fun i =>
      let p := xkYun (i + 1)
      p.length == 9 && p.eraseDups.length == 9 &&
      p.all (fun v => 1 <= v && v <= 9) &&
      xkVal (xkGrid.zip p) "中" == i + 1) = true := by decide

/-- 七运盘（九宫序 巽离坤震中兑艮坎乾）。 -/
theorem xkYun7 : xkYun 7 = [6,2,4,5,7,9,1,3,8] := by decide

/-- 八运盘。 -/
theorem xkYun8 : xkYun 8 = [7,3,5,6,8,1,2,4,9] := by decide

/-! ## 三、四张书盘逐格核对 -/

/-- 七运午山子向。 -/
theorem xkChart_wu_zi :
    xkStarPan 7 "午" = [1,6,8,9,2,4,5,7,3] ∧
    xkStarPan 7 "子" = [4,8,6,5,3,1,9,7,2] := by decide

/-- 七运巽山乾向。 -/
theorem xkChart_xun_qian :
    xkStarPan 7 "巽" = [5,1,3,4,6,8,9,2,7] ∧
    xkStarPan 7 "乾" = [7,3,5,6,8,1,2,4,9] := by decide

/-- 七运卯山酉向。 -/
theorem xkChart_mao_you :
    xkStarPan 7 "卯" = [6,1,8,7,5,3,2,9,4] ∧
    xkStarPan 7 "酉" = [1,5,3,2,9,7,6,4,8] := by decide

/-- 七运丁山癸向（与午山子向同盘：同元龙同宫故同）。 -/
theorem xkChart_ding_gui :
    xkStarPan 7 "丁" = [1,6,8,9,2,4,5,7,3] ∧
    xkStarPan 7 "癸" = [4,8,6,5,3,1,9,7,2] := by decide

/-! ## 四、格局三例 -/

/-- 双星会向：七运午山子向，山星 7、向星 7 同到向首坎宫。 -/
theorem xkShuangxing_wu_zi :
    xkVal (xkGrid.zip (xkStarPan 7 "午")) "坎" = 7 ∧
    xkVal (xkGrid.zip (xkStarPan 7 "子")) "坎" = 7 := by decide

/-- 上山下水：七运巽山乾向，山星 7 到向首乾宫、向星 7 到坐山巽宫。 -/
theorem xkShangshan_xiaoshui :
    xkVal (xkGrid.zip (xkStarPan 7 "巽")) "乾" = 7 ∧
    xkVal (xkGrid.zip (xkStarPan 7 "乾")) "巽" = 7 := by decide

/-- 合十：七运丁山癸向，运盘与向星九宫逐格相加皆 10。 -/
theorem xkHeshi_ding_gui :
    ((xkYun 7).zip (xkStarPan 7 "癸")).all (fun p => p.1 + p.2 == 10) = true := by decide

/-! ## 五、五黄无卦 -/

/-- 五黄无卦：运星配卦表独缺 5，其余 1,2,3,4,6,7,8,9 八数全。 -/
theorem xkWuhuang_no_gua :
    xkGuaOfNum 5 = "" ∧
    ((List.range 9).filter (fun i => xkGuaOfNum (i + 1) != "")).map (fun i => i + 1) = [1,2,3,4,6,7,8,9] := by decide

/-- 五黄入中用本山阴阳：七运震宫运星 5，卯（阴）逆飞、甲（阳）顺飞。 -/
theorem xkWuhuang_benshan :
    xkVal (xkGrid.zip (xkYun 7)) "震" = 5 ∧
    xkStarPan 7 "卯" = [6,1,8,7,5,3,2,9,4] ∧
    xkStarPan 7 "甲" = [4,9,2,3,5,7,8,1,6] := by decide

/-! ## 六、八卦配九星五行与五行通关 -/

/-- 八卦配九星（书 p 乾武曲金、坤巨门土、震禄存木、巽文曲木、坎贪狼水、离右弼火、艮左辅土、兑七赤金）。 -/
def xkGuaStar : List (String × String × String) :=
  [("乾","武曲","金"),("坤","巨门","土"),("震","禄存","木"),("巽","文曲","木"),
   ("坎","贪狼","水"),("离","右弼","火"),("艮","左辅","土"),("兑","七赤","金")]

/-- 八卦配九星：八卦全，五行 金二木二土二水一火一。 -/
theorem xkGuaxing :
    xkGuaStar.length = 8 ∧
    (xkGuaStar.map (·.1)).eraseDups.length = 8 ∧
    (xkGuaStar.map (·.2.1)).eraseDups.length = 8 ∧
    (xkGuaStar.filter (fun r => r.2.2 == "金")).length = 2 ∧
    (xkGuaStar.filter (fun r => r.2.2 == "木")).length = 2 ∧
    (xkGuaStar.filter (fun r => r.2.2 == "土")).length = 2 ∧
    (xkGuaStar.filter (fun r => r.2.2 == "水")).length = 1 ∧
    (xkGuaStar.filter (fun r => r.2.2 == "火")).length = 1 := by decide

/-- 五行相生相克。 -/
def xkWx5 : List String := ["木","火","土","金","水"]
def xkSheng : List (String × String) := [("木","火"),("火","土"),("土","金"),("金","水"),("水","木")]
def xkKe : List (String × String) := [("木","土"),("土","水"),("水","火"),("火","金"),("金","木")]

/-- 五行通关：凡 a 克 b，恰有唯一 c 使 a 生 c 且 c 生 b。 -/
theorem xkWuxing_tongguan :
    xkWx5.all (fun a => xkWx5.all (fun b =>
      if xkKe.contains (a, b) then
        (xkWx5.filter (fun c => xkSheng.contains (a, c) && xkSheng.contains (c, b))).length == 1
      else true)) = true := by decide

/-- 生克表各五行一条出、一条入：生为五环，克为五角星（互异对）。 -/
theorem xkWuxing_rings :
    xkSheng.length = 5 ∧ xkKe.length = 5 ∧
    (xkSheng.map (·.1)).eraseDups.length = 5 ∧
    (xkKe.map (·.1)).eraseDups.length = 5 ∧
    (xkSheng.map (·.2)).eraseDups.length = 5 ∧
    (xkKe.map (·.2)).eraseDups.length = 5 := by decide
