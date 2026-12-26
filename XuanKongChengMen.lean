/-!
# 玄空城门诀与令星入囚 · 城门得令条件、地运（底本《玄空阳宅风水学理与运用》第十二节、第十三节）

钉死命题：
1. 城门法：以缺口所在宫的运星入中，按「山向元龙」在该运星所配卦宫取同元龙山，依其阴阳顺逆飞布；
   看当运令星是否飞临该宫。
2. 城门得令定理：对任一元运、任一非中宫、任一元龙，
   「飞临城门宫之星＝当运令星」当且仅当「所取同元龙山属阴（逆飞）」。
   即底本「飞星为阳顺飞者必非令星到城门，飞星为阴逆飞者一定是令星到城门」。
3. 底本二例：一运巽山乾向（天元）坎宫缺口，坎宫运星六白，乾宫天元乾属阳顺飞，飞临坎宫二黑（非令星）；
   二运同局，坎宫运星七赤，兑宫天元酉属阴逆飞，飞临坎宫二黑（恰二运令星）。
4. 正向入囚：向首宫运星所值之元运即入囚之运；七运巽山乾向与七运辰山戌向向首运星皆八白，
   八运入囚，地运二十年。
5. 正向入囚之运必晚于当运：运盘当运数只在中宫，故向首宫运星恒不等于当运数；
   入囚距当运之差恰为向首宫在飞星序中的位次（1..8），地运＝20×该位次（1..8 倍，与当运无关）。
   （底本只举七运向首八白地运二十年一例，此式为本轮由该例推得并全枚举核对。）
6. 运星五黄无卦：底本于城门未言五黄取何阴阳，此处取逆；定理 2 对任取方向皆成立，
   故五黄取逆不影响得令判据（顺飞必不得令星）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 紫白飞星布序：中—乾—兑—艮—离—坎—坤—震—巽。 -/
def cmFei : List String := ["中","乾","兑","艮","离","坎","坤","震","巽"]

/-- 书内九宫格输出序。 -/
def cmGrid : List String := ["巽","离","坤","震","中","兑","艮","坎","乾"]

/-- 八卦宫环序（不含中）。 -/
def cmGongRing : List String := ["坎","艮","震","巽","离","坤","兑","乾"]

/-- 表内下标。 -/
def cmIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + cmIdx s t

/-- 查表取值。 -/
def cmVal (l : List (String × Nat)) (p : String) : Nat :=
  match l with
  | [] => 0
  | (a, v) :: t => if a == p then v else cmVal t p

/-- 飞星：自 startPos 起沿飞星序布数。 -/
def cmFeiAt (startPos : String) (startVal : Nat) (up : Bool) : List (String × Nat) :=
  let k0 := cmIdx startPos cmFei
  (List.range 9).map fun k =>
    let pos := cmFei.getD ((k0 + k) % 9) "中"
    let v := ((startVal - 1 + (if up then k else (9 - k) % 9)) % 9) + 1
    (pos, v)

/-- 按九宫格序取数。 -/
def cmPanOf (startPos : String) (startVal : Nat) (up : Bool) : List Nat :=
  let d := cmFeiAt startPos startVal up
  cmGrid.map (cmVal d)

/-- 二十四山：山、宫、元龙、阴阳。 -/
def cmShan : List (String × String × Nat × Bool) :=
  [("壬","坎",0,true),("子","坎",1,false),("癸","坎",2,false),
   ("丑","艮",0,false),("艮","艮",1,true),("寅","艮",2,true),
   ("甲","震",0,true),("卯","震",1,false),("乙","震",2,false),
   ("辰","巽",0,false),("巽","巽",1,true),("巳","巽",2,true),
   ("丙","离",0,true),("午","离",1,false),("丁","离",2,false),
   ("未","坤",0,false),("坤","坤",1,true),("申","坤",2,true),
   ("庚","兑",0,true),("酉","兑",1,false),("辛","兑",2,false),
   ("戌","乾",0,false),("乾","乾",1,true),("亥","乾",2,true)]

/-- 取一山的表行。 -/
def cmRow (s : String) : String × String × Nat × Bool :=
  (cmShan.filter (fun r => r.1 == s)).head!

def cmGong (s : String) : String := (cmRow s).2.1
def cmYuan (s : String) : Nat := (cmRow s).2.2.1
def cmYangOf (s : String) : Bool := (cmRow s).2.2.2

/-- 某宫某元龙之山。 -/
def cmShanAt (g : String) (yuan : Nat) : String :=
  (cmShan.filter (fun r => r.2.1 == g && r.2.2.1 == yuan)).head!.1

/-- 运星配卦。 -/
def cmGuaOfNum (n : Nat) : String :=
  match n with
  | 1 => "坎" | 2 => "坤" | 3 => "震" | 4 => "巽" | 6 => "乾" | 7 => "兑" | 8 => "艮" | 9 => "离" | _ => ""

/-- 运盘。 -/
def cmYun (y : Nat) : List Nat := cmPanOf "中" y true

/-- 某宫运星。 -/
def cmStarAtGong (y : Nat) (g : String) : Nat :=
  cmVal (cmGrid.zip (cmYun y)) g

/-- 城门顺逆：运星所配卦宫同元龙山之阴阳（阳顺阴逆）；五黄无卦取逆。 -/
def cmDir (y : Nat) (gap : String) (yuan : Nat) : Bool :=
  let n := cmStarAtGong y gap
  if n == 5 then false
  else cmYangOf (cmShanAt (cmGuaOfNum n) yuan)

/-- 城门飞盘：运星入中，按 cmDir 飞布，九宫格序。 -/
def cmGatePan (y : Nat) (gap : String) (yuan : Nat) : List Nat :=
  cmPanOf "中" (cmStarAtGong y gap) (cmDir y gap yuan)

/-- 飞临城门宫之星。 -/
def cmGateVal (y : Nat) (gap : String) (yuan : Nat) : Nat :=
  cmVal (cmGrid.zip (cmGatePan y gap yuan)) gap

/-- 正向入囚之运：向首宫运星。 -/
def cmRuyinYun (y : Nat) (xiang : String) : Nat :=
  cmStarAtGong y (cmGong xiang)

/-- 地运年数：入囚之运减当运，每运二十年（本轮由书例推得）。 -/
def cmDiYun (y : Nat) (xiang : String) : Nat :=
  20 * ((cmRuyinYun y xiang + 9 - y) % 9)

/-! ## 一、城门得令定理 -/

/-- 城门得令：飞临城门宫之星为当运令星，当且仅当所取同元龙山属阴（逆飞）。 -/
theorem cmGate_yin :
    (List.range 9).all (fun i =>
      (List.range 8).all (fun j =>
        (List.range 3).all (fun yuan =>
          let y := i + 1
          let g := cmGongRing.getD j ""
          (cmGateVal y g yuan == y) == !(cmDir y g yuan)))) = true := by decide

/-- 顺飞者必非令星：凡 cmDir 为阳（true），飞临城门宫之星不等于当运数。 -/
theorem cmGate_yang_not_ling :
    (List.range 9).all (fun i =>
      (List.range 8).all (fun j =>
        (List.range 3).all (fun yuan =>
          let y := i + 1
          let g := cmGongRing.getD j ""
          if cmDir y g yuan then (cmGateVal y g yuan != y) else true))) = true := by decide

/-- 城门飞盘九宫仍是 1..9 的排列，中宫恰为运星。 -/
theorem cmGatePan_perm :
    (List.range 9).all (fun i =>
      (List.range 8).all (fun j =>
        (List.range 3).all (fun yuan =>
          let y := i + 1
          let g := cmGongRing.getD j ""
          let p := cmGatePan y g yuan
          p.length == 9 && p.eraseDups.length == 9 &&
          p.all (fun v => 1 <= v && v <= 9) &&
          cmVal (cmGrid.zip p) "中" == cmStarAtGong y g))) = true := by decide

/-! ## 二、底本二例 -/

/-- 一运巽山乾向，坎宫缺口：坎宫运星六白，天元乾属阳顺飞，飞临坎宫二黑，非令星，不吉。 -/
theorem cmExample_yi :
    cmStarAtGong 1 "坎" = 6 ∧
    cmShanAt (cmGuaOfNum 6) 1 = "乾" ∧
    cmYangOf "乾" = true ∧
    cmDir 1 "坎" 1 = true ∧
    cmGateVal 1 "坎" 1 = 2 ∧
    cmGateVal 1 "坎" 1 ≠ 1 ∧
    cmGatePan 1 "坎" 1 = [5,1,3,4,6,8,9,2,7] := by decide

/-- 二运同局：坎宫运星七赤，天元酉属阴逆飞，飞临坎宫二黑，恰二运令星，吉。 -/
theorem cmExample_er :
    cmStarAtGong 2 "坎" = 7 ∧
    cmShanAt (cmGuaOfNum 7) 1 = "酉" ∧
    cmYangOf "酉" = false ∧
    cmDir 2 "坎" 1 = false ∧
    cmGateVal 2 "坎" 1 = 2 ∧
    cmGatePan 2 "坎" 1 = [8,3,1,9,7,5,4,2,6] := by decide

/-! ## 三、正向入囚与地运 -/

/-- 七运巽山乾向：向首乾宫运星八白，八运入囚，地运二十年。 -/
theorem cmRuyin_xun_qian :
    cmRuyinYun 7 "乾" = 8 ∧
    cmRuyinYun 7 "巽" = 6 ∧
    cmDiYun 7 "乾" = 20 := by decide

/-- 七运辰山戌向：戌属乾宫，向首运星亦八白，八运入囚，地运二十年。 -/
theorem cmRuyin_chen_xu :
    cmGong "戌" = "乾" ∧
    cmRuyinYun 7 "戌" = 8 ∧
    cmDiYun 7 "戌" = 20 := by decide

/-- 正向入囚之运必晚于当运：任一元运、任一山向，向首宫运星不等于当运数。 -/
theorem cmRuyin_not_now :
    (List.range 9).all (fun i =>
      cmShan.all (fun r =>
        cmRuyinYun (i + 1) r.1 != i + 1)) = true := by decide

/-- 地运＝20×向首宫在飞星序中的位次（1..8），与当运无关。 -/
theorem cmDiYun_index :
    (List.range 9).all (fun i =>
      cmShan.all (fun r =>
        cmDiYun (i + 1) r.1 == 20 * cmIdx (cmGong r.1) cmFei)) = true := by decide

/-- 地运为二十年之 1..8 倍，必不为零、必不满二十年。 -/
theorem cmDiYun_range :
    (List.range 9).all (fun i =>
      cmShan.all (fun r =>
        let d := cmDiYun (i + 1) r.1
        d % 20 == 0 && 20 <= d && d <= 160)) = true := by decide

/-- 入囚之运可由当运与地运反推：当运 + 地运/20 折回九运即向首运星。 -/
theorem cmRuyin_recover :
    (List.range 9).all (fun i =>
      cmShan.all (fun r =>
        let y := i + 1
        let d := cmDiYun y r.1 / 20
        (((y - 1 + d) % 9) + 1) == cmRuyinYun y r.1)) = true := by decide
