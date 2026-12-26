/-!
# 阳宅撮要 · 黄泉诀、分房水诀、二十四向天井放水、三神、间数分房（底本《阳宅撮要》卷上、卷下）

钉死命题：
1. 二十四山环序：壬子癸丑艮寅甲卯乙辰巽巳丙午丁未坤申庚酉辛戌乾亥；八干四维十二、十二地支十二。
2. 黄泉诀：乾↔辛、乾↔壬；坤↔庚、坤↔丁；艮↔甲、艮↔癸；巽↔乙、巽↔丙，共八对（对称十六有序对）。
   有黄泉者唯八干四维十二山，十二地支向无黄泉；四维各二方、八干各一方；
   在二十四山环序中，每维之二黄泉方恰在其前后各隔一位（±2）。
3. 分房水诀：长男＝乾坤艮巽＋寅申巳亥；中房＝甲庚壬丙＋子午卯酉；小男＝乙辛丁癸＋辰戌丑未；
   二十四山三分各八，互不相交。
4. 疑 125：书页 22 另有「以申庚壬丙绝长房、午卯酉绝中房、乙辛丁癸绝小房」一诀，
   只列十一山（缺甲），且庚壬丙归长房（与分房水诀之中房冲突）。
5. 二十四向天井放水歌诀共二十六条，去重后二十二向（以「离」读午、「坎」读子）：
   丙、辛、乙、亥四向各两见且所放不同，缺巳、庚二向，故不成二十四向的一一映射；
   所放之方尽在八干四维（忌犯十二地支）。
6. 三神：小神乙辛丁癸、中神甲庚壬丙、大神乾坤艮巽（十二干维四四四分）；
   放水宜由小入中、由中入大（等第不降），倒乱则凶；三神分阴阳：阴水丁辛庚丙艮巽、阳水乙癸甲壬乾坤（六六分）；
   三神分长短：小神一二步、中神二三步、大神五六步，每步四尺五寸。
7. 分房（间数，乾宅）：三间 左坎中乾右兑；五间 左亥子、中乾、右戌酉；七间 左亥壬子、中乾、右戌辛酉；
   九间 左三坎、中三乾、右三兑；七间去壬、辛即五间；四表之房位尽在坎、乾、兑三宫。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 二十四山环序。 -/
def zyRing : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 八干。 -/
def zyGan8 : List String := ["甲","庚","壬","丙","乙","辛","丁","癸"]

/-- 四维。 -/
def zyWei4 : List String := ["乾","坤","艮","巽"]

/-- 八干四维十二山。 -/
def zyGanWei12 : List String :=
  ["甲","庚","壬","丙","乙","辛","丁","癸","乾","坤","艮","巽"]

/-- 十二地支。 -/
def zyZhi12 : List String :=
  ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 表内下标。 -/
def zyIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + zyIdx s t

/-- 黄泉八对（向 → 黄泉方，或方 → 向，关系对称）。 -/
def zyHQPairs : List (String × String) :=
  [("乾","辛"),("乾","壬"),("坤","庚"),("坤","丁"),
   ("艮","甲"),("艮","癸"),("巽","乙"),("巽","丙")]

/-- 黄泉关系（对称）。 -/
def zyHQ (a b : String) : Bool :=
  zyHQPairs.contains (a, b) || zyHQPairs.contains (b, a)

/-- 分房水诀三分。 -/
def zyFangChang : List String := ["乾","坤","艮","巽","寅","申","巳","亥"]
def zyFangZhong : List String := ["甲","庚","壬","丙","子","午","卯","酉"]
def zyFangXiao : List String := ["乙","辛","丁","癸","辰","戌","丑","未"]

/-- 某山所属房分（分房水诀）。 -/
def zyFang (s : String) : String :=
  if zyFangChang.contains s then "长男"
  else if zyFangZhong.contains s then "中房"
  else if zyFangXiao.contains s then "小男"
  else ""

/-- 书页 22 另诀：长房、中房、小房三组（实十一山）。 -/
def zyOldChang : List String := ["申","庚","壬","丙"]
def zyOldZhong : List String := ["午","卯","酉"]
def zyOldXiao : List String := ["乙","辛","丁","癸"]

/-- 二十四向天井放水歌诀（二十六条，底本字面）。 -/
def zyFangShui : List (String × String) :=
  [("乾","甲"),("离","甲"),("艮","甲"),("丙","甲"),("辰","甲"),("丁","甲"),
   ("癸","辛"),("酉","辛"),("未","辛"),("壬","辛"),("辛","辛"),
   ("卯","丙"),("坤","丙"),("乙","丙"),("丑","丙"),("丙","丙"),
   ("戌","癸"),("辛","癸"),("亥","癸"),
   ("甲","丁"),("乙","丁"),("亥","丁"),
   ("申","壬"),
   ("寅","乙"),
   ("坎","庚"),("巽","庚")]

/-- 歌诀中四正以卦名（离、坎）代山名，读作午、子。 -/
def zyDuGua (s : String) : String :=
  if s == "离" then "午" else if s == "坎" then "子" else s

/-- 读作二十四山名后的放水表。 -/
def zyFangShui24 : List (String × String) :=
  zyFangShui.map (fun p => (zyDuGua p.1, p.2))

/-- 三神：小神、中神、大神（0 小 / 1 中 / 2 大 / 3 非）。 -/
def zyShen (s : String) : Nat :=
  if ["乙","辛","丁","癸"].contains s then 0
  else if ["甲","庚","壬","丙"].contains s then 1
  else if ["乾","坤","艮","巽"].contains s then 2
  else 3

/-- 放水阴阳：阴水六山、阳水六山。 -/
def zyYinShui : List String := ["丁","辛","庚","丙","艮","巽"]
def zyYangShui : List String := ["乙","癸","甲","壬","乾","坤"]

/-- 三神步数（书例：小神一二步、中神二三步、大神五六步）。 -/
def zyBuXiao : List Nat := [1,2]
def zyBuZhong : List Nat := [2,3]
def zyBuDa : List Nat := [5,6]

/-- 每步四尺五寸（寸×2：每步 9）。 -/
def zyStep2 : Nat := 9

/-- 乾宅间数分房四表（左至右）。 -/
def zyRooms3 : List String := ["坎","乾","兑"]
def zyRooms5 : List String := ["亥","子","乾","戌","酉"]
def zyRooms7 : List String := ["亥","壬","子","乾","戌","辛","酉"]
def zyRooms9 : List String := ["坎","坎","坎","乾","乾","乾","兑","兑","兑"]

/-- 二十四山所属宫。 -/
def zyGong (s : String) : String :=
  if ["壬","子","癸"].contains s then "坎"
  else if ["丑","艮","寅"].contains s then "艮"
  else if ["甲","卯","乙"].contains s then "震"
  else if ["辰","巽","巳"].contains s then "巽"
  else if ["丙","午","丁"].contains s then "离"
  else if ["未","坤","申"].contains s then "坤"
  else if ["庚","酉","辛"].contains s then "兑"
  else if ["戌","乾","亥"].contains s then "乾"
  else ""

/-! ## 一、二十四山环序与黄泉诀 -/

/-- 二十四山：环序互异；八干四维十二与十二地支十二互补，合二十四。 -/
theorem zyRing_24 :
    zyRing.length = 24 ∧ zyRing.eraseDups.length = 24 ∧
    zyGanWei12.length = 12 ∧ zyZhi12.length = 12 ∧
    zyGanWei12.all (fun s => zyRing.contains s) = true ∧
    zyZhi12.all (fun s => zyRing.contains s) = true ∧
    zyRing.all (fun s => zyGanWei12.contains s || zyZhi12.contains s) = true ∧
    zyGanWei12.all (fun s => !zyZhi12.contains s) = true := by decide

/-- 黄泉八对：对称关系十六有序对；有黄泉者唯八干四维十二山。 -/
theorem zyHQ_pairs :
    zyHQPairs.length = 8 ∧
    (zyHQPairs.map (fun p => (p.1, p.2))).eraseDups.length = 8 ∧
    zyRing.all (fun s => zyHQ s s == false) = true ∧
    zyRing.all (fun a => zyRing.all (fun b => zyHQ a b == zyHQ b a)) = true ∧
    (zyRing.filter (fun a => zyRing.any (fun b => zyHQ a b))).length = 12 ∧
    (zyRing.filter (fun a => zyRing.any (fun b => zyHQ a b))).all (fun s => zyGanWei12.contains s) = true ∧
    zyGanWei12.all (fun s => zyRing.any (fun b => zyHQ s b)) = true := by decide

/-- 四维各二黄泉方、八干各一；十二地支向无黄泉。 -/
theorem zyHQ_degree :
    zyWei4.all (fun a => (zyRing.filter (fun b => zyHQ a b)).length == 2) = true ∧
    zyGan8.all (fun a => (zyRing.filter (fun b => zyHQ a b)).length == 1) = true ∧
    zyZhi12.all (fun a => (zyRing.filter (fun b => zyHQ a b)).length == 0) = true ∧
    zyWei4.all (fun a => (zyRing.filter (fun b => zyHQ b a)).length == 2) = true := by decide

/-- 环序相邻结构：每维之二黄泉方恰在前后各隔一位（±2）。 -/
theorem zyHQ_adjacent :
    zyWei4.all (fun v =>
      let i := zyIdx v zyRing
      zyRing.all (fun s =>
        zyHQ v s == (zyIdx s zyRing == (i + 2) % 24 || zyIdx s zyRing == (i + 22) % 24))) = true := by decide

/-- 黄泉四组：乾系（辛壬）、坤系（庚丁）、艮系（甲癸）、巽系（乙丙）。 -/
theorem zyHQ_groups :
    (zyRing.filter (fun s => zyHQ "乾" s)) = ["壬","辛"] ∧
    (zyRing.filter (fun s => zyHQ "坤" s)) = ["丁","庚"] ∧
    (zyRing.filter (fun s => zyHQ "艮" s)) = ["癸","甲"] ∧
    (zyRing.filter (fun s => zyHQ "巽" s)) = ["乙","丙"] := by decide

/-! ## 二、分房水诀 -/

/-- 分房水诀：二十四山三分各八，互不相交，合二十四。 -/
theorem zyFenFang :
    zyFangChang.length = 8 ∧ zyFangZhong.length = 8 ∧ zyFangXiao.length = 8 ∧
    zyFangChang.eraseDups.length = 8 ∧ zyFangZhong.eraseDups.length = 8 ∧
    zyFangXiao.eraseDups.length = 8 ∧
    zyFangChang.all (fun s => !zyFangZhong.contains s && !zyFangXiao.contains s) = true ∧
    zyFangZhong.all (fun s => !zyFangXiao.contains s) = true ∧
    zyRing.all (fun s => zyFang s != "") = true ∧
    (zyRing.filter (fun s => zyFang s == "长男")) = zyRing.filter (fun s => zyFangChang.contains s) := by decide

/-- 三分之结构：长男＝四维＋四孟，中房＝四阳干＋四正，小男＝四阴干＋四墓。 -/
theorem zyFenFang_struct :
    (zyRing.filter (fun s => zyFang s == "长男")) = ["艮","寅","巽","巳","坤","申","乾","亥"] ∧
    (zyRing.filter (fun s => zyFang s == "中房")) = ["壬","子","甲","卯","丙","午","庚","酉"] ∧
    (zyRing.filter (fun s => zyFang s == "小男")) = ["癸","丑","乙","辰","丁","未","辛","戌"] := by decide

/-- 疑 125：书页 22 另诀只列十一山，缺甲；庚壬丙归长房（与分房水诀之中房冲突），余八字与三分相合。 -/
theorem zyOld_conflict :
    (zyOldChang.length + zyOldZhong.length + zyOldXiao.length) = 11 ∧
    zyOldChang.contains "甲" = false ∧
    (zyOldChang.filter (fun s => zyFang s != "长男")) = ["庚","壬","丙"] ∧
    zyOldZhong.all (fun s => zyFang s == "中房") = true ∧
    zyOldXiao.all (fun s => zyFang s == "小男") = true ∧
    zyOldChang.contains "申" = true ∧
    (zyRing.filter (fun s => !zyOldChang.contains s && !zyOldZhong.contains s &&
      !zyOldXiao.contains s)).length = 13 := by decide

/-! ## 三、二十四向天井放水 -/

/-- 歌诀二十六条，读作二十四山后二十二向；丙辛乙亥四向各两见、缺巳庚二向。 -/
theorem zyFangShui_slip :
    zyFangShui.length = 26 ∧
    (zyFangShui.map (·.1)).eraseDups.length = 22 ∧
    (zyFangShui24.map (·.1)).eraseDups.length = 22 ∧
    zyFangShui24.all (fun p => zyRing.contains p.1) = true ∧
    (zyRing.filter (fun s => (zyFangShui24.filter (fun p => p.1 == s)).length == 0)) = ["巳","庚"] ∧
    (zyRing.filter (fun s => (zyFangShui24.filter (fun p => p.1 == s)).length == 2)) = ["乙","丙","辛","亥"] ∧
    zyRing.all (fun s => (zyFangShui24.filter (fun p => p.1 == s)).length <= 2) = true := by decide

/-- 四重出之向所放各异：丙→甲与丙、辛→辛与癸、乙→丙与丁、亥→癸与丁。 -/
theorem zyFangShui_dup :
    (zyFangShui24.filter (fun p => p.1 == "丙")).map (·.2) = ["甲","丙"] ∧
    (zyFangShui24.filter (fun p => p.1 == "辛")).map (·.2) = ["辛","癸"] ∧
    (zyFangShui24.filter (fun p => p.1 == "乙")).map (·.2) = ["丙","丁"] ∧
    (zyFangShui24.filter (fun p => p.1 == "亥")).map (·.2) = ["癸","丁"] := by decide

/-- 所放之方尽在八干（八干全见），无四维、无地支（忌犯十二地支）。 -/
theorem zyFangShui_target :
    zyFangShui.all (fun p => zyGanWei12.contains p.2) = true ∧
    zyFangShui.all (fun p => !zyZhi12.contains p.2) = true ∧
    (zyFangShui.map (·.2)).eraseDups.length = 8 ∧
    (zyFangShui.filter (fun p => p.2 == "甲")).map (·.1) = ["乾","离","艮","丙","辰","丁"] := by decide

/-! ## 四、三神 -/

/-- 三神：十二干维四四四分（小、中、大各四），十二地支不入三神。 -/
theorem zySanShen :
    (zyGanWei12.filter (fun s => zyShen s == 0)) = ["乙","辛","丁","癸"] ∧
    (zyGanWei12.filter (fun s => zyShen s == 1)) = ["甲","庚","壬","丙"] ∧
    (zyGanWei12.filter (fun s => zyShen s == 2)) = ["乾","坤","艮","巽"] ∧
    zyZhi12.all (fun s => zyShen s == 3) = true ∧
    zyGanWei12.all (fun s => zyShen s < 3) = true := by decide

/-- 宜由小入中、由中入大：等第不降为可（含由小入大无中），倒乱（等第降）为凶。 -/
theorem zySanShen_order :
    zyShen "乙" = 0 ∧ zyShen "甲" = 1 ∧ zyShen "乾" = 2 ∧
    (zyShen "乾" > zyShen "甲" && zyShen "甲" > zyShen "乙") = true ∧
    ((zyGanWei12.flatMap (fun a => zyGanWei12.map (fun b => decide (zyShen a ≤ zyShen b)))).filter (fun x => x)).length = 96 ∧
    ((zyGanWei12.flatMap (fun a => zyGanWei12.map (fun b => decide (zyShen b < zyShen a)))).filter (fun x => x)).length = 48 ∧
    96 + 48 = 12 * 12 := by decide

/-- 三神分阴阳：阴水丁辛庚丙艮巽、阳水乙癸甲壬乾坤，六六分尽十二干维。 -/
theorem zySanShen_yinyang :
    zyYinShui.length = 6 ∧ zyYangShui.length = 6 ∧
    zyYinShui.eraseDups.length = 6 ∧ zyYangShui.eraseDups.length = 6 ∧
    zyYinShui.all (fun s => zyGanWei12.contains s && !zyYangShui.contains s) = true ∧
    zyYangShui.all (fun s => zyGanWei12.contains s && !zyYinShui.contains s) = true ∧
    (zyYinShui ++ zyYangShui).eraseDups.length = 12 := by decide

/-- 三神分长短：小神一二步、中神二三步、大神五六步；极大步＜极小大神步，每步四尺五寸（寸×2＝9）。 -/
theorem zySanShen_changduan :
    zyBuXiao = [1,2] ∧ zyBuZhong = [2,3] ∧ zyBuDa = [5,6] ∧
    zyBuXiao.all (fun a => zyBuZhong.all (fun b => a <= b)) = true ∧
    zyBuZhong.all (fun a => zyBuDa.all (fun b => a < b)) = true ∧
    zyStep2 = 9 ∧
    zyBuXiao.map (fun k => k * zyStep2) = [9,18] ∧
    zyBuZhong.map (fun k => k * zyStep2) = [18,27] ∧
    zyBuDa.map (fun k => k * zyStep2) = [45,54] := by decide

/-! ## 五、间数分房（乾宅） -/

/-- 四表间数 3、5、7、9；中房恒为乾；四表房位尽在坎、乾、兑三宫。 -/
theorem zyRooms_len :
    zyRooms3.length = 3 ∧ zyRooms5.length = 5 ∧ zyRooms7.length = 7 ∧ zyRooms9.length = 9 ∧
    zyRooms3.getD 1 "" = "乾" ∧ zyRooms5.getD 2 "" = "乾" ∧
    zyRooms7.getD 3 "" = "乾" ∧
    (zyRooms9.filter (fun s => s == "乾")).length = 3 ∧
    zyRooms5.all (fun s => zyGong s == "坎" || zyGong s == "乾" || zyGong s == "兑") = true ∧
    zyRooms7.all (fun s => zyGong s == "坎" || zyGong s == "乾" || zyGong s == "兑") = true := by decide

/-- 七间去壬、辛即五间（左亥子、中乾、右戌酉）。 -/
theorem zyRooms_7_to_5 :
    (zyRooms7.filter (fun s => s != "壬" && s != "辛")) = zyRooms5 ∧
    zyRooms5 = ["亥","子","乾","戌","酉"] ∧
    zyRooms7 = ["亥","壬","子","乾","戌","辛","酉"] := by decide

/-- 三间与九间以卦分：三间 坎乾兑各一间，九间 坎乾兑各三间；五、七间以山分。 -/
theorem zyRooms_gua :
    zyRooms3 = ["坎","乾","兑"] ∧
    zyRooms9 = ["坎","坎","坎","乾","乾","乾","兑","兑","兑"] ∧
    (zyRooms5.filter (fun s => zyGanWei12.contains s)).length = 1 ∧
    (zyRooms7.filter (fun s => zyGanWei12.contains s)).length = 3 := by decide
