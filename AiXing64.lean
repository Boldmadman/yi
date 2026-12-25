/-!
# 三元阳宅六十四卦挨星（底本《曾子南三元阳宅六十四卦挨星破解》）

钉死命题：
1. 书用先天卦位布宫（兑乾巽／离中坎／震坤艮），飞环序 中—艮—坎—震—乾—坤—巽—离—兑，
   与紫白飞星序（中—乾—兑—艮—离—坎—坤—震—巽）不同，本模块自用前者。
2. 第二圈（运盘）：y 入中，阳运（1、3、7、9）顺飞、阴运（2、4、6、8）逆飞；
   七运盘 [6,2,4,5,7,9,1,3,8]、八运盘 [9,4,2,1,8,6,5,3,7]。
3. 次中宫＝第二圈 5 所在宫，映射 1乾 2巽 3坎 4兑 5中 6艮 7离 8震 9坤。
4. 第三圈（内圈）：取上卦在第二圈所得气数 n，n 入次中宫；n 与 y 同奇偶顺飞、异则逆飞。
5. 例三 七运水天需（上坎）内圈 [1,6,8,9,2,4,5,7,3]，断表八条全对；
   例四 八运地雷复（上坤）内圈 [7,2,9,8,6,4,3,1,5]，断表八条中「火＝9、泽＝8」两条与盘面（8、7）不合（疑）。
6. 九运 × 八上卦共 72 张内圈，张张是 1..9 的排列；每张内圈在次中宫之数恰为该上卦在第二圈之气数。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 九宫格序（先天卦位：上排兑乾巽、中排离中坎、下排震坤艮）。 -/
def axGrid : List String := ["兑","乾","巽","离","中","坎","震","坤","艮"]

/-- 飞环序（本模块专用）：中—艮—坎—震—乾—坤—巽—离—兑。 -/
def axRing : List String := ["中","艮","坎","震","乾","坤","巽","离","兑"]

/-- 八上卦（卦名次序）。 -/
def axGua8 : List String := ["乾","兑","离","震","巽","坎","艮","坤"]

/-- 表内下标。 -/
def axIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + axIdx s t

/-- 查表取值。 -/
def axVal (l : List (String × Nat)) (p : String) : Nat :=
  match l with
  | [] => 0
  | (a, v) :: t => if a == p then v else axVal t p

/-- 飞星：自 startPos 起沿飞环序布数，startVal 起，up 顺飞、否则逆飞。 -/
def axFeiAt (startPos : String) (startVal : Nat) (up : Bool) : List (String × Nat) :=
  let k0 := axIdx startPos axRing
  (List.range 9).map fun k =>
    let pos := axRing.getD ((k0 + k) % 9) "中"
    let v := ((startVal - 1 + (if up then k else (9 - k) % 9)) % 9) + 1
    (pos, v)

/-- 按九宫格序取数。 -/
def axPan (startPos : String) (startVal : Nat) (up : Bool) : List Nat :=
  axGrid.map (axVal (axFeiAt startPos startVal up))

/-- 第二圈（运盘）：y 入中，阳运顺、阴运逆（阳运即奇数运 1、3、7、9）。 -/
def axYun (y : Nat) : List Nat := axPan "中" y (y % 2 == 1)

/-- 次中宫：第二圈 5 所在宫。 -/
def axCiZhong (y : Nat) : String :=
  ((axGrid.zip (axYun y)).filter (fun p => p.2 == 5)).head!.1

/-- 第三圈（内圈）：取上卦在第二圈之气数 n，n 入次中宫，n 与 y 同奇偶顺飞、异则逆飞。 -/
def axNei (y : Nat) (shang : String) : List Nat :=
  let n := axVal (axGrid.zip (axYun y)) shang
  axPan (axCiZhong y) n (n % 2 == y % 2)

/-- 卦象字（山、水、雷、天、地、风、火、泽）→ 卦名。 -/
def axXiangGua : List (String × String) :=
  [("山","艮"),("水","坎"),("雷","震"),("天","乾"),("地","坤"),("风","巽"),("火","离"),("泽","兑")]

/-- 取卦象字对应之宫。 -/
def axGuaOfXiang (x : String) : String :=
  ((axXiangGua.filter (fun p => p.1 == x)).map (·.2)).headD ""

/-! ## 一、两圈盘面 -/

/-- 七运盘（第二圈）。 -/
theorem axYun7 : axYun 7 = [6,2,4,5,7,9,1,3,8] := by decide

/-- 八运盘（第二圈）。 -/
theorem axYun8 : axYun 8 = [9,4,2,1,8,6,5,3,7] := by decide

/-- 九宫格与飞环序各为九宫的一个排列。 -/
theorem axGrid_ring :
    axGrid.length = 9 ∧ axGrid.eraseDups.length = 9 ∧
    axRing.length = 9 ∧ axRing.eraseDups.length = 9 ∧
    (axGrid.all (fun p => axRing.contains p)) = true := by decide

/-- 次中宫映射：1乾 2巽 3坎 4兑 5中 6艮 7离 8震 9坤。 -/
theorem axCiZhong_table :
    (List.range 9).map (fun i => axCiZhong (i + 1)) =
      ["乾","巽","坎","兑","中","艮","离","震","坤"] := by decide

/-! ## 二、内圈两例 -/

/-- 例三：七运水天需（上坎）内圈。 -/
theorem axNei_ex3 : axNei 7 "坎" = [1,6,8,9,2,4,5,7,3] := by decide

/-- 例四：八运地雷复（上坤）内圈。 -/
theorem axNei_ex4 : axNei 8 "坤" = [7,2,9,8,6,4,3,1,5] := by decide

/-- 顺逆由奇偶：例三 n＝9 与 y＝7 同为奇故顺飞；例四 n＝3 奇、y＝8 偶故逆飞。 -/
theorem axNei_dir :
    axVal (axGrid.zip (axYun 7)) "坎" = 9 ∧
    axVal (axGrid.zip (axYun 8)) "坤" = 3 ∧
    axNei 7 "坎" = axPan (axCiZhong 7) 9 true ∧
    axNei 8 "坤" = axPan (axCiZhong 8) 3 false := by decide

/-! ## 三、七十二张内圈 -/

/-- 九运 × 八上卦共 72 张内圈，张张是 1..9 的排列。 -/
theorem axNei_perm :
    (List.range 9).all (fun i => axGua8.all (fun g =>
      let p := axNei (i + 1) g
      p.length == 9 && p.eraseDups.length == 9 &&
      p.all (fun v => 1 <= v && v <= 9))) = true := by decide

/-- 每张内圈在次中宫之数恰为该上卦在第二圈之气数。 -/
theorem axNei_center :
    (List.range 9).all (fun i => axGua8.all (fun g =>
      axVal (axGrid.zip (axNei (i + 1) g)) (axCiZhong (i + 1)) ==
      axVal (axGrid.zip (axYun (i + 1))) g)) = true := by decide

/-! ## 四、断表核对 -/

/-- 例三断表（八条）：山3 水4 雷5 天6 地7 风8 火9 泽1。 -/
def axDuan3 : List (String × Nat) :=
  [("山",3),("水",4),("雷",5),("天",6),("地",7),("风",8),("火",9),("泽",1)]

/-- 例四断表（八条）：山5 水4 雷3 天2 地1 风9 火9 泽8（书原文，火、泽两条与盘面不合）。 -/
def axDuan4 : List (String × Nat) :=
  [("山",5),("水",4),("雷",3),("天",2),("地",1),("风",9),("火",9),("泽",8)]

/-- 例三断表八条全对。 -/
theorem axDuan3_ok :
    axDuan3.all (fun p => axVal (axGrid.zip (axNei 7 "坎")) (axGuaOfXiang p.1) == p.2) = true := by decide

/-- 例四断表恰错两条（火：断 9 盘 8；泽：断 8 盘 7），余六条全对。 -/
theorem axDuan4_err2 :
    axDuan4.length = 8 ∧
    (axDuan4.filter (fun p => axVal (axGrid.zip (axNei 8 "坤")) (axGuaOfXiang p.1) != p.2)).length = 2 ∧
    (axDuan4.filter (fun p => axVal (axGrid.zip (axNei 8 "坤")) (axGuaOfXiang p.1) != p.2)).map (·.1) =
      ["火","泽"] ∧
    axVal (axGrid.zip (axNei 8 "坤")) "离" = 8 ∧
    axVal (axGrid.zip (axNei 8 "坤")) "兑" = 7 := by decide
