import DunJiaZhuanPan

/-!
# 奇门遁甲统宗 · 奇门演卦三例与三环不相容

《奇门遁甲统宗》卷三「奇门演卦」：
「值符值使演卦例：其法以地盘值符所在之宫为内卦，天盘值使所在之宫为外卦。
  假如阳遁一局甲戌旬辛巳时，地下值符在坤二宫，天上值使在离九宫，即演成火地晋卦。」
「门方演卦例：其法以八方定位为外卦，所临之八门为内卦。假如阳遁一局丁卯时，
  此时休门值使到巽宫，则东南即为水风井卦；死门到乾六宫，则西北即为地天泰卦；
  伤门到兑七宫，则正西即为雷泽归妹卦；杜门到艮八宫，则东北即为风山渐卦；
  开门到离九宫，则正南即为天火同人卦；惊门到坎一宫，则正北即为泽水困卦；
  生门到坤二宫，则西南即为山地剥卦；景门到震三宫，则正东即为火雷噬嗑卦。」
「节候：……假如阳遁一局乙未时，演成雷地豫卦。」

钉死命题：
1. 门方演卦例八门落宫，唯「去中五环」（九宫顺数不入中五）上走三步可通；
   九宫飞与转盘环皆不通（各差一处以上）。
2. 值符值使演卦例：死门落离九，合九宫飞（2+7）亦合转盘环（2 环上七步），
   唯不合去中五环（得坎一）。
3. 节候例：乙未时死门到震三，走去中五环一步（亦合九宫飞一步），震上坤下为豫。
4. 两例所用环不相容：同一「值使移宫」规则不能同时满足门方例与值符值使例。
5. 卦名：八门之上卦（休坎、生艮、伤震、杜巽、景离、死坤、惊兑、开乾）与
   八方之下卦（坎1、坤2、震3、巽4、乾6、兑7、艮8、离9）相配，八例卦名全合；
   值符值使例（离上坤下）为晋，节候例（震上坤下）为豫。

纯 core Lean 4.36，零 sorry。依赖 DunJiaZhuanPan 模块。
-/

/-- 九宫飞环：一二三四五六七八九循环（含中五）。 -/
def ring9 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- 去中五环：九宫顺数不入中五。 -/
def ring5 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

/-- 环上索引。 -/
def idxIn (r : List Nat) (g : Nat) : Nat :=
  ((List.range r.length).find? (fun i => r.getD i 0 == g)).getD 0

/-- 环上走 k 步。 -/
def stepOn (r : List Nat) (g k : Nat) : Nat :=
  r.getD ((idxIn r g + k) % r.length) 0

/-- 八门本宫。 -/
def menHome : List (String × Nat) :=
  [("休", 1), ("生", 8), ("伤", 3), ("杜", 4), ("景", 9), ("死", 2), ("惊", 7), ("开", 6)]

def homeOf (m : String) : Nat :=
  (menHome.find? (fun p => p.1 == m)).map (fun p => p.2) |>.getD 0

/-- 门方演卦例（阳一局丁卯时）书列八门落宫。 -/
def menFangBook : List (String × Nat) :=
  [("休", 4), ("生", 2), ("伤", 7), ("杜", 8), ("景", 3), ("死", 6), ("惊", 1), ("开", 9)]

/-- 门方例合去中五环（三步）。 -/
theorem menFang_ring5 :
    (menFangBook.all (fun p => stepOn ring5 (homeOf p.1) 3 == p.2)) = true := by
  decide

/-- 门方例不合九宫飞。 -/
theorem menFang_ring9 :
    (menFangBook.all (fun p => stepOn ring9 (homeOf p.1) 3 == p.2)) = false := by
  decide

/-- 门方例不合转盘环。 -/
theorem menFang_ringZhuan :
    (menFangBook.all (fun p => stepOn ring (homeOf p.1) 3 == p.2)) = false := by
  decide

/-- 值符值使例：死门（坤二）落离九——合九宫飞与转盘环，不合去中五环。 -/
theorem zhiFu_ring :
    stepOn ring9 2 7 = 9 ∧ stepOn ring 2 7 = 9 ∧ stepOn ring5 2 7 = 1 ∧ stepOn ring5 2 7 ≠ 9 := by
  decide

/-- 节候例：乙未时死门到震三——去中五环一步。 -/
theorem jieHou_ring :
    stepOn ring5 2 1 = 3 ∧ stepOn ring9 2 1 = 3 ∧ stepOn ring 2 1 = 7 := by
  decide

/-- 两例不相容：去中五环通门方例而断值符值使例；九宫飞、转盘环皆断门方例。 -/
theorem yanGua_incompatible :
    (menFangBook.all (fun p => stepOn ring5 (homeOf p.1) 3 == p.2)) = true ∧
    stepOn ring5 2 7 ≠ 9 ∧
    (menFangBook.all (fun p => stepOn ring9 (homeOf p.1) 3 == p.2)) = false ∧
    (menFangBook.all (fun p => stepOn ring (homeOf p.1) 3 == p.2)) = false := by
  decide

/-- 门之卦（上卦）：休坎、生艮、伤震、杜巽、景离、死坤、惊兑、开乾。 -/
def menGua : List (String × String) :=
  [("休","坎"), ("生","艮"), ("伤","震"), ("杜","巽"), ("景","离"), ("死","坤"), ("惊","兑"), ("开","乾")]

/-- 宫之卦（下卦）：坎1 坤2 震3 巽4 乾6 兑7 艮8 离9。 -/
def gongGua : List (Nat × String) :=
  [(1,"坎"), (2,"坤"), (3,"震"), (4,"巽"), (6,"乾"), (7,"兑"), (8,"艮"), (9,"离")]

/-- 卦名表：(上卦, 下卦) → 卦名，取书列十例。 -/
def hexTable : List ((String × String) × String) :=
  [(("离","坤"), "晋"), (("坎","巽"), "井"), (("坤","乾"), "泰"), (("震","兑"), "归妹"),
   (("巽","艮"), "渐"), (("乾","离"), "同人"), (("兑","坎"), "困"), (("艮","坤"), "剥"),
   (("离","震"), "噬嗑"), (("震","坤"), "豫")]

def hexName (up low : String) : String :=
  (hexTable.find? (fun p => p.1.1 == up && p.1.2 == low)).map (fun p => p.2) |>.getD "?"

/-- 门方演卦例八例卦名与书全合。 -/
theorem menFang_gua :
    (menFangBook.all fun p =>
      hexName ((menGua.find? (fun q => q.1 == p.1)).map (fun q => q.2) |>.getD "?")
              ((gongGua.find? (fun q => q.1 == p.2)).map (fun q => q.2) |>.getD "?") ==
      (match p.1 with
       | "休" => "井" | "生" => "剥" | "伤" => "归妹" | "杜" => "渐"
       | "景" => "噬嗑" | "死" => "泰" | "惊" => "困" | "开" => "同人"
       | _ => "?")) = true := by
  decide

/-- 值符值使例为火地晋：离上坤下。 -/
theorem zhiFu_gua : hexName "离" "坤" = "晋" := by
  decide

/-- 节候例为雷地豫：震上坤下。 -/
theorem jieHou_gua : hexName "震" "坤" = "豫" := by
  decide

/-- 三环皆八（九）宫排列：去中五环与转盘环是八宫排列，九宫飞是九宫排列。 -/
theorem rings_perm :
    ring5.eraseDups.length = 8 ∧ ring.eraseDups.length = 8 ∧ ring9.eraseDups.length = 9 ∧
    ring5.all (fun g => g != 5) = true := by
  decide
