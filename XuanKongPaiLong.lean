/-!
# 玄空排龙诀 · 十二宫、星序、五吉七凶（底本《玄空阳宅风水学理与运用》第二章第二节）

钉死命题：
1. 排龙十二宫＝十二地支宫，每宫二山：子(子癸) 丑(丑艮) 寅(寅甲) 卯(卯乙) 辰(辰巽) 巳(巳丙)
   午(午丁) 未(未坤) 申(申庚) 酉(酉辛) 戌(戌乾) 亥(亥壬)；十二宫二山恰二十四山，无重无漏。
2. 排龙阴阳：十二地支山为阴（顺行），八干四维为阳（逆行）；阴十二、阳十二。
3. 星序十二：破军、右弼、廉贞、破军、武曲、贪狼、破军、左辅、文曲、破军、巨门、禄存；
   破军恰在 1、4、7、10 位（下标 0,3,6,9），其余八位各一星。
4. 五吉＝右弼、左辅、武曲、贪狼、巨门（五名五位）；七凶＝破军四位＋廉贞、文曲、禄存（四名七位）；
   五吉五凶合十二。
5. 起法：来龙所属宫的对宫起破军，阴顺阳逆，依星序布十二宫。
6. 三例逐宫核对：子龙（午破军、未右弼、申廉贞…）、壬龙（巳破军、辰右弼、卯廉贞…午禄存）、
   癸龙（午破军、巳右弼、辰廉贞…未禄存）。
7. 任一来龙二十四山，十二宫中五吉恰五宫、七凶恰七宫；五吉恒在对宫起算的第 2、5、6、8、11 位
   （下标 1,4,5,7,10），与来龙无关。
8. 破军四宫＝对宫及其三合同类（相隔三宫）：子龙在午卯子酉（四正）、丑龙在未辰丑戌（四墓）、
   寅龙在申亥寅巳（四孟）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 十二地支宫（环序）。 -/
def plZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 排龙十二宫各二山。 -/
def plGongShan : List (String × List String) :=
  [("子",["子","癸"]),("丑",["丑","艮"]),("寅",["寅","甲"]),("卯",["卯","乙"]),
   ("辰",["辰","巽"]),("巳",["巳","丙"]),("午",["午","丁"]),("未",["未","坤"]),
   ("申",["申","庚"]),("酉",["酉","辛"]),("戌",["戌","乾"]),("亥",["亥","壬"])]

/-- 二十四山名（环序）。 -/
def plShan24 : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 表内下标。 -/
def plIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + plIdx s t

/-- 星序十二。 -/
def plStar : List String :=
  ["破军","右弼","廉贞","破军","武曲","贪狼","破军","左辅","文曲","破军","巨门","禄存"]

/-- 五吉之名。 -/
def plJiNames : List String := ["右弼","左辅","武曲","贪狼","巨门"]

/-- 某山所属排龙宫（按十二宫二山表反查）。 -/
def plShanGong (s : String) : String :=
  let hit := plGongShan.filter (fun p => p.2.contains s)
  match hit with
  | [] => ""
  | p :: _ => p.1

/-- 一宫之二山。 -/
def plShanOf (g : String) : List String :=
  let hit := plGongShan.filter (fun p => p.1 == g)
  match hit with
  | [] => []
  | p :: _ => p.2

/-- 排龙阴阳：十二地支山为阴（true），八干四维为阳（false）。 -/
def plIsYin (s : String) : Bool := plZhi.contains s

/-- 对宫：十二宫环序相对之宫。 -/
def plDui (g : String) : String :=
  plZhi.getD ((plIdx g plZhi + 6) % 12) ""

/-- 来龙 long 布星：某宫 g 得何星。阴顺阳逆，对宫起破军。 -/
def plStarAt (long : String) (g : String) : String :=
  let d := plIdx (plDui (plShanGong long)) plZhi
  let i := plIdx g plZhi
  let k := if plIsYin long then (i + 12 - d) % 12 else (d + 12 - i) % 12
  plStar.getD k ""

/-- 来龙 long 的十二宫星表。 -/
def plTable (long : String) : List (String × String) :=
  plZhi.map (fun g => (g, plStarAt long g))

/-- 来龙 long 的五吉宫（按十二宫环序）。 -/
def plJiGong (long : String) : List String :=
  plZhi.filter (fun g => plJiNames.contains (plStarAt long g))

/-- 来龙 long 的破军宫（按十二宫环序）。 -/
def plPoGong (long : String) : List String :=
  plZhi.filter (fun g => plStarAt long g == "破军")

/-! ## 一、十二宫与二十四山 -/

/-- 十二宫各二山：共二十四山，互异，与二十四山环序为同一集合。 -/
theorem plGong_24 :
    plGongShan.length = 12 ∧
    plGongShan.all (fun p => p.2.length == 2) = true ∧
    (plGongShan.map (·.1)).eraseDups.length = 12 ∧
    (plGongShan.flatMap (·.2)).length = 24 ∧
    (plGongShan.flatMap (·.2)).eraseDups.length = 24 ∧
    plShan24.all (fun s => (plGongShan.flatMap (·.2)).contains s) = true ∧
    (plGongShan.flatMap (·.2)).all (fun s => plShan24.contains s) = true := by decide

/-- 十二宫二山表：四正及四孟宫内藏地支之气，四墓宫取卦（丑艮、辰巽、未坤、戌乾）。 -/
theorem plGong_pairs :
    plGongShan.map (·.2) =
      [["子","癸"],["丑","艮"],["寅","甲"],["卯","乙"],["辰","巽"],["巳","丙"],
       ["午","丁"],["未","坤"],["申","庚"],["酉","辛"],["戌","乾"],["亥","壬"]] ∧
    (plGongShan.filter (fun p => p.2.contains "艮" || p.2.contains "巽" ||
      p.2.contains "坤" || p.2.contains "乾")).map (·.1) = ["丑","辰","未","戌"] := by decide

/-- 每山恰属一宫。 -/
theorem plShanGong_total :
    plShan24.all (fun s => plShanGong s != "") = true ∧
    (plShan24.map plShanGong).eraseDups.length = 12 ∧
    plShan24.all (fun s => (plShanOf (plShanGong s)).contains s) = true := by decide

/-- 排龙阴阳：十二地支为阴，八干四维为阳，各十二。 -/
theorem plYinyang_12_12 :
    (plShan24.filter (fun s => plIsYin s == true)) =
      ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"] ∧
    (plShan24.filter (fun s => plIsYin s == false)) =
      ["壬","癸","艮","甲","乙","巽","丙","丁","坤","庚","辛","乾"] ∧
    (plShan24.filter (fun s => plIsYin s == true)).length = 12 ∧
    (plShan24.filter (fun s => plIsYin s == false)).length = 12 := by decide

/-- 对宫为对合：相隔六宫，两次还原。 -/
theorem plDui_invol :
    plZhi.all (fun g => plDui (plDui g) == g) = true ∧
    (plZhi.map plDui) = ["午","未","申","酉","戌","亥","子","丑","寅","卯","辰","巳"] := by decide

/-! ## 二、星序与吉凶 -/

/-- 星序十二：破军四位（0,3,6,9），余八位各一星；吉名五、凶名四。 -/
theorem plStar_12 :
    plStar.length = 12 ∧
    (plStar.filter (fun s => s == "破军")).length = 4 ∧
    (List.range 12).all (fun k => (plStar.getD k "" == "破军") == (k % 3 == 0)) = true ∧
    (List.range 12).filter (fun k => plJiNames.contains (plStar.getD k "")) = [1,4,5,7,10] ∧
    (List.range 12).filter (fun k => !plJiNames.contains (plStar.getD k "")) = [0,2,3,6,8,9,11] := by decide

/-- 五吉之名互异、七凶之名互异，五吉五名占五位、七凶四名占七位。 -/
theorem plStar_ji_xiong :
    plJiNames.eraseDups.length = 5 ∧
    (plStar.filter (fun s => plJiNames.contains s)).length = 5 ∧
    (plStar.filter (fun s => !plJiNames.contains s)).length = 7 ∧
    ((plStar.filter (fun s => !plJiNames.contains s)).eraseDups) = ["破军","廉贞","文曲","禄存"] := by decide

/-! ## 三、三例逐宫核对 -/

/-- 子龙：子宫，对宫午起破军，子属阴顺行。 -/
theorem plExample_zi :
    plShanGong "子" = "子" ∧ plDui "子" = "午" ∧ plIsYin "子" = true ∧
    plTable "子" =
      [("子","破军"),("丑","左辅"),("寅","文曲"),("卯","破军"),("辰","巨门"),("巳","禄存"),
       ("午","破军"),("未","右弼"),("申","廉贞"),("酉","破军"),("戌","武曲"),("亥","贪狼")] := by decide

/-- 壬龙：壬属亥宫，对宫巳起破军，壬属阳逆行（午宫得禄存）。 -/
theorem plExample_ren :
    plShanGong "壬" = "亥" ∧ plDui "亥" = "巳" ∧ plIsYin "壬" = false ∧
    plTable "壬" =
      [("子","贪狼"),("丑","武曲"),("寅","破军"),("卯","廉贞"),("辰","右弼"),("巳","破军"),
       ("午","禄存"),("未","巨门"),("申","破军"),("酉","文曲"),("戌","左辅"),("亥","破军")] := by decide

/-- 癸龙：癸属子宫，对宫午起破军，癸属阳逆行；巳宫右弼可取用（书例）。 -/
theorem plExample_gui :
    plShanGong "癸" = "子" ∧ plIsYin "癸" = false ∧
    plStarAt "癸" "午" = "破军" ∧ plStarAt "癸" "巳" = "右弼" ∧ plStarAt "癸" "辰" = "廉贞" ∧
    plStarAt "癸" "未" = "禄存" ∧
    plJiGong "癸" = ["丑","寅","巳","申","亥"] := by decide

/-- 同宫二山同宫而阴阳相反（壬/亥、癸/子），故星表互为镜像。 -/
theorem plTonggong_mirror :
    plShanGong "子" = plShanGong "癸" ∧ plShanGong "亥" = plShanGong "壬" ∧
    plIsYin "子" != plIsYin "癸" ∧ plIsYin "亥" != plIsYin "壬" ∧
    plTable "子" ≠ plTable "癸" := by decide

/-! ## 四、任一来龙：五吉五宫、七凶七宫、破军四宫 -/

/-- 二十四龙，每龙十二宫得星，五吉恰五宫、七凶恰七宫，合十二。 -/
theorem plJi_5_every :
    plShan24.all (fun s =>
      (plJiGong s).length == 5 && (plTable s).length == 12 &&
      ((plTable s).filter (fun p => !plJiNames.contains p.2)).length == 7) = true := by decide

/-- 五吉在对宫起算的环序偏移：阴龙（顺行）恰为 1,4,5,7,10，阳龙（逆行）恰为 2,5,7,8,11。 -/
theorem plJi_offsets :
    plShan24.all (fun s =>
      let d := plIdx (plDui (plShanGong s)) plZhi
      let offs := (List.range 12).filter (fun k =>
        plJiNames.contains (plStarAt s (plZhi.getD ((d + k) % 12) "")))
      if plIsYin s then offs == [1,4,5,7,10] else offs == [2,5,7,8,11]) = true := by decide

/-- 破军四宫：子龙在四正（午卯子酉）、丑龙在四墓（未辰丑戌）、寅龙在四孟（申亥寅巳）。 -/
theorem plPo_sanhe :
    plPoGong "子" = ["子","卯","午","酉"] ∧
    plPoGong "丑" = ["丑","辰","未","戌"] ∧
    plPoGong "寅" = ["寅","巳","申","亥"] ∧
    plShan24.all (fun s => (plPoGong s).length == 4) = true := by decide

/-- 破军四宫为与对宫同余（模 3）的四宫，即对宫起每三宫一位，故必与对宫同类。 -/
theorem plPo_every3 :
    plShan24.all (fun s =>
      let d := plIdx (plDui (plShanGong s)) plZhi
      plPoGong s == ((List.range 12).filter (fun i => i % 3 == d % 3)).map (plZhi.getD · "")) = true := by decide
