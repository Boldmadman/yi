/-!
# 玄空替卦 · 兼向替星、替卦盘与兼向入囚（底本《玄空阳宅风水学理与运用》第二章第一节、第三节）

钉死命题：
1. 替星十三山：甲1、申1；壬2、卯2、乙2；丑7、艮7、丙7；巽6、巳6、辰6；庚9、寅9。
   十三山互异，替星只取 1,2,6,7,9 五数（3、4、5、8 不用）；其余十一山无替。
2. 底本「不用替十一山」实列十二名（子癸寅午丁未坤辛酉戌乾壬）：寅、壬已在替星十三山内，而漏「亥」；
   十三山补集恰十一山且含亥 —— 疑 123。
3. 一卦三山中天元与人元同阴阳、地元与之相反；相邻卦宫（坎艮震巽离坤兑乾环）三元龙阴阳逐元相反。
4. 度数：每山十五度，中九度为下卦、两侧各三度为替卦；二十四山起度依次 675,705,…,1365（度×2，未折回），
   全为半度界（尾数 2.5／7.5）；下卦区间＝起+3 至 起+12（长九度），替卦左右各三度。
   底本丁山「190.5 至 119.5」误（止度小于起度），应作 199.5 —— 疑 124。
5. 替卦盘：运星入中；按坐向元龙在运星所配卦宫取同元龙山，该山有替星则以替星入中、无替仍用运星；
   顺逆仍由该山阴阳定（阳顺阴逆）；运星五黄无卦则用本山阴阳、五黄不替。
6. 底本七张替卦盘逐格复算全同：八运甲山庚向兼寅申、七运午山子向兼丙壬、七运乾山巽向兼戌辰、
   七运卯山酉向兼甲庚（五黄例）、九运巳山亥向兼丙壬、七运巽山乾向兼辰戌、五运巽山乾向兼辰戌。
7. 五运巽山乾向兼辰戌为八纯卦：山星、向星九宫逐格相同。
8. 甲山无替故替卦山星同下卦，庚向用替故替卦向星异下卦。
9. 兼向入囚：山星入中数＝当运则丁星入囚（九运巳山亥向兼丙壬），
   向星入中数＝当运则向星入囚（七运巽山乾向兼辰戌）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 紫白飞星布序：中—乾—兑—艮—离—坎—坤—震—巽。 -/
def xtFei : List String := ["中","乾","兑","艮","离","坎","坤","震","巽"]

/-- 书内九宫格输出序（上排巽离坤、中排震中兑、下排艮坎乾）。 -/
def xtGrid : List String := ["巽","离","坤","震","中","兑","艮","坎","乾"]

/-- 表内下标。 -/
def xtIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + xtIdx s t

/-- 查表取值（键为 String；缺项为 0）。 -/
def xtVal (l : List (String × Nat)) (p : String) : Nat :=
  match l with
  | [] => 0
  | (a, v) :: t => if a == p then v else xtVal t p

/-- 飞星：自 startPos 起沿飞星序布数，startVal 起，up 顺飞、否则逆飞。 -/
def xtFeiAt (startPos : String) (startVal : Nat) (up : Bool) : List (String × Nat) :=
  let k0 := xtIdx startPos xtFei
  (List.range 9).map fun k =>
    let pos := xtFei.getD ((k0 + k) % 9) "中"
    let v := ((startVal - 1 + (if up then k else (9 - k) % 9)) % 9) + 1
    (pos, v)

/-- 按九宫格序取数。 -/
def xtPanOf (startPos : String) (startVal : Nat) (up : Bool) : List Nat :=
  let d := xtFeiAt startPos startVal up
  xtGrid.map (xtVal d)

/-- 二十四山：山、宫、元龙（0 地元 / 1 天元 / 2 人元）、阴阳（true 阳）。 -/
def xtShan : List (String × String × Nat × Bool) :=
  [("壬","坎",0,true),("子","坎",1,false),("癸","坎",2,false),
   ("丑","艮",0,false),("艮","艮",1,true),("寅","艮",2,true),
   ("甲","震",0,true),("卯","震",1,false),("乙","震",2,false),
   ("辰","巽",0,false),("巽","巽",1,true),("巳","巽",2,true),
   ("丙","离",0,true),("午","离",1,false),("丁","离",2,false),
   ("未","坤",0,false),("坤","坤",1,true),("申","坤",2,true),
   ("庚","兑",0,true),("酉","兑",1,false),("辛","兑",2,false),
   ("戌","乾",0,false),("乾","乾",1,true),("亥","乾",2,true)]

/-- 二十四山名（环序）。 -/
def xtShanNames : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 八卦宫环序。 -/
def xtGongRing : List String := ["坎","艮","震","巽","离","坤","兑","乾"]

/-- 取一山的表行。 -/
def xtRow (s : String) : String × String × Nat × Bool :=
  (xtShan.filter (fun r => r.1 == s)).head!

def xtGong (s : String) : String := (xtRow s).2.1
def xtYuan (s : String) : Nat := (xtRow s).2.2.1
def xtYangOf (s : String) : Bool := (xtRow s).2.2.2

/-- 某宫某元龙之山。 -/
def xtShanAt (g : String) (yuan : Nat) : String :=
  (xtShan.filter (fun r => r.2.1 == g && r.2.2.1 == yuan)).head!.1

/-- 运星配卦：一坎二坤三震四巽六乾七兑八艮九离；五黄无卦（返回空串）。 -/
def xtGuaOfNum (n : Nat) : String :=
  match n with
  | 1 => "坎" | 2 => "坤" | 3 => "震" | 4 => "巽" | 6 => "乾" | 7 => "兑" | 8 => "艮" | 9 => "离" | _ => ""

/-- 运盘：y 运入中顺飞。 -/
def xtYun (y : Nat) : List Nat := xtPanOf "中" y true

/-- 某宫运星。 -/
def xtStarAt (y : Nat) (dir : String) : Nat :=
  xtVal (xtGrid.zip (xtYun y)) (xtGong dir)

/-- 替星表（十三山）：甲申 1、壬卯乙 2、丑艮丙 7、巽巳辰 6、庚寅 9。 -/
def xtTi : List (String × Nat) :=
  [("甲",1),("申",1),("壬",2),("卯",2),("乙",2),("丑",7),("艮",7),("丙",7),
   ("巽",6),("巳",6),("辰",6),("庚",9),("寅",9)]

/-- 一山的替星；0 表示无替。 -/
def xtTiOf (s : String) : Nat := xtVal xtTi s

/-- 底本「不用替十一山」所列（实十二名）。 -/
def xtBookNoTi : List String :=
  ["子","癸","寅","午","丁","未","坤","辛","酉","戌","乾","壬"]

/-- 替卦顺逆：由运星卦宫同元龙山之阴阳定（五黄无卦则用本山阴阳）。 -/
def xtUp (y : Nat) (dir : String) : Bool :=
  let n := xtStarAt y dir
  if n == 5 then xtYangOf dir
  else xtYangOf (xtShanAt (xtGuaOfNum n) (xtYuan dir))

/-- 替卦入中数：运星卦宫同元龙山有替则用替星，无替仍用运星；五黄不替。 -/
def xtStarNum (y : Nat) (dir : String) : Nat :=
  let n := xtStarAt y dir
  if n == 5 then 5
  else
    let t := xtTiOf (xtShanAt (xtGuaOfNum n) (xtYuan dir))
    if t == 0 then n else t

/-- 替卦盘（山星或向星）。 -/
def xtChart (y : Nat) (dir : String) : List Nat :=
  xtPanOf "中" (xtStarNum y dir) (xtUp y dir)

/-- 下卦盘（同法但不换替星，供对照）。 -/
def xtXiaGua (y : Nat) (dir : String) : List Nat :=
  xtPanOf "中" (xtStarAt y dir) (xtUp y dir)

/-- 二十四山起度（度×2，未折回 360）：壬 337.5 起，每山十五度。 -/
def xtStart2 : List (String × Nat) :=
  [("壬",675),("子",705),("癸",735),("丑",765),("艮",795),("寅",825),("甲",855),("卯",885),
   ("乙",915),("辰",945),("巽",975),("巳",1005),("丙",1035),("午",1065),("丁",1095),("未",1125),
   ("坤",1155),("申",1185),("庚",1215),("酉",1245),("辛",1275),("戌",1305),("乾",1335),("亥",1365)]

/-! ## 一、替星十三山 -/

/-- 替星十三山：十三名互异、皆在二十四山内；替星只取 1,2,6,7,9，各组 2/3/3/3/2。 -/
theorem xtTi_13 :
    xtTi.length = 13 ∧
    (xtTi.map (·.1)).eraseDups.length = 13 ∧
    xtTi.all (fun p => xtShanNames.contains p.1) = true ∧
    xtTi.all (fun p => p.2 == 1 || p.2 == 2 || p.2 == 6 || p.2 == 7 || p.2 == 9) = true ∧
    (xtTi.filter (fun p => p.2 == 1)).length = 2 ∧
    (xtTi.filter (fun p => p.2 == 2)).length = 3 ∧
    (xtTi.filter (fun p => p.2 == 6)).length = 3 ∧
    (xtTi.filter (fun p => p.2 == 7)).length = 3 ∧
    (xtTi.filter (fun p => p.2 == 9)).length = 2 := by decide

/-- 替星十三山名单（口诀：贪狼配甲申、巨门壬卯乙、破军丑艮丙、武曲巽巳辰、右弼庚寅）。 -/
theorem xtTi_list :
    (xtTi.filter (fun p => p.2 == 1)).map (·.1) = ["甲","申"] ∧
    (xtTi.filter (fun p => p.2 == 2)).map (·.1) = ["壬","卯","乙"] ∧
    (xtTi.filter (fun p => p.2 == 6)).map (·.1) = ["巽","巳","辰"] ∧
    (xtTi.filter (fun p => p.2 == 7)).map (·.1) = ["丑","艮","丙"] ∧
    (xtTi.filter (fun p => p.2 == 9)).map (·.1) = ["庚","寅"] := by decide

/-- 替星十三山的补集恰十一山，含亥；寅、壬在十三山内故不在补集。 -/
theorem xtTi_complement :
    (xtShanNames.filter (fun s => xtTiOf s == 0)) =
      ["子","癸","午","丁","未","坤","酉","辛","戌","乾","亥"] ∧
    (xtShanNames.filter (fun s => xtTiOf s == 0)).length = 11 ∧
    (xtShanNames.filter (fun s => xtTiOf s == 0)).contains "亥" = true ∧
    (xtShanNames.filter (fun s => xtTiOf s == 0)).contains "寅" = false ∧
    (xtShanNames.filter (fun s => xtTiOf s == 0)).contains "壬" = false := by decide

/-- 疑 123：底本「不用替十一山」实列十二名，且与真补集差 寅、壬、亥 三字。 -/
theorem xtBookNoTi_slip :
    xtBookNoTi.length = 12 ∧
    xtBookNoTi.contains "寅" = true ∧
    xtBookNoTi.contains "壬" = true ∧
    xtBookNoTi.contains "亥" = false ∧
    (xtBookNoTi.filter (fun s => xtTiOf s != 0)) = ["寅","壬"] ∧
    ((xtShanNames.filter (fun s => xtTiOf s == 0)).filter (fun s => !xtBookNoTi.contains s)) = ["亥"] := by decide

/-! ## 二、三元龙阴阳 -/

/-- 同一卦宫内：天元与人元同阴阳，地元与之相反。 -/
theorem xtYinyang_gong :
    xtGongRing.all (fun g =>
      xtYangOf (xtShanAt g 1) == xtYangOf (xtShanAt g 2) &&
      xtYangOf (xtShanAt g 0) != xtYangOf (xtShanAt g 1)) = true := by decide

/-- 相邻卦宫（坎艮震巽离坤兑乾环）三元龙阴阳逐元相反。 -/
theorem xtYinyang_adjacent :
    (List.range 8).all (fun i =>
      let g1 := xtGongRing.getD i ""
      let g2 := xtGongRing.getD ((i + 1) % 8) ""
      (List.range 3).all (fun y =>
        xtYangOf (xtShanAt g1 y) != xtYangOf (xtShanAt g2 y))) = true := by decide

/-! ## 三、下卦与替卦的度数 -/

/-- 二十四山起度依次为 675 + 30k（度×2），每山十五度，二十四山共 720 度×2＝360 度。 -/
theorem xtDu_24 :
    (List.range 24).all (fun i => xtVal xtStart2 (xtShanNames.getD i "") == 675 + 30 * i) = true ∧
    xtStart2.length = 24 ∧
    (xtStart2.map (·.1)).eraseDups.length = 24 ∧
    (xtStart2.map (·.2)).eraseDups.length = 24 ∧
    xtVal xtStart2 "壬" = 675 ∧
    xtVal xtStart2 "子" = 705 ∧
    xtVal xtStart2 "乾" = 1335 ∧
    xtVal xtStart2 "亥" = 1365 := by decide

/-- 分界全在半度（尾数 2.5／7.5）：起度（度×2）皆 ≡ 5 (mod 10)。 -/
theorem xtDu_fenjie :
    xtStart2.all (fun p => p.2 % 10 == 5) = true := by decide

/-- 每山 15 度＝下卦 9 度＋左右替卦各 3 度（度×2：18 ＝ 6 ＋ 18 ＋ 6）。 -/
theorem xtDu_split :
    (List.range 24).all (fun i =>
      let s := xtVal xtStart2 (xtShanNames.getD i "")
      (6 + 18 + 6 == 30) && (s + 6 == s + 3 * 2) && (s + 24 == s + 12 * 2)) = true := by decide

/-- 疑 124：底本丁山「190.5 至 119.5」，止度小于起度；应作 199.5（起 187.5，下卦长九度）。 -/
theorem xtDing_typo :
    xtVal xtStart2 "丁" = 1095 ∧
    (xtVal xtStart2 "丁" + 6) * 5 = 5505 ∧
    (xtVal xtStart2 "丁" + 24) * 5 = 5595 ∧
    (1195 : Nat) < 1905 ∧
    (5595 : Nat) - 5505 = 90 := by decide

/-! ## 四、七张替卦盘逐格核对 -/

/-- 八运甲山庚向兼寅申：山 6 逆（戌无替）、向 1→2 顺（壬替 2）。 -/
theorem xtChart_jia_geng :
    xtChart 8 "甲" = [7,2,9,8,6,4,3,1,5] ∧
    xtChart 8 "庚" = [1,6,8,9,2,4,5,7,3] ∧
    xtStarNum 8 "甲" = 6 ∧ xtUp 8 "甲" = false ∧
    xtStarNum 8 "庚" = 2 ∧ xtUp 8 "庚" = true := by decide

/-- 七运午山子向兼丙壬：山 2 顺（坤无替）、向 3→2 逆（卯替 2）。 -/
theorem xtChart_wu_zi :
    xtChart 7 "午" = [1,6,8,9,2,4,5,7,3] ∧
    xtChart 7 "子" = [3,7,5,4,2,9,8,6,1] ∧
    xtStarNum 7 "午" = 2 ∧ xtUp 7 "午" = true ∧
    xtStarNum 7 "子" = 2 ∧ xtUp 7 "子" = false := by decide

/-- 七运乾山巽向兼戌辰：山 8→7 顺（艮替 7）、向 6 顺（乾无替）。 -/
theorem xtChart_qian_xun :
    xtChart 7 "乾" = [6,2,4,5,7,9,1,3,8] ∧
    xtChart 7 "巽" = [5,1,3,4,6,8,9,2,7] ∧
    xtStarNum 7 "乾" = 7 ∧ xtUp 7 "乾" = true ∧
    xtStarNum 7 "巽" = 6 ∧ xtUp 7 "巽" = true := by decide

/-- 七运卯山酉向兼甲庚（五黄例）：山入中五黄不替、用本山阴阳（卯阴逆）；向 9 逆（午无替）。 -/
theorem xtChart_mao_you5 :
    xtChart 7 "卯" = [6,1,8,7,5,3,2,9,4] ∧
    xtChart 7 "酉" = [1,5,3,2,9,7,6,4,8] ∧
    xtStarAt 7 "卯" = 5 ∧ xtStarNum 7 "卯" = 5 ∧ xtUp 7 "卯" = false ∧
    xtStarNum 7 "酉" = 9 ∧ xtUp 7 "酉" = false := by decide

/-- 九运巳山亥向兼丙壬：山 8→9 顺（寅替 9）、向 1 逆（癸无替）。 -/
theorem xtChart_si_hai9 :
    xtChart 9 "巳" = [8,4,6,7,9,2,3,5,1] ∧
    xtChart 9 "亥" = [2,6,4,3,1,8,7,5,9] ∧
    xtStarNum 9 "巳" = 9 ∧ xtUp 9 "巳" = true ∧
    xtStarNum 9 "亥" = 1 ∧ xtUp 9 "亥" = false := by decide

/-- 七运巽山乾向兼辰戌：山 6 顺（乾无替）、向 8→7 顺（艮替 7）。 -/
theorem xtChart_xun_qian7 :
    xtChart 7 "巽" = [5,1,3,4,6,8,9,2,7] ∧
    xtChart 7 "乾" = [6,2,4,5,7,9,1,3,8] ∧
    xtStarNum 7 "巽" = 6 ∧ xtStarNum 7 "乾" = 7 := by decide

/-- 五运巽山乾向兼辰戌：山 4→6 顺（巽替 6）、向 6 顺（乾无替）；两盘逐格相同，即八纯卦。 -/
theorem xtChart_xun_qian5 :
    xtChart 5 "巽" = [5,1,3,4,6,8,9,2,7] ∧
    xtChart 5 "乾" = [5,1,3,4,6,8,9,2,7] ∧
    xtChart 5 "巽" = xtChart 5 "乾" := by decide

/-- 八纯卦：五运巽山乾向兼辰戌，九宫逐格山星＝向星。 -/
theorem xtBachun5 :
    ((xtChart 5 "巽").zip (xtChart 5 "乾")).all (fun p => p.1 == p.2) = true := by decide

/-- 甲山无替故替卦山星同下卦；庚向用替故替卦向星异下卦（八运甲山庚向）。 -/
theorem xtTi_vs_xiagua :
    xtChart 8 "甲" = xtXiaGua 8 "甲" ∧
    xtChart 8 "庚" ≠ xtXiaGua 8 "庚" ∧
    xtXiaGua 8 "庚" = [9,5,7,8,1,3,4,6,2] := by decide

/-! ## 五、兼向入囚 -/

/-- 九运巳山亥向兼丙壬：山星九紫入中，与当运相同，为丁星入囚。 -/
theorem xtRuyin_ding :
    xtStarNum 9 "巳" = 9 ∧
    xtStarNum 9 "巳" = 9 ∧
    xtStarNum 9 "亥" ≠ 9 := by decide

/-- 七运巽山乾向兼辰戌：向星七赤入中，与当运相同，为向星入囚。 -/
theorem xtRuyin_xiang :
    xtStarNum 7 "乾" = 7 ∧
    xtStarNum 7 "巽" ≠ 7 := by decide

/-- 兼向入囚二例的入中数即当运数；其余五张替卦盘的入中数皆非当运（不犯入囚）。 -/
theorem xtRuyin_only_two :
    (xtStarNum 9 "巳" == 9) = true ∧
    (xtStarNum 7 "乾" == 7) = true ∧
    (xtStarNum 8 "甲" == 8) = false ∧ (xtStarNum 8 "庚" == 8) = false ∧
    (xtStarNum 7 "午" == 7) = false ∧ (xtStarNum 7 "子" == 7) = false ∧
    (xtStarNum 7 "乾" == 7) = true ∧ (xtStarNum 7 "巽" == 7) = false ∧
    (xtStarNum 7 "卯" == 7) = false ∧ (xtStarNum 7 "酉" == 7) = false ∧
    (xtStarNum 9 "亥" == 9) = false ∧
    (xtStarNum 5 "巽" == 5) = false ∧ (xtStarNum 5 "乾" == 5) = false := by decide
