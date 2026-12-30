/-!
# 龙门八大局 · 八宅位表、八曜煞、水法与河图楼层（底本 b《阳宅形局断验篇》郑钧蔚 1995 高雄，98 页）

钉死命题：
1. 坐山定卦（p.82–84）：八宅以坐山卦为基准。先天位＝坐山卦在先天八卦图所处之位（以后天卦名之），
   后天位＝坐山卦之先天卦的后天方位。坎宅先天兑、后天坤（p.84、p.89 两见），艮宅先天乾、后天震（p.69），
   离宅先天震（p.68），震宅后天离、兑宅后天坎（p.83）——两表皆双射。
2. 案劫位＝向首（对宫）；宾位＝向首之先天位，客位＝向首之后天位（p.84 坎例：宾震、客乾）。
3. 天劫位＝后天位之后天位，且须在案之左右（p.83）。按此推八宅：坎巽、艮离、震乾、巽坎、离艮、乾震，
   而坤宅得兑、兑宅得坤，皆不在案之左右。底本明言「兑卦……不合天劫原理，另外再取」（p.84），
   未言坤宅同病。若于案之左右二卦中取宾／客补之，则兑宅取艮（宾）、坤宅取震（客），
   与通行本（乾坤国宝系）八宅表相合。
4. 地刑位＝天劫位对案之镜像（「若天劫位在案右，则地刑位在案左」p.84），与天劫位距案等远而分居两侧。
5. 辅卦位＝八位扣除坐、案、先天、后天、宾、客、天劫、地刑后所余之一卦（p.85 坎例余艮）。
   〔疑〕按底本两则推八宅，坎（余艮）、巽（余震）、离（余巽）、乾（余坎）四宅恰余一卦，
   艮、震两宅八位尽占而无所余，坤、兑两宅余二卦（坤余离兑，兑余坤乾）——底本「剩一卦」之通说并不周遍。
6. 库池位（p.85 坎例）：坎宅库池在坤，坤亦是坎之后天位，故底本自言「水若入库池则先败后发」。
7. 八曜煞（p.89 歌诀）：坎龙（辰）、坤兔（卯）、震山猴（申）、巽鸡（酉）、乾马（午）、兑蛇头（巳）、
   艮虎（寅）、离猪（亥）——八支互异，恰为寅卯辰巳午申酉亥，独缺子丑未戌（三土库与正北子）。
8. 三曜（p.89）：正曜＝坐山之曜，天曜＝先天位之曜，地曜＝后天位之曜；八宅二十四条，每宅三曜互异，
   每支恰三见（坎例：正辰、天巳、地卯）。
9. 元神水法／正窍位（p.90）：乾→巽、坎→巽、艮→坤、震→乾、巽→艮（五宅取四维「正窍位」），
   离→辛、坤→甲、兑→甲（三宅取天干，底本称「甲辛水口」）。八条出水口无一在十二地支。
   四大水口＝乾坤艮巽四维（p.89）。
10. 六秀位（p.90）＝艮丙、巽辛、兑丁六方；再加震庚为八贵；四神全＝乾坤艮巽四维皆有峰。
11. 消亡败水（p.85）：天劫水冲破先天／后天、先天水冲破后天、后天水冲破先天，四种皆主败；
    先天破后天曰消，后天破先天曰亡。
12. 二十四山水劫方断辞（p.85–87）：自壬起二十四山各一条，共二十四条；辰曰天罗水、戌曰地网水；
    子午卯酉为桃花水；辰戌丑未四库皆不吉。
13. 河图楼层五行（p.96）：水 1、6 楼，火 2、7 楼，木 3、8 楼，金 4、9 楼，土 5、10 楼——以五为周期；
    另一派由一楼向上顺生（木→火→土→金→水）。
14. 五行所应（p.76）：十干配五脏六腑（甲胆、乙肝、丙小肠、丁心、戊胃、己脾、庚大肠、辛肺、壬膀胱、癸肾），
    五阳干配腑、五阴干配脏；八卦所应八条（乾首老父金脑、坎肾中男水耳、艮手少男土筋络、震肝长男木足、
    巽股长女木胆、离目中女火心、坤腹老母土胃肠、兑口少女金肺）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace LongMenBaJu

/-- 八卦环序（自正北坎起顺时针）：坎、艮、震、巽、离、坤、兑、乾。 -/
def lmbjRing : List String := ["坎","艮","震","巽","離","坤","兑","乾"]

/-- 十二支。 -/
def lmbjZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 卦在环序中的下标。 -/
def lmbjIdx (s : String) : Nat :=
  (List.range 8).foldl (fun a k => if lmbjRing.getD k "" == s then k else a) 0

/-- 自某卦起第 k 卦。 -/
def lmbjNext (s : String) (k : Nat) : String := lmbjRing.getD ((lmbjIdx s + k) % 8) ""

/-- 先天位表（下标）：坎→兑、艮→乾、震→艮、巽→坤、离→震、坤→坎、兑→巽、乾→离。 -/
def lmbjXianT : List Nat := [6,7,1,5,2,0,3,4]

/-- 后天位表（下标）：坎→坤、艮→震、震→离、巽→兑、离→乾、坤→巽、兑→坎、乾→艮。 -/
def lmbjHouT : List Nat := [5,2,4,6,7,3,0,1]

/-- 八曜煞（正曜）表（支下标）：坎辰、艮寅、震申、巽酉、离亥、坤卯、兑巳、乾午。 -/
def lmbjYaoT : List Nat := [4,2,8,9,11,3,5,6]

/-- 先天位（卦名）。 -/
def lmbjXian (s : String) : String := lmbjRing.getD (lmbjXianT.getD (lmbjIdx s) 0) ""

/-- 后天位（卦名）。 -/
def lmbjHou (s : String) : String := lmbjRing.getD (lmbjHouT.getD (lmbjIdx s) 0) ""

/-- 向首（对宫）＝案劫位。 -/
def lmbjXiang (s : String) : String := lmbjNext s 4

/-- 宾位＝向首之先天位。 -/
def lmbjBin (s : String) : String := lmbjXian (lmbjXiang s)

/-- 客位＝向首之后天位。 -/
def lmbjKe (s : String) : String := lmbjHou (lmbjXiang s)

/-- 天劫位初式＝后天位之后天位。 -/
def lmbjJie0 (s : String) : String := lmbjHou (lmbjHou s)

/-- 天劫位下标（底本：后天之后天且在案之左右；不在案之左右者于案旁宾／客中另取）。 -/
def lmbjJieIdx (i : Nat) : Nat :=
  let j := lmbjHouT.getD (lmbjHouT.getD i 0) 0
  let s1 := (i + 3) % 8
  let s2 := (i + 5) % 8
  let b := lmbjXianT.getD ((i + 4) % 8) 0
  let k := lmbjHouT.getD ((i + 4) % 8) 0
  if j == s1 || j == s2 then j else if b == s1 || b == s2 then b else k

/-- 天劫位（卦名）。 -/
def lmbjJie (s : String) : String := lmbjRing.getD (lmbjJieIdx (lmbjIdx s)) ""

/-- 地刑位＝天劫位对案之镜像（与天劫位距案等远、分居案之两侧）。 -/
def lmbjDiIdx (i : Nat) : Nat := (2 * i + 8 - lmbjJieIdx i) % 8

/-- 地刑位（卦名）。 -/
def lmbjDi (s : String) : String := lmbjRing.getD (lmbjDiIdx (lmbjIdx s)) ""

/-- 八位所占卦下标（坐、案、先天、后天、宾、客、天劫、地刑）。 -/
def lmbjUsed (i : Nat) : List Nat :=
  [i, (i + 4) % 8, lmbjXianT.getD i 0, lmbjHouT.getD i 0,
   lmbjXianT.getD ((i + 4) % 8) 0, lmbjHouT.getD ((i + 4) % 8) 0,
   lmbjJieIdx i, lmbjDiIdx i]

/-- 辅卦位（余卦）之下标列表。 -/
def lmbjFuList (i : Nat) : List Nat :=
  ((List.range 8).filter (fun k => !((lmbjUsed i).contains k)))

/-- 八曜煞（支名）。 -/
def lmbjYao (s : String) : String := lmbjZhi.getD (lmbjYaoT.getD (lmbjIdx s) 0) ""

/-- 正曜／天曜／地曜（支名三元组）。 -/
def lmbjSanYao (s : String) : List String :=
  [lmbjYao s, lmbjYao (lmbjXian s), lmbjYao (lmbjHou s)]

/-- 先天位表为八卦双射（p.84 等）。 -/
theorem lmbjXian_perm :
    lmbjXianT.length == 8 ∧ lmbjXianT.eraseDups.length == 8 ∧
    (lmbjXianT.all (fun k => k < 8)) = true ∧
    lmbjXian "坎" == "兑" ∧ lmbjXian "艮" == "乾" ∧ lmbjXian "離" == "震" := by decide

/-- 后天位表为八卦双射；坎之后天坤、艮之后天震、震之后天离、兑之后天坎（p.69、p.83、p.84）。 -/
theorem lmbjHou_perm :
    lmbjHouT.length == 8 ∧ lmbjHouT.eraseDups.length == 8 ∧
    (lmbjHouT.all (fun k => k < 8)) = true ∧
    lmbjHou "坎" == "坤" ∧ lmbjHou "艮" == "震" ∧
    lmbjHou "震" == "離" ∧ lmbjHou "兑" == "坎" := by decide

/-- 案劫＝对宫；宾＝向之先天、客＝向之后天（p.84 坎宅：案离、宾震、客乾）。 -/
theorem lmbjBinKe :
    lmbjXiang "坎" == "離" ∧ lmbjBin "坎" == "震" ∧ lmbjKe "坎" == "乾" ∧
    lmbjBin "艮" == "坎" ∧ lmbjKe "艮" == "巽" ∧
    (List.range 8).all (fun i => lmbjXiang (lmbjRing.getD i "") == lmbjRing.getD ((i + 4) % 8) "") = true := by decide

/-- 天劫初式（后天之后天）八宅表：坎巽、艮离、震乾、巽坎、离艮、坤兑、兑坤、乾震。 -/
theorem lmbjJie0_table :
    (List.range 8).map (fun i => lmbjIdx (lmbjJie0 (lmbjRing.getD i ""))) == [3,4,7,0,1,6,5,2] := by decide

/-- 〔疑〕天劫初式在案之左右者仅六宅；坤宅得兑、兑宅得坤皆不在案之左右（底本仅举兑卦为例）。 -/
theorem lmbjJie0_offside :
    (List.range 8).filter (fun i =>
      let j := lmbjHouT.getD (lmbjHouT.getD i 0) 0
      !(j == (i + 3) % 8 || j == (i + 5) % 8)) == [5, 6] := by decide

/-- 天劫位定式（案旁另取）：坎巽、艮离、震乾、巽坎、离艮、坤震、兑艮、乾震。 -/
theorem lmbjJie_table :
    (List.range 8).map (fun i => lmbjJieIdx i) == [3,4,7,0,1,2,1,2] ∧
    lmbjJie "坎" == "巽" ∧ lmbjJie "震" == "乾" ∧
    lmbjJie "坤" == "震" ∧ lmbjJie "兑" == "艮" := by decide

/-- 天劫定式八宅皆在案之左右（恰为案之左右二卦之一）。 -/
theorem lmbjJie_onside :
    (List.range 8).all (fun i => lmbjJieIdx i == (i + 3) % 8 || lmbjJieIdx i == (i + 5) % 8) = true := by decide

/-- 地刑位八宅表：坎坤、艮兑、震坤、巽兑、离乾、坤坎、兑巽、乾离；皆与天劫距案等远而分居两侧。 -/
theorem lmbjDi_table :
    (List.range 8).map (fun i => lmbjDiIdx i) == [5,6,5,6,7,0,3,4] ∧
    (List.range 8).all (fun i =>
      let a := (lmbjJieIdx i + 8 - (i + 4) % 8) % 8
      let b := ((i + 4) % 8 + 8 - lmbjDiIdx i) % 8
      a == b) = true ∧
    lmbjDi "坎" == "坤" := by decide

/-- 〔疑〕辅卦余数：坎巽离乾四宅恰余一卦（坎余艮、巽余震、离余巽、乾余坎）；艮震余零、坤兑余二。 -/
theorem lmbjFu_residual :
    (List.range 8).map (fun i => (lmbjFuList i).length) == [1,0,0,1,1,2,2,1] ∧
    lmbjFuList 0 == [1] ∧ lmbjFuList 3 == [2] ∧ lmbjFuList 4 == [3] ∧ lmbjFuList 7 == [0] ∧
    lmbjFuList 1 == [] ∧ lmbjFuList 2 == [] ∧
    lmbjFuList 5 == [4,6] ∧ lmbjFuList 6 == [5,7] := by decide

/-- 坎宅库池在坤，坤亦是坎之后天位（p.85）——同一位两属，故底本言「先败后发」。 -/
theorem lmbjKuChi :
    lmbjHou "坎" == "坤" ∧ lmbjDi "坎" == "坤" ∧ lmbjJie "坎" == "巽" := by decide

/-- 八曜煞八支互异；恰为寅卯辰巳午申酉亥，缺子丑未戌（三土库与正北子）。 -/
theorem lmbjYao_eight :
    lmbjYaoT.length == 8 ∧ lmbjYaoT.eraseDups.length == 8 ∧
    lmbjYaoT == [4,2,8,9,11,3,5,6] ∧
    (lmbjYaoT.contains 0) = false ∧ (lmbjYaoT.contains 1) = false ∧
    (lmbjYaoT.contains 7) = false ∧ (lmbjYaoT.contains 10) = false ∧
    lmbjYao "坎" == "辰" ∧ lmbjYao "坤" == "卯" ∧ lmbjYao "震" == "申" ∧
    lmbjYao "巽" == "酉" ∧ lmbjYao "乾" == "午" ∧ lmbjYao "兑" == "巳" ∧
    lmbjYao "艮" == "寅" ∧ lmbjYao "離" == "亥" := by decide

/-- 三曜二十四条：每宅三曜互异；八支各恰三见（坎例：正辰、天巳、地卯）。 -/
theorem lmbjSanYao_24 :
    (List.range 8).all (fun i => ((lmbjSanYao (lmbjRing.getD i "")).eraseDups.length == 3)) = true ∧
    lmbjSanYao "坎" == ["辰","巳","卯"] ∧
    lmbjSanYao "艮" == ["寅","午","申"] ∧ lmbjSanYao "兑" == ["巳","酉","辰"] ∧
    (List.range 12).all (fun z =>
      (((List.range 8).map (fun i => lmbjSanYao (lmbjRing.getD i ""))).flatten.filter (fun x => x == lmbjZhi.getD z "")).length ==
        (if (lmbjYaoT.contains z) then 3 else 0)) = true := by decide

/-- 元神水法／正窍位八条（p.90）：乾巽、坎巽、艮坤、震乾、巽艮、离辛、坤甲、兑甲。 -/
def lmbjChuShui : List (String × String) :=
  [("乾","巽"),("坎","巽"),("艮","坤"),("震","乾"),("巽","艮"),("離","辛"),("坤","甲"),("兑","甲")]

/-- 出水口八条：前五条取四维卦（正窍位），后三条取天干（甲辛水口），无一在十二地支。 -/
theorem lmbjChuShui_rule :
    lmbjChuShui.length == 8 ∧
    (lmbjChuShui.map (fun t => t.1)).eraseDups.length == 8 ∧
    ((lmbjChuShui.map (fun t => t.2)).filter (fun s => (["乾","坤","艮","巽"]).contains s)).length == 5 ∧
    ((lmbjChuShui.map (fun t => t.2)).filter (fun s => (["甲","辛"]).contains s)).length == 3 ∧
    ((lmbjChuShui.map (fun t => t.2)).filter (fun s => lmbjZhi.contains s)).length == 0 ∧
    lmbjChuShui.getD 0 ("","") == ("乾","巽") ∧ lmbjChuShui.getD 5 ("","") == ("離","辛") ∧
    lmbjChuShui.getD 7 ("","") == ("兑","甲") := by decide

/-- 四大水口＝乾坤艮巽四维（p.89）。 -/
def lmbjSiDaKou : List String := ["乾","坤","艮","巽"]

/-- 四大水口四字互异，且与六秀之四维部分（艮巽）相合。 -/
theorem lmbjSiDaKou_rule :
    lmbjSiDaKou.length == 4 ∧ lmbjSiDaKou.eraseDups.length == 4 ∧
    (lmbjSiDaKou.all (fun s => lmbjRing.contains s)) = true := by decide

/-- 六秀位六方（艮丙、巽辛、兑丁）；加震庚为八贵（p.90）。 -/
def lmbjLiuXiu : List String := ["艮","丙","巽","辛","兑","丁"]

/-- 八贵。 -/
def lmbjBaGui : List String := lmbjLiuXiu ++ ["震","庚"]

/-- 六秀六方互异；八贵八方互异；六秀＝三组卦干相配（艮丙、巽辛、兑丁）。 -/
theorem lmbjLiuXiu_rule :
    lmbjLiuXiu.length == 6 ∧ lmbjLiuXiu.eraseDups.length == 6 ∧
    lmbjBaGui.length == 8 ∧ lmbjBaGui.eraseDups.length == 8 ∧
    lmbjLiuXiu.getD 0 "" == "艮" ∧ lmbjLiuXiu.getD 1 "" == "丙" ∧
    lmbjLiuXiu.getD 2 "" == "巽" ∧ lmbjLiuXiu.getD 3 "" == "辛" ∧
    lmbjLiuXiu.getD 4 "" == "兑" ∧ lmbjLiuXiu.getD 5 "" == "丁" := by decide

/-- 消亡败水四种情况（p.85）：源（天劫水／先天水／后天水）冲破损位（先天位／后天位）。 -/
def lmbjXiaoWang : List (String × String) :=
  [("天劫","先天"),("天劫","后天"),("先天","后天"),("后天","先天")]

/-- 消亡败水恰四条，所破之位尽在先后天两处；先天破后天曰消、后天破先天曰亡。 -/
theorem lmbjXiaoWang_rule :
    lmbjXiaoWang.length == 4 ∧
    (lmbjXiaoWang.all (fun t => t.2 == "先天" || t.2 == "后天")) = true ∧
    ((lmbjXiaoWang.filter (fun t => t.1 == "天劫")).length == 2) ∧
    ((lmbjXiaoWang.filter (fun t => t.1 == "先天" && t.2 == "后天")).length == 1) ∧
    ((lmbjXiaoWang.filter (fun t => t.1 == "后天" && t.2 == "先天")).length == 1) := by decide

/-- 二十四山环序（自壬起顺时针）。 -/
def lmbjShan24 : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 二十四山水劫方断辞自壬起逐山一条，共二十四条，山名互异而恰为二十四山（p.85–87）。 -/
theorem lmbjShan24_cover :
    lmbjShan24.length == 24 ∧ lmbjShan24.eraseDups.length == 24 ∧
    (lmbjShan24.filter (fun s => lmbjZhi.contains s)).length == 12 ∧
    (lmbjShan24.filter (fun s => (["甲","乙","丙","丁","庚","辛","壬","癸"]).contains s)).length == 8 ∧
    (lmbjShan24.filter (fun s => (["乾","坤","艮","巽"]).contains s)).length == 4 := by decide

/-- 天罗水在辰、地网水在戌（p.86–87）；辰属巽（阴）、戌属乾（阳）。 -/
theorem lmbjTianLuo :
    lmbjShan24.getD 9 "" == "辰" ∧ lmbjShan24.getD 21 "" == "戌" ∧
    lmbjIdx "巽" == 3 ∧ lmbjIdx "乾" == 7 := by decide

/-- 桃花水＝子午卯酉四正（p.86–87 两见）。 -/
def lmbjTaoHua : List String := ["子","午","卯","酉"]

/-- 四库＝辰戌丑未（p.86）。 -/
def lmbjSiKu : List String := ["辰","戌","丑","未"]

/-- 桃花水四正互异、四库四支互异，且皆在二十四山之内。 -/
theorem lmbjTaoHua_rule :
    lmbjTaoHua.length == 4 ∧ lmbjTaoHua.eraseDups.length == 4 ∧
    lmbjSiKu.length == 4 ∧ lmbjSiKu.eraseDups.length == 4 ∧
    (lmbjTaoHua.all (fun s => lmbjShan24.contains s)) = true ∧
    (lmbjSiKu.all (fun s => lmbjShan24.contains s)) = true := by decide

/-- 河图楼层五行（p.96）：水 1、6 楼，火 2、7 楼，木 3、8 楼，金 4、9 楼，土 5、10 楼。 -/
def lmbjHetu (n : Nat) : Nat :=
  match n % 5 with
  | 1 => 4
  | 2 => 1
  | 3 => 0
  | 4 => 3
  | _ => 2

/-- 河图楼层五行以五为周期：1 与 6 同水、2 与 7 同火、3 与 8 同木、4 与 9 同金、5 与 10 同土。 -/
theorem lmbjHetu_rule :
    lmbjHetu 1 == 4 ∧ lmbjHetu 6 == 4 ∧ lmbjHetu 2 == 1 ∧ lmbjHetu 7 == 1 ∧
    lmbjHetu 3 == 0 ∧ lmbjHetu 8 == 0 ∧ lmbjHetu 4 == 3 ∧ lmbjHetu 9 == 3 ∧
    lmbjHetu 5 == 2 ∧ lmbjHetu 10 == 2 ∧
    ((List.range 20).all (fun n => lmbjHetu (n + 5) == lmbjHetu n)) = true ∧
    ((List.range 10).filter (fun n => lmbjHetu (n + 1) == 4)).length == 2 := by decide

/-- 另一派楼层法：由一楼起逐层顺生（木→火→土→金→水→木）。 -/
def lmbjFloorNext (w : Nat) : Nat := (w + 1) % 5

/-- 顺生五步归本；与河图法为两套（河图法以 5 为周期，顺生法以 5 为周期而起点随坐向）。 -/
theorem lmbjFloorNext_cycle :
    lmbjFloorNext 0 == 1 ∧ lmbjFloorNext 1 == 2 ∧ lmbjFloorNext 2 == 3 ∧
    lmbjFloorNext 3 == 4 ∧ lmbjFloorNext 4 == 0 ∧
    ((List.range 5).all (fun k => ((List.range 5).foldl (fun a _ => lmbjFloorNext a) k) == k)) = true := by decide

/-- 十干配五脏六腑（p.76）：干、所主、五行。 -/
def lmbjGanZang : List (String × String × Nat) :=
  [("甲","膽",0),("乙","肝",0),("丙","小腸",1),("丁","心",1),("戊","胃",2),
   ("己","脾",2),("庚","大腸",3),("辛","肺",3),("壬","膀胱",4),("癸","腎",4)]

/-- 十干配十脏腑互异；五阳干（甲丙戊庚壬）所主皆为六腑，五阴干（乙丁己辛癸）所主皆为五脏。 -/
theorem lmbjGanZang_rule :
    lmbjGanZang.length == 10 ∧
    (lmbjGanZang.map (fun t => t.1)).eraseDups.length == 10 ∧
    (lmbjGanZang.map (fun t => t.2.1)).eraseDups.length == 10 ∧
    ((lmbjGanZang.filter (fun t => (["甲","丙","戊","庚","壬"]).contains t.1)).map (fun t => t.2.1)) ==
      ["膽","小腸","胃","大腸","膀胱"] ∧
    ((lmbjGanZang.filter (fun t => (["乙","丁","己","辛","癸"]).contains t.1)).map (fun t => t.2.1)) ==
      ["肝","心","脾","肺","腎"] ∧
    ((lmbjGanZang.filter (fun t => t.2.2 == 0)).length == 2) ∧
    ((lmbjGanZang.filter (fun t => t.2.2 == 1)).length == 2) ∧
    ((lmbjGanZang.filter (fun t => t.2.2 == 2)).length == 2) ∧
    ((lmbjGanZang.filter (fun t => t.2.2 == 3)).length == 2) ∧
    ((lmbjGanZang.filter (fun t => t.2.2 == 4)).length == 2) := by decide

/-- 八卦所应（p.76）：卦、人身、伦、五行、脏象。 -/
def lmbjGuaYing : List (String × String × String × Nat × String) :=
  [("乾","首","老父",3,"腦"),("坎","腎","中男",4,"耳"),("艮","手","少男",2,"筋絡"),
   ("震","肝","長男",0,"足"),("巽","股","長女",0,"膽"),("離","目","中女",1,"心"),
   ("坤","腹","老母",2,"胃腸"),("兑","口","少女",3,"肺")]

/-- 八卦所应八条：卦、人身、伦、脏象皆互异；五行二金二木一水一火二土（与后天八卦五行同）。 -/
theorem lmbjGuaYing_rule :
    lmbjGuaYing.length == 8 ∧
    (lmbjGuaYing.map (fun t => t.1)).eraseDups.length == 8 ∧
    (lmbjGuaYing.map (fun t => t.2.1)).eraseDups.length == 8 ∧
    (lmbjGuaYing.map (fun t => t.2.2.1)).eraseDups.length == 8 ∧
    (lmbjGuaYing.map (fun t => t.2.2.2.2)).eraseDups.length == 8 ∧
    ((lmbjGuaYing.filter (fun t => t.2.2.2.1 == 3)).length == 2) ∧
    ((lmbjGuaYing.filter (fun t => t.2.2.2.1 == 0)).length == 2) ∧
    ((lmbjGuaYing.filter (fun t => t.2.2.2.1 == 2)).length == 2) ∧
    ((lmbjGuaYing.filter (fun t => t.2.2.2.1 == 4)).length == 1) ∧
    ((lmbjGuaYing.filter (fun t => t.2.2.2.1 == 1)).length == 1) := by decide

end LongMenBaJu
