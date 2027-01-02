/-!
# 王公阳宅神断 · 三合双山、冲穿刑、八煞、四路黄泉、十干长生、九进翻卦

底本：《王公阳宅神断》（八宅派风水真传秘笈，金之芒辑；集文书局印行，汉口满春里通记印刷局承印；b8_03，79 页）。
所取诸表见书 1–40 页（PDF p4、p20、p25、p42、p70）：「三合五行」「十二地支」「干支五行阴阳长生」
「八煞」「四大黄泉」「分房/九进翻卦」。

钉死命题：
1. 三合双山四局：申子辰＋坤壬乙为水局（文曲）、亥卯未＋乾甲丁为木局（贪狼）、
   寅午戌＋艮丙辛为火局（廉贞）、巳酉丑＋巽庚癸为金局（武曲）；四局各三支三干，
   十二支、十二山（八干四维）各恰一属，无遗无重。
2. 十二支六冲：子午、丑未、寅申、卯酉、辰戌、巳亥（六对，对冲支相隔六位）。
3. 十二支六穿（六害）：子未、丑午、寅巳、卯辰、申亥、酉戌（六对，无重无遗）。
4. 十二支三刑：寅巳申（恃势）、丑戌未（无恩）、子卯（无礼）、辰午酉亥（自刑）。
5. 八煞歌（书 40 页）：「坎龙坤兔震山猴，巽鸡离猪兑蛇头，艮虎乾马为八煞」——
   坎辰、坤卯、震申、巽酉、离亥、兑巳、艮寅、乾午，八卦各一煞支，八支互异。
6. 四大黄泉（书 136 页）：「庚丁坤上是黄泉，乙丙须防巽水先，甲癸向中忧见艮，辛壬水路怕当乾」——
   庚丁→坤、乙丙→巽、甲癸→艮、辛壬→乾；八干（除戊己）各属一方，四维各收二干。
7. 十干长生（书 37 页）：阳干顺行、阴干逆行；甲长生亥、丙长生寅、庚长生巳、壬长生申、
   戊土「长生附在申」（随壬，土寄水）；乙长生午、丁长生酉、辛长生子、癸长生卯、己土附卯。
   阳干四长生恰为四生支（寅申巳亥），阴干四长生恰为四仲支（子午卯酉）。
   「戊附申、己附卯」与 b8_01《阳宅秘论》五行壬运「土寄水（申）」同口径。
8. 九进翻卦（书 25 页坎宅例）：自坐宫伏位起，变爻序为初、中、上、中、初、中、上、中
   （掩码 1,2,4,2,1,2,4,2），得掩码 0,1,3,7,5,4,6,2,0，即星序
   伏位、祸害、天医、延年、六煞、生气、五鬼、绝命、伏位（九进复归本宫伏位）；
   与八宅「门卦 XOR 位卦」定星全同（翻卦即逐爻异或）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

set_option maxRecDepth 20000

/-- 十二支（子 0 … 亥 11）。 -/
def wgZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 支序码。 -/
def wgZhiIdx (s : String) : Nat :=
  ((List.range 12).find? (fun i => wgZhi.getD i "" == s)).getD 99

/-- 后天八卦位值（bit0 初爻、bit1 中爻、bit2 上爻）。 -/
def wgGuaVal : List (String × Nat) :=
  [("坎",2),("艮",4),("震",1),("巽",6),("离",5),("坤",0),("兑",3),("乾",7)]

/-- 卦位值。 -/
def wgVal (g : String) : Nat :=
  ((wgGuaVal.filter (fun p => p.1 == g)).map (·.2)).headD 99

/-- 掩码→星名。 -/
def wgMaskStar : List (Nat × String) :=
  [(0,"伏位"),(1,"祸害"),(2,"绝命"),(3,"天医"),(4,"生气"),(5,"六煞"),(6,"五鬼"),(7,"延年")]

/-- 星名。 -/
def wgStarName (m : Nat) : String :=
  ((wgMaskStar.filter (fun p => p.1 == m)).map (·.2)).headD "?"

/-- 三合双山四局：局名、三支、三山、九星。 -/
def wgSanhe : List (String × List String × List String × String) :=
  [("水局", ["申","子","辰"], ["坤","壬","乙"], "文曲"),
   ("木局", ["亥","卯","未"], ["乾","甲","丁"], "贪狼"),
   ("火局", ["寅","午","戌"], ["艮","丙","辛"], "廉贞"),
   ("金局", ["巳","酉","丑"], ["巽","庚","癸"], "武曲")]

/-- 四局各三支三干，十二支与十二山（八干四维）各恰一属，无遗无重；星序文曲贪狼廉贞武曲。 -/
theorem wg_sanhe_four :
    wgSanhe.length = 4 ∧
    (wgSanhe.flatMap (·.2.1)).length = 12 ∧
    (wgSanhe.flatMap (·.2.1)).eraseDups.length = 12 ∧
    (wgSanhe.flatMap (·.2.1)).all (fun z => wgZhi.contains z) = true ∧
    (wgSanhe.flatMap (·.2.2.1)).length = 12 ∧
    (wgSanhe.flatMap (·.2.2.1)).eraseDups.length = 12 ∧
    wgSanhe.map (·.2.2.2) = ["文曲", "贪狼", "廉贞", "武曲"] := by
  decide

/-- 每局三支恰为三合（相邻支相隔四位，模 12）。 -/
theorem wg_sanhe_ge4 :
    wgSanhe.all (fun row =>
      (row.2.1.getD 1 "") == wgZhi.getD ((wgZhiIdx (row.2.1.getD 0 "") + 4) % 12) "" &&
      (row.2.1.getD 2 "") == wgZhi.getD ((wgZhiIdx (row.2.1.getD 0 "") + 8) % 12) "") = true := by
  decide

/-- 六冲：六对，对支相隔六位。 -/
def wgChong : List (String × String) :=
  [("子","午"),("丑","未"),("寅","申"),("卯","酉"),("辰","戌"),("巳","亥")]

theorem wg_chong :
    wgChong.length = 6 ∧
    wgChong.all (fun p =>
      wgZhiIdx p.2 == (wgZhiIdx p.1 + 6) % 12) = true ∧
    (wgChong.flatMap (fun p => [p.1, p.2])).eraseDups.length = 12 := by
  decide

/-- 六穿（六害）：子未、丑午、寅巳、卯辰、申亥、酉戌。 -/
def wgChuan : List (String × String) :=
  [("子","未"),("丑","午"),("寅","巳"),("卯","辰"),("申","亥"),("酉","戌")]

theorem wg_chuan :
    wgChuan.length = 6 ∧
    (wgChuan.flatMap (fun p => [p.1, p.2])).eraseDups.length = 12 ∧
    wgChuan.all (fun p => wgZhi.contains p.1 && wgZhi.contains p.2) = true := by
  decide

/-- 三刑：寅巳申（恃势）、丑戌未（无恩）、子卯（无礼）、辰午酉亥（自刑）。 -/
def wgXing : List (String × List String) :=
  [("恃势", ["寅","巳","申"]), ("无恩", ["丑","戌","未"]),
   ("无礼", ["子","卯"]), ("自刑", ["辰","午","酉","亥"])]

theorem wg_xing :
    wgXing.length = 4 ∧
    (wgXing.flatMap (·.2)).length = 12 ∧
    (wgXing.flatMap (·.2)).eraseDups.length = 12 ∧
    wgXing.map (·.1) = ["恃势", "无恩", "无礼", "自刑"] := by
  decide

/-- 八煞歌：坎龙坤兔震山猴，巽鸡离猪兑蛇头，艮虎乾马为八煞。 -/
def wgBaSha : List (String × String) :=
  [("坎","辰"),("坤","卯"),("震","申"),("巽","酉"),("离","亥"),("兑","巳"),("艮","寅"),("乾","午")]

theorem wg_basha :
    wgBaSha.length = 8 ∧
    (wgBaSha.map (·.1)).eraseDups.length = 8 ∧
    (wgBaSha.map (·.2)).eraseDups.length = 8 ∧
    wgBaSha.all (fun p => wgZhi.contains p.2) = true := by
  decide

/-- 八煞支与卦序：以坎为始按后天八卦位次（坎艮震巽离坤兑乾）列，煞支为辰寅申酉亥卯巳午。 -/
theorem wg_basha_order :
    ["坎","艮","震","巽","离","坤","兑","乾"].map (fun g =>
      ((wgBaSha.filter (fun p => p.1 == g)).map (·.2)).headD "?") =
      ["辰", "寅", "申", "酉", "亥", "卯", "巳", "午"] := by
  decide

/-- 四大黄泉：庚丁→坤、乙丙→巽、甲癸→艮、辛壬→乾。 -/
def wgHuangQuan : List (List String × String) :=
  [(["庚","丁"],"坤"), (["乙","丙"],"巽"), (["甲","癸"],"艮"), (["辛","壬"],"乾")]

theorem wg_huangquan :
    wgHuangQuan.length = 4 ∧
    (wgHuangQuan.flatMap (·.1)).length = 8 ∧
    (wgHuangQuan.flatMap (·.1)).eraseDups.length = 8 ∧
    (wgHuangQuan.flatMap (·.1)).all (fun g => g != "戊" && g != "己") = true ∧
    wgHuangQuan.map (·.2) = ["坤", "巽", "艮", "乾"] := by
  decide

/-- 十干长生：甲亥、乙午、丙寅、丁酉、戊申、己卯、庚巳、辛子、壬申、癸卯。 -/
def wgChangSheng : List (String × String) :=
  [("甲","亥"),("乙","午"),("丙","寅"),("丁","酉"),("戊","申"),
   ("己","卯"),("庚","巳"),("辛","子"),("壬","申"),("癸","卯")]

theorem wg_changsheng :
    wgChangSheng.length = 10 ∧
    (wgChangSheng.map (·.1)).eraseDups.length = 10 ∧
    wgChangSheng.map (·.2) = ["亥","午","寅","酉","申","卯","巳","子","申","卯"] := by
  decide

/-- 阳干四长生为四生支（寅申巳亥），阴干四长生为四仲支（子午卯酉）；戊附壬申、己附癸卯（土寄水）。 -/
theorem wg_changsheng_yinyang :
    ["甲","丙","庚","壬"].all (fun g =>
      ["寅","申","巳","亥"].contains
        (((wgChangSheng.filter (fun p => p.1 == g)).map (·.2)).headD "?")) = true ∧
    ["乙","丁","辛","癸"].all (fun g =>
      ["子","午","卯","酉"].contains
        (((wgChangSheng.filter (fun p => p.1 == g)).map (·.2)).headD "?")) = true ∧
    (((wgChangSheng.filter (fun p => p.1 == "戊")).map (·.2)).headD "?") = "申" ∧
    (((wgChangSheng.filter (fun p => p.1 == "己")).map (·.2)).headD "?") = "卯" := by
  decide

/-- 九进翻卦变爻序：初、中、上、中、初、中、上、中（位 1,2,4,2,1,2,4,2）。 -/
def wgBianYao : List Nat := [1, 2, 4, 2, 1, 2, 4, 2]

/-- 自 0 起逐爻异或所得掩码序列。 -/
def wgMaskSeq : List Nat :=
  wgBianYao.scanl (fun m b => m ^^^ b) 0

/-- 九进掩码序：0,1,3,7,5,4,6,2,0（九进复归伏位）。 -/
theorem wg_nine_masks :
    wgMaskSeq = [0, 1, 3, 7, 5, 4, 6, 2, 0] := by
  decide

/-- 坎宅九进星序：伏位、祸害、天医、延年、六煞、生气、五鬼、绝命、伏位。 -/
theorem wg_nine_stars :
    (wgMaskSeq.map wgStarName) =
      ["伏位","祸害","天医","延年","六煞","生气","五鬼","绝命","伏位"] := by
  decide

/-- 九进翻卦与八宅异或定星一致：末位掩码归 0（伏位），八步遍历八星各一次。 -/
theorem wg_nine_cover :
    wgMaskSeq.getLast? = some 0 ∧
    (wgMaskSeq.take 8).eraseDups.length = 8 ∧
    (wgMaskSeq.take 8).all (fun m => (wgMaskStar.map (·.1)).contains m) = true := by
  decide
