/-!
# 阴基阳宅风水资料：二十四山放水两表

底本：《阴基、阳宅风水资料》材料之十三「阳宅的放水法度及推算方法」（p83）
与材料之十五「二十四山内明堂放水法度及推算方法」（p85–86）。

两表体例：
- 材料之十三「二十四山放水法」（祖传杨公放水法度）：每山列一至二组出方，
  出方以「干组」记（甲乙／丙丁／庚辛／壬癸，或单记乾），后缀九星名
  （巨门、禄存、文曲、廉贞、破军五名）。辛山条原文只作「辛山的两个廉贞水」，
  未列干组，记作书缺。
- 材料之十五「二十四山内明堂放水法度」：每山一单方，后缀九星名
  （辅水、文曲、破军、禄存、巨门五名）。
- 两表共用一条铁律（原文两见）：「此法放水也只能放天干水或四维水，
  不能放地支水，若误放地支水，必主败绝也。」

钉死命题：
1. 材料十五 24 山各一方，出方全属天干八干或四维（乾、坤、艮、巽），无一支辰；
   名目五种计数 辅水 10、禄存 6、破军 4、文曲 2、巨门 2。
2. 材料十三 24 山中 23 山有明文、辛山缺（书缺），共 31 组出方；
   各组出方亦全属天干或四维（辰山「乾」、午山「乾」为四维），无地支；
   名目五种计数 巨门 8、廉贞 7、文曲 6、禄存 5、破军 5。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace YinJiFangShui

/-- 二十四山次序（壬子癸丑艮寅甲卯乙辰巽巳丙午丁未坤申庚酉辛戌乾亥）。 -/
def yjShan : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 天干八干。 -/
def yjGan : List String := ["甲","乙","丙","丁","庚","辛","壬","癸"]

/-- 四维。 -/
def yjWei : List String := ["乾","坤","艮","巽"]

/-- 十二地支。 -/
def yjZhi : List String :=
  ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 放水名目（材料十三所用五种）。 -/
def yjMing13 : List String := ["巨门","禄存","文曲","廉贞","破军"]

/-- 放水名目（材料十五所用五种）。 -/
def yjMing15 : List String := ["辅水","禄存","破军","文曲","巨门"]

/-- 材料十五：二十四山内明堂放水出方（按 yjShan 次序）。 -/
def yj15Fang : List String :=
  ["巽","甲","乙","庚","辛","辛","坤","庚","乾","庚","庚","辛",
   "乾","壬","壬","壬","癸","癸","乙","艮","甲","巽","丙","丁"]

/-- 材料十五：出方名目（按 yjShan 次序）。 -/
def yj15Ming : List String :=
  ["禄存","巨门","巨门","辅水","辅水","辅水","辅水","文曲","禄存","破军",
   "破军","破军","辅水","禄存","禄存","辅水","辅水","辅水","辅水","文曲",
   "辅水","破军","禄存","禄存"]

/-- 材料十三：二十四山放水出方组（按 yjShan 次序；辛山缺，记空表）。 -/
def yj13Fang : List (List String) :=
  [["甲乙"],["甲乙"],["甲乙"],["丙丁"],["丙丁"],["甲乙","壬癸"],["壬癸"],
   ["庚辛"],["壬癸"],["乾"],["丙丁","庚辛"],["丙丁","庚辛"],["庚辛"],["乾"],
   ["庚辛"],["丙丁","庚辛"],["甲乙","壬癸"],["甲乙","壬癸"],["丙丁"],["丙丁"],
   [],["甲乙","壬癸"],["甲乙","壬癸"],["丙丁"]]

/-- 材料十三：各组出方名目（与 yj13Fang 对位；辛山缺，记空表）。 -/
def yj13Ming : List (List String) :=
  [["巨门"],["巨门"],["巨门"],["禄存"],["禄存"],["文曲","廉贞"],["巨门"],
   ["破军"],["巨门"],["禄存"],["巨门","文曲"],["巨门","文曲"],["廉贞"],["破军"],
   ["廉贞"],["文曲","巨门"],["禄存","破军"],["禄存","破军"],["廉贞"],["廉贞"],
   [],["廉贞","文曲"],["廉贞","文曲"],["破军"]]

/-- 字符串拆为单字表。 -/
def yjChars (s : String) : List String := s.toList.map (fun c => String.ofList [c])

/-- 一个出方字是否属天干或四维（即非地支）。 -/
def yjOk (s : String) : Bool :=
  yjChars s |>.all (fun c => yjGan.contains c || yjWei.contains c)

/-- 材料十五表 24 山齐备，出方 24 条。 -/
theorem yj15_len : yj15Fang.length = 24 ∧ yj15Ming.length = 24 ∧ yjShan.length = 24 := by decide

/-- 材料十五出方全属天干或四维，无地支（原文「只能放天干水或四维水」）。 -/
theorem yj15_no_zhi :
    yj15Fang.all yjOk = true ∧
    yj15Fang.all (fun s => yjChars s |>.all (fun c => !yjZhi.contains c)) = true := by decide

/-- 材料十五出方分布：甲 2、乙 2、丙 1、丁 1、庚 4、辛 3、壬 3、癸 2、
乾 2、坤 1、艮 1、巽 2（合 24）。 -/
theorem yj15_dist :
    (yjGan ++ yjWei).map (fun c => yj15Fang.count c) =
    [2,2,1,1,4,3,3,2,2,1,1,2] ∧
    ((yjGan ++ yjWei).map (fun c => yj15Fang.count c)).sum = 24 := by decide

/-- 材料十五名目五种计数：辅水 10、禄存 6、破军 4、文曲 2、巨门 2。 -/
theorem yj15_ming_count :
    yjMing15.map (fun m => yj15Ming.count m) = [10,6,4,2,2] ∧
    yj15Ming.all (fun m => yjMing15.contains m) = true := by decide

/-- 材料十三：24 山对位，辛山（序 20）书缺，其余 23 山有明文，共 31 组出方。 -/
theorem yj13_len :
    yj13Fang.length = 24 ∧ yj13Ming.length = 24 ∧
    (List.range 24).map (fun i => (yj13Fang.getD i []).length) =
      [1,1,1,1,1,2,1,1,1,1,2,2,1,1,1,2,2,2,1,1,0,2,2,1] ∧
    ((List.range 24).map (fun i => (yj13Fang.getD i []).length)).sum = 31 ∧
    (yj13Fang.getD 20 []).length = 0 ∧
    (List.range 24).all (fun i => i == 20 || (yj13Fang.getD i []).length >= 1) = true := by decide

/-- 材料十三：各组出方长度与名目长度对位，且名目皆属五种。 -/
theorem yj13_pairs :
    (List.range 24).all (fun i =>
      (yj13Fang.getD i []).length == (yj13Ming.getD i []).length) = true ∧
    yj13Ming.flatten.all (fun m => yjMing13.contains m) = true := by decide

/-- 材料十三出方全属天干或四维（辰山「乾」、午山「乾」为四维），无地支。 -/
theorem yj13_no_zhi :
    yj13Fang.flatten.all yjOk = true ∧
    yj13Fang.flatten.all (fun s => yjChars s |>.all (fun c => !yjZhi.contains c)) = true := by decide

/-- 材料十三名目计数：巨门 8、廉贞 7、文曲 6、禄存 5、破军 5（合 31）。 -/
theorem yj13_ming_count :
    yjMing13.map (fun m => yj13Ming.flatten.count m) = [8,5,6,7,5] ∧
    yj13Ming.flatten.length = 31 := by decide

/-- 材料十三干组只出现五种：甲乙、丙丁、庚辛、壬癸、乾（单干四维）。 -/
theorem yj13_groups :
    yj13Fang.flatten.eraseDups.length = 5 ∧
    ["甲乙","丙丁","庚辛","壬癸","乾"].all (fun g => yj13Fang.flatten.contains g) = true ∧
    yj13Fang.flatten.all (fun g => ["甲乙","丙丁","庚辛","壬癸","乾"].contains g) = true := by decide

/-- 两表共用铁律：出方皆非地支（天干或四维），辛山书缺一处。 -/
theorem yj_common_rule :
    yj15Fang.all yjOk = true ∧ yj13Fang.flatten.all yjOk = true ∧
    yjZhi.length = 12 ∧ yjGan.length = 8 ∧ yjWei.length = 4 := by decide


/-! ## 两处「八山组×二十四方」九星推算表（p84、p86 读图补入）

p84 表（材料十三之推算表）与 p86 表（材料十五之推算表）皆为 8 山组 × 8 方组 ＝ 64 格，
格内书九星名。本轮读图逐格读出，并证：
1. p84 表 64 格全合八宅游年九星（生贪、天巨、祸禄、六文、五廉、延武、绝破、伏辅）；
2. 材料十三 31 组放水，逐组之名目与 p84 表所坐之格全同（31/31）；
3. 材料十五 24 条放水，逐条之名目与 p86 表所坐之格全同（24/24）；
4. 两表非同源：64 格中同字者仅 8 格（辅弼同看亦只 13 格）；
   p86 表每行用「弼」代「辅」而缺一星（八行各缺一星，互不相同）。
-/

/-- 八山组（一卦三山）与八卦对位。 -/
def yjShanZu : List String := ["壬子癸","丑艮寅","甲卯乙","辰巽巳","丙午丁","未坤申","庚酉辛","戌乾亥"]

/-- 八方组之八卦（与 yjShanZu 同序）。 -/
def yjGong8 : List String := ["坎","艮","震","巽","离","坤","兑","乾"]

/-- 九星八字（八宅八星）。 -/
def yjBaXing : List String := ["贪","巨","禄","文","廉","武","破","辅"]

/-- 单山归八山组。 -/
def yjZuOf (s : String) : String :=
  ((yjShanZu.filter (fun z => (yjChars z).contains s)).headD "")

/-- 出方干组或单字归方组之卦（甲乙→震、丙丁→离、庚辛→兑、壬癸→坎、四维自当）。 -/
def yjGuaOfFang (f : String) : String :=
  let c := (yjChars f).headD ""
  if ["甲","乙"].contains c then "震"
  else if ["丙","丁"].contains c then "离"
  else if ["庚","辛"].contains c then "兑"
  else if ["壬","癸"].contains c then "坎"
  else if ["乾","坤","艮","巽"].contains c then c
  else ""

/-- 一表之行（按山组）。 -/
def yjRow (tab : List (String × List String)) (z : String) : List String :=
  ((tab.filter (fun t => t.1 == z)).map (·.2)).headD []

/-- 表之格：山→组，方→卦，取格中星名。 -/
def yjStarOf (tab : List (String × List String)) (shan fang : String) : String :=
  let row := yjRow tab (yjZuOf shan)
  let i := (yjGong8.findIdx? (fun x => x == yjGuaOfFang fang)).getD 99
  row.getD i ""

/-- 名目归星名（去「水」「军」「存」「门」「贞」等缀字）。 -/
def yjMingStar (m : String) : String :=
  if m == "辅水" then "辅"
  else if m == "文曲" then "文"
  else if m == "破军" then "破"
  else if m == "禄存" then "禄"
  else if m == "巨门" then "巨"
  else if m == "廉贞" then "廉"
  else ""

/-- p84 表（材料十三推算表）读图所录：行序 戌乾亥、未坤申、丑艮寅、庚酉辛、甲卯乙、辰巽巳、壬子癸、丙午丁；
    列序 坎艮震巽离坤兑乾。 -/
def yjTab13 : List (String × List String) :=
  [("戌乾亥",["文","巨","廉","禄","破","武","贪","辅"]),
   ("未坤申",["破","贪","禄","廉","文","辅","巨","武"]),
   ("丑艮寅",["廉","辅","文","破","禄","贪","武","巨"]),
   ("庚酉辛",["禄","武","破","文","廉","巨","辅","贪"]),
   ("甲卯乙",["巨","文","辅","武","贪","禄","破","廉"]),
   ("辰巽巳",["贪","破","武","辅","巨","廉","文","禄"]),
   ("壬子癸",["辅","廉","巨","贪","武","破","禄","文"]),
   ("丙午丁",["武","禄","贪","巨","辅","文","廉","破"])]

/-- p86 表（材料十五推算表）读图所录：行序同上，列序 坎艮震巽离坤兑乾。 -/
def yjTab15 : List (String × List String) :=
  [("戌乾亥",["文","巨","武","破","禄","廉","贪","弼"]),
   ("未坤申",["辅","武","贪","巨","破","弼","廉","文"]),
   ("庚酉辛",["武","文","辅","弼","廉","破","禄","巨"]),
   ("丙午丁",["禄","贪","廉","武","巨","文","弼","辅"]),
   ("辰巽巳",["贪","辅","禄","文","弼","巨","破","武"]),
   ("甲卯乙",["破","廉","弼","贪","武","辅","文","禄"]),
   ("丑艮寅",["巨","弼","文","廉","贪","禄","辅","破"]),
   ("壬子癸",["弼","破","巨","禄","辅","贪","武","廉"])]

/-- 八卦三爻（初、中、上）。 -/
def yjYao : List (String × List Nat) :=
  [("乾",[1,1,1]),("兑",[1,1,0]),("离",[1,0,1]),("震",[1,0,0]),
   ("巽",[0,1,1]),("坎",[0,1,0]),("艮",[0,0,1]),("坤",[0,0,0])]

/-- 卦之三爻。 -/
def yjYaoOf (g : String) : List Nat :=
  ((yjYao.filter (fun t => t.1 == g)).map (·.2)).headD []

/-- 八宅游年九星：按变爻之数定星（生＝上变贪、祸＝下变禄、绝＝中变破、
    天＝下中变巨、五＝中上变廉、六＝上下变文、延＝三变武、伏＝本卦辅）。 -/
def yjBzStar (g x : String) : String :=
  let a := yjYaoOf g
  let b := yjYaoOf x
  let d := (List.range 3).filter (fun i => a.getD i 0 != b.getD i 0)
  match d with
  | [] => "辅"
  | [2] => "贪"
  | [1] => "破"
  | [0] => "禄"
  | [0,1] => "巨"
  | [1,2] => "廉"
  | [0,2] => "文"
  | _ => "武"

/-- 两表各 8 行 8 格，行名即八山组，每行 8 字互异。 -/
theorem yj_tab_shape :
    yjTab13.length == 8 ∧ yjTab15.length == 8 ∧
    (yjTab13.map (·.1)).eraseDups.length == 8 ∧
    (yjTab15.map (·.1)).eraseDups.length == 8 ∧
    (yjShanZu.all (fun z => (yjRow yjTab13 z).length == 8)) = true ∧
    (yjShanZu.all (fun z => (yjRow yjTab15 z).length == 8)) = true ∧
    (yjShanZu.all (fun z => (yjRow yjTab13 z).eraseDups.length == 8)) = true ∧
    (yjShanZu.all (fun z => (yjRow yjTab15 z).eraseDups.length == 8)) = true := by decide

/-- 山组归卦。 -/
def yjGuaOfZu (z : String) : String :=
  (yjGong8.getD ((yjShanZu.findIdx? (fun x => x == z)).getD 99) "")

/-- 表之格（按山组、方组之卦直取）。 -/
def yjCell (tab : List (String × List String)) (z g : String) : String :=
  (yjRow tab z).getD ((yjGong8.findIdx? (fun x => x == g)).getD 99) ""

/-- p84 表 64 格全合八宅游年九星。 -/
theorem yj_tab13_bazhai :
    (yjShanZu.all (fun z => yjGong8.all (fun g =>
      yjCell yjTab13 z g == yjBzStar (yjGuaOfZu z) g)) = true) := by decide

/-- p84 表每行恰为八星各一（贪巨禄文廉武破辅）。 -/
theorem yj_tab13_all8 :
    (yjShanZu.all (fun z => (yjRow yjTab13 z).all (fun s => yjBaXing.contains s)) = true) ∧
    (yjShanZu.all (fun z => yjBaXing.all (fun s => (yjRow yjTab13 z).contains s)) = true) := by decide

/-- 材料十三 31 组放水，逐组名目与 p84 表所坐之格全同（31/31）。 -/
theorem yj13_he_tab :
    (List.range 24).all (fun i =>
      let s := yjShan.getD i ""
      let fs := yj13Fang.getD i []
      let ms := yj13Ming.getD i []
      (List.range fs.length).all (fun j =>
        yjStarOf yjTab13 s (fs.getD j "") == yjMingStar (ms.getD j ""))) = true := by decide

/-- 材料十五 24 条放水，逐条名目与 p86 表所坐之格全同（24/24）。 -/
theorem yj15_he_tab :
    (List.range 24).all (fun i =>
      yjStarOf yjTab15 (yjShan.getD i "") (yj15Fang.getD i "")
        == yjMingStar (yj15Ming.getD i "")) = true := by decide

/-- 两表非同源：64 格中同字者仅 8 格；若把「辅」「弼」看作一星，同者亦只 13 格。 -/
theorem yj_two_tabs_diff :
    ((yjShanZu.map (fun z => (yjRow yjTab13 z).zip (yjRow yjTab15 z))).flatten
      |>.filter (fun p => p.1 == p.2)).length == 8 ∧
    ((yjShanZu.map (fun z => (yjRow yjTab13 z).zip (yjRow yjTab15 z))).flatten
      |>.filter (fun p => p.1 == p.2
        || (p.1 == "辅" && p.2 == "弼") || (p.1 == "弼" && p.2 == "辅"))).length == 13 := by decide

/-- p86 表用「弼」代「辅」：每行恰一「弼」、无「辅」之外的重字，八行各缺八星之一且互不相同
    （依 yjShanZu 序：壬子癸缺文、丑艮寅缺武、甲卯乙缺巨、辰巽巳缺廉、丙午丁缺破、
     未坤申缺禄、庚酉辛缺贪、戌乾亥缺辅）。另：弼 在六行恰落本宫（坎艮震坤兑乾），
    在辰巽巳、丙午丁、庚酉辛三行则落于离、兑、巽（三行成兑→巽→离一循环），书影如此。 -/
theorem yj_tab15_bi :
    (yjShanZu.all (fun z => (yjRow yjTab15 z).count "弼" == 1)) = true ∧
    ((yjShanZu.map (fun z => (yjRow yjTab15 z).count "弼")).sum == 8) ∧
    (yjShanZu.map (fun z => (yjBaXing.filter (fun s => !((yjRow yjTab15 z).contains s))).length)) = [1,1,1,1,1,1,1,1] ∧
    (yjShanZu.map (fun z => (yjBaXing.filter (fun s => !((yjRow yjTab15 z).contains s))))) =
      [["文"],["武"],["巨"],["廉"],["破"],["禄"],["贪"],["辅"]] := by decide

end YinJiFangShui
