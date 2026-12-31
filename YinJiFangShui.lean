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

end YinJiFangShui
