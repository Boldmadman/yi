import YiYuanAiXing

/-!
# 杨公风水（阴阳宅风水教程）· 三合九星／四墓九星／洪范五行／净阴净阳／五鬼运财（底本 b7_03）

底本：赣州杨公风水中心 明星堂 陈荣昌《阴阳宅风水教材》（三元、三合、四局、九星、大玄空化气星）。

钉死命题：

1. **洪范五行二十四山**（p27）：坎（壬火子水癸土）、艮（丑土艮木寅水）、震（甲水卯木乙火）、
   巽（辰水巽水巳木）、离（丙火午火丁金）、坤（未土坤土申水）、兑（庚土酉金辛水）、
   乾（戌水乾金亥金）。计数 水 8、土 5、火 4、金 4、木 3（水＋土＝13、火 4、金 4、木 3），
   与底本 p27 自计「水（土）局十三山、火局四山、金局四山、木局三山」全合（`yg_hongfan_count`）。
   此表与通行《洪范五行歌》「甲寅辰巽大江水，戌坎辛申水一同；艮震巳山原属木，离壬丙乙火为宗；
   乾亥兑丁金生处，丑癸坤庚未土中」**全同**，底本只以子午卯酉代坎离震兑（`yg_hongfan_std`）。

2. **双山五行**（p89）：壬子、癸丑、艮寅、甲卯、乙辰、巽巳、丙午、丁未、坤申、庚酉、辛戌、乾亥
   十二对，每对在二十四山环上相邻，恰好覆满 24 山（`yg_shuangshan`）。

3. **四墓九星**（p27）：序「贪狼、文曲、武曲、弼星、巨门、左辅、廉贞、破军、禄存」顺行，
   水局起未、火局起丑、金局起辰、木局起戌；各局山序＝自起处顺行 24 山，星序为固定分段
   `贪4 文4 武3 弼1 巨1 辅1 廉4 破2 禄4`（`yg_simu_cover`、`yg_simu_count`）。
   起处恰为三合长生双山之前一山：水局生申（坤申）→起未；火局生寅（艮寅）→起丑；
   金局生巳（巽巳）→起辰；木局生亥（乾亥）→起戌（`yg_simu_qichu`、`yg_simu_shuangsahn`）。

4. **三合九星（二匝贪狼）**（p15–p16）：八星贪巨禄文廉武破辅于二十四山顺行三匝（8×3＝24）。
   诀「乾甲离壬寅戌山，坤壬乙上起贪狼；坤乙坎癸申辰山，艮丙辛上起贪狼；
   巽辛兑丁巳丑山，乾甲丁上起贪狼；〔艮丙震庚亥未山，巽庚癸上起贪狼〕」——
   末句底本 p15 诀文阙，由 p15 末「震纳庚，乙庚化金，金局生于巽巳……所以在巽庚癸上起贪狼」补定（疑 222）。
   四组山各六山、互不重覆覆满 24 山（`yg_sanhe_fen`）；每组三个起贪狼位次相隔八山
   （`yg_sanhe_qitan`），故三匝之星全同：每一星于每局恰见三度（`yg_sanhe_star`）。
   三个起贪狼位次恰是本周生、旺、墓三双山的前一字（`yg_sanhe_shengwang`）。

5. **净阴净阳（纳甲）**（p9–p12）：乾纳甲、坤纳乙、艮纳丙、巽纳辛、离纳壬寅戌、坎纳癸申辰、
   震纳庚亥未、兑纳丁巳丑（四正卦自领子午卯酉），八组 2/2/2/2/4/4/4/4 共 24 山（`yg_najia`）。
   排山卦阳组＝离乾坤坎（12 山）、阴组＝巽艮兑震（12 山）（`yg_najia_yinyang`）。
   三合九星四组山恰为「两卦纳甲六山」，且前两组全阳、后两组全阴（`yg_sanhe_jingyin`）。

6. **文昌位（以年干）**（p69）：甲巳、乙午、丙申、丁酉、戊申、己酉、庚亥、辛子、壬寅、癸卯。
   与「食神之禄」八干相合（甲丙巳、乙丁午、戊庚申、己辛酉、庚壬亥、辛癸子、壬甲寅、癸乙卯），
   唯丙、丁二干不合：丙食神戊禄在巳而底本作申、丁食神己禄在午而底本作酉；
   丙丁之文昌恰为「偏财之禄」（丙偏财庚禄申、丁偏财辛禄酉）（`yg_wenchang_8`，疑 221）。
   此与库中 `BaZhai.bzWenChang`（依座向定文昌，八宅法）非同一法，两说并存。

7. **五鬼运财八局**（p89 第三十一章）：龙→向→水 八组：
   乾甲龙立巽辛向得庚亥卯未水；庚亥卯未龙立坤乙向得乾甲水；坤乙龙立庚亥卯未向得巽辛水；
   艮丙龙立壬寅午戌向得癸申子辰水；巽辛龙立乾甲向得坤乙水；壬寅午戌龙立艮丙向得丁巳酉丑水；
   癸申子辰龙立丁巳酉丑向得艮丙水；丁巳酉丑龙立癸申子辰向得壬寅午戌水。
   复算：以龙之纳甲卦起**地母翻卦**（即 `YiYuanAiXing.yaxFan`），向恰得廉贞（五鬼，数 5）、
   水恰得巨门（数 2），八局全合（`yg_wugui`）。底本「以对宫起贪狼」者，即此翻卦之易言。

8. **九星水法（翻卦变体）**（p89 第三十二章）：变爻序「中、下、中、上、中、下、中」，
   星序「武曲、破军、廉贞、贪狼、巨门、禄存、文曲」，本卦为辅。底本举例丙山壬向、壬纳于离，
   自离起翻：离→乾武、巽破、艮廉、坤贪、坎巨、兑禄、震文（`yg_jiushui_li`）；
   八卦皆成一卦一星之双射（`yg_jiushui_bijection`）。此与地母翻卦（贪巨禄文廉武破辅，
   变爻序上中下中上中下中）非同法，离卦之贪一在震、一在坤（`yg_jiushui_diff_dimu`，疑 223）。

底本 p28 作者自评：九星卦例（含三合九星、四墓九星、辅星卦）「不宜于地理术」，
「从历代古建筑看来，未曾发现采用的」——本模块只钉死其排布与复算，不涉吉凶。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace YangGongFengShui

open YiYuanAiXing

/-- 二十四山（自壬起顺行：壬子癸丑艮寅甲卯乙辰巽巳丙午丁未坤申庚酉辛戌乾亥）。 -/
def ygShan : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳","丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 二十四山位次（0..23），不在表内者给 99。 -/
def ygIdx (s : String) : Nat :=
  ((List.range 24).filter (fun i => ygShan.getD i "" == s)).headD 99

/-- 查表取值。 -/
def ygMap (t : List (String × String)) (k : String) : String :=
  ((t.filter (fun p => p.1 == k)).map (·.2)).headD ""

/-! ## 一、洪范五行二十四山 -/

/-- 洪范五行二十四山（p27）。 -/
def ygHongFan : List (String × String) :=
  [("壬","火"),("子","水"),("癸","土"),
   ("丑","土"),("艮","木"),("寅","水"),
   ("甲","水"),("卯","木"),("乙","火"),
   ("辰","水"),("巽","水"),("巳","木"),
   ("丙","火"),("午","火"),("丁","金"),
   ("未","土"),("坤","土"),("申","水"),
   ("庚","土"),("酉","金"),("辛","水"),
   ("戌","水"),("乾","金"),("亥","金")]

/-- 通行《洪范五行歌》五局（以子午卯酉代坎离震兑）。 -/
def ygStdHongFan : List (String × List String) :=
  [("水", ["甲","寅","辰","巽","戌","子","辛","申"]),
   ("木", ["艮","卯","巳"]),
   ("火", ["午","壬","丙","乙"]),
   ("金", ["乾","亥","酉","丁"]),
   ("土", ["丑","癸","坤","庚","未"])]

/-- 洪范五行：二十四山全表，水 8、土 5、火 4、金 4、木 3（水＋土＝13）。 -/
theorem yg_hongfan_count :
    ygHongFan.length == 24 ∧
    (ygHongFan.map (·.1)).eraseDups.length == 24 ∧
    (ygHongFan.map (·.1)) == ygShan ∧
    (ygHongFan.filter (fun t => t.2 == "水")).length == 8 ∧
    (ygHongFan.filter (fun t => t.2 == "土")).length == 5 ∧
    (ygHongFan.filter (fun t => t.2 == "火")).length == 4 ∧
    (ygHongFan.filter (fun t => t.2 == "金")).length == 4 ∧
    (ygHongFan.filter (fun t => t.2 == "木")).length == 3 := by decide

/-- 洪范五行与通行《洪范五行歌》全同（仅子午卯酉代坎离震兑）。 -/
theorem yg_hongfan_std :
    (ygShan.all (fun s => ygStdHongFan.any (fun p => p.2.contains s && p.1 == ygMap ygHongFan s))) = true ∧
    ((ygStdHongFan.map (·.2)).flatten).length == 24 ∧
    ((ygStdHongFan.map (·.2)).flatten).eraseDups.length == 24 := by decide

/-! ## 二、双山五行 -/

/-- 双山五行十二对（p89）。 -/
def ygShuangShan : List (String × String) :=
  [("壬","子"),("癸","丑"),("艮","寅"),("甲","卯"),("乙","辰"),("巽","巳"),
   ("丙","午"),("丁","未"),("坤","申"),("庚","酉"),("辛","戌"),("乾","亥")]

/-- 双山十二对皆在二十四山环上相邻，十二对恰覆 24 山。 -/
theorem yg_shuangshan :
    ygShuangShan.length == 12 ∧
    (ygShuangShan.all (fun p => ygIdx p.1 + 1 == ygIdx p.2)) = true ∧
    ((ygShuangShan.map (fun p => [p.1, p.2])).flatten).length == 24 ∧
    ((ygShuangShan.map (fun p => [p.1, p.2])).flatten).eraseDups.length == 24 := by decide

/-! ## 三、四墓九星 -/

/-- 四墓九星之星序分段（自起处顺行二十四山）：贪 4、文 4、武 3、弼 1、巨 1、辅 1、廉 4、破 2、禄 4。 -/
def ygSiMuPat : List String :=
  ["贪狼","贪狼","贪狼","贪狼",
   "文曲","文曲","文曲","文曲",
   "武曲","武曲","武曲",
   "弼星",
   "巨门",
   "左辅",
   "廉贞","廉贞","廉贞","廉贞",
   "破军","破军",
   "禄存","禄存","禄存","禄存"]

/-- 自某山起顺行二十四山，依四墓九星分段配星。 -/
def ygSiMuOf (shift : Nat) : List (String × String) :=
  (List.range 24).map (fun i => (ygShan.getD ((i + shift) % 24) "", ygSiMuPat.getD i ""))

/-- 四墓九星四局：水局起未（15）、火局起丑（3）、金局起辰（9）、木局起戌（21）。 -/
def ygSiMu (ju : String) : List (String × String) :=
  match ju with
  | "水" => ygSiMuOf 15
  | "火" => ygSiMuOf 3
  | "金" => ygSiMuOf 9
  | "木" => ygSiMuOf 21
  | _   => []

/-- 四局各覆 24 山，无重无漏。 -/
theorem yg_simu_cover :
    (["水","火","金","木"].all (fun ju =>
      let l := ygSiMu ju
      l.length == 24 && (l.map (·.1)).eraseDups.length == 24 &&
      (l.all (fun t => ygShan.contains t.1)) = true)) = true := by decide

/-- 四局起处与首星：水未、火丑、金辰、木戌，首星皆贪狼。 -/
theorem yg_simu_qichu :
    (ygSiMu "水").headD ("","") == ("未","贪狼") ∧
    (ygSiMu "火").headD ("","") == ("丑","贪狼") ∧
    (ygSiMu "金").headD ("","") == ("辰","贪狼") ∧
    (ygSiMu "木").headD ("","") == ("戌","贪狼") := by decide

/-- 起处为三合长生双山之前一山（水局生申在坤申→起未；火局生寅在艮寅→起丑；
    金局生巳在巽巳→起辰；木局生亥在乾亥→起戌）。 -/
theorem yg_simu_shuangsahn :
    ygIdx "未" + 1 == ygIdx "坤" ∧
    ygIdx "丑" + 1 == ygIdx "艮" ∧
    ygIdx "辰" + 1 == ygIdx "巽" ∧
    ygIdx "戌" + 1 == ygIdx "乾" := by decide

/-- 四局星数：贪 4、文 4、武 3、弼 1、巨 1、辅 1、廉 4、破 2、禄 4（每局合计 24）。 -/
theorem yg_simu_count :
    (["水","火","金","木"].all (fun ju =>
      let l := ygSiMu ju
      (l.filter (fun t => t.2 == "贪狼")).length == 4 &&
      (l.filter (fun t => t.2 == "文曲")).length == 4 &&
      (l.filter (fun t => t.2 == "武曲")).length == 3 &&
      (l.filter (fun t => t.2 == "弼星")).length == 1 &&
      (l.filter (fun t => t.2 == "巨门")).length == 1 &&
      (l.filter (fun t => t.2 == "左辅")).length == 1 &&
      (l.filter (fun t => t.2 == "廉贞")).length == 4 &&
      (l.filter (fun t => t.2 == "破军")).length == 2 &&
      (l.filter (fun t => t.2 == "禄存")).length == 4)) = true := by decide

/-- 水局九星逐山（底本 p27 诀文所举）：未坤申庚贪、酉辛戌乾文、亥壬子武、癸弼、丑巨、艮辅、
    寅甲卯乙廉、辰巽破、巳丙午丁禄。 -/
theorem yg_simu_shui :
    ((ygSiMu "水").filter (fun t => t.2 == "贪狼")).map (·.1) == ["未","坤","申","庚"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "文曲")).map (·.1) == ["酉","辛","戌","乾"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "武曲")).map (·.1) == ["亥","壬","子"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "弼星")).map (·.1) == ["癸"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "巨门")).map (·.1) == ["丑"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "左辅")).map (·.1) == ["艮"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "廉贞")).map (·.1) == ["寅","甲","卯","乙"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "破军")).map (·.1) == ["辰","巽"] ∧
    ((ygSiMu "水").filter (fun t => t.2 == "禄存")).map (·.1) == ["巳","丙","午","丁"] := by decide

/-! ## 四、三合九星（二匝贪狼） -/

/-- 三合九星四组：局名 → 坐山六山 → 起贪狼三山。 -/
def ygSanHe : List (String × List String × List String) :=
  [("水局", ["乾","甲","午","壬","寅","戌"], ["坤","壬","乙"]),
   ("火局", ["坤","乙","子","癸","申","辰"], ["艮","丙","辛"]),
   ("木局", ["巽","辛","酉","丁","巳","丑"], ["乾","甲","丁"]),
   ("金局", ["艮","丙","卯","庚","亥","未"], ["巽","庚","癸"])]

/-- 四局生、旺、墓三双山（三合）。 -/
def ygShengWangMu : List (String × List String) :=
  [("水局", ["坤申","壬子","乙辰"]),
   ("火局", ["艮寅","丙午","辛戌"]),
   ("木局", ["乾亥","甲卯","丁未"]),
   ("金局", ["巽巳","庚酉","癸丑"])]

/-- 三合九星八星序（顺行）：贪狼、巨门、禄存、文曲、廉贞、武曲、破军、左辅。 -/
def ygBaXing : List String := ["贪狼","巨门","禄存","文曲","廉贞","武曲","破军","左辅"]

/-- 某局之下，某山所值之星：自该局起贪狼位起顺行八星三匝（8×3＝24）。 -/
def ygSanHeStar (ju s : String) : String :=
  let c := (ygSanHe.filter (fun t => t.1 == ju)).map (·.2.2) |>.headD []
  let i := ygIdx s
  let k := ((i + 24) - ygIdx (c.getD 0 "")) % 8
  ygBaXing.getD k ""

/-- 四组坐山各六山，互不重覆，覆满二十四山。 -/
theorem yg_sanhe_fen :
    ygSanHe.length == 4 ∧
    (ygSanHe.all (fun t => t.2.1.length == 6 && t.2.2.length == 3)) = true ∧
    ((ygSanHe.map (fun t => t.2.1)).flatten).length == 24 ∧
    ((ygSanHe.map (fun t => t.2.1)).flatten).eraseDups.length == 24 ∧
    ((ygSanHe.map (fun t => t.2.1)).flatten.all (fun s => ygShan.contains s)) = true := by decide

/-- 每组三个起贪狼位次相隔八山（故三匝之星全同）。 -/
theorem yg_sanhe_qitan :
    (ygSanHe.all (fun t =>
      let c := t.2.2
      (ygIdx (c.getD 0 "") + 8) % 24 == ygIdx (c.getD 1 "") &&
      (ygIdx (c.getD 1 "") + 8) % 24 == ygIdx (c.getD 2 ""))) = true := by decide

/-- 起贪狼三位恰是本周生、旺、墓三双山之前一字；三双山皆在双山表内。 -/
theorem yg_sanhe_shengwang :
    (ygSanHe.all (fun t =>
      let w := ((ygShengWangMu.filter (fun p => p.1 == t.1)).map (·.2)).headD []
      w.length == 3 &&
      (w.map (fun x => (x.toList.headD ' ').toNat)) == (t.2.2.map (fun x => (x.toList.headD ' ').toNat)) &&
      (w.all (fun x => ygShuangShan.any (fun q => q.1 ++ q.2 == x))) = true)) = true := by decide

/-- 三合九星每局每星恰三度（24＝8×3）。 -/
theorem yg_sanhe_star :
    (ygSanHe.all (fun t => ygBaXing.all (fun st =>
      (ygShan.filter (fun s => ygSanHeStar t.1 s == st)).length == 3))) = true ∧
    (ygSanHe.all (fun t => t.2.2.all (fun x => ygSanHeStar t.1 x == "贪狼"))) = true := by decide

/-! ## 五、净阴净阳（纳甲） -/

/-- 纳甲：二十四山归八经卦（四正卦自领子午卯酉）。 -/
def ygNaJia : List (String × String) :=
  [("乾","乾"),("甲","乾"),("坤","坤"),("乙","坤"),("艮","艮"),("丙","艮"),("巽","巽"),("辛","巽"),
   ("午","离"),("壬","离"),("寅","离"),("戌","离"),
   ("子","坎"),("癸","坎"),("申","坎"),("辰","坎"),
   ("卯","震"),("庚","震"),("亥","震"),("未","震"),
   ("酉","兑"),("丁","兑"),("巳","兑"),("丑","兑")]

/-- 排山卦阳组＝离乾坤坎，阴组＝巽艮兑震。 -/
def ygYangGua : List String := ["乾","坤","离","坎"]

/-- 纳甲二十四山全表；八组 2/2/2/2/4/4/4/4；阳组 12 山、阴组 12 山。 -/
theorem yg_najia :
    ygNaJia.length == 24 ∧
    (ygNaJia.map (·.1)).eraseDups.length == 24 ∧
    (ygNaJia.all (fun t => ygShan.contains t.1)) = true ∧
    (["乾","坤","艮","巽"].all (fun g => (ygNaJia.filter (fun t => t.2 == g)).length == 2)) = true ∧
    (["离","坎","震","兑"].all (fun g => (ygNaJia.filter (fun t => t.2 == g)).length == 4)) = true ∧
    (ygNaJia.filter (fun t => ygYangGua.contains t.2)).length == 12 ∧
    (ygNaJia.filter (fun t => !ygYangGua.contains t.2)).length == 12 := by decide

/-- 三合九星四组坐山＝两经卦纳甲之六山，且水、火二局全阳，木、金二局全阴。 -/
theorem yg_sanhe_jingyin :
    ((ygSanHe.take 2).all (fun t => t.2.1.all (fun s => ygYangGua.contains (ygMap ygNaJia s)))) = true ∧
    ((ygSanHe.drop 2).all (fun t => t.2.1.all (fun s => !ygYangGua.contains (ygMap ygNaJia s)))) = true ∧
    (ygSanHe.all (fun t => t.2.1.all (fun s => ygNaJia.any (fun p => p.1 == s)))) = true := by decide

/-! ## 六、文昌位（以年干） -/

/-- 文昌位（以生年干，p69）：甲巳、乙午、丙申、丁酉、戊申、己酉、庚亥、辛子、壬寅、癸卯。 -/
def ygWenChang : List (String × String) :=
  [("甲","巳"),("乙","午"),("丙","申"),("丁","酉"),("戊","申"),
   ("己","酉"),("庚","亥"),("辛","子"),("壬","寅"),("癸","卯")]

/-- 十干食神（我生者同性）。 -/
def ygShiShen : List (String × String) :=
  [("甲","丙"),("乙","丁"),("丙","戊"),("丁","己"),("戊","庚"),
   ("己","辛"),("庚","壬"),("辛","癸"),("壬","甲"),("癸","乙")]

/-- 十干偏财（我克者同性）。 -/
def ygPianCai : List (String × String) :=
  [("甲","戊"),("乙","己"),("丙","庚"),("丁","辛"),("戊","壬"),
   ("己","癸"),("庚","甲"),("辛","乙"),("壬","丙"),("癸","丁")]

/-- 十干禄。 -/
def ygLu : List (String × String) :=
  [("甲","寅"),("乙","卯"),("丙","巳"),("丁","午"),("戊","巳"),
   ("己","午"),("庚","申"),("辛","酉"),("壬","亥"),("癸","子")]

/-- 文昌位十干：八干合「食神之禄」，唯丙、丁不合，而丙丁恰合「偏财之禄」。 -/
theorem yg_wenchang_8 :
    ygWenChang.length == 10 ∧
    (ygWenChang.filter (fun p => ygMap ygLu (ygMap ygShiShen p.1) == p.2)).length == 8 ∧
    (ygWenChang.filter (fun p => ygMap ygLu (ygMap ygShiShen p.1) != p.2)).map (·.1) == ["丙","丁"] ∧
    (ygWenChang.filter (fun p => ygMap ygLu (ygMap ygPianCai p.1) == p.2)).map (·.1) == ["甲","乙","丙","丁"] := by decide

/-! ## 七、五鬼运财八局（地母翻卦复算） -/

/-- 五鬼运财八局（p89 第三十一章）：龙、向、水（皆以经卦记，纳甲同前）。 -/
def ygWuGui : List (String × String × String) :=
  [("乾","巽","震"),("震","坤","乾"),("坤","震","巽"),("艮","离","坎"),
   ("巽","乾","坤"),("离","艮","兑"),("坎","兑","艮"),("兑","坎","离")]

/-- 五鬼运财八局：以龙卦起地母翻卦，向得廉贞（五鬼，数 5）、水得巨门（数 2），八局全合。 -/
theorem yg_wugui :
    ygWuGui.length == 8 ∧
    (ygWuGui.map (·.1)).eraseDups.length == 8 ∧
    (ygWuGui.all (fun t => yaxNum t.1 t.2.1 == 5 && yaxNum t.1 t.2.2 == 2)) = true := by decide

/-! ## 八、九星水法（翻卦变体） -/

/-- 九星水法翻卦（p89 第三十二章）：变爻序 中、下、中、上、中、下、中；
    星序 武曲、破军、廉贞、贪狼、巨门、禄存、文曲；本卦为左辅。 -/
def ygJiuShuiFan (g : String) : List (String × String) :=
  let v0 := yaxYaoOf g
  let v1 := yaxFlip v0 1
  let v2 := yaxFlip v1 0
  let v3 := yaxFlip v2 1
  let v4 := yaxFlip v3 2
  let v5 := yaxFlip v4 1
  let v6 := yaxFlip v5 0
  let v7 := yaxFlip v6 1
  [(yaxNameOf v1,"武曲"),(yaxNameOf v2,"破军"),(yaxNameOf v3,"廉贞"),(yaxNameOf v4,"贪狼"),
   (yaxNameOf v5,"巨门"),(yaxNameOf v6,"禄存"),(yaxNameOf v7,"文曲"),(g,"左辅")]

/-- 底本举例：丙山壬向，壬纳于离，自离起翻：离→乾武、巽破、艮廉、坤贪、坎巨、兑禄、震文。 -/
theorem yg_jiushui_li :
    ygJiuShuiFan "离" ==
      [("乾","武曲"),("巽","破军"),("艮","廉贞"),("坤","贪狼"),
       ("坎","巨门"),("兑","禄存"),("震","文曲"),("离","左辅")] := by decide

/-- 八卦皆成「一卦一星」之双射。 -/
theorem yg_jiushui_bijection :
    (yaxGong.all (fun g =>
      (ygJiuShuiFan g).length == 8 && ((ygJiuShuiFan g).map (·.1)).eraseDups.length == 8)) = true := by decide

/-- 九星水法非地母翻卦：离卦之贪，地母在震（数 1），九星水法在坤。 -/
theorem yg_jiushui_diff_dimu :
    yaxNum "离" "震" == 1 ∧
    yaxNum "离" "坤" == 4 ∧
    (ygJiuShuiFan "离").any (fun t => t.1 == "坤" && t.2 == "贪狼") = true ∧
    (ygJiuShuiFan "离").any (fun t => t.1 == "震" && t.2 == "文曲") = true := by decide

end YangGongFengShui
