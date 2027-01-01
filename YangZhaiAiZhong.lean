import BaZhai

/-!
# 阳宅爱众篇 · 九星阴阳五行、星宫生克五等、穿宫静动变化四宅

底本：清 张觉正佩《阳宅爱众篇》四卷（嘉庆庚申 1800，信都郡城张氏）。
卷一「七星临八卦」「九星五行吉凶」「星宫生克」「相宅定规」，
卷三「论宅静动变化格」及卷三末「坎宅巽门 东四七层变宅图」「震宅巽门 东四八层变宅图」。

钉死命题：
1. 九星五行：木二（贪狼、左辅）、金二（武曲、破军）、土二（巨门、禄存）、水一（文曲）、火一（廉贞）。
   九星阴阳（八宅通例，本书只言「向星属阳／属阴」）：阳三（贪狼、巨门、武曲），阴五（禄存、文曲、廉贞、破军、左辅）。
2. 星宫生克五等只由两五行决定（相生＝+1、相克＝+2，皆模 5，于 金→水→木→火→土 之环）：
   比和、星生宫、宫生星、星克宫、宫克星，五者恰分 8 宫 × 8 星 六十四对，无一落空。
3. 依星宫生克定吉凶（比和、星生宫、宫生星为吉；星克宫、宫克星为凶），各宫吉星数不恒四：
   木宫（震、巽）四吉四凶，余六宫皆五吉三凶——与八宅固定四分（四吉四凶）不同。
4. 穿宫法五行相生链：金→水→木→火→土→金（动宅二至五层逐层相生）。
5. 动宅：头层星由游年定于向，二至五层按相生取该行之星（武曲、文曲、贪狼、廉贞、巨门），
   书举二例（坎宅离向开离门头层武曲、开巽门头层巨门）逐层全合。
6. 变宅八层＝九星去右弼：自头层起沿相生环行，每行二星按「头层属阳则阳先阴后、属阴则阴先阳后」排次。
   验四例：七层变宅图（坎宅巽门，头层巨门）金、木二位不合；八层变宅图（震宅巽门，头层廉贞）全合；
   卷三例一（坎宅离向开离门，头层武曲）土位不合；卷三例二（开坤门，头层文曲）金、土二位不合。
7. 化宅九层＝变宅八层加右弼；逢九还原，第十层复归头层本星。
8. 静宅一层：八宫各受游年一星，逐门皆四吉四凶（与 BaZhai 同）。
9. 读图补证（书 69–74 变宅／化宅图十一式，书末批「右十二式」实只十一幅）：
   每幅层序、图注宜高大层位、层序方向、是否逆相生皆照录。宜位皆在吉星位次内，十幅相等
   （唯 69 左图注只举四、七，吉位实为 1,4,5,7）；层序方向自上而下四幅、自下而上七幅而各自自洽；
   十幅层序合相生链，唯 73 左逆排（头层在末位）；化宅五幅末层三作右弼、二复归头层（逢九还原）；
   与定则（`azBian`／`azHua`）逐层核对：全合六幅，合 74／87 层（变宅 34／42、化宅 40／45）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。依赖 BaZhai。
-/

/-- 五行码：金 0、水 1、木 2、火 3、土 4。 -/
def azWxName : List String := ["金","水","木","火","土"]

/-- 五行相生（金生水、水生木、木生火、火生土、土生金）。 -/
def azSheng (x : Nat) : Nat := (x + 1) % 5

/-- 五行相克（金克木、水克火、木克土、火克金、土克水）。 -/
def azKe (x : Nat) : Nat := (x + 2) % 5

/-- 九星（右弼无定，不入表）之五行。 -/
def azXingWx : List (String × Nat) :=
  [("贪狼",2),("巨门",4),("武曲",0),("禄存",4),("文曲",1),("廉贞",3),("破军",0),("左辅",2)]

/-- 九星之阳者（八宅通例：贪狼、巨门、武曲为阳，余五为阴）。 -/
def azXingYang : List String := ["贪狼","巨门","武曲"]

/-- 九星名序（表序）。 -/
def azXingNames : List String := azXingWx.map (·.1)

/-- 星之五行码。 -/
def azWxOf (s : String) : Nat := ((azXingWx.filter (fun p => p.1 == s)).map (·.2)).headD 0

/-- 八宫之五行：坎水、艮土、震木、巽木、离火、坤土、兑金、乾金。 -/
def azGongWx : List (String × Nat) :=
  [("坎",1),("艮",4),("震",2),("巽",2),("离",3),("坤",4),("兑",0),("乾",0)]

/-- 宫之五行码。 -/
def azGongWxOf (g : String) : Nat := ((azGongWx.filter (fun p => p.1 == g)).map (·.2)).headD 0

/-- 九星五行分布：木二、金二、土二、水一、火一（即「二木二金二土一水一火」）。 -/
theorem az_xing_wx_fen :
    (azXingWx.filter (fun p => p.2 == 2)).length = 2 ∧
    (azXingWx.filter (fun p => p.2 == 0)).length = 2 ∧
    (azXingWx.filter (fun p => p.2 == 4)).length = 2 ∧
    (azXingWx.filter (fun p => p.2 == 1)).length = 1 ∧
    (azXingWx.filter (fun p => p.2 == 3)).length = 1 := by decide

/-- 九星恰八，五行码皆在 0..4。 -/
theorem az_xing_eight :
    azXingWx.length = 8 ∧ (azXingWx.map (·.1)).eraseDups.length = 8 ∧
    azXingWx.all (fun p => p.2 < 5) = true := by decide

/-- 阳三星、阴五星，恰分九星（右弼无定，不在内）。 -/
theorem az_yang_yin :
    azXingYang = ["贪狼","巨门","武曲"] ∧
    (azXingNames.filter (fun s => azXingYang.contains s)).length = 3 ∧
    (azXingNames.filter (fun s => !azXingYang.contains s)).length = 5 := by decide

/-- 八宫五行：金二、木二、土二、水一、火一。 -/
theorem az_gong_wx_fen :
    azGongWx.length = 8 ∧
    (azGongWx.filter (fun p => p.2 == 1)).length = 1 ∧
    (azGongWx.filter (fun p => p.2 == 3)).length = 1 ∧
    (azGongWx.filter (fun p => p.2 == 0)).length = 2 ∧
    (azGongWx.filter (fun p => p.2 == 2)).length = 2 ∧
    (azGongWx.filter (fun p => p.2 == 4)).length = 2 := by decide

/-- 星宫生克五等。 -/
def azRel (star palace : String) : String :=
  let s := azWxOf star
  let g := azGongWxOf palace
  if s == g then "比和"
  else if azSheng s == g then "星生宫"
  else if azSheng g == s then "宫生星"
  else if azKe s == g then "星克宫"
  else "宫克星"

/-- 生克五等之吉者。 -/
def azRelJi (r : String) : Bool := r == "比和" || r == "星生宫" || r == "宫生星"

/-- 星宫生克五等恰分六十四对，且五等皆非空。 -/
theorem az_rel_partition :
    (azGongWx.all (fun g => azXingWx.all (fun s =>
      ["比和","星生宫","宫生星","星克宫","宫克星"].contains (azRel s.1 g.1)))) = true ∧
    (azGongWx.all (fun g => (azXingWx.filter (fun s => azRel s.1 g.1 == "比和")).length
      + (azXingWx.filter (fun s => azRel s.1 g.1 == "星生宫")).length
      + (azXingWx.filter (fun s => azRel s.1 g.1 == "宫生星")).length
      + (azXingWx.filter (fun s => azRel s.1 g.1 == "星克宫")).length
      + (azXingWx.filter (fun s => azRel s.1 g.1 == "宫克星")).length == 8)) = true := by decide

/-- 逐宫吉星数（依星宫生克定吉凶）：木宫四，余六宫五。 -/
def azGongJiCount : List (String × Nat) :=
  azGongWx.map (fun g => (g.1, (azXingWx.filter (fun s => azRelJi (azRel s.1 g.1))).length))

theorem az_gong_ji_count :
    azGongJiCount = [("坎",5),("艮",5),("震",4),("巽",4),("离",5),("坤",5),("兑",5),("乾",5)] := by decide

/-- 生克吉凶与八宅固定四分不同：星宫生克下各宫吉星数有 4 亦有 5，非恒四。 -/
theorem az_ji_not_const4 :
    (azGongJiCount.map (·.2)).eraseDups = [5, 4] := by decide

/-- 八宅游年星名与九星名之对应（生气贪狼、天医巨门、延年武曲、伏位左辅、绝命破军、五鬼廉贞、六煞文曲、祸害禄存）。 -/
def azBzToXing : List (String × String) :=
  [("生气","贪狼"),("天医","巨门"),("延年","武曲"),("伏位","左辅"),
   ("绝命","破军"),("五鬼","廉贞"),("六煞","文曲"),("祸害","禄存")]

/-- 游年星名转九星名。 -/
def azXingOf (bz : String) : String := ((azBzToXing.filter (fun p => p.1 == bz)).map (·.2)).headD ""

/-- 吉星四：贪狼（生气）、巨门（天医）、武曲（延年）、左辅（伏位）。 -/
def azJiXing : List String := ["贪狼","巨门","武曲","左辅"]

/-- 静宅：任一门卦，八宫受游年八星，吉星恰四（与 BaZhai 游年表一致）。 -/
theorem az_jing_si_si :
    bzOrder.all (fun door =>
      (bzOrder.filter (fun g => azJiXing.contains (azXingOf (bzStar door g)))).length == 4) = true := by decide

/-- 动宅基表：金武曲、水文曲、木贪狼、火廉贞、土巨门（五行码即下标 0..4）。 -/
def azDongBase : List String := ["武曲","文曲","贪狼","廉贞","巨门"]

theorem az_dong_base_wx :
    (azDongBase.map azWxOf) = [0,1,2,3,4] := by decide

/-- 动宅第 k+1 层（k=0 为头层）：自头层五行起沿相生环行。 -/
def azDong (head : String) (k : Nat) : String := azDongBase[(azWxOf head + k) % 5]!

/-- 卷三例一：坎宅离向开离门，头层武曲，五层为武曲、文曲、贪狼、廉贞、巨门。 -/
theorem azDong_li1 :
    (List.range 5).map (azDong "武曲") = ["武曲","文曲","贪狼","廉贞","巨门"] := by decide

/-- 卷三例二：坎宅离向开巽门，头层巨门，五层为巨门、武曲、文曲、贪狼、廉贞。 -/
theorem azDong_li2 :
    (List.range 5).map (azDong "巨门") = ["巨门","武曲","文曲","贪狼","廉贞"] := by decide

/-- 动宅逐层相生：任一头层，后一层之五行即前一层所生。 -/
theorem az_dong_sheng :
    azXingNames.all (fun h =>
      (List.range 4).all (fun k => azWxOf (azDong h (k+1)) == azSheng (azWxOf (azDong h k)))) = true := by decide

/-- 变宅表（头层属阳：阳先阴后），下标即五行码。 -/
def azPairYang : List (List String) :=
  [["武曲","破军"],["文曲"],["贪狼","左辅"],["廉贞"],["巨门","禄存"]]

/-- 变宅表（头层属阴：阴先阳后）。 -/
def azPairYin : List (List String) :=
  [["破军","武曲"],["文曲"],["左辅","贪狼"],["廉贞"],["禄存","巨门"]]

/-- 变宅八层：自头层五行起沿相生环行，每行二星按头层阴阳定先后。 -/
def azBian (head : String) : List String :=
  let tbl := if azXingYang.contains head then azPairYang else azPairYin
  (List.range 5).flatMap (fun k => tbl[(azWxOf head + k) % 5]!)

/-- 变宅恰八层，且九星去右弼各一见。 -/
theorem az_bian_eight :
    azXingNames.all (fun h => (azBian h).length == 8 && (azBian h).eraseDups.length == 8) = true := by decide

/-- 卷三例一（坎宅离向开离门，头层武曲）变宅八层：武曲、破军、文曲、贪狼、左辅、廉贞、禄存、巨门。 -/
def azLi1Bian : List String := ["武曲","破军","文曲","贪狼","左辅","廉贞","禄存","巨门"]

/-- 卷三例二（坎宅离向开坤门，头层文曲）变宅八层：文曲、左辅、贪狼、廉贞、巨门、禄存、武曲、破军。 -/
def azLi2Bian : List String := ["文曲","左辅","贪狼","廉贞","巨门","禄存","武曲","破军"]

/-- 七层变宅图（坎宅巽门，头层巨门）：巨门、禄存、破军、武曲、文曲、左辅、贪狼。 -/
def azTuL : List String := ["巨门","禄存","破军","武曲","文曲","左辅","贪狼"]

/-- 八层变宅图（震宅巽门，头层廉贞）：廉贞、禄存、巨门、破军、武曲、文曲、左辅、贪狼。 -/
def azTuR : List String := ["廉贞","禄存","巨门","破军","武曲","文曲","左辅","贪狼"]

/-- 例一与规则不合：规则（阳先）末二层作巨门、禄存，书例作禄存、巨门（前六层全同）。 -/
theorem az_bian_li1_he :
    azBian "武曲" = ["武曲","破军","文曲","贪狼","左辅","廉贞","巨门","禄存"] ∧
    azLi1Bian ≠ azBian "武曲" ∧
    (azLi1Bian.zip (azBian "武曲")).countP (fun p => p.1 == p.2) = 6 := by decide

/-- 例二与规则不合：规则（阴先）作文曲、左辅、贪狼、廉贞、禄存、巨门、破军、武曲，
书例金、土二位皆阳先（前四层同，后四层异）。 -/
theorem az_bian_li2_he :
    azBian "文曲" = ["文曲","左辅","贪狼","廉贞","禄存","巨门","破军","武曲"] ∧
    azLi2Bian ≠ azBian "文曲" ∧
    (azLi2Bian.zip (azBian "文曲")).countP (fun p => p.1 == p.2) = 4 := by decide

/-- 七层变宅图不合规则：头层巨门（阳）当阳先，金位当武曲先、木位当贪狼先，
图作破军先、左辅先（金木二位阴先，土位阳先，同图阴阳先後不统一）。 -/
theorem az_bian_tuL_he :
    azBian "巨门" = ["巨门","禄存","武曲","破军","文曲","贪狼","左辅","廉贞"] ∧
    azTuL ≠ (azBian "巨门").take 7 ∧
    (azTuL.zip ((azBian "巨门").take 7)).countP (fun p => p.1 == p.2) = 3 := by decide

/-- 八层变宅图全合规则：头层廉贞（阴），八层恰为阴先相生之序。 -/
theorem az_bian_tuR_he :
    azBian "廉贞" = ["廉贞","禄存","巨门","破军","武曲","文曲","左辅","贪狼"] ∧
    azTuR = azBian "廉贞" := by decide

/-- 四例相合层数：七层图三、八层图八、例一六、例二四（唯八层图全合规则）。 -/
theorem az_bian_he_counts :
    (azTuL.zip ((azBian "巨门").take 7)).countP (fun p => p.1 == p.2) = 3 ∧
    (azTuR.zip (azBian "廉贞")).countP (fun p => p.1 == p.2) = 8 ∧
    (azLi1Bian.zip (azBian "武曲")).countP (fun p => p.1 == p.2) = 6 ∧
    (azLi2Bian.zip (azBian "文曲")).countP (fun p => p.1 == p.2) = 4 := by decide

/-- 变宅四例的五行皆沿相生环行（层序虽异，五行次第不误）。 -/
theorem az_bian_wx_sheng :
    (azTuL.map azWxOf) = [4,4,0,0,1,2,2] ∧
    (azTuR.map azWxOf) = [3,4,4,0,0,1,2,2] ∧
    (azLi1Bian.map azWxOf) = [0,0,1,2,2,3,4,4] ∧
    (azLi2Bian.map azWxOf) = [1,2,2,3,4,4,0,0] := by decide

/-- 吉星在层序中的位次（自 1 起）。 -/
def azJiLayers (ls : List String) : List Nat :=
  ((List.range ls.length).filter (fun i => azJiXing.contains ls[i]!)).map (· + 1)

/-- 二图所注宜高大之层与吉星位次全合：七层图一四六七，八层图三五七八。 -/
theorem az_tu_ji_layers :
    azJiLayers azTuL = [1,4,6,7] ∧ azJiLayers azTuR = [3,5,7,8] := by decide

/-- 化宅九层＝变宅八层加右弼；逢九还原，第十层复归头层本星。 -/
def azHua (head : String) : List String := azBian head ++ ["右弼"]

theorem az_hua_nine :
    azXingNames.all (fun h => (azHua h).length == 9 && (azHua h)[8]! == "右弼"
      && ((azHua h ++ [h])[9]!) == h) = true := by decide

/-- 分房兴败歌子息数：贪狼五子、巨门三子、武曲四子、廉贞二子、文曲一子、破军二子、禄存三子，
    左辅「只是半儿郎」（记 0 表半子）。与《玄空阳宅实例》p107「八命配床灶向」生气五子、五鬼二子、
    六煞一子、伏位半子相合。 -/
def azZiShu : List (String × Nat) :=
  [("贪狼",5),("巨门",3),("武曲",4),("廉贞",2),("文曲",1),("破军",2),("禄存",3),("左辅",0)]

/-- 子息数八星各一见；唯左辅半子（0），余七皆正数。 -/
theorem az_zishu :
    azZiShu.length = 8 ∧
    (azZiShu.map (·.1)).eraseDups.length = 8 ∧
    azZiShu.all (fun p => azXingNames.contains p.1) = true ∧
    (azZiShu.filter (fun p => p.2 == 0)).map (·.1) = ["左辅"] ∧
    (azZiShu.map (·.2)).foldl (· + ·) 0 = 20 := by decide

/-- 两书相合：生气（贪狼）五子、五鬼（廉贞）二子、六煞（文曲）一子、伏位（左辅）半子。 -/
theorem az_zishu_liang_shu :
    azZiShu.lookup "贪狼" = some 5 ∧ azZiShu.lookup "廉贞" = some 2 ∧
    azZiShu.lookup "文曲" = some 1 ∧ azZiShu.lookup "左辅" = some 0 := by decide

/-! ## 读图补证：变宅／化宅图十一式（书 69–74）

书 69–74 共十一幅变宅（6）／化宅（5）图（书末批称「右十二式」，实只十一幅）。
逐幅读出层序、图注宜高大层位、层序方向（层 1 在顶／在底）、是否逆相生（头层在末位）。
-/

/-- 吉星集（化宅九层，含右弼）。 -/
def azJiXing9 : List String := azJiXing ++ ["右弼"]

/-- 指定星集在层序中的位次（自 1 起）。 -/
def azJiLayersOf (ji : List String) (ls : List String) : List Nat :=
  ((List.range ls.length).filter (fun i => ji.contains ls[i]!)).map (· + 1)

/-- 层序去右弼后，相邻两层五行或同行、或前层所生（顺相生链）。 -/
def azChainOk (ls : List String) : Bool :=
  let ws := (ls.filter (fun s => s != "右弼")).map azWxOf
  (List.range (ws.length - 1)).all (fun i => ws[i+1]! == ws[i]! || ws[i+1]! == azSheng ws[i]!)

/-- 一幅变宅／化宅图。 -/
structure AzTu where
  /-- 图题 -/
  name : String
  /-- 层 1 → 末 之层序星名 -/
  layers : List String
  /-- 图注所举宜高大层位 -/
  gao : List Nat
  /-- 层序方向：true＝自上而下（层 1 在顶） -/
  topDown : Bool
  /-- 层序逆相生：true＝层 1 为末星、头层在末位 -/
  rev : Bool
  deriving DecidableEq, Inhabited

/-- 十一式图（b7_01 书 69–74 逐幅影印读出）。 -/
def azTu11 : List AzTu :=
  [ { name := "离宅坎门 东四七层变宅（兑祸）", gao := [4,7], topDown := false, rev := false
    , layers := ["武曲","破军","文曲","贪狼","左辅","廉贞","巨门"] }
  , { name := "坎宅巽门 东四七层变宅", gao := [1,4,6,7], topDown := true, rev := false
    , layers := ["巨门","禄存","破军","武曲","文曲","左辅","贪狼"] }
  , { name := "震宅巽门 东四八层变宅", gao := [3,5,7,8], topDown := false, rev := false
    , layers := ["廉贞","禄存","巨门","破军","武曲","文曲","左辅","贪狼"] }
  , { name := "巽宅离门 东四六层变宅（坤六）", gao := [2,4,5], topDown := false, rev := false
    , layers := ["破军","武曲","文曲","左辅","贪狼","廉贞"] }
  , { name := "兑宅艮门 西四八层变宅（坎五）", gao := [2,3,6,8], topDown := false, rev := false
    , layers := ["文曲","左辅","贪狼","廉贞","禄存","巨门","破军","武曲"] }
  , { name := "坎宅离门 东四九层化宅（兑五）", gao := [1,4,5,8,9], topDown := true, rev := false
    , layers := ["武曲","破军","文曲","贪狼","左辅","廉贞","禄存","巨门","右弼"] }
  , { name := "乾宅巽门 西四六层变宅", gao := [2,4], topDown := true, rev := false
    , layers := ["廉贞","巨门","禄存","武曲","破军","文曲"] }
  , { name := "坎宅巽门 东四九层化宅（兑绝）", gao := [1,4,6,8,9], topDown := false, rev := true
    , layers := ["右弼","文曲","破军","武曲","禄存","巨门","廉贞","左辅","贪狼"] }
  , { name := "离宅坎门 东四九层化宅（兑祸）", gao := [1,4,5,7,9], topDown := false, rev := false
    , layers := ["武曲","破军","文曲","贪狼","左辅","廉贞","巨门","禄存","武曲"] }
  , { name := "艮宅兑门 西四九层化宅", gao := [1,3,6,7,9], topDown := true, rev := false
    , layers := ["巨门","禄存","武曲","破军","文曲","贪狼","左辅","廉贞","右弼"] }
  , { name := "坤宅艮门 西四九层化宅", gao := [1,4,5,7,9], topDown := false, rev := false
    , layers := ["武曲","破军","文曲","左辅","贪狼","廉贞","巨门","禄存","右弼"] } ]

/-- 头层星：逆相生者取末位，余取首位。 -/
def azTuHead (t : AzTu) : String := if t.rev then t.layers.getLast! else t.layers.head!

/-- 层序（逆相生者倒正）。 -/
def azTuOrder (t : AzTu) : List String := if t.rev then t.layers.reverse else t.layers

/-- 定则所推之层序：变宅取 `azBian` 前 n 层，化宅九层加右弼。 -/
def azTuRuleOf (t : AzTu) : List String :=
  let ls := azTuOrder t
  if ls.length == 9 then azBian ls.head! ++ ["右弼"] else (azBian ls.head!).take ls.length

/-- 图与定则相合之层数。 -/
def azTuMatch (t : AzTu) : Nat := ((azTuOrder t).zip (azTuRuleOf t)).countP (fun p => p.1 == p.2)

/-- 十一式条数、层数（变宅 6–8、化宅 9）、星名与宜位皆合体例。 -/
theorem az_tu11_shape :
    azTu11.length = 11 ∧
    (azTu11.map (fun t => t.layers.length)) = [7,7,8,6,8,9,6,9,9,9,9] ∧
    azTu11.all (fun t => t.layers.all (fun s => azXingNames.contains s || s == "右弼") &&
      t.gao.all (fun n => n ≤ t.layers.length)) = true := by decide

/-- 宜高大层位皆在吉星位次之内（化宅含右弼）：十一式无一例外。 -/
theorem az_tu11_gao_ji :
    azTu11.all (fun t => t.gao.all (fun n => (azJiLayersOf azJiXing9 t.layers).contains n)) = true := by
  decide

/-- 宜位＝吉星位次者十式；例外唯 69 左（离宅坎门七层变宅）图注只举 4、7，吉位实为 1,4,5,7。 -/
theorem az_tu11_gao_eq :
    (azTu11.filter (fun t => t.gao == azJiLayersOf azJiXing9 t.layers)).length = 10 ∧
    (azTu11.filter (fun t => t.gao != azJiLayersOf azJiXing9 t.layers)).map (fun t => t.gao) = [[4,7]] ∧
    (azTu11.map (fun t => azJiLayersOf azJiXing9 t.layers))[0]! = [1,4,5,7] := by decide

/-- 层序五行：十式顺相生，唯 73 左（坎宅巽门九层化宅）逆相生（层 1 为末星、头层在末位）。 -/
theorem az_tu11_sheng :
    (azTu11.filter (fun t => !t.rev)).all (fun t => azChainOk t.layers) = true ∧
    (azTu11.filter (fun t => t.rev)).length = 1 ∧
    (azTu11.filter (fun t => t.rev)).all (fun t => azChainOk t.layers.reverse) = true := by decide

/-- 层序方向：自上而下 4 幅、自下而上 7 幅（图注层位皆与各自编号相合，知方向只是排印体例）。 -/
theorem az_tu11_dir :
    (azTu11.filter (fun t => t.topDown)).length = 4 ∧
    (azTu11.filter (fun t => !t.topDown)).length = 7 := by decide

/-- 化宅五幅之末层：三幅作右弼（九层加右弼）、二幅复归头层本星（逢九还原）。 -/
theorem az_tu11_huanjiu :
    (azTu11.filter (fun t => t.layers.length == 9)).length = 5 ∧
    (azTu11.filter (fun t => t.layers.length == 9 && t.layers[8]! == "右弼")).length = 3 ∧
    (azTu11.filter (fun t => t.layers.length == 9 && t.layers[8]! == azTuHead t)).length = 2 := by
  decide

/-- 与定则（`azBian`／`azHua`）逐层核对：全合 6 幅，相合层数 74／87。 -/
theorem az_tu11_rule :
    (azTu11.map azTuMatch) = [7,3,8,6,8,7,2,9,8,9,7] ∧
    (azTu11.map azTuMatch).foldl (· + ·) 0 = 74 ∧
    (azTu11.map (fun t => t.layers.length)).foldl (· + ·) 0 = 87 ∧
    (azTu11.filter (fun t => azTuMatch t == t.layers.length)).length = 6 := by decide

/-- 新表与旧二图（`azTuL`／`azTuR`）一致，旧定理 `az_tu_ji_layers` 不受影响。 -/
theorem az_tu11_old :
    azTuL = (azTu11.map (fun t => t.layers))[1]! ∧
    azTuR = (azTu11.map (fun t => t.layers))[2]! ∧
    azJiLayers azTuL = [1,4,6,7] ∧ azJiLayers azTuR = [3,5,7,8] := by decide

/-- 十一式合数合计：变宅六幅 7+3+8+6+8+2=34／42，化宅五幅 7+9+8+9+7=40／45。 -/
theorem az_tu11_rule_split :
    (((azTu11.filter (fun t => t.layers.length != 9)).map azTuMatch).foldl (· + ·) 0) = 34 ∧
    (((azTu11.filter (fun t => t.layers.length != 9)).map (fun t => t.layers.length)).foldl (· + ·) 0) = 42 ∧
    (((azTu11.filter (fun t => t.layers.length == 9)).map azTuMatch).foldl (· + ·) 0) = 40 ∧
    (((azTu11.filter (fun t => t.layers.length == 9)).map (fun t => t.layers.length)).foldl (· + ·) 0) = 45 := by
  decide
