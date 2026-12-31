/-!
# 后天阳宅必应 · 宅主星五层相生链与梯口星定卦（底本 b6_06 李胡山《后天阳宅必应》118 页）

钉死命题：
1. 游年八星五行：生气木、延年金、天医土、祸害土、绝命金、五鬼火、六煞水、伏位木
   （木二、土二、金二、火一、水一），与第四批吴友本九星五行表同构。
2. 八星定卦（p34–p42、p60–p67 起例所用之卦）：生气→震、延年→乾、天医→艮、
   祸害→坤、绝命→兑、五鬼→离、六煞→坎；定卦恰为该星五行在相应五行链上的零层卦。
3. 吉星（生气、延年、天医）尽定阳卦，凶星（祸害、绝命）尽定阴卦；五鬼火定阳、
   六煞水无定（链之阴阳随门卦）——四阳、二阴、一随门、一（伏位）即本卦无独立定卦。
4. 二楼以上宅主星＝自梯口星起按五行相生（木→火→土→金→水）逐层上生：
   阳链五行所定之卦为 震、离、艮、乾、坎，阴链为 巽、离、坤、兑、坎（水火不分阴阳，两链同用离、坎）。
5. 五层一循环：六楼宅主星回到梯口星本卦，七楼同二楼；二楼至七楼五行序列为 [w+1,…,w+5,w+6]。
6. 四正四维八例（坐子/午/卯/酉/乾/巽/艮/坤）逐格合：延年乾阳（子午、午子）、绝命兑阴（卯酉、酉卯）、
   祸害坤阴（乾巽、巽乾）、生气震阳（艮坤、坤艮）；八例只用四星。
7. 单栋多户八例（门坤离、乾坎、乾兑、艮震、离巽、震艮、离坤、兑乾）二楼至五楼逐格合；
   六煞五例之链阴阳恰随门卦阴阳（坤阴、乾阳、艮阳、震阳、离阴）——〔疑〕水火两星既不分阴阳，
   其链之阴阳底本未立明文；八例中门、向二卦阴阳尽同，故「随门」与「随向」两说不可分辨。
8. 变宫三例（坐乙辰、辛戌、丁未）以十二长生病位换九星得廉贞火为梯口星，三例尽用阳链（二楼艮土）
   ——〔疑〕五鬼火定阳，与「水火不分阴阳」并看。
9. 八星中伏位未见于二楼以上起例（伏位即本卦，无独立定卦）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace HouTianBiYing

/-- 五行码：0 木、1 火、2 土、3 金、4 水。 -/
def hbyWxName : List String := ["木","火","土","金","水"]

/-- 后天八卦环序（顺时针自坎起）：坎艮震巽離坤兑乾。 -/
def hbyRing8 : List String := ["坎","艮","震","巽","離","坤","兑","乾"]

/-- 游年八星五行（p10–p12 游年歌诀）：生气木、延年金、天医土、祸害土、绝命金、五鬼火、六煞水、伏位木。 -/
def hbyStarWx : List (String × Nat) :=
  [("生氣",0),("延年",3),("天醫",2),("禍害",2),("絕命",3),("五鬼",1),("六煞",4),("伏位",0)]

/-- 八星定卦与定阴阳（p34–p42、p60–p67）：生气震阳、延年乾阳、天医艮阳、
    祸害坤阴、绝命兑阴、五鬼離（定阳）、六煞坎（无定，链阴阳随门卦）。 -/
def hbyDingGua : List (String × String × Option Bool) :=
  [("生氣","震",some true),("延年","乾",some true),("天醫","艮",some true),
   ("禍害","坤",some false),("絕命","兑",some false),
   ("五鬼","離",some true),("六煞","坎",none)]

/-- 星之五行码。 -/
def hbyWxOf (star : String) : Nat :=
  ((hbyStarWx.filter (fun t => t.1 == star)).map (·.2)).headD 9

/-- 阳链五行所定之卦（木火土金水）：震、離、艮、乾、坎。 -/
def hbyYangGua : List String := ["震","離","艮","乾","坎"]

/-- 阴链五行所定之卦（木火土金水）：巽、離、坤、兑、坎。 -/
def hbyYinGua : List String := ["巽","離","坤","兑","坎"]

/-- 自梯口星五行 w 上生第 k 层之五行（k=1 即二楼）：木→火→土→金→水→木。 -/
def hbyUp (w k : Nat) : Nat := (w + k) % 5

/-- 上生第 k 层之宅主星卦。 -/
def hbyZhu (yang : Bool) (w k : Nat) : String :=
  (if yang then hbyYangGua else hbyYinGua).getD (hbyUp w k) ""

/-- 二楼至七楼六层宅主星卦链。 -/
def hbyChain (yang : Bool) (w : Nat) : List String :=
  (List.range 6).map (fun k => hbyZhu yang w (k + 1))

/-- 八星五行计数：木二、土二、金二、火一、水一；八星不重。 -/
theorem hby_star_wx_count :
    hbyStarWx.length == 8 ∧ (hbyStarWx.map (·.1)).eraseDups.length == 8 ∧
    (hbyStarWx.filter (fun t => t.2 == 0)).length == 2 ∧
    (hbyStarWx.filter (fun t => t.2 == 2)).length == 2 ∧
    (hbyStarWx.filter (fun t => t.2 == 3)).length == 2 ∧
    (hbyStarWx.filter (fun t => t.2 == 1)).length == 1 ∧
    (hbyStarWx.filter (fun t => t.2 == 4)).length == 1 := by decide

/-- 五行相生步进：木→火→土→金→水→木（模五顺进一位）。 -/
theorem hby_sheng_step :
    hbyUp 0 1 == 1 ∧ hbyUp 1 1 == 2 ∧ hbyUp 2 1 == 3 ∧ hbyUp 3 1 == 4 ∧ hbyUp 4 1 == 0 ∧
    ((List.range 5).all (fun w => hbyUp w 1 == (w + 1) % 5)) = true := by decide

/-- 梯口星金（延年乾）上生六层之五行序列：二楼水、三木、四火、五土、六金、七水（p34）。 -/
theorem hby_six_floors_wx :
    ((List.range 6).map (fun k => hbyUp 3 (k + 1))) == [4,0,1,2,3,4] ∧
    ((List.range 6).map (fun k => hbyUp 0 (k + 1))) == [1,2,3,4,0,1] := by decide

/-- 定卦恰为该星五行在相应链上的零层卦（阳链取阳、阴链取阴，六煞取水卦坎）。 -/
theorem hby_dinggua_is_floor0 :
    (hbyDingGua.all (fun t =>
      let y := (t.2.2).getD false
      hbyZhu y (hbyWxOf t.1) 0 == t.2.1)) = true := by decide

/-- 定阴阳：定阳者 生气、延年、天医、五鬼；定阴者 祸害、绝命；无定者 六煞（伏位不入定卦表）。 -/
theorem hby_ding_yin_yang :
    (hbyDingGua.filter (fun t => t.2.2 == some true)).map (·.1) == ["生氣","延年","天醫","五鬼"] ∧
    (hbyDingGua.filter (fun t => t.2.2 == some false)).map (·.1) == ["禍害","絕命"] ∧
    (hbyDingGua.filter (fun t => t.2.2 == none)).map (·.1) == ["六煞"] ∧
    !((hbyDingGua.map (·.1)).contains "伏位") := by decide

/-- 阳链五卦、阴链五卦，两链只在水火二位同用離、坎，木土金三位阴阳分卦。 -/
theorem hby_two_chains :
    hbyYangGua.length == 5 ∧ hbyYinGua.length == 5 ∧
    hbyYangGua.getD 1 "" == hbyYinGua.getD 1 "" ∧
    hbyYangGua.getD 4 "" == hbyYinGua.getD 4 "" ∧
    hbyYangGua.getD 0 "" != hbyYinGua.getD 0 "" ∧
    hbyYangGua.getD 2 "" != hbyYinGua.getD 2 "" ∧
    hbyYangGua.getD 3 "" != hbyYinGua.getD 3 "" ∧
    (hbyYangGua ++ hbyYinGua).all (fun g => hbyRing8.contains g) = true := by decide

/-- 五层一循环：六楼宅主星回到梯口星本卦（定卦）。 -/
theorem hby_floor6_back :
    (hbyDingGua.all (fun t =>
      let y := (t.2.2).getD false
      hbyZhu y (hbyWxOf t.1) 5 == t.2.1)) = true := by decide

/-- 七楼同二楼：六层链周期为五，六层中五行各见一次再加二楼一重。 -/
theorem hby_floor7_eq_2 :
    ((List.range 5).all (fun w =>
      (hbyZhu true w 6 == hbyZhu true w 1) && (hbyZhu false w 6 == hbyZhu false w 1))) = true := by decide

/-- 起例一条：案名、梯口星、链阴阳、门卦、向卦、底本所印楼层卦（四正四维八例印全六层）。 -/
structure HbyCase where
  name : String
  star : String
  yang : Bool
  men : String
  xiang : String
  floors : List String
  deriving DecidableEq

/-- 四正四维八例（p34–p42）：坐子/午/卯/酉/乾/巽/艮/坤，二楼至七楼六层。 -/
def hbySiZheng8 : List HbyCase :=
  [⟨"坐子向午","延年",true,"","",["坎","震","離","艮","乾","坎"]⟩,
   ⟨"坐午向子","延年",true,"","",["坎","震","離","艮","乾","坎"]⟩,
   ⟨"坐卯向酉","絕命",false,"","",["坎","巽","離","坤","兑","坎"]⟩,
   ⟨"坐酉向卯","絕命",false,"","",["坎","巽","離","坤","兑","坎"]⟩,
   ⟨"坐乾向巽","禍害",false,"","",["兑","坎","巽","離","坤","兑"]⟩,
   ⟨"坐巽向乾","禍害",false,"","",["兑","坎","巽","離","坤","兑"]⟩,
   ⟨"坐艮向坤","生氣",true,"","",["離","艮","乾","坎","震","離"]⟩,
   ⟨"坐坤向艮","生氣",true,"","",["離","艮","乾","坎","震","離"]⟩]

/-- 单栋多户八例（p60–p67）：以门卦起游年星到向，底本只印二楼至五楼四层。 -/
def hbyDuoHu8 : List HbyCase :=
  [⟨"门坤向離","六煞",false,"坤","離",["巽","離","坤","兑"]⟩,
   ⟨"门乾向坎","六煞",true,"乾","坎",["震","離","艮","乾"]⟩,
   ⟨"门乾向兑","生氣",true,"乾","兑",["離","艮","乾","坎"]⟩,
   ⟨"门艮向震","六煞",true,"艮","震",["震","離","艮","乾"]⟩,
   ⟨"门離向巽","天醫",true,"離","巽",["乾","坎","震","離"]⟩,
   ⟨"门震向艮","六煞",true,"震","艮",["震","離","艮","乾"]⟩,
   ⟨"门離向坤","六煞",false,"離","坤",["巽","離","坤","兑"]⟩,
   ⟨"门兑向乾","生氣",true,"兑","乾",["離","艮","乾","坎"]⟩]

/-- 变宫三例（p48–p50）：十二长生之病位换九星得廉贞火，印全六层。 -/
def hbyBianGong3 : List HbyCase :=
  [⟨"坐乙辰变宫","五鬼",true,"","",["艮","乾","坎","震","離","艮"]⟩,
   ⟨"坐辛戌变宫","五鬼",true,"","",["艮","乾","坎","震","離","艮"]⟩,
   ⟨"坐丁未变宫","五鬼",true,"","",["艮","乾","坎","震","離","艮"]⟩]

/-- 四正四维八例逐格复算全对：二楼至七楼六层卦与底本所印相同。 -/
theorem hby_sizheng8_ok :
    hbySiZheng8.length == 8 ∧
    (hbySiZheng8.all (fun c => hbyChain c.yang (hbyWxOf c.star) == c.floors)) = true := by decide

/-- 四正四维八例只用四星（延年、绝命、祸害、生气各二例）；四星阴阳二分（吉尽阳、凶尽阴）。 -/
theorem hby_sizheng8_stars :
    (hbySiZheng8.map (·.star)).eraseDups.length == 4 ∧
    ((hbySiZheng8.filter (fun c => c.star == "延年")).length == 2) ∧
    ((hbySiZheng8.filter (fun c => c.star == "絕命")).length == 2) ∧
    ((hbySiZheng8.filter (fun c => c.star == "禍害")).length == 2) ∧
    ((hbySiZheng8.filter (fun c => c.star == "生氣")).length == 2) ∧
    (hbySiZheng8.all (fun c => c.yang == (["延年","生氣"].contains c.star))) = true := by decide

/-- 单栋多户八例：二楼至五楼四层卦逐格复算全对。 -/
theorem hby_duohu8_ok :
    hbyDuoHu8.length == 8 ∧
    (hbyDuoHu8.all (fun c => (hbyChain c.yang (hbyWxOf c.star)).take 4 == c.floors)) = true := by decide

/-- 八卦阴阳（八宅例）：乾坎艮震阳，巽離坤兑阴。 -/
def hbyGuaYang : List (String × Bool) :=
  [("乾",true),("坎",true),("艮",true),("震",true),("巽",false),("離",false),("坤",false),("兑",false)]

/-- 卦之阴阳。 -/
def hbyIsYang (g : String) : Bool :=
  ((hbyGuaYang.filter (fun t => t.1 == g)).map (·.2)).headD false

/-- 〔疑〕六煞五例之链阴阳恰随门卦阴阳（坤阴、乾阳、艮阳、震阳、离阴）。 -/
theorem hby_liusha_sui_men :
    (hbyDuoHu8.filter (fun c => c.star == "六煞")).length == 5 ∧
    ((hbyDuoHu8.filter (fun c => c.star == "六煞")).all (fun c => c.yang == hbyIsYang c.men)) = true := by decide

/-- 〔疑〕六煞五例中门卦与向卦阴阳尽同，故「链阴阳随门」与「随向」两说在本底本内不可分辨；
    生气二例（门乾向兑、门兑向乾）门向阴阳相反，而生气自有定阳（震），不取门向。 -/
theorem hby_men_xiang_same_yinyang :
    ((hbyDuoHu8.filter (fun c => c.star == "六煞")).all (fun c => hbyIsYang c.men == hbyIsYang c.xiang)) = true ∧
    (hbyDuoHu8.all (fun c => (c.star == "生氣") == (hbyIsYang c.men != hbyIsYang c.xiang))) = true := by decide

/-- 变宫三例：梯口星廉贞火（五鬼）尽用阳链，二楼艮土、三楼乾金、四楼坎水、五楼震木。 -/
theorem hby_biangong3_ok :
    hbyBianGong3.length == 3 ∧
    (hbyBianGong3.all (fun c => c.star == "五鬼" && c.yang &&
      hbyChain c.yang (hbyWxOf c.star) == c.floors)) = true := by decide

/-- 十九例合观：所涉七星（伏位未入例），且各例皆合五层相生链。 -/
theorem hby_all19_ok :
    (hbySiZheng8 ++ hbyDuoHu8 ++ hbyBianGong3).length == 19 ∧
    ((hbySiZheng8 ++ hbyDuoHu8 ++ hbyBianGong3).map (·.star)).eraseDups.length == 7 ∧
    !((hbySiZheng8 ++ hbyDuoHu8 ++ hbyBianGong3).map (·.star)).contains "伏位" ∧
    ((hbySiZheng8 ++ hbyDuoHu8 ++ hbyBianGong3).all (fun c =>
      let n := (hbyChain c.yang (hbyWxOf c.star)).take c.floors.length
      n == c.floors)) = true := by decide

end HouTianBiYing
