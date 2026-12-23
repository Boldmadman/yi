import DunJiaSuanLi
import DunJiaRuMu
import DunJiaJiXing
import DunJiaDeShi
import DunJiaYuNv
import DunJiaMenPo

/-!
# 奇门遁甲统宗 · 四十格、迫表、受制与玉女守门

《奇门遁甲统宗》卷一「奇门四十格」题四十而实列三十九格；
「三奇得使：乙奇加甲午甲戌，丙奇加甲子甲申，丁奇加甲寅甲辰」；
「玉女守门：甲己时丙，乙庚时辛，丙辛时乙，丁壬时己，戊癸时壬」；
「三奇入墓：乙奇坤宫，丙奇乾宫，丁奇艮宫」；
「六仪击刑：甲子值符三，甲申值符八，甲戌值符二，甲午值符九，甲辰值符四，甲寅值符四」；
「六仪受制：休加离，伤加坤，杜加艮，景加乾，生加兑，死加坎，开加震，惊加巽」；
「迫：开门临三四宫，休门临九宫，生门临一宫，伤门临八宫，景门临六宫，死门临一宫，
  惊门临三四宫，杜门临二八宫」；
「五不遇格：时干克日干」。

钉死命题：
1. 四十格实列 39 条。
2. 迫表书列 11 条，皆门克宫；八门×八宫（去中五）门克宫共 13 条，所缺恰为
   伤临二、景临七。
3. 六仪受制 8 条：7 条在迫表内，唯「生加兑」非门克宫（土生金），且迫表 13 条中
   另有 6 条未列于受制。
4. 三奇入墓、六仪击刑、三奇得使与《遁甲演义》三表逐项相同。
5. 玉女守门：统宗作 5 组（日干五合配时干），演义作 6 旬（时干庚己戊丁丙乙），
   两者时干仅 3 个相重（丙、乙、己），统宗多辛壬、演义多丁戊庚。
6. 五不遇十对（甲日忌庚……癸日忌己）恰为「时干克日干」之全部十对；书举其前五对。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 等五模块。
-/

/-- 统宗四十格（实列三十九）。 -/
def tzGe39 : List String :=
  ["龙回首","鸟跌穴","天遁","地遁","人遁","云遁","风遁","龙遁","虎遁","神遁","鬼遁",
   "龙逃走","虎猖狂","蛇妖矫","雀投江","三奇得使","玉女守门","大格","刑格","岁格","月格",
   "日格","时格","小格","伏宫","伏干","飞干格","太白入荧","火入金乡","反吟","伏吟",
   "五不遇格","三奇入墓","时墓","六仪击刑","六仪受制","地罗遮蔽","天网四张","尺寸高低"]

/-- 题四十而实列三十九。 -/
theorem tzGe_count : tzGe39.length = 39 ∧ tzGe39.length ≠ 40 := by
  decide

/-- 统宗迫表（门本宫, 落宫）：开三、开四、休九、生一、伤八、景六、死一、惊三、惊四、杜二、杜八。 -/
def tzPo : List (Nat × Nat) :=
  [(6,3), (6,4), (1,9), (8,1), (3,8), (9,6), (2,1), (7,3), (7,4), (4,2), (4,8)]

/-- 迫表 11 条皆门克宫。 -/
theorem tzPo_all : (tzPo.all fun p => menPo p.1 p.2) = true := by
  decide

/-- 八门×八宫（去中五）门克宫共 13 条。 -/
def poFull : List (Nat × Nat) :=
  menBenGong.flatMap (fun m => ((List.range 8).map (fun i => (m, if i < 4 then i + 1 else i + 2)))
    |>.filter (fun p => menPo p.1 p.2))

theorem poFull_count : poFull.length = 13 := by
  decide

/-- 迫表所缺恰为两条：伤临二、景临七。 -/
theorem tzPo_missing :
    (poFull.filter (fun p => !(tzPo.contains p))) = [(3,2), (9,7)] := by
  decide

/-- 六仪受制 8 条（门本宫, 落宫）。 -/
def tzShouZhi : List (Nat × Nat) :=
  [(1,9), (3,2), (4,8), (9,6), (8,7), (2,1), (6,3), (7,4)]

/-- 受制 8 条中 7 条为门克宫，唯生加兑不是。 -/
theorem tzShouZhi_po :
    (tzShouZhi.filter (fun p => menPo p.1 p.2)) = [(1,9), (3,2), (4,8), (9,6), (2,1), (6,3), (7,4)] ∧
    menPo 8 7 = false := by
  decide

/-- 生门土临兑七金：土生金（非克），故「生加兑」误；受制另有 6 条迫例未收。 -/
theorem tzShouZhi_missing :
    ((poFull.filter (fun p => !(tzShouZhi.contains p))).length = 6) ∧
    (poFull.filter (fun p => !(tzShouZhi.contains p))).contains (8,1) = true ∧
    menWx 8 = 2 ∧ gongWx.getD 6 0 = 3 := by
  decide

/-- 统宗三奇入墓（乙1坤2、丙2乾6、丁3艮8）与演义同。 -/
theorem tzRuMu : [(1,2), (2,6), (3,8)] = sanQiMu := by
  decide

/-- 统宗六仪击刑（甲子、甲戌、甲申、甲午、甲辰、甲寅）与演义同。 -/
theorem tzJiXing : ([3, 2, 8, 9, 4, 4] : List Nat) = dunJiaJiXingGong := by
  decide

/-- 统宗三奇得使六对（奇干, 旬序）：乙得甲戌甲午，丙得甲子甲申，丁得甲辰甲寅。 -/
def tzDeShi : List (Nat × Nat) := [(1,1), (1,3), (2,0), (2,2), (3,4), (3,5)]

/-- 与演义六对同（按奇干、旬序排序后逐项相同）。 -/
theorem tzDeShi_eq :
    tzDeShi = deShi.map (fun p => (p.1, p.2.2)) ∧
    ((deShi.map (fun p => (p.1, p.2.2))).all (fun p => tzDeShi.contains p)) = true := by
  decide

/-- 统宗玉女守门五组：(日干, 时干) 甲己→丙、乙庚→辛、丙辛→乙、丁壬→己、戊癸→壬。 -/
def tzYuNv : List (Nat × Nat) := [(0,2), (5,2), (1,7), (6,7), (2,1), (7,1), (3,5), (8,5), (4,8), (9,8)]

/-- 演义玉女守门六旬之时干：甲子旬庚、甲戌旬己、甲申旬戊、甲午旬丁、甲辰旬丙、甲寅旬乙。 -/
def yanYuNvShiGan : List Nat := [6, 5, 4, 3, 2, 1]

/-- 玉女守门：统宗 5 组时干 {丙辛乙己壬} 与演义 6 旬时干 {庚己戊丁丙乙} 仅三重（丙乙己）。 -/
theorem tzYuNv_vs_yan :
    (tzYuNv.map (fun p => p.2)).eraseDups = [2, 7, 1, 5, 8] ∧
    ((tzYuNv.map (fun p => p.2)).filter (fun g => yanYuNvShiGan.contains g)).eraseDups = [2, 1, 5] ∧
    ((yanYuNvShiGan.filter (fun g => !((tzYuNv.map (fun p => p.2)).contains g))).length = 3) := by
  decide

/-- 五不遇十对：(日干, 时干) 甲庚、乙辛、丙壬、丁癸、戊甲、己乙、庚丙、辛丁、壬戊、癸己。 -/
def wuBuYu10 : List (Nat × Nat) :=
  [(0,6), (1,7), (2,8), (3,9), (4,0), (5,1), (6,2), (7,3), (8,4), (9,5)]

/-- 干五行（相生序 木0 火1 土2 金3 水4）：甲乙木、丙丁火、戊己土、庚辛金、壬癸水。 -/
def ganWx (g : Nat) : Nat := g / 2

/-- 时干克日干：时干五行克日干五行，且阴阳同（阳克阳、阴克阴）。 -/
def keRiGan (d s : Nat) : Bool := wuXingKe (ganWx s) (ganWx d) && (d % 2 == s % 2)

/-- 五不遇十对恰为全部「时干克日干」之对（十对中无遗漏无多出）。 -/
theorem wuBuYu_complete :
    (((List.range 10).flatMap (fun d => (List.range 10).map (fun s => (d, s)))).filter
      (fun p => keRiGan p.1 p.2)) = wuBuYu10 := by
  decide

/-- 书举五对（甲忌庚、乙忌辛、丙忌壬、丁忌癸、戊忌甲）皆在其列。 -/
theorem wuBuYu_book5 :
    ((wuBuYu10.take 5).all fun p => keRiGan p.1 p.2) = true := by
  decide
