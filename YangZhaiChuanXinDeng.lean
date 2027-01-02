/-!
# 阳宅传薪灯 · 层数吉凶（静宅/动宅/变宅）、九星五行吉凶与贯井层星

底本：郑照煌《阳宅传薪灯》（进源书局，堪舆丛书 1001，b8_04，150 页）。
所取诸表见书 155–159 页（第五章「阳宅形势变化应用」第一篇「阳宅层数吉凶」，读图核对 p80–p82）。

钉死命题：
1. 九星吉凶五行：生气贪狼木、天医巨门土、延年武曲金、伏位辅弼木为吉；
   绝命破军金、五鬼廉贞火、六煞文曲水、祸害禄存土为凶。
   八星五行 木二土二金二火一水一，吉四凶四，别名八名互异。
2. 层数三分类：一、二层静宅；三、四、五层动宅；六层以上变宅（书 155–158 页）。
3. 第一层星由坐山卦与门向卦三爻异或定出（同八宅）；三爻全变为延年金。
   书例：坎山离向→延年；坎山离向开震门（离向对震门，上爻不同）→生气贪狼木；
   乾宅巽向（下爻不同）→祸害禄存；乾宅巽向开艮门（中爻变）→绝命破军。
4. 动宅取星：二木（贪狼、辅弼）只取贪狼，二土（巨门、禄存）只取巨门，二金（延年、破军）只取延年；
   故动宅只用五星（贪狼木、巨门土、延年金、文曲水、廉贞火），五行各一，八星去辅弼、禄存、破军。
5. 动宅层星贯井：自第一层起按五行相生逐层，五星环 延年金→文曲水→贪狼木→廉贞火→巨门土→延年金，
   五层一周期。书例两则：坎山离向五层＝延年金、文曲水、贪狼木、廉贞火、巨门土；
   坎山离向开震门五层＝贪狼木、廉贞火、巨门土、延年金、文曲水。
6. 变宅八星全用，八星环 祸害土→巨门土→绝命金→延年金→文曲水→辅弼木→贪狼木→廉贞火→祸害土，
   五行相邻非同类即相生（末首火生土），八层一周期；乾宅巽向九层表即此环重出首星于第九层。
7. 变宅八星＝动宅五星＋第二组三星（辅弼、绝命、祸害）。
8. 末层规则：最后一层须取吉星且与坐山相生，宫星相克则不吉；吉星之层宜高大。
   坎山五层（震门例）末层文曲水凶，改盖四层则末层延年金吉、金水相生；
   坎山五层（离向例）末层巨门土虽吉而土克坎水，仍不合。
9. 金先到之组：上爻阴四卦（坎震坤兑）延年金先到，上爻阳四卦（离巽乾艮）绝命金先到。

与库中已有模块的关系（去重结论）：八宅八星即卦位异或、九星五行吉凶、大游年歌已见 `BaZhai`；
阳宅层数（静/动/变/化四类、动宅五星、变宅八星）另见 `YangZhaiSanYao`（b8_02）与
`YangZhaiAiZhong`（b7_01），本模块所钉者为本书独有的三分类界线（1–2/3–5/6+）与两则贯井层表。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

set_option maxRecDepth 20000

/-- 后天八卦位值（bit0 初爻、bit1 中爻、bit2 上爻；阳为 1）。 -/
def cxGuaVal : List (String × Nat) :=
  [("坎",2),("艮",4),("震",1),("巽",6),("离",5),("坤",0),("兑",3),("乾",7)]

/-- 卦位值。 -/
def cxVal (g : String) : Nat := ((cxGuaVal.filter (fun p => p.1 == g)).map (·.2)).headD 99

/-- 掩码→星名（八宅同表）。 -/
def cxMaskStar : List (Nat × String) :=
  [(0,"伏位"),(1,"祸害"),(2,"绝命"),(3,"天医"),(4,"生气"),(5,"六煞"),(6,"五鬼"),(7,"延年")]

/-- 掩码定星名。 -/
def cxMask (m : Nat) : String :=
  ((cxMaskStar.filter (fun p => p.1 == m)).map (·.2)).headD "?"

/-- 坐山与门（向）三爻异或定第一层星。 -/
def cxFirstStar (shan men : String) : String := cxMask (cxVal shan ^^^ cxVal men)

/-- 九星表：(星名, 别名, 五行, 吉凶)。 -/
def cxStarTable : List (String × String × String × String) :=
  [("生气","贪狼","木","吉"),("天医","巨门","土","吉"),
   ("延年","武曲","金","吉"),("伏位","辅弼","木","吉"),
   ("绝命","破军","金","凶"),("五鬼","廉贞","火","凶"),
   ("六煞","文曲","水","凶"),("祸害","禄存","土","凶")]

/-- 星名或别名（延年/武曲、贪狼……）→五行。 -/
def cxWx (s : String) : String :=
  ((cxStarTable.filter (fun r => r.1 == s || r.2.1 == s)).map (·.2.2.1)).headD "?"

/-- 星名或别名→吉凶。 -/
def cxJi (s : String) : Bool :=
  (((cxStarTable.filter (fun r => r.1 == s || r.2.1 == s)).map (·.2.2.2)).headD "凶") == "吉"

/-- 环首尾相接的相邻对：l[i] 与 l[i+1]（末位与首位）。 -/
def cxCycPairs (l : List String) : List (String × String) :=
  l.zip (l.drop 1 ++ [l.headD ""])

/-- 五行相生（木→火→土→金→水→木）。 -/
def cxSheng (w : String) : String :=
  let l := ["木","火","土","金","水"]
  l.getD ((((List.range 5).find? (fun i => l.getD i "" == w)).getD 99 + 1) % 5) ""

/-- 九星吉凶五行：木二土二金二火一水一，吉四凶四，八别名互异。 -/
theorem cx_stars :
    cxStarTable.length = 8 ∧
    (cxStarTable.map (fun r => r.2.1)).eraseDups.length = 8 ∧
    (cxStarTable.map (fun r => r.2.1)).all (fun a => cxWx a != "?") = true ∧
    (cxStarTable.filter (fun r => r.2.2.2 == "吉")).length = 4 ∧
    (cxStarTable.filter (fun r => r.2.2.2 == "凶")).length = 4 ∧
    (["木","土","金","火","水"].map (fun w =>
      (cxStarTable.filter (fun r => r.2.2.1 == w)).length)) = [2,2,2,1,1] ∧
    (cxStarTable.filter (fun r => r.2.2.2 == "吉")).map (fun r => r.2.1) =
      ["贪狼","巨门","武曲","辅弼"] ∧
    (cxStarTable.filter (fun r => r.2.2.2 == "凶")).map (fun r => r.2.1) =
      ["破军","廉贞","文曲","禄存"] := by
  decide

/-- 层数分类：一、二层静宅；三、四、五层动宅；六层以上变宅。 -/
def cxCengClass (n : Nat) : String :=
  if n ≤ 2 then "静宅" else if n ≤ 5 then "动宅" else "变宅"

/-- 层数三分类：1–2 静、3–5 动、6–12 变。 -/
theorem cx_ceng_class :
    ((List.range 12).map (fun i => cxCengClass (i + 1))) =
      ["静宅","静宅","动宅","动宅","动宅","变宅","变宅","变宅","变宅","变宅","变宅","变宅"] := by
  decide

/-- 第一层定星四例：坎山离向→延年；离向对震门→生气；乾宅巽向→祸害；巽向对艮门→绝命。 -/
theorem cx_first_layer :
    cxFirstStar "坎" "离" = "延年" ∧
    cxMask (cxVal "离" ^^^ cxVal "震") = "生气" ∧
    cxFirstStar "乾" "巽" = "祸害" ∧
    cxMask (cxVal "巽" ^^^ cxVal "艮") = "绝命" ∧
    cxFirstStar "坎" "离" = cxMask 7 := by
  decide

/-- 动宅五星环（星名；自延年起，五行相生）：延年(武曲)、六煞(文曲)、生气(贪狼)、五鬼(廉贞)、天医(巨门)。 -/
def cxDongCycle : List String := ["延年","六煞","生气","五鬼","天医"]

/-- 变宅八星环（星名；乾宅巽向例，五行相邻同类或相生）：
祸害(禄存)、天医(巨门)、绝命(破军)、延年(武曲)、六煞(文曲)、伏位(辅弼)、生气(贪狼)、五鬼(廉贞)。 -/
def cxBianCycle : List String := ["祸害","天医","绝命","延年","六煞","伏位","生气","五鬼"]

/-- 环中第 n 层之星（自 start 起，n 从 1 计）。 -/
def cxLayer (cyc : List String) (start : String) (n : Nat) : String :=
  let i := ((List.range cyc.length).find? (fun k => cyc.getD k "" == start)).getD 99
  cyc.getD ((i + n - 1) % cyc.length) ""

/-- 动宅取星：五星各一，八星去辅弼、禄存、破军。 -/
theorem cx_dong_stars :
    cxDongCycle.eraseDups.length = 5 ∧
    cxDongCycle.all (fun a => cxStarTable.any (fun r => r.1 == a)) = true ∧
    (["木","土","金","水","火"].map (fun w =>
      (cxDongCycle.filter (fun a => cxWx a == w)).length)) = [1,1,1,1,1] ∧
    (cxStarTable.map (fun r => r.1)).filter (fun a => !cxDongCycle.contains a) =
      ["伏位","绝命","祸害"] := by
  decide

/-- 动宅五星环五行相生，五层一周期（第六层复归第一层）。 -/
theorem cx_dong_cycle :
    cxDongCycle.map cxWx = ["金","水","木","火","土"] ∧
    (cxCycPairs cxDongCycle).all (fun p => cxSheng (cxWx p.1) == cxWx p.2) = true ∧
    (cxDongCycle.map cxWx).getD 4 "" = "土" ∧
    cxSheng "土" = "金" := by
  decide

/-- 动宅层表一（坎山离向五层）：延年金、文曲水、贪狼木、廉贞火、巨门土。 -/
theorem cx_dong_layers_a :
    ((List.range 5).map (fun k => cxLayer cxDongCycle "延年" (k + 1))) =
      ["延年","六煞","生气","五鬼","天医"] ∧
    ((List.range 5).map (fun k => cxWx (cxLayer cxDongCycle "延年" (k + 1)))) =
      ["金","水","木","火","土"] := by
  decide

/-- 动宅层表二（坎山离向开震门五层）：贪狼木、廉贞火、巨门土、延年金、文曲水。 -/
theorem cx_dong_layers_b :
    ((List.range 5).map (fun k => cxLayer cxDongCycle "生气" (k + 1))) =
      ["生气","五鬼","天医","延年","六煞"] ∧
    ((List.range 5).map (fun k => cxWx (cxLayer cxDongCycle "生气" (k + 1)))) =
      ["木","火","土","金","水"] := by
  decide

/-- 变宅八星环：八星各一，五行 土土金金水木木火，相邻同类或相生（含末首火生土）。 -/
theorem cx_bian_cycle :
    cxBianCycle.length = 8 ∧
    cxBianCycle.eraseDups.length = 8 ∧
    cxBianCycle.map cxWx = ["土","土","金","金","水","木","木","火"] ∧
    (cxCycPairs cxBianCycle).all (fun p =>
      cxWx p.1 == cxWx p.2 || cxSheng (cxWx p.1) == cxWx p.2) = true := by
  decide

/-- 变宅八星＝动宅五星＋第二组三星（辅弼、绝命、祸害）。 -/
theorem cx_bian_split :
    cxBianCycle.filter (fun a => !cxDongCycle.contains a) = ["祸害","绝命","伏位"] ∧
    (cxBianCycle.eraseDups ++ cxDongCycle.eraseDups).eraseDups.length = 8 := by
  decide

/-- 乾宅巽向九层表：祸害土、巨门土、绝命金、延年金、文曲水、辅弼木、贪狼木、廉贞火、祸害土。 -/
theorem cx_bian_nine :
    ((List.range 9).map (fun k => cxLayer cxBianCycle "祸害" (k + 1))) =
      ["祸害","天医","绝命","延年","六煞","伏位","生气","五鬼","祸害"] ∧
    ((List.range 9).map (fun k => cxWx (cxLayer cxBianCycle "祸害" (k + 1)))) =
      ["土","土","金","金","水","木","木","火","土"] ∧
    cxLayer cxBianCycle "祸害" 9 = cxLayer cxBianCycle "祸害" 1 := by
  decide

/-- 末层可用：吉星且与坐山相生（星生山或山生星）。 -/
def cxGoodLast (shanWx : String) (star : String) : Bool :=
  cxJi star && (cxSheng (cxWx star) == shanWx || cxSheng shanWx == cxWx star)

/-- 末层规则：坎山五层（震门例）末层文曲水凶，改四层延年金吉（金生水）；
坎山五层（离向例）末层巨门土虽吉而土克水不合；坎山五层各层唯延年、贪狼可作末层。 -/
theorem cx_last_layer :
    cxGoodLast "水" "六煞" = false ∧
    cxGoodLast "水" "延年" = true ∧
    cxGoodLast "水" "天医" = false ∧
    cxGoodLast "水" "生气" = true ∧
    cxGoodLast "水" "五鬼" = false ∧
    ((List.range 5).map (fun k => cxGoodLast "水" (cxLayer cxDongCycle "生气" (k + 1)))) =
      [true, false, false, true, false] ∧
    ((List.range 5).map (fun k => cxGoodLast "水" (cxLayer cxDongCycle "延年" (k + 1)))) =
      [true, false, true, false, false] := by
  decide

/-- 金先到之组：上爻阴四卦（坎震坤兑）延年金先到，上爻阳四卦（离巽乾艮）绝命金先到。 -/
theorem cx_jin_first :
    ((["坎","震","坤","兑","离","巽","乾","艮"]).filter (fun g => cxVal g / 4 % 2 == 0)) =
      ["坎","震","坤","兑"] ∧
    ((["坎","震","坤","兑","离","巽","乾","艮"]).filter (fun g => cxVal g / 4 % 2 == 1)) =
      ["离","巽","乾","艮"] ∧
    (cxGuaVal.filter (fun p => p.2 / 4 % 2 == 0)).length = 4 := by
  decide
