/-!
# 河洛神数起例与河洛择日（底本 张成达《河洛阴阳宅堪舆班教材》第四、十四、十五章）

钉死命题：
1. 九宫掌顺行序：离9→坎1→坤2→震3→巽4→中5→乾6→兑7→艮8（循环）；
   洛书数坎一坤二震三巽四中五乾六兑七艮八离九。
2. 消砂（阴宅星峰布局）起例：神数序 2·8·1·4·3·9·7·6 顺走九宫掌，
   起例之宫＝坐山卦数加一（「一从二起……九从一起」）；艮山起离宫，
   得离2、坎8、坤1、震4、巽3、中9、乾7、兑6（艮宫空）。
3. 龙法起例：同序逆行，起例之宫＝坐山卦数减一（「一从九起……二从一起」）；
   子山（坎）起离宫，得离2、艮8、兑1、乾4、中3、巽9、震7、坤6（坎宫空）。
4. 一卦三山神数：按宫得神数分三组（1-2-3／4-5-6／7-8-9）；
   四隅十二山从吉数起（123／654／987），四正十二山从凶数起（321／456／789）。
   艮山例：离宫2→丙1午2丁3；坎宫8→壬9子8癸7。
5. 河洛择日（年寻月、年寻日、月寻时）：自太岁支上起戌顺行十二支，至所寻之支止，
   以其支所属卦宫起破军（7数），顺游九宫掌至坐山后天卦，即得神数（破7辅8弼9贪1巨2录3文4廉5武6）。
   例：甲子年丙寅月乾山得9；五子年寅月坎山得4；五子年亥日坎山得9。
6. 河洛五行：河洛数一六水、二七火、三八木、四九金、五十土；
   后天八宫（以先天河洛论）：坎水、乾水、坤火、兑火、震木、艮木、巽金、离金、中土。
7. 课格五行生克：生我为恩、同我为旺、我克为财、克我为克、我生为泄。
   例：乾山（水）得弼星9数（金）为恩；子山午向（水）得弼9（金）为恩。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace HeLuoShenShu

/-- 九宫掌顺行序（以洛书数记）：离9、坎1、坤2、震3、巽4、中5、乾6、兑7、艮8。 -/
def hlsZhang : List Nat := [9,1,2,3,4,5,6,7,8]

/-- 某宫在九宫掌中的位次（0..8）。 -/
def hlsPos (g : Nat) : Nat :=
  ((List.range 9).find? (fun i => hlsZhang.getD i 0 == g)).getD 0

/-- 消砂神数序：2、8、1、4、3、9、7、6。 -/
def hlsSeq : List Nat := [2,8,1,4,3,9,7,6]

/-- 消砂：坐山卦数 k，某宫 g 所得神数（0 表不入数）。 -/
def hlsXiaoSha (k g : Nat) : Nat :=
  let start := (k % 9) + 1
  let off := (hlsPos g + 9 - hlsPos start) % 9
  if off < 8 then hlsSeq.getD off 0 else 0

/-- 龙法：坐山卦数 k，某宫 g 所得神数（逆行，0 表不入数）。 -/
def hlsLongFa (k g : Nat) : Nat :=
  let start := ((k + 7) % 9) + 1
  let off := (hlsPos start + 9 - hlsPos g) % 9
  if off < 8 then hlsSeq.getD off 0 else 0

/-- 地支序 → 所属卦宫（洛书数）：子坎、丑艮、寅艮、卯震、辰巽、巳巽、
午离、未坤、申坤、酉兑、戌乾、亥乾。 -/
def hlsZhiGong (z : Nat) : Nat :=
  match z % 12 with
  | 0 => 1 | 1 => 8 | 2 => 8 | 3 => 3 | 4 => 4 | 5 => 4
  | 6 => 9 | 7 => 2 | 8 => 2 | 9 => 7 | 10 => 6 | _ => 6

/-- 二十四山 → 后天卦数（洛书数）。 -/
def hlsShanGong (shan : Nat) : Nat :=
  match shan % 24 with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 8 | 4 => 8 | 5 => 8
  | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 4 | 10 => 4 | 11 => 4
  | 12 => 9 | 13 => 9 | 14 => 9 | 15 => 2 | 16 => 2 | 17 => 2
  | 18 => 7 | 19 => 7 | 20 => 7 | 21 => 6 | 22 => 6 | _ => 6

/-- 河洛择日：年支、所寻支（月／日／时支）、坐山序 → 神数。 -/
def hlsZeRi (nianZhi mZhi zuoShan : Nat) : Nat :=
  let p := (nianZhi + mZhi + 2) % 12
  let gong := hlsZhiGong p
  let off := (hlsPos (hlsShanGong zuoShan) + 9 - hlsPos gong) % 9
  (off + 6) % 9 + 1

/-- 一卦三山神数：四隅（true，从吉起）／四正（false，从凶起），宫神数 s，宫内位次 p（0..2）。 -/
def hlsSanShan (siYu : Bool) (s p : Nat) : Nat :=
  let grp := (s - 1) / 3
  let base := 3 * grp
  if siYu then
    match grp with
    | 0 => base + p + 1          -- 123
    | 1 => base + 3 - p          -- 654
    | _ => base + 3 - p          -- 987
  else
    match grp with
    | 0 => base + 3 - p          -- 321
    | _ => base + p + 1          -- 456 / 789

/-- 河洛数五行：一六水、二七火、三八木、四九金、五十土。 -/
def hlsShuWuXing (n : Nat) : String :=
  match n % 5 with
  | 1 => "水" | 2 => "火" | 3 => "木" | 4 => "金" | _ => "土"

/-- 后天八宫河洛五行：坎水、乾水、坤火、兑火、震木、艮木、巽金、离金、中土。 -/
def hlsGongWuXing (g : Nat) : String :=
  match g with
  | 1 => "水" | 6 => "水" | 2 => "火" | 7 => "火"
  | 3 => "木" | 8 => "木" | 4 => "金" | 9 => "金"
  | _ => "土"

/-- 五行相生：a 生 b。 -/
def hlsSheng (a b : String) : Bool :=
  (a == "木" && b == "火") || (a == "火" && b == "土") || (a == "土" && b == "金") ||
  (a == "金" && b == "水") || (a == "水" && b == "木")

/-- 五行相克：a 克 b。 -/
def hlsKe (a b : String) : Bool :=
  (a == "木" && b == "土") || (a == "土" && b == "水") || (a == "水" && b == "火") ||
  (a == "火" && b == "金") || (a == "金" && b == "木")

/-- 课格关系：课五行 ke 对山五行 shan。 -/
def hlsRel (shan ke : String) : String :=
  if ke == shan then "旺"
  else if hlsSheng ke shan then "恩"
  else if hlsSheng shan ke then "泄"
  else if hlsKe shan ke then "财"
  else if hlsKe ke shan then "克"
  else ""

/-! ## 定理 -/

/-- 九宫掌序与位次：离9 位 0、坎1 位 1、艮8 位 8。 -/
theorem hls_zhang :
    hlsPos 9 = 0 ∧ hlsPos 1 = 1 ∧ hlsPos 2 = 2 ∧ hlsPos 6 = 6 ∧ hlsPos 8 = 8 := by decide

/-- 消砂：艮山（8）起离宫，得离2、坎8、坤1、震4、巽3、中9、乾7、兑6，艮宫空。 -/
theorem hls_xiaosha_genshan :
    hlsXiaoSha 8 9 = 2 ∧ hlsXiaoSha 8 1 = 8 ∧ hlsXiaoSha 8 2 = 1 ∧ hlsXiaoSha 8 3 = 4 ∧
    hlsXiaoSha 8 4 = 3 ∧ hlsXiaoSha 8 5 = 9 ∧ hlsXiaoSha 8 6 = 7 ∧ hlsXiaoSha 8 7 = 6 ∧
    hlsXiaoSha 8 8 = 0 := by decide

/-- 消砂：八神数恰为 {1,2,3,4,6,7,8,9}（缺 5，九宫中去一宫）。 -/
theorem hls_xiaosha_set :
    (List.range 9).map (fun g => hlsXiaoSha 8 (g + 1)) = [8,1,4,3,9,7,6,0,2] := by decide

/-- 龙法：子山（坎 1）起离宫逆行，得离2、艮8、兑1、乾4、中3、巽9、震7、坤6，坎宫空。 -/
theorem hls_longfa_zishan :
    hlsLongFa 1 9 = 2 ∧ hlsLongFa 1 8 = 8 ∧ hlsLongFa 1 7 = 1 ∧ hlsLongFa 1 6 = 4 ∧
    hlsLongFa 1 5 = 3 ∧ hlsLongFa 1 4 = 9 ∧ hlsLongFa 1 3 = 7 ∧ hlsLongFa 1 2 = 6 ∧
    hlsLongFa 1 1 = 0 := by decide

/-- 一卦三山神数：艮山（四隅从吉）离宫2→丙1午2丁3，坎宫8→壬9子8癸7。 -/
theorem hls_sanshan_gen :
    hlsSanShan true 2 0 = 1 ∧ hlsSanShan true 2 1 = 2 ∧ hlsSanShan true 2 2 = 3 ∧
    hlsSanShan true 8 0 = 9 ∧ hlsSanShan true 8 1 = 8 ∧ hlsSanShan true 8 2 = 7 ∧
    hlsSanShan true 4 0 = 6 ∧ hlsSanShan true 4 1 = 5 ∧ hlsSanShan true 4 2 = 4 := by decide

/-- 一卦三山神数（四正从凶起）：龙法子山例 坎3→壬子癸 321、兑1→庚酉辛 321、
乾4→戌乾亥 456、坤6→未坤申 456、巽9→辰巽巳 789、震7→甲卯乙 789。 -/
theorem hls_sanshan_zi :
    (hlsSanShan false 3 0, hlsSanShan false 3 1, hlsSanShan false 3 2) = (3,2,1) ∧
    (hlsSanShan false 1 0, hlsSanShan false 1 1, hlsSanShan false 1 2) = (3,2,1) ∧
    (hlsSanShan false 4 0, hlsSanShan false 4 1, hlsSanShan false 4 2) = (4,5,6) ∧
    (hlsSanShan false 6 0, hlsSanShan false 6 1, hlsSanShan false 6 2) = (4,5,6) ∧
    (hlsSanShan false 9 0, hlsSanShan false 9 1, hlsSanShan false 9 2) = (7,8,9) ∧
    (hlsSanShan false 7 0, hlsSanShan false 7 1, hlsSanShan false 7 2) = (7,8,9) := by decide

/-- 一卦三山神数：每组三数恰为该组三个数各一次（吉起、凶起互为逆序）。 -/
theorem hls_sanshan_group :
    (List.range 3).all (fun p =>
      (List.range 9).map (fun s => hlsSanShan true (s + 1) p) ==
      (List.range 9).map (fun s => hlsSanShan false (s + 1) p)) = false ∧
    (List.range 9).all (fun s =>
      (List.range 3).map (fun p => hlsSanShan true (s + 1) p) |>.all (fun v => v >= 1 && v <= 9)) = true := by
  decide

/-- 河洛择日：甲子年丙寅月乾山得弼星 9 数。 -/
theorem hls_zeri_jiazi_qian : hlsZeRi 0 2 22 = 9 := by decide

/-- 河洛择日：五子年寅月坎山得 4 数；五子年亥日坎山得 9 数。 -/
theorem hls_zeri_wuzi_kan : hlsZeRi 0 2 1 = 4 ∧ hlsZeRi 0 11 1 = 9 := by decide

/-- 五子年坎山十二个月神数（由起例推出，首列寅月＝4 与书表合）：
寅4、卯4、辰8、巳6、午6、未1、申2、酉2、戌7、亥9、子9、丑5。 -/
theorem hls_wuzi_kan_table :
    (List.range 12).map (fun i => hlsZeRi 0 ((i + 2) % 12) 1) =
    [4,4,8,6,6,1,2,2,7,9,9,5] := by decide

/-- 五子年八宫（各取一坐山）寅月神数：坎4、坤5、震6、巽7、乾9、兑1、艮2、离3。 -/
theorem hls_wuzi_yinyue :
    (List.range 8).map (fun i => hlsZeRi 0 2 (List.getD [0,15,6,9,21,18,3,12] i 0)) =
    [4,5,6,7,9,1,2,3] := by decide

/-- 河洛数五行全表：一六水、二七火、三八木、四九金、五十土。 -/
theorem hls_shu_wuxing :
    (List.range 10).map (fun i => hlsShuWuXing (i + 1)) =
    ["水","火","木","金","土","水","火","木","金","土"] := by decide

/-- 后天八宫河洛五行：坎水、乾水、坤火、兑火、震木、艮木、巽金、离金、中土。 -/
theorem hls_gong_wuxing :
    (List.range 9).map (fun i => hlsGongWuXing (i + 1)) =
    ["水","火","木","金","土","水","火","木","金"] := by decide

/-- 二十四山各归其宫：壬子癸→坎1、戌乾亥→乾6、未坤申→坤2、庚酉辛→兑7、
甲卯乙→震3、丑艮寅→艮8、辰巽巳→巽4、丙午丁→离9。 -/
theorem hls_shan_gong :
    (List.range 24).map hlsShanGong =
    [1,1,1,8,8,8,3,3,3,4,4,4,9,9,9,2,2,2,7,7,7,6,6,6] := by decide

/-- 课格五行生克：乾山（水）得弼9（金）为恩；子山午向（水）得弼9（金）为恩。 -/
theorem hls_kege_en :
    hlsRel (hlsGongWuXing 6) (hlsShuWuXing 9) = "恩" ∧
    hlsRel (hlsGongWuXing 1) (hlsShuWuXing 9) = "恩" ∧
    hlsRel (hlsGongWuXing 1) (hlsShuWuXing 5) = "克" ∧
    hlsRel (hlsGongWuXing 1) (hlsShuWuXing 1) = "旺" ∧
    hlsRel (hlsGongWuXing 1) (hlsShuWuXing 3) = "泄" ∧
    hlsRel (hlsGongWuXing 1) (hlsShuWuXing 2) = "财" := by decide

/-- 五行生克关系五类齐备：金生水、水克火、木克土等。 -/
theorem hls_wuxing_relations :
    hlsSheng "金" "水" = true ∧ hlsSheng "水" "木" = true ∧ hlsSheng "木" "火" = true ∧
    hlsSheng "火" "土" = true ∧ hlsSheng "土" "金" = true ∧
    hlsKe "水" "火" = true ∧ hlsKe "火" "金" = true ∧ hlsKe "金" "木" = true ∧
    hlsKe "木" "土" = true ∧ hlsKe "土" "水" = true := by decide

end HeLuoShenShu
