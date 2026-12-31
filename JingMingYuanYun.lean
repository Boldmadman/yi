/-!
# 增订阳宅井明：河图层数、三元九运、小运五子

底本：同治丙寅（1866）刻本《增订阳宅井明》卷三（河图层数、山水元运分敷、河图先天小运）。

钉死命题：
1. 二十四山序：壬子癸／丑艮寅／甲卯乙／辰巽巳／丙午丁／未坤申／庚酉辛／戌乾亥。
2. 河图层数所用「山五行」取正五行：亥壬子癸水（4山）、巳丙午丁火（4山）、
   寅甲卯乙巽木（5山）、申庚酉辛乾金（5山）、坤艮辰戌丑未土（6山），合 24 山。
3. 层五行：一层水、二层火、三层木、四层金、五层土，六至十层「亦与一二三四五一例」循环。
4. 层数断总则（原文）：「层生宅与比和俱兴旺，所克者亦美中不足，宅生层有丁无财，
   宅克层有财无丁，若层克宅山必主大凶」。
5. 三元九运：一运山坎1水离9、二运山坤2水艮8、三运山震3水兑7、四运山巽4水乾6、
   五运中五寄坤艮（山坤2水艮8）、六运山乾6水巽4、七运山兑7水震3、八运山艮8水坤2、
   九运山离9水坎1——即「水卦＝十减山卦」，且每运管二十年。
6. 小运五子：甲子水、丙子火、戊子木、庚子金、壬子土，各管十二年，六十年一周。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace JingMingYuanYun

/-- 二十四山序（自壬起顺行）。 -/
def jmShan : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 河图层数所用山五行（正五行）。 -/
def jmShanWuXing (i : Nat) : String :=
  match i % 24 with
  | 0 => "水" | 1 => "水" | 2 => "水" | 23 => "水"
  | 11 => "火" | 12 => "火" | 13 => "火" | 14 => "火"
  | 5 => "木" | 6 => "木" | 7 => "木" | 8 => "木" | 10 => "木"
  | 17 => "金" | 18 => "金" | 19 => "金" | 20 => "金" | 22 => "金"
  | 3 => "土" | 4 => "土" | 9 => "土" | 15 => "土" | 16 => "土" | 21 => "土"
  | _ => "?"

/-- 层五行：一水二火三木四金五土，循环。 -/
def jmCengWuXing (n : Nat) : String :=
  match (n - 1) % 5 with
  | 0 => "水" | 1 => "火" | 2 => "木" | 3 => "金" | _ => "土"

/-- 五行相生。 -/
def jmSheng (a b : String) : Bool :=
  (a == "木" && b == "火") || (a == "火" && b == "土") || (a == "土" && b == "金") ||
  (a == "金" && b == "水") || (a == "水" && b == "木")

/-- 五行相克。 -/
def jmKe (a b : String) : Bool :=
  (a == "木" && b == "土") || (a == "土" && b == "水") || (a == "水" && b == "火") ||
  (a == "火" && b == "金") || (a == "金" && b == "木")

/-- 河图层数断：宅山五行 a、层数 n → 断语。 -/
def jmCengDuan (a : String) (n : Nat) : String :=
  let b := jmCengWuXing n
  if b == a then "兴旺"
  else if jmSheng b a then "兴旺"
  else if jmKe a b then "有财无丁"
  else if jmSheng a b then "有丁无财"
  else "大凶"

/-- 一运至九运所管山卦（洛书数；五运寄坤）。 -/
def jmYunGua (n : Nat) : Nat :=
  let k := (n - 1) % 9 + 1
  if k == 5 then 2 else k

/-- 一运至九运所管水卦＝十减山卦。 -/
def jmYunShuiGua (n : Nat) : Nat := 10 - jmYunGua n

/-- 卦→三山（山序）：1坎壬子癸、2坤未坤申、3震甲卯乙、4巽辰巽巳、
6乾戌乾亥、7兑庚酉辛、8艮丑艮寅、9离丙午丁。 -/
def jmGuaShan (g : Nat) : List Nat :=
  match g with
  | 1 => [0,1,2] | 2 => [15,16,17] | 3 => [6,7,8] | 4 => [9,10,11]
  | 6 => [21,22,23] | 7 => [18,19,20] | 8 => [3,4,5] | 9 => [12,13,14]
  | _ => []

/-- 小运五子：甲子水、丙子火、戊子木、庚子金、壬子土。 -/
def jmXiaoYun (k : Nat) : String :=
  match k % 5 with
  | 0 => "水" | 1 => "火" | 2 => "木" | 3 => "金" | _ => "土"

/-- 二十四山正五行：水4（亥壬子癸）、火4（巳丙午丁）、木5（寅甲卯乙巽）、
金5（申庚酉辛乾）、土6（坤艮辰戌丑未）。 -/
theorem jm_shan_wuxing :
    (List.range 24).map jmShanWuXing =
    ["水","水","水","土","土","木","木","木","木","土","木","火",
     "火","火","火","土","土","金","金","金","金","土","金","水"] := by decide

/-- 山五行分组计数：水4、火4、木5、金5、土6，合 24 山。 -/
theorem jm_shan_wuxing_counts :
    ((List.range 24).map jmShanWuXing).count "水" = 4 ∧
    ((List.range 24).map jmShanWuXing).count "火" = 4 ∧
    ((List.range 24).map jmShanWuXing).count "木" = 5 ∧
    ((List.range 24).map jmShanWuXing).count "金" = 5 ∧
    ((List.range 24).map jmShanWuXing).count "土" = 6 := by decide

/-- 层五行十层一循环：水火木金土、水火木金土。 -/
theorem jm_ceng_cycle :
    (List.range 10).map (fun i => jmCengWuXing (i + 1)) =
    ["水","火","木","金","土","水","火","木","金","土"] := by decide

/-- 六至十层与一至五层同断（层五行周期为五）。 -/
theorem jm_ceng_period :
    (List.range 5).all (fun i => jmCengWuXing (i + 6) == jmCengWuXing (i + 1)) = true := by decide

/-- 水山五层断：比和（书中有例外，见下条）／宅克层有财无丁／宅生层有丁无财／
层生宅兴旺／层克宅大凶。 -/
theorem jm_duan_shui :
    (List.range 5).map (fun i => jmCengDuan "水" (i + 1)) =
    ["兴旺","有财无丁","有丁无财","兴旺","大凶"] := by decide

/-- 火山五层断：层克宅大凶／比和（书中有例外）／层生宅兴旺／宅克层有财无丁／
宅生层有丁无财。 -/
theorem jm_duan_huo :
    (List.range 5).map (fun i => jmCengDuan "火" (i + 1)) =
    ["大凶","兴旺","兴旺","有财无丁","有丁无财"] := by decide

/-- 木山五层断：层生宅兴旺／宅生层有丁无财／比和兴旺／层克宅大凶／宅克层有财无丁。 -/
theorem jm_duan_mu :
    (List.range 5).map (fun i => jmCengDuan "木" (i + 1)) =
    ["兴旺","有丁无财","兴旺","大凶","有财无丁"] := by decide

/-- 金山五层断：宅生层有丁无财／层克宅大凶／宅克层有财无丁／比和兴旺／层生宅兴旺。 -/
theorem jm_duan_jin :
    (List.range 5).map (fun i => jmCengDuan "金" (i + 1)) =
    ["有丁无财","大凶","有财无丁","兴旺","兴旺"] := by decide

/-- 土山五层断：宅克层有财无丁／层生宅兴旺／层克宅大凶／宅生层有丁无财／比和兴旺。 -/
theorem jm_duan_tu :
    (List.range 5).map (fun i => jmCengDuan "土" (i + 1)) =
    ["有财无丁","兴旺","大凶","有丁无财","兴旺"] := by decide

/-- 二十五格中「比和」五格：总则一律作兴旺，而书中水山一层、火山二层两处比和
反主凶（「见水出人游荡不聚财」「性猛烈孤寡财不旺防回禄」），为体例之例外。 -/
theorem jm_bihie_five :
    jmCengDuan "水" 1 = "兴旺" ∧ jmCengDuan "火" 2 = "兴旺" ∧
    jmCengDuan "木" 3 = "兴旺" ∧ jmCengDuan "金" 4 = "兴旺" ∧
    jmCengDuan "土" 5 = "兴旺" ∧
    jmCengWuXing 1 = "水" ∧ jmCengWuXing 2 = "火" ∧
    jmCengWuXing 3 = "木" ∧ jmCengWuXing 4 = "金" ∧ jmCengWuXing 5 = "土" := by decide

/-- 三元九运山卦：1,2,3,4,2(五寄坤),6,7,8,9。 -/
theorem jm_yun_shan_gua :
    (List.range 9).map (fun i => jmYunGua (i + 1)) = [1,2,3,4,2,6,7,8,9] := by decide

/-- 三元九运水卦：9,8,7,6,8,4,3,2,1，与山卦相加恒为十。 -/
theorem jm_yun_shui_gua :
    (List.range 9).map (fun i => jmYunShuiGua (i + 1)) = [9,8,7,6,8,4,3,2,1] ∧
    (List.range 9).all (fun i => jmYunGua (i + 1) + jmYunShuiGua (i + 1) == 10) = true := by decide

/-- 九运管山：一运壬子癸、二运未坤申、三运甲卯乙、四运辰巽巳、五运未坤申（寄坤）、
六运戌乾亥、七运庚酉辛、八运丑艮寅、九运丙午丁。 -/
theorem jm_yun_guan_shan :
    (List.range 9).map (fun i => jmGuaShan (jmYunGua (i + 1))) =
    [[0,1,2],[15,16,17],[6,7,8],[9,10,11],[15,16,17],
     [21,22,23],[18,19,20],[3,4,5],[12,13,14]] := by decide

/-- 九运管水：一运丙午丁、二运丑艮寅、三运庚酉辛、四运戌乾亥、五运丑艮寅（寄艮）、
六运辰巽巳、七运甲卯乙、八运未坤申、九运壬子癸。 -/
theorem jm_yun_guan_shui :
    (List.range 9).map (fun i => jmGuaShan (jmYunShuiGua (i + 1))) =
    [[12,13,14],[3,4,5],[18,19,20],[21,22,23],[3,4,5],
     [9,10,11],[6,7,8],[15,16,17],[0,1,2]] := by decide

/-- 八宫三山合 24 山，不重不漏（五运寄坤故九运所列山重复坤三山）。 -/
theorem jm_bagong_sanshan :
    ([1,2,3,4,6,7,8,9].map jmGuaShan).flatten =
      [0,1,2,15,16,17,6,7,8,9,10,11,21,22,23,18,19,20,3,4,5,12,13,14] ∧
    (List.range 24).all (fun i => (([1,2,3,4,6,7,8,9].map jmGuaShan).flatten.count i) == 1) = true := by decide

/-- 小运纪年：第 y 年（自甲子起）所值五行。 -/
def jmXiaoYunYear (y : Nat) : String := jmXiaoYun (y / 12)

/-- 小运五子：水火木金土，各管十二年，六十年一周。 -/
theorem jm_xiaoyun :
    (List.range 5).map jmXiaoYun = ["水","火","木","金","土"] ∧
    (List.range 60).all (fun y => jmXiaoYunYear y == jmXiaoYun (y / 12)) = true ∧
    (List.range 60).countP (fun y => jmXiaoYunYear y == "水") = 12 ∧
    jmXiaoYunYear 60 = jmXiaoYunYear 0 := by decide

end JingMingYuanYun
