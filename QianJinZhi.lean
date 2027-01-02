/-!
# 阳宅千金指·基础篇起例（底本 b9_01《祖源风水阴阳宅千金指》「春·基础篇」）

底本：现代排印本《祖源风水阴阳宅千金指》（自序「乙酉年季秋于安阳」，作者自述 1964 年从
徐伯受学），PDF 98 页。春·基础篇（PDF 4–19）为起例硬表；夏为门主灶断案、秋为形煞、
冬为三合水法阴宅案例，断语不入模。

本模块钉死：
1. 干支数目（PDF 7）：天干数目＝9 −（干序 mod 5）、地支数目＝9 −（支序 mod 6）；
   五行数目 水一火二木三金四土五。
2. 三煞（PDF 6）：寅午戌火局煞亥子丑、申子辰水局煞巳午未、巳酉丑金局煞寅卯辰、
   亥卯未木局煞申酉戌——恰为「墓支后三支」。
3. 地天人三盘（PDF 7）：二十四山环每宫三山，首位地、中位天、末位人（＝位次 mod 3）。
4. 双山分金（PDF 8）：六条双山各四甲子，干取丙庚（本气支阳）或丁辛（本气支阴），
   支取本气支及其六冲；四甲子两两相对。
5. 九星化明五行（PDF 12）：一白亥水…九紫明火 九行。
6. 东西四命排宫法（PDF 13–14）：每宫十岁起乾（乾兑艮离坎坤震巽中，九宫逆退一位），
   余岁一宫一岁；男五变二；女九条变例恰为 6 − 宫（mod 9）。
   复算：岁数起宫 ≡ 三元甲子公式 男 (s+5) mod 9、女 (1−s) mod 9（0 记 9），
   2003 年男 51 岁→坤二、女 51 岁→巽四、女 28 岁→离九 与书例全合。
7. 三元九运：1864 起、20 年一运，2004 年起下元八运（与 `XuanKongFeiXing` 同源，此处只作年数核对）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

set_option maxRecDepth 50000

namespace QianJinZhi

/-- 十天干（甲乙丙丁戊己庚辛壬癸）。 -/
def qjGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 十二地支（子丑寅卯辰巳午未申酉戌亥）。 -/
def qjZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 天干数目：9 −（干序 mod 5）。 -/
def qjGanCount (i : Nat) : Nat := 9 - (i % 5)

/-- 地支数目：9 −（支序 mod 6）。 -/
def qjZhiCount (i : Nat) : Nat := 9 - (i % 6)

/-- 书 PDF 7 所印天干数目（甲乙丙丁戊／己庚辛壬癸）。 -/
def qjGanTable : List Nat := [9,8,7,6,5,9,8,7,6,5]

/-- 书 PDF 7 所印地支数目（子丑寅卯辰巳／午未申酉戌亥）。 -/
def qjZhiTable : List Nat := [9,8,7,6,5,4,9,8,7,6,5,4]

/-- 五行数目（水一火二木三金四土五）。 -/
def qjWuXingCount : List (String × Nat) := [("水",1),("火",2),("木",3),("金",4),("土",5)]

/-- 三合局：局名、三合三支、三煞三支（书 PDF 6）。 -/
def qjSanHe : List (String × List String × List String) :=
  [ ("火", ["寅","午","戌"], ["亥","子","丑"])
  , ("水", ["申","子","辰"], ["巳","午","未"])
  , ("金", ["巳","酉","丑"], ["寅","卯","辰"])
  , ("木", ["亥","卯","未"], ["申","酉","戌"]) ]

/-- 支序（子=0）。 -/
def qjZhiIdx (z : String) : Nat := qjZhi.idxOf z

/-- 三合局之墓支（三合三支中属四库者）。 -/
def qjMu (ju : List String) : String :=
  (ju.filter (fun z => qjZhiIdx z % 3 == 1)).headD ""

/-- 墓支后第 k 支（k=1,2,3）。 -/
def qjShaOf (mu : String) (k : Nat) : String :=
  qjZhi.getD ((qjZhiIdx mu + k) % 12) ""

/-- 二十四山环（壬子癸丑艮寅甲卯乙辰巽巳丙午丁未坤申庚酉辛戌乾亥）。 -/
def qjShan24 : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 二十四山之地天人层（位次 mod 3：0 地、1 天、2 人）。 -/
def qjCeng (i : Nat) : Nat := i % 3

/-- 层名。 -/
def qjCengName (i : Nat) : String :=
  match qjCeng i with
  | 0 => "地"
  | 1 => "天"
  | _ => "人"

/-- 书 PDF 7 所举八宫三山之地天人（宫首山、天元山、人元山）。 -/
def qjCengTable : List (String × String × String) :=
  [ ("戌","乾","亥"), ("壬","子","癸"), ("丑","艮","寅"), ("甲","卯","乙")
  , ("辰","巽","巳"), ("丙","午","丁"), ("未","坤","申"), ("庚","酉","辛") ]

/-- 六十甲子之数：干序 i mod 10、支序 i mod 12，共六十。 -/
def qjJiaZi60 : List (Nat × Nat) := (List.range 60).map (fun i => (i % 10, i % 12))

/-- 分金表：双山、本气支序、是否阳支、所取四甲子（干序, 支序）（书 PDF 8）。 -/
def qjFenJin : List (String × Nat × Bool × List (Nat × Nat)) :=
  [ ("乾亥", 11, false, [(3,5),(3,11),(7,5),(7,11)])
  , ("巽巳", 5,  false, [(3,5),(3,11),(7,5),(7,11)])
  , ("艮寅", 2,  true,  [(2,2),(2,8),(6,2),(6,8)])
  , ("坤申", 8,  true,  [(2,8),(2,2),(6,8),(6,2)])
  , ("壬子", 0,  true,  [(2,0),(2,6),(6,0),(6,6)])
  , ("丙午", 6,  true,  [(2,6),(2,0),(6,6),(6,0)]) ]

/-- 干支是否成六十甲子之一（干序与支序同奇偶）。 -/
def qjValidJiaZi (g b : Nat) : Bool := g < 10 && b < 12 && g % 2 == b % 2

/-- 支序之六冲（+6 模 12）。 -/
def qjChongIdx (b : Nat) : Nat := (b + 6) % 12

/-- 阳支序（子寅辰午申戌：偶数）。 -/
def qjYangZhiIdx (b : Nat) : Bool := b % 2 == 0

/-- 九星化明五行（书 PDF 12）：星数、物象。 -/
def qjMingWuXing : List (Nat × String) :=
  [ (1, "亥水"), (2, "恶煞土"), (3, "干木"), (4, "润木"), (5, "毒药土")
  , (6, "青铜金"), (7, "镜烈石金"), (8, "润土生石灰"), (9, "明火五鬼火") ]

/-- 东西四命排宫之九宫序：乾6 兑7 艮8 离9 坎1 坤2 震3 巽4 中5。 -/
def qjGongOrder : List Nat := [6,7,8,9,1,2,3,4,5]

/-- 岁数起宫：每宫十岁起乾，余岁一宫一岁（(s−1)/10 + (s−1) mod 10，模 9）。 -/
def qjAgeGong (s : Nat) : Nat :=
  qjGongOrder.getD ((((s - 1) / 10) + ((s - 1) % 10)) % 9) 0

/-- 男命：五变二。 -/
def qjMale (s : Nat) : Nat :=
  if qjAgeGong s == 5 then 2 else qjAgeGong s

/-- 女命九条变例（据书 PDF 14：二变四、四变二、一变五、五变一、三不动、六变九、九变六、七变八、八变七）。 -/
def qjNvBian (g : Nat) : Nat :=
  match g with
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | 4 => 2
  | 5 => 1
  | 6 => 9
  | 7 => 8
  | 8 => 7
  | _ => 6

/-- 女命：岁数起宫后依九条变例。 -/
def qjFemale (s : Nat) : Nat := qjNvBian (qjAgeGong s)

/-- 东四宫（坎1 震3 巽4 离9）、西四宫（坤2 乾6 兑7 艮8）。 -/
def qjEast (g : Nat) : Bool := g == 1 || g == 3 || g == 4 || g == 9

/-- 三元九运：1864 起、20 年一运，返回第几运。 -/
def qjYun (year : Nat) : Nat := ((year - 1864) / 20) + 1

/-- 天干数目表与公式全合。 -/
theorem qj_gan_count :
    (List.range 10).map qjGanCount = qjGanTable := by decide

/-- 地支数目表与公式全合。 -/
theorem qj_zhi_count :
    (List.range 12).map qjZhiCount = qjZhiTable := by decide

/-- 五行数目五行各一见、数 1–5。 -/
theorem qj_wuxing_count :
    qjWuXingCount.length = 5 ∧ qjWuXingCount.map (·.2) = [1,2,3,4,5] := by decide

/-- 三煞恰为墓支后三支：四局全合（火局墓戌→亥子丑，水局墓辰→巳午未，
    金局墓丑→寅卯辰，木局墓未→申酉戌）。 -/
theorem qj_sansha :
    qjSanHe.all (fun t =>
      let mu := qjMu t.2.1
      [qjShaOf mu 1, qjShaOf mu 2, qjShaOf mu 3] == t.2.2) = true := by decide

/-- 四局墓支：火戌、水辰、金丑、木未。 -/
theorem qj_mu :
    qjSanHe.map (fun t => qjMu t.2.1) = ["戌","辰","丑","未"] := by decide

/-- 每局三煞三支与三合三支不相交（互补之半）。 -/
theorem qj_sansha_disjoint :
    qjSanHe.all (fun t => t.2.2.all (fun z => !(t.2.1.contains z))) = true := by decide

/-- 二十四山环恰二十四、名各一见。 -/
theorem qj_shan24 :
    qjShan24.length = 24 ∧ qjShan24.eraseDups.length = 24 := by decide

/-- 某盘之二十四山（地 0／天 1／人 2）。 -/
def qjCengShan (k : Nat) : List String :=
  ((List.range 24).filter (fun i => qjCeng i == k)).map (fun i => qjShan24.getD i "")

/-- 地天人三盘各八山：地＝戌壬丑甲辰丙未庚（书 PDF 7 每宫首字）、
    天＝乾子艮卯巽午坤酉、人＝亥癸寅乙巳丁申辛（与书所举八宫三字全合）。 -/
theorem qj_ceng :
    qjCengShan 0 = ["壬","丑","甲","辰","丙","未","庚","戌"] ∧
    qjCengShan 1 = ["子","艮","卯","巽","午","坤","酉","乾"] ∧
    qjCengShan 2 = ["癸","寅","乙","巳","丁","申","辛","亥"] := by decide

/-- 三盘各八山。 -/
theorem qj_ceng_counts :
    ((List.range 24).filter (fun i => qjCeng i == 0)).length = 8 ∧
    ((List.range 24).filter (fun i => qjCeng i == 1)).length = 8 ∧
    ((List.range 24).filter (fun i => qjCeng i == 2)).length = 8 := by decide

/-- 六十甲子恰六十、互异，且每对干支同奇偶。 -/
theorem qj_jiazi_60 :
    qjJiaZi60.length = 60 ∧ qjJiaZi60.eraseDups.length = 60 ∧
    qjJiaZi60.all (fun p => qjValidJiaZi p.1 p.2) = true := by decide

/-- 分金：六条双山各四甲子，干属丙庚（本气支阳）或丁辛（本气支阴），
    支为本气支及其六冲；四甲子皆六十甲子之内。 -/
theorem qj_fenjin :
    qjFenJin.all (fun e =>
      let z := e.2.1
      let gs := if e.2.2.1 then [2,6] else [3,7]
      let zs := [z, qjChongIdx z]
      e.2.2.2.length = 4 &&
      e.2.2.2.all (fun p => gs.contains p.1 && zs.contains p.2 && qjValidJiaZi p.1 p.2) &&
      (e.2.2.2.filter (fun p => p.1 == gs.getD 0 0)).length = 2 &&
      (e.2.2.2.filter (fun p => p.2 == z)).length = 2) = true := by decide

/-- 分金之支皆阳（寅申子午）配丙庚、阴（巳亥）配丁辛，与「阳支配阳干」一致。 -/
theorem qj_fenjin_yinyang :
    qjFenJin.all (fun e => qjYangZhiIdx e.2.1 == e.2.2.1) = true := by decide

/-- 分金四甲子两两相对（每支与其冲俱见）。 -/
theorem qj_fenjin_duichong :
    qjFenJin.all (fun e => e.2.2.2.all (fun p => e.2.2.2.contains (p.1, qjChongIdx p.2))) = true := by
  decide

/-- 九星化明五行：九行，星数 1–9 各一见。 -/
theorem qj_ming_wuxing :
    qjMingWuXing.length = 9 ∧ qjMingWuXing.map (·.1) = [1,2,3,4,5,6,7,8,9] := by decide

/-- 岁数起宫 ≡ 三元甲子闭式：男命（s+5 mod 9，0 记 9，五变二）、女命（1−s mod 9，0 记 9），
    1–200 岁全合。 -/
theorem qj_agegong_closed :
    (List.range 200).all (fun i =>
      let s := i + 1
      let m := (s + 5) % 9
      let m9 := if m == 0 then 9 else m
      let m9 := if m9 == 5 then 2 else m9
      let f := (9 + 1 - (s % 9)) % 9
      let f9 := if f == 0 then 9 else f
      qjMale s == m9 && qjFemale s == f9) = true := by decide

/-- 女命九条变例恰为「六减宫」（mod 9，0 记 9）。 -/
theorem qj_nvbian :
    (List.range 9).all (fun i =>
      let g := i + 1
      let r := (6 + 9 - g) % 9
      qjNvBian g == (if r == 0 then 9 else r)) = true := by decide

/-- 书 PDF 14 三例：2003 年男 51 岁→坤二、女 51 岁→巽四、女 28 岁→离九。 -/
theorem qj_examples :
    qjAgeGong 51 = 2 ∧ qjMale 51 = 2 ∧ qjFemale 51 = 4 ∧
    qjAgeGong 28 = 6 ∧ qjFemale 28 = 9 := by decide

/-- 东西四命：坤二属西四、巽四属东四、离九属东四（书例三判）。 -/
theorem qj_east_west :
    !(qjEast (qjMale 51)) ∧ qjEast (qjFemale 51) ∧ qjEast (qjFemale 28) := by decide

/-- 东四宫 4 个、西四宫 4 个，合九宫无遗。 -/
theorem qj_east_count :
    ((List.range 9).filter (fun i => qjEast (i+1))).length = 4 ∧
    ((List.range 9).filter (fun i => !(qjEast (i+1)))).length = 5 := by decide

/-- 三元九运：2004 年为第八运（1864 起、20 年一运），八运管 2004–2023。 -/
theorem qj_yun_2004 :
    qjYun 1864 = 1 ∧ qjYun 2004 = 8 ∧ qjYun 2023 = 8 ∧ qjYun 2024 = 9 := by decide

end QianJinZhi
