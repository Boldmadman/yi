/-!
# 阳宅修方吉凶诀（底本 韦旭华、陈泰达《阳宅修方吉凶诀》，香港 ISBN 962-8404-07-5）

钉死命题（均有书中起例／表为证，断辞不入模）：
1. 五虎遁：年干定正月月干（甲己丙寅、乙庚戊寅、丙辛庚寅、丁壬壬寅、戊癸甲寅），
   逐月顺推十二个月干支；正月建寅。
2. 戊己都天煞五局：由五虎遁中天干为戊、己之月定方——
   甲己年辰巳（三、四月）、乙庚年寅卯子丑（正、二、十一、十二月）、
   丙辛年戌亥（九、十月）、丁壬年申酉（七、八月）、戊癸年午未（五、六月）。
3. 神煞月建五行：正二木、四五火、七八金、十十一水、三六九十二土（四季土）。
4. 制煞六法（干犯干制、支犯支制、三合犯三合制、纳音犯纳音制、坐宫犯坐宫制、飞宫犯飞宫制）
   与化煞三法（食神子孙局、比肩同类局、禄马贵人）。
5. 煞五行制克：金煞用火、木煞用金、火煞用水、土煞用木、水煞用土。
6. 泊宫生旺休囚（煞属木例）：震巽得令、坎为扶、乾兑受制、离为泄气、坤艮中为财帛。
7. 驿马（申子辰在寅、寅午戌在申、巳酉丑在亥、亥卯未在巳）与炙退＝驿马前一位（甲子年卯）。
8. 天官符：甲子年在亥。
9. 羊刃＝禄前一位（甲山卯、庚山酉），飞刃＝羊刃之冲（甲山酉）。
10. 金神：甲己年午未为天金神（午未天干为庚辛），丙辛年午未为地金神（午未纳音为金，
    甲午乙未沙中金）。
11. 六十甲子修方图：十二宫月序固定（辰宫正月、巳二月……卯十二月），
    宫干支即该年五虎遁月干支中地支与宫支相应者（甲子辰宫戊辰、乙丑辰宫辛巳、
    丙寅辰宫甲午、庚午辰宫丙戌）。
12. 十二太岁神煞环（太岁、太阳、丧门、太阴、官符、死符、岁破、龙德、白虎、福德、吊客、病符）
    与太阳＝太岁＋1（甲子太阳丑、乙丑太阳寅），安床取太阳三合三方（丑年巳酉丑、寅年寅午戌）。
13. 重加真太岁例：辛卯、乙酉。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace XiuFangJiXiong

/-- 天干：0 甲 1 乙 2 丙 3 丁 4 戊 5 己 6 庚 7 辛 8 壬 9 癸。 -/
def xfjGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 地支：0 子 1 丑 2 寅 3 卯 4 辰 5 巳 6 午 7 未 8 申 9 酉 10 戌 11 亥。 -/
def xfjZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 五虎遁：年干定正月（建寅）月干。甲己→丙，乙庚→戊，丙辛→庚，丁壬→壬，戊癸→甲。 -/
def xfjZhengYueGan (yg : Nat) : Nat := (2 * (yg % 5) + 2) % 10

/-- 五虎遁月干：年干 yg，月序 m（1..12）。 -/
def xfjYueGan (yg m : Nat) : Nat := (xfjZhengYueGan yg + m - 1) % 10

/-- 月支：正月建寅（2），顺推。 -/
def xfjYueZhi (m : Nat) : Nat := (m + 1) % 12

/-- 某年十二个月中天干为戊（4）或己（5）的月份序号表。 -/
def xfjDuTianMonths (yg : Nat) : List Nat :=
  (List.range 12).map (· + 1) |>.filter (fun m => xfjYueGan yg m == 4 || xfjYueGan yg m == 5)

/-- 某年十二个月中天干为戊或己的月支（即戊己都天煞方位）。 -/
def xfjDuTianZhi (yg : Nat) : List Nat := (xfjDuTianMonths yg).map xfjYueZhi

/-- 神煞月建五行（书第三章）：正二木、四五火、七八金、十十一水、三六九十二土。 -/
def xfjYueWuXing (m : Nat) : String :=
  match m with
  | 1 => "木" | 2 => "木" | 3 => "土" | 4 => "火" | 5 => "火" | 6 => "土"
  | 7 => "金" | 8 => "金" | 9 => "土" | 10 => "水" | 11 => "水" | 12 => "土"
  | _ => ""

/-- 制煞六法（书第三章）。 -/
def xfjZhiShaLiuFa : List String :=
  ["干犯干制", "支犯支制", "三合犯三合制", "纳音犯纳音制", "坐宫犯坐宫制", "飞宫犯飞宫制"]

/-- 化煞三法（书第三章）。 -/
def xfjHuaShaSanFa : List String := ["食神子孙局", "比肩同类局", "禄马贵人"]

/-- 煞五行制克：取克制该煞之五行（金煞火制、木煞金制、火煞水制、土煞木制、水煞土制）。 -/
def xfjKeSha (sha : String) : String :=
  match sha with
  | "金" => "火" | "木" => "金" | "火" => "水" | "土" => "木" | "水" => "土"
  | _ => ""

/-- 泊宫生旺休囚（煞属木例，宫数 1 坎 2 坤 3 震 4 巽 5 中 6 乾 7 兑 8 艮 9 离）。 -/
def xfjMuShaBoGong (gong : Nat) : String :=
  match gong with
  | 3 => "得令" | 4 => "得令" | 1 => "扶" | 6 => "受制" | 7 => "受制"
  | 9 => "泄气" | 2 => "财帛" | 8 => "财帛" | 5 => "财帛"
  | _ => ""

/-- 驿马：申子辰在寅、寅午戌在申、巳酉丑在亥、亥卯未在巳。 -/
def xfjYiMa (zhi : Nat) : Nat :=
  match zhi % 12 with
  | 8 => 2 | 0 => 2 | 4 => 2
  | 2 => 8 | 6 => 8 | 10 => 8
  | 5 => 11 | 9 => 11 | 1 => 11
  | _ => 5

/-- 炙退＝驿马前一位。 -/
def xfjZhiTui (zhi : Nat) : Nat := (xfjYiMa zhi + 1) % 12

/-- 天官符（按年支三合组；书仅举甲子年在亥，余三组依三合推，见疑点清单）。 -/
def xfjTianGuanFu (zhi : Nat) : Nat :=
  match zhi % 12 with
  | 8 => 11 | 0 => 11 | 4 => 11
  | 2 => 5 | 6 => 5 | 10 => 5
  | 5 => 8 | 9 => 8 | 1 => 8
  | _ => 2

/-- 十干禄位：甲寅、乙卯、丙戊巳、丁己午、庚申、辛酉、壬亥、癸子。 -/
def xfjLu (gan : Nat) : Nat :=
  match gan % 10 with
  | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 5
  | 5 => 6 | 6 => 8 | 7 => 9 | 8 => 11 | _ => 0

/-- 羊刃＝禄前一位。 -/
def xfjYangRen (gan : Nat) : Nat := (xfjLu gan + 1) % 12

/-- 飞刃＝羊刃之冲。 -/
def xfjFeiRen (gan : Nat) : Nat := (xfjYangRen gan + 6) % 12

/-- 六十甲子纳音（每两柱一音，索引＝甲子序号 ÷ 2）。 -/
def xfjNaYinList : List String :=
  ["海中金","炉中火","大林木","路旁土","剑锋金","山头火","涧下水","城头土","白蜡金","杨柳木",
   "泉中水","屋上土","霹雳火","松柏木","长流水","沙中金","山下火","平地木","壁上土","金箔金",
   "覆灯火","天河水","大驿土","钗钏金","桑柘木","大溪水","沙中土","天上火","石榴木","大海水"]

/-- 纳音：甲子序号 gz（0..59）。 -/
def xfjNaYin (gz : Nat) : String := xfjNaYinList.getD (gz / 2) ""

/-- 六十甲子序号 → 干支（0 甲子 … 59 癸亥）。 -/
def xfjGzGan (gz : Nat) : Nat := gz % 10
def xfjGzZhi (gz : Nat) : Nat := gz % 12

/-- 修方图十二宫月序：由宫支定月序（辰宫正月、巳二月……卯十二月），六十年不变。 -/
def xfjGongMonth (gongZhi : Nat) : Nat := (gongZhi + 12 - 4) % 12 + 1

/-- 修方图宫干支：该年五虎遁月干支中，月支等于「宫支＋年支序」者。 -/
def xfjGongGanZhi (yGan yZhi gongZhi : Nat) : Nat × Nat :=
  let zhi := (gongZhi + yZhi) % 12
  let m := (zhi + 12 - 2) % 12 + 1
  (xfjYueGan yGan m, zhi)

/-- 十二太岁神煞环（甲子年模板，书六十图沿用不改）。 -/
def xfjShenSha : List String :=
  ["太岁","太阳","丧门","太阴","官符","死符","岁破","龙德","白虎","福德","吊客","病符"]

/-- 神煞环在宫支 z 处的神煞名（固定模板，以子为太岁位）。 -/
def xfjShenShaAt (z : Nat) : String := xfjShenSha.getD (z % 12) ""

/-- 太岁位＝年支。 -/
def xfjTaiSuiPos (yZhi : Nat) : Nat := yZhi % 12

/-- 太阳位＝太岁＋1。 -/
def xfjTaiYangPos (yZhi : Nat) : Nat := (yZhi + 1) % 12

/-- 太阳三合三方（安床取用）。 -/
def xfjSanHe (z : Nat) : List Nat := [(z + 4) % 12, z, (z + 8) % 12]

/-- 重加真太岁例。 -/
def xfjZhongJia : List String := ["辛卯", "乙酉"]

/-! ## 定理 -/

/-- 五虎遁定正月月干（五组）。 -/
theorem xfj_zhengyue :
    [xfjZhengYueGan 0, xfjZhengYueGan 5, xfjZhengYueGan 1, xfjZhengYueGan 6,
     xfjZhengYueGan 2, xfjZhengYueGan 7, xfjZhengYueGan 3, xfjZhengYueGan 8,
     xfjZhengYueGan 4, xfjZhengYueGan 9] = [2, 2, 4, 4, 6, 6, 8, 8, 0, 0] := by decide

/-- 甲子年十二月干支（正月丙寅起）。 -/
theorem xfj_jiazi_months :
    (List.range 12).map (fun m => (xfjYueGan 0 (m + 1), xfjYueZhi (m + 1))) =
    [(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,10),(1,11),(2,0),(3,1)] := by decide

/-- 戊己都天煞五局：月序。 -/
theorem xfj_dutian_months :
    [xfjDuTianMonths 0, xfjDuTianMonths 5, xfjDuTianMonths 1, xfjDuTianMonths 6,
     xfjDuTianMonths 2, xfjDuTianMonths 7, xfjDuTianMonths 3, xfjDuTianMonths 8,
     xfjDuTianMonths 4, xfjDuTianMonths 9] =
    [[3,4],[3,4],[1,2,11,12],[1,2,11,12],[9,10],[9,10],[7,8],[7,8],[5,6],[5,6]] := by decide

/-- 戊己都天煞五局：方位（月支）。甲己辰巳、乙庚寅卯子丑、丙辛戌亥、丁壬申酉、戊癸午未。 -/
theorem xfj_dutian_zhi :
    [xfjDuTianZhi 0, xfjDuTianZhi 5, xfjDuTianZhi 1, xfjDuTianZhi 6,
     xfjDuTianZhi 2, xfjDuTianZhi 7, xfjDuTianZhi 3, xfjDuTianZhi 8,
     xfjDuTianZhi 4, xfjDuTianZhi 9] =
    [[4,5],[4,5],[2,3,0,1],[2,3,0,1],[10,11],[10,11],[8,9],[8,9],[6,7],[6,7]] := by decide

/-- 戊己都天煞：十年中天干为戊之月恒奇数月、为「己」之月恒偶数月。 -/
theorem xfj_dutian_odd_even :
    (List.range 10).all (fun yg =>
      (List.range 12).filter (fun i => xfjYueGan yg (i + 1) == 4) |>.all
        (fun i => (i + 1) % 2 == 1)) = true ∧
    (List.range 10).all (fun yg =>
      (List.range 12).filter (fun i => xfjYueGan yg (i + 1) == 5) |>.all
        (fun i => (i + 1) % 2 == 0)) = true := by decide

/-- 神煞月建五行十二个月全表。 -/
theorem xfj_yue_wuxing :
    (List.range 12).map (fun i => xfjYueWuXing (i + 1)) =
    ["木","木","土","火","火","土","金","金","土","水","水","土"] := by decide

/-- 四季土：三、六、九、十二月属土。 -/
theorem xfj_siji_tu :
    (List.range 12).filter (fun i => xfjYueWuXing (i + 1) == "土") = [2, 5, 8, 11] := by decide

/-- 制煞六法有六条、化煞三法有三条。 -/
theorem xfj_zhi_hua_count :
    xfjZhiShaLiuFa.length = 6 ∧ xfjHuaShaSanFa.length = 3 := by decide

/-- 煞五行制克恰为五行上的五条规则。 -/
theorem xfj_ke_sha :
    [xfjKeSha "金", xfjKeSha "木", xfjKeSha "火", xfjKeSha "土", xfjKeSha "水"] =
    ["火","金","水","木","土"] := by decide

/-- 泊宫生旺休囚（木煞例）：得令震巽、扶坎、受制乾兑、泄气离、财帛坤艮中。 -/
theorem xfj_mu_sha_bogong :
    (List.range 9).map (fun i => xfjMuShaBoGong (i + 1)) =
    ["扶","财帛","得令","得令","财帛","受制","受制","财帛","泄气"] := by decide

/-- 驿马十二支全表。 -/
theorem xfj_yima :
    (List.range 12).map xfjYiMa = [2,11,8,5,2,11,8,5,2,11,8,5] := by decide

/-- 炙退＝驿马前一位：甲子年卯。 -/
theorem xfj_zhitui_jiazi : xfjZhiTui 0 = 3 := by decide

/-- 天官符：甲子年在亥。 -/
theorem xfj_guangfu_jiazi : xfjTianGuanFu 0 = 11 := by decide

/-- 禄位十干全表，羊刃＝禄前一位（甲卯、庚酉）。 -/
theorem xfj_lu_yangren :
    ((List.range 10).map xfjLu) = [2,3,5,6,5,6,8,9,11,0] ∧
    xfjYangRen 0 = 3 ∧ xfjYangRen 6 = 9 := by decide

/-- 飞刃＝羊刃之冲：甲山酉。 -/
theorem xfj_feiren_jia : xfjFeiRen 0 = 9 := by decide

/-- 纳音：甲子海中金、甲午沙中金、乙未沙中金。 -/
theorem xfj_nayin :
    xfjNaYin 0 = "海中金" ∧ xfjNaYin 30 = "沙中金" ∧ xfjNaYin 31 = "沙中金" := by decide

/-- 天金神：甲己年午未位天干为庚辛（非纳音金）。 -/
theorem xfj_tian_jinshen :
    (xfjYueGan 0 5, xfjYueGan 0 6) = (6, 7) ∧ (xfjYueGan 5 5, xfjYueGan 5 6) = (6, 7) ∧
    xfjNaYin 6 ≠ "金" ∧ (xfjNaYin 6).length = 3 := by decide

/-- 地金神：丙辛年午未位纳音为沙中金。 -/
theorem xfj_di_jinshen :
    (xfjYueGan 2 5, xfjYueGan 2 6) = (0, 1) ∧ (xfjYueGan 7 5, xfjYueGan 7 6) = (0, 1) ∧
    xfjNaYin 30 = "沙中金" ∧ xfjNaYin 31 = "沙中金" := by decide

/-- 修方图宫月序：辰宫正月、巳二月、午三月、未四月、申五月、酉六月、
戌七月、亥八月、子九月、丑十月、寅十一月、卯十二月。 -/
theorem xfj_gong_month :
    (List.range 12).map (fun i => xfjGongMonth ((i + 4) % 12)) =
    [1,2,3,4,5,6,7,8,9,10,11,12] := by decide

/-- 修方图宫干支：甲子辰宫戊辰、乙丑辰宫辛巳、丙寅辰宫甲午、庚午辰宫丙戌。 -/
theorem xfj_gong_ganzhi :
    xfjGongGanZhi 0 0 4 = (4, 4) ∧ xfjGongGanZhi 1 1 4 = (7, 5) ∧
    xfjGongGanZhi 2 2 4 = (0, 6) ∧ xfjGongGanZhi 6 6 4 = (2, 10) := by decide

/-- 十二太岁神煞环：岁破在太岁之冲，太阳在太岁次位。 -/
theorem xfj_shensha_ring :
    xfjShenShaAt 0 = "太岁" ∧ xfjShenShaAt 1 = "太阳" ∧ xfjShenShaAt 6 = "岁破" ∧
    xfjShenShaAt 11 = "病符" ∧ xfjShenSha.length = 12 := by decide

/-- 疑点见证：六十图神煞环以子为太岁位固定不改，而乙丑年太岁实在丑位（模板与年支相左）。 -/
theorem xfj_template_fixed_witness :
    xfjShenShaAt (xfjTaiSuiPos 1) = "太阳" ∧ xfjTaiSuiPos 1 ≠ 0 := by decide

/-- 太阳＝太岁＋1：甲子太阳丑、乙丑太阳寅。 -/
theorem xfj_taiyang :
    xfjTaiYangPos 0 = 1 ∧ xfjTaiYangPos 1 = 2 ∧ xfjTaiYangPos 11 = 0 := by decide

/-- 安床取太阳三合三方：甲子太阳丑→巳酉丑，乙丑太阳寅→寅午戌。 -/
theorem xfj_anchuang_sanhe :
    xfjSanHe (xfjTaiYangPos 0) = [5, 1, 9] ∧ xfjSanHe (xfjTaiYangPos 1) = [6, 2, 10] := by decide

/-- 重加真太岁例两条。 -/
theorem xfj_zhongjia : xfjZhongJia = ["辛卯", "乙酉"] := by decide

end XiuFangJiXiong
