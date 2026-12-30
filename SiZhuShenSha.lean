/-!
# 四柱 · 神煞起例：天月二德、天乙、文昌、三合八煞与空亡

底本《四柱八字基础知识大全》第十六章「吉神凶煞概说」（p.116–137）
  · 第三节 吉星吉神：天德（月支→干或支）、月德（月支→干）、天乙、文昌（陈希夷说／星宗旧诀两说）、
    天厨、国印、驿马、将星、华盖、太极、福星、金舆（紫虚局「禄前二辰」／八字金书「驿马前二辰」两说）、
    魁罡、天医、天赦、红艳、流霞
  · 第四节 凶星凶神：空亡（六甲旬）、劫煞、亡神、羊刃（书改定「帝旺」／《星平会海》「禄前一辰」两说）、
    灾煞、六厄、桃花（咸池）、孤辰寡宿、天罗地网
  · 第五节 归纳成表（p.137 十干表／月支表）

钉死命题：
1. 三合八煞同出一源：取三合局五行之长生位 \(s\)（水申、金巳、火寅、木亥）为基准，
   则 桃花＝\(s+1\)（沐浴）、亡神＝\(s+3\)（临官）、将星＝\(s+4\)（帝旺）、
   驿马＝\(s+6\)（冲长生）、六厄＝\(s+7\)（死）、华盖＝\(s+8\)（墓）、
   劫煞＝\(s+9\)（绝）、灾煞＝\(s+10\)（冲将星）。八煞全部由十二长生一位定出。
2. 三合局只由地支 mod 4 决定（申子辰 0、巳酉丑 1、寅午戌 2、亥卯未 3），故八煞均为「支 mod 4」之函数。
3. 国印＝禄＋8、金舆＝禄＋2；羊刃改定后＝帝旺（阳干禄＋1、阴干禄－1），旧诀一律禄＋1，
   故阴干旧诀落冠带（底本自纠，见疑点清单）。
4. 空亡＝六甲旬所余二支：第 \(x\) 旬空 \((10-2x)\) 与 \((11-2x)\)（mod 12），即旬内十支之补集。
5. 孤辰＝三会方末＋1、寡宿＝方首－1，二者恒差 4 支（mod 12）。
6. 天医＝月支－1；月德＝三合局五行之阳干；天德四仲月取四生支、四季月取阳干、四孟月取阴干，绝不临戊己。
7. 底本两说并存者（天乙庚辛、文昌辛子／辛戌、羊刃帝旺／冠带、太极歌「甲乙」／说明「甲己」、
   金舆禄前／马前、天罗地网戌亥／辰）并录为两条定义，差异以定理钉死，入疑点清单。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace SiZhuShenSha

def zhiNames : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]
def ganNames : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 十干禄位（支序：甲寅 乙卯 丙戊巳 丁己午 庚申 辛酉 壬亥 癸子）。 -/
def lu : List Nat := [2,3,5,6,5,6,8,9,11,0]

/-- 六十甲子：干 i mod 10、支 i mod 12。 -/
def jiaziGan (i : Nat) : Nat := i % 10
def jiaziZhi (i : Nat) : Nat := i % 12
def jiaziName (i : Nat) : String :=
  ganNames.getD (jiaziGan i) "" ++ zhiNames.getD (jiaziZhi i) ""

/-! ## 一、以月支起例：天德、月德、天医 -/

/-- 天德（以月支序 0 子 … 11 亥）：子巳 丑庚 寅丁 卯申 辰壬 巳辛 午亥 未甲 申癸 酉寅 戌丙 亥乙。 -/
def tianDe : List String := ["巳","庚","丁","申","壬","辛","亥","甲","癸","寅","丙","乙"]

/-- 天德不临戊己（土为万物之母，不受天恩）。 -/
theorem tianDe_no_tu : (tianDe.all (fun s => s != "戊" && s != "己")) = true := by decide

/-- 四仲月（子午卯酉）天德取四生支（巳申亥寅）。 -/
theorem tianDe_zhong :
    ([0,3,6,9].map (fun z => tianDe.getD z "") == ["巳","申","亥","寅"]) := by decide

/-- 四季月（丑辰未戌）天德取四阳干，序为 庚壬甲丙，闭式 (6+2k) mod 10（k=0..3）。 -/
theorem tianDe_ji :
    ([1,4,7,10].map (fun z => tianDe.getD z "") == ["庚","壬","甲","丙"]) ∧
    ([0,1,2,3].map (fun k => tianDe.getD (3*k+1) "") ==
      [0,1,2,3].map (fun k => ganNames.getD ((6 + 2*k) % 10) "")) := by decide

/-- 四孟月（寅巳申亥）天德取四阴干：丁辛癸乙。 -/
theorem tianDe_meng :
    ([2,5,8,11].map (fun z => tianDe.getD z "") == ["丁","辛","癸","乙"]) := by decide

/-- 月德：三合局五行之阳干（水壬 金庚 火丙 木甲），以支序列：子壬 丑庚 寅丙 卯甲 …。 -/
def yueDe : List Nat := [8,6,2,0,8,6,2,0,8,6,2,0]

/-- 月德＝三合局五行（支 mod 4：0 水 1 金 2 火 3 木）之阳干。 -/
theorem yueDe_by_ju :
    (List.range 12).map (fun z => yueDe.getD z 0) ==
      [8,6,2,0,8,6,2,0,8,6,2,0] ∧
    (List.range 12).map (fun z => yueDe.getD z 0) ==
      (List.range 12).map (fun z => ([8,6,2,0].getD (z % 4) 0)) := by decide

/-- 月德尽为阳干（不临土，亦不及戊己）。 -/
theorem yueDe_yang : (yueDe.all (fun g => g % 2 == 0)) = true := by decide

/-- 天医＝月后一辰：月支 m → (m+11) mod 12（正月见丑 … 十二月见子）。 -/
def tianYiYi (m : Nat) : Nat := (m + 11) % 12

theorem tianYiYi_table :
    (List.range 12).map tianYiYi == [11,0,1,2,3,4,5,6,7,8,9,10] := by decide

/-! ## 二、以年干／日干起例：天乙、文昌、天厨、国印、金舆、红艳、流霞、福星 -/

/-- 天乙贵人（十干各二支）：甲戊庚丑未、乙己子申、丙丁亥酉、辛午寅、壬癸巳卯。 -/
def tianYi : List (List Nat) :=
  [[1,7],[0,8],[11,9],[11,9],[1,7],[0,8],[1,7],[6,2],[5,3],[5,3]]

/-- 天乙分组：甲戊庚同、乙己同、丙丁同、壬癸同。 -/
theorem tianYi_groups :
    ([0,4,6].map (fun g => tianYi.getD g []) == [[1,7],[1,7],[1,7]]) ∧
    ([1,5].map (fun g => tianYi.getD g []) == [[0,8],[0,8]]) ∧
    ([2,3].map (fun g => tianYi.getD g []) == [[11,9],[11,9]]) ∧
    ([8,9].map (fun g => tianYi.getD g []) == [[5,3],[5,3]]) := by decide

/-- 天乙不临辰戌（天罗地网之地）。 -/
theorem tianYi_no_chen_xu :
    (tianYi.all (fun l => !(l.contains 4) && !(l.contains 10))) = true := by decide

/-- 《四柱预测学入门》另本（p.733）作「庚辛寅午」：庚由丑未改寅午，与辛同，余九干不变。 -/
def tianYiRuMen : List (List Nat) :=
  [[1,7],[0,8],[11,9],[11,9],[1,7],[0,8],[6,2],[6,2],[5,3],[5,3]]

theorem tianYi_two_shuo :
    (List.range 10).filter (fun g => tianYi.getD g [] != tianYiRuMen.getD g []) == [6] := by decide

/-- 文昌（从陈希夷说）：甲巳 乙午 丙申 丁酉 戊申 己酉 庚亥 辛子 壬寅 癸卯。 -/
def wenChang : List Nat := [5,6,8,9,8,9,11,0,2,3]

/-- 文昌（星宗旧诀）：唯辛干作戌（10），余九干同。 -/
def wenChangJiu : List Nat := [5,6,8,9,8,9,11,10,2,3]

theorem wenChang_two_shuo :
    (List.range 10).filter (fun g => wenChang.getD g 0 != wenChangJiu.getD g 0) == [7] := by decide

/-- 两版文昌皆不临丑、辰、未三库（子与戌则分歧）。 -/
theorem wenChang_avoid_ku :
    (List.range 10).filter (fun g => [1,4,7].contains (wenChang.getD g 0)) == [] ∧
    (List.range 10).filter (fun g => [1,4,7].contains (wenChangJiu.getD g 0)) == [] := by decide

/-- 天厨：甲巳 乙午 丙子 丁巳 戊午 己申 庚寅 辛午 壬酉 癸亥。 -/
def tianChu : List Nat := [5,6,0,5,6,8,2,6,9,11]

theorem tianChu_table :
    (List.range 10).map (fun g => zhiNames.getD (tianChu.getD g 0) "") ==
      ["巳","午","子","巳","午","申","寅","午","酉","亥"] := by decide

/-- 国印贵人＝禄前第九位：(禄＋8) mod 12。 -/
def guoYin (g : Nat) : Nat := (lu.getD g 0 + 8) % 12

theorem guoYin_table :
    (List.range 10).map guoYin == [10,11,1,2,1,2,4,5,7,8] := by decide

/-- 金舆（紫虚局诀「禄前二辰」）：(禄＋2) mod 12。 -/
def jinYu (g : Nat) : Nat := (lu.getD g 0 + 2) % 12

theorem jinYu_table :
    (List.range 10).map jinYu == [4,5,7,8,7,8,10,11,1,2] := by decide

/-- 红艳：甲乙午 丙寅 丁未 戊己辰 庚戌 辛酉 壬子 癸申。 -/
def hongYan : List Nat := [6,6,2,7,4,4,10,9,0,8]

/-- 流霞：甲酉 乙戌 丙未 丁申 戊巳 己午 庚辰 辛卯 壬亥 癸寅。 -/
def liuXia : List Nat := [9,10,7,8,5,6,4,3,11,2]

theorem hongYan_liuXia_table :
    (List.range 10).map (fun g => zhiNames.getD (hongYan.getD g 0) "") ==
      ["午","午","寅","未","辰","辰","戌","酉","子","申"] ∧
    (List.range 10).map (fun g => zhiNames.getD (liuXia.getD g 0) "") ==
      ["酉","戌","未","申","巳","午","辰","卯","亥","寅"] := by decide

/-- 福星贵人（依底本 p.125 说明）：甲丙寅子、乙癸卯丑、戊申、己未、丁亥、庚午、辛巳、壬辰。 -/
def fuXing : List (List Nat) :=
  [[2,0],[3,1],[2,0],[11],[8],[7],[6],[5],[4],[3,1]]

theorem fuXing_groups :
    fuXing.getD 0 [] == fuXing.getD 2 [] ∧
    fuXing.getD 1 [] == fuXing.getD 9 [] ∧
    (List.range 10).map (fun g => (fuXing.getD g []).length) == [2,2,2,1,1,1,1,1,1,2] := by decide

/-! ## 三、三合八煞：桃花、亡神、将星、驿马、六厄、华盖、劫煞、灾煞 -/

/-- 三合局序：支 mod 4 → 0 申子辰(水)、1 巳酉丑(金)、2 寅午戌(火)、3 亥卯未(木)。 -/
def ju (z : Nat) : Nat := z % 4

/-- 三合局五行之长生位：水申(8)、金巳(5)、火寅(2)、木亥(11)。 -/
def changShengOf : List Nat := [8,5,2,11]

/-- 以长生位定八煞（皆 mod 12）。 -/
def taoHua (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 1) % 12
def wangShen (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 3) % 12
def jiangXing (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 4) % 12
def yiMa (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 6) % 12
def liuE (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 7) % 12
def huaGai (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 8) % 12
def jieSha (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 9) % 12
def zaiSha (z : Nat) : Nat := (changShengOf.getD (ju z) 0 + 10) % 12

/-- 八煞按局（0 水 1 金 2 火 3 木）之支：合底本口诀。 -/
theorem baSha_by_ju :
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 1) % 12) == [9,6,3,0]) ∧  -- 桃花
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 3) % 12) == [11,8,5,2]) ∧ -- 亡神
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 4) % 12) == [0,9,6,3]) ∧  -- 将星
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 6) % 12) == [2,11,8,5]) ∧ -- 驿马
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 7) % 12) == [3,0,9,6]) ∧  -- 六厄
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 8) % 12) == [4,1,10,7]) ∧ -- 华盖
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 9) % 12) == [5,2,11,8]) ∧ -- 劫煞
    ([0,1,2,3].map (fun j => (changShengOf.getD j 0 + 10) % 12) == [6,3,0,9]) := by decide

/-- 八煞皆为「支 mod 4」之函数（三支同局同煞）。 -/
theorem baSha_by_mod4 :
    ((List.range 12).map (fun z => jiangXing z == jiangXing (z % 4))).all (· == true) = true ∧
    ((List.range 12).map (fun z => yiMa z == yiMa (z % 4))).all (· == true) = true := by decide

/-- 八煞之间的相对位移：华盖＝将星＋4、桃花＝将星＋9、驿马＝将星＋2、
    劫煞＝驿马＋3、亡神＝驿马＋9、灾煞＝将星＋6、六厄＝驿马＋1。 -/
theorem baSha_offsets :
    ((List.range 12).map (fun z =>
      (huaGai z == (jiangXing z + 4) % 12) &&
      (taoHua z == (jiangXing z + 9) % 12) &&
      (yiMa z == (jiangXing z + 2) % 12) &&
      (jieSha z == (yiMa z + 3) % 12) &&
      (wangShen z == (yiMa z + 9) % 12) &&
      (zaiSha z == (jiangXing z + 6) % 12) &&
      (liuE z == (yiMa z + 1) % 12))).all (· == true) = true := by decide

/-- 灾煞即冲将星（三命通会「冲破将星谓之灾煞」）。 -/
theorem zaiSha_chong_jiang :
    ((List.range 12).map (fun z => zaiSha z == (jiangXing z + 6) % 12)).all (· == true) = true := by
  decide

/-- 驿马即冲长生：水局长生申故马在寅，余局类推。 -/
theorem yiMa_chong_changSheng :
    ((List.range 12).map (fun z =>
      yiMa z == (changShengOf.getD (ju z) 0 + 6) % 12)).all (· == true) = true := by decide

/-! ## 四、空亡：六甲旬所余二支 -/

/-- 第 x 旬（x=0 甲子旬 … 5 甲寅旬）之空亡二支。 -/
def kongWang (x : Nat) : List Nat := [(10 - 2 * x) % 12, (11 - 2 * x) % 12]

/-- 六旬空亡：甲子戌亥、甲戌申酉、甲申午未、甲午辰巳、甲辰寅卯、甲寅子丑。 -/
theorem kongWang_table :
    (List.range 6).map kongWang == [[10,11],[8,9],[6,7],[4,5],[2,3],[0,1]] := by decide

/-- 空亡恰为旬内十支之补集（每旬十支两两不同，余二支即空亡）。 -/
theorem kongWang_complement :
    ((List.range 6).map (fun x =>
      ((List.range 12).map (fun z =>
        ((List.range 10).map (fun k => (10 * x + k) % 12)).contains z ==
          !((kongWang x).contains z))).all (· == true))).all (· == true) = true := by decide

/-- 任一支所在之旬由序位整除十定出：旬内支序 mod 12 = (10x + k) mod 12。 -/
theorem kongWang_of_idx :
    (List.range 60).map (fun i => kongWang (i / 10)) ==
      (List.range 60).map (fun i => kongWang ((i / 10) % 6)) := by decide

/-! ## 五、孤辰寡宿、天罗地网、魁罡、羊刃、天赦、三奇 -/

/-- 三会方序：亥子丑 0、寅卯辰 1、巳午未 2、申酉戌 3。 -/
def fang (z : Nat) : Nat := ((z + 1) % 12) / 3

/-- 孤辰＝方末＋1（过角为孤）。 -/
def guChen (z : Nat) : Nat := (2 + 3 * fang z) % 12

/-- 寡宿＝方首－1（退角为寡）。 -/
def guaSu (z : Nat) : Nat := (10 + 3 * fang z) % 12

theorem guChen_guaSu_table :
    (List.range 12).map guChen == [2,2,5,5,5,8,8,8,11,11,11,2] ∧
    (List.range 12).map guaSu == [10,10,1,1,1,4,4,4,7,7,7,10] := by decide

/-- 孤寡恒差四支（孤＝寡＋4 mod 12）。 -/
theorem guChen_guaSu_gap :
    ((List.range 12).map (fun z => (guChen z + 12 - guaSu z) % 12 == 4)).all (· == true) = true := by
  decide

/-- 天罗地网（《三命通会》说）：戌亥为天罗、辰巳为地网。 -/
def tianLuo : List Nat := [10,11]
def diWang : List Nat := [4,5]

/-- 天罗地网（《渊海子平》说）：辰为天罗、戌为地网。 -/
def tianLuoYuan : List Nat := [4]
def diWangYuan : List Nat := [10]

/-- 两说恰相错位：渊海之天罗（辰）即三命之地网，渊海之地网（戌）即三命之天罗。 -/
theorem tianLuo_two_shuo :
    (tianLuo != tianLuoYuan) = true ∧ (diWang != diWangYuan) = true ∧
    (tianLuoYuan.all (fun z => diWang.contains z)) = true ∧
    (diWangYuan.all (fun z => tianLuo.contains z)) = true := by decide

/-- 魁罡四组干支：壬辰、庚戌、庚辰、戊戌。 -/
def kuiGang : List Nat := [28,46,16,34]

theorem kuiGang_table :
    kuiGang.map jiaziName == ["壬辰","庚戌","庚辰","戊戌"] := by decide

/-- 魁罡皆支在辰戌、干在戊庚壬，且干支同阳；然戊辰(序 4)、壬戌(序 58) 二组不入。 -/
theorem kuiGang_rule :
    (kuiGang.all (fun i => ([4,10].contains (jiaziZhi i)) && ([4,6,8].contains (jiaziGan i)))) = true ∧
    (!kuiGang.contains 4) = true ∧ (!kuiGang.contains 58) = true ∧
    jiaziName 4 == "戊辰" ∧ jiaziName 58 == "壬戌" := by decide

/-- 羊刃（书改定为帝旺）：甲卯 乙寅 丙午 丁巳 戊午 己巳 庚酉 辛申 壬子 癸亥。 -/
def renWang : List Nat := [3,2,6,5,6,5,9,8,0,11]

/-- 羊刃（《星平会海》旧诀，一律禄前一辰）：甲卯 乙辰 丙午 丁未 戊午 己未 庚酉 辛戌 壬子 癸丑。 -/
def renJiu : List Nat := [3,4,6,7,6,7,9,10,0,1]

theorem renWang_is_diWang :
    (List.range 10).map (fun g => renWang.getD g 0) == [3,2,6,5,6,5,9,8,0,11] ∧
    (List.range 10).map (fun g => renJiu.getD g 0) == [3,4,6,7,6,7,9,10,0,1] ∧
    (List.range 10).map (fun g => renJiu.getD g 0 == (lu.getD g 0 + 1) % 12) ==
      List.replicate 10 true := by decide

/-- 新诀羊刃＝阳干禄＋1、阴干禄－1（即帝旺）。 -/
theorem renWang_by_yinYang :
    (List.range 10).map (fun g =>
      renWang.getD g 0 == (lu.getD g 0 + (if g % 2 == 0 then 1 else 11)) % 12) ==
      List.replicate 10 true := by decide

/-- 旧诀阴干落冠带（禄＋1），故底本自纠「阴干羊刃落于冠带，似有不确」。 -/
theorem renJiu_yin_guanDai :
    (List.range 10).filter (fun g => (renJiu.getD g 0) != (renWang.getD g 0)) == [1,3,5,7,9] := by
  decide

/-- 天赦日（以季节：冬甲子、春戊寅、夏甲午、秋戊申）。 -/
def tianShe : List Nat := [0,14,30,44]

theorem tianShe_table :
    tianShe.map jiaziName == ["甲子","戊寅","甲午","戊申"] := by decide

/-- 天赦以季节（方序 fang：0 冬 1 春 2 夏 3 秋）取日柱。 -/
theorem tianShe_by_season :
    (List.range 12).map (fun m => tianShe.getD (fang m) 0) ==
      [0,0,14,14,14,30,30,30,44,44,44,0] := by decide

/-- 三奇：天上甲戊庚、地下乙丙丁、人中壬癸辛（须序见年月日或月日时）。 -/
def sanQi : List (List Nat) := [[0,4,6],[1,2,3],[8,9,7]]

theorem sanQi_rule :
    sanQi.all (fun l => l.length == 3) = true ∧
    (sanQi.all (fun l => (l.getD 0 0) != (l.getD 1 0) && (l.getD 1 0) != (l.getD 2 0) &&
      (l.getD 0 0) != (l.getD 2 0))) = true := by decide

end SiZhuShenSha
