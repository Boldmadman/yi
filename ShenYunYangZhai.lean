/-!
# 神运阳宅 · 命卦、游年九星、廿四山星与婚嫁财位诸表

底本《神运阳宅风水资料（中）》（100 页，八宅游年派讲义）
  · 命卦推算（数学公式法，p.17–18）：男 (100－年后两位)÷9 余数、女 (年后两位－4)÷9 余数，
    余 0 作 9；五黄男寄坤、女寄艮；东四命 1 坎 3 震 4 巽 9 离，西四命 2 坤 6 乾 7 兑 8 艮。
  · 游年歌（p.20）八宅各七星；九星吉凶年限（p.31）；廿四山星吉凶（p.35–36）；
    婚配子女数歌（p.47–48）；女禁婚年、男禁婚年（p.49–50）；下轿方位、伴娘忌、和尚煞忌日、
    阴差阳错日（p.48–51）；十二建星黄黑道（p.50–51）；五行合婚二十五对（p.51–53）；
    十二生肖财位（p.57–58）；十二生肖灾难年、流年冲克（p.58–60）。

钉死命题：
1. 命卦：男命卦＝(100－y) mod 9、女命卦＝(y－4) mod 9，余 0 作 9，五黄男寄坤 2、女寄艮 8；
   两式皆以 9 为周期；书式只合 1900–1999 年，2000 年起男命须以 99 代 100（书式给坎 1，通例为离 9）。
2. 游年歌八句即八宅七星之排布，每行七星互异；八星五行：生气木、天医土、延年金、绝命金、
   五鬼火、祸害土、六煞水；四吉（生天延）四凶（绝五祸六）；应期年限由星五行之三合旺局定。
3. 廿四山星以八宫各三山（壬子癸 … 戌乾亥）配 24 星名，24 星互异，吉 12 凶 12。
4. 婚配子女数歌：贪狼（生气）5、巨门（天医）3、武曲（延年）4、五鬼 2、辅弼 0.5、文曲（六煞）1、
   破军（绝命）0、禄存（祸害）0，合 15 子。
5. 女禁婚年＝(3－年支) mod 12 十二字全合；男禁婚年＝(年支＋5) mod 12 唯申年书作午（当为丑，讹字）。
6. 五行合婚二十五对：男克女五对全凶、相生十对全吉、同五行二吉三凶、女克男一吉四凶（男木女金）。
7. 生肖财位＝我克者之支（五行＋2）；生肖流年冲克＝克我者之支（五行＋3）；
   生肖灾难年＝冲∪害（唯丑年书作辰午，以破代冲，脱未；巳年书作寅申，以刑代冲，脱亥）。
8. 阴差阳错日十二日有闭式 (支＋2＋2⌊支/3⌋) mod 10；底本只列 11 日，脱丙午、壬戌而多庚戌。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace ShenYunYangZhai

def zhiNames : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]
def ganNames : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-! ## 一、命卦 -/

/-- 男命卦：r＝(100－y) mod 9，余 0 作 9（y 为出生年后两位）。 -/
def nanMingGua (y : Nat) : Nat :=
  let r := (100 - y) % 9
  if r == 0 then 9 else r

/-- 女命卦：r＝(y＋5) mod 9（即 (y－4) mod 9 之非负代表），余 0 作 9。 -/
def nvMingGua (y : Nat) : Nat :=
  let r := (y + 5) % 9
  if r == 0 then 9 else r

/-- 命卦：余数 5 男寄坤（2）、女寄艮（8）。 -/
def mingGua (male : Bool) (y : Nat) : Nat :=
  let r := if male then nanMingGua y else nvMingGua y
  if r == 5 then (if male then 2 else 8) else r

/-- 底本五例：1936 男坎 1、1968 男坤 2、1940 女离 9、1984 女艮 8、1990 女艮 8。 -/
theorem mingGua_examples :
    mingGua true 36 == 1 ∧ mingGua true 68 == 2 ∧ mingGua false 40 == 9 ∧
    mingGua false 84 == 8 ∧ mingGua false 90 == 8 := by decide

/-- 命卦不含五（五黄寄宫）：百岁之内两性皆不出 5。 -/
theorem mingGua_no_five :
    ((List.range 100).map (fun y => mingGua true y != 5 && mingGua false y != 5)).all (· == true) =
      true := by decide

/-- 男女命卦皆以 9 年为周期。 -/
theorem mingGua_period9 :
    ((List.range 91).map (fun y => nanMingGua y == nanMingGua (y + 9))).all (· == true) = true ∧
    ((List.range 91).map (fun y => nvMingGua y == nvMingGua (y + 9))).all (· == true) = true := by
  decide

/-- 东四命 {1,3,4,9}、西四命 {2,6,7,8}，合为八宫而互不相犯。 -/
theorem dongXiSiMing :
    (List.range 100).all (fun y =>
      let g := mingGua true y
      ([1,3,4,9].contains g || [2,6,7,8].contains g)) = true ∧
    ([1,3,4,9].all (fun g => !([2,6,7,8].contains g))) = true ∧
    ([1,3,4,9].length + [2,6,7,8].length) == 8 := by decide

/-- 书式于 2000 年（y＝0）给男命坎 1，与 1999 年（y＝99）同卦；以 99 代 100 则得离 9。
    故男命公式 2000 年后全错一位（疑点清单）。 -/
theorem mingGua_year2000 :
    nanMingGua 0 == 1 ∧ nanMingGua 99 == 1 ∧ nanMingGua 0 == nanMingGua 99 ∧
    (let r := (99 - 0) % 9; if r == 0 then 9 else r) == 9 := by decide

/-! ## 二、游年九星 -/

/-- 星序：0 生气、1 天医、2 延年、3 绝命、4 五鬼、5 祸害、6 六煞。 -/
def starNames : List String := ["生气","天医","延年","绝命","五鬼","祸害","六煞"]
def starChar : List String := ["生","天","延","绝","五","祸","六"]

/-- 卦序（后天顺时针）：0 坎、1 艮、2 震、3 巽、4 离、5 坤、6 兑、7 乾。 -/
def guaNames : List String := ["坎","艮","震","巽","离","坤","兑","乾"]

/-- 游年歌八句：自宅卦起，按后天顺时针依次落七星。 -/
def youNian : List (List Nat) :=
  [ [4,1,0,2,3,5,6],   -- 坎：五天生延绝祸六
    [6,3,5,0,2,1,4],   -- 艮：六绝祸生延天五
    [2,0,5,3,4,1,6],   -- 震：延生祸绝五天六
    [1,4,6,5,0,3,2],   -- 巽：天五六祸生绝延
    [6,4,3,2,5,0,1],   -- 离：六五绝延祸生天
    [1,2,3,0,5,4,6],   -- 坤：天延绝生祸五六
    [0,5,2,3,6,4,1],   -- 兑：生祸延绝六五天
    [6,1,4,5,3,2,0] ]  -- 乾：六天五祸绝延生

/-- 游年歌八句逐句复出。 -/
theorem youNian_ge :
    (List.range 8).map (fun g =>
      String.join ((youNian.getD g []).map (fun s => starChar.getD s ""))) ==
      ["五天生延绝祸六","六绝祸生延天五","延生祸绝五天六","天五六祸生绝延",
       "六五绝延祸生天","天延绝生祸五六","生祸延绝六五天","六天五祸绝延生"] := by decide

/-- 每宅七星互异（恰为七非伏星之排列）。 -/
theorem youNian_perm :
    (youNian.all (fun row =>
      row.length == 7 && (List.range 7).all (fun s => row.contains s))) = true := by decide

/-- 八星五行（0 木 1 火 2 土 3 金 4 水）：生气木、天医土、延年金、绝命金、五鬼火、祸害土、六煞水。 -/
def starWuXing : List Nat := [0,2,3,3,1,2,4]

/-- 四吉四凶：生气、天医、延年为吉，绝命、五鬼、祸害、六煞为凶。 -/
def starJi : List Bool := [true,true,true,false,false,false,false]

theorem star_jiXiong :
    starJi == [true,true,true,false,false,false,false] ∧
    (starJi.all (fun b => b) == false) ∧
    ((List.range 7).filter (fun s => starJi.getD s false)).length == 3 := by decide

/-- 九星应期：星五行之三合旺局（0 水申子辰、1 金巳酉丑、2 火寅午戌、3 木亥卯未、9 土四季）。
    五鬼火→寅午戌、六煞水→申子辰、延年绝命金→巳酉丑、天医祸害土→四季、
    生气木→亥卯未、辅弼木随门。 -/
def starYingQi : List Nat := [3,9,1,1,2,9,0]

/-- 五行（木火土金水）→ 旺局：木 3、火 2、土 9、金 1、水 0。 -/
def wuXingJu : List Nat := [3,2,9,1,0]

theorem yingQi_by_wuXing :
    (List.range 7).map (fun s => starYingQi.getD s 9) ==
      (List.range 7).map (fun s => wuXingJu.getD (starWuXing.getD s 0) 9) := by decide

/-- 底本九星应期歌逐句：五鬼寅午戌（2 火局）、六煞申子辰（0 水局）、延年绝命巳酉丑（1 金局）、
    天医祸害四季土（9）、生气亥卯未（3 木局）。 -/
theorem yingQi_ge :
    starYingQi.getD 4 9 == 2 ∧ starYingQi.getD 6 9 == 0 ∧ starYingQi.getD 2 9 == 1 ∧
    starYingQi.getD 3 9 == 1 ∧ starYingQi.getD 1 9 == 9 ∧ starYingQi.getD 5 9 == 9 ∧
    starYingQi.getD 0 9 == 3 := by decide

/-- 命卦数（1 坎 2 坤 3 震 4 巽 6 乾 7 兑 8 艮 9 离）→ 卦序。 -/
def numToSeq : List Nat := [0,0,5,2,3,0,7,6,1,4]

/-- 东四命（1,3,4,9）即卦序 {0,2,3,4}（坎震巽离），西四命即 {1,5,6,7}（艮坤兑乾）。 -/
theorem dongXiSi_seq :
    ([1,3,4,9].map (fun n => numToSeq.getD n 0) == [0,2,3,4]) ∧
    ([2,6,7,8].map (fun n => numToSeq.getD n 0) == [5,7,6,1]) := by decide

/-! ## 三、廿四山星 -/

/-- 廿四山（八宫各三山）：坎壬子癸、艮丑艮寅、震甲卯乙、巽辰巽巳、离丙午丁、坤未坤申、兑庚酉辛、乾戌乾亥。 -/
def shan24 : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳","丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 廿四山星名（底本 p.35–36 坎宅例）。 -/
def shan24Xing : List String :=
  ["司禄","辅翼","进贤","贯索","玉衡","司怪","天田","天璇","天孙","文昌","天框","天节",
   "天钱","开阳","从官","天烽","摇光","死气","卷舌","天机","天贼","败伤","权曜","咸池"]

/-- 廿四山星吉凶（依底本断辞：财盛富贵科甲聪明旺丁节义发财英豪文武职者为吉，
    溢死牢狱小产妖邪失火刑伤淫乱瘫痪口舌盗贼乏嗣破耗淫欲淫佚者为凶）。 -/
def shan24Ji : List Bool :=
  [true,true,true, false,false,false, true,true,true, true,true,true,
   true,true,true, false,false,false, false,false,false, false,false,false]

theorem shan24_groups :
    ([0,3,6,9,12,15,18,21].map (fun i =>
      [shan24.getD i "", shan24.getD (i+1) "", shan24.getD (i+2) ""])) ==
      [["壬","子","癸"],["丑","艮","寅"],["甲","卯","乙"],["辰","巽","巳"],
       ["丙","午","丁"],["未","坤","申"],["庚","酉","辛"],["戌","乾","亥"]] := by decide

theorem shan24_jiXiong :
    (shan24Xing.eraseDups.length == 24) ∧
    ((List.range 24).filter (fun i => shan24Ji.getD i false)).length == 12 ∧
    ((List.range 24).filter (fun i => !(shan24Ji.getD i false))).length == 12 := by decide

/-- 廿四山星按宫：每宫三山恰吉凶各半（三吉或三凶，无混杂）。 -/
theorem shan24_by_gong :
    ([0,3,6,9,12,15,18,21].map (fun i =>
      [shan24Ji.getD i false, shan24Ji.getD (i+1) false, shan24Ji.getD (i+2) false])) ==
      [[true,true,true],[false,false,false],[true,true,true],[true,true,true],
       [true,true,true],[false,false,false],[false,false,false],[false,false,false]] := by decide

/-! ## 四、婚配子女数歌、禁婚年、嫁娶诸忌 -/

/-- 婚配子女数（×2 记数，避半分）：生气（贪狼）10、天医（巨门）6、延年（武曲）8、
    绝命（破军）0、五鬼（廉贞）4、祸害（禄存）0、六煞（文曲）2。 -/
def ziNvShu2 : List Nat := [10,6,8,0,4,0,2]

theorem ziNv_ge :
    ziNvShu2 == [10,6,8,0,4,0,2] ∧
    ziNvShu2.sum == 30 ∧
    ziNvShu2.getD 0 0 == 10 ∧ ziNvShu2.getD 1 0 == 6 ∧ ziNvShu2.getD 2 0 == 8 ∧
    ziNvShu2.getD 4 0 == 4 ∧ ziNvShu2.getD 6 0 == 2 ∧
    ziNvShu2.getD 3 0 == 0 ∧ ziNvShu2.getD 5 0 == 0 := by decide

/-- 女禁婚年：忌支＝(3－年支) mod 12（子忌兔 … 亥忌龙），十二字全合。 -/
def nvJinHun (z : Nat) : Nat := (3 + 12 - z) % 12

theorem nvJinHun_ge :
    (List.range 12).map nvJinHun == [3,2,1,0,11,10,9,8,7,6,5,4] := by decide

/-- 男禁婚年（底本歌诀）：子忌蛇 … 亥忌龙，唯申年作午（忌午相）。 -/
def nanJinHunBook : List Nat := [5,6,7,8,9,10,11,0,6,2,3,4]

/-- 男禁婚年通式：忌支＝(年支＋5) mod 12。 -/
def nanJinHunShi (z : Nat) : Nat := (z + 5) % 12

theorem nanJinHun_ge :
    (List.range 12).map nanJinHunShi == [5,6,7,8,9,10,11,0,1,2,3,4] ∧
    (List.range 12).filter (fun z => nanJinHunBook.getD z 0 != nanJinHunShi z) == [8] ∧
    nanJinHunBook.getD 8 0 == 6 ∧ nanJinHunShi 8 == 1 ∧
    zhiNames.getD 1 "" == "丑" ∧ zhiNames.getD 6 "" == "午" := by decide

/-- 下轿方位：寅卯辰女向西、巳午未女向北、申酉戌女向东、亥子丑女向南（三会方序 0 亥子丑 … 3 申酉戌）。 -/
def fang (z : Nat) : Nat := ((z + 1) % 12) / 3
def xiaJiao (z : Nat) : String := ["南","西","北","东"].getD (fang z) ""

theorem xiaJiao_fang :
    (List.range 12).map xiaJiao ==
      ["南","南","西","西","西","北","北","北","东","东","东","南"] := by decide

/-- 送女伴娘忌：三合局 j 年忌 (j＋1) 局三支（申子辰忌蛇鸡牛 … 亥卯未忌龙鼠猴）。 -/
def banNiangJiJu (j : Nat) : Nat := (j + 1) % 4

theorem banNiangJi :
    ([0,1,2,3].map banNiangJiJu == [1,2,3,0]) ∧
    (zhiNames.getD 5 "" == "巳" ∧ zhiNames.getD 9 "" == "酉" ∧ zhiNames.getD 1 "" == "丑") := by
  decide

/-- 和尚煞（男娶忌日）：女方年支属三会方 f，忌 (2－f) mod 4 局三日。
    巳午未(2)忌申子辰(0)、申酉戌(3)忌亥卯未(3)、亥子丑(0)忌寅午戌(2)。 -/
def heShangJiJu (f : Nat) : Nat := (2 + 4 - f) % 4

theorem heShangJi :
    heShangJiJu 2 == 0 ∧ heShangJiJu 3 == 3 ∧ heShangJiJu 0 == 2 ∧ heShangJiJu 1 == 1 := by
  decide

/-- 六十甲子序位。 -/
def jiaziIdx (g b : Nat) : Nat :=
  let d := (g + 10 - b) % 10
  let t := (d / 2) % 5
  (b + 12 * t) % 60

def jiaziName (i : Nat) : String :=
  ganNames.getD (i % 10) "" ++ zhiNames.getD (i % 12) ""

def yinChaDay (b : Nat) : Nat := jiaziIdx ((b + 2 + 2 * (b / 3)) % 10) b

theorem yinCha_twelve :
    (List.range 12).map yinChaDay == [12,13,14,27,28,29,42,43,44,57,58,59] ∧
    (List.range 12).map (fun b => jiaziName (yinChaDay b)) ==
      ["丙子","丁丑","戊寅","辛卯","壬辰","癸巳","丙午","丁未","戊申","辛酉","壬戌","癸亥"] := by
  decide

/-- 底本阴差阳错日只列 11 日：脱丙午（42）、壬戌（58），多庚戌（46）。 -/
def yinChaBook : List Nat := [27,28,29,43,44,57,46,59,12,13,14]

theorem yinChaBook_diff :
    yinChaBook.length == 11 ∧
    (List.range 12).filter (fun b => !(yinChaBook.contains (yinChaDay b))) == [6,10] ∧
    jiaziName 42 == "丙午" ∧ jiaziName 58 == "壬戌" ∧ jiaziName 46 == "庚戌" ∧
    (List.range 60).filter (fun i =>
      yinChaBook.contains i && !((List.range 12).map yinChaDay).contains i) == [46] := by
  decide

/-- 十二建星：建除满平定执破危成收开闭；黄道 除危定执成开，黑道 建满平收闭破。 -/
def jianXing : List String := ["建","除","满","平","定","执","破","危","成","收","开","闭"]
def jianXingHuang : List Bool :=
  [false,true,false,false,true,true,false,true,true,false,true,false]

theorem jianXing_huangHei :
    jianXingHuang.length == 12 ∧
    ((List.range 12).filter (fun i => jianXingHuang.getD i false)).length == 6 ∧
    ((List.range 12).filter (fun i => !(jianXingHuang.getD i false))).length == 6 ∧
    ([1,7,4,5,8,10].all (fun i => jianXingHuang.getD i false)) = true ∧
    ([0,2,3,9,6,11].all (fun i => !(jianXingHuang.getD i false))) = true := by decide

/-- 五行合婚二十五对（男行 × 女列，行序 木火土金水）：真＝吉。 -/
def hunPei : List (List Bool) :=
  [ [false,true,false,true,true],    -- 男木：女木凶 女火吉 女土凶 女金吉 女水吉
    [true,false,true,false,false],   -- 男火：女木吉 女火凶 女土吉 女金凶 女水凶
    [false,true,true,true,false],    -- 男土：女木凶 女火吉 女土吉 女金吉 女水凶
    [false,false,true,false,true],   -- 男金：女木凶 女火凶 女土吉 女金凶 女水吉
    [true,false,false,true,true] ]   -- 男水：女木吉 女火凶 女土凶 女金吉 女水吉

/-- 男克女五对全凶、相生十对全吉、同五行二吉（水水土土）三凶、女克男一吉（男木女金）四凶。 -/
theorem hunPei_rule :
    ((List.range 5).map (fun m => !((hunPei.getD m []).getD ((m + 2) % 5) true))).all (· == true) = true ∧
    ((List.range 5).map (fun m => (hunPei.getD m []).getD ((m + 1) % 5) false)).all (· == true) = true ∧
    ((List.range 5).map (fun m => (hunPei.getD m []).getD ((m + 4) % 5) false)).all (· == true) = true ∧
    ([0,1,2,3,4].map (fun m => (hunPei.getD m []).getD m false) == [false,false,true,false,true]) ∧
    ([0,1,2,3,4].map (fun m => (hunPei.getD m []).getD ((m + 3) % 5) false) ==
      [true,false,false,false,false]) ∧
    (hunPei.all (fun row => row.length == 5)) = true := by decide

/-- 二十五对中吉十三、凶十二。 -/
theorem hunPei_count :
    (hunPei.all (fun row => row.length == 5)) = true ∧
    ((hunPei.map (fun row => (row.filter (fun b => b)).length)).foldl (· + ·) 0) == 13 ∧
    ((hunPei.map (fun row => (row.filter (fun b => !b)).length)).foldl (· + ·) 0) == 12 := by
  decide

/-! ## 五、财位、灾难年、流年冲克、年命桃花 -/

/-- 十干禄位（与四柱同）：甲寅 乙卯 丙戊巳 丁己午 庚申 辛酉 壬亥 癸子。 -/
def lu : List Nat := [2,3,5,6,5,6,8,9,11,0]

/-- 地支五行（0 木 1 火 2 土 3 金 4 水）。 -/
def zhiWuXing : List Nat := [4,2,0,0,2,1,1,2,3,3,2,4]

/-- 十二生肖财位（底本 p.57–58）：我克者为财。 -/
def shengCai : List (List Nat) :=
  [[6,5],[11,0],[4,10,1,7],[4,10,1,7],[11,0],[8,9],
   [8,9],[11,0],[2,3],[2,3],[11,0],[5,6]]

/-- 财位支恰为「我克五行」（五行＋2）之支。 -/
theorem caiWei_rule :
    ((List.range 12).map (fun s =>
      (shengCai.getD s []).length ==
          ((List.range 12).filter (fun z => zhiWuXing.getD z 0 == (zhiWuXing.getD s 0 + 2) % 5)).length &&
        ((List.range 12).filter (fun z => zhiWuXing.getD z 0 == (zhiWuXing.getD s 0 + 2) % 5)).all
          (fun z => (shengCai.getD s []).contains z))).all (· == true) = true := by decide

/-- 十二生肖灾难年（底本 p.58–60）：注称「生肖相冲、相害年有灾」。 -/
def zaiNanBook : List (List Nat) :=
  [[6,7],[4,6],[5,8],[4,9],[10,3],[2,8],[0,1],[1,0],[2,11],[3,10],[4,9],[8,5]]

/-- 除丑、巳二年外，灾难年皆＝冲∪害（冲＝支＋6，害＝(19－支) mod 12）。 -/
theorem zaiNan_chongHai :
    (((List.range 12).filter (fun z => z != 1 && z != 5)).map (fun z =>
      (zaiNanBook.getD z []).contains ((z + 6) % 12) &&
      (zaiNanBook.getD z []).contains ((19 + 12 - z) % 12))).all (· == true) = true := by decide

/-- 丑年书作「辰午」：午为害、辰为破，当有之冲「未」反缺。 -/
theorem zaiNan_chou :
    (zaiNanBook.getD 1 []).contains 6 = true ∧
    (zaiNanBook.getD 1 []).contains 4 = true ∧
    (zaiNanBook.getD 1 []).contains 7 = false ∧
    (1 + 6) % 12 == 7 := by decide

/-- 巳年书作「寅申」：寅为害、申为刑（寅巳申三刑），当有之冲「亥」反缺。 -/
theorem zaiNan_si :
    (zaiNanBook.getD 5 []).contains 2 = true ∧
    (zaiNanBook.getD 5 []).contains 8 = true ∧
    (zaiNanBook.getD 5 []).contains 11 = false ∧
    (5 + 6) % 12 == 11 := by decide

/-- 十二生肖流年冲克（底本 p.59–60）：以克我者为灾。 -/
def liuNianKe : List (List Nat) :=
  [[4,10,1,7],[2,3],[8,9],[8,9],[2,3],[11,0],[11,0],[2,3],[5,6],[5,6],[2,3],[4,10,1,7]]

theorem liuNianKe_rule :
    ((List.range 12).map (fun s =>
      (liuNianKe.getD s []).length ==
          ((List.range 12).filter (fun z => zhiWuXing.getD z 0 == (zhiWuXing.getD s 0 + 3) % 5)).length &&
        ((List.range 12).filter (fun z => zhiWuXing.getD z 0 == (zhiWuXing.getD s 0 + 3) % 5)).all
          (fun z => (liuNianKe.getD s []).contains z))).all (· == true) = true := by decide

/-- 阳宅年命桃花＝三合局沐浴位（与四柱年支桃花同法）：申子辰酉、巳酉丑午、寅午戌卯、亥卯未子。 -/
def nianMingTaoHua (z : Nat) : Nat := [9,6,3,0].getD (z % 4) 0

theorem taoHua_table :
    (List.range 12).map nianMingTaoHua == [9,6,3,0,9,6,3,0,9,6,3,0] ∧
    ([9,6,3,0].all (fun b => [0,3,6,9].contains b)) = true := by decide

/-! ## 六、八宫主事、子女论、催丁配对 -/

/-- 八宫（后天卦序 乾坎艮震巽离坤兑）主事：五行码（0 木 1 火 2 土 3 金 4 水）、阴阳（真＝阳宫）、人物。 -/
def gongWuXing : List Nat := [3,4,2,0,0,1,2,3]
def gongYang : List Bool := [true,true,true,true,false,false,false,false]
def gongRenWu : List String := ["老父","中男","少男","长男","长女","中女","老母","少女"]

/-- 八宫人物即父母三男三女；阳宫四（乾坎艮震）、阴宫四（巽离坤兑）；五行按卦（乾兑金、震巽木、坎水、离火、坤艮土）。 -/
theorem baGong_zhuShi :
    gongRenWu.eraseDups.length == 8 ∧
    (gongYang.all (fun b => b) == false) ∧
    ((List.range 8).filter (fun i => gongYang.getD i false)).length == 4 ∧
    gongWuXing == [3,4,2,0,0,1,2,3] := by decide

/-- 八宫论子女（阳宅八宫）：震坎艮三方（三男）皆高子多无女，巽离兑三方（三女）皆高女多无子；
    无乾无坤不生育；巽高先生女、艮高先生男、震高儿女全。 -/
theorem baGong_ziNv :
    ([3,1,2].map (fun i => gongRenWu.getD i "") == ["长男","中男","少男"]) ∧
    ([4,5,7].map (fun i => gongRenWu.getD i "") == ["长女","中女","少女"]) ∧
    ([0,6].map (fun i => gongRenWu.getD i "") == ["老父","老母"]) := by decide

/-- 九星论子女：生气、延年、天医（三吉星）得位先生男；辅弼、绝命、五鬼、六煞、祸害得位先生女。 -/
theorem jiuXing_ziNv :
    ([0,1,2].all (fun s => starJi.getD s false)) = true ∧
    ([3,4,5,6].all (fun s => !(starJi.getD s false))) = true ∧
    ([0,1,2,3,4,5,6].length) == 7 := by decide

/-- 催丁四对（雌雄交媾）：乾与坤、兑与艮、坎与离、震与巽——以后天卦序记之。 -/
def cuiDing : List (Nat × Nat) := [(0,6),(7,2),(1,5),(3,4)]

/-- 后天卦序 → 先天数（乾 1、坎 6、艮 7、震 4、巽 5、离 3、坤 8、兑 2）。 -/
def xianTianOfHouTian : List Nat := [1,6,7,4,5,3,8,2]

/-- 四对皆为先天对宫（先天数之和皆 9）；其中坎离一对兼为后天对宫（后天序差 4）。 -/
theorem cuiDing_pairs :
    (cuiDing.all (fun p =>
      xianTianOfHouTian.getD p.1 0 + xianTianOfHouTian.getD p.2 0 == 9)) = true ∧
    ((cuiDing.filter (fun p => (p.1 + 4) % 8 == p.2)).length) == 1 ∧
    ((cuiDing.filter (fun p => (p.1 + 4) % 8 == p.2)).getD 0 (0,0)) == (1,5) := by decide

/-- 先后天卦位对照（通例）：先天乾→后天离、先天坤→后天坎、先天离→后天震、先天坎→后天兑、
    先天震→后天艮、先天巽→后天坤、先天兑→后天巽、先天艮→后天乾（后天序）。 -/
def xianToHou : List Nat := [5,6,3,1,4,2,7,0]  -- 按先天卦序 乾兑离震巽坎艮坤

theorem xianToHou_rule :
    xianToHou.length == 8 ∧ xianToHou.eraseDups.length == 8 := by decide

end ShenYunYangZhai
