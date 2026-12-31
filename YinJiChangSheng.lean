/-!
# 阴基阳宅风水资料：杨公救贫长生水法十二向出方表

底本：《阴基、阳宅风水资料》材料之八「立向要旨」（p22–23）「(2) 救贫水法：也称杨公的长生水法」。

原文：
- 长生水法以双山而论，每两山为一组：壬子、癸丑、艮寅、甲卯、乙辰、巽巳、
  丙午、丁未、坤申、庚酉、辛戌、乾亥。
- 四局三合：申子辰合成水局（生申旺子墓辰，坤壬乙从之）；巳酉丑合成金局
  （生巳旺酉墓丑，巽庚癸从之）；寅午戌合成火局（生寅旺午墓戌，艮丙辛从之）；
  亥卯未合成木局（生亥旺卯墓未，乾甲丁从之）。
- 表分四生向、四旺向、四墓向三格，每格各出三／二方：生向、旺向各三出方
  （正库消水、借库／自旺衰方、禄存（沐浴）水）；墓向各二出方
  （正养向绝方消水、墓向绝方消水）。

钉死命题（全部以十二双山索引 0 壬子…11 乾亥 复算）：
1. 四局生旺墓双山：水 (坤申 壬子 乙辰)、金 (巽巳 庚酉 癸丑)、
   火 (艮寅 丙午 辛戌)、木 (乾亥 甲卯 丁未)；每局长生十二位即
   生位起顺行十二双山，恰遍历十二双山一次。
2. 四生向（乾亥 艮寅 巽巳 坤申）第一出方＝本局墓（正库）；
   第二出方＝正库顺行三位（即他局之墓，借库）；第三出方＝本局沐浴位（禄存水）。
3. 四旺向（壬子 甲卯 丙午 庚酉）第一出方＝本局墓（正库）；
   第二出方＝本局衰位（自旺衰方）；第三出方＝本局沐浴位（沐浴消水）。
4. 四墓向（癸丑 乙辰 丁未 辛戌）第一出方＝该向作「养」之局（养局）的绝位
   （正养向绝方）；第二出方＝本局（向作墓之局）绝位（墓向绝方）。
5. 十二向恰为十二双山各一次，四生／四旺／四墓各四，合计 20 条出方
   （8×3＋4×2 应为 8×3＝24 加 4×2＝8，共 32 条，分列于 12 向）。
6. 原文「以上皆合杨公救贫进神水法……若不合以上出法，由别方出水皆为杨公退神水法」。

刊误：p23 庚酉向第三条原文作「不出丙午为沐浴消水」，「不出」当为「水出」。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace YinJiChangSheng

/-- 十二双山（顺时针，0 壬子 … 11 乾亥）。 -/
def csShuangShan : List String :=
  ["壬子","癸丑","艮寅","甲卯","乙辰","巽巳","丙午","丁未","坤申","庚酉","辛戌","乾亥"]

/-- 四局名（0 水 1 金 2 火 3 木）。 -/
def csJu : List String := ["水","金","火","木"]

/-- 四局长生位（双山索引）：水坤申 8、金巽巳 5、火艮寅 2、木乾亥 11。 -/
def csSheng : List Nat := [8,5,2,11]

/-- 四局帝旺位：水壬子 0、金庚酉 9、火丙午 6、木甲卯 3。 -/
def csWang : List Nat := [0,9,6,3]

/-- 四局墓位：水乙辰 4、金癸丑 1、火辛戌 10、木丁未 7。 -/
def csMu : List Nat := [4,1,10,7]

/-- 四局三合所从之三干（坤壬乙／巽庚癸／艮丙辛／乾甲丁）。 -/
def csGan : List (List String) :=
  [["坤","壬","乙"],["巽","庚","癸"],["艮","丙","辛"],["乾","甲","丁"]]

/-- 长生十二位名。 -/
def csShiEr : List String :=
  ["生","沐","冠","临","旺","衰","病","死","墓","绝","胎","养"]

/-- 某局长生十二位所居双山（生位起顺行）。 -/
def csGong (j : Nat) : List Nat :=
  (List.range 12).map (fun k => (csSheng.getD j 0 + k) % 12)

/-- 十二向（前四生向、中四旺向、后四墓向）。 -/
def csXiang : List String :=
  ["乾亥","艮寅","巽巳","坤申","壬子","甲卯","丙午","庚酉","癸丑","乙辰","丁未","辛戌"]

/-- 十二向之双山索引。 -/
def csXiangShan : List Nat := [11,2,5,8,0,3,6,9,1,4,7,10]

/-- 十二向所属之局（0 水 1 金 2 火 3 木）：生向为本局生、旺向为本局旺、墓向为本局墓。 -/
def csXiangJu : List Nat := [3,2,1,0,0,3,2,1,1,0,3,2]

/-- 第一出方（生向／旺向：正库；墓向：正养向绝方）。 -/
def csChu1 : List Nat := [7,10,1,4,4,7,10,1,11,2,5,8]

/-- 第一出方名目。 -/
def csMing1 : List String :=
  ["正库","正库","正库","正库","正库","正库","正库","正库",
   "正养向绝方","正养向绝方","正养向绝方","正养向绝方"]

/-- 第二出方（生向：借库；旺向：自旺衰方；墓向：墓向绝方）。 -/
def csChu2 : List Nat := [10,1,4,7,1,4,7,10,2,5,8,11]

/-- 第二出方名目。 -/
def csMing2 : List String :=
  ["借库","借库","借库","借库","自旺衰方","自旺衰方","自旺衰方","自旺衰方",
   "墓向绝方","墓向绝方","墓向绝方","墓向绝方"]

/-- 第三出方（仅生向、旺向八向：禄存水／沐浴消水）。 -/
def csChu3 : List Nat := [0,3,6,9,9,0,3,6]

/-- 第三出方名目。 -/
def csMing3 : List String :=
  ["禄存水","禄存水","禄存水","禄存水","沐浴","沐浴","沐浴","沐浴"]

/-- 墓向作「养」之局（癸丑养于火、乙辰养于金、丁未养于水、辛戌养于木）。 -/
def csYangJu : List Nat := [2,1,0,3]

/-- 四生向所借之库（他局之墓）。 -/
def csJieKu : List Nat := [10,1,4,7]

/-- 局 j 之生旺墓三双山。 -/
def csJuSan (j : Nat) : List Nat :=
  [csSheng.getD j 0, csWang.getD j 0, csMu.getD j 0]

/-- 十二向表合计条目数（8 向各 3 条＋4 向各 2 条＝32 条）。 -/
theorem cs_entry_count :
    csChu1.length = 12 ∧ csChu2.length = 12 ∧ csChu3.length = 8 ∧
    csChu1.length + csChu2.length + csChu3.length = 32 := by decide

/-- 四局生旺墓：水坤申壬子乙辰、金巽巳庚酉癸丑、火艮寅丙午辛戌、木乾亥甲卯丁未。 -/
theorem cs_ju_sanhe :
    (List.range 4).map csJuSan = [[8,0,4],[5,9,1],[2,6,10],[11,3,7]] ∧
    csSheng = [8,5,2,11] ∧ csWang = [0,9,6,3] ∧ csMu = [4,1,10,7] := by decide

/-- 长生十二位：生位起顺行，生 k=0、旺 k=4、墓 k=8，每局遍历十二双山一次。 -/
theorem cs_changsheng_cycle :
    (List.range 4).all (fun j =>
      csGong j == (List.range 12).map (fun k => (csSheng.getD j 0 + k) % 12)) = true ∧
    (List.range 4).all (fun j =>
      (List.range 12).all (fun k => (csGong j).count k == 1)) = true ∧
    (List.range 4).all (fun j =>
      (csGong j).getD 0 99 == csSheng.getD j 0 &&
      (csGong j).getD 4 99 == csWang.getD j 0 &&
      (csGong j).getD 8 99 == csMu.getD j 0) = true := by decide

/-- 十二向为十二双山各一次：四生向＝四局生位，四旺向＝四局旺位，四墓向＝四局墓位。 -/
theorem cs_xiang_cover :
    csXiangShan.length = 12 ∧
    (List.range 12).all (fun k => csXiangShan.count k == 1) = true ∧
    csXiangShan.take 4 == [11,2,5,8] ∧
    (csXiangShan.drop 4).take 4 == [0,3,6,9] ∧
    csXiangShan.drop 8 == [1,4,7,10] ∧
    (List.range 4).all (fun i => csSheng.contains (csXiangShan.getD i 0)) = true ∧
    (List.range 4).all (fun i => csWang.contains (csXiangShan.getD (i + 4) 0)) = true ∧
    (List.range 4).all (fun i => csMu.contains (csXiangShan.getD (i + 8) 0)) = true := by decide

/-- 生向、旺向第一出方（正库）＝本局墓位。 -/
theorem cs_zhengku :
    (List.range 8).all (fun i =>
      csChu1.getD i 99 == csMu.getD (csXiangJu.getD i 0) 0) = true := by decide

/-- 生向第二出方（借库）＝正库顺行三位，且为他局之墓（非本局墓）。 -/
theorem cs_jieku :
    (List.range 4).all (fun i =>
      csChu2.getD i 99 == (csChu1.getD i 0 + 3) % 12 &&
      csChu2.getD i 99 != csMu.getD (csXiangJu.getD i 0) 0 &&
      csMu.contains (csChu2.getD i 99)) = true := by decide

/-- 生向第三出方（禄存水）＝本局沐浴位（长生位顺行一位）。 -/
theorem cs_lucun :
    (List.range 4).all (fun i =>
      csChu3.getD i 99 == (csSheng.getD (csXiangJu.getD i 0) 0 + 1) % 12) = true := by decide

/-- 旺向第二出方（自旺衰方）＝本局衰位（长生位顺行五位）。 -/
theorem cs_shuai :
    (List.range 4).all (fun i =>
      csChu2.getD (i + 4) 99 == (csSheng.getD (csXiangJu.getD (i + 4) 0) 0 + 5) % 12) = true := by decide

/-- 旺向第三出方（沐浴消水）＝本局沐浴位。 -/
theorem cs_muyu :
    (List.range 4).all (fun i =>
      csChu3.getD (i + 4) 99 == (csSheng.getD (csXiangJu.getD (i + 4) 0) 0 + 1) % 12) = true := by decide

/-- 墓向：向恰为该向所养之局（csYangJu）的养位（长生顺行十一位），
第一出方（正养向绝方）＝该局绝位（顺行九位）。 -/
theorem cs_mu_yangjue :
    (List.range 4).all (fun i =>
      csXiangShan.getD (i + 8) 99 == (csSheng.getD (csYangJu.getD i 0) 0 + 11) % 12 &&
      csChu1.getD (i + 8) 99 == (csSheng.getD (csYangJu.getD i 0) 0 + 9) % 12) = true := by decide

/-- 墓向第二出方（墓向绝方）＝本局绝位（长生顺行九位）。 -/
theorem cs_mu_jue :
    (List.range 4).all (fun i =>
      csChu2.getD (i + 8) 99 == (csSheng.getD (csXiangJu.getD (i + 8) 0) 0 + 9) % 12) = true := by decide

/-- 四局三干：坤壬乙／巽庚癸／艮丙辛／乾甲丁，共十二干互异。 -/
theorem cs_sanhe_gan :
    csGan = [["坤","壬","乙"],["巽","庚","癸"],["艮","丙","辛"],["乾","甲","丁"]] ∧
    csGan.length = 4 ∧
    csGan.all (fun l => l.length == 3) = true ∧
    csGan.flatten.eraseDups.length = 12 := by decide

/-- 出方不冲本向：任一说出方皆异于本向双山。 -/
theorem cs_no_self :
    (List.range 12).all (fun i =>
      csChu1.getD i 99 != csXiangShan.getD i 0 &&
      csChu2.getD i 99 != csXiangShan.getD i 0) = true ∧
    (List.range 8).all (fun i => csChu3.getD i 99 != csXiangShan.getD i 0) = true := by decide

/-- 十二向分属四局，每局恰三向（一生一旺一墓）。 -/
theorem cs_ju_xiang_count :
    (List.range 4).map (fun j => (List.range 12).countP (fun i => csXiangJu.getD i 0 == j)) =
    [3,3,3,3] := by decide

end YinJiChangSheng
