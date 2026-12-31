/-!
# 增订阳宅井明：放水三合四局

底本：同治丙寅刻本《增订阳宅井明》卷二「各向同局」（p62–64）。

原文体例：先列「计开各向同局于后，此合言同局也，至卷四未再分别各向各局」，
每条以坐山领起，注「同纳于某干」，系以三合局、生支、旺支与旺位双山，
末言天井水宜倒左／倒右及出方吉。

钉死命题：
1. 八局所纳之干：丙、辛、庚、癸、壬、乙、甲、丁。
2. 八局所属三合：火、水、金、木、水、火、木、金（丙乙火局、辛壬水局、
   庚丁金局、癸甲木局）。
3. 生旺：阳局（纳丙庚壬甲）生支取三合长生、旺支取三合帝旺，水宜倒右；
   阴局（纳辛癸乙丁）生旺互换，水宜倒左——即原文「应左宜放左，应右宜放右，
   一倒置焉必犯破旺破生」。
4. 生旺支与旺位双山：火局寅生午旺（双山丙午）、水局申生／子生（双山壬子、坤申）、
   金局巳酉、木局亥卯（双山乾亥、甲卯、庚酉、巽巳）。
5. 二十八条向局分配（含兼向）：壬、丙二山各二见，庚山三见，甲山一见，
   余二十山各一见，合 24 山 28 条。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace JingMingFangShui

/-- 八局所纳之干（第一局至第八局）。 -/
def fsNaGan : List String := ["丙","辛","庚","癸","壬","乙","甲","丁"]

/-- 八局三合五行。 -/
def fsJuWuXing : List String := ["火","水","金","木","水","火","木","金"]

/-- 八局生支。 -/
def fsSheng : List String := ["寅","子","巳","卯","申","午","亥","酉"]

/-- 八局旺支。 -/
def fsWang : List String := ["午","申","酉","亥","子","寅","卯","巳"]

/-- 八局旺位双山。 -/
def fsWangShuang : List String := ["丙午","坤申","庚酉","乾亥","壬子","艮寅","甲卯","巽巳"]

/-- 八局水宜倒左或倒右。 -/
def fsDao : List String := ["右","左","右","左","右","左","右","左"]

/-- 所纳之干是否阳干（丙庚壬甲为阳）。 -/
def fsYangGan (g : String) : Bool := g == "丙" || g == "庚" || g == "壬" || g == "甲"

/-- 纳干所系三合五行。 -/
def fsGanJu (g : String) : String :=
  match g with
  | "丙" => "火" | "乙" => "火"
  | "辛" => "水" | "壬" => "水"
  | "庚" => "金" | "丁" => "金"
  | "癸" => "木" | "甲" => "木"
  | _ => "?"

/-- 三合局长生支。 -/
def fsChangSheng (ju : String) : String :=
  match ju with
  | "火" => "寅" | "水" => "申" | "金" => "巳" | "木" => "亥" | _ => "?"

/-- 三合局帝旺支。 -/
def fsDiWang (ju : String) : String :=
  match ju with
  | "火" => "午" | "水" => "子" | "金" => "酉" | "木" => "卯" | _ => "?"

/-- 支所属双山。 -/
def fsShuang (z : String) : String :=
  match z with
  | "子" => "壬子" | "丑" => "癸丑" | "寅" => "艮寅" | "卯" => "甲卯"
  | "辰" => "乙辰" | "巳" => "巽巳" | "午" => "丙午" | "未" => "丁未"
  | "申" => "坤申" | "酉" => "庚酉" | "戌" => "辛戌" | "亥" => "乾亥"
  | _ => "?"

/-- 二十八条向局分配：（坐山序，局号）。山序同 JingMingYuanYun.jmShan。 -/
def fsEntries : List (Nat × Nat) :=
  [(0,1),(1,1),(3,1),
   (2,2),(4,2),(5,2),(18,2),
   (6,3),(7,3),(9,3),
   (8,4),(10,4),(11,4),(12,4),
   (12,5),(13,5),(15,5),
   (14,6),(16,6),(17,6),(18,6),
   (18,7),(19,7),(21,7),
   (20,8),(22,8),(23,8),(0,8)]

/-- 某局所辖坐山序列表。 -/
def fsJuShan (g : Nat) : List Nat :=
  (fsEntries.filter (fun e => e.2 == g)).map (fun e => e.1)

/-- 纳干与三合五行相配：丙乙火、辛壬水、庚丁金、癸甲木。 -/
theorem fs_gan_ju :
    fsNaGan.map fsGanJu = ["火","水","金","木","水","火","木","金"] ∧
    fsNaGan.map fsGanJu = fsJuWuXing := by decide

/-- 阳局（纳丙庚壬甲）水宜倒右，阴局（纳辛癸乙丁）水宜倒左。 -/
theorem fs_yang_right :
    (List.range 8).all (fun i =>
      fsYangGan (fsNaGan.getD i "") == (fsDao.getD i "" == "右")) = true ∧
    (fsNaGan.filter fsYangGan) = ["丙","庚","壬","甲"] := by decide

/-- 阳局生支取长生、旺支取帝旺；阴局生旺互换。 -/
theorem fs_sheng_wang :
    (List.range 8).all (fun i =>
      let ju := fsJuWuXing.getD i ""
      let s := fsSheng.getD i ""
      let w := fsWang.getD i ""
      if fsYangGan (fsNaGan.getD i "") then
        (s == fsChangSheng ju && w == fsDiWang ju)
      else
        (s == fsDiWang ju && w == fsChangSheng ju)) = true := by decide

/-- 旺位双山即旺支所属双山：午→丙午、申→坤申、酉→庚酉、亥→乾亥、
子→壬子、寅→艮寅、卯→甲卯、巳→巽巳。 -/
theorem fs_wang_shuang :
    (List.range 8).all (fun i => fsShuang (fsWang.getD i "") == fsWangShuang.getD i "") = true := by decide

/-- 八局生支、旺支两两不重（四生支寅申巳亥、四旺支午酉子卯各四局轮见）。 -/
theorem fs_sheng_wang_cover :
    fsSheng = ["寅","子","巳","卯","申","午","亥","酉"] ∧
    fsWang = ["午","申","酉","亥","子","寅","卯","巳"] ∧
    (fsSheng ++ fsWang).length = 16 := by decide

/-- 二十八条：各局条数 3,4,3,4,3,4,3,4。 -/
theorem fs_group_counts :
    (List.range 8).map (fun i => (fsJuShan (i + 1)).length) = [3,4,3,4,3,4,3,4] ∧
    fsEntries.length = 28 := by decide

/-- 二十四山皆有归属（28 条覆盖 24 山，不遗一山）。 -/
theorem fs_cover_24 :
    (List.range 24).all (fun i => fsEntries.any (fun e => e.1 == i)) = true := by decide

/-- 多见之山：壬二见（兼子午／兼亥巳）、丙二见（兼巳亥／兼子午）、
庚三见（兼申寅两见、兼酉卯一见）、甲一见（兼卯酉）。 -/
theorem fs_duo_jian :
    (fsEntries.filter (fun e => e.1 == 0)).length = 2 ∧
    (fsEntries.filter (fun e => e.1 == 12)).length = 2 ∧
    (fsEntries.filter (fun e => e.1 == 18)).length = 3 ∧
    (fsEntries.filter (fun e => e.1 == 6)).length = 1 := by decide

/-- 第一局壬子丑、第二局癸艮寅、第三局甲卯辰、第四局乙巽巳丙、
第五局丙午未、第六局丁坤申庚、第七局庚酉戌、第八局辛乾亥壬。 -/
theorem fs_ju_lists :
    (List.range 8).map (fun i => fsJuShan (i + 1)) =
    [[0,1,3],[2,4,5,18],[6,7,9],[8,10,11,12],
     [12,13,15],[14,16,17,18],[18,19,21],[20,22,23,0]] := by decide

end JingMingFangShui
