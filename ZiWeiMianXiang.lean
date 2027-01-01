/-!
# 紫微面相学（全新增订版）· 十二宫对应与五行形局（底本 b7_05）

底本：法云居士《紫微面相学》（金星出版社，命理生活新智慧 18-1，2001 年 2 版）。
全书以**紫微斗数命宫主星**断人相貌、体型、性格，属相术类，绝大部分为相貌断语（不入模）。
可复算者三事：

1. **面相十二宫与紫微十二宫次序对应**（第六章，p85–p87）：
   紫微十二宫（一命、二兄弟、三夫妻、四子女、五财帛、六疾厄、七迁移、八交友、九官禄、
   十田宅、十一福德、十二父母）；
   面相十二宫（一命、二财帛、三兄弟、四田宅、五男女、六奴仆、七妻妾、八疾厄、九迁移、
   十官禄、十一福德、十二相貌）。
   二者名目十二全同（唯「夫妻＝妻妾」「子女＝男女」「交友＝奴仆」「父母＝相貌」四名互异），
   而**次序仅三宫同位**（命宫、福德、父母），余九宫皆移（`zm_duiying`、`zm_cixu_3`）。

2. **十四主星五行**（第四章 p77–p81 星曜五行性表，与诸家紫微同）：
   紫微土、天机木、太阳火、武曲金、天同水、廉贞火、天府土、太阴水、贪狼木、巨门水、
   天相水、天梁土、七杀金、破军水。
   第四章第二节所列**顺合形局九组**（武相、武破、机阴、机巨、廉贪、阳梁、廉府、紫杀、武府）
   尽为五行相生；**逆合形局十一组**（武贪、紫贪、机梁、紫破、紫相、同梁、廉破、阳巨、
   日月、廉相、廉杀）尽为五行相克（`zm_shunhe`、`zm_nihe`）。
   底本只列组合、未给复算，今以十四主星五行核之，九＋十一全合。

3. **五行形相归主星**（第四章第二节 p77–p79）：
   木形（贪狼、天机）、金形（武曲、七杀、擎羊、武杀、陀罗、文昌）、
   土形（紫微、天府、天梁、禄存、左辅、紫府）、
   火形（火星、铃星、太阳、廉贞、天魁、天钺、地劫、天空）、
   水形（天同、太阴、巨门、天相、破军、文曲、右弼、同阴、同巨）。
   十四主星各归一行、无一重出（`zm_wuxingren`）。五行形之色（p131）：
   金青白、木黄白带青、土土黄、水黄带暗黑、火古铜或黑发红。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace ZiWeiMianXiang

/-- 紫微十二宫次序（p85）。 -/
def zmGong12 : List String :=
  ["命宫","兄弟","夫妻","子女","财帛","疾厄","迁移","交友","官禄","田宅","福德","父母"]

/-- 面相十二宫次序（p85，与紫微名目稍异、次序亦异）。 -/
def zmMianXiang12 : List String :=
  ["命宫","财帛","兄弟","田宅","男女","奴仆","妻妾","疾厄","迁移","官禄","福德","相貌"]

/-- 十二宫对应（紫微名 → 面相名，p85–p87）。 -/
def zmDuiYing : List (String × String) :=
  [("命宫","命宫"),("兄弟","兄弟"),("夫妻","妻妾"),("子女","男女"),("财帛","财帛"),
   ("疾厄","疾厄"),("迁移","迁移"),("交友","奴仆"),("官禄","官禄"),("田宅","田宅"),
   ("福德","福德"),("父母","相貌")]

/-- 某名在某表之位次（1 起），不在表内给 0。 -/
def zmPos (l : List String) (s : String) : Nat :=
  ((List.range 12).filter (fun i => l.getD i "" == s)).map (fun i => i + 1) |>.headD 0

/-- 十二宫对应为双射；紫微次序与面相次序仅三宫同位（命宫、福德、父母），余九宫皆移。 -/
theorem zm_duiying :
    zmGong12.length == 12 ∧ zmMianXiang12.length == 12 ∧
    (zmGong12.eraseDups.length) == 12 ∧ (zmMianXiang12.eraseDups.length) == 12 ∧
    zmDuiYing.length == 12 ∧
    (zmDuiYing.all (fun p => zmPos zmGong12 p.1 != 0 && zmPos zmMianXiang12 p.2 != 0)) = true ∧
    ((zmDuiYing.map (fun p => zmPos zmGong12 p.1)).eraseDups.length) == 12 ∧
    ((zmDuiYing.map (fun p => zmPos zmMianXiang12 p.2)).eraseDups.length) == 12 ∧
    (zmDuiYing.filter (fun p => zmPos zmGong12 p.1 == zmPos zmMianXiang12 p.2)).map (·.1)
      == ["命宫","福德","父母"] := by decide

/-- 十四主星五行（第四章星曜五行性表）。 -/
def zmSiXing : List (String × String) :=
  [("紫微","土"),("天机","木"),("太阳","火"),("武曲","金"),("天同","水"),("廉贞","火"),
   ("天府","土"),("太阴","水"),("贪狼","木"),("巨门","水"),("天相","水"),("天梁","土"),
   ("七杀","金"),("破军","水")]

/-- 查表。 -/
def zmMap (t : List (String × String)) (k : String) : String :=
  ((t.filter (fun p => p.1 == k)).map (·.2)).headD ""

/-- 五行相生（无序对）。 -/
def zmSheng (a b : String) : Bool :=
  (a == "木" && b == "火") || (a == "火" && b == "木") ||
  (a == "火" && b == "土") || (a == "土" && b == "火") ||
  (a == "土" && b == "金") || (a == "金" && b == "土") ||
  (a == "金" && b == "水") || (a == "水" && b == "金") ||
  (a == "水" && b == "木") || (a == "木" && b == "水")

/-- 五行相克（无序对）。 -/
def zmKe (a b : String) : Bool :=
  (a == "木" && b == "土") || (a == "土" && b == "木") ||
  (a == "土" && b == "水") || (a == "水" && b == "土") ||
  (a == "水" && b == "火") || (a == "火" && b == "水") ||
  (a == "火" && b == "金") || (a == "金" && b == "火") ||
  (a == "金" && b == "木") || (a == "木" && b == "金")

/-- 顺合形局九组（第四章第二节 p80）：命宫双星组合，皆为五行相生。 -/
def zmShunHe : List (String × String) :=
  [("武曲","天相"),("武曲","破军"),("天机","太阴"),("天机","巨门"),("廉贞","贪狼"),
   ("太阳","天梁"),("廉贞","天府"),("紫微","七杀"),("武曲","天府")]

/-- 逆合形局十一组（第四章第二节 p80）：命宫双星组合，皆为五行相克。 -/
def zmNiHe : List (String × String) :=
  [("武曲","贪狼"),("紫微","贪狼"),("天机","天梁"),("紫微","破军"),("紫微","天相"),
   ("天同","天梁"),("廉贞","破军"),("太阳","巨门"),("太阳","太阴"),("廉贞","天相"),
   ("廉贞","七杀")]

/-- 顺合九组尽为五行相生（以十四主星五行复算），且五行对全为生对。 -/
theorem zm_shunhe :
    zmShunHe.length == 9 ∧
    (zmShunHe.map (·.1)).eraseDups.length >= 4 ∧
    (zmShunHe.all (fun p => zmSheng (zmMap zmSiXing p.1) (zmMap zmSiXing p.2))) = true ∧
    (zmShunHe.map (fun p => zmMap zmSiXing p.1 ++ zmMap zmSiXing p.2)).eraseDups.length == 6 := by decide

/-- 逆合十一组尽为五行相克（以十四主星五行复算）。 -/
theorem zm_nihe :
    zmNiHe.length == 11 ∧
    (zmNiHe.all (fun p => zmKe (zmMap zmSiXing p.1) (zmMap zmSiXing p.2))) = true ∧
    (zmNiHe.map (fun p => zmMap zmSiXing p.1 ++ zmMap zmSiXing p.2)).eraseDups.length == 7 := by decide

/-- 十四主星五行表：十四星十四行，木二（贪狼天机）、金二（武曲七杀）、土三（紫微天府天梁）、
    火二（太阳廉贞）、水五（天同太阴巨门天相破军）。 -/
theorem zm_sixing :
    zmSiXing.length == 14 ∧ (zmSiXing.map (·.1)).eraseDups.length == 14 ∧
    (zmSiXing.filter (fun p => p.2 == "木")).length == 2 ∧
    (zmSiXing.filter (fun p => p.2 == "金")).length == 2 ∧
    (zmSiXing.filter (fun p => p.2 == "土")).length == 3 ∧
    (zmSiXing.filter (fun p => p.2 == "火")).length == 2 ∧
    (zmSiXing.filter (fun p => p.2 == "水")).length == 5 := by decide

/-- 五行形相归主星（p77–p79）。 -/
def zmWuXingRen : List (String × List String) :=
  [("木", ["贪狼","天机"]),
   ("金", ["武曲","七杀","擎羊","武杀","陀罗","文昌"]),
   ("土", ["紫微","天府","天梁","禄存","左辅","紫府"]),
   ("火", ["火星","铃星","太阳","廉贞","天魁","天钺","地劫","天空"]),
   ("水", ["天同","太阴","巨门","天相","破军","文曲","右弼","同阴","同巨"])]

/-- 十四主星各归一行、无一重出；五形各有所属。 -/
theorem zm_wuxingren :
    zmWuXingRen.length == 5 ∧
    (zmWuXingRen.map (·.1)) == ["木","金","土","火","水"] ∧
    (zmWuXingRen.map (fun p => p.2.length)) == [2,6,6,8,9] ∧
    (zmSiXing.all (fun s => (zmWuXingRen.filter (fun p => p.2.contains s.1)).length == 1)) = true ∧
    (zmSiXing.all (fun s => (zmWuXingRen.filter (fun p => p.2.contains s.1 && p.1 == s.2)).length == 1)) = true := by decide

end ZiWeiMianXiang
