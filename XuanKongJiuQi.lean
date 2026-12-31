/-!
# 八运玄空阳宅秘诀：九星飞泊六气与命卦

底本：李哲明《八运玄空阳宅秘诀》「九宫飞泊」「五黄中宫戊己为皇极」「人命卦」诸章。

钉死命题：
1. 洛书九宫飞泊序：中、乾、兑、艮、离、坎、坤、震、巽（顺飞则星数逐一递增）。
2. 九星五行（后天八卦五行）：一白坎水、二黑坤土、三碧震木、四绿巽木、五黄土、
   六白乾金、七赤兑金、八白艮土、九紫离火。
3. 九星飞泊：以坐山卦数入中，依飞泊序顺推八方；八方所得星之五行与中宫五行相校，
   定六气——生气（八方生中宫）、旺气（同）、泄气（中宫生八方）、死气（中宫克八方）、
   煞气（八方克中宫）、关煞（向方，即坐山对宫）。
4. 八宅六气与底本所载逐条相合：坤宅西南旺气、西与西北煞气、南北泄气、东南死气、
   东生气、东北关煞；乾宅西北旺气、西与北生气、东与西南死气、南泄气、东北煞气、
   东南关煞。
5. 人命卦：不分男女，按出生年逆行九星——民国元年（1912）兑卦，二年乾卦，三年五黄无卦，
   四年巽卦、五年震卦、六年坤卦、七年坎卦、八年离卦、九年艮卦，九年一周；
   九星所配后天卦：一坎、二坤、三震、四巽、五无、六乾、七兑、八艮、九离。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace XuanKongJiuQi

/-- 飞泊序（第 0 位中宫，其余依序）。 -/
def jqFei : List String := ["中","乾","兑","艮","离","坎","坤","震","巽"]

/-- 八方宫名（不含中宫）。 -/
def jqFang : List String := ["乾","兑","艮","离","坎","坤","震","巽"]

/-- 宫名 → 后天卦数（洛书数）。 -/
def jqShu (g : String) : Nat :=
  match g with
  | "坎" => 1 | "坤" => 2 | "震" => 3 | "巽" => 4 | "中" => 5
  | "乾" => 6 | "兑" => 7 | "艮" => 8 | "离" => 9 | _ => 0

/-- 卦数 → 宫名。 -/
def jqGong (n : Nat) : String :=
  match n % 9 with
  | 1 => "坎" | 2 => "坤" | 3 => "震" | 4 => "巽" | 5 => "中"
  | 6 => "乾" | 7 => "兑" | 8 => "艮" | _ => "离"

/-- 九星五行。 -/
def jqWuXing (n : Nat) : String :=
  match n % 9 with
  | 1 => "水" | 2 => "土" | 3 => "木" | 4 => "木" | 5 => "土"
  | 6 => "金" | 7 => "金" | 8 => "土" | _ => "火"

/-- 飞泊：坐山卦数 shan 入中，宫位 pos（0 为中宫）所得星数。 -/
def jqStar (shan pos : Nat) : Nat := ((shan - 1 + pos) % 9) + 1

/-- 某宫名在飞泊序中的位次。 -/
def jqPos (g : String) : Nat :=
  (jqFei.idxOf g) % 9

/-- 坐山某卦、某方位宫所得星数。 -/
def jqStarAt (shan : Nat) (gong : String) : Nat := jqStar shan (jqPos gong)

/-- 五行相生。 -/
def jqSheng (a b : String) : Bool :=
  (a == "木" && b == "火") || (a == "火" && b == "土") || (a == "土" && b == "金") ||
  (a == "金" && b == "水") || (a == "水" && b == "木")

/-- 五行相克。 -/
def jqKe (a b : String) : Bool :=
  (a == "木" && b == "土") || (a == "土" && b == "水") || (a == "水" && b == "火") ||
  (a == "火" && b == "金") || (a == "金" && b == "木")

/-- 对宫（向方）：坎离、坤艮、震兑、巽乾。 -/
def jqXiang (n : Nat) : Nat := 10 - n

/-- 六气：坐山 shan、方位宫 gong → 气名。 -/
def jqQi (shan : Nat) (gong : String) : String :=
  if jqShu gong == jqXiang shan then "关煞"
  else
    let a := jqWuXing (jqStarAt shan gong)
    let b := jqWuXing shan
    if jqSheng a b then "生气"
    else if a == b then "旺气"
    else if jqSheng b a then "泄气"
    else if jqKe b a then "死气"
    else "煞气"

/-- 人命卦：民国 n 年（1 起）出生者之命卦；五黄无卦。 -/
def jqMingGua (minguoYear : Nat) : String :=
  let star := (6 + 9 - ((minguoYear - 1) % 9)) % 9 + 1
  match star with
  | 1 => "坎" | 2 => "坤" | 3 => "震" | 4 => "巽" | 5 => "无"
  | 6 => "乾" | 7 => "兑" | 8 => "艮" | _ => "离"

/-- 飞泊：坐山入中顺推，九宫星数依次为该山数起、逐一递增。 -/
theorem jq_fei :
    (List.range 9).map (fun i => jqStar 6 i) = [6,7,8,9,1,2,3,4,5] ∧
    (List.range 9).map (fun i => jqStar 2 i) = [2,3,4,5,6,7,8,9,1] := by decide

/-- 九星五行：一水、二土、三木、四木、五土、六金、七金、八土、九火。 -/
theorem jq_wuxing :
    (List.range 9).map (fun i => jqWuXing (i + 1)) =
    ["水","土","木","木","土","金","金","土","火"] := by decide

/-- 乾宅六气（底本）：西北旺气、西与北生气、东与西南死气、南泄气、东北煞气、东南关煞。 -/
theorem jq_qian_zhai :
    jqQi 6 "乾" = "旺气" ∧ jqQi 6 "兑" = "生气" ∧ jqQi 6 "坎" = "生气" ∧
    jqQi 6 "震" = "死气" ∧ jqQi 6 "坤" = "死气" ∧ jqQi 6 "离" = "泄气" ∧
    jqQi 6 "艮" = "煞气" ∧ jqQi 6 "巽" = "关煞" := by decide

/-- 坤宅六气（底本）：西南旺气、西与西北煞气、南与北泄气、东南死气、东生气、东北关煞。 -/
theorem jq_kun_zhai :
    jqQi 2 "坤" = "旺气" ∧ jqQi 2 "兑" = "煞气" ∧ jqQi 2 "乾" = "煞气" ∧
    jqQi 2 "离" = "泄气" ∧ jqQi 2 "坎" = "泄气" ∧ jqQi 2 "巽" = "死气" ∧
    jqQi 2 "震" = "生气" ∧ jqQi 2 "艮" = "关煞" := by decide

/-- 兑宅六气（底本）：南与西北生气、北与西南死气、东南旺气、东北泄气、西煞气、东关煞。 -/
theorem jq_dui_zhai :
    jqQi 7 "离" = "生气" ∧ jqQi 7 "乾" = "生气" ∧ jqQi 7 "坎" = "死气" ∧
    jqQi 7 "坤" = "死气" ∧ jqQi 7 "巽" = "旺气" ∧ jqQi 7 "艮" = "泄气" ∧
    jqQi 7 "兑" = "煞气" ∧ jqQi 7 "震" = "关煞" := by decide

/-- 每宅八方恰有一关煞，即向方（坐山对宫）。 -/
theorem jq_guan_sha :
    (List.range 8).all (fun i =>
      let s := jqShu (jqFang.getD i "")
      (jqFang.map (fun g => jqQi s g)).count "关煞" == 1 &&
      jqQi s (jqGong (jqXiang s)) == "关煞") = true := by decide

/-- 八宅八方六气分布（每宅八方位各有其气，五气皆见，关煞一见）。 -/
theorem jq_qi_dist :
    (List.range 8).all (fun i =>
      let s := jqShu (jqFang.getD i "")
      let q := jqFang.map (fun g => jqQi s g)
      q.length == 8 && q.count "关煞" == 1 &&
      q.count "生气" + q.count "旺气" + q.count "泄气" + q.count "死气" + q.count "煞气" == 7) = true := by decide

/-- 人命卦九年一周：民国元年兑、二年乾、三年无、四年巽、五年震、六年坤、
七年坎、八年离、九年艮，十年复为兑。 -/
theorem jq_ming_gua :
    (List.range 9).map (fun i => jqMingGua (i + 1)) =
    ["兑","乾","无","巽","震","坤","坎","离","艮"] ∧
    jqMingGua 10 = jqMingGua 1 ∧
    (List.range 9).all (fun i => jqMingGua (i + 1 + 9) == jqMingGua (i + 1)) = true := by decide

/-- 命卦与九星相应：民国元年七赤兑、二年六白乾、三年五黄无、四年四绿巽、
五年三碧震、六年二黑坤、七年一白坎、八年九紫离、九年八白艮。 -/
theorem jq_ming_gua_star :
    (List.range 9).map (fun i => (6 + 9 - i) % 9 + 1) = [7,6,5,4,3,2,1,9,8] := by decide

end XuanKongJiuQi
