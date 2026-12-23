import JiuGongFenYe

/-!
# 遁甲演义 · 九星分野

《遁甲演义》卷一「推九星分野吉凶」：
「乾宫西北属周秦之分，在天文至胃初度隶焉。
坎位北方，应冀州晋魏之分，在天文觜至井十二度隶焉。
艮宫东北，应兖州韩郑之分，在天文角亢之南，氐宿之北隶焉。
震位东方，属齐国之分，在天文氐四至尾初度隶焉。
巽居东南，应荆州之分，在天文井鬼之翼轸之初隶焉。
离居南位，应扬州吴越之分，在天文南斗牛女隶焉。
坤居西南，应益州之分，在天文觜参初度隶焉。
兑位正西，应梁州卫国之分，在天文牛西室三度隶焉。
中宫应蔡宋之分，在天文氐心西隶焉。寄遁坤宫。」

钉死命题：
1. 九宫州国躔次表齐备：九宫各有州名、国名、躔次，无空位。
2. 与《太乙金镜式经》卷八 gongZhou 逐宫比对：同名四宫（1 冀、7 梁、8 兖、9 扬），
   同域异名一宫（6 周秦 ↔ 雍州），异名四宫（2 益/荆、3 齐/青、4 荆/徐、5 蔡宋/豫）。
3. 中五寄坤：演义中宫蔡宋寄遁坤宫，坤二本载益州（一宫两属）。

纯 core Lean 4.36，零 sorry。依赖 JiuGongFenYe 模块。
-/

/-- 演义九宫州名（1..9）。 -/
def yanZhou : Nat → String
  | 1 => "冀州" | 2 => "益州" | 3 => "齐" | 4 => "荆州" | 5 => "蔡宋"
  | 6 => "周秦" | 7 => "梁州" | 8 => "兖州" | 9 => "扬州"
  | _ => ""

/-- 演义九宫国名（1..9）。 -/
def yanGuo : Nat → String
  | 1 => "晋魏" | 2 => "益州" | 3 => "齐" | 4 => "荆楚" | 5 => "蔡宋"
  | 6 => "周秦" | 7 => "卫国" | 8 => "韩郑" | 9 => "吴越"
  | _ => ""

/-- 演义九宫躔次（1..9）。 -/
def yanDu : Nat → String
  | 1 => "觜至井十二度" | 2 => "觜参初度" | 3 => "氐四至尾初度"
  | 4 => "井鬼之翼轸之初" | 5 => "氐心西" | 6 => "胃初度"
  | 7 => "牛西室三度" | 8 => "角亢之南氐宿之北" | 9 => "南斗牛女"
  | _ => ""

/-- 九宫州国躔次表齐备：九宫无空位。 -/
theorem fenYe_coverage :
    (List.range 9).all (fun i =>
      yanZhou (i + 1) != "" && yanGuo (i + 1) != "" && yanDu (i + 1) != "") = true := by
  decide

/-- 与太乙卷八 gongZhou 逐宫比对：同名恰四宫（1、7、8、9）。 -/
theorem fenYe_same4 :
    (List.range 9).filter (fun i => yanZhou (i + 1) == gongZhou (i + 1)) = [0, 6, 7, 8] := by
  decide

/-- 同名四宫之州：冀、梁、兖、扬。 -/
theorem fenYe_same_names :
    yanZhou 1 = gongZhou 1 ∧ yanZhou 7 = gongZhou 7 ∧
    yanZhou 8 = gongZhou 8 ∧ yanZhou 9 = gongZhou 9 ∧
    gongZhou 1 = "冀州" ∧ gongZhou 7 = "梁州" ∧ gongZhou 8 = "兖州" ∧ gongZhou 9 = "扬州" := by
  decide

/-- 异名五宫：2 益/荆、3 齐/青、4 荆/徐、5 蔡宋/豫、6 周秦/雍（6 同域异名）。 -/
theorem fenYe_differ5 :
    yanZhou 2 = "益州" ∧ gongZhou 2 = "荆州" ∧
    yanZhou 3 = "齐" ∧ gongZhou 3 = "青州" ∧
    yanZhou 4 = "荆州" ∧ gongZhou 4 = "徐州" ∧
    yanZhou 5 = "蔡宋" ∧ gongZhou 5 = "豫州" ∧
    yanZhou 6 = "周秦" ∧ gongZhou 6 = "雍州" := by
  decide

/-- 中五寄坤：演义中宫蔡宋寄遁坤宫。 -/
def jiKunGong : Nat := 2

/-- 中五寄坤：坤二本载益州，中宫蔡宋又寄坤宫（一宫两属）。 -/
theorem fenYe_jiKun :
    yanZhou 5 = "蔡宋" ∧ yanZhou 2 = "益州" ∧ jiKunGong = 2 := by
  decide
