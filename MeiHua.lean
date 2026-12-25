/-!
# 太素梅花易数 · 三法同例与「卦以八除，爻以六除」

底本《太素梅花易数》「按字起卦法」三家对比（同例「信男」二字）：

1. 邵伟华《周易与预测学》：信 9 划、男 7 划 → 乾上艮下＝天山遁；总 16 划 → 4 爻动 → 风山渐。
2. 沈柏春《梅花易数预测学》：有折算一划，信 10、男 10 → 兑上兑下＝兑为泽；总 20 → 2 爻动 → 泽雷随。
3. 张延生《易学入门》：同沈取 10、10 → 兑为泽；动爻用「上卦数＋下卦数」＝2＋2＝4 → 4 爻动 → 水泽节。
4. 三家同用「卦以八除、爻以六除」（余 0 作坤／作六），异处只在取数规则：
   邵、沈用两字笔画总和取动爻，张用重卦总数（上下卦数之和）取动爻。
5. 八卦先天数：乾1 兑2 离3 震4 巽5 坎6 艮7 坤8；八卦三爻位串八种互异（2³ 全覆盖）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 八卦先天数。 -/
def mhXianTian : List (String × Nat) :=
  [("乾",1),("兑",2),("离",3),("震",4),("巽",5),("坎",6),("艮",7),("坤",8)]

/-- 数取卦：除以八取余，余 0 作坤（「卦以八除」）。 -/
def mhGuaOf (n : Nat) : String :=
  let r := n % 8
  let r := if r == 0 then 8 else r
  match r with
  | 1 => "乾" | 2 => "兑" | 3 => "离" | 4 => "震"
  | 5 => "巽" | 6 => "坎" | 7 => "艮" | _ => "坤"

/-- 数取爻：除以六取余，余 0 作上爻六（「爻以六除」）。 -/
def mhYaoOf (n : Nat) : Nat :=
  let r := n % 6
  if r == 0 then 6 else r

/-- 卦数（先天数）。 -/
def mhShu (g : String) : Nat :=
  match mhXianTian.find? (fun p => p.1 == g) with
  | some p => p.2
  | none => 0

/-- 八经卦三爻位串（自下而上，1 阳 0 阴）。 -/
def mhBits : List (String × List Nat) :=
  [("乾",[1,1,1]),("兑",[1,1,0]),("离",[1,0,1]),("震",[1,0,0]),
   ("巽",[0,1,1]),("坎",[0,1,0]),("艮",[0,0,1]),("坤",[0,0,0])]

/-- 取卦之三爻位串。 -/
def mhGuaBits (g : String) : List Nat :=
  match mhBits.find? (fun p => p.1 == g) with
  | some p => p.2
  | none => []

/-- 重卦位串：下卦在前、上卦在后（初爻至六爻）。 -/
def mhChong (up low : String) : List Nat := mhGuaBits low ++ mhGuaBits up

/-- 动爻翻位：第 k 爻阴阳互变（k 自下而上，1..6）。 -/
def mhFlip (bits : List Nat) (k : Nat) : List Nat :=
  bits.mapIdx (fun i b => if i + 1 == k then 1 - b else b)

/-- 本例所涉五重卦：位串 → 卦名。 -/
def mhMing : List (List Nat × String) :=
  [([0,0,1,1,1,1],"遁"), ([0,0,1,0,1,1],"渐"), ([1,1,0,1,1,0],"兑"),
   ([1,0,0,1,1,0],"随"), ([1,1,0,0,1,0],"节")]

/-- 位串查卦名。 -/
def mhNameOf (bits : List Nat) : String :=
  match mhMing.find? (fun p => p.1 == bits) with
  | some p => p.2
  | none => "?"

/-- 八卦位串八种互异（2³ 全覆盖）；先天数恰为 1..8。 -/
theorem mhBaGua_bijective :
    (mhBits.map (·.2)).eraseDups.length = 8 ∧
    (mhBits.map (·.2)).all (fun b => b.length == 3) = true ∧
    (mhXianTian.map (·.2)).eraseDups.length = 8 ∧
    (mhXianTian.map (·.2)).all (fun n => n ≥ 1 && n ≤ 8) = true := by decide

/-- 「卦以八除」：数加八不换卦。 -/
theorem mhGuaOf_period8 :
    (List.range 100).all (fun n => mhGuaOf (n + 8) == mhGuaOf n) = true := by decide

/-- 「爻以六除」：数加六不换爻。 -/
theorem mhYaoOf_period6 :
    (List.range 100).all (fun n => mhYaoOf (n + 6) == mhYaoOf n) = true := by decide

/-- 余 0 的归属：8 的倍数作坤，6 的倍数作上爻六。 -/
theorem mhYu0 :
    mhGuaOf 8 = "坤" ∧ mhGuaOf 16 = "坤" ∧ mhYaoOf 6 = 6 ∧ mhYaoOf 12 = 6 := by decide

/-- 邵伟华法（信 9、男 7）：乾上艮下＝遁，16 → 4 爻动，变风山渐。 -/
theorem mhShao :
    mhGuaOf 9 = "乾" ∧ mhGuaOf 7 = "艮" ∧ mhYaoOf (9 + 7) = 4 ∧
    mhNameOf (mhChong "乾" "艮") = "遁" ∧
    mhNameOf (mhFlip (mhChong "乾" "艮") 4) = "渐" := by decide

/-- 沈柏春法（信 10、男 10）：兑上兑下＝兑为泽，20 → 2 爻动，变泽雷随。 -/
theorem mhShen :
    mhGuaOf 10 = "兑" ∧ mhYaoOf (10 + 10) = 2 ∧
    mhNameOf (mhChong "兑" "兑") = "兑" ∧
    mhNameOf (mhFlip (mhChong "兑" "兑") 2) = "随" := by decide

/-- 张延生法（信 10、男 10）：主卦同沈，动爻用「上卦数＋下卦数」＝2＋2＝4 → 4 爻动，变水泽节。 -/
theorem mhZhang :
    mhShu "兑" = 2 ∧ mhShu "兑" + mhShu "兑" = 4 ∧ mhYaoOf 4 = 4 ∧
    mhNameOf (mhChong "兑" "兑") = "兑" ∧
    mhNameOf (mhFlip (mhChong "兑" "兑") 4) = "节" := by decide

/-- 三法同例得三组（本卦位串, 动爻）互不相同：三法不可互换。 -/
theorem mhSanFa_yi :
    (mhChong "乾" "艮", mhYaoOf (9 + 7)) ≠ (mhChong "兑" "兑", mhYaoOf (10 + 10)) ∧
    (mhChong "乾" "艮", mhYaoOf (9 + 7)) ≠ (mhChong "兑" "兑", mhYaoOf (mhShu "兑" + mhShu "兑")) ∧
    (mhChong "兑" "兑", mhYaoOf (10 + 10)) ≠ (mhChong "兑" "兑", mhYaoOf (mhShu "兑" + mhShu "兑")) := by decide

/-- 动爻取数之差：同一例上「笔画总和」与「卦数之和」余数不同（16%6=4 vs 8%6=2；20%6=2 vs 4%6=4）。 -/
theorem mhDongYao_quShu_cha :
    (9 + 7) % 6 = 4 ∧ (1 + 7) % 6 = 2 ∧ (10 + 10) % 6 = 2 ∧ (2 + 2) % 6 = 4 := by decide

/-- 三家共同的取模结构：上卦、下卦皆由同一「八除」函数得，动爻皆由「六除」函数得。 -/
theorem mhSanFa_tongMo :
    mhGuaOf 9 = mhGuaOf 1 ∧ mhGuaOf 7 = mhGuaOf 7 ∧ mhGuaOf 10 = mhGuaOf 2 ∧
    mhYaoOf 16 = mhYaoOf 4 ∧ mhYaoOf 20 = mhYaoOf 2 ∧ mhYaoOf 4 = mhYaoOf 4 := by decide
