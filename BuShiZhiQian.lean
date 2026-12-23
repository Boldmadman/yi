/-
  BuShiZhiQian.lean · 《卜筮正宗》以钱代蓍法（启蒙节要）
  底本：启蒙节要「以钱代蓍法」「三背为重，三字为交…重变拆，交变单」
        及诀「两背由来拆，双眉本是单，浑眉交定位，总背是重安」

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死：
  ① 三钱八态 → 单拆重交（7/8/9/6）：一背单、二背拆、三背重、三字交；
  ② 八态分布 1/3/3/1（交一、单三、拆三、重一）；
  ③ 三掷成内卦、再掷成外卦，自下装上；单拆单曰离、拆单拆曰坎、
     单单单曰乾、拆拆拆曰坤；
  ④ 动爻（重、交）变：重变拆（阳变阴）、交变单（阴变阳），余爻不动；
     变卦 = 本卦逐位异或动爻掩码。
-/

namespace BuShiZhiQian

/-- 掷钱：一背为单，二背为拆，三背为重，三字为交。
    背 = true，字 = false；计数背数。 -/
def yaoOfCoins (c1 c2 c3 : Bool) : Nat :=
  let n := (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0)
  if n == 1 then 7        -- 单（少阳）
  else if n == 2 then 8   -- 拆（少阴）
  else if n == 3 then 9   -- 重（老阳）
  else 6                  -- 交（老阴）

/-- 单 = 少阳 7，拆 = 少阴 8，重 = 老阳 9，交 = 老阴 6。 -/
theorem yao_values :
    yaoOfCoins true false false = 7 ∧
    yaoOfCoins true true false = 8 ∧
    yaoOfCoins true true true = 9 ∧
    yaoOfCoins false false false = 6 := by decide

/-- 阳爻：单、重（7、9）。 -/
def isYang (v : Nat) : Bool := v == 7 || v == 9

/-- 动爻：重、交（9、6）。 -/
def isDong (v : Nat) : Bool := v == 9 || v == 6

/-- 八态分布：交 1 态、单 3 态、拆 3 态、重 1 态（共 8 态）。 -/
theorem coin_distribution :
    (List.range 8).countP (fun i =>
      yaoOfCoins (i % 2 == 1) (i / 2 % 2 == 1) (i / 4 % 2 == 1) == 6) = 1 ∧
    (List.range 8).countP (fun i =>
      yaoOfCoins (i % 2 == 1) (i / 2 % 2 == 1) (i / 4 % 2 == 1) == 7) = 3 ∧
    (List.range 8).countP (fun i =>
      yaoOfCoins (i % 2 == 1) (i / 2 % 2 == 1) (i / 4 % 2 == 1) == 8) = 3 ∧
    (List.range 8).countP (fun i =>
      yaoOfCoins (i % 2 == 1) (i / 2 % 2 == 1) (i / 4 % 2 == 1) == 9) = 1 := by decide

/-- 三爻自下而上 → 三爻位编码（阳 1 阴 0，初爻为最低位）。 -/
def trigramOf3 (v1 v2 v3 : Nat) : Nat :=
  (if isYang v1 then 1 else 0) + 2 * (if isYang v2 then 1 else 0) + 4 * (if isYang v3 then 1 else 0)

/-- 诀：单单单曰乾，拆拆拆曰坤，单拆单曰离，拆单拆曰坎（位码 7/0/5/2）。 -/
theorem trigram_examples :
    trigramOf3 7 7 7 = 7 ∧   -- 乾（三连）
    trigramOf3 8 8 8 = 0 ∧   -- 坤（六断）
    trigramOf3 7 8 7 = 5 ∧   -- 离（中虚）
    trigramOf3 8 7 8 = 2 :=  -- 坎（中满）
  by decide

/-- 六爻（自下而上）→ 六位编码：初爻为最低位。 -/
def guaOf6 (v1 v2 v3 v4 v5 v6 : Nat) : Nat :=
  trigramOf3 v1 v2 v3 + 8 * trigramOf3 v4 v5 v6

/-- 重变拆，交变单，余爻仿此：动爻变后之爻数。 -/
def bianYao (v : Nat) : Nat :=
  if v == 9 then 8 else if v == 6 then 7 else v

/-- 变爻律：重（9）变拆（8）为阳变阴，交（6）变单（7）为阴变阳；单拆不动。 -/
theorem bian_rule :
    bianYao 9 = 8 ∧ bianYao 6 = 7 ∧ bianYao 7 = 7 ∧ bianYao 8 = 8 ∧
    isYang 9 = true ∧ isYang (bianYao 9) = false ∧
    isYang 6 = false ∧ isYang (bianYao 6) = true := by decide

/-- 六爻变卦：逐爻取 bianYao。 -/
def bianGua6 (v1 v2 v3 v4 v5 v6 : Nat) : Nat :=
  guaOf6 (bianYao v1) (bianYao v2) (bianYao v3) (bianYao v4) (bianYao v5) (bianYao v6)

/-- 由位码 g（阳 1 阴 0）与动爻掩码 m 造六爻：阳静 7、阳动 9、阴静 8、阴动 6。 -/
def yaoOfBit (yang dong : Bool) : Nat :=
  if yang then (if dong then 9 else 7) else (if dong then 6 else 8)

/-- 变卦 = 本卦逐位异或动爻掩码（64 卦 × 64 掩码全数 decide 钉死）。 -/
theorem bian_is_xor :
    (List.range 64).all (fun g => (List.range 64).all (fun m =>
      let y (i : Nat) : Nat :=
        yaoOfBit ((g / 2 ^ i) % 2 == 1) ((m / 2 ^ i) % 2 == 1)
      guaOf6 (bianYao (y 0)) (bianYao (y 1)) (bianYao (y 2))
             (bianYao (y 3)) (bianYao (y 4)) (bianYao (y 5)) ==
        (g + m - 2 * (g &&& m)))) = true := by decide

/-- 静卦（动爻掩码为 0）变卦即本卦。 -/
theorem bian_static :
    (List.range 64).all (fun g =>
      let y (i : Nat) : Nat := yaoOfBit ((g / 2 ^ i) % 2 == 1) false
      guaOf6 (bianYao (y 0)) (bianYao (y 1)) (bianYao (y 2))
             (bianYao (y 3)) (bianYao (y 4)) (bianYao (y 5)) == g) = true := by decide

/-- 六掷成卦：初、二、三爻为内卦，四、五、上爻为外卦（自下装上）。 -/
def castGua (c : List Bool) : Nat :=
  -- 取前 18 枚钱，三枚一爻
  let yao (i : Nat) : Nat :=
    yaoOfCoins (c.getD (3 * i) false) (c.getD (3 * i + 1) false) (c.getD (3 * i + 2) false)
  guaOf6 (yao 0) (yao 1) (yao 2) (yao 3) (yao 4) (yao 5)

/-- 六掷的 64 种结果：掷币全阳全阴之外的静卦示例——
    三爻皆单（7）者为乾，三爻皆拆（8）者为坤。 -/
theorem cast_examples :
    castGua [true, false, false, true, false, false, true, false, false,
             true, false, false, true, false, false, true, false, false] = 63 ∧
    castGua [true, true, false, true, true, false, true, true, false,
             true, true, false, true, true, false, true, true, false] = 0 := by decide

end BuShiZhiQian
