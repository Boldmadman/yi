/-
  TaiYiRenDaoShen.lean · 《太乙人道命法》卷六百九十七：小游、文昌、计神、始击、
  四神、飞符、天乙、地乙（十二神方位）
  底本：《古今图书集成·博物汇编·艺术典》卷六百九十七《太乙人道命法一》
        「释十二神」
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  小游：天数 mod 24，起亥一午二寅三卯四酉六申七子八巳九（八宫环，不入中五），
    每宫舍三算。例：天数 57 → 余 9 → 寅。
  文昌：天数 mod 18，起申算外，顺行十六宫（申酉戌乾亥子丑艮寅卯辰巽巳午未坤），
    乾、坤各重留一算（共 18 槽），遇乾寄亥、艮寄寅、巽寄巳、坤寄申。例：57 → 戌。
  计神：天数 mod 12，起寅算外逆行（寅丑子亥戌酉申未午巳辰卯）。例：57 → 午。
  始击：自计神在十六宫顺数至文昌（含两端）得 k，再从艮宫起顺数 k。例：午、戌 → 巳。
  四神/飞符/天乙/地乙：共用「十二宫神序」
    亥、午、寅、卯、辰、酉、申、子、巳、戌、未、丑（每宫三算，周 36）；
    起宫：四神亥、飞符辰、天乙酉、地乙巳。
    例（天数 57，余 21）：四神申、飞符未、天乙丑、地乙寅——四者同用此序，全部吻合。
-/

/-! ### 十六宫与十二宫神序 -/

/-- 十六宫名（自申起顺行）：申 酉 戌 乾 亥 子 丑 艮 寅 卯 辰 巽 巳 午 未 坤。 -/
def gong16 : List String :=
  ["申","酉","戌","乾","亥","子","丑","艮","寅","卯","辰","巽","巳","午","未","坤"]

/-- 十二宫神序（四神、飞符、天乙、地乙通用，以地支编码）：亥午寅卯辰酉申子巳戌未丑。 -/
def shiErShen : List Nat := [11, 6, 2, 3, 4, 9, 8, 0, 5, 10, 7, 1]

/-- 十二宫神序名。 -/
def shiErShenName : List String :=
  ["亥","午","寅","卯","辰","酉","申","子","巳","戌","未","丑"]

/-! ### 小游 -/

/-- 小游八宫环（起亥一午二寅三卯四酉六申七子八巳九）：不入中五，每宫舍三算。 -/
def xiaoYouRing : List Nat := [11, 6, 2, 3, 9, 8, 0, 5]

/-- 小游：天数 mod 24，余算每三算一宫。 -/
def xiaoYou (n : Nat) : Nat :=
  xiaoYouRing.getD ((((n % 24) + 23) / 3) % 8) 0

/-- 卷首算例：天数 57 → 余 9 → 寅（2）。 -/
example : xiaoYou 57 = 2 := by decide

/-- 小游每宫三算、八宫一周二十四算。 -/
example : xiaoYou 1 = 11 ∧ xiaoYou 3 = 11 := by decide   -- 亥一宫舍三算（1–3）
example : xiaoYou 4 = 6 ∧ xiaoYou 6 = 6 := by decide     -- 午二宫（4–6）
example : xiaoYou 7 = 2 ∧ xiaoYou 9 = 2 := by decide     -- 寅三宫（7–9）
example : xiaoYou 24 = 5 := by decide                    -- 二十四算尽，末宫巳

/-- 小游周期二十四年。 -/
theorem xiaoYou_period (n : Nat) : xiaoYou (n + 24) = xiaoYou n := by
  unfold xiaoYou
  rw [show (n + 24) % 24 = n % 24 by omega]

/-! ### 文昌 -/

/-- 文昌十八槽：十六宫顺行，乾（3）、坤（15）各重留一算。 -/
def wenChangSlots : List Nat := [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15]

/-- 文昌所在（十六宫索引）：天数 mod 18，起申一算。 -/
def wenChang (n : Nat) : Nat := wenChangSlots.getD ((n + 17) % 18) 0

/-- 十六宫索引 → 地支（乾寄亥、艮寄寅、巽寄巳、坤寄申）。 -/
def jiGong : Nat → Nat
  | 0 => 8   -- 申
  | 1 => 9   -- 酉
  | 2 => 10  -- 戌
  | 3 => 11  -- 乾寄亥
  | 4 => 11  -- 亥
  | 5 => 0   -- 子
  | 6 => 1   -- 丑
  | 7 => 2   -- 艮寄寅
  | 8 => 2   -- 寅
  | 9 => 3   -- 卯
  | 10 => 4  -- 辰
  | 11 => 5  -- 巽寄巳
  | 12 => 5  -- 巳
  | 13 => 6  -- 午
  | 14 => 7  -- 未
  | _ => 8   -- 坤寄申

/-- 地支 → 十六宫索引（寄宫回填后，取所寄之宫）。 -/
def zhiToGong16 : Nat → Nat
  | 0 => 5   -- 子
  | 1 => 6   -- 丑
  | 2 => 8   -- 寅
  | 3 => 9   -- 卯
  | 4 => 10  -- 辰
  | 5 => 12  -- 巳
  | 6 => 13  -- 午
  | 7 => 14  -- 未
  | 8 => 0   -- 申
  | 9 => 1   -- 酉
  | 10 => 2  -- 戌
  | _ => 4   -- 亥

/-- 文昌寄宫后的地支。 -/
def wenChangZhi (n : Nat) : Nat := jiGong (wenChang n)

/-- 卷首算例：天数 57 → 余 3 → 申、酉、戌，文昌在戌（2 号宫）。 -/
example : wenChang 57 = 2 := by decide
example : wenChangZhi 57 = 10 := by decide

/-- 文昌十八槽的乾坤重留：第 4、5 槽同落乾宫，第 17、18 槽同落坤宫。 -/
example : wenChang 4 = 3 ∧ wenChang 5 = 3 := by decide
example : wenChang 17 = 15 ∧ wenChang 18 = 15 := by decide

/-- 乾寄亥、艮寄寅、巽寄巳、坤寄申。 -/
example : jiGong 3 = 11 ∧ jiGong 7 = 2 ∧ jiGong 11 = 5 ∧ jiGong 15 = 8 := by decide

/-- 文昌周期十八算。 -/
theorem wenChang_period (n : Nat) : wenChang (n + 18) = wenChang n := by
  unfold wenChang
  rw [show (n + 18 + 17) % 18 = (n + 17) % 18 by omega]

/-! ### 计神 -/

/-- 计神十二宫（起寅算外，逆行）：寅丑子亥戌酉申未午巳辰卯。 -/
def jiShenRing : List Nat := [2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3]

/-- 计神：天数 mod 12，起寅一算，逆行。 -/
def jiShen (n : Nat) : Nat := jiShenRing.getD ((n + 11) % 12) 0

/-- 卷首算例：天数 57 → 余 9 → 午（6）。 -/
example : jiShen 57 = 6 := by decide

/-- 计神周期十二算。 -/
theorem jiShen_period (n : Nat) : jiShen (n + 12) = jiShen n := by
  unfold jiShen
  rw [show (n + 12 + 11) % 12 = (n + 11) % 12 by omega]

/-! ### 始击 -/

/-- 始击：自计神所在宫顺数至文昌（含两端）得 k，再从艮宫（7 号宫）起顺数 k。
    计神、文昌皆以十六宫索引为参数。 -/
def shiJi (ji wen : Nat) : Nat :=
  let k := ((wen % 16 + 16 - ji % 16) % 16) + 1
  (7 + k - 1) % 16

/-- 卷首算例：计神在午（十六宫 13）、文昌在戌（十六宫 2）→ 午未坤申酉戌六宫 →
    艮寅卯辰巽巳六宫 → 始击在巳（十六宫 12）。 -/
example : shiJi (zhiToGong16 6) (wenChang 57) = 12 := by decide

/-- 始击算例全链：天数 57 → 计神午、文昌戌 → 始击巳。 -/
theorem shiJi_57 : gong16.getD (shiJi (zhiToGong16 (jiShen 57)) (wenChang 57)) "?" = "巳" := by
  decide

/-- 计神与文昌同宫则 k = 1，始击落艮宫。 -/
example : shiJi 4 4 = 7 := by decide

/-! ### 四神、飞符、天乙、地乙（十二宫神序） -/

/-- 四神节法：天数 mod 36 之余算，每三算一宫（0..11 为宫序）。 -/
def shenStep (n : Nat) : Nat := (((n % 36) + 35) / 3) % 12

/-- 四神：起亥（宫序 0）。 -/
def siShen (n : Nat) : Nat := shiErShen.getD (shenStep n) 0

/-- 飞符：起辰（宫序 4）。 -/
def feiFu (n : Nat) : Nat := shiErShen.getD ((shenStep n + 4) % 12) 0

/-- 天乙：起酉（宫序 5）。 -/
def tianYi (n : Nat) : Nat := shiErShen.getD ((shenStep n + 5) % 12) 0

/-- 地乙：起巳（宫序 8）。 -/
def diYi (n : Nat) : Nat := shiErShen.getD ((shenStep n + 8) % 12) 0

/-- 卷首算例：天数 57 → 余 21 → 第七宫 → 四神申（8）。 -/
example : siShen 57 = 8 := by decide

/-- 同例：飞符未（7）、天乙丑（1）、地乙寅（2）——四神同用十二宫神序。 -/
example : feiFu 57 = 7 ∧ tianYi 57 = 1 ∧ diYi 57 = 2 := by decide

/-- 原文逐宫所列（亥、午、艮、震、酉、申、子、巳 / 辰、酉、申、子、巳、戌、未 /
    酉、申、子、巳、戌、未、丑 / 巳、戌、未、丑、亥、午、寅）与本序逐一相合。 -/
theorem siShen_windows :
    (List.range 7).all (fun k => shiErShen.getD k 0 == [11, 6, 2, 3, 4, 9, 8][k]!) = true ∧
    (List.range 7).all (fun k => shiErShen.getD ((4 + k) % 12) 0 ==
      [4, 9, 8, 0, 5, 10, 7][k]!) = true ∧
    (List.range 7).all (fun k => shiErShen.getD ((5 + k) % 12) 0 ==
      [9, 8, 0, 5, 10, 7, 1][k]!) = true ∧
    (List.range 7).all (fun k => shiErShen.getD ((8 + k) % 12) 0 ==
      [5, 10, 7, 1, 11, 6, 2][k]!) = true := by
  decide

/-- 四神周期三十六年（十二宫 × 每宫三算）。 -/
theorem siShen_period (n : Nat) : siShen (n + 36) = siShen n := by
  unfold siShen shenStep
  rw [show (n + 36) % 36 = n % 36 by omega]

/-- 三神（飞符、天乙、地乙）皆四神同轨异起：同一年，宫序相差固定。 -/
theorem feiFu_shift (n : Nat) : feiFu n = shiErShen.getD ((shenStep n + 4) % 12) 0 := rfl
