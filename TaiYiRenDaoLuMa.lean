/-
  TaiYiRenDaoLuMa.lean · 《太乙人道命法》卷六百九十八：定飞禄、飞马、黑符
  底本：《古今图书集成·博物汇编·艺术典》卷六百九十八《太乙人道命法二》
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  长生宫：甲乙亥（11）、丙丁寅（2）、戊己午（6）、庚辛巳（5）、壬癸申（8）。
  飞禄：看年干长生宫起，以日干阴阳定顺逆（阳男阴女顺，阴男阳女逆）——
    「顺逆俱以生人之日干为主，用年干者非也」。
  飞马：看时干长生宫起，顺逆与飞禄相反。
  例：戊辰年、辛未日、男 → 戊禄起午（6），日干辛为阴男 → 逆行；
      庚寅时 → 庚马起巳（5），阴男 → 顺行。
  禄到官禄宫住三年，余皆一年；马逢疾厄宫住三年，余只一年。
  黑符：看时干定宫，一年一宫顺行：
    甲寅 乙卯 丙子 丁亥 戊戌 己酉 庚申 辛未 壬午 癸巳。例：庚寅时 → 申（8）。
-/

/-- 干序：甲 0 … 癸 9。 -/
def luMaGanYang (g : Nat) : Bool := g % 2 == 0

/-- 长生宫：甲乙亥、丙丁寅、戊己午、庚辛巳、壬癸申。 -/
def changSheng (gan : Nat) : Nat :=
  match gan % 10 with
  | 0 => 11 | 1 => 11  -- 甲乙 → 亥
  | 2 => 2  | 3 => 2   -- 丙丁 → 寅
  | 4 => 6  | 5 => 6   -- 戊己 → 午
  | 6 => 5  | 7 => 5   -- 庚辛 → 巳
  | 8 => 8  | _ => 8   -- 壬癸 → 申

/-- 长生表逐条核对。 -/
theorem changSheng_table :
    changSheng 0 = 11 ∧ changSheng 1 = 11 ∧ changSheng 2 = 2 ∧ changSheng 3 = 2 ∧
    changSheng 4 = 6 ∧ changSheng 5 = 6 ∧ changSheng 6 = 5 ∧ changSheng 7 = 5 ∧
    changSheng 8 = 8 ∧ changSheng 9 = 8 := by decide

/-- 长生宫恒在十二支之内。 -/
theorem changSheng_lt (g : Nat) : changSheng g < 12 := by
  unfold changSheng
  split <;> decide

/-- 加十二年不改变所在宫（宫行一周）。 -/
theorem add12_mod (b : Nat) : (b + 12) % 12 = b % 12 := by omega

/-- 飞禄：年干长生宫起，第 k 年（0 起）所在宫；顺逆由日干阴阳与男女定。 -/
def feiLu (yearGan dayGan : Nat) (male : Bool) (k : Nat) : Nat :=
  let base := changSheng yearGan
  if (luMaGanYang dayGan == male) then (base + k) % 12
  else (base + 12 - k % 12) % 12

/-- 飞马：时干长生宫起，顺逆与飞禄相反。 -/
def feiMa (hourGan dayGan : Nat) (male : Bool) (k : Nat) : Nat :=
  let base := changSheng hourGan
  if (luMaGanYang dayGan == male) then (base + 12 - k % 12) % 12
  else (base + k) % 12

/-- 卷首算例：戊辰年（戊 4）、辛未日（辛 7 阴）、男 → 禄起午（6），逆行。 -/
example : feiLu 4 7 true 0 = 6 := by decide
example : feiLu 4 7 true 1 = 5 := by decide
example : feiLu 4 7 true 2 = 4 := by decide

/-- 同例：庚寅时（庚 6）→ 马起巳（5），顺行。 -/
example : feiMa 6 7 true 0 = 5 := by decide
example : feiMa 6 7 true 1 = 6 := by decide
example : feiMa 6 7 true 2 = 7 := by decide

/-- 禄马同源异向：同一日干、同一男女，飞禄顺则飞马必逆（起宫不同）。 -/
theorem luMa_opposite (yGan hGan dGan : Nat) (male : Bool)
    (h : (luMaGanYang dGan == male) = true) :
    feiLu yGan dGan male 0 = changSheng yGan ∧
    feiMa hGan dGan male 1 = (changSheng hGan + 11) % 12 := by
  constructor
  · simp [feiLu, h, changSheng_lt]
  · simp [feiMa, h]

/-- 禄行一周（十二年）还归本宫。 -/
theorem feiLu_cycle (yGan dGan : Nat) (male : Bool) :
    feiLu yGan dGan male 12 = feiLu yGan dGan male 0 := by
  unfold feiLu
  by_cases h : (luMaGanYang dGan == male) = true
  · simp [h, add12_mod]
  · simp [h, add12_mod]

/-- 官禄宫 = 命宫后第六宫；禄到官禄住三年。 -/
def luStay (ming pos : Nat) : Nat :=
  if pos % 12 == (ming + 6) % 12 then 3 else 1

/-- 疾厄宫 = 命宫后第八宫；马逢疾厄住三年。 -/
def maStay (ming pos : Nat) : Nat :=
  if pos % 12 == (ming + 8) % 12 then 3 else 1

/-- 命宫在未（7）时：官禄在丑（1），疾厄在卯（3）。 -/
example : luStay 7 1 = 3 ∧ luStay 7 0 = 1 := by decide
example : maStay 7 3 = 3 ∧ maStay 7 2 = 1 := by decide

/-- 黑符：看时干定宫，一年一宫顺行。 -/
def heiFu (hourGan : Nat) : Nat :=
  match hourGan % 10 with
  | 0 => 2   -- 甲 → 寅
  | 1 => 3   -- 乙 → 卯
  | 2 => 0   -- 丙 → 子
  | 3 => 11  -- 丁 → 亥
  | 4 => 10  -- 戊 → 戌
  | 5 => 9   -- 己 → 酉
  | 6 => 8   -- 庚 → 申
  | 7 => 7   -- 辛 → 未
  | 8 => 6   -- 壬 → 午
  | _ => 5   -- 癸 → 巳

/-- 黑符表逐条核对。 -/
theorem heiFu_table :
    heiFu 0 = 2 ∧ heiFu 1 = 3 ∧ heiFu 2 = 0 ∧ heiFu 3 = 11 ∧ heiFu 4 = 10 ∧
    heiFu 5 = 9 ∧ heiFu 6 = 8 ∧ heiFu 7 = 7 ∧ heiFu 8 = 6 ∧ heiFu 9 = 5 := by decide

/-- 卷首算例：庚寅时 → 黑符在申（8）。 -/
example : heiFu 6 = 8 := by decide
