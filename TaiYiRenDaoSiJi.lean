/-
  TaiYiRenDaoSiJi.lean · 《太乙人道命法》卷六百九十八：定五福、定三基（君基、臣基、民基）
  底本：《古今图书集成·博物汇编·艺术典》卷六百九十八《太乙人道命法二》
        「定五福」「定三基」及卷末「五福天数例」「君基天数例」「臣基地数例」「民基人数例」
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  五福：十九算行一宫，看天数，下天盘从亥起顺行（亥 1–19，子 20–38，丑 39–57……）。
  君基：三十算行一宫，看天数，从戌起顺行。
  臣基：三算行一宫，看地数，从戌起顺行。
  民基：一算行一宫，看人数，从戌起顺行。

  算例：天数 188 → 五福申（8）、君基辰（4）；地数 44 → 臣基子（0）；
        人数 8 → 民基巳（5）。
  周期：五福 12 × 19 = 228 算；君基 12 × 30 = 360 算；臣基 36；民基 12。
  卷末四张算表（五福至七百二十二止、君基至七百二十止、臣基至七十二、民基至十二）
  逐段与本节公式吻合。
-/

/-! ### 四基公式（「几算行一宫」= 上取整） -/

/-- 五福：19 算行一宫，从亥（11）起顺行。 -/
def wuFu (tian : Nat) : Nat := (10 + (tian + 18) / 19) % 12

/-- 君基：30 算行一宫，从戌（10）起顺行。 -/
def junJi (tian : Nat) : Nat := (9 + (tian + 29) / 30) % 12

/-- 臣基：3 算行一宫，从戌（10）起顺行。 -/
def chenJi (di : Nat) : Nat := (9 + (di + 2) / 3) % 12

/-- 民基：1 算行一宫，从戌（10）起顺行。 -/
def minJi (ren : Nat) : Nat := (9 + ren) % 12

/-! ### 卷首算例 -/

/-- 天数 188 → 五福申（8）、君基辰（4）。 -/
example : wuFu 188 = 8 := by decide
example : junJi 188 = 4 := by decide

/-- 地数 44 → 臣基子（0）；人数 8 → 民基巳（5）。 -/
example : chenJi 44 = 0 := by decide
example : minJi 8 = 5 := by decide

/-! ### 五福天数例（十九算行一宫，从亥起） -/

/-- 首轮十二宫止数：19、38、57、76、95、114、133、152、171、190、209、228。 -/
theorem wuFu_first_round :
    wuFu 19 = 11 ∧ wuFu 20 = 0 ∧ wuFu 38 = 0 ∧ wuFu 39 = 1 ∧ wuFu 57 = 1 ∧
    wuFu 58 = 2 ∧ wuFu 76 = 2 ∧ wuFu 77 = 3 ∧ wuFu 95 = 3 ∧ wuFu 96 = 4 ∧
    wuFu 114 = 4 ∧ wuFu 115 = 5 ∧ wuFu 133 = 5 ∧ wuFu 134 = 6 ∧ wuFu 152 = 6 ∧
    wuFu 153 = 7 ∧ wuFu 171 = 7 ∧ wuFu 172 = 8 ∧ wuFu 190 = 8 ∧ wuFu 191 = 9 ∧
    wuFu 209 = 9 ∧ wuFu 210 = 10 ∧ wuFu 228 = 10 := by decide

/-- 表列第二轮止数（247 亥、266 子、285 丑、304 寅……722 子）逐段核对。 -/
theorem wuFu_table_tail :
    wuFu 229 = 11 ∧ wuFu 247 = 11 ∧ wuFu 248 = 0 ∧ wuFu 266 = 0 ∧
    wuFu 267 = 1 ∧ wuFu 285 = 1 ∧ wuFu 286 = 2 ∧ wuFu 304 = 2 ∧
    wuFu 570 = 4 ∧ wuFu 608 = 6 ∧ wuFu 646 = 8 ∧ wuFu 684 = 10 ∧
    wuFu 703 = 11 ∧ wuFu 722 = 0 := by decide

/-- 五福周期二百二十八算。 -/
theorem wuFu_period (n : Nat) : wuFu (n + 228) = wuFu n := by
  unfold wuFu
  rw [show (n + 228 + 18) / 19 = (n + 18) / 19 + 12 by omega]
  omega

/-! ### 君基天数例（三十算行一宫，从戌起） -/

/-- 表列止数：30 戌、60 亥、90 子、120 丑……720 酉，逐段核对。 -/
theorem junJi_table :
    junJi 30 = 10 ∧ junJi 31 = 11 ∧ junJi 60 = 11 ∧ junJi 61 = 0 ∧ junJi 90 = 0 ∧
    junJi 91 = 1 ∧ junJi 120 = 1 ∧ junJi 121 = 2 ∧ junJi 150 = 2 ∧ junJi 151 = 3 ∧
    junJi 180 = 3 ∧ junJi 181 = 4 ∧ junJi 210 = 4 ∧ junJi 211 = 5 ∧ junJi 240 = 5 ∧
    junJi 271 = 7 ∧ junJi 301 = 8 ∧ junJi 331 = 9 ∧ junJi 361 = 10 ∧ junJi 691 = 9 ∧
    junJi 720 = 9 := by decide

/-- 君基周期三百六十算。 -/
theorem junJi_period (n : Nat) : junJi (n + 360) = junJi n := by
  unfold junJi
  rw [show (n + 360 + 29) / 30 = (n + 29) / 30 + 12 by omega]
  omega

/-! ### 臣基地数例（三算行一宫，从戌起） -/

/-- 表列止数：3 戌、6 亥、9 子、12 丑……72 酉，逐段核对。 -/
theorem chenJi_table :
    chenJi 3 = 10 ∧ chenJi 4 = 11 ∧ chenJi 6 = 11 ∧ chenJi 7 = 0 ∧ chenJi 9 = 0 ∧
    chenJi 10 = 1 ∧ chenJi 12 = 1 ∧ chenJi 13 = 2 ∧ chenJi 15 = 2 ∧ chenJi 16 = 3 ∧
    chenJi 18 = 3 ∧ chenJi 19 = 4 ∧ chenJi 30 = 7 ∧ chenJi 45 = 0 ∧ chenJi 60 = 5 ∧
    chenJi 69 = 8 ∧ chenJi 72 = 9 := by decide

/-- 臣基周期三十六算。 -/
theorem chenJi_period (d : Nat) : chenJi (d + 36) = chenJi d := by
  unfold chenJi
  rw [show (d + 36 + 2) / 3 = (d + 2) / 3 + 12 by omega]
  omega

/-! ### 民基人数例（一算行一宫，从戌起） -/

/-- 表列：1 戌、2 亥、3 子、4 丑、5 寅、6 卯、7 辰、8 巳、9 午、10 未、11 申、12 酉。 -/
theorem minJi_table :
    minJi 1 = 10 ∧ minJi 2 = 11 ∧ minJi 3 = 0 ∧ minJi 4 = 1 ∧ minJi 5 = 2 ∧
    minJi 6 = 3 ∧ minJi 7 = 4 ∧ minJi 8 = 5 ∧ minJi 9 = 6 ∧ minJi 10 = 7 ∧
    minJi 11 = 8 ∧ minJi 12 = 9 := by decide

/-- 民基周期十二算。 -/
theorem minJi_period (r : Nat) : minJi (r + 12) = minJi r := by
  unfold minJi
  omega

/-! ### 下天盘（卷首例：己月寅时） -/

/-- 天盘支 b 落在地盘的位置：p = (m + h − b) mod 12。 -/
def xiaTianPan (m h b : Nat) : Nat := (m % 12 + h % 12 + 24 - b % 12) % 12

/-- 例：己月（5）寅时（2），五福在申（8）→ 下天盘落在地盘亥（11）。 -/
example : xiaTianPan 5 2 (wuFu 188) = 11 := by decide

/-- 例：同盘君基辰（4）→ 地盘卯（3）；臣基子（0）→ 地盘未（7）；民基巳（5）→ 地盘寅（2）。 -/
example : xiaTianPan 5 2 (junJi 188) = 3 := by decide
example : xiaTianPan 5 2 (chenJi 44) = 7 := by decide
example : xiaTianPan 5 2 (minJi 8) = 2 := by decide
