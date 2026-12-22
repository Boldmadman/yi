/-
  TaiYiSiShen.lean · 四神十二位轨道：九宫接绛明玉，三神同机异构
  底本：《太乙金镜式经》卷四【推四神太乙法】及天乙、直符条
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  卷四：积年 ÷180 → 纪数（÷36），入纪年 ÷3 为宫数，命起一宫顺行尽九宫，
  又以绛宫、明堂、玉堂接之。天乙同法而起六宫「又以三宫接之」，
  直符同法而起五宫。

  crux 4 钉死两件事：
  一、「顺行尽九宫」必含中五——九宫（含五）+ 绛明玉 = 12 位，3 年一位恰 36 年一周；
  若跳中五则 8+3 = 11 位，33 年凑不齐纪法 36，文本自洽性强制中五入轨。
  二、三神是同一台 12 位状态机：天乙 = 四神后 15 年（5 位），直符 = 四神后 12 年（4 位）。
  五纪首年干支 甲子庚子丙子壬子戊子 亦是定理：36k mod 60。
-/

/-- 十二位轨道：九宫顺行（含中五）接绛宫、明堂、玉堂。 -/
def track12 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
-- 记号：10＝绛宫，11＝明堂，12＝玉堂

/-- 四神太乙：命起一宫，3 年一位，36 年一周（入纪年 ÷3 为宫数）。 -/
def siShenPos (y : Nat) : Nat := track12.getD ((y % 36) / 3) 0

/-- 天以太乙：命起六宫（轨道位 5）。 -/
def tianYiPos (y : Nat) : Nat := track12.getD (((y % 36) / 3 + 5) % 12) 0

/-- 直符太乙：命起五宫（轨道位 4）。 -/
def zhiFuPos (y : Nat) : Nat := track12.getD (((y % 36) / 3 + 4) % 12) 0

/-- 轨道周期三十六年：12 位 × 3 年 = 36，与纪法三十六闭合。 -/
theorem sishen_period (y : Nat) : siShenPos (y + 36) = siShenPos y := by
  unfold siShenPos
  rw [show (y + 36) % 36 = y % 36 by omega]

/-- 关键引理：36 = 3 × 12，故 n mod 36 ÷ 3 = n ÷ 3 mod 12——
    「三年一位、十二位一周」的算术根据。 -/
theorem mod36_div3 (n : Nat) : n % 36 / 3 = n / 3 % 12 := by omega

/-- 三神同构·天乙：天乙所在 = 四神所在后 15 年（六宫 = 一宫前进 5 位）。 -/
theorem tianyi_shift (y : Nat) : tianYiPos y = siShenPos (y + 15) := by
  unfold tianYiPos siShenPos
  rw [mod36_div3 (y + 15), mod36_div3 y]
  congr 1
  omega

/-- 三神同构·直符：直符所在 = 四神所在后 12 年（五宫 = 一宫前进 4 位）。 -/
theorem zhifu_shift (y : Nat) : zhiFuPos y = siShenPos (y + 12) := by
  unfold zhiFuPos siShenPos
  rw [mod36_div3 (y + 12), mod36_div3 y]
  congr 1
  omega

/-- 每位恰居三年，三十六年遍历十二位，不重不漏。 -/
theorem sishen_coverage :
    (List.range 36).all (fun y =>
      siShenPos y == track12.getD (y / 3) 0) = true := by
  decide

/-- 五纪首年干支定理：纪 k 首年为第 36(k−1)+1 年，其干支序号 36(k−1) mod 60
    依次为 甲子(0) 庚子(36) 丙子(12) 壬子(48) 戊子(24)——36 步进在 Z60 上走出五纪。 -/
example : (List.range 5).all (fun k =>
    (36 * k) % 60 == [0, 36, 12, 48, 24].getD k 0) = true := by
  decide

/-- 一百八十年大周：五纪 × 三十六年，干支归位（180 ≡ 0 mod 60）。 -/
example : 180 % 60 = 0 := rfl
