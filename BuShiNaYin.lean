/-
  BuShiNaYin.lean · 《卜筮正宗》六十花甲纳音（启蒙节要 · 六十花甲纳音歌）
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  书出两法：
  法一（5×12 分组韵语）——天干五组（甲乙、丙丁、戊己、庚辛、壬癸）×
    地支三类（子丑午未、寅卯申酉、辰巳戌亥）各领一五行；
  法二（30 句名目）——六十甲子两两一名，共三十名，各带五行。

  钉死：
  ① 两法五行逐项一致（60 项全同）；
  ② 三十名各领一对干支，60 项无重无漏；
  ③ 五行计数：金木水火土各 12 项。

  法一壬癸行书只作「壬癸林中满，花甲六音全」，未逐项列五行；
  本模块按法二回填（子丑午未木、寅卯申酉金、辰巳戌亥水），与法二 60 项互证。
-/

namespace BuShiNaYin

/-- 五行编码：0 金，1 木，2 水，3 火，4 土（依《五行属性》表列序）。 -/
abbrev WX := Nat

/-- 法一：天干组（0 甲乙、1 丙丁、2 戊己、3 庚辛、4 壬癸）× 支类（0 子丑午未、1 寅卯申酉、2 辰巳戌亥）。 -/
def fa1 : Nat → Nat → WX
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3   -- 甲乙：金，水，火
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 4   -- 丙丁：水，火，土
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 1   -- 戊己：火，土，木
  | 3, 0 => 4 | 3, 1 => 1 | 3, 2 => 0   -- 庚辛：土，木，金
  | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 2   -- 壬癸：木，金，水
  | _, _ => 99

/-- 地支三类：0 = 子丑午未，1 = 寅卯申酉，2 = 辰巳戌亥。支序子0..亥11。 -/
def zhiClass (b : Nat) : Nat :=
  if b == 0 || b == 1 || b == 6 || b == 7 then 0
  else if b == 2 || b == 3 || b == 8 || b == 9 then 1
  else if b == 4 || b == 5 || b == 10 || b == 11 then 2
  else 99

/-- 六十甲子序 n（0..59）的天干。 -/
def ganOf (n : Nat) : Nat := n % 10
/-- 六十甲子序 n（0..59）的地支。 -/
def zhiOf (n : Nat) : Nat := n % 12

/-- 法一在六十甲子上的取值。 -/
def fa1WX (n : Nat) : WX := fa1 (ganOf n / 2) (zhiClass (zhiOf n))

/-- 法二三十名（甲子乙丑起，每对一名，共三十名）。 -/
def naYinNames : List String :=
  ["海中金", "炉中火", "大林木", "路傍土", "剑锋金", "山头火",
   "涧下水", "城头土", "白蜡金", "杨柳木", "泉中水", "屋上土",
   "霹雳火", "松柏木", "长流水", "砂中金", "山下火", "平地木",
   "壁上土", "锡箔金", "覆灯火", "天河水", "大驿土", "钗钏金",
   "桑拓木", "大溪水", "沙中土", "天上火", "石榴木", "大海水"]

/-- 法二三十名各带五行（与名目同序）。 -/
def naYinWXList : List WX :=
  [0, 3, 1, 4, 0, 3,
   2, 4, 0, 1, 2, 4,
   3, 1, 2, 0, 3, 1,
   4, 0, 3, 2, 4, 0,
   1, 2, 4, 3, 1, 2]

/-- 法二在六十甲子上的五行：第 n 项取第 n/2 名。 -/
def fa2WX (n : Nat) : WX := naYinWXList.getD (n / 2) 99

/-- 法二在六十甲子上的名目。 -/
def naYinName (n : Nat) : String := naYinNames.getD (n / 2) "?"

/-- 两法一致：六十甲子逐项五行全同（60 项 decide 钉死）。 -/
theorem fa1_fa2_agree :
    (List.range 60).all (fun n => fa1WX n == fa2WX n) = true := by decide

/-- 三十名两两领一对干支：相邻两项同名。 -/
theorem pair_same_name :
    (List.range 30).all (fun k => naYinName (2 * k) == naYinName (2 * k + 1)) = true :=
  by decide

/-- 六十项名目无重：三十名互不相同。 -/
theorem names_nodup :
    naYinNames.all (fun s => naYinNames.count s == 1) = true := by decide

/-- 五行计数：金木水火土各 12 项。 -/
theorem wx_counts :
    (List.range 5).all (fun w =>
      (List.range 60).countP (fun n => fa1WX n == w) == 12) = true := by decide

/-- 名目自带的五行与其所在项的五行一致（30 名逐名钉死）。 -/
theorem name_wx_match :
    (List.range 30).all (fun k => naYinWXList.getD k 99 == fa1WX (2 * k)) = true := by decide

/-- 首六对名目（甲子起）抽样：海中金、炉中火、大林木、路傍土、剑锋金、山头火。 -/
theorem first_six :
    [naYinName 0, naYinName 2, naYinName 4, naYinName 6, naYinName 8, naYinName 10]
      = ["海中金", "炉中火", "大林木", "路傍土", "剑锋金", "山头火"] := by decide

end BuShiNaYin
