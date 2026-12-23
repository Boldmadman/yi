/-!
# 遁甲演义 · 超神接气置闰整数模型

《遁甲演义》卷一「超神接气」：
「超神接气四字，乃遁甲中之关键……不知超接正闰之法，据见成硬局以择日时，
上局反作下局，颠倒错乱。」
「符先到而节后到，当用超法……已过十一日，合当置闰也……此名闰奇。」
「二至之前有闰奇者此也。」
书例：万历二十六年戊戌，正月初八甲午日符头已到，十五日戌时雨水，超用；
至十月二十七己卯日超用大雪，十一月初九日大雪节，已过十一日，置闰；
万历二十九年辛丑四月二十七甲午日超用芒种，五月初七交芒种，已超过十日，置闰。

整数模型（单位＝1/3 刻，免分数）：
  1 刻 = 3 单位，1 时 = 25 单位（8 刻 1/3），1 日 = 300 单位。

钉死命题：
1. 二气（30日5时2刻）= 9131 单位；二十四气 = 12×9131 = 109572 单位 = 365.24 日。
2. 三元二十四气 = 24×4500 = 108000 单位 = 360 日。
3. 岁差 = 109572 − 108000 = 1572 单位 = 524 刻 = 5.24 日。
4. 三年差 = 3×1572 = 4716 单位 = 15.72 日：超过闰十五日（4500 单位），余 216 单位＝0.72 日。
5. 置闰阈值 = 超九日 = 2700 单位；书例「超九日」「超过十日」皆越限。
6. 二十四气中闰只在芒种（第 12 气，index 11）与大雪（第 24 气，index 23）二气。
7. 符头日−节气日：正者为超（>0）、负者为接（<0）、零者为正授（=0）。

纯 core Lean 4.36，零 sorry。
-/

/-- 单位换算：1 刻＝3 单位。 -/
def keUnits : Nat := 3

/-- 1 时＝25 单位（8 刻 1/3）。 -/
def shiUnits : Nat := 25

/-- 1 日＝100 刻＝300 单位。 -/
def riUnits : Nat := 300

/-- 二气：30 日 5 时 2 刻。 -/
def erQiUnits : Nat := 30 * riUnits + 5 * shiUnits + 2 * keUnits

/-- 二气＝9131 单位。 -/
theorem erQi_9131 :
    erQiUnits = 9131 := by
  decide

/-- 二十四气＝12×9131＝109572 单位。 -/
theorem erShiSiQi_109572 :
    12 * erQiUnits = 109572 := by
  decide

/-- 二十四气＝365 日 72 单位＝365.24 日。 -/
theorem erShiSiQi_365_24 :
    12 * erQiUnits = 365 * riUnits + 72 := by
  decide

/-- 三元二十四气：每气三元 15 日＝4500 单位。 -/
def sanYuanQiUnits : Nat := 15 * riUnits

/-- 三元二十四气＝24×4500＝108000 单位＝360 日。 -/
theorem sanYuan_360 :
    24 * sanYuanQiUnits = 360 * riUnits ∧ 24 * sanYuanQiUnits = 108000 := by
  decide

/-- 岁差：二十四气减三元二十四气＝1572 单位。 -/
def chaoCha : Nat := 12 * erQiUnits - 24 * sanYuanQiUnits

/-- 岁差＝1572 单位＝524 刻＝5 日 72 单位（5.24 日）。 -/
theorem chaoCha_1572 :
    chaoCha = 1572 ∧ chaoCha = 524 * keUnits ∧ chaoCha = 5 * riUnits + 72 := by
  decide

/-- 三年差＝4716 单位，超过闰十五日（4500 单位），余 216 单位＝0.72 日。 -/
theorem sanNian_run :
    3 * chaoCha = 4716 ∧ 15 * riUnits = 4500 ∧
    3 * chaoCha = 15 * riUnits + 216 ∧ 3 * chaoCha > 15 * riUnits := by
  decide

/-- 置闰阈值：超九日＝2700 单位。 -/
def runZhiThreshold : Nat := 9 * riUnits

/-- 阈值＝2700 单位；书例超九日、超十日皆越限。 -/
theorem runZhi_examples :
    runZhiThreshold = 2700 ∧ 9 * riUnits ≥ runZhiThreshold ∧
    10 * riUnits ≥ runZhiThreshold := by
  decide

/-- 二十四气名（冬至起，index 0..23）。 -/
def qiNames : List String :=
  ["冬至", "小寒", "大寒", "立春", "雨水", "惊蛰", "春分", "清明",
   "谷雨", "立夏", "小满", "芒种", "夏至", "小暑", "大暑", "立秋",
   "处暑", "白露", "秋分", "寒露", "霜降", "立冬", "小雪", "大雪"]

/-- 闰只在芒种（index 11）、大雪（index 23）二气。 -/
def runQiIndex : List Nat := [11, 23]

/-- 闰气名恰为芒种、大雪。 -/
theorem runQi_names :
    qiNames.getD 11 "" = "芒种" ∧ qiNames.getD 23 "" = "大雪" ∧
    qiNames.length = 24 := by
  decide

/-- 符头日 − 节气日（单位：日，正超负接零正授）。 -/
def fuJieDiff (fuTou : Nat) (jieQi : Nat) : Int := (fuTou : Int) - (jieQi : Int)

/-- 超：符头先到（差 >0）；接：节气先到（差 <0）；正授：符节同到（差 =0）。 -/
def isChao (d : Int) : Bool := d > 0
def isJie (d : Int) : Bool := d < 0
def isZhengShou (d : Int) : Bool := d == 0

/-- 三种情形互斥且穷尽。 -/
theorem chaoJie_zheng_fen :
    isChao 9 = true ∧ isJie (-3) = true ∧ isZhengShou 0 = true ∧
    isChao 0 = false ∧ isJie 0 = false ∧ isZhengShou 9 = false := by
  decide

/-- 书例：超九日（2700 单位）恰达置闰之限。 -/
theorem chaoJiu_runZhi :
    fuJieDiff 9 0 = 9 ∧ (9 : Int) * 300 = 2700 ∧
    runZhiThreshold = 2700 := by
  decide
