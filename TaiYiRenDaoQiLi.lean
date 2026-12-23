/-
  TaiYiRenDaoQiLi.lean · 《太乙人道命法》卷首起例：祖数、岁实、气策、截数、三数
  底本：《古今图书集成·博物汇编·艺术典》卷六百九十七《太乙人道命法一》
        「太乙真诀祖数」「岁实数法」「二十四气成数」；
        卷六百九十八《太乙人道命法二》「起例」
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  「其法以万分一日也」——以「分」为基本单位；节气有半杪，故统一取千分之一分
  （毫分）作整数运算：一日 = 10000 分 = 10000000 毫分。

  岁实 = 3652425 分（365 日 24 刻 25 分）；气策 = 岁实 ÷ 24 = 152184.375 分，
  即 152184375 毫分（24 倍恰回岁实）。
  六十年总积 = 60 × 3652425 = 219145500 分 = 21914.55 日；
  以天数 720 日（7200000 分）累减，余 3145500 分（314.55 日），即「截数」。
  中元 126944450 + 3145500 = 下元 130089950；再加 = 上元 133235450。

  起例三数：天数 = 总数除 720 日不尽之整日数；地数 = 天数 mod 72（即局数）；
  人数 = 地数 mod 12。

  算例（戊辰年丁巳月辛未日庚寅时）：
    上元 133235450 + 戊辰岁实 18262125 + 小满 1522843.75 + 後八日 80000
    = 153100418.75 分；除 720 日余 190 日 418.75 分 → 天数 190，地数 46，人数 10，
  与下文所用「天数一百八十八 / 地数四十四 / 人数八」差二日（疑 58）。
  若「後八日」作「後六日」（60000 分），总数 153080418.75，余 188 日 418.75 分，
  三数 188 / 44 / 8 与下文五福申、君基辰、臣基子、民基巳全合。
  另：二十四气成数表中小满 1522843.75 比 10 × 气策 1521843.75 多 1000 分（0.1 日）。
-/

/-! ### 单位与常数（毫分制） -/

/-- 一日 = 10000 分（「以万分一日也」）。 -/
def fenPerDay : Nat := 10000

/-- 一分 = 1000 毫分（气策有 37.5 杪 = 0.0375 分，故再进一位）。 -/
def haoPerFen : Nat := 1000

/-- 一日 = 10000000 毫分。 -/
def haoPerDay : Nat := 10000000

/-- 岁实：365 日 24 刻 25 分 = 3652425 分。 -/
def suiShi : Nat := 3652425000

/-- 气策：岁实 ÷ 24 = 152184.375 分 = 152184375 毫分。 -/
def qiCe : Nat := 152184375

/-- 天数周：720 日。 -/
def tianZhouDays : Nat := 720

/-- 720 日 = 7200000 分 = 7200000000 毫分。 -/
def tianZhou : Nat := 7200000000

/-- 六十年截数：314.55 日 = 3145500 分。 -/
def jieShu : Nat := 3145500000

/-- 中元甲子祖数（嘉靖四十三年起）：126944450 分。 -/
def zuZhongYuan : Nat := 126944450000

/-- 下元甲子祖数（天启四年起）：130089950 分。 -/
def zuXiaYuan : Nat := 130089950000

/-- 上元甲子祖数（康熙二十三年起）：133235450 分。 -/
def zuShangYuan : Nat := 133235450000

/-! ### 常数核验 -/

/-- 二十四气各得岁实二十四分之一：24 × 气策 = 岁实。 -/
theorem qiCe_24 : 24 * qiCe = suiShi := by decide

/-- 岁实 3652425 分（万分为一日）。 -/
theorem suiShi_val : suiShi = 3652425 * haoPerFen := by decide

/-- 六十年总积 60 × 岁实 = 219145500 分。 -/
theorem suiShi_60 : 60 * suiShi = 219145500000 := by decide

/-- 截数：六十年总积以 720 日累减，余 314.55 日。 -/
theorem jieShu_mod : 60 * suiShi % tianZhou = jieShu := by decide

/-- 下元 = 中元 + 截数。 -/
theorem zu_xia : zuZhongYuan + jieShu = zuXiaYuan := by decide

/-- 上元 = 下元 + 截数。 -/
theorem zu_shang : zuXiaYuan + jieShu = zuShangYuan := by decide

/-! ### 三数：天数、地数、人数 -/

/-- 天数：总数（毫分）除 720 日不尽之整日数。 -/
def tianShu (total : Nat) : Nat := total % tianZhou / haoPerDay

/-- 地数（即局数）：天数 mod 72。 -/
def diShu (total : Nat) : Nat := tianShu total % 72

/-- 人数：地数 mod 12。 -/
def renShu (total : Nat) : Nat := diShu total % 12

/-- 天数 < 720：除 720 日不尽者不足一周。 -/
theorem tianShu_lt (total : Nat) : tianShu total < 720 := by
  unfold tianShu
  have h : total % tianZhou < 720 * haoPerDay := by
    have h1 : total % tianZhou < tianZhou := Nat.mod_lt _ (by decide)
    have h2 : tianZhou = 720 * haoPerDay := by decide
    omega
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < haoPerDay)).mpr h

/-- 地数 < 72。 -/
theorem diShu_lt (total : Nat) : diShu total < 72 := by
  unfold diShu
  exact Nat.mod_lt _ (by decide)

/-- 人数 < 12。 -/
theorem renShu_lt (total : Nat) : renShu total < 12 := by
  unfold renShu
  exact Nat.mod_lt _ (by decide)

/-- 人数即天数 mod 12（两次取模可并）：地数 = 天数 mod 72，72 为 12 之倍数。 -/
theorem renShu_eq (total : Nat) : renShu total = tianShu total % 12 := by
  unfold renShu diShu
  rw [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 72)]

/-- 三数由天数定：188 → 44 → 8（卷 698 算例）。 -/
theorem sanShu_188 : 188 % 72 = 44 ∧ 188 % 72 % 12 = 8 := by decide

/-- 反例侧：算例所给总数得天数 190 → 地数 46 → 人数 10，与 188/44/8 差二日。 -/
theorem sanShu_190 : 190 % 72 = 46 ∧ 190 % 72 % 12 = 10 := by decide

/-! ### 卷首算例（戊辰年丁巳月辛未日庚寅时） -/

/-- 戊辰年岁实：甲子起第 5 年 = 5 × 3652425 = 18262125 分。 -/
def wuChenSui : Nat := 5 * suiShi

theorem wuChenSui_val : wuChenSui = 18262125000 := by decide

/-- 小满：表作 1522843.75 分。 -/
def xiaoMan : Nat := 1522843750

/-- 小满表值比 10 × 气策多 1000 分（0.1 日）：表内自差一处。 -/
theorem xiaoMan_anomaly : xiaoMan = 10 * qiCe + 1000000 := by decide

/-- 「後八日」= 80000 分；「後六日」= 60000 分。 -/
def houBaRi : Nat := 80000000
def houLiuRi : Nat := 60000000

/-- 起例四数相加（按原文「後八日」）。 -/
def liZongBa : Nat := zuShangYuan + wuChenSui + xiaoMan + houBaRi

/-- 总数 153100418.75 分（原文「一亿五千三百一十万四百一十八分七十五杪」）。 -/
theorem liZongBa_val : liZongBa = 153100418750 := by decide

/-- 原文「後八日」得天数 190（余 1900418.75 分），与下文 188 差二日。 -/
theorem liZongBa_tian : tianShu liZongBa = 190 := by decide

/-- 原文总数除 720 日之实余：190 日 418.75 分。 -/
theorem liZongBa_rem : liZongBa % tianZhou = 1900418750 := by decide

/-- 起例四数相加（「後八日」改作「後六日」）。 -/
def liZongLiu : Nat := zuShangYuan + wuChenSui + xiaoMan + houLiuRi

/-- 总数 153080418.75 分。 -/
theorem liZongLiu_val : liZongLiu = 153080418750 := by decide

/-- 「後六日」得天数为 188，与下文 188 / 44 / 8 全合（疑 58 的定点）。 -/
theorem liZongLiu_tian : tianShu liZongLiu = 188 := by decide

/-- 改作後六日，则地数 44、人数 8，与五福申、君基辰、臣基子、民基巳之数全合。 -/
theorem liZongLiu_sanShu :
    diShu liZongLiu = 44 ∧ renShu liZongLiu = 8 := by decide
