import FuYuanMingGua

set_option maxRecDepth 20000

/-!
# 命卦捷法（底本《玄空八宅经纬》下卷「三元命卦」·民国纪年算法）

《玄空八宅经纬》（黄荣泰编著，进源书局 堪舆丛书 1053）第二篇「八宅经纬」列三元命卦两种算法：

1. **排山掌（三元甲子）**：男上元甲子起坎一、中元甲子起巽四、下元甲子起兑七，逆行；
   女上元甲子起中五、中元甲子起坤二、下元甲子起艮八，顺行；五黄男寄坤、女寄艮。
   与库中 `FuYuanMingGua` 逐条相同。
2. **民国纪年捷法**（本书「近年來算命卦有新法」）：取民国年数各位相加至个位为「基数」，
   男「八减基数」、女「基数减二」，余数配九宫（一坎二坤三震四巽五中六乾七兑八艮九离），
   五黄男寄坤、女寄艮。

本模块钉死：
- 捷法与三元甲子排山掌**同解**（民国 1–300 年逐年逐男女核对，全部相合）；
- 三元 180 年一周，民国年数加 180 命卦不变；
- 男女命数之和恒为六（模九）；
- 本书所举五例（民国 39 男坤、13 女坤、53 女乾、54 女兑）皆合；
- **本书首例「民国 7 年男命」作「8−1＝7，7 为兑命」，与本书自述算法（基数 7 → 8−7＝1 → 坎）
  及三元甲子起例（民国 7 年＝戊午，上元甲子后 54 位，男逆行至坎）皆不合，当作坎命**（疑 246）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace MingGuaJieFa

open FuYuanMingGua

/-- 数字根：各位相加至个位（1–9）。 -/
def jfRoot (n : Nat) : Nat := (n - 1) % 9 + 1

/-- 男命捷法：八减基数（模九，零作九）。 -/
def jfNan (r : Nat) : Nat :=
  let v := (8 + 9 - r % 9) % 9
  if v == 0 then 9 else v

/-- 女命捷法：基数减二（模九，零作九）。 -/
def jfNv (r : Nat) : Nat :=
  let v := (r % 9 + 7) % 9
  if v == 0 then 9 else v

/-- 民国年数 → 三元元次（0 上元、1 中元、2 下元）。上元甲子＝同治三年（1864）。 -/
def jfYuan (y : Nat) : Nat := ((y + 47) % 180) / 60

/-- 民国年数 → 该元六十甲子序（0 甲子）。 -/
def jfK (y : Nat) : Nat := ((y + 47) % 180) % 60

/-- 民国元年＝壬子年，上元甲子（1864）后 48 位。 -/
theorem jf_yuan_anchor : (1 + 47) % 180 = 48 ∧ 48 / 60 = 0 ∧ 48 % 60 = 48 := by decide

/-- 民国 13 年（1924）为下元？否——中元甲子：48＋12＝60，故民国 13 年即中元甲子。 -/
theorem jf_zhongyuan_anchor :
    jfYuan 13 = 1 ∧ jfK 13 = 0 ∧ jfYuan 73 = 2 ∧ jfK 73 = 0 ∧ jfYuan 1 = 0 := by decide

/-- 数字根：民国 7＝7、39＝3、13＝4、53＝8、54＝9。 -/
theorem jf_root_examples :
    (jfRoot 7, jfRoot 39, jfRoot 13, jfRoot 53, jfRoot 54) = (7, 3, 4, 8, 9) := by decide

/-- 本书五例：民国 39 男坤（五）、13 女坤（二）、53 女乾（六）、54 女兑（七）。 -/
theorem jf_book_examples :
    (jfNan (jfRoot 39), jfNv (jfRoot 13), jfNv (jfRoot 53), jfNv (jfRoot 54))
      = (5, 2, 6, 7) := by decide

/-- 本书首例之误：民国 7 年男命，按法得 1（坎），非底本所断之 7（兑）。 -/
theorem jf_nan7_is_kan :
    jfNan (jfRoot 7) = 1 ∧ fymMing (jfYuan 7) (jfK 7) true = 1 ∧
    fymJi true (jfNan (jfRoot 7)) = 1 := by decide

/-- 男女命数之和恒为六（模九）：捷法。 -/
theorem jf_sum_nine :
    ((List.range 9).map (fun i => (jfNan (i + 1) + jfNv (i + 1)) % 9)).all (fun x => x == 6) = true := by decide

/-- 捷法与三元甲子排山掌同解：民国 1–300 年、逐年男女，逐一相合。 -/
theorem jf_equiv_sanyuan :
    (List.range 300).all (fun i =>
      let y := i + 1
      jfNan (jfRoot y) == fymMing (jfYuan y) (jfK y) true &&
      jfNv (jfRoot y) == fymMing (jfYuan y) (jfK y) false) = true := by decide

/-- 三元一周一百八十年：民国年数加 180，男女命卦皆不变（民国 1–120 年逐条核对）。 -/
theorem jf_period_180 :
    (List.range 120).all (fun i =>
      let y := i + 1
      jfNan (jfRoot (y + 180)) == jfNan (jfRoot y) &&
      jfNv (jfRoot (y + 180)) == jfNv (jfRoot y)) = true := by decide

/-- 寄宫：五黄男寄坤（2）、女寄艮（8）；男基数三得五、女基数七得五。 -/
theorem jf_wuhuang :
    jfNan 3 = 5 ∧ jfNv 7 = 5 ∧ fymJi true 5 = 2 ∧ fymJi false 5 = 8 ∧
    fymJi true (jfNan 3) = 2 ∧ fymJi false (jfNv 7) = 8 := by decide

/-- 东四命（坎震巽离 1/3/4/9）、西四命（乾坤艮兑 2/6/8/7）：捷法所得落宫。 -/
theorem jf_dongxi :
    (List.range 9).all (fun i =>
      let n := fymJi true (jfNan (i + 1))
      let m := fymJi false (jfNv (i + 1))
      (n == 1 || n == 3 || n == 4 || n == 9 || n == 2 || n == 6 || n == 8 || n == 7) &&
      (m == 1 || m == 3 || m == 4 || m == 9 || m == 2 || m == 6 || m == 8 || m == 7)) = true := by decide

/-- 基数十至十八之数字根归一：如 39→3、53→8。 -/
theorem jf_root_reduce :
    jfRoot 39 = 3 ∧ jfRoot 53 = 8 ∧ jfRoot 12 = 3 ∧ jfRoot 10 = 1 ∧ jfRoot 180 = 9 := by decide

end MingGuaJieFa
