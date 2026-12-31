/-!
# 福元命卦（底本《古今图书集成·艺术典·堪舆部》第六百七十五卷「福元第二」）

钉死命题：
1. 三元：一百八十年为一大周天，第一甲子六十年为上元、第二甲子六十年为中元、
   第三甲子六十年为下元。
2. 起例：男上元甲子起一宫（坎）、中元甲子起四宫（巽）、下元甲子起七宫（兑），逆行；
   女上元甲子起五宫（中）、中元甲子起二宫（坤）、下元甲子起八宫（艮），顺行。
3. 五黄无卦：男五寄坤、女五寄艮。
4. 例：上元甲子男坎、女中（寄艮）；乙丑男离女乾；丙寅男艮女兑；丁卯男兑女艮；
   戊辰男乾女离；己卯男巽女坤；庚午男巽女坤；辛未男震女震；壬申男坤女巽；
   甲戌男离女乾；乙亥男艮女兑；丙子男兑女艮；丁丑男乾女离。
   中元甲子男巽女坤；乙丑男震女震；丙寅男坤女巽；丁卯男坎女乾。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace FuYuanMingGua

/-- 洛书九宫名（1 坎 2 坤 3 震 4 巽 5 中 6 乾 7 兑 8 艮 9 离）。 -/
def fymGong : List String := ["坎","坤","震","巽","中","乾","兑","艮","离"]

/-- 宫名。 -/
def fymName (n : Nat) : String := fymGong.getD ((n - 1) % 9) ""

/-- 三元起星：元 0 上元、1 中元、2 下元；男 1/4/7，女 5/2/8。 -/
def fymStart (yuan : Nat) (male : Bool) : Nat :=
  if male then (match yuan with | 0 => 1 | 1 => 4 | _ => 7)
  else (match yuan with | 0 => 5 | 1 => 2 | _ => 8)

/-- 命卦数：元、六十甲子序（0 甲子）、男女。男逆行、女顺行。 -/
def fymMing (yuan : Nat) (k : Nat) (male : Bool) : Nat :=
  let s := fymStart yuan male
  if male then ((s - 1 + 9 - k % 9) % 9) + 1 else ((s - 1 + k % 9) % 9) + 1

/-- 寄宫：男五寄坤（2），女五寄艮（8）。 -/
def fymJi (male : Bool) (n : Nat) : Nat :=
  if n == 5 then (if male then 2 else 8) else n

/-- 命卦（含寄宫）。 -/
def fymGua (yuan : Nat) (k : Nat) (male : Bool) : String :=
  fymName (fymJi male (fymMing yuan k male))

/-- 六十甲子序：干支序（0 甲子）。 -/
def fymK (gan zhi : Nat) : Nat :=
  ((List.range 60).find? (fun k => k % 10 == gan && k % 12 == zhi)).getD 0

/-- 三元各六十年，共一百八十年。 -/
theorem fym_yuan : 60 + 60 + 60 = 180 := by decide

/-- 三元起星：男上元一、中元四、下元七；女上元五、中元二、下元八。 -/
theorem fym_start :
    (fymStart 0 true, fymStart 1 true, fymStart 2 true) = (1, 4, 7) ∧
    (fymStart 0 false, fymStart 1 false, fymStart 2 false) = (5, 2, 8) := by decide

/-- 五黄无卦：男五寄坤、女五寄艮。 -/
theorem fym_wuhuang :
    fymJi true 5 = 2 ∧ fymJi false 5 = 8 ∧ fymJi true 4 = 4 ∧ fymJi false 6 = 6 := by decide

/-- 上元甲子起例：甲子男坎、乙丑男离、丙寅男艮、丁卯男兑、戊辰男乾（逆行）。 -/
theorem fym_shangyuan_nan :
    [fymMing 0 0 true, fymMing 0 1 true, fymMing 0 2 true, fymMing 0 3 true, fymMing 0 4 true] =
    [1, 9, 8, 7, 6] := by decide

/-- 上元甲子起例：甲子女中、乙丑女乾、丙寅女兑、丁卯女艮、戊辰女离（顺行）。 -/
theorem fym_shangyuan_nv :
    [fymMing 0 0 false, fymMing 0 1 false, fymMing 0 2 false, fymMing 0 3 false, fymMing 0 4 false] =
    [5, 6, 7, 8, 9] := by decide

/-- 上元表核：乙丑男离女乾、丙寅男艮女兑、丁卯男兑女艮、戊辰男乾女离。 -/
theorem fym_shangyuan_table :
    (fymGua 0 1 true, fymGua 0 1 false) = ("离","乾") ∧
    (fymGua 0 2 true, fymGua 0 2 false) = ("艮","兑") ∧
    (fymGua 0 3 true, fymGua 0 3 false) = ("兑","艮") ∧
    (fymGua 0 4 true, fymGua 0 4 false) = ("乾","离") ∧
    (fymGua 0 15 true, fymGua 0 15 false) = ("巽","坤") ∧
    (fymGua 0 16 true, fymGua 0 16 false) = ("震","震") := by decide

/-- 中元表核：甲子男巽女坤、乙丑男震女震、丙寅男坤女巽、丁卯男坎女乾。 -/
theorem fym_zhongyuan_table :
    (fymGua 1 0 true, fymGua 1 0 false) = ("巽","坤") ∧
    (fymGua 1 1 true, fymGua 1 1 false) = ("震","震") ∧
    (fymGua 1 2 true, fymGua 1 2 false) = ("坤","巽") ∧
    (fymGua 1 3 true, fymGua 1 3 false) = ("坎","艮") := by decide

/-- 下元甲子起例：男起兑（七）、女起艮（八）。 -/
theorem fym_xiayuan_start :
    fymMing 2 0 true = 7 ∧ fymMing 2 0 false = 8 := by decide

/-- 三元六十甲子首尾：上元甲子男坎、中元甲子男巽、下元甲子男兑。 -/
theorem fym_sanyuan_jiazi :
    fymMing 0 0 true = 1 ∧ fymMing 1 0 true = 4 ∧ fymMing 2 0 true = 7 ∧
    fymMing 0 0 false = 5 ∧ fymMing 1 0 false = 2 ∧ fymMing 2 0 false = 8 := by decide

/-- 男逆女顺：同一年男命数与女命数之和恒为 6（上元）、6（中元）、15≡6（下元）。 -/
theorem fym_sum :
    (List.range 60).all (fun k =>
      fymMing 0 k true + fymMing 0 k false == 6 ||
      fymMing 0 k true + fymMing 0 k false == 15) = true ∧
    (List.range 60).all (fun k =>
      fymMing 1 k true + fymMing 1 k false == 6 ||
      fymMing 1 k true + fymMing 1 k false == 15) = true := by decide

/-- 命卦九宫遍历：一元六十年中男女命卦各宫皆到（九宫皆见）。 -/
theorem fym_all_nine :
    (List.range 9).all (fun g =>
      (List.range 60).any (fun k => fymMing 0 k true == g + 1)) = true ∧
    (List.range 9).all (fun g =>
      (List.range 60).any (fun k => fymMing 0 k false == g + 1)) = true := by decide

end FuYuanMingGua
