/-!
# 玄空年·月·日·时·刻飞星（底本 朱祖夏《阳宅实用风水讲义》第十章）

钉死命题：
1. 三元九运：1864 年起每 20 年一运，`yun y = ((y-1864)/20) % 9 + 1`；
   1864–1883 一运 … 2004–2023 八运，2024–2043 九运。
2. 年星：上元甲子（1864）一白入中，逐年后退一位（逆行）；
   1864=一白、1924=四绿、1984=七赤、1995=五黄、1996=四绿、2044=一白。
3. 月星：按年支分三组——子午卯酉年正月八白、辰戌丑未年正月五黄、寅申巳亥年正月二黑，
   各月逐月逆减一位（十二个月全表钉死）。
4. 日星：全年分六段（冬至／雨水／谷雨 顺行；夏至／处暑／霜降 逆行），
   六段甲子日入中之星依次为 一白·七赤·四绿·九紫·三碧·六白，
   段内按六十甲子日序顺数或逆数；例 2000 年立春后十三日乙巳 = 六白入中。
5. 时星：日支分三组，冬至后顺行、夏至后逆行；
   子时入中：子午卯酉日 冬至一白／夏至九紫，寅申巳亥日 冬至七赤／夏至三碧，
   辰戌丑未日 冬至四绿／夏至六白（六组十二时辰全表钉死）。
6. 刻星：一时辰分八刻（每刻十五分钟），自时星入中起顺数，
   一刻九紫、二刻一白 … 八刻七赤（以戌时八白入中为书例）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace XuanKongFeiXing

/-- 九星循环取值：索引 0..8 对应 一白…九紫（即索引 +1）。 -/
def xfCyc (n : Nat) : Nat := n % 9 + 1

/-- 三元九运：1864 年起二十年一运，一运…九运。 -/
def xfYun (y : Nat) : Nat := ((y - 1864) / 20) % 9 + 1

/-- 年星：1864 甲子一白入中，逐年逆行一位。 -/
def xfNian (y : Nat) : Nat := xfCyc ((1864 + 9 * 100000 - y) % 9)

/-- 月星：年支组（0=子午卯酉，1=辰戌丑未，2=寅申巳亥），月序 1..12。 -/
def xfYue (grp m : Nat) : Nat :=
  let start := match grp with | 0 => 7 | 1 => 4 | _ => 1
  xfCyc ((start + 9 * 12 - (m - 1)) % 9)

/-- 日星：六段起星（索引 = 星数-1）。 -/
def xfRiStart : List Nat := [0, 6, 3, 8, 2, 5]

/-- 日星：段 k（0..5），六十甲子日序 i（0..59）。前三段顺行，后三段逆行。 -/
def xfRi (k i : Nat) : Nat :=
  let s := (xfRiStart.getD k 0)
  if k < 3 then xfCyc ((s + i) % 9) else xfCyc ((s + 9 * 7 - i) % 9)

/-- 时星：日支组（0=子午卯酉，1=寅申巳亥，2=辰戌丑未），时支序 0..11，冬至后(true)/夏至后(false)。 -/
def xfShi (g h : Nat) (dongzhi : Bool) : Nat :=
  let sw := match g with | 0 => 0 | 1 => 6 | _ => 3
  let ss := match g with | 0 => 8 | 1 => 2 | _ => 5
  if dongzhi then xfCyc ((sw + h) % 9) else xfCyc ((ss + 9 * 2 - h) % 9)

/-- 刻星：时星入中 t，第 k 刻（1..8）自 t 起顺数。 -/
def xfKe (t k : Nat) : Nat := xfCyc ((t - 1 + k) % 9)

/-- 月星全表：三组年支 × 十二个月（书 p254 表）。 -/
def xfYueTable : List (List Nat) :=
  [ [8,7,6,5,4,3,2,1,9,8,7,6]
  , [5,4,3,2,1,9,8,7,6,5,4,3]
  , [2,1,9,8,7,6,5,4,3,2,1,9] ]

/-- 日星六段起星表：甲子日入中之星（书 p256 表头行）。 -/
def xfRiStartTable : List Nat := [1, 7, 4, 9, 3, 6]

/-- 时星全表：六组（三组日支 × 冬/夏至）× 十二时辰（书 p260 表）。 -/
def xfShiTable : List (List Nat) :=
  [ [1,2,3,4,5,6,7,8,9,1,2,3]     -- 子午卯酉 冬至后
  , [9,8,7,6,5,4,3,2,1,9,8,7]     -- 子午卯酉 夏至后
  , [7,8,9,1,2,3,4,5,6,7,8,9]     -- 寅申巳亥 冬至后
  , [3,2,1,9,8,7,6,5,4,3,2,1]     -- 寅申巳亥 夏至后
  , [4,5,6,7,8,9,1,2,3,4,5,6]     -- 辰戌丑未 冬至后
  , [6,5,4,3,2,1,9,8,7,6,5,4] ]   -- 辰戌丑未 夏至后

/-- 三元九运：1984 七运、2004 八运、2024 九运、1864 一运。 -/
theorem xf_yun : xfYun 1864 = 1 ∧ xfYun 1883 = 1 ∧ xfYun 1884 = 2 ∧
    xfYun 1984 = 7 ∧ xfYun 2003 = 7 ∧ xfYun 2004 = 8 ∧ xfYun 2024 = 9 := by
  decide

/-- 年星：三元甲子与书例（1984 七赤、1995 五黄、1996 四绿）。 -/
theorem xf_nian : xfNian 1864 = 1 ∧ xfNian 1924 = 4 ∧ xfNian 1984 = 7 ∧
    xfNian 1995 = 5 ∧ xfNian 1996 = 4 ∧ xfNian 2044 = 1 := by
  decide

/-- 月星三组十二个月全表与书表逐格相符。 -/
theorem xf_yue_table :
    (List.range 3).all (fun g => (List.range 12).all (fun m =>
      xfYue g (m + 1) == (xfYueTable.getD g []).getD m 0)) = true := by
  decide

/-- 月星书例：1995 乙亥年（寅申巳亥组）正月二黑、八月四绿、十二月九紫。 -/
theorem xf_yue_ex : xfYue 2 1 = 2 ∧ xfYue 2 8 = 4 ∧ xfYue 2 12 = 9 ∧
    xfYue 0 1 = 8 ∧ xfYue 1 1 = 5 := by
  decide

/-- 日星六段甲子起星与书表一致。 -/
theorem xf_ri_start : (List.range 6).all (fun k => xfRi k 0 == xfRiStartTable.getD k 0) = true := by
  decide

/-- 日星书例：2000 年立春后十三日为乙巳日（六十甲子序 41），六白入中。 -/
theorem xf_ri_ex : xfRi 0 41 = 6 ∧ xfRi 0 0 = 1 ∧ xfRi 0 1 = 2 ∧ xfRi 3 0 = 9 ∧ xfRi 3 1 = 8 := by
  decide

/-- 时星六组十二时辰全表与书表逐格相符。 -/
theorem xf_shi_table :
    (List.range 6).all (fun r => (List.range 12).all (fun h =>
      xfShi (r / 2) h (r % 2 == 0) == (xfShiTable.getD r []).getD h 0)) = true := by
  decide

/-- 时星书例：2000 年立春后十三日乙巳（日支巳→寅申巳亥组）冬至后午时四绿入中。 -/
theorem xf_shi_ex : xfShi 1 6 true = 4 ∧ xfShi 1 0 true = 7 ∧ xfShi 0 0 true = 1 ∧ xfShi 0 0 false = 9 := by
  decide

/-- 刻星书例：夏至后庚子日戌时八白入中，一刻九紫、五刻四绿、八刻七赤。 -/
theorem xf_ke_ex : xfKe 8 1 = 9 ∧ xfKe 8 5 = 4 ∧ xfKe 8 8 = 7 := by
  decide

/-- 刻星：八刻之值恰为九星中除时星本身外的其余八星（互异且不含 t）。 -/
theorem xf_ke_eight (t : Nat) (ht : 1 ≤ t ∧ t ≤ 9) :
    ([1,2,3,4,5,6,7,8,9].filter (fun s => s != t)).all
      (fun s => (List.range 8).any (fun k => xfKe t (k + 1) == s)) = true ∧
    (List.range 8).all (fun k => (List.range 8).all (fun j =>
      k != j → xfKe t (k + 1) != xfKe t (j + 1))) = true := by
  have h1 : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- 年星与运星相配：同运之内年星九年内遍历九星（一运 1864 起九星全）。 -/
theorem xf_nian_nine :
    [1,2,3,4,5,6,7,8,9].all (fun s => (List.range 9).any (fun k => xfNian (1864 + k) == s)) = true := by
  decide

/-- 三组月星之正月星互异（8/5/2）且三组正月之和 = 15。 -/
theorem xf_yue_three : xfYue 0 1 + xfYue 1 1 + xfYue 2 1 = 15 ∧
    xfYue 0 1 ≠ xfYue 1 1 ∧ xfYue 1 1 ≠ xfYue 2 1 ∧ xfYue 0 1 ≠ xfYue 2 1 := by
  decide

end XuanKongFeiXing
