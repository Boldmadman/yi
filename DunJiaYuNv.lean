import DunJiaSuanLi

/-!
# 遁甲演义 · 玉女守门

《遁甲演义》卷二「玉女守门」：
「玉女守门者，谓丁为玉女，而会天乙，直使之门也。
如阳遁一局，甲己月庚午时，丁奇在兑，而庚午时亦在兑，休门直使加地丁七宫是也。
故甲子用庚午，甲戌用己卯，甲申用戊子，甲午用丁酉，甲辰用丙午，甲寅用乙卯。」

钉死命题：
1. 玉女守门 = 值使门落于地盘丁宫。
2. 值使落宫 = 地盘丁宫 的时辰序恰为 h = 6 − 旬序（局无关，阴阳同）。
3. h 在 0..8 内唯一（值使宫以九宫循环，九步遍历九宫）。
4. 六锚：甲子旬庚午、甲戌旬己卯、甲申旬戊子、甲午旬丁酉、甲辰旬丙午、甲寅旬乙卯。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 玉女守门时辰序：h = 6 − 旬序。 -/
def yuNvH (f : Nat) : Nat := 6 - f

/-- 玉女守门：两遁各局各旬，h = 6−f 时值使宫恰为地盘丁宫。 -/
theorem yuNv_all :
    (List.range 54).all (fun n =>
      let k := n / 6 + 1
      let f := n % 6
      decide (zhiShiGongYang k f (yuNvH f) = gongOfGanYang k 3 ∧
              zhiShiGongYin k f (yuNvH f) = gongOfGanYin k 3)) = true := by
  decide

/-- h 在 0..8 内唯一：值使宫九步遍历九宫，丁宫只到一次。 -/
theorem yuNv_unique :
    (List.range 54).all (fun n =>
      let k := n / 6 + 1
      let f := n % 6
      let hy := (List.range 9).filter (fun h => zhiShiGongYang k f h == gongOfGanYang k 3)
      let hn := (List.range 9).filter (fun h => zhiShiGongYin k f h == gongOfGanYin k 3)
      decide (hy = [yuNvH f] ∧ hn = [yuNvH f])) = true := by
  decide

/-- 六锚：旬序 f → (时干序, 时支序)，即庚午、己卯、戊子、丁酉、丙午、乙卯。 -/
theorem yuNv_liu_an :
    ((List.range 6).map (fun f => (yuNvH f, (xunZhi f + yuNvH f) % 12))) =
      [(6, 6), (5, 3), (4, 0), (3, 9), (2, 6), (1, 3)] := by
  decide

/-- 局无关：h 只由旬序定，六旬值各一，与局数、阴阳无关。 -/
theorem yuNv_ju_wuGuan :
    ((List.range 6).map yuNvH) = [6, 5, 4, 3, 2, 1] := by
  decide
