import DunJiaZhiFu

/-!
# 遁甲演义 · 逐时移宫与两则算例

《遁甲演义》卷一「时家奇门」逐时移宫：
阳一局甲子旬，甲子时蓬星休门俱在一宫；乙丑时蓬星在九、休门在二宫；
丙寅时蓬星在八、休门在三宫。

卷三「奇遁布局法」两则完整算例：
1. 万历二十五年四月十二壬申日丙午时，小满中局阳遁二局：地盘甲子戊在坤二、乙奇坎一、
   丙奇离九、丁奇艮八；甲辰旬值符天心（乾六），时干丙泊离九，天盘心到九、
   蓬（乙奇）到坤二、任（丁奇）到兑七、英（丙奇）到艮八。
2. 万历二十五年五月十一辛丑日丙申时，夏至中局阴遁三局：甲午旬值符天英（离九），
   时干丙泊中五寄坤二，天盘英到二、禽丙奇到兑七、心丁奇到坎一、辅乙奇到离九；
   值使景门逆数至兑七。

钉死命题：
1. 逐时移宫三时（甲子、乙丑、丙寅）星、门落宫逐一吻合。
2. 阳二局丙午时：地盘九干、值符宫六、天盘四星、三奇落宫、值使宫八，全盘合。
3. 阴三局丙申时：地盘九干、值符宫九、天盘四星、三奇落宫、值使宫七，全盘合。
4. 时干之宫：甲时遁旬首仪，余干直取（两例皆丙泊离九 / 丙泊中五）。

纯 core Lean 4.36，零 sorry。依赖 DunJiaZhiFu 模块。
-/

/-- 时干：旬内第 h 时之干（甲遁旬首仪，余干直取）。 -/
def shiGan (f h : Nat) : Nat := if h % 10 = 0 then 4 + f else h % 10

/-- 干在地盘之宫（阳遁）。 -/
def gongOfGanYang (k stem : Nat) : Nat :=
  (((List.range 9).find? (fun i => dipanYang k (i + 1) == stem)).getD 0) + 1

/-- 干在地盘之宫（阴遁）。 -/
def gongOfGanYin (k stem : Nat) : Nat :=
  (((List.range 9).find? (fun i => dipanYin k (i + 1) == stem)).getD 0) + 1

/-- 天盘星是否乘于宫 g：星随宫走，中五寄坤二（坤二载芮、禽两星）。 -/
def xingAt (zf dst g home : Nat) : Bool :=
  tianXingHome zf dst g == home || (tianXingHome zf dst g == 2 && home == 5)

/-- 逐时移宫：阳一局甲子旬，甲子、乙丑、丙寅三时。 -/
theorem zhuShi_san_shi :
    -- 甲子时
    tianXingHome (zfGongYang 1 0) (ji2 (gongOfGanYang 1 (shiGan 0 0))) (ji2 (gongOfGanYang 1 (shiGan 0 0))) = 1 ∧
    zhiShiGongYang 1 0 0 = 1 ∧
    -- 乙丑时：蓬星在九、休门在二
    gongOfGanYang 1 (shiGan 0 1) = 9 ∧
    zhiShiGongYang 1 0 1 = 2 ∧
    -- 丙寅时：蓬星在八、休门在三
    gongOfGanYang 1 (shiGan 0 2) = 8 ∧
    zhiShiGongYang 1 0 2 = 3 := by
  decide

/-- 阳二局丙午时（小满中局，甲辰旬，h=2）：地盘九干。 -/
theorem yang2_dipan :
    ((List.range 9).map (fun i => dipanYang 2 (i + 1))) = [1, 4, 5, 6, 7, 8, 9, 3, 2] := by
  decide

/-- 阳二局丙午时：值符宫六（天心），时干丙在离九，值使宫八。 -/
theorem yang2_bingWu :
    zfGongYang 2 4 = 6 ∧
    shiGan 4 2 = 2 ∧
    gongOfGanYang 2 2 = 9 ∧
    zhiShiGongYang 2 4 2 = 8 := by
  decide

/-- 阳二局丙午时：天盘四星到位（心九、蓬二、任七、英八）。 -/
theorem yang2_tianpan_xing :
    tianXingHome 6 9 9 = 6 ∧ tianXingHome 6 9 2 = 1 ∧
    tianXingHome 6 9 7 = 8 ∧ tianXingHome 6 9 8 = 9 := by
  decide

/-- 阳二局丙午时：三奇到位（乙二、丙八、丁七）。 -/
theorem yang2_tianpan_qi :
    tianGanAt 2 true 6 9 2 1 = true ∧
    tianGanAt 2 true 6 9 8 2 = true ∧
    tianGanAt 2 true 6 9 7 3 = true := by
  decide

/-- 阴三局丙申时（夏至中局，甲午旬，h=2）：地盘九干。 -/
theorem yin3_dipan :
    ((List.range 9).map (fun i => dipanYin 3 (i + 1))) = [6, 5, 4, 1, 2, 3, 9, 8, 7] := by
  decide

/-- 阴三局丙申时：值符宫九（天英），时干丙在中五寄坤二，值使宫七（景门加兑）。 -/
theorem yin3_bingShen :
    zfGongYin 3 3 = 9 ∧
    shiGan 3 2 = 2 ∧
    gongOfGanYin 3 2 = 5 ∧
    zhiShiGongYin 3 3 2 = 7 := by
  decide

/-- 阴三局丙申时：天盘四星到位（英二、禽七、心一、辅九）。 -/
theorem yin3_tianpan_xing :
    xingAt 9 2 2 9 = true ∧ xingAt 9 2 7 5 = true ∧
    xingAt 9 2 1 6 = true ∧ xingAt 9 2 9 4 = true := by
  decide

/-- 阴三局丙申时：三奇到位（丙七火入金乡、丁一火入水地、乙九玉兔当阳）。 -/
theorem yin3_tianpan_qi :
    tianGanAt 3 false 9 2 7 2 = true ∧
    tianGanAt 3 false 9 2 1 3 = true ∧
    tianGanAt 3 false 9 2 9 1 = true := by
  decide

/-- 两例时干皆丙：旬内第 2 时之干为丙（甲子旬、甲午旬同）。 -/
theorem shiGan_bing :
    shiGan 0 2 = 2 ∧ shiGan 3 2 = 2 ∧ shiGan 4 2 = 2 := by
  decide
