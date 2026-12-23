import DunJiaSuanLi

/-!
# 遁甲演义 · 三奇得使

《遁甲演义》卷二「三奇得使」：
歌曰「三奇得使诚堪使，六甲遇之非小补。乙马逢犬丙鼠猴，六丁玉女骑龙虎。」
甲戌甲午乙为使，甲子甲申丙为使，甲辰甲寅丁为使。
六对：乙加甲戌（己）、乙加甲午（辛）；丙加甲子（戊）、丙加甲申（庚）；
丁加甲辰（壬）、丁加甲寅（癸）。其中三对兼凶格：乙加辛（龙逃走）、
丙加庚（荧入白）、丁加癸（雀入江）。

钉死命题：
1. 六对 = (奇干, 旬首仪干)：乙配己辛、丙配戊庚、丁配壬癸。
2. 每奇各得两旬：乙得甲戌甲午、丙得甲子甲申、丁得甲辰甲寅。
3. 歌诀地支核对：犬戌、马午；鼠子、猴申；龙辰、虎寅——恰是各奇所使两旬之旬首支。
4. 六对中三对兼凶格（与格表相交）：乙辛、丙庚、丁癸。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 三奇得使六对：(奇干, 旬首仪干, 旬序 f)。 -/
def deShi : List (Nat × Nat × Nat) :=
  [(1, 5, 1), (1, 7, 3), (2, 4, 0), (2, 6, 2), (3, 8, 4), (3, 9, 5)]

/-- 六对之仪干恰是旬首仪（戊己庚辛壬癸）：仪干 = 4 + f。 -/
theorem deShi_xunYi :
    (deShi.all fun p => p.2.1 == 4 + p.2.2) = true := by
  decide

/-- 每奇各得两旬：乙 2、丙 2、丁 2。 -/
theorem deShi_each_two :
    ((deShi.filter (fun p => p.1 == 1)).length = 2) ∧
    ((deShi.filter (fun p => p.1 == 2)).length = 2) ∧
    ((deShi.filter (fun p => p.1 == 3)).length = 2) := by
  decide

/-- 歌诀地支核对：乙得戌午（犬马）、丙得子申（鼠猴）、丁得辰寅（龙虎）。 -/
theorem deShi_geZhi :
    ((deShi.filter (fun p => p.1 == 1)).map (fun p => xunZhi p.2.2)) = [10, 6] ∧
    ((deShi.filter (fun p => p.1 == 2)).map (fun p => xunZhi p.2.2)) = [0, 8] ∧
    ((deShi.filter (fun p => p.1 == 3)).map (fun p => xunZhi p.2.2)) = [4, 2] := by
  decide

/-- 凶格三对（龙逃走乙辛、荧入白丙庚、雀入江丁癸）与六对相交，恰三对。 -/
def xiongGePairs : List (Nat × Nat) := [(1, 7), (2, 6), (3, 9)]

theorem deShi_jian_xiong :
    (deShi.filter (fun p => xiongGePairs.contains (p.1, p.2.1))).length = 3 := by
  decide
