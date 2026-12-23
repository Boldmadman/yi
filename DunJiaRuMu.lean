import DunJiaSuanLi

/-!
# 遁甲演义 · 三奇入墓与时干入墓

《遁甲演义》卷二「三奇入墓」：
「三奇墓者，谓六乙日奇下临二宫，六丙月奇到六宫，六丁星奇下临八宫。」
「戊戌壬辰兼丙戌，癸未丁丑己同凶。」
经云「三奇入墓何时辰，丙奇乾上乙临坤，或遇丙奇居戌上，还加丁向丑中存。」

钉死命题：
1. 三奇入墓三宫：乙临坤二（未）、丙临乾六（戌）、丁临艮八（丑）；
   三宫所藏地支恰含墓支（未、戌、丑）。
2. 时干入墓六例：(丙,戌)、(壬,辰)、(丁,丑)、(癸,未)、(戊,戌)、(己,丑)；
   逐一合十二长生之墓（阳干墓、阴干墓）。
3. 混用之实：乙取五行墓（木墓未，坤二），非阴干墓（乙墓戌，乾六）；
   丁取阴干墓（丑，艮八），非五行墓（火墓戌，乾六）；丙两口径同归戌（乾六）。
   即同一表内三奇各取一套口径。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 三奇入墓：(干, 宫)：乙 1→2、丙 2→6、丁 3→8。 -/
def sanQiMu : List (Nat × Nat) := [(1, 2), (2, 6), (3, 8)]

/-- 三奇入墓之墓支：未 7、戌 10、丑 1。 -/
def sanQiMuZhi : List Nat := [7, 10, 1]

/-- 三奇入墓宫所藏地支恰含墓支（坤二未、乾六戌、艮八丑）。 -/
theorem sanQi_mu_gong :
    (List.range 3).all (fun i =>
      let g := (sanQiMu.getD i (0, 0)).2
      (gongZhiAt g).contains (sanQiMuZhi.getD i 0)) = true := by
  decide

/-- 五行墓（阳干）：木未7 火戌10 土戌10 金丑1 水辰4。 -/
def muYang : List Nat := [7, 10, 10, 1, 4]

/-- 五行墓（阴干）：木戌10 火丑1 土丑1 金辰4 水未7。 -/
def muYin : List Nat := [10, 1, 1, 4, 7]

/-- 干五行：甲乙木0 丙丁火1 戊己土2 庚辛金3 壬癸水4。 -/
def ruMuGanWx (d : Nat) : Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4].getD d 0

/-- 干之墓支（按阴阳取）。 -/
def muZhi (gan : Nat) : Nat :=
  if gan % 2 = 0 then muYang.getD (ruMuGanWx gan) 0 else muYin.getD (ruMuGanWx gan) 0

/-- 时干入墓六例：(干, 支)。 -/
def shiGanMu : List (Nat × Nat) := [(2, 10), (8, 4), (3, 1), (9, 7), (4, 10), (5, 1)]

/-- 时干入墓六例皆合阴阳墓：丙戌、壬辰、丁丑、癸未、戊戌、己丑。 -/
theorem shiGan_mu_liu :
    (shiGanMu.all fun p => muZhi p.1 == p.2) = true := by
  decide

/-- 混用之实：乙（1）的墓支按阴阳取为戌 10，而书取未 7（坤二）；
    丁（3）按阴阳取为丑 1（艮八）而五行墓为戌 10（乾六）。 -/
theorem sanQi_mu_hunYong :
    muZhi 1 = 10 ∧ sanQiMuZhi.getD 0 0 = 7 ∧
    muZhi 3 = 1 ∧ muYang.getD (ruMuGanWx 3) 0 = 10 ∧
    muZhi 2 = 10 ∧ sanQiMuZhi.getD 1 0 = 10 := by
  decide
