import QiMenDi

/-!
# 遁甲演义 · 地盘十八局

《遁甲演义》卷一「阳甲子戊一诗曰」「阴甲子戊九诗曰」：
阳遁戊起局宫顺布六仪，丁丙乙三奇接癸逆布（戊k 己k+1 庚k+2 辛k+3 壬k+4 癸k+5
丁k+6 丙k+7 乙k+8，皆九宫回卷）；阴遁戊起局宫逆布六仪，三奇顺布（戊k 己k−1 …
乙k−8）。此即「阳遁仪顺而奇逆，阴遁仪逆而奇顺」。

钉死命题：
1. 演义阳遁地盘定义与《奇门枢要》QiMenDi 地盘逐宫一致（81/81）。
2. 演义阴遁地盘定义与枢要地盘逐宫一致（81/81），合计 162/162 同构。
3. 阳一局诗九位：戊1 己2 庚3 辛4 壬5 癸6 丁7 丙8 乙9。
4. 阴九局诗九位：戊9 己8 庚7 辛6 壬5 癸4 丁3 丙2 乙1。
5. 顺逆律：阳遁六仪顺飞（+1）三奇逆飞（+1 接癸后仍顺数干序，宫位加一）；
   阴遁六仪逆飞、三奇顺飞；每局九干各现一次，戊居局宫。

纯 core Lean 4.36，零 sorry。依赖 QiMenDi 模块。
-/

/-- 演义地盘干序：戊己庚辛壬癸丁丙乙（自戊起，丁丙乙接癸后）。 -/
def yanSeq : List Nat := [4, 5, 6, 7, 8, 9, 3, 2, 1]

/-- 演义阳遁 k 局宫 g 之地盘干：自局宫顺数干序。 -/
def yanDipanYang (k g : Nat) : Nat := yanSeq.getD ((g + 9 - k) % 9) 0

/-- 演义阴遁 k 局宫 g 之地盘干：自局宫逆数干序。 -/
def yanDipanYin (k g : Nat) : Nat := yanSeq.getD ((k + 9 - g) % 9) 0

/-- 演义阳遁地盘与枢要逐宫一致（81/81）。 -/
theorem yan_yang_eq_qimen :
    (List.range 81).all (fun n =>
      let k := n / 9 + 1
      let g := n % 9 + 1
      decide (yanDipanYang k g = dipanYang k g)) = true := by
  decide

/-- 演义阴遁地盘与枢要逐宫一致（81/81）。 -/
theorem yan_yin_eq_qimen :
    (List.range 81).all (fun n =>
      let k := n / 9 + 1
      let g := n % 9 + 1
      decide (yanDipanYin k g = dipanYin k g)) = true := by
  decide

/-- 阳一局诗九位：戊1 己2 庚3 辛4 壬5 癸6 丁7 丙8 乙9。 -/
theorem yang1_shi :
    ((List.range 9).map (fun i => yanDipanYang 1 (i + 1))) = [4,5,6,7,8,9,3,2,1] := by
  decide

/-- 阴九局诗九位：戊9 己8 庚7 辛6 壬5 癸4 丁3 丙2 乙1（宫一至九）。 -/
theorem yin9_shi :
    ((List.range 9).map (fun i => yanDipanYin 9 (i + 1))) = [1,2,3,9,8,7,6,5,4] := by
  decide

/-- 每局九干各现一次（两遁各九局）。 -/
theorem yan_dipan_full :
    ((List.range 9).all (fun i =>
      (((List.range 9).map (fun j => yanDipanYang (i + 1) (j + 1))).eraseDups.length = 9) &&
      (((List.range 9).map (fun j => yanDipanYin (i + 1) (j + 1))).eraseDups.length = 9))) = true := by
  decide

/-- 戊居局宫：两遁皆然。 -/
theorem yan_wu_at_ju :
    (List.range 9).all (fun i =>
      decide (yanDipanYang (i + 1) (i + 1) = 4 ∧ yanDipanYin (i + 1) (i + 1) = 4)) = true := by
  decide

/-- 阳遁六仪顺飞：己、庚、辛、壬、癸依次在局宫后一至五宫。 -/
theorem yan_yang_yi_shun :
    (List.range 9).all (fun i =>
      let k := i + 1
      decide (yanDipanYang k (((k) % 9) + 1) = 5 ∧
              yanDipanYang k (((k + 1) % 9) + 1) = 6 ∧
              yanDipanYang k (((k + 4) % 9) + 1) = 9)) = true := by
  decide

/-- 阴遁六仪逆飞：己、庚、辛、壬、癸依次在局宫前一至五宫。 -/
theorem yan_yin_yi_ni :
    (List.range 9).all (fun i =>
      let k := i + 1
      decide (yanDipanYin k (((k + 7) % 9) + 1) = 5 ∧
              yanDipanYin k (((k + 6) % 9) + 1) = 6 ∧
              yanDipanYin k (((k + 3) % 9) + 1) = 9)) = true := by
  decide
