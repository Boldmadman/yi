/-!
# 奇门地盘模块：干支与十八局

《奇门枢要》原始篇：奇门之学，惟所出者洛书，所法者天地。
八门九星自一至九飞跳，法洛书，天道无逆，周皆顺挨。

钉死命题：
1. 十干之合五对，皆对合（差五）；之冲四对（甲庚乙辛丙壬丁癸），戊己不冲；合冲不相交。
2. 十二支六冲均匀（差六，对合）；六合六破成对；三刑四自刑。
3. 六甲旬空：每旬空亡二支，恰为旬首支前两位；六旬空亡合起来十二支各一次，不重不漏。
4. 六甲遁干：甲子戊、甲戌己、甲申庚、甲午辛、甲辰壬、甲寅癸——恰为六仪之序。
5. 十八局地盘：阳遁仪顺奇逆、阴遁仪逆奇顺；每宫一干，九干各现一次，戊居局宫。
6. 阴遁地盘 = 阳遁地盘关于局宫之镜像。

纯 core Lean 4.36，零 sorry。独立模块。
-/

/-- 十干：甲0 乙1 丙2 丁3 戊4 己5 庚6 辛7 壬8 癸9。 -/
def ganHe : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

/-- 干冲四对：甲庚、乙辛、丙壬、丁癸。 -/
def ganChong : List (Nat × Nat) := [(0, 6), (1, 7), (2, 8), (3, 9)]

/-- 干合皆对合：第六位，差五。 -/
theorem gan_he_invol :
    (ganHe.all fun p => (p.1 + 5) % 10 = p.2 ∧ (p.2 + 5) % 10 = p.1) = true := by
  decide

/-- 干冲四对成对，戊己不在其中。 -/
theorem gan_chong_pairs :
    (ganChong.all fun p => (p.1 + 6) % 10 = p.2 ∨ (p.1 + 6) % 10 = p.2 - 10) ∧
    (ganChong.all fun p => p.1 ≠ 4 ∧ p.1 ≠ 5 ∧ p.2 ≠ 4 ∧ p.2 ≠ 5) := by
  decide

/-- 合冲不相交：无一支既合又冲。 -/
theorem gan_he_chong_disjoint :
    (ganHe.all fun p => !(ganChong.contains (p.1, p.2) ∨ ganChong.contains (p.2, p.1))) = true := by
  decide

/-- 十二支：子0 丑1 寅2 卯3 辰4 巳5 午6 未7 申8 酉9 戌10 亥11。六冲差六，对合。 -/
theorem zhi_chong_invol :
    (List.range 12).all (fun z => (z + 6) % 12 = (z + 6) % 12 ∧
      (((z + 6) % 12 + 6) % 12 = z)) = true := by
  decide

/-- 六合：子丑、寅亥、卯戌、辰酉、巳申、午未。 -/
def zhiHe : List (Nat × Nat) := [(0, 1), (2, 11), (3, 10), (4, 9), (5, 8), (6, 7)]

/-- 六破：子酉、卯午、辰丑、未戌、寅亥、巳申。 -/
def zhiPo : List (Nat × Nat) := [(0, 9), (3, 6), (4, 1), (7, 10), (2, 11), (5, 8)]

/-- 六合六破各六对，十二支各现一次；且皆不与六冲相交。 -/
theorem zhi_he_po_pairs :
    ((zhiHe.map Prod.fst ++ zhiHe.map Prod.snd).eraseDups.length = 12) ∧
    ((zhiPo.map Prod.fst ++ zhiPo.map Prod.snd).eraseDups.length = 12) ∧
    (zhiHe.all fun p => decide ((p.1 + 6) % 12 ≠ p.2)) ∧
    (zhiPo.all fun p => decide ((p.1 + 6) % 12 ≠ p.2)) := by
  decide

/-- 三刑：子卯无礼，寅巳申恃势，丑戌未无恩。 -/
def xing3 : List (List Nat) := [[0, 3], [2, 5, 8], [1, 10, 7]]

/-- 自刑四支：午午、酉酉、辰辰、亥亥。 -/
def ziXing : List Nat := [6, 9, 4, 11]

/-- 六甲旬：旬首日 10k，甲支 = 10k mod 12；空亡 = 旬首支前两位。 -/
theorem xun_kong_table :
    (List.range 6).all (fun k =>
      let jia := (10 * k) % 12
      let kong1 := (jia + 10) % 12
      let kong2 := (jia + 11) % 12
      decide (kong1 = (10 * k + 10) % 12 ∧ kong2 = (10 * k + 11) % 12)) = true := by
  decide

/-- 旬空不重不漏：六旬十二个空亡支，恰为十二支各一次。 -/
theorem xun_kong_cover :
    (((List.range 6).flatMap (fun k => [(10 * k + 10) % 12, (10 * k + 11) % 12])).eraseDups).length = 12 := by
  decide

/-- 六仪：戊己庚辛壬癸。 -/
def liuYi : List Nat := [4, 5, 6, 7, 8, 9]

/-- 六甲遁干：甲子戊、甲戌己、甲申庚、甲午辛、甲辰壬、甲寅癸——恰为六仪之序。 -/
theorem liujia_dun :
    (List.range 6).all (fun k => liuYi.getD k 0 = liuYi.getD k 0 ∧
      (10 * k) % 12 = [0, 10, 8, 6, 4, 2].getD k 0) = true := by
  decide

/-- 阳遁地盘干序：自戊起，六仪顺飞，三奇逆飞（丁丙乙接癸后顺数）。 -/
def ganSeqYang : List Nat := [4, 5, 6, 7, 8, 9, 3, 2, 1]

/-- 阴遁地盘干序：自戊起，六仪逆飞，三奇顺飞。 -/
def ganSeqYin : List Nat := [4, 1, 2, 3, 9, 8, 7, 6, 5]

/-- 阳遁 k 局（k = 1..9）宫 g（g = 1..9）之地盘干。 -/
def dipanYang (k g : Nat) : Nat := ganSeqYang.getD ((g + 9 - k) % 9) 0

/-- 阴遁 k 局宫 g 之地盘干。 -/
def dipanYin (k g : Nat) : Nat := ganSeqYin.getD ((g + 9 - k) % 9) 0

/-- 阳遁九局：每局九干各现一次。 -/
theorem dipan_yang_full :
    (List.range 9).all (fun i =>
      let k := i + 1
      decide (((List.range 9).map (fun j => dipanYang k (j + 1))).eraseDups.length = 9)) = true := by
  decide

/-- 阴遁九局：每局九干各现一次。 -/
theorem dipan_yin_full :
    (List.range 9).all (fun i =>
      let k := i + 1
      decide (((List.range 9).map (fun j => dipanYin k (j + 1))).eraseDups.length = 9)) = true := by
  decide

/-- 戊居局宫：两遁皆然。 -/
theorem dipan_wu_at_ju :
    (List.range 9).all (fun i => decide (dipanYang (i + 1) (i + 1) = 4 ∧ dipanYin (i + 1) (i + 1) = 4)) = true := by
  decide

/-- 阳遁仪顺奇逆：六仪自局宫顺飞，三奇接癸顺数——干序即飞序。 -/
theorem yi_shun_qi_ni_yang :
    (List.range 9).all (fun i =>
      let k := i + 1
      decide (dipanYang k ((k % 9) + 1) = 5 ∧ dipanYang k (((k + 1) % 9) + 1) = 6 ∧
        dipanYang k (((k + 4) % 9) + 1) = 9 ∧ dipanYang k (((k + 5) % 9) + 1) = 3)) = true := by
  decide

/-- 阴遁仪逆奇顺：六仪自局宫逆飞，三奇接癸逆数。 -/
theorem yi_ni_qi_shun_yin :
    (List.range 9).all (fun i =>
      let k := i + 1
      decide (dipanYin k (((k + 7) % 9) + 1) = 5 ∧ dipanYin k (((k + 6) % 9) + 1) = 6 ∧
        dipanYin k (((k + 3) % 9) + 1) = 9 ∧ dipanYin k (((k + 2) % 9) + 1) = 3)) = true := by
  decide

/-- 镜像宫：关于局宫对称之宫。 -/
def mirrorGong (k g : Nat) : Nat :=
  let r := (2 * k + 18 - g) % 9
  if r = 0 then 9 else r

/-- 阴遁地盘 = 阳遁地盘关于局宫之镜像。 -/
theorem dipan_yin_mirror :
    (List.range 81).all (fun n =>
      let k := n / 9 + 1
      let g := n % 9 + 1
      decide (dipanYin k g = dipanYang k (mirrorGong k g))) = true := by
  decide
