import QiMenJu

/-!
# 遁甲演义 · 节气三元局表

《遁甲演义》卷一阳遁诗十六句、阴遁诗十六句，逐句还原为二十四气七十二局。
与《奇门枢要》七十二年局表逐项比对：七十一项相同，唯小暑一条倒乙
（演义诗「小暑八五二之间」，阴遁三元律当为八二五；同段大暑七一四、立秋二五八、
处暑一四七皆合律，枢要表亦作 8,2,5）。

钉死命题：
1. 演义表与枢要表 24 项中 23 项相同，唯一不同在小暑（index 13）。
2. 把演义小暑 (8,5,2) 改为 (8,2,5) 后，演义表与枢要表完全相同。
3. 演义阴遁三元律：中元 = 上元 + 3、下元 = 上元 + 6（九宫回卷）；
   24 条中只有小暑违律。
4. 演义阳遁三元律全部合：中元 = 上元 + 6、下元 = 上元 + 3。
5. 每节气三元两两不同、模 3 同余；七十二局九局各八次。

纯 core Lean 4.36，零 sorry。依赖 QiMenJu 模块。
-/

/-- 演义二十四气三元局表：(上元，中元，下元)，冬至起，前十二阳遁，后十二阴遁。 -/
def yanJu : List (Nat × Nat × Nat) :=
  [(1,7,4),(2,8,5),(3,9,6),(8,5,2),(9,6,3),(1,7,4),(3,9,6),(4,1,7),(5,2,8),(4,1,7),(5,2,8),(6,3,9),
   (9,3,6),(8,5,2),(7,1,4),(2,5,8),(1,4,7),(9,3,6),(7,1,4),(6,9,3),(5,8,2),(6,9,3),(5,8,2),(4,7,1)]

/-- 与枢要表比对：唯一不同在第 14 条（index 13，小暑）。 -/
theorem yan_ju_diff :
    ((List.range 24).filter (fun i =>
      decide (yanJu.getD i (0,0,0) ≠ juTable.getD i (0,0,0)))) = [13] := by
  decide

/-- 小暑条：演义作 (8,5,2)，枢要作 (8,2,5)——倒乙。 -/
theorem xiaoshu_daoYi :
    yanJu.getD 13 (0,0,0) = (8,5,2) ∧ juTable.getD 13 (0,0,0) = (8,2,5) := by
  decide

/-- 校改演义小暑为 (8,2,5)，演义表与枢要表完全一致。 -/
def yanJuFix : List (Nat × Nat × Nat) := yanJu.set 13 (8,2,5)

theorem yanJuFix_eq : yanJuFix = juTable := by
  decide

/-- 演义阴遁三元律：中元 = 上元 + 3、下元 = 上元 + 6（回卷）；唯小暑违律。 -/
theorem yan_yin_structure :
    ((List.range 12).filter (fun i =>
      let t := yanJu.getD (i + 12) (0,0,0)
      decide (t.2.1 ≠ wrap9 (t.1 + 3) ∨ t.2.2 ≠ wrap9 (t.1 + 6)))) = [1] := by
  decide

/-- 演义阳遁三元律：中元 = 上元 + 6、下元 = 上元 + 3（回卷），十二条全合。 -/
theorem yan_yang_structure :
    ((List.range 12).filter (fun i =>
      let t := yanJu.getD i (0,0,0)
      decide (t.2.1 ≠ wrap9 (t.1 + 6) ∨ t.2.2 ≠ wrap9 (t.1 + 3)))) = [] := by
  decide

/-- 每节气三元两两不同。 -/
theorem yan_ju_distinct :
    (yanJu.all fun t => t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2) = true := by
  decide

/-- 每节气三元模 3 同余。 -/
theorem yan_ju_mod3 :
    (yanJu.all fun t => t.1 % 3 == t.2.1 % 3 && t.1 % 3 == t.2.2 % 3) = true := by
  decide

/-- 七十二局摊平。 -/
def yanFlat : List Nat := yanJu.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- 七十二局九局各出现八次。 -/
theorem yan_ju_uniform :
    ((List.range 9).all fun i => (yanFlat.filter fun x => x == i + 1).length == 8) = true := by
  decide
