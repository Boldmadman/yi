import QiMenXing

/-!
# 奇门七十二元局表模块

《奇门枢要》动静篇、旺衰篇所本：二十四节气，每节上中下三元，各领一局，共七十二局。

钉死命题：
1. 每节气三元局数两两不同——一节之内不重局。
2. 每节气三元局数模 3 同余——三元只在同一条余数链上取值。
3. 结构定理：阳遁十二节气，中元 = 上元 + 6（九宫回卷）、下元 = 上元 + 3；
   阴遁十二节气，中元 = 上元 + 3、下元 = 上元 + 6。阴阳遁回卷方向相反。
4. 均匀性：七十二局中，九局各出现八次；三条余数链 {1,4,7}/{2,5,8}/{3,6,9}
   各领八个节气。

纯 core Lean 4.36，零 sorry。依赖 QiMenXing 模块。
-/

/-- 二十四节气三元局数表：(上元，中元，下元)。
    前十二节气阳遁（冬至起），后十二节气阴遁（夏至起）。 -/
def juTable : List (Nat × Nat × Nat) :=
  [(1,7,4),(2,8,5),(3,9,6),(8,5,2),(9,6,3),(1,7,4),(3,9,6),(4,1,7),(5,2,8),(4,1,7),(5,2,8),(6,3,9),
   (9,3,6),(8,2,5),(7,1,4),(2,5,8),(1,4,7),(9,3,6),(7,1,4),(6,9,3),(5,8,2),(6,9,3),(5,8,2),(4,7,1)]

/-- 九宫回卷：1..9 循环。 -/
def wrap9 (n : Nat) : Nat := ((n - 1) % 9) + 1

/-- 一节之内不重局：每节气三元局数两两不同。 -/
theorem ju_distinct :
    (juTable.all fun t => t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2) = true := by
  decide

/-- 三元同链：每节气三元局数模 3 同余。 -/
theorem ju_mod3_congr :
    (juTable.all fun t => t.1 % 3 == t.2.1 % 3 && t.1 % 3 == t.2.2 % 3) = true := by
  decide

/-- 阳遁结构：中元 = 上元 + 6 回卷，下元 = 上元 + 3 回卷。 -/
theorem yang_structure :
    ((juTable.take 12).all fun t =>
      t.2.1 == wrap9 (t.1 + 6) && t.2.2 == wrap9 (t.1 + 3)) = true := by
  decide

/-- 阴遁结构：中元 = 上元 + 3 回卷，下元 = 上元 + 6 回卷。 -/
theorem yin_structure :
    ((juTable.drop 12).all fun t =>
      t.2.1 == wrap9 (t.1 + 3) && t.2.2 == wrap9 (t.1 + 6)) = true := by
  decide

/-- 七十二局摊平。 -/
def juFlat : List Nat := juTable.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- 均匀性：九局在七十二局中各出现八次。 -/
theorem ju_uniform :
    ((List.range 9).all fun i =>
      ((juFlat.filter fun x => x == i + 1)).length == 8) = true := by
  decide

/-- 三条余数链各领八节气。 -/
theorem ju_chain_eight :
    ((juTable.filter fun t => t.1 % 3 == 1).length == 8) &&
    ((juTable.filter fun t => t.1 % 3 == 2).length == 8) &&
    ((juTable.filter fun t => t.1 % 3 == 0).length == 8) = true := by
  decide
