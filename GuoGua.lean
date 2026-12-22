import KingWen

/-!
# 错卦模块：六爻全反

错卦（旁通）：六爻尽变，阳变阴、阴变阳。
下起六位编码中，即 63 − n。

钉死命题：
1. 错是自反：错两次回到原卦（对合）。
2. 无自错之卦：一爻不能既阳又阴，六十四卦无一等于自己的错卦。
3. 错与综交换：{恒等, 综, 错, 综错} 构成 Klein 四元群，作用于六十四卦。
4. 八个自综之卦在错下两两配对，恰四对：乾坤、颐大过、坎离、中孚小过。
5. 「综即错」之卦亦恰有八个（下三爻与上三爻互为阴阳），与自综一族不相交；
   其余四十八卦的群轨道恰为四元，四者两两不同。
6. 文王卦序在错下封闭：每卦的错卦仍在序中。

纯 core Lean 4.36，零 sorry。依赖 KingWen 模块。
-/

/-- 错卦：六爻全反。 -/
def flip6 (n : Nat) : Nat := 63 - n

/-- 错是自反。 -/
theorem flip6_invol (n : Nat) (h : n < 64) : flip6 (flip6 n) = n := by
  show 63 - (63 - n) = n
  omega

/-- 错不出六十四卦之外。 -/
theorem flip6_closed (n : Nat) (h : n < 64) : flip6 n < 64 := by
  show 63 - n < 64
  omega

/-- 无自错之卦。 -/
theorem no_self_flip (n : Nat) (h : n < 64) : flip6 n ≠ n := by
  intro he
  have he' : 63 - n = n := he
  omega

/-- 错与综交换：二重对合相乘交换，生成 Klein 四元群。 -/
theorem rev_flip_comm :
    (List.range 64).all (fun n => decide (rev6 (flip6 n) = flip6 (rev6 n))) = true := by
  decide

/-- 八个自综之卦在错下配成四对：乾坤、颐大过、坎离、中孚小过。 -/
theorem self_rev_guo_pairs :
    flip6 63 = 0 ∧ flip6 0 = 63 ∧ flip6 18 = 45 ∧ flip6 45 = 18 ∧
    flip6 33 = 30 ∧ flip6 30 = 33 ∧ flip6 51 = 12 ∧ flip6 12 = 51 := by
  decide

/-- 「综即错」之卦恰有八个：下三爻与上三爻互为阴阳。 -/
theorem rev_eq_flip_count :
    ((List.range 64).filter (fun n => rev6 n == flip6 n)).length = 8 := by
  decide

/-- 自综一族与「综即错」一族不相交。 -/
theorem families_disjoint :
    ((List.range 64).filter (fun n => (rev6 n == n) && (rev6 n == flip6 n))).length = 0 := by
  decide

/-- 轨道结构：非退化卦的群轨道恰为四元
    {本卦, 综, 错, 综错}，四者两两不同。 -/
theorem orbit_four :
    (List.range 64).all (fun n =>
      decide (rev6 n = n ∨ rev6 n = flip6 n ∨
        (n ≠ rev6 n ∧ n ≠ flip6 n ∧ n ≠ rev6 (flip6 n) ∧
         rev6 n ≠ flip6 n ∧ rev6 n ≠ rev6 (flip6 n) ∧
         flip6 n ≠ rev6 (flip6 n)))) = true := by
  decide

/-- 文王卦序在错下封闭：每卦的错卦仍在序中。 -/
theorem kingWen_guo_closed :
    (kingWen.all fun x => decide (flip6 x ∈ kingWen)) = true := by
  decide
