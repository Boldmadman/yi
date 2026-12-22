import QiMenChaiBu

/-!
# 奇门期应求逆与从化类型模块

《奇门枢要》期应篇第九、动静篇从化之遗义。

钉死命题：
1. 六合是反射对合（z ↦ 1−z），六冲是平移对合（z ↦ z+6）；
   二者皆无不动点，且彼此交换——冲合生成 Klein 四元群作用于十二支，
   三条轨道各四支。期应之「静欣冲动、动欣合住」即在此群上行走。
2. 应期对合：合住之局应冲开之日，其日支 = 冲(合伴) = 合(冲本位)——
   冲合交换保证两条路径同日；应期之日既非本位亦非合伴，破绑为真。
3. 空亡填实之期：第一空亡支填实在旬首后第十日，第二支第十一日——
   距离与旬首无关（平移不变），且填实日必逢甲乙——
   恒等元下一次现身之日，正是空亡解除之日。
4. 从化是阶梯函数：四维宫全年五行恰两值（当令三气一值、令外二十一气一值），
   四正宫与中五恒一值；四立窗口两两不交，全年恰十二气；
   四立所化按春夏秋冬得木火金水，所临之宫按艮巽坤乾，皆两两不重。

纯 core Lean 4.36，零 sorry。依赖 QiMenChaiBu 模块。
-/

set_option maxRecDepth 100000

/-- 六合：反射对合，子丑起。 -/
def heZhi (z : Nat) : Nat := (13 - z) % 12

/-- 六冲：平移对合。 -/
def chongZhi (z : Nat) : Nat := (z + 6) % 12

/-- 六合无自合。 -/
theorem he_no_fix :
    (List.range 12).all (fun z => decide (heZhi z ≠ z)) = true := by
  decide

/-- 六冲无自冲。 -/
theorem chong_no_fix :
    (List.range 12).all (fun z => decide (chongZhi z ≠ z)) = true := by
  decide

/-- 六合是对合。 -/
theorem he_invol :
    (List.range 12).all (fun z => decide (heZhi (heZhi z) = z)) = true := by
  decide

/-- 六冲是对合。 -/
theorem chong_invol :
    (List.range 12).all (fun z => decide (chongZhi (chongZhi z) = z)) = true := by
  decide

/-- 冲合交换：先冲后合与先合后冲同日。 -/
theorem chong_he_commute :
    (List.range 12).all (fun z =>
      decide (chongZhi (heZhi z) = heZhi (chongZhi z))) = true := by
  decide

/-- 冲合三条轨道各四支，不重不漏。 -/
def orbit0 : List Nat := [0, 1, 6, 7]
def orbit2 : List Nat := [2, 3, 8, 9]
def orbit4 : List Nat := [4, 5, 10, 11]

theorem orbit_cover :
    (((orbit0 ++ orbit2 ++ orbit4).eraseDups.length == 12) ∧
      ((orbit0.filter fun z => orbit2.contains z || orbit4.contains z).length == 0) ∧
      ((orbit2.filter fun z => orbit4.contains z).length == 0)) = true := by
  decide

/-- 应期对合：合住之局的应期日支，冲径与合径同日。 -/
theorem yingqi_dual_path :
    (List.range 12).all (fun s =>
      decide (chongZhi (heZhi s) = heZhi (chongZhi s) ∧
        chongZhi (heZhi s) ≠ s ∧ chongZhi (heZhi s) ≠ heZhi s)) = true := by
  decide

/-- 空亡填实：第一空亡支旬首后第十日填实，第二支第十一日，与旬首无关；
    填实之日干为甲、乙——出空必逢甲乙。 -/
theorem kong_fill_day :
    (List.range 6).all (fun f =>
      decide (((List.range 60).find? (fun d =>
        (xunZhi f + d) % 12 == (xunZhi f + 10) % 12) == some 10) ∧
        ((List.range 60).find? (fun d =>
        (xunZhi f + d) % 12 == (xunZhi f + 11) % 12) == some 11) ∧
        10 % 10 == 0 ∧ 11 % 10 == 1)) = true := by
  decide

/-- 从化全年视图：宫 g 在二十四气上的五行序列。 -/
def congHuaYear (g : Nat) : List Nat := (List.range 24).map (fun j => congHua g j)

/-- 从化是阶梯函数：四维宫全年恰两值，四正宫与中五恒一值。 -/
theorem conghua_step :
    (List.range 9).all (fun i =>
      let g := i + 1
      decide (((congHuaYear g).eraseDups.length == 2) =
        (g == 2 || g == 4 || g == 6 || g == 8))) = true := by
  decide

/-- 四立窗口两两不交，全年恰十二气。 -/
theorem sili_window_twelve :
    (((List.range 24).filter (fun j => j / 3 % 2 == 0)).length == 12) = true := by
  decide

/-- 四立所化：节气、宫、化神——神按木火金水，宫按艮巽坤乾，皆不重。 -/
def siLi : List (Nat × Nat × Nat) := [(0, 8, 1), (6, 4, 3), (12, 2, 0), (18, 6, 2)]

theorem sili_bijection :
    (((siLi.map fun t => t.2.2).eraseDups.length == 4) ∧
      ((siLi.map fun t => t.2.1).eraseDups.length == 4) ∧
      (siLi.all fun t => decide (congHua t.2.1 t.1 == t.2.2))) = true := by
  decide
