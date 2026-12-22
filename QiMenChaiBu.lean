import QiMenFu

/-!
# 奇门拆补定局模块

《奇门枢要》拆补篇：「拆补应然是真诠。」俗以超神、接气、闰局、正授认作
金科玉律，实良为可哂——气本无定数而局自不悖理，理者即数，数者即理。

拆补之法：节气十五日，拆为三元，每元五日，交节即起上元，不问符头，不置闰局。

钉死命题：
1. 十五日三元各五日，无余日、无闰局。
2. 一节之内，十五日之局恰为三元局数各五日——三元局数两两不同、模 3 同余
   在日序上重现。
3. 符头之数：甲己之日每隔五日一现，任意连续五日恰含一甲己——
   五日元界与五日符头同构，此拆补所以可行。
4. 全年二十四节气三百六十日，九局各恰好四十日，无一偏枯。

纯 core Lean 4.36，零 sorry。依赖 QiMenFu 模块。
-/

set_option maxRecDepth 100000

/-- 拆补元序：节气内第 d 日（0..14）所属元。 -/
def chaiYuan (d : Nat) : Nat := d / 5

/-- 拆补定局：节气 t（0..23）内第 d 日之局。 -/
def chaiBuJu (t d : Nat) : Nat :=
  let triple := juTable.getD t (1, 1, 1)
  if d % 15 < 5 then triple.1 else if d % 15 < 10 then triple.2.1 else triple.2.2

/-- 十五日三元各五日，无余日、无闰局。 -/
theorem chai_no_run :
    ((List.range 15).all (fun d => decide (chaiYuan d < 3))) ∧
    (((List.range 15).filter (fun d => chaiYuan d == 0)).length == 5) ∧
    (((List.range 15).filter (fun d => chaiYuan d == 1)).length == 5) ∧
    (((List.range 15).filter (fun d => chaiYuan d == 2)).length == 5) := by
  decide

/-- 一节之内，十五日之局恰为三元局数各五日。 -/
theorem chaiBu_ju_five :
    (List.range 24).all (fun t =>
      (List.range 3).all (fun y =>
        decide (((List.range 15).filter (fun d =>
          chaiBuJu t d == chaiBuJu t (5 * y))).length == 5))) = true := by
  decide

/-- 一节之内只有三元局数，且皆与上元同链（模 3 同余）。 -/
theorem chaiBu_three_ju :
    (List.range 24).all (fun t =>
      decide ((((List.range 15).map (fun d => chaiBuJu t d)).eraseDups.length == 3) ∧
        ((List.range 15).all (fun d => chaiBuJu t d % 3 == chaiBuJu t 0 % 3)))) = true := by
  decide

/-- 符头之数：甲己之日每隔五日一现。 -/
theorem jia_ji_five :
    (List.range 60).all (fun g =>
      decide ((g % 5 == 0) == (g % 10 == 0 || g % 10 == 5))) = true := by
  decide

/-- 任意连续五日恰含一甲己。 -/
theorem fu_tou_one :
    (List.range 60).all (fun d =>
      decide (((List.range 5).filter (fun i =>
        let g := (d + i) % 10
        g == 0 || g == 5)).length == 1)) = true := by
  decide

/-- 拆补全年：第 D 日（0..359）之局。 -/
def chaiBuYear (D : Nat) : Nat := chaiBuJu (D / 15) (D % 15)

/-- 全年三百六十日，九局各恰好四十日。 -/
theorem chaiBu_year_uniform :
    (List.range 9).all (fun i =>
      decide (((List.range 360).filter (fun D => chaiBuYear D == i + 1)).length == 40)) = true := by
  decide
