/-
  YiMaoGanHua.lean · 《易冒》干化章第二十
  底本：清·程良玉《易冒》卷二
    「圣人纳甲，支干同纳，干以干取，支以支求，卦无用爻，而遇动象上之天干，
      与日月之天干，亦合化而为用，但化用而逢日月动变生扶则有，克破则无。」
    「五遁甲子，甲己化戊而成土也，乙庚化庚而成金也，丙辛化壬而成水也，
      丁壬化甲而成木也，戊癸化丙而成火也，龙阳物，五化皆阳也。」
    「逢辰则化，如甲己遁丙寅，戊辰乃龙，因化土也，乙庚遁戊寅，庚辰乃龙，后仿此。」
    「特，独发也，独发与日干化合为要，然必因飞伏无用爻，而后求此法也。」

  钉死：
  ① 五化：甲己土、乙庚金、丙辛水、丁壬木、戊癸火，各按干位 mod 5 取；
  ② 五虎遁：甲己起丙寅、乙庚起戊寅、丙辛起庚寅、丁壬起壬寅、戊癸起甲寅；
     遁至辰位之干恰为所化之干（十干全验），故曰「逢辰则化」；
  ③ 五化之干皆阳（戊庚壬甲丙），故曰「五化皆阳」；
  ④ 化用三条件：飞伏无用爻、独发（或两动偶用）、日干与动干相合；
     化用逢生扶则有、克破则无。书例：丙辛化水，观之萃。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoGanHua

/-! 编码：天干 0 甲 … 9 癸；五行 0 金 1 木 2 水 3 火 4 土。 -/

/-- 天干五行：甲乙木、丙丁火、戊己土、庚辛金、壬癸水。 -/
def stemElem : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 4 | 5 => 4 | 6 => 0 | 7 => 0 | 8 => 2 | 9 => 2
  | _ => 99

/-- 五化之五行：甲己土、乙庚金、丙辛水、丁壬木、戊癸火（按干位 mod 5 取）。 -/
def huaElem (s : Nat) : Nat := [4, 0, 2, 1, 3].getD (s % 5) 99

/-- 五化之干（所化之阳干）：甲己→戊、乙庚→庚、丙辛→壬、丁壬→甲、戊癸→丙。 -/
def huaStem (s : Nat) : Nat := [4, 6, 8, 0, 2].getD (s % 5) 99

/-- 五化：十干两两成对，恰五对（s 与 s+5 同化）。 -/
theorem hua_pairs :
    (List.range 10).all (fun s => huaElem s == huaElem ((s + 5) % 10)) = true := by decide

/-- 五化五行恰为五行之全（金木水火土各一）。 -/
theorem hua_five_elems :
    ([0, 1, 2, 3, 4].map (fun g => huaElem g)).eraseDups.length == 5 &&
    ([0, 1, 2, 3, 4].map (fun g => huaElem g)) == [4, 0, 2, 1, 3] := by decide

/-- 化干之五行即所化之五行。 -/
theorem huaStem_elem :
    (List.range 10).all (fun s => stemElem (huaStem s) == huaElem s) = true := by decide

/-- 五化皆阳：化干（戊庚壬甲丙）皆偶数位之阳干。 -/
theorem hua_all_yang : (List.range 10).all (fun s => huaStem s % 2 == 0) = true := by decide

/-- 五虎遁：年干起寅月之干（甲己丙寅、乙庚戊寅、丙辛庚寅、丁壬壬寅、戊癸甲寅）。 -/
def yinStem (y : Nat) : Nat := (2 + 2 * (y % 5)) % 10

/-- 五虎遁表：丙(2)、戊(4)、庚(6)、壬(8)、甲(0)，循环两轮。 -/
theorem yinStem_table :
    (List.range 10).map yinStem == [2, 4, 6, 8, 0, 2, 4, 6, 8, 0] := by decide

/-- 遁至辰位（寅起第二位）之干＝起寅干 +2。 -/
def chenStem (y : Nat) : Nat := (yinStem y + 2) % 10

/-- 逢辰则化：辰位之干恰为所化之干，十干全验。 -/
theorem chen_is_hua :
    (List.range 10).all (fun y => chenStem y == huaStem y) = true := by decide

/-- 书例：甲己遁丙寅，戊辰乃龙，因化土——辰位戊土。 -/
theorem jia_ji_tu :
    yinStem 0 == 2 && chenStem 0 == 4 && stemElem (chenStem 0) == 4 && huaElem 0 == 4 := by
  decide

/-- 书例：乙庚遁戊寅，庚辰乃龙，化金。 -/
theorem yi_geng_jin :
    yinStem 1 == 4 && chenStem 1 == 6 && stemElem (chenStem 1) == 0 := by decide

/-- 五组全验（甲己/乙庚/丙辛/丁壬/戊癸）。 -/
theorem wu_zu_ok :
    (huaElem 0 == 4 && stemElem (chenStem 0) == 4) &&
    (huaElem 1 == 0 && stemElem (chenStem 1) == 0) &&
    (huaElem 2 == 2 && stemElem (chenStem 2) == 2) &&
    (huaElem 3 == 1 && stemElem (chenStem 3) == 1) &&
    (huaElem 4 == 3 && stemElem (chenStem 4) == 3) = true := by decide

/-! ### 化用 -/

/-- 化用三条件：飞伏无用爻（方求此法）、独发（或两动偶用）、日干与动干相合。 -/
structure HuaYong where
  feiFuNoYong : Bool   -- 飞伏皆无用爻
  duFa : Bool          -- 独发为要
  riGanHe : Bool       -- 日干与动象天干相合（同化）
  shengFu : Bool       -- 逢日月动变生扶则有
  deriving DecidableEq, BEq, Repr

/-- 化用成立：三条件俱备且逢生扶（克破则无）。 -/
def huaYongOk (h : HuaYong) : Bool :=
  h.feiFuNoYong && h.duFa && h.riGanHe && h.shengFu

/-- 缺一则不成化用。 -/
theorem huaYong_need_all :
    huaYongOk ⟨true, true, true, true⟩ == true &&
    huaYongOk ⟨false, true, true, true⟩ == false &&
    huaYongOk ⟨true, false, true, true⟩ == false &&
    huaYongOk ⟨true, true, false, true⟩ == false &&
    huaYongOk ⟨true, true, true, false⟩ == false := by decide

/-- 书例：辛卯年丙申月丙子日，占子存亡，得观之萃；丙辛化水。 -/
theorem example_guan_cui :
    huaElem 2 == huaElem 7 && huaElem 2 == 2 := by decide

/-- 书例：观（风地观 48）之萃（泽地萃 24），动在二爻（48 XOR 24 = 40，即三、五爻动）。 -/
theorem example_bits : (48 ^^^ 24) == 40 := by decide

/-- 同化之干相距五位（甲己、乙庚、丙辛、丁壬、戊癸）。 -/
theorem hua_partner :
    (List.range 5).all (fun g => huaElem g == huaElem (g + 5)) = true := by decide

end YiMaoGanHua
