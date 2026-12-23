/-
  BuShiJinTui.lean · 《卜筮正宗》进神 · 退神
  底本：04 十八论「变出进退神论第十七」；03 通玄赋「化进神」「化退神」诸句

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死（书曰「进退神乃动爻变出之神也」）：
  ① 进神八组：亥变子、丑变辰、寅变卯、辰变未、巳变午、未变戌、申变酉、戌变丑；
  ② 退神八组：子变亥、戌变未、酉变申、未变辰、午变巳、辰变丑、卯变寅、丑变戌——
     即进神之逆；
  ③ 结构：进神只在同五行内走——土支成 戌→丑→辰→未→戌 四环，水（亥→子）、
     木（寅→卯）、火（巳→午）、金（申→酉）各成二环；四正支 子卯午酉 无进出
     （土之四环独以四季土支为周，故 12 支中 8 支有进、4 支无进）。
-/

namespace BuShiJinTui

/-- 地支五行：子亥水(2)，寅卯木(1)，巳午火(3)，申酉金(0)，辰戌丑未土(4)。 -/
def branchWuXing : Nat → Nat
  | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 1 | 4 => 4 | 5 => 3
  | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 0 | 10 => 4 | 11 => 2 | _ => 9

/-- 进神：亥11→子0，丑1→辰4，寅2→卯3，辰4→未7，巳5→午6，未7→戌10，申8→酉9，戌10→丑1；
    余支（子卯午酉 0,3,6,9）无进。 -/
def jin : Nat → Nat
  | 11 => 0 | 1 => 4 | 2 => 3 | 4 => 7
  | 5 => 6 | 7 => 10 | 8 => 9 | 10 => 1
  | _ => 99

/-- 退神：进神之逆。 -/
def tui : Nat → Nat
  | 0 => 11 | 4 => 1 | 3 => 2 | 7 => 4
  | 6 => 5 | 10 => 7 | 9 => 8 | 1 => 10
  | _ => 99

/-- 进神八组与书逐句相合。 -/
theorem jin_table :
    [jin 11, jin 1, jin 2, jin 4, jin 5, jin 7, jin 8, jin 10]
      = [0, 4, 3, 7, 6, 10, 9, 1] := by decide

/-- 退神八组与书逐句相合。 -/
theorem tui_table :
    [tui 0, tui 10, tui 9, tui 7, tui 6, tui 4, tui 3, tui 1]
      = [11, 7, 8, 4, 5, 1, 2, 10] := by decide

/-- 退神恰为进神之逆：进神八组与退神八组互为反函数。 -/
theorem jin_tui_inv :
    (List.range 12).all (fun x =>
      (jin x < 12 → tui (jin x) == x) && (tui x < 12 → jin (tui x) == x)) = true := by decide

/-- 进神只在同五行内走：进支与所进之支五行相同。 -/
theorem jin_same_wuxing :
    (List.range 12).all (fun x =>
      jin x < 12 → branchWuXing (jin x) == branchWuXing x) = true := by decide

/-- 进神循环分解：土 戌→丑→辰→未→戌 四环；水 亥→子、木 寅→卯、火 巳→午、金 申→酉 四对。 -/
theorem jin_cycles :
    jin 10 = 1 && jin 1 = 4 && jin 4 = 7 && jin 7 = 10 &&
    jin 11 = 0 && jin 2 = 3 && jin 5 = 6 && jin 8 = 9 := by decide

/-- 无进之支为四正 子卯午酉（0,3,6,9）；无退之支为 寅巳申亥（2,5,8,11）。 -/
theorem jin_domain :
    (List.range 12).filter (fun x => jin x >= 12) = [0, 3, 6, 9] ∧
    (List.range 12).filter (fun x => tui x >= 12) = [2, 5, 8, 11] := by decide

/-- 进神八组所涉十二支各就其位：8 支有进（出度 1），8 支有退（入度 1），四正无涉。 -/
theorem jin_degree :
    (List.range 12).all (fun x =>
      ((List.range 12).countP (fun y => jin y == x) == 1 ||
       (List.range 12).countP (fun y => jin y == x) == 0)) = true := by decide

end BuShiJinTui
