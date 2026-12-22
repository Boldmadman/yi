import GuoGua

/-!
# 互体模块：二三四互，三四五互

互卦：以本卦第二三四爻为下卦、第三四五爻为上卦，合成新六爻卦。
下起六位编码中，新卦六位为 (b1, b2, b3, b2, b3, b4)——
初爻与上爻在互卦中消失。

钉死命题：
1. 互卦不出六十四卦。
2. 互体止十六：六十四卦的互卦恰为十六个不同卦，清单为
   [0, 1, 10, 11, 20, 21, 30, 31, 32, 33, 42, 43, 52, 53, 62, 63]。
3. 自互唯乾坤：互卦等于本卦的，只有 0（坤）与 63（乾）。
4. 再互归四：互卦之互卦必为 0（坤）、21（既济）、42（未济）、63（乾）之一。
5. 互体四卦上互为对合：21 与 42 互换，0 与 63 自守，故四互即归再互。
6. 互与综、错皆交换。

纯 core Lean 4.36，零 sorry。依赖 KingWen、GuoGua 模块。
-/

/-- 互卦：新六位 = (b1, b2, b3, b2, b3, b4)。 -/
def huti (n : Nat) : Nat :=
  (n / 2 % 2) * 1 + (n / 4 % 2) * 2 + (n / 8 % 2) * 4 +
  (n / 4 % 2) * 8 + (n / 8 % 2) * 16 + (n / 16 % 2) * 32

/-- 互卦不出六十四卦。 -/
theorem huti_closed (n : Nat) (_h : n < 64) : huti n < 64 := by
  show (n / 2 % 2) * 1 + (n / 4 % 2) * 2 + (n / 8 % 2) * 4 +
    (n / 4 % 2) * 8 + (n / 8 % 2) * 16 + (n / 16 % 2) * 32 < 64
  omega

/-- 十六互卦清单。 -/
def huti16 : List Nat :=
  [0, 1, 10, 11, 20, 21, 30, 31, 32, 33, 42, 43, 52, 53, 62, 63]

/-- 互体止十六：互卦尽在清单中，清单也个个是互卦。 -/
theorem huti_image :
    (List.range 64).all (fun n => huti n ∈ huti16) = true ∧
    (huti16.all fun v => v ∈ (List.range 64).map huti) = true := by
  decide

/-- 互体止十六：不同互卦恰有十六个。 -/
theorem huti_image_count :
    ((List.range 64).map huti).eraseDups.length = 16 := by
  decide

/-- 自互唯乾坤。 -/
theorem huti_fixed :
    (List.range 64).filter (fun n => huti n == n) = [0, 63] := by
  decide

/-- 再互归四：互卦之互卦必为乾坤既济未济之一。 -/
theorem huti2_four :
    (List.range 64).all (fun n =>
      decide (huti (huti n) = 0 ∨ huti (huti n) = 21 ∨
        huti (huti n) = 42 ∨ huti (huti n) = 63)) = true := by
  decide

/-- 四互即归再互：互体四卦上互为对合。 -/
theorem huti4_stable :
    (List.range 64).all (fun n =>
      decide (huti (huti (huti (huti n))) = huti (huti n))) = true := by
  decide

/-- 互与综交换。 -/
theorem huti_rev_comm :
    (List.range 64).all (fun n => decide (rev6 (huti n) = huti (rev6 n))) = true := by
  decide

/-- 互与错交换。 -/
theorem huti_flip_comm :
    (List.range 64).all (fun n => decide (flip6 (huti n) = huti (flip6 n))) = true := by
  decide
