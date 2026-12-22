/- The received order of the Zhouyi (King Wen sequence).
   A hexagram is six bits, bottom line first: yang = 1, yin = 0.
   Its inverse (综) is the same six lines read upside down.

   Claim of the received text's structure: exactly eight hexagrams are
   their own inverse - 乾坤 坎离 颐 大过 中孚 小过 - and every other
   hexagram's inverse is again in the sequence. Here it is, checked. -/

/-- Six-bit reversal: the 综 of a hexagram. -/
def rev6 (n : Nat) : Nat :=
  ((n / 32) % 2) *  1 + ((n / 16) % 2) *  2 + ((n / 8) % 2) *  4 +
  ((n / 4)  % 2) *  8 + ((n / 2)  % 2) * 16 + ( n      % 2) * 32

/-- The King Wen sequence, hexagrams 1-64, encoded bottom-line-first. -/
def kingWen : List Nat :=
  [63, 0, 17, 34, 23, 58, 2, 16, 55, 59, 7, 56,
   61, 47, 4, 8, 25, 38, 3, 48, 41, 37, 32, 1, 57, 39, 33, 30, 18, 45,
   28, 14, 60, 15, 40, 5, 53, 43, 20, 10, 35, 49, 31, 62, 24, 6, 26, 22,
   29, 46, 9, 36, 52, 11, 13, 44, 54, 27, 50, 19, 51, 12, 21, 42]

/-- The received order lists all sixty-four, without repetition. -/
theorem kingWen_full : kingWen.length = 64 := by decide

/-- No hexagram appears twice. -/
def noDup' : List Nat → Bool
  | [] => true
  | a :: as => !(as.contains a) && noDup' as

theorem kingWen_nodup : noDup' kingWen = true := by decide

/-- Inversion is an involution on the sixty-four. -/
theorem rev6_invol :
    (List.range 64).all (fun n => decide (rev6 (rev6 n) = n)) = true := by decide

/-- The self-inverse eight, in received order:
    乾(63) 坤(0) 颐(33) 大过(30) 坎(18) 离(45) 中孚(51) 小过(12). -/
theorem self_reversed :
    kingWen.filter (fun x => rev6 x == x) = [63, 0, 33, 30, 18, 45, 51, 12] := by decide

/-- Every hexagram's inverse is again in the received order:
    the other fifty-six pair up, none is left out. -/
theorem paired :
    (kingWen.all fun x => decide (rev6 x ∈ kingWen)) = true := by decide
