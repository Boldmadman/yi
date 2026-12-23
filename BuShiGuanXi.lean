/-
  BuShiGuanXi.lean · 《卜筮正宗》地支关系：三合 · 六冲 · 六合 · 六破 · 六害 · 三刑
  底本：启蒙节要「三合会局歌」「三刑六害歌」；通玄赋「六冲主冲并，刑克俱主伤」

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死（地支码 0 子 1 丑 … 11 亥）：
  ① 三合：申子辰会水局、巳酉丑会金局、寅午戌会火局、亥卯未会木局——
     四局即按支码 mod 4 分的四个三元组，恰覆十二支；
  ② 六冲：支 +6，无不动点之对合（子午、丑未、寅申、卯酉、辰戌、巳亥）；
  ③ 六合：支 z ↦ 1 − z，无不动点之对合（子丑、寅亥、卯戌、辰酉、巳申、午未）；
  ④ 六破：子酉、卯午、辰丑、戌未、巳申、寅亥；
  ⑤ 六害：支 z ↦ 7 − z，无不动点之对合（子未、丑午、寅巳、卯辰、申亥、酉戌）；
  ⑥ 三刑：寅→巳→申→寅，丑→戌→未→丑，子↔卯，辰午酉亥自刑。
-/

namespace BuShiGuanXi

/-! ### 六冲 · 六合 · 六害（皆对合） -/

/-- 六冲：支 +6。 -/
def chong (x : Nat) : Nat := (x + 6) % 12

/-- 六合：z ↦ 1 − z（mod 12）。 -/
def he (x : Nat) : Nat := (1 + 12 - x) % 12

/-- 六害（穿）：z ↦ 7 − z（mod 12）。 -/
def hai (x : Nat) : Nat := (7 + 12 - x) % 12

/-- 六冲无不动点之对合。 -/
theorem chong_invol :
    (List.range 12).all (fun x => chong (chong x) == x && chong x != x) = true := by decide

/-- 六冲六对：子午 丑未 寅申 卯酉 辰戌 巳亥。 -/
theorem chong_pairs :
    [chong 0, chong 1, chong 2, chong 3, chong 4, chong 5]
      = [6, 7, 8, 9, 10, 11] := by decide

/-- 六合无不动点之对合。 -/
theorem he_invol :
    (List.range 12).all (fun x => he (he x) == x && he x != x) = true := by decide

/-- 六合六对：子丑 寅亥 卯戌 辰酉 巳申 午未。 -/
theorem he_pairs :
    [he 0, he 2, he 3, he 4, he 5, he 6] = [1, 11, 10, 9, 8, 7] := by decide

/-- 六害无不动点之对合。 -/
theorem hai_invol :
    (List.range 12).all (fun x => hai (hai x) == x && hai x != x) = true := by decide

/-- 六害六对：子未 丑午 寅巳 卯辰 申亥 酉戌。 -/
theorem hai_pairs :
    [hai 0, hai 1, hai 2, hai 3, hai 8, hai 9] = [7, 6, 5, 4, 11, 10] := by decide

/-! ### 六破 -/

/-- 六破：子酉、卯午、辰丑、戌未、巳申、寅亥（书无一律，按对列表）。 -/
def po : Nat → Nat
  | 0 => 9 | 9 => 0
  | 3 => 6 | 6 => 3
  | 4 => 1 | 1 => 4
  | 10 => 7 | 7 => 10
  | 5 => 8 | 8 => 5
  | 2 => 11 | 11 => 2
  | _ => 99

/-- 六破无不动点之对合，六对覆盖十二支。 -/
theorem po_invol :
    (List.range 12).all (fun x => po (po x) == x && po x != x) = true := by decide

/-- 六破与六合重合者：寅亥、巳申二对（四支），余十支各不相涉。 -/
theorem po_he_share :
    (List.range 12).filter (fun x => po x == he x) = [2, 5, 8, 11] := by decide

/-- 六破与六害无一重合。 -/
theorem po_hai_disjoint :
    (List.range 12).filter (fun x => po x == hai x) = [] := by decide

/-! ### 三合 -/

/-- 三合四局：申子辰水(2)、巳酉丑金(0)、寅午戌火(3)、亥卯未木(1)。 -/
def sanHeJu : List (List Nat × Nat) :=
  [([8, 0, 4], 2), ([5, 9, 1], 0), ([2, 6, 10], 3), ([11, 3, 7], 1)]

/-- 三合四局恰覆十二支，每支只在一局。 -/
theorem sanHe_partition :
    (List.range 12).all (fun b =>
      sanHeJu.countP (fun g => g.1.contains b) == 1) = true := by decide

/-- 三合局即按支码 mod 4 分的四个三元组（同局三支同余）。 -/
theorem sanHe_mod4 :
    sanHeJu.all (fun g => g.1.all (fun b => b % 4 == (g.1.getD 0 0) % 4)) = true := by decide

/-- 三合局三支成等差：次支去首支 4，三支去首支 8（隔三位）。 -/
theorem sanHe_step4 :
    sanHeJu.all (fun g =>
      g.1.length == 3 &&
      (g.1.getD 1 0 + 12 - g.1.getD 0 0) % 12 == 4 &&
      (g.1.getD 2 0 + 12 - g.1.getD 0 0) % 12 == 8) = true := by decide

/-- 三合局五行以局中仲支（帝旺）为定：水局子、金局酉、火局午、木局卯。 -/
def branchWuXing : Nat → Nat
  | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 1 | 4 => 4 | 5 => 3
  | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 0 | 10 => 4 | 11 => 2 | _ => 9

theorem sanHe_wuxing :
    sanHeJu.all (fun g => branchWuXing (g.1.getD 1 0) == g.2) = true := by decide

/-! ### 三刑 -/

/-- 三刑：寅→巳→申→寅；丑→戌→未→丑；子↔卯；辰午酉亥自刑。 -/
def xing : Nat → Nat
  | 2 => 5 | 5 => 8 | 8 => 2          -- 寅刑巳 巳刑申 申刑寅
  | 1 => 10 | 10 => 7 | 7 => 1        -- 丑刑戌 戌刑未 未刑丑
  | 0 => 3 | 3 => 0                   -- 子刑卯 卯刑子
  | 4 => 4 | 6 => 6 | 9 => 9 | 11 => 11  -- 辰午酉亥自刑
  | _ => 99

/-- 三刑每支恰有一刑去处（十二支全在定义域内）。 -/
theorem xing_total :
    (List.range 12).all (fun x => xing x < 12) = true := by decide

/-- 三刑为十二支上的置换：每一支恰被刑一次。 -/
theorem xing_perm :
    (List.range 12).all (fun x => (List.range 12).countP (fun y => xing y == x) == 1) = true := by decide

/-- 自刑四支：辰午酉亥（4, 6, 9, 11）。 -/
theorem xing_self :
    (List.range 12).filter (fun x => xing x == x) = [4, 6, 9, 11] := by decide

/-- 三刑循环分解：寅巳申三环、丑戌未三环、子卯二环、自刑四点。 -/
theorem xing_cycles :
    xing 2 = 5 && xing 5 = 8 && xing 8 = 2 &&
    xing 1 = 10 && xing 10 = 7 && xing 7 = 1 &&
    xing 0 = 3 && xing 3 = 0 := by decide

end BuShiGuanXi
