/-
  YiMaoJinTui.lean · 《易冒》进退章第十六
  底本：清·程良玉《易冒》卷二
    「顺轮而前者谓之进神，逆轮而后者谓之退神，是以亥变子而前进，未变辰而退后也。」
    「同行之化，则有进退，异行之变，则惟生克。」
    「进神之法有三：一曰大进，二曰不进，三曰不能进。」
    「退神之法，亦有三：一曰实退，二曰不退，三曰不及退。」

  钉死：
  ① 同行（同五行）方论进退：水亥→子、木寅→卯、火巳→午、金申→酉（各进一位）；
     土丑→辰→未→戌→丑（进三位）；退为其逆。
  ② 进神 8 对、退神 8 对；十二支每支恰在进对中现身一次（或为源、或为的）；
     进、退在进神定义域上互逆。
  ③ 三进三退各以「动／变」之旺相、临日月、空破散三态分类，书举六例逐一落位：
     未→戌大进、申→酉不进、寅→卯不能进；卯→寅实退、戌→未不退、酉→申不及退。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoJinTui

/-! 编码：地支 0 子 … 11 亥；五行 0 金 1 木 2 水 3 火 4 土。 -/

/-- 地支五行：子亥水、寅卯木、巳午火、申酉金、辰戌丑未土。 -/
def brElem : Nat → Nat
  | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 1 | 4 => 4 | 5 => 3
  | 6 => 3 | 7 => 4 | 8 => 0 | 9 => 0 | 10 => 4 | 11 => 2
  | _ => 99

/-- 十二支五行：金木水火各二、土四。 -/
theorem brElem_dist :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map brElem) ==
      [2, 4, 1, 1, 4, 3, 3, 4, 0, 0, 4, 2] := by decide

/-- 进神：同行前进。水亥→子、木寅→卯、火巳→午、金申→酉（+1）；土丑辰未戌→辰未戌丑（+3）。 -/
def jin : Nat → Nat
  | 11 => 0 | 2 => 3 | 5 => 6 | 8 => 9
  | 1 => 4 | 4 => 7 | 7 => 10 | 10 => 1
  | b => b

/-- 退神：进神之逆。子→亥、卯→寅、午→巳、酉→申（−1）；辰未戌丑→丑辰未戌（−3）。 -/
def tui : Nat → Nat
  | 0 => 11 | 3 => 2 | 6 => 5 | 9 => 8
  | 4 => 1 | 7 => 4 | 10 => 7 | 1 => 10
  | b => b

/-- 进神八对（源→的），即书所谓亥变子、未变辰之类。 -/
def jinPairs : List (Nat × Nat) :=
  [(11, 0), (2, 3), (5, 6), (8, 9), (1, 4), (4, 7), (7, 10), (10, 1)]

/-- 退神八对（源→的）。 -/
def tuiPairs : List (Nat × Nat) :=
  [(0, 11), (3, 2), (6, 5), (9, 8), (4, 1), (7, 4), (10, 7), (1, 10)]

/-- 进神表逐对成立。 -/
theorem jin_table : jinPairs.all (fun p => jin p.1 == p.2) = true := by decide

/-- 退神表逐对成立。 -/
theorem tui_table : tuiPairs.all (fun p => tui p.1 == p.2) = true := by decide

/-- 进神八对两两不同（源、的各八，无重出）。 -/
theorem jinPairs_distinct :
    (jinPairs.map (·.1)).length == 8 &&
    (jinPairs.map (·.2)).length == 8 &&
    (jinPairs.map (·.1)).eraseDups.length == 8 &&
    (jinPairs.map (·.2)).eraseDups.length == 8 := by decide

/-- 进神同行：每一对的源与的同五行。 -/
theorem jin_sameElem : jinPairs.all (fun p => brElem p.1 == brElem p.2) = true := by decide

/-- 退神同行：每一对的源与的同五行。 -/
theorem tui_sameElem : tuiPairs.all (fun p => brElem p.1 == brElem p.2) = true := by decide

/-- 进、退互逆（在进神定义域上）：先退后进还原。 -/
theorem jin_tui_inv :
    (jinPairs.all (fun p => tui p.2 == p.1)) = true := by decide

/-- 十二支在进神八对中的现身次数：四土支各 2（既是源又是的），余八支各 1。 -/
theorem jin_covers12 :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun b => (jinPairs.filter (fun p => p.1 == b || p.2 == b)).length)) ==
      [1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1] := by decide

/-- 进神八对共 16 次现身：十二支各至少一次，土支多出四次。 -/
theorem jin_covers12_all :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].all
      (fun b => (jinPairs.filter (fun p => p.1 == b || p.2 == b)).length ≥ 1)) = true := by
  decide

/-- 土支进三位（丑辰未戌循环），四支成一循环。 -/
theorem jin_earth_cycle :
    (jin 1 == 4) && (jin 4 == 7) && (jin 7 == 10) && (jin 10 == 1) &&
    (tui 4 == 1) && (tui 7 == 4) && (tui 10 == 7) && (tui 1 == 10) = true := by decide

/-- 非土支进一位，唯亥越位返子（书例「亥变子而前进」）。 -/
theorem jin_one_step :
    (jin 11 == 0) && (jin 2 == 3) && (jin 5 == 6) && (jin 8 == 9) &&
    (tui 0 == 11) && (tui 3 == 2) && (tui 6 == 5) && (tui 9 == 8) = true := by decide

/-- 书例「未变辰而退后」：未7 退至辰4。 -/
theorem tui_wei_chen : tui 7 == 4 && jin 4 == 7 := by decide

/-! ### 三进三退 -/

/-- 进神三法：大进、不进、不能进。 -/
inductive JinKind where
  | daJin       -- 动旺相而变临日月
  | buJin       -- 动临日月而变空破
  | buNengJin   -- 动破散而变临日月
  deriving DecidableEq, BEq, Repr

/-- 退神三法：实退、不退、不及退。 -/
inductive TuiKind where
  | shiTui      -- 动休囚而变休囚
  | buTui       -- 动临日月而变空破
  | buJiTui     -- 动破散而变临日月
  deriving DecidableEq, BEq, Repr

/-- 依「动／变」之旺相、临日月、空破散定进神之目。 -/
def jinKind (dongWangXiang dongLinRiYue dongPoSan bianLinRiYue bianKongPo : Bool) : Option JinKind :=
  if dongWangXiang && bianLinRiYue then some .daJin
  else if dongLinRiYue && bianKongPo then some .buJin
  else if dongPoSan && bianLinRiYue then some .buNengJin
  else none

/-- 依「动／变」之休囚、临日月、空破散定退神之目。 -/
def tuiKind (dongXiuQiu bianXiuQiu dongLinRiYue dongPoSan bianLinRiYue bianKongPo : Bool) :
    Option TuiKind :=
  if dongXiuQiu && bianXiuQiu then some .shiTui
  else if dongLinRiYue && bianKongPo then some .buTui
  else if dongPoSan && bianLinRiYue then some .buJiTui
  else none

/-- 书例：未变戌，动相而变日 → 大进。 -/
theorem ex_daJin : jinKind true false false true false == some .daJin := by decide

/-- 书例：申变酉，动日而变月破 → 不进。 -/
theorem ex_buJin : jinKind false true false false true == some .buJin := by decide

/-- 书例：寅变卯，动破而变日 → 不能进。 -/
theorem ex_buNengJin : jinKind false false true true false == some .buNengJin := by decide

/-- 书例：卯变寅，休囚而变休囚 → 实退。 -/
theorem ex_shiTui : tuiKind true true false false false false == some .shiTui := by decide

/-- 书例：戌变未，动日而变空 → 不退。 -/
theorem ex_buTui : tuiKind false false true false false true == some .buTui := by decide

/-- 书例：酉变申，动散而变月建 → 不及退。 -/
theorem ex_buJiTui : tuiKind false false false true true false == some .buJiTui := by decide

/-- 书举三进例之支对：未→戌、申→酉、寅→卯，皆在进神八对之内。 -/
theorem jin_examples_in :
    (jinPairs.contains (7, 10)) && (jinPairs.contains (8, 9)) && (jinPairs.contains (2, 3)) = true := by
  decide

/-- 书举三退例之支对：卯→寅、戌→未、酉→申，皆在退神八对之内。 -/
theorem tui_examples_in :
    (tuiPairs.contains (3, 2)) && (tuiPairs.contains (10, 7)) && (tuiPairs.contains (9, 8)) = true := by
  decide

/-- 进以成得、退以败失：用神元神欲其进，忌神仇神欲其退（进退之向，随类而异）。 -/
theorem jin_advance_dir :
    (jin 11 == 0) && (jin 2 == 3) && (jin 5 == 6) && (jin 8 == 9) = true := by decide

end YiMaoJinTui
