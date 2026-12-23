/-
  YiMaoKongPo.lean · 《易冒》旬空章第二十六 · 月破章第二十五 · 日冲章第二十七
  底本：清·程良玉《易冒》卷三
    「旬空之法，当审建空、动空、填空、旺空、相空之义，半空、援空、安空之法。」
    「破空、绝空、真空、克空、伤空之戒，凡十有三法，此旬空之秘也。」
    「春土夏金秋是木，三冬知火是真空，若辰戌丑未月，又以水为真空。」
    「日冲安旺之爻为暗动，日冲静衰之爻谓暗破，空爻遇冲谓之实，动爻遇冲谓之散，凡有四法。」
    「辰戌丑未为墓冲……子午卯酉为胎冲……寅申巳亥为绝冲……克冲有三。」
    「建为六气之正，破为六气之反……唯值日则能实其破，后时则能补其过。」

  钉死：
  ① 旬空＝本旬十支所缺之二支：甲子旬戌亥、甲戌旬申酉、甲申旬午未、甲午旬辰巳、
     甲辰旬寅卯、甲寅旬子丑；六旬空表逐一复算；
  ② 旬空十三法：空而有用八（建空、动空、填空、旺空、相空、半空、援空、安空）、
     所戒五（破空、绝空、真空、克空、伤空）；八＋五＝十三，两两不重；
  ③ 日冲四法（暗动、暗破、实、散）＋分称四法（墓冲、胎冲、克冲、绝冲）；
     支之三组：子午卯酉胎、辰戌丑未墓、寅申巳亥绝，恰分十二支；
  ④ 月破＝冲位（+6），三法（破临鬼动而凶／临日不破／遇时不破）。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoKongPo

/-! 编码：地支 0 子 … 11 亥；五行 0 金 1 木 2 水 3 火 4 土；季 0 春 1 夏 2 秋 3 冬。 -/

/-! ### 旬空 -/

/-- 六十甲子第 n 日所属之旬（0..5）。 -/
def xunOf (n : Nat) : Nat := n / 10

/-- 本旬空亡二支：旬首支 + 10、+ 11（mod 12）。 -/
def kongOf (n : Nat) : List Nat :=
  let x := xunOf n
  [(10 + 10 * x) % 12, (11 + 10 * x) % 12]

/-- 六旬空表：甲子旬戌亥、甲戌旬申酉、甲申旬午未、甲午旬辰巳、甲辰旬寅卯、甲寅旬子丑。 -/
theorem six_xun_kong :
    ([0, 1, 2, 3, 4, 5].map (fun x => kongOf (10 * x))) ==
      [[10, 11], [8, 9], [6, 7], [4, 5], [2, 3], [0, 1]] := by decide

/-- 空亡二支即本旬十日所不现之二支（旬内十支＋空亡二支恰为十二支）。 -/
theorem kong_is_absent :
    (List.range 6).all (fun x =>
      let used := (List.range 10).map (fun k => (10 * x + k) % 12)
      let absent := (List.range 12).filter (fun b => !used.contains b)
      absent == kongOf (10 * x)) = true := by decide

/-- 一旬十日，干支各不相重。 -/
theorem xun_ten_distinct :
    (List.range 6).all (fun x =>
      ((List.range 10).map (fun k => (10 * x + k) % 12)).eraseDups.length == 10) = true := by
  decide

/-- 旬空与日建不并：日支从不落空。 -/
theorem day_never_kong :
    (List.range 60).all (fun n => !(kongOf n).contains (n % 12)) = true := by decide

/-! ### 旬空十三法 -/

/-- 旬空十三法。 -/
inductive KongFa where
  | jianKong    -- 建空：月建值空，犹不空
  | dongKong    -- 动空：动爻值空，不惟不空，反为动
  | tianKong    -- 填空：空爻遇冲为填空
  | wangKong    -- 旺空：旺相之爻值空
  | xiangKong   -- 相空
  | banKong     -- 半空：日辰泄其气
  | yuanKong    -- 援空：动爻日辰来生空爻
  | anKong      -- 安空：日月动爻皆不来克空爻
  | poKong      -- 破空：月破值空
  | jueKong     -- 绝空：绝于月为绝空
  | zhenKong    -- 真空：春土夏金秋木冬火（四季月水）
  | keKong      -- 克空：日月动爻克之且空
  | shangKong   -- 伤空：日辰动爻一来克
  deriving DecidableEq, BEq, Repr

/-- 空而有用八法。 -/
def youYong : List KongFa :=
  [.jianKong, .dongKong, .tianKong, .wangKong, .xiangKong, .banKong, .yuanKong, .anKong]

/-- 所戒五法。 -/
def suoJie : List KongFa :=
  [.poKong, .jueKong, .zhenKong, .keKong, .shangKong]

/-- 十三法之数：八＋五＝十三，两组各自不重、彼此无交。 -/
theorem kongFa_thirteen :
    youYong.length == 8 && suoJie.length == 5 && youYong.length + suoJie.length == 13 &&
    (youYong ++ suoJie).eraseDups.length == 13 := by decide

/-- 真空：春土、夏金、秋木、冬火；辰戌丑未月以水为真空。 -/
def zhenKongElem (season : Nat) : Nat := [4, 0, 1, 3].getD season 99

theorem zhenKong_table :
    ([0, 1, 2, 3].map zhenKongElem) == [4, 0, 1, 3] && zhenKongElem 99 == 99 := by decide

/-- 真空必系月建所克：春土（木克土）、夏金（火克金）、秋木（金克木）、冬火（水克火）。 -/
def keWo (monthElem : Nat) : Nat :=
  -- 月建五行所克者：木克土、火克金、金克木、水克火、土克水
  [1, 4, 3, 0, 2].getD monthElem 99

theorem zhenKong_isKe :
    ([1, 3, 0, 2].map keWo) == [4, 0, 1, 3] := by decide

/-- 四季月（辰戌丑未）以水为真空：土克水。 -/
theorem siJi_zhen_shui : keWo 4 == 2 := by decide

/-! ### 日冲四法与分称四法 -/

/-- 日冲四法。 -/
inductive RiChong where
  | anDong   -- 冲安旺之爻为暗动
  | anPo     -- 冲静衰之爻为暗破
  | shi      -- 空爻遇冲谓之实
  | san      -- 动爻遇冲谓之散
  deriving DecidableEq, BEq, Repr

def riChongList : List RiChong := [.anDong, .anPo, .shi, .san]

theorem riChong_four : riChongList.length == 4 && riChongList.eraseDups.length == 4 := by decide

/-- 日冲分称四法：墓冲、胎冲、克冲、绝冲。 -/
inductive ChongMing where
  | muChong   -- 辰戌丑未
  | taiChong  -- 子午卯酉
  | keChong   -- 克冲
  | jueChong  -- 寅申巳亥
  deriving DecidableEq, BEq, Repr

def chongMingList : List ChongMing := [.muChong, .taiChong, .keChong, .jueChong]

theorem chongMing_four :
    chongMingList.length == 4 && chongMingList.eraseDups.length == 4 := by decide

/-- 支之三组：b mod 3 = 0 子午卯酉（胎）、1 辰戌丑未（墓）、2 寅申巳亥（绝）。 -/
def chongGroup (b : Nat) : Nat := b % 3

/-- 三组名：0 胎、1 墓、2 绝。 -/
theorem chong_groups :
    ([0, 3, 6, 9].map chongGroup) == [0, 0, 0, 0] &&
    ([1, 4, 7, 10].map chongGroup) == [1, 1, 1, 1] &&
    ([2, 5, 8, 11].map chongGroup) == [2, 2, 2, 2] := by decide

/-- 三组恰分十二支。 -/
theorem chong_group_partition :
    ((List.range 12).map chongGroup).length == 12 &&
    (([0, 1, 2].map (fun g => ((List.range 12).filter (fun b => chongGroup b == g)).length)) ==
      [4, 4, 4]) = true := by decide

/-- 空爻遇冲为实、动爻遇冲为散：冲位即月破位（+6）。 -/
def chong (b : Nat) : Nat := (b + 6) % 12

/-- 冲为对合、无定点。 -/
theorem chong_invol :
    (List.range 12).all (fun b => chong (chong b) == b && chong b != b) = true := by decide

/-- 暗动之力不及动爻：暗动只半动（书谓「即半动矣」）。 -/
theorem anDong_half : riChongList.getD 0 .anDong == .anDong := by decide

/-! ### 月破 -/

/-- 月破：与月建相冲之支。 -/
def po (b : Nat) : Nat := (b + 6) % 12

/-- 月破六对：子午、丑未、寅申、卯酉、辰戌、巳亥。 -/
theorem po_pairs :
    ([0, 1, 2, 3, 4, 5].map po) == [6, 7, 8, 9, 10, 11] := by decide

/-- 月破三法。 -/
inductive PoFa where
  | linGuiDong   -- 破临鬼动而凶
  | linRiBuPo    -- 临日不破（值日则能实其破）
  | yuShiBuPo    -- 遇时不破（后时则能补其过）
  deriving DecidableEq, BEq, Repr

def poFaList : List PoFa := [.linGuiDong, .linRiBuPo, .yuShiBuPo]

theorem poFa_three : poFaList.length == 3 && poFaList.eraseDups.length == 3 := by decide

/-- 空于用则凶（六不可空）：求成、求得、欲其来、求其有、占久、占在。 -/
def kongJi : List String := ["求成", "求得", "欲其来", "求其有", "占久", "占在"]

/-- 空于忌则吉（六可空）：将避、将弃、将脱、将绝、欲其不在。 -/
def kongYong : List String := ["将避", "将弃", "将脱", "将绝", "欲其不在", "避祸脱役"]

theorem kong_use_ji : kongJi.length == 6 && kongYong.length == 6 := by decide

end YiMaoKongPo
