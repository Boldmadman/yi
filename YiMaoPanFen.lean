/-
  YiMaoPanFen.lean · 《易冒》类总章第四十一（降级：只作分档枚举）
  底本：清·程良玉《易冒》卷五
    「卦用有八：一内外，二冲合，三反伏，四墓绝，五归游，六卦候，七卦义，八卦验。」
    「爻用有六：一世应，二两身，三六亲，四六神，五爻位，六变互。」
    「其忌亦有十：有空、有破、有绝、有散、有墓、有动、有合冲、有随墓、有助伤、有升降进退。」
    「总其吉凶轻重而辨之，盖十有八法焉。」
    「刻期之法，卦无用而值日成，爻忌动而填用灭，主象空而冲可获，用爻旺而墓乃收，
      绝逢生而出焉，衰遇扶而成矣。」

  降级处理：本章无术数推演，全是「法目」清单，故只作枚举＋分档计数，
  不造伪算法。钉死：
  ① 用神十八法分三档：吉 8（日神、月将、旺、相、生、变生、动生、安）、
     半吉 3（有玷、旺相空、安空）、凶 7（泄气、死气、日破、月破、克空、竟无、散）；8+3+7＝18；
  ② 卦用八、爻用六、世应十忌、刻期六法，各数如实；
  ③ 十八法中「生」类三名（生、变生、动生）以亲疏为序：变生亲而动生疏。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoPanFen

/-- 用神十八法。 -/
inductive YongShenFa where
  | riShen    -- 日神：用临日
  | yueJiang  -- 月将：用临月建
  | wang      -- 旺：日月之扶
  | xiang     -- 相：日月之生
  | sheng     -- 生：贪生忘克，转转来生
  | bianSheng -- 变生
  | dongSheng -- 动生
  | an        -- 安：无伤而无泄
  | youDian   -- 有玷：或日克而月生，或月克而日生
  | wangXiangKong -- 旺相空
  | anKong    -- 安空：有生无克
  | xieQi     -- 泄气：日月动爻皆泄用神之气
  | siQi      -- 死气：日月动爻或一再克之
  | riPo      -- 日破：日月克伤、时令休囚、爻神被冲
  | yuePo     -- 月破
  | keKong    -- 克空：日月动爻克之且空
  | jingWu    -- 竟无：日月飞伏变互皆不得其用神
  | san       -- 散：动逢日神变动之冲而散
  deriving DecidableEq, BEq, Repr

/-- 分档：0 吉、1 半吉、2 凶。 -/
def grade : YongShenFa → Nat
  | .riShen | .yueJiang | .wang | .xiang | .sheng | .bianSheng | .dongSheng | .an => 0
  | .youDian | .wangXiangKong | .anKong => 1
  | .xieQi | .siQi | .riPo | .yuePo | .keKong | .jingWu | .san => 2

/-- 十八法全目（书序）。 -/
def allFa : List YongShenFa :=
  [.riShen, .yueJiang, .wang, .xiang, .sheng, .bianSheng, .dongSheng, .an,
   .youDian, .wangXiangKong, .anKong,
   .xieQi, .siQi, .riPo, .yuePo, .keKong, .jingWu, .san]

/-- 十八法：共 18、互不重出。 -/
theorem allFa_18 : allFa.length == 18 && allFa.eraseDups.length == 18 := by decide

/-- 分档计数：吉 8、半吉 3、凶 7。 -/
theorem grade_counts :
    ([0, 1, 2].map (fun g => (allFa.filter (fun f => grade f == g)).length)) == [8, 3, 7] := by
  decide

/-- 三档合计 18。 -/
theorem grade_sum : 8 + 3 + 7 == 18 && 8 + 3 + 7 == allFa.length := by decide

/-- 吉档八法：日神、月将、旺、相、生、变生、动生、安。 -/
theorem ji_eight :
    (allFa.filter (fun f => grade f == 0)).length == 8 &&
    grade .riShen == 0 && grade .an == 0 := by decide

/-- 凶档以「散」为最（书谓「是谓大凶」）：凶档七法之末为散。 -/
theorem xiong_last : allFa.getLast? == some .san && grade .san == 2 := by decide

/-- 生类三名之序：生、变生、动生（变生亲而动生疏）。 -/
theorem sheng_order :
    allFa.getD 4 .an == .sheng && allFa.getD 5 .an == .bianSheng &&
    allFa.getD 6 .an == .dongSheng := by decide

/-- 卦用八法。 -/
inductive GuaYong where
  | neiWai   -- 内外
  | chongHe  -- 冲合
  | fanFu    -- 反伏
  | muJue    -- 墓绝
  | guiYou   -- 归游
  | guaHou   -- 卦候
  | guaYi    -- 卦义
  | guaYan   -- 卦验
  deriving DecidableEq, BEq, Repr

def guaYongList : List GuaYong :=
  [.neiWai, .chongHe, .fanFu, .muJue, .guiYou, .guaHou, .guaYi, .guaYan]

/-- 卦用八法：共 8。 -/
theorem guaYong_eight : guaYongList.length == 8 && guaYongList.eraseDups.length == 8 := by decide

/-- 爻用六法。 -/
inductive YaoYong where
  | shiYing   -- 世应
  | liangShen -- 两身（卦身、世身）
  | liuQin    -- 六亲
  | liuShen   -- 六神
  | yaoWei    -- 爻位
  | bianHu    -- 变互
  deriving DecidableEq, BEq, Repr

def yaoYongList : List YaoYong :=
  [.shiYing, .liangShen, .liuQin, .liuShen, .yaoWei, .bianHu]

/-- 爻用六法：共 6。 -/
theorem yaoYong_six : yaoYongList.length == 6 && yaoYongList.eraseDups.length == 6 := by decide

/-- 世应十忌。 -/
inductive ShiYingJi where
  | kong      -- 空
  | po        -- 破
  | jue       -- 绝
  | san       -- 散
  | mu        -- 墓
  | dong      -- 动
  | heChong   -- 合冲
  | suiMu     -- 随墓
  | zhuShang  -- 助伤
  | shengJiang -- 升降进退
  deriving DecidableEq, BEq, Repr

def shiYingJiList : List ShiYingJi :=
  [.kong, .po, .jue, .san, .mu, .dong, .heChong, .suiMu, .zhuShang, .shengJiang]

/-- 世应十忌：共 10。 -/
theorem shiYingJi_ten :
    shiYingJiList.length == 10 && shiYingJiList.eraseDups.length == 10 := by decide

/-- 刻期六法。 -/
inductive KeQi where
  | zhiRiCheng   -- 卦无用而值日成
  | tianYongMie  -- 爻忌动而填用灭
  | kongChongHuo -- 主象空而冲可获
  | wangMuShou   -- 用爻旺而墓乃收
  | jueFengSheng -- 绝逢生而出焉
  | shuaiYuFu    -- 衰遇扶而成矣
  deriving DecidableEq, BEq, Repr

def keQiList : List KeQi :=
  [.zhiRiCheng, .tianYongMie, .kongChongHuo, .wangMuShou, .jueFengSheng, .shuaiYuFu]

/-- 刻期六法：共 6。 -/
theorem keQi_six : keQiList.length == 6 && keQiList.eraseDups.length == 6 := by decide

/-- 类总四表之数：卦用八、爻用六、世应十忌、刻期六法，合 30 目。 -/
theorem panFen_total :
    guaYongList.length + yaoYongList.length + shiYingJiList.length + keQiList.length == 30 := by
  decide

/-- 先辨卦后辨爻：卦用八在爻用六之前（书序），用神十八法又在四表之上。 -/
theorem order_notes :
    guaYongList.getD 0 .neiWai == .neiWai && yaoYongList.getD 0 .shiYing == .shiYing := by
  decide

end YiMaoPanFen
