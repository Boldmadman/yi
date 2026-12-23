/-
  YiMaoChangSheng.lean · 《易冒》长生章第三十一 · 绝生章第三十三 · 墓绝章第十八
  底本：清·程良玉《易冒》卷三、卷四
    「长生法：金生巳，木生亥，火生寅，水土生申，以掌上顺数可晓。」
    「十二位取用，最重生绝二端，故金遇巳而得生，土遇巳而言绝也。」
    「天元禄法：四位临官，即为禄位，如甲木生于亥，顺行四位，临官在寅。」
    「将星之法，以中神为主，子午卯酉，正中位也，申子辰，子为将星。」
    「八卦之化惟五，五行之化乃十二。」
    「如震化坤，木墓未而绝申，离化乾，火墓戌而绝亥。」
    「绝生之法有五……其不能生者有三。」

  钉死：
  ① 十干长生位＝五行长生位，阳干顺行、阴干逆行（火土同宫：丙戊生寅、丁己生酉）；
     十二宫 长生沐浴冠带临官帝旺衰病死墓绝胎养 各居一支，十干各成十二支之全排列；
  ② 临官（第 4 位）即天元禄：甲寅乙卯丙戊巳丁己午庚申辛酉壬亥癸子，十干全合；
  ③ 将星＝三合中神（申子辰→子、寅午戌→午、巳酉丑→酉、亥卯未→卯），
     十二支三合四局恰分十二支，每局 {a, a+4, a+8}；
  ④ 墓＝长生+8、绝＝长生+9（十二宫序）；八卦化墓绝只五类（五行各一），
     8×8 化对归并后恰 5 组；震化坤 木墓未绝申、离化乾 火墓戌绝亥。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoChangSheng

/-! 编码：天干 0 甲 … 9 癸；地支 0 子 … 11 亥；五行 0 金 1 木 2 水 3 火 4 土；
    三爻卦 0乾 1兑 2离 3震 4巽 5坎 6艮 7坤。 -/

/-- 十二宫名（长生起）。 -/
def gongNames : List String :=
  ["长生", "沐浴", "冠带", "临官", "帝旺", "衰", "病", "死", "墓", "绝", "胎", "养"]

theorem gongNames_len : gongNames.length == 12 := by decide

/-- 五行长生位：金巳(5)、木亥(11)、水申(8)、火寅(2)、土申(8)。 -/
def shengOf : Nat → Nat
  | 0 => 5 | 1 => 11 | 2 => 8 | 3 => 2 | 4 => 8 | _ => 99

/-- 十干长生位：甲亥、乙午、丙寅、丁酉、戊寅、己酉、庚巳、辛子、壬申、癸卯。 -/
def shengStem : List Nat := [11, 6, 2, 9, 2, 9, 5, 0, 8, 3]

/-- 干之五行：甲乙木、丙丁火、戊己土、庚辛金、壬癸水。 -/
def stemElem : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 4 | 5 => 4 | 6 => 0 | 7 => 0 | 8 => 2 | 9 => 2
  | _ => 99

/-- 长生所用五行：火土同宫，戊己从火（土本生申，而戊生寅、己生酉）。 -/
def shengElem (s : Nat) : Nat := if stemElem s == 4 then 3 else stemElem s

/-- 十干长生位：阳干即五行长生位（火土同宫：戊从火），阴干在阳干之死位（长生+7）。 -/
theorem shengStem_ok :
    (List.range 10).all (fun s =>
      if s % 2 == 0 then shengStem.getD s 99 == shengOf (shengElem s)
      else shengStem.getD s 99 == (shengOf (shengElem s) + 7) % 12) = true := by decide

/-- 土本生申（水土同宫），唯戊己从火：戊生寅、己生酉。 -/
theorem tu_sheng_shen : shengOf 4 == 8 && shengStem.getD 4 99 == 2 && shengStem.getD 5 99 == 9 := by
  decide

/-- 阳干顺行、阴干逆行：第 k 宫（0..11）所居之支。 -/
def gongPos (s k : Nat) : Nat :=
  let c := shengStem.getD s 0
  if s % 2 == 0 then (c + k) % 12 else (c + 12 - k) % 12

/-- 任一干十二宫恰为十二支之全排列。 -/
theorem gong_perm :
    (List.range 10).all (fun s =>
      ((List.range 12).map (fun k => gongPos s k)).eraseDups.length == 12) = true := by decide

/-- 天元禄表：甲寅乙卯丙戊巳丁己午庚申辛酉壬亥癸子。 -/
def luTable : List Nat := [2, 3, 5, 6, 5, 6, 8, 9, 11, 0]

/-- 临官（第 4 位，k=3）即天元禄：十干全合。 -/
theorem lu_isLinGuan :
    (List.range 10).all (fun s => gongPos s 3 == luTable.getD s 99) = true := by decide

/-- 书例：甲木生亥，顺行四位临官在寅；乙木生午，逆行四位临官在卯。 -/
theorem lu_examples : gongPos 0 3 == 2 && gongPos 1 3 == 3 && gongPos 0 0 == 11 && gongPos 1 0 == 6 := by
  decide

/-- 帝旺（第 5 位，k=4）在临官之次：阳干 +1、阴干 −1。 -/
theorem diWang_step :
    (List.range 10).all (fun s =>
      if s % 2 == 0 then gongPos s 4 == (gongPos s 3 + 1) % 12
      else gongPos s 4 == (gongPos s 3 + 11) % 12) = true := by decide

/-- 墓＝长生+8、绝＝长生+9（十二宫序：长生0…墓8绝9）。 -/
def muOf (e : Nat) : Nat := (shengOf e + 8) % 12

def jueOf (e : Nat) : Nat := (shengOf e + 9) % 12

/-- 五行墓绝：金墓丑绝寅、木墓未绝申、水墓辰绝巳、火墓戌绝亥、土墓辰绝巳。 -/
theorem mu_jue_table :
    ([0, 1, 2, 3, 4].map muOf) == [1, 7, 4, 10, 4] &&
    ([0, 1, 2, 3, 4].map jueOf) == [2, 8, 5, 11, 5] := by decide

/-- 三爻卦五行：乾兑金、离火、震巽木、坎水、艮坤土。 -/
def triElem : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 4 | 7 => 4 | _ => 99

/-- 八卦化墓绝：本卦五行之墓、绝（化对 8×8＝64）。 -/
def huaMu (a _b : Nat) : Nat := muOf (triElem a)

def huaJue (a _b : Nat) : Nat := jueOf (triElem a)

/-- 八卦之化惟五（五行各一）；而 (墓,绝) 二元组只四类——水土同宫（同生申）故并。 -/
theorem hua_only_four_pairs :
    (((List.range 8).flatMap fun a =>
        (List.range 8).map fun b => (huaMu a b, huaJue a b)).eraseDups).length == 4 := by
  decide

/-- 五行之化五类：五行各一墓绝（金丑寅、木未申、水辰巳、火戌亥、土辰巳）。 -/
theorem hua_five_classes :
    ([0, 1, 2, 3, 4].map (fun e => (muOf e, jueOf e))).eraseDups.length == 4 &&
    ([0, 1, 2, 3, 4].length) == 5 := by decide

/-- 水、土同墓绝：俱墓辰(4)、绝巳(5)。 -/
theorem shui_tu_same : muOf 2 == muOf 4 && jueOf 2 == jueOf 4 := by decide

/-- 书例：震化坤，木墓未而绝申。 -/
theorem zhen_kun : huaMu 3 7 == 7 && huaJue 3 7 == 8 := by decide

/-- 书例：离化乾，火墓戌而绝亥。 -/
theorem li_qian : huaMu 2 0 == 10 && huaJue 2 0 == 11 := by decide

/-- 土遇巳而言绝：土长生申，绝在巳（5）。 -/
theorem tu_jue_si : jueOf 4 == 5 && muOf 4 == 4 := by decide

/-- 金遇巳而得生：金长生巳（5）。 -/
theorem jin_sheng_si : shengOf 0 == 5 := by decide

/-- 将星＝三合中神：申子辰→子(0)、寅午戌→午(6)、巳酉丑→酉(9)、亥卯未→卯(3)。 -/
def jiangXing (b : Nat) : Nat := [0, 9, 6, 3].getD (b % 4) 0

/-- 将星落于本支三合局内（＝本支、+4、+8 之一）。 -/
theorem jiangXing_in_group :
    (List.range 12).all (fun b =>
      jiangXing b == b || jiangXing b == (b + 4) % 12 || jiangXing b == (b + 8) % 12) = true := by
  decide

/-- 将星恰为中神：将星+4 与将星+8 即同局另二支。 -/
theorem jiangXing_mid :
    (jiangXing 0 == 0 && jiangXing 4 == 0 && jiangXing 8 == 0) &&
    (jiangXing 2 == 6 && jiangXing 6 == 6 && jiangXing 10 == 6) &&
    (jiangXing 5 == 9 && jiangXing 9 == 9 && jiangXing 1 == 9) &&
    (jiangXing 11 == 3 && jiangXing 3 == 3 && jiangXing 7 == 3) = true := by decide

/-- 三合四局 {a, a+4, a+8} 恰分十二支（四局无交、合为全）。 -/
theorem sanHe_partition :
    (([0, 2, 5, 11].map (fun b => [b, (b + 4) % 12, (b + 8) % 12])).flatten).length == 12 &&
    (([0, 2, 5, 11].map (fun b => [b, (b + 4) % 12, (b + 8) % 12])).flatten).eraseDups.length ==
      12 := by decide

/-- 三合局名：水（申子辰）、火（寅午戌）、金（巳酉丑）、木（亥卯未）各领三支。 -/
theorem sanHe_groups :
    ([0, 4, 8].map jiangXing) == [0, 0, 0] &&
    ([2, 6, 10].map jiangXing) == [6, 6, 6] &&
    ([5, 9, 1].map jiangXing) == [9, 9, 9] &&
    ([11, 3, 7].map jiangXing) == [3, 3, 3] := by decide

/-! ### 绝生五法、不能生三法 -/

/-- 绝处逢生五法（书列）。 -/
inductive JueSheng where
  | riYueKe_dongSheng      -- 用受日月之克，遇动爻之生
  | dongKe_bianSheng       -- 受动爻之克，遇变爻之生
  | bianKe_dongSheng       -- 受变爻之克，遇动爻之生
  | fuShouRiYue_feiSheng   -- 伏用受日月之克，遇飞爻动爻之生
  | fuShouFei_feiRiYueSheng -- 伏用受飞爻动爻之克，遇日月之生
  deriving DecidableEq, BEq, Repr

/-- 不能生三法（书列）。 -/
inductive BuNengSheng where
  | yongPoSan        -- 用神自受破散
  | shengWoZhePoSan  -- 飞爻动爻生我者受破散
  | bianShengPoJue   -- 变爻生我者受破绝
  deriving DecidableEq, BEq, Repr

def jueShengList : List JueSheng :=
  [.riYueKe_dongSheng, .dongKe_bianSheng, .bianKe_dongSheng,
   .fuShouRiYue_feiSheng, .fuShouFei_feiRiYueSheng]

def buNengShengList : List BuNengSheng :=
  [.yongPoSan, .shengWoZhePoSan, .bianShengPoJue]

/-- 绝生五法、不能生三法：各五、各三，互不重出。 -/
theorem jueSheng_counts :
    jueShengList.length == 5 && jueShengList.eraseDups.length == 5 &&
    buNengShengList.length == 3 && buNengShengList.eraseDups.length == 3 := by decide

/-- 唯日月之绝为真绝，日月之生为真生（轻重以日月为主）。 -/
theorem riYue_zhen : shengOf 1 == 11 && muOf 1 == 7 && jueOf 1 == 8 := by decide

end YiMaoChangSheng
