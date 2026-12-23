/-
  BuShiFanYin.lean · 《卜筮正宗》反吟 · 伏吟
  底本：04 十八论「反吟卦定例第十一」「伏吟卦定例第十二」（伏吟论佚于底本，
        据补全本卷三补）；02「纳甲表」以定爻支

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死：
  ① 卦之反吟＝卦变相冲：后天方位相冲之四对卦 乾↔巽、坎↔离、艮↔坤、震↔兑，
     上下卦各取冲，故六十四卦成 32 对（无不动点之对合）；
     书举四例：乾为天↔巽为风、水火既济↔火水未济、山地剥↔地山谦、雷泽归妹↔泽雷随；
  ② 爻之反吟＝爻变相冲：十二支相冲（+6）；「壹卦中惟有坤变巽，巽变坤」——
     按纳甲表核，八卦中唯坤、巽二卦内外三爻支全相冲；
  ③ 伏吟＝变卦后爻支不动（支复其旧）：按纳甲表推，六十四卦中支全同之卦对 18 对，
     书列 14 对（内外伏吟 2：乾↔震、无妄↔大壮；外卦伏吟 6；内卦伏吟 6），
     余 4 对（乾↔无妄、震↔大壮、乾↔大壮、震↔无妄）皆在乾震组内，书未另列，
     校记引常先本夹注「伏吟唯乾变震、震变乾，查他卦无伏吟也」，知古本已有异说，
     此处并存两数：规则推 18 对，书列 14 对。
-/

namespace BuShiFanYin

/-- 三爻位码：乾7 兑3 离5 震1 巽6 坎2 艮4 坤0。 -/
def trigramBits : Nat → Nat
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 0 | _ => 99

/-- 三爻位码反查卦。 -/
def trigramOfBits : Nat → Nat
  | 7 => 0 | 3 => 1 | 5 => 2 | 1 => 3 | 6 => 4 | 2 => 5 | 4 => 6 | 0 => 7 | _ => 99

/-- 翻爻掩码。 -/
def flipMask : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | 6 => 23 | 7 => 16 | _ => 0

/-- 六爻位码。 -/
def guaBits (g : Nat) : Nat :=
  let t := trigramBits (g / 8)
  (t + 8 * t) ^^^ flipMask (g % 8)

/-- 下卦码、上卦码。 -/
def loTri (g : Nat) : Nat := trigramOfBits (guaBits g % 8)
def upTri (g : Nat) : Nat := trigramOfBits (guaBits g / 8)

/-- 内卦三爻支（自下而上）：乾子寅辰、兑巳卯丑、离卯丑亥、震子寅辰、
    巽丑亥酉、坎寅辰午、艮辰午申、坤未巳卯。 -/
def innerBr : Nat → List Nat
  | 0 => [0, 2, 4] | 1 => [5, 3, 1] | 2 => [3, 1, 11] | 3 => [0, 2, 4]
  | 4 => [1, 11, 9] | 5 => [2, 4, 6] | 6 => [4, 6, 8] | 7 => [7, 5, 3] | _ => []

/-- 外卦三爻支：乾午申戌、兑亥酉未、离酉未巳、震午申戌、
    巽未巳卯、坎申戌子、艮戌子寅、坤丑亥酉。 -/
def outerBr : Nat → List Nat
  | 0 => [6, 8, 10] | 1 => [11, 9, 7] | 2 => [9, 7, 5] | 3 => [6, 8, 10]
  | 4 => [7, 5, 3] | 5 => [8, 10, 0] | 6 => [10, 0, 2] | 7 => [1, 11, 9] | _ => []

/-- 六爻支（自下而上）。 -/
def linesBr (g : Nat) : List Nat := innerBr (loTri g) ++ outerBr (upTri g)

/-! ### 卦之反吟 -/

/-- 后天方位相冲之卦对：乾0↔巽4，兑1↔震3，离2↔坎5，艮6↔坤7。 -/
def triChong : Nat → Nat
  | 0 => 4 | 4 => 0
  | 1 => 3 | 3 => 1
  | 2 => 5 | 5 => 2
  | 6 => 7 | 7 => 6
  | _ => 99

/-- 卦之反吟表（64 卦序 → 反吟卦序）：上下卦各取相冲之卦后所得之卦。 -/
def fanYinTbl : List Nat :=
  [32, 33, 4, 55, 2, 13, 12, 29, 24, 45, 14, 25, 6, 5, 10, 31,
   40, 63, 62, 43, 46, 23, 34, 21, 8, 11, 44, 61, 50, 7, 60, 15,
   0, 1, 22, 53, 54, 41, 58, 59, 16, 37, 52, 19, 26, 9, 20, 49,
   56, 47, 28, 57, 42, 35, 36, 3, 48, 51, 38, 39, 30, 27, 18, 17]

/-- 卦之反吟：上下卦各取相冲之卦。 -/
def fanYin (g : Nat) : Nat := fanYinTbl.getD g 99

/-- 反吟表即「上下卦各取冲」之结构：反吟卦之上卦＝本卦上卦之冲，下卦亦然。 -/
theorem fanYin_structure :
    (List.range 64).all (fun g =>
      upTri (fanYin g) == triChong (upTri g) &&
      loTri (fanYin g) == triChong (loTri g)) = true := by decide

/-- 反吟为六十四卦上无不动点之对合。 -/
theorem fanYin_invol :
    (List.range 64).all (fun g => fanYin (fanYin g) == g && fanYin g != g) = true := by decide

/-- 八纯反吟四对：乾↔巽、坎↔离、艮↔坤、震↔兑。 -/
theorem fanYin_pure :
    fanYin 0 == 32 && fanYin 40 == 16 && fanYin 48 == 56 && fanYin 24 == 8 := by decide

/-- 书举四例：乾为天↔巽为风、水火既济↔火水未济、山地剥↔地山谦、雷泽归妹↔泽雷随。 -/
theorem fanYin_book_examples :
    fanYin 0 == 32 && fanYin 43 == 19 && fanYin 5 == 13 && fanYin 15 == 31 := by decide

/-- 反吟成 32 对（64 卦两两相配无遗）。 -/
theorem fanYin_32_pairs :
    (List.range 64).countP (fun g => g < fanYin g) = 32 := by decide

/-! ### 爻之反吟 -/

/-- 十二支相冲。 -/
def chong (x : Nat) : Nat := (x + 6) % 12

/-- 八卦中唯坤(7)、巽(4)二卦内外三爻支全相冲（爻之反吟「惟有坤变巽，巽变坤」）。 -/
theorem yaoFanYin_only_kunXun :
    (List.range 8).all (fun t =>
      (List.range 8).all (fun u =>
        ((innerBr t).zipWith (fun a b => chong a == b) (innerBr u)).all id &&
        ((outerBr t).zipWith (fun a b => chong a == b) (outerBr u)).all id
        ↔ (t == 7 && u == 4) || (t == 4 && u == 7))) = true := by decide

/-- 坤巽互为爻反吟：六爻支逐爻相冲。 -/
theorem kunXun_fanYin :
    (innerBr 7).zipWith (fun a b => chong a == b) (innerBr 4) = [true, true, true] &&
    (outerBr 7).zipWith (fun a b => chong a == b) (outerBr 4) = [true, true, true] := by decide

/-! ### 伏吟 -/

/-- 乾、震同组：纳甲支同（乾子寅辰／午申戌，震亦子寅辰／午申戌）。 -/
def isQZ (t : Nat) : Bool := t == 0 || t == 3

/-- 八卦内支相同者唯同卦或乾震同组。 -/
theorem innerBr_eq_iff :
    (List.range 8).all (fun t => (List.range 8).all (fun u =>
      (innerBr t == innerBr u) == (t == u || (isQZ t && isQZ u)))) = true := by decide

/-- 八卦外支相同者唯同卦或乾震同组。 -/
theorem outerBr_eq_iff :
    (List.range 8).all (fun t => (List.range 8).all (fun u =>
      (outerBr t == outerBr u) == (t == u || (isQZ t && isQZ u)))) = true := by decide

/-- 伏吟关系：两卦六爻支全同（变卦后支复其旧），即上下卦各同卦或同属乾震组。 -/
def fuYinRel (g h : Nat) : Bool :=
  g < h &&
  (loTri h == loTri g || (isQZ (loTri h) && isQZ (loTri g))) &&
  (upTri h == upTri g || (isQZ (upTri h) && isQZ (upTri g)))

/-- 每卦向后所配伏吟之卦数（64 项）。 -/
def fuYinDegrees : List Nat :=
  (List.range 64).map (fun g => (List.range 64).countP (fun h => fuYinRel g h))

/-- 按纳甲表推，伏吟卦对 18 对：四卦一组者 6 对，十二组各 1 对，共 18。 -/
theorem fuYin_count :
    fuYinDegrees = [3, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1,
                    0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1,
                    0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] &&
    fuYinDegrees.sum = 18 := by decide

/-- 伏吟 18 对全表。 -/
def fuYinList : List (Nat × Nat) :=
  [(0, 24), (36, 60),                                        -- 内外伏吟：乾↔震、无妄↔大壮
   (1, 27), (2, 14), (3, 25), (15, 53), (22, 26), (23, 45),  -- 外卦伏吟 6 对
   (7, 37), (31, 61), (33, 35), (38, 50), (42, 62), (57, 59), -- 内卦伏吟 6 对
   (0, 36), (24, 60), (0, 60), (24, 36)]                     -- 乾震组内余 4 对

/-- 18 对即伏吟关系之全部：表内皆伏吟，表外无伏吟。 -/
theorem fuYin_exact :
    fuYinList.all (fun p => fuYinRel p.1 p.2) &&
    ((List.range 64).all (fun g => (List.range 64).all (fun h =>
      !fuYinRel g h || fuYinList.contains (g, h)))) = true := by decide

/-- 书列 14 对为 18 对之子集。 -/
theorem fuYin_book14_subset :
    [(0, 24), (36, 60), (1, 27), (2, 14), (3, 25), (15, 53), (22, 26), (23, 45),
     (7, 37), (31, 61), (33, 35), (38, 50), (42, 62), (57, 59)].all
      (fun p => fuYinList.contains p) = true := by decide

/-- 书未列之 4 对：乾↔无妄、震↔大壮、乾↔大壮、震↔无妄（皆乾震组内）。 -/
theorem fuYin_extra4 :
    fuYinList.filter (fun p =>
      !([(0, 24), (36, 60), (1, 27), (2, 14), (3, 25), (15, 53), (22, 26), (23, 45),
         (7, 37), (31, 61), (33, 35), (38, 50), (42, 62), (57, 59)].contains p))
      = [(0, 36), (24, 60), (0, 60), (24, 36)] := by decide

/-- 伏吟之源在纳甲支同：八卦（异卦）内外支皆相同者唯乾、震一对。 -/
theorem fuYin_root :
    (List.range 8).all (fun t =>
      (List.range 8).all (fun u =>
        ((t != u && innerBr t == innerBr u && outerBr t == outerBr u) ==
          (t != u && (t == 0 || t == 3) && (u == 0 || u == 3))))) = true := by decide

end BuShiFanYin
