import DunJiaSuanLi

/-!
# 遁甲演义 · 门迫、伏吟反吟与天网

《遁甲演义》烟波钓叟赋：
「宫制其门不为迫，门制其宫是迫雄。」
「就中伏吟为最凶，天蓬加着地天蓬。天蓬若到天英上，须知即是返吟宫。」
「天网四张无路走，一二网低有路宗。三至四宫行入墓，八九高强任西东。」

卷二「天网」：
「凡六癸之时……如在一二三四宫，为尺寸低，在五六七八宫为尺寸高。」
《奇门大全》：「加地上一二三四宫，为尺寸低，若临六七八九宫，为尺寸高。」

钉死命题：
1. 门之五行即其本宫五行；门迫＝门克宫。书举九例（开三、休九、生一、景七、伤二、
   杜八、死一、惊三、惊四）逐一为门克宫；八门×九宫门克宫共 15 组，去中五 13 组。
2. 伏吟＝转盘环零平移（rstep g 0 = g）；反吟＝环四步＝九宫镜像 g ↦ 10−g。
3. 天网高低三口径并存且互斥：
   赋（一二低、三四入墓、八九高）、卷二（一二三四低、五六七八高）、
   大全（一二三四低、六七八九高）；
   赋与卷二在 3、4 宫相悖（墓 vs 低），卷二与大全在 5、9 宫相悖（高 vs 未言、未言 vs 高）。
4. 天网宫＝天上六癸所临之宫；阳一局甲子旬十二时，天盘癸恰临一宫。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 五行编号（相生序）：木0 火1 土2 金3 水4。 -/
def wuXingKe (a b : Nat) : Bool := (a + 2) % 5 == b

/-- 九宫五行：坎水、坤土、震木、巽木、中土、乾金、兑金、艮土、离火。 -/
def gongWx : List Nat := [4, 2, 0, 0, 2, 3, 3, 2, 1]

/-- 门本宫：休1 死2 伤3 杜4 开6 惊7 生8 景9（中五无门，死门寄二）。 -/
def menBenGong : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

/-- 门之五行即其本宫五行（m 为门本宫 1..9，中五无门）。 -/
def menWx (m : Nat) : Nat := gongWx.getD (m - 1) 0

/-- 门迫：门（本宫 m）临宫 g 而门克宫。 -/
def menPo (m g : Nat) : Bool := wuXingKe (menWx m) (gongWx.getD (g - 1) 0)

/-- 书举门迫九例（门本宫, 落宫）：开三、休九、生一、景七、伤二、杜八、死一、惊三、惊四。 -/
def menPoExamples : List (Nat × Nat) :=
  [(6, 3), (1, 9), (8, 1), (9, 7), (3, 2), (4, 8), (2, 1), (7, 3), (7, 4)]

/-- 书举九例皆为门克宫。 -/
theorem menPo_nine :
    (menPoExamples.all fun p => menPo p.1 p.2) = true := by
  decide

/-- 八门×九宫门克宫共 15 组。 -/
theorem menPo_count :
    ((menBenGong.map (fun m =>
      ((List.range 9).filter (fun i => menPo m (i + 1))).length)).sum) = 15 := by
  decide

/-- 去中五（不寄）门克宫 13 组。 -/
theorem menPo_count_noFive :
    ((menBenGong.map (fun m =>
      ((List.range 9).filter (fun i => menPo m (i + 1) && i + 1 != 5)).length)).sum) = 13 := by
  decide

/-- 伏吟：转盘环零平移，八宫皆居本位。 -/
theorem fuYin_zero :
    (List.range 8).all (fun i => rstep (ring.getD i 0) 0 == ring.getD i 0) = true := by
  decide

/-- 反吟：转盘环四步即九宫镜像 g ↦ 10−g。 -/
theorem fanYin_mirror :
    (List.range 8).all (fun i => rstep (ring.getD i 0) 4 == 10 - ring.getD i 0) = true := by
  decide

/-- 伏吟反吟互斥：环四步不等于零步（无宫原地不动）。 -/
theorem fanYin_not_fuYin :
    (List.range 8).all (fun i => rstep (ring.getD i 0) 4 != rstep (ring.getD i 0) 0) = true := by
  decide

/-- 天网高低（赋）：0 低、1 高、2 入墓、3 未言。 -/
def wangFu (g : Nat) : Nat :=
  if g ≤ 2 then 0 else if g == 3 || g == 4 then 2 else if g == 8 || g == 9 then 1 else 3

/-- 天网高低（卷二）：0 低、1 高、3 未言。 -/
def wangErJuan (g : Nat) : Nat :=
  if g ≤ 4 then 0 else if g ≤ 8 then 1 else 3

/-- 天网高低（大全）：0 低、1 高、3 未言。 -/
def wangDaQuan (g : Nat) : Nat :=
  if g ≤ 4 then 0 else if 6 ≤ g then 1 else 3

/-- 赋与卷二相悖：三、四宫赋以为入墓，卷二以为低。 -/
theorem wang_fu_vs_erjuan :
    wangFu 3 = 2 ∧ wangErJuan 3 = 0 ∧ wangFu 4 = 2 ∧ wangErJuan 4 = 0 := by
  decide

/-- 卷二与大全相悖：五宫卷二高而大全未言，九宫卷二未言而大全高。 -/
theorem wang_erjuan_vs_daquan :
    wangErJuan 5 = 1 ∧ wangDaQuan 5 = 3 ∧ wangErJuan 9 = 3 ∧ wangDaQuan 9 = 1 := by
  decide

/-- 三口径两两不同：无一口径可同时满足三家。 -/
theorem wang_three_differ :
    (List.range 9).any (fun i =>
      !(wangFu (i + 1) == wangErJuan (i + 1) &&
        wangErJuan (i + 1) == wangDaQuan (i + 1))) = true := by
  decide

/-- 天网宫：天盘六癸所临之宫（阳遁）。 -/
def tianWangGongYang (k f h : Nat) : Nat :=
  (((List.range 9).find? (fun i =>
      tianGanAt k true (zfGongYang k f)
        (ji2 (gongOfGanYang k (shiGan f h))) (i + 1) 9)).getD 0) + 1

/-- 阳一局甲子旬十二时，天盘六癸于八宫中恰临一宫（中五寄坤二不另计）。 -/
theorem tianWang_unique_yang1 :
    (List.range 12).all (fun h =>
      ((List.range 9).filter (fun i =>
        i + 1 != 5 &&
          tianGanAt 1 true 1 (ji2 (gongOfGanYang 1 (shiGan 0 h))) (i + 1) 9)).length == 1) = true := by
  decide
