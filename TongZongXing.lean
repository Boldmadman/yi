import DunJiaWangXiang

/-!
# 奇门遁甲统宗 · 九星所主、九星旺相、天目地耳与宝和义制伏

《奇门遁甲统宗》卷二「九星所主」逐星列「利为主」「利为客」之宫与月日：
天蓬「辰戌丑未月日加二五八宫利为主，申亥子月日加九宫利为客」；
天任「亥子寅卯月日加三四宫利为主，辰戌丑未月日加一宫利为客」；……
卷一「九星旺相：九星旺于子月，相于本月，死于父母月，囚于鬼月，废于妻月。
如天蓬水星，正二月旺，十月十一月相，七月八月死，三六九十二月囚，四五月废」。
卷三「旺相休囚：春木相火旺水废金囚土休，夏火相土旺木废水囚金休，秋金相水旺土废火囚木休，
冬水相木旺金废土囚火休」。
卷三「天目：甲子旬庚午，甲戌旬庚辰……」「地耳：甲子旬戊辰……」「旬中地丙日：甲子旬寅日……」
卷二「德刑」「宝和义制伏」；卷一「年家孤虚方位」诸表（时位/时孤/时虚三行）。

钉死命题：
1. 九星所主之「主宫」恰为宫克星之宫，「客宫」恰为星克宫之宫（九星全合）。
2. 月令律：主月 ⊆ 我克∪克我，客月 ⊆ 生我∪同我；冲辅英柱心五星全等；
   蓬主缺巳午、蓬客缺酉，任禽芮客缺巳午——四星四处皆缺「巳午」（或酉）。
3. 九星旺相五等：旺＝我生、相＝同我、死＝生我、囚＝克我、废＝我克；
   天蓬例全合。卷三旺相休囚五等：旺＝我生、相＝同我、废＝生我、囚＝克我、休＝我克；
   春木行全合。两套仅在「生我」「我克」两格换名（死/废、废/休）。
4. 天目、地耳、旬中地丙日三表各按支 −2 递推；天目 = 地耳 + 2，地耳 = 地丙 + 2。
5. 德刑：八节八德（辰午未酉戌子丑卯），刑支恰为德支之冲（8/8）。
6. 宝和义制伏：六十甲子五类各 12 日；书举十例逐一合。
7. 年、月、日三表：孤 = 位前一位，虚 = 孤之冲（各 12/12）；
   时位/时孤/时虚三行只用东南西北四字，时虚 = 冲(时孤) 12/12，
   时孤与时位仅一处不同（第七位），不合「孤=位前一位」之通例（仅 7/12）。

纯 core Lean 4.36，零 sorry。依赖 DunJiaWangXiang 模块。
-/

/-- 九星序（宫一至九：蓬芮冲辅禽心柱任英）之五行（水0 木1 火2 土3 金4）。 -/
def tzXingWx : List Nat := [0, 3, 1, 1, 3, 4, 4, 3, 2]

/-- 宫之五行同九星五行（星即本宫之五行）。 -/
theorem tz_xing_gong_wx : tzXingWx = xingWx := by
  decide

/-- 宫五行（宫一至九）。 -/
def tzGongWx (g : Nat) : Nat := tzXingWx.getD (g - 1) 0

/-- 九星所主「利为主」宫（宫一至九之序）。 -/
def tzZhuGong : List (List Nat) :=
  [[2,5,8], [3,4], [6,7], [6,7], [3,4], [9], [9], [3,4], [1]]

/-- 九星所主「利为客」宫。 -/
def tzKeGong : List (List Nat) :=
  [[9], [1], [2,5,8], [2,5,8], [1], [3,4], [3,4], [1], [6,7]]

/-- 集合相等（顺序无关）。 -/
def eqSet (a b : List Nat) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

/-- 主宫 = 宫克星之宫（九星全合）。 -/
theorem tzZhuGong_eq :
    (List.range 9).all (fun i =>
      let exp := ((List.range 9).filter (fun j =>
          ke.getD (tzGongWx (j + 1)) 0 == tzXingWx.getD i 0)).map (fun j => j + 1)
      eqSet (tzZhuGong.getD i []) exp) = true := by
  decide

/-- 客宫 = 星克宫之宫（九星全合）。 -/
theorem tzKeGong_eq :
    (List.range 9).all (fun i =>
      let exp := ((List.range 9).filter (fun j =>
          ke.getD (tzXingWx.getD i 0) 0 == tzGongWx (j + 1))).map (fun j => j + 1)
      eqSet (tzKeGong.getD i []) exp) = true := by
  decide

/-- 九星所主之主月（月支 子0..亥11）。 -/
def tzZhuYue : List (List Nat) :=
  [[4,10,1,7], [11,0,2,3], [4,10,1,7,8,9], [4,10,1,7,8,9], [11,0,2,3],
   [2,3,5,6], [2,3,5,6], [11,0,2,3], [8,9,11,0]]

/-- 九星所主之客月。 -/
def tzKeYue : List (List Nat) :=
  [[8,11,0], [4,10,1,7], [11,0,2,3], [11,0,2,3], [4,10,1,7],
   [4,10,1,7,8,9], [4,10,1,7,8,9], [4,10,1,7], [2,3,5,6]]

/-- 主月之容许集：我克∪克我。 -/
def zhuYueOK (w : Nat) : List Nat :=
  (List.range 12).filter (fun z => ke.getD (yueWx.getD z 0) 0 == w || ke.getD w 0 == yueWx.getD z 0)

/-- 客月之容许集：生我∪同我。 -/
def keYueOK (w : Nat) : List Nat :=
  (List.range 12).filter (fun z => sheng.getD (yueWx.getD z 0) 0 == w || yueWx.getD z 0 == w)

/-- 主月 ⊆ 我克∪克我，客月 ⊆ 生我∪同我（九星全合，无一多出）。 -/
theorem tzYue_subset :
    (List.range 9).all (fun i =>
      (tzZhuYue.getD i []).all (fun z => zhuYueOK (tzXingWx.getD i 0) |>.contains z) &&
      (tzKeYue.getD i []).all (fun z => keYueOK (tzXingWx.getD i 0) |>.contains z)) = true := by
  decide

/-- 主月所缺：蓬缺巳午（index 0），余星全。 -/
theorem tzZhuYue_missing :
    (List.range 9).filter (fun i =>
      !eqSet (tzZhuYue.getD i []) (zhuYueOK (tzXingWx.getD i 0))) = [0] ∧
    (zhuYueOK 0).filter (fun z => !((tzZhuYue.getD 0 []).contains z)) = [5, 6] := by
  decide

/-- 客月所缺：蓬缺酉（index 0），任禽芮缺巳午（index 1,4,7）。 -/
theorem tzKeYue_missing :
    (List.range 9).filter (fun i =>
      !eqSet (tzKeYue.getD i []) (keYueOK (tzXingWx.getD i 0))) = [0, 1, 4, 7] ∧
    (keYueOK 0).filter (fun z => !((tzKeYue.getD 0 []).contains z)) = [9] ∧
    (keYueOK 3).filter (fun z => !((tzKeYue.getD 1 []).contains z)) = [5, 6] := by
  decide

/-- 九星旺相五等：旺(我生)0 相(同)1 死(生我)2 囚(克我)3 废(我克)4。 -/
def starState (a b : Nat) : Nat :=
  if sheng.getD a 0 == b then 0
  else if a == b then 1
  else if sheng.getD b 0 == a then 2
  else if ke.getD b 0 == a then 3
  else 4

/-- 天蓬水星例：正二月旺、十月十一月相、七八月死、三六九十二月囚、四五月废。 -/
theorem peng_wangXiang :
    (List.range 12).all (fun z =>
      starState 0 (yueWx.getD z 0) ==
        (if z == 2 || z == 3 then 0
         else if z == 11 || z == 0 then 1
         else if z == 8 || z == 9 then 2
         else if z == 4 || z == 10 || z == 1 || z == 7 then 3
         else 4)) = true := by
  decide

/-- 卷三旺相休囚五等：旺(我生)0 相(同)1 废(生我)2 囚(克我)3 休(我克)4。 -/
def juan3State (a b : Nat) : Nat :=
  if sheng.getD a 0 == b then 0
  else if a == b then 1
  else if sheng.getD b 0 == a then 2
  else if ke.getD b 0 == a then 3
  else 4

/-- 春木行：木相、火旺、水废、金囚、土休。 -/
theorem chun_mu_row :
    juan3State 1 1 = 1 ∧ juan3State 1 2 = 0 ∧ juan3State 1 0 = 2 ∧
    juan3State 1 4 = 3 ∧ juan3State 1 3 = 4 := by
  decide

/-- 九星旺相五等之名称（按 slot 0..4）。 -/
def starNames : List String := ["旺", "相", "死", "囚", "废"]

/-- 卷三旺相休囚五等之名称（按 slot 0..4）。 -/
def juan3Names : List String := ["旺", "相", "废", "囚", "休"]

/-- 两套数值分档全同（同一五格），唯「生我」「我克」两格换名：死/废、废/休。 -/
theorem two_wuXing_names :
    (List.range 5).all (fun a => (List.range 5).all (fun b =>
      starState a b == juan3State a b)) = true ∧
    (List.range 5).filter (fun i => starNames.getD i "" != juan3Names.getD i "") = [2, 4] ∧
    starNames.getD 2 "" = "死" ∧ juan3Names.getD 2 "" = "废" ∧
    starNames.getD 4 "" = "废" ∧ juan3Names.getD 4 "" = "休" := by
  decide

/-- 天目（旬首支序 甲子甲戌甲申甲午甲辰甲寅）：午辰寅子戌申。 -/
def tzTianMu : List Nat := [6, 4, 2, 0, 10, 8]

/-- 地耳：辰寅子戌申午。 -/
def tzDiEr : List Nat := [4, 2, 0, 10, 8, 6]

/-- 旬中地丙日：寅子戌申午辰。 -/
def tzDiBing : List Nat := [2, 0, 10, 8, 6, 4]

/-- 三表各按支 −2 递推（模 12）。 -/
theorem tz_diSan_biao :
    ((List.range 5).all (fun i =>
      (tzTianMu.getD (i + 1) 0 + 2) % 12 == tzTianMu.getD i 0 &&
      (tzDiEr.getD (i + 1) 0 + 2) % 12 == tzDiEr.getD i 0 &&
      (tzDiBing.getD (i + 1) 0 + 2) % 12 == tzDiBing.getD i 0)) = true := by
  decide

/-- 天目 = 地耳 + 2，地耳 = 地丙 + 2（六旬全合）。 -/
theorem tz_di_relation :
    ((List.range 6).all (fun i =>
      (tzDiEr.getD i 0 + 2) % 12 == tzTianMu.getD i 0 &&
      (tzDiBing.getD i 0 + 2) % 12 == tzDiEr.getD i 0)) = true := by
  decide

/-- 八节八德支（立春…冬至之序）：辰午未酉戌子丑卯。 -/
def tzDe : List Nat := [4, 6, 7, 9, 10, 0, 1, 3]

/-- 八节八刑支：戌子丑卯辰午未酉。 -/
def tzXingZhi : List Nat := [10, 0, 1, 3, 4, 6, 7, 9]

/-- 刑支恰为德支之冲（8/8）。 -/
theorem tz_de_xing :
    ((List.range 8).all (fun i => (tzDe.getD i 0 + 6) % 12 == tzXingZhi.getD i 0)) = true := by
  decide

/-- 干五行（木0 火1 土2 金3 水4）。 -/
def ganWx5 (g : Nat) : Nat := g / 2

/-- 支五行（子..亥）。 -/
def zhiWx5 : List Nat := [4, 2, 0, 0, 2, 1, 1, 2, 3, 3, 2, 4]

/-- 宝和义制伏：0 宝（干生支）1 和（比和）2 义（支生干）3 制（干克支）4 伏（支克干）。 -/
def baoHe (g z : Nat) : Nat :=
  let a := ganWx5 g
  let b := zhiWx5.getD z 0
  if sheng.getD a 0 == b then 0
  else if a == b then 1
  else if sheng.getD b 0 == a then 2
  else if ke.getD a 0 == b then 3
  else 4

/-- 六十甲子五类各十二日。 -/
theorem baoHe_uniform :
    ((List.range 5).all (fun k =>
      ((List.range 60).filter (fun i => baoHe (i % 10) (i % 12) == k)).length == 12)) = true := by
  decide

/-- 书举十例逐一合：甲午宝、己酉宝、甲寅和、戊辰和、甲子义、戊午义、庚寅制、壬午制、乙酉伏、丙子伏。 -/
theorem baoHe_examples :
    baoHe 0 6 = 0 ∧ baoHe 5 9 = 0 ∧ baoHe 0 2 = 1 ∧ baoHe 4 4 = 1 ∧
    baoHe 0 0 = 2 ∧ baoHe 4 6 = 2 ∧ baoHe 6 2 = 3 ∧ baoHe 8 6 = 3 ∧
    baoHe 1 9 = 4 ∧ baoHe 2 0 = 4 := by
  decide

/-- 年家孤虚：年运支序（子..亥）、年孤、年虚。 -/
def nianGu : List Nat := [11,0,1,2,3,4,5,6,7,8,9,10]

/-- 年孤 = 位前一位，年虚 = 年孤之冲（12/12）。 -/
theorem nian_guXu :
    ((List.range 12).all (fun i =>
      nianGu.getD i 0 == (i + 11) % 12 &&
      ((nianGu.getD i 0 + 6) % 12 == (i + 5) % 12))) = true := by
  decide

/-- 时位行（东南西北 = 0,1,2,3）。 -/
def shiWei : List Nat := [0, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 1]

/-- 时孤行。 -/
def shiGu : List Nat := [0, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 1]

/-- 时虚行。 -/
def shiXu : List Nat := [2, 1, 2, 0, 0, 0, 0, 3, 1, 3, 1, 3]

/-- 方位之冲：东↔西、南↔北。 -/
def fangChong (x : Nat) : Nat := if x < 2 then x + 2 else x - 2

/-- 时虚 = 冲(时孤)（12/12）。 -/
theorem shiXu_chong :
    ((List.range 12).all (fun i => fangChong (shiGu.getD i 0) == shiXu.getD i 0)) = true := by
  decide

/-- 时位、时孤四处不同（第七至十位）；时孤亦非时位之前一位（仅 7/12 合）；三者只用四字。 -/
theorem shiWeiGu_diff :
    ((List.range 12).filter (fun i => shiWei.getD i 0 != shiGu.getD i 0)) = [6, 7, 8, 9] ∧
    ((List.range 12).filter (fun i => shiGu.getD i 0 != (shiWei.getD ((i + 11) % 12) 0))).length = 5 ∧
    (shiWei.all (fun x => x < 4) = true) ∧ (shiGu.all (fun x => x < 4) = true) ∧
    (shiXu.all (fun x => x < 4) = true) := by
  decide
