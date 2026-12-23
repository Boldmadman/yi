import DunJiaJu
import DunJiaZhiFu

/-!
# 奇门遁甲统宗 · 七十二局歌、九星值符图、八节旺相与三元定局

《奇门遁甲统宗》卷一：
「冬至惊蜇一七四，夏至白露九三六，小寒二八五相随，小暑八二五之间。
  大寒春分三九六，大暑秋分七一四，芒种六三九是仪，立秋二五八循环。
  谷雨小满五二八，霜降小雪五八二，立春八五二相宜，大雪四七一相关。
  清明立夏四一七，处暑排来一四七，雨水九六三为奇，立冬寒露六九三。」
「八节应八门旺相：冬至：休门旺，生门绝，伤门胎，杜门沐，景门死，死门囚，
  惊门休，开门废。立春生门旺，春分伤门旺，立夏杜门旺，夏至景门旺，
  立秋死门旺，秋分惊门旺，立冬开门旺，冬至周而复始。」
「定三元法：……符头所临之支值子午卯酉则为上元；值寅申巳亥则为中元；
  值辰戌丑未则为下元。」
「附日奇门起例：……子午日用二局，丑未日用六局，寅申日用一局，卯酉日用八局，
  辰戌日用四局，巳亥日用九局。……甲子日天蓬起艮八宫……一日顺移；
  甲子日休门起坎一，三日顺转一宫，不入中五。」

钉死命题：
1. 局歌 24 条三元局数与《奇门枢要》七十二局表逐项相同（24/24）。
2. 九星值符图、八门值使图与《遁甲演义》星门配宫表逐项相同。
3. 八节旺相是一个纯循环移位：节 i 门 j 之状态 = 基准[(j−i) mod 8]，
   基准恰为冬至行（旺绝胎沐死囚休废），且逐节「旺」门前移一位。
4. 八节旺相之门序（休生伤杜景死惊开）之八门本宫恰是转盘环 [1,8,3,4,9,2,7,6]。
5. 定三元：符头支序 = 子+5k (mod 12)；其支组（四仲/四孟/四季）恰按上中下循环，
   即符头支模 3 的余数唯一决定三元。
6. 日奇门：局数只依日支（子午同局……），休门三日一宫走「去中五环」，
   天蓬一日一宫走九宫飞；书举前十五日逐一吻合。

纯 core Lean 4.36，零 sorry。依赖 DunJiaZhiFu 模块。
-/

/-- 统宗七十二局歌：(上元，中元，下元)，冬至起二十四节气。 -/
def tzJu : List (Nat × Nat × Nat) :=
  [(1,7,4),(2,8,5),(3,9,6),(8,5,2),(9,6,3),(1,7,4),(3,9,6),(4,1,7),(5,2,8),(4,1,7),(5,2,8),(6,3,9),
   (9,3,6),(8,2,5),(7,1,4),(2,5,8),(1,4,7),(9,3,6),(7,1,4),(6,9,3),(5,8,2),(6,9,3),(5,8,2),(4,7,1)]

/-- 局歌与《奇门枢要》七十二局表逐项相同（24/24）。 -/
theorem tzJu_eq_juTable : tzJu = juTable := by
  decide

/-- 局歌与《遁甲演义》局表：唯小暑一条倒乙（演义作 8,5,2，统宗与枢要作 8,2,5）。 -/
theorem tzJu_vs_yanJu :
    ((List.range 24).filter (fun i => decide (tzJu.getD i (0,0,0) ≠ yanJu.getD i (0,0,0)))) = [13] := by
  decide

/-- 九星值符图（宫一至九）：蓬、芮、冲、辅、禽、心、柱、任、英。 -/
def tzXingNames : List String := ["蓬", "芮", "冲", "辅", "禽", "心", "柱", "任", "英"]

/-- 八门值使图（宫一至九，中五用死门）：休、死、伤、杜、死、开、惊、生、景。 -/
def tzMen : List String := ["休", "死", "伤", "杜", "死", "开", "惊", "生", "景"]

/-- 星门配宫与《遁甲演义》表逐项相同。 -/
theorem tz_xingMen_eq :
    ((List.range 9).all (fun i =>
      tzXingNames.getD i "" == xingName.getD (i + 1) "" &&
      tzMen.getD i "" == menOfGong.getD (i + 1) "")) = true := by
  decide

/-- 值符值使诀九句：宫→(星，门)。 -/
def tzJue : List (Nat × String × String) :=
  [(1,"蓬","休"), (2,"芮","死"), (3,"冲","伤"), (4,"辅","杜"), (5,"禽","死"),
   (6,"心","开"), (7,"柱","惊"), (8,"任","生"), (9,"英","景")]

/-- 诀与两图一致。 -/
theorem tzJue_eq :
    (tzJue.all fun p =>
      tzXingNames.getD (p.1 - 1) "" == p.2.1 && tzMen.getD (p.1 - 1) "" == p.2.2) = true := by
  decide

/-- 八节旺相之八门序（休生伤杜景死惊开）。 -/
def tzMen8 : List String := ["休", "生", "伤", "杜", "景", "死", "惊", "开"]

/-- 八门本宫（按上列门序）：休1 生8 伤3 杜4 景9 死2 惊7 开6。 -/
def tzMen8Home : List Nat := [1, 8, 3, 4, 9, 2, 7, 6]

/-- 八门本宫恰是转盘环。 -/
theorem tzMen8Home_eq_ring : tzMen8Home = ring := by
  decide

/-- 旺相五等基准（冬至行）：旺 绝 胎 沐 死 囚 休 废。 -/
def tzStages : List String := ["旺", "绝", "胎", "沐", "死", "囚", "休", "废"]

/-- 节 i（冬至为 0）门 j 之状态序号 = (j − i) mod 8。 -/
def tzStage (i j : Nat) : Nat := (j + 8 - i % 8) % 8

/-- 冬至行 = 基准：休旺、生绝、伤胎、杜沐、景死、死囚、惊休、开废。 -/
theorem tz_dongzhi_row :
    (List.range 8).map (fun j => tzStages.getD (tzStage 0 j) "") =
      ["旺", "绝", "胎", "沐", "死", "囚", "休", "废"] := by
  decide

/-- 逐节「旺」门前移一位：节 i 的第 i 门为旺（立春生门旺……立冬开门旺）。 -/
theorem tz_wang_shift :
    (List.range 8).all (fun i => tzStage i i == 0) = true := by
  decide

/-- 循环律：状态只依 (j−i) mod 8，八节八门共 64 格同出一式。 -/
theorem tz_stage_cyclic :
    (List.range 8).all (fun i => (List.range 8).all (fun j =>
      decide (tzStage i j = (j + 8 - i) % 8))) = true := by
  decide

/-- 符头十二支序：子巳戌卯申丑午亥辰酉寅未（0=子 … 11=亥）。 -/
def fuTouZhi : List Nat := [0, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7]

/-- 符头支序 = 子 + 5k (mod 12)。 -/
theorem fuTouZhi_seq : fuTouZhi = (List.range 12).map (fun k => (5 * k) % 12) := by
  decide

/-- 支组：四仲（子午卯酉）0 上元；四孟（寅申巳亥）1 中元；四季（辰戌丑未）2 下元。 -/
def zhiGroup (z : Nat) : Nat :=
  if z % 3 == 0 then 0 else if z % 3 == 2 then 1 else 2

/-- 定三元：第 k 个符头之元恰为 k mod 3（上中下循环）。 -/
theorem fuTou_yuan :
    (List.range 12).all (fun k => zhiGroup (fuTouZhi.getD k 0) == k % 3) = true := by
  decide

/-- 日奇门局数（日支 子..亥）：2,6,1,8,4,9,2,6,1,8,4,9。 -/
def riJu : List Nat := [2, 6, 1, 8, 4, 9, 2, 6, 1, 8, 4, 9]

/-- 局数只依日支、六冲同局（子午同局……）。 -/
theorem riJu_pairs :
    (List.range 6).all (fun i => riJu.getD i 0 == riJu.getD (i + 6) 0) = true := by
  decide

/-- 去中五环：九宫顺数不入中五。 -/
def tzRing5 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

/-- 日奇门休门宫：三日顺转一宫，走去中五环。 -/
def xiuGong (d : Nat) : Nat := tzRing5.getD ((d / 3) % 8) 0

/-- 书举前十五日休门：坎一、坤二、震三、巽四、乾六（三日一宫）。 -/
theorem xiuGong_first15 :
    (List.range 15).map xiuGong = [1,1,1,2,2,2,3,3,3,4,4,4,6,6,6] := by
  decide

/-- 日奇门天蓬宫：甲子日艮八起，一日顺移一宫（九宫飞）。 -/
def pengGong (d : Nat) : Nat := (8 + d - 1) % 9 + 1

/-- 天蓬一日一宫，甲子艮八、乙丑离九。 -/
theorem pengGong_two : pengGong 0 = 8 ∧ pengGong 1 = 9 ∧ pengGong 2 = 1 := by
  decide

/-- 年奇门三元局（甲子六十年）：上元阴遁一局、中元四局、下元七局。 -/
def nianJuYuan : List Nat := [1, 4, 7]

/-- 年奇门三元局等差 3，且一律阴遁（与月奇门同）。 -/
theorem nianJu_arith : nianJuYuan = [1, 4, 7] ∧ nianJuYuan.getD 1 0 = nianJuYuan.getD 0 0 + 3 ∧
    nianJuYuan.getD 2 0 = nianJuYuan.getD 0 0 + 6 := by
  decide
