/-
  BuShiLiuShou.lean · 《卜筮正宗》六兽（六神）起例
  底本：启蒙节要「六兽歌」及其下「六神辨象」六条主事

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死：
  ① 六兽序：青龙、朱雀、勾陈、螣蛇、白虎、玄武（码 0..5）；
  ② 起例（据起卦日干）：「甲乙起青龙，丙丁起朱雀，戊日起勾陈，己日起螣蛇，
     庚辛起白虎，壬癸起玄武」；
  ③ 由初爻装至上爻，六位一周，故任一日干所得六爻六兽恰为六兽各一（排列）；
  ④ 书附「甲乙日例」「丙丁日例」两式，本模块以之为锚核验。
-/

namespace BuShiLiuShou

/-- 六兽码：0 青龙，1 朱雀，2 勾陈，3 螣蛇，4 白虎，5 玄武。 -/
def godName : Nat → String
  | 0 => "青龙" | 1 => "朱雀" | 2 => "勾陈"
  | 3 => "螣蛇" | 4 => "白虎" | 5 => "玄武" | _ => ""

/-- 日干起例：甲0 乙1 丙2 丁3 戊4 己5 庚6 辛7 壬8 癸9 → 初爻所起之兽。 -/
def startGod : Nat → Nat
  | 0 => 0   -- 甲 起青龙
  | 1 => 0   -- 乙 起青龙
  | 2 => 1   -- 丙 起朱雀
  | 3 => 1   -- 丁 起朱雀
  | 4 => 2   -- 戊 起勾陈
  | 5 => 3   -- 己 起螣蛇
  | 6 => 4   -- 庚 起白虎
  | 7 => 4   -- 辛 起白虎
  | 8 => 5   -- 壬 起玄武
  | 9 => 5   -- 癸 起玄武
  | _ => 9

/-- 六爻六兽（自初爻至上爻）：初爻起 startGod，逐爻进一位，周而复始。 -/
def liuShou (stem : Nat) : List Nat :=
  (List.range 6).map (fun i => (startGod stem + i) % 6)

/-- 起例与歌诀相合：甲乙青龙、丙丁朱雀、戊勾陈、己螣蛇、庚辛白虎、壬癸玄武。 -/
theorem startGod_table :
    [startGod 0, startGod 1, startGod 2, startGod 3, startGod 4,
     startGod 5, startGod 6, startGod 7, startGod 8, startGod 9]
      = [0, 0, 1, 1, 2, 3, 4, 4, 5, 5] := by decide

/-- 书附「甲乙日例」：六爻至初爻 玄武 白虎 螣蛇 勾陈 朱雀 青龙（初→上即 青龙…玄武）。 -/
theorem jiaYi_example :
    liuShou 0 = [0, 1, 2, 3, 4, 5] ∧ liuShou 1 = [0, 1, 2, 3, 4, 5] := by decide

/-- 书附「丙丁日例」：六爻至初爻 青龙 玄武 白虎 螣蛇 勾陈 朱雀（初→上即 朱雀…青龙）。 -/
theorem bingDing_example :
    liuShou 2 = [1, 2, 3, 4, 5, 0] ∧ liuShou 3 = [1, 2, 3, 4, 5, 0] := by decide

/-- 任一日干，六爻六兽恰为六兽各一（排列，无重无漏）。 -/
theorem liuShou_perm :
    (List.range 10).all (fun s =>
      [0, 1, 2, 3, 4, 5].all (fun k => (liuShou s).count k == 1)) = true := by decide

/-- 相邻两日干同起者成对：甲乙、丙丁、庚辛、壬癸同起，唯戊己各起一兽。 -/
theorem startGod_pairs :
    startGod 0 == startGod 1 && startGod 2 == startGod 3 &&
    startGod 6 == startGod 7 && startGod 8 == startGod 9 &&
    startGod 4 != startGod 5 := by decide

/-! ### 六神主事（书出六条，摘要） -/

/-- 六神主事关键词（依书「六神辨象」总述六条，非三十格细表）。 -/
def godDomain : List String :=
  ["青龙：正义忠直，清高不俗，正配之偶，又主喜庆财帛福禄吉祥",
   "朱雀：口舌邮汇，火光飞行，快捷",
   "勾陈：田土勾绊，纠缠吸引，牵制迟滞，又主诚实",
   "螣蛇：惊疑怪异，梦寐阴私，阴德阴灵",
   "白虎：痛苦血光，流血损伤，开刀刀剑枪伤，疾病死亡丧事考服煞气",
   "玄武：盗贼鼠蛇，淫乱娱乐过度，赌博邪淫，欺骗虚伪色情"]

/-- 主事六条与六兽一一对应。 -/
theorem godDomain_len : godDomain.length = 6 := by decide

end BuShiLiuShou
