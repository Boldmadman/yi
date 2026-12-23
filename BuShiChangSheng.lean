/-
  BuShiChangSheng.lean · 《卜筮正宗》长生十二宫 · 禄 · 马 · 贵人
  底本：启蒙节要「长生掌诀」「禄马羊刃歌」「贵人歌诀」；04 十八论「绝处逢生论第十六」

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死（地支码 0 子 … 11 亥；五行码 0 金 1 木 2 水 3 火 4 土）：
  ① 长生十二宫：长生、沐浴、冠带、临官、帝旺、衰、病、死、墓、绝、胎、养，顺行；
     五行长生：火在寅、金在巳、水土在申、木在亥（书「火长生在寅…木长生在亥」）；
  ② 墓、绝与 04「绝处逢生论」相合：金墓丑绝寅、木墓未绝申、水土墓辰绝巳、火墓戌绝亥；
  ③ 禄：「甲禄在寅乙禄卯，丙戊在巳丁己午，庚禄在申辛禄酉，壬禄在亥癸禄子」；
  ④ 马：申子辰马居寅、寅午戌马居申、巳酉丑马居亥、亥卯未马居巳——
     即三合局首支（长生支）之冲；
  ⑤ 贵人：「甲戊庚兼牛羊，乙己鼠猴乡，丙丁猪鸡位，壬癸兔蛇藏，六辛逢马虎」；
  ⑥ 羊刃：书歌题「禄马羊刃歌」而正文无羊刃条目，只列禄、马二表，故本模块不立羊刃，
     记作书缺。
-/

namespace BuShiChangSheng

/-- 五行码：0 金，1 木，2 水，3 火，4 土。 -/
def shengWu : Nat → String
  | 0 => "金" | 1 => "木" | 2 => "水" | 3 => "火" | 4 => "土" | _ => ""

/-- 十二宫名（0 长生 … 11 养）。 -/
def gongName : Nat → String
  | 0 => "长生" | 1 => "沐浴" | 2 => "冠带" | 3 => "临官" | 4 => "帝旺" | 5 => "衰"
  | 6 => "病" | 7 => "死" | 8 => "墓" | 9 => "绝" | 10 => "胎" | 11 => "养" | _ => ""

/-- 五行长生位：金巳(5)、木亥(11)、水申(8)、火寅(2)、土申(8，水土同宫)。 -/
def changShengStart : Nat → Nat
  | 0 => 5 | 1 => 11 | 2 => 8 | 3 => 2 | 4 => 8 | _ => 99

/-- 某五行某地支所值之宫（0..11）：自长生位顺数。 -/
def gongOf (w b : Nat) : Nat := (b + 12 - changShengStart w) % 12

/-- 五行长生位与书相合：火寅、金巳、水土申、木亥。 -/
theorem changSheng_table :
    [changShengStart 3, changShengStart 0, changShengStart 2, changShengStart 4, changShengStart 1]
      = [2, 5, 8, 8, 11] := by decide

/-- 十二宫顺行：同五行内支进一位，宫进一位。 -/
theorem gong_walk :
    (List.range 5).all (fun w => (List.range 12).all (fun b =>
      gongOf w ((b + 1) % 12) == (gongOf w b + 1) % 12)) = true := by decide

/-- 墓、绝与 04「绝处逢生论」相合：金墓丑绝寅、木墓未绝申、水土墓辰绝巳、火墓戌绝亥。 -/
theorem mu_jue :
    [gongOf 0 1, gongOf 0 2, gongOf 1 7, gongOf 1 8, gongOf 2 4, gongOf 2 5,
     gongOf 4 4, gongOf 4 5, gongOf 3 10, gongOf 3 11] = [8, 9, 8, 9, 8, 9, 8, 9, 8, 9] := by decide

/-- 每行十二宫恰遍历十二位（各宫一宫一支，无重无漏）。 -/
theorem gong_bijection :
    (List.range 5).all (fun w =>
      (List.range 12).all (fun k => (List.range 12).countP (fun b => gongOf w b == k) == 1)) = true := by decide

/-! ### 禄 -/

/-- 十干禄位：甲寅(2) 乙卯(3) 丙巳(5) 丁午(6) 戊巳(5) 己午(6) 庚申(8) 辛酉(9) 壬亥(11) 癸子(0)。 -/
def lu : List Nat := [2, 3, 5, 6, 5, 6, 8, 9, 11, 0]

/-- 禄表与书「禄马羊刃歌」相合。 -/
theorem lu_table :
    lu = [2, 3, 5, 6, 5, 6, 8, 9, 11, 0] := by decide

/-- 木火金水四行之干，禄即本行临官位（第 3 宫）：甲木寅、丙火巳、庚金申、壬水亥；
    土干戊己寄火，禄在巳午（非土之临官），故书另列。 -/
theorem lu_linGuan :
    gongOf 1 (lu.getD 0 0) == 3 &&    -- 甲 木 寅 临官
    gongOf 3 (lu.getD 2 0) == 3 &&    -- 丙 火 巳 临官
    gongOf 0 (lu.getD 6 0) == 3 &&    -- 庚 金 申 临官
    gongOf 2 (lu.getD 8 0) == 3 := by decide  -- 壬 水 亥 临官

/-- 阴干之禄在阳干之禄的下一位（乙卯继甲寅、丁午继丙巳、己午继戊巳、辛酉继庚申、癸子继壬亥）。 -/
theorem lu_yin_yang :
    lu.getD 1 0 == (lu.getD 0 0 + 1) % 12 &&
    lu.getD 3 0 == (lu.getD 2 0 + 1) % 12 &&
    lu.getD 5 0 == (lu.getD 4 0 + 1) % 12 &&
    lu.getD 7 0 == (lu.getD 6 0 + 1) % 12 &&
    lu.getD 9 0 == (lu.getD 8 0 + 1) % 12 := by decide

/-! ### 马（驿马） -/

/-- 驿马：申子辰→寅、寅午戌→申、巳酉丑→亥、亥卯未→巳。
    按支码 mod 4 分组（三合局），取该局首支（长生支）+6。 -/
def groupHead : Nat → Nat
  | 0 => 8 | 4 => 8 | 8 => 8       -- 申子辰 → 首支申
  | 2 => 2 | 6 => 2 | 10 => 2      -- 寅午戌 → 首支寅
  | 5 => 5 | 9 => 5 | 1 => 5       -- 巳酉丑 → 首支巳
  | 11 => 11 | 3 => 11 | 7 => 11   -- 亥卯未 → 首支亥
  | _ => 99

/-- 驿马支：局首之冲。 -/
def ma (b : Nat) : Nat := (groupHead b + 6) % 12

/-- 驿马十二支表与书「马」行相合：子寅 丑亥 寅申 卯巳 辰寅 巳亥 午申 未巳 申寅 酉亥 戌申 亥巳。 -/
theorem ma_table :
    [ma 0, ma 1, ma 2, ma 3, ma 4, ma 5, ma 6, ma 7, ma 8, ma 9, ma 10, ma 11]
      = [2, 11, 8, 5, 2, 11, 8, 5, 2, 11, 8, 5] := by decide

/-- 马即三合局首支之冲：申子辰马寅、寅午戌马申、巳酉丑马亥、亥卯未马巳。 -/
theorem ma_sanHe :
    ma 8 == 2 && ma 0 == 2 && ma 4 == 2 &&
    ma 2 == 8 && ma 6 == 8 && ma 10 == 8 &&
    ma 5 == 11 && ma 9 == 11 && ma 1 == 11 &&
    ma 11 == 5 && ma 3 == 5 && ma 7 == 5 := by decide

/-! ### 贵人（天乙贵人） -/

/-- 十干贵人二支：甲戊庚丑未(1,7)、乙己子申(0,8)、丙丁亥酉(11,9)、壬癸卯巳(3,5)、辛午寅(6,2)。 -/
def guiRen : List (List Nat) :=
  [[1, 7], [0, 8], [11, 9], [11, 9], [1, 7], [0, 8], [1, 7], [6, 2], [3, 5], [3, 5]]

/-- 贵人表与书歌诀相合：甲戊庚牛羊、乙己鼠猴、丙丁猪鸡、壬癸兔蛇、辛马虎。 -/
theorem guiRen_table :
    guiRen = [[1, 7], [0, 8], [11, 9], [11, 9], [1, 7], [0, 8], [1, 7], [6, 2], [3, 5], [3, 5]] := by decide

/-- 十干贵人皆二支且互异；同组之干（甲戊庚、乙己、丙丁、壬癸）贵人相同，唯辛独一组。 -/
theorem guiRen_groups :
    guiRen.all (fun g => g.length == 2 && g.eraseDups.length == 2) &&
    guiRen.getD 0 [] == guiRen.getD 4 [] && guiRen.getD 0 [] == guiRen.getD 6 [] &&
    guiRen.getD 1 [] == guiRen.getD 5 [] &&
    guiRen.getD 2 [] == guiRen.getD 3 [] &&
    guiRen.getD 8 [] == guiRen.getD 9 [] := by decide

end BuShiChangSheng
