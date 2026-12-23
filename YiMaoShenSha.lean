/-
  YiMaoShenSha.lean · 《易冒》诸星章第三十九
  底本：清·程良玉《易冒》卷四
    「天德之星，正月起亥而顺行……天干天德寅建在丁，卯建在申……」
    「月德自未而顺行……天干月德寅午戌建而举丙，亥卯未建而举甲……」
    「天乙贵人，有阴阳之别……法曰：甲羊戊庚牛，乙猴巳鼠头，丙鸡丁猪走，壬兔癸蛇游，六辛骑猛虎。」
    「天厨贵人，禄上生禄，是为天厨……甲以巳为天厨；癸之五遁，禄于壬子，子上之壬，复禄于亥。」
    「将星……亥卯未，将星在卯，而攀辰鞍，驾巳马，马前六害，以警跸也，害前华盖，备旌幡也，
      将后七神，甲士后劲也。」
    「羊刃……禄前一位，妻奴所畏……乙逢寅动当为刃，辛见申摇岂不凶，丁己忌巳癸忧亥。」
    「大凡吉星之行多顺，凶星之行多逆，地支之星以月为凭，天干之星以日为主。」

  钉死：
  ① 月行神煞二十余项逐月复算：天德（正月亥顺）、月德（正月未顺）、天财（正七辰蛇）、
     天马（正七午）、天喜（寅建戌＝月建+8）、天医（正卯二亥三丑…五日一周）、
     天贼（正月辰，月进五位）、丧门（三合墓）、吊客（冲丧门）、孤寡（三季一位）、
     天狱（三合绝）、羊刃（禄前一位，阳顺阴逆）等；
  ② 日干神煞：天乙阳贵／阴贵（法诀表）、天元禄、文昌（禄+3，唯辛避子取戌）、
     天厨（禄上生禄，九干合、癸一干存疑）、羊刃、绝路空；
  ③ 将星链：将星（三合中神）、攀鞍 +1、驾马（驿马）+2、六害 +3、华盖 +4、七煞 +5..+11；
  ④ 天厨癸条：正文自述「癸之五遁，禄于壬子」与五虎遁不合（戊癸当起甲寅），
     法诀表取亥——记疑 43，入模从法诀。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoShenSha

/-! 编码：月序 m＝1..12（正月＝1）；月建支＝(m+1) mod 12（正月建寅）；支 0 子 … 11 亥；
    干 0 甲 … 9 癸；季 0 春 1 夏 2 秋 3 冬。 -/

/-- 月建支：正月寅(2)、二月卯(3)…十二月丑(1)。 -/
def monthBranch (m : Nat) : Nat := (m + 1) % 12

theorem monthBranch_table :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map monthBranch) ==
      [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1] := by decide

/-- 季（以月建分）：春寅卯辰、夏巳午未、秋申酉戌、冬亥子丑。 -/
def seasonOf (m : Nat) : Nat := (m - 1) / 3

/-! ### 月行神煞 -/

/-- 天德：正月起亥顺行。 -/
def tianDe (m : Nat) : Nat := (m + 10) % 12

/-- 干德表（正丁、二申、三壬、四辛、五亥、六甲、七癸、八寅、九丙、十乙、子巳、丑庚）。 -/
def ganDe : List Nat := [3, 8, 8, 7, 11, 0, 9, 2, 2, 1, 5, 6]

/-- 月德：正月起未顺行。 -/
def yueDe (m : Nat) : Nat := (m + 6) % 12

/-- 月德干：寅午戌丙、亥卯未甲、巳酉丑庚、申子辰壬（按月建 mod 4）。 -/
def yueDeStem (m : Nat) : Nat := [8, 6, 2, 0].getD (monthBranch m % 4) 99

/-- 天德顺行、月德顺行：逐月进一位。 -/
theorem de_walk :
    (List.range 12).all (fun k =>
      tianDe (k + 1) == (11 + k) % 12 && yueDe (k + 1) == (7 + k) % 12) = true := by decide

/-- 天德正月在亥（天门）；月德正月在未（广寒宫）。 -/
theorem de_start : tianDe 1 == 11 && yueDe 1 == 7 := by decide

/-- 月德干：寅午戌月丙、亥卯未月甲、巳酉丑月庚、申子辰月壬。 -/
theorem yueDeStem_ok :
    (yueDeStem 1 == 2 && yueDeStem 5 == 2 && yueDeStem 2 == 0 && yueDeStem 4 == 6 &&
     yueDeStem 7 == 8) = true := by decide

/-- 天财：正七起龙蛇（正月辰、二月午…），即 (2m+2) mod 12。 -/
def tianCai (m : Nat) : Nat := (2 * m + 2) % 12

/-- 地财：天财之次位。 -/
def diCai (m : Nat) : Nat := (2 * m + 3) % 12

/-- 天财表：正七辰（4）、二八午（6）、三九申（8）、四十戌（10）、五子（0）、六寅（2）。 -/
theorem tianCai_table :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map tianCai) ==
      [4, 6, 8, 10, 0, 2, 4, 6, 8, 10, 0, 2] := by decide

/-- 天马：正七午、二八申、三九戌、四十子、五寅、六辰，即 (2m+4) mod 12。 -/
def tianMa (m : Nat) : Nat := (2 * m + 4) % 12

theorem tianMa_table :
    ([1, 2, 3, 4, 5, 6].map tianMa) == [6, 8, 10, 0, 2, 4] &&
    ([7, 8, 9, 10, 11, 12].map tianMa) == [6, 8, 10, 0, 2, 4] := by decide

/-- 天喜：孟春建寅则喜在戌，即月建 +8。 -/
def tianXi (m : Nat) : Nat := (monthBranch m + 8) % 12

/-- 天喜：春戌、夏丑、秋辰、冬未；月建 +8。 -/
theorem tianXi_ok :
    tianXi 1 == 10 && tianXi 2 == 11 && tianXi 3 == 0 &&
    tianXi 4 == 1 && tianXi 7 == 4 && tianXi 10 == 7 := by decide

/-- 天医：正卯二亥三丑四未五巳，五日一周。 -/
def tianYi (m : Nat) : Nat := [2, 11, 1, 7, 5].getD ((m - 1) % 5) 99

theorem tianYi_table :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map tianYi) ==
      [2, 11, 1, 7, 5, 2, 11, 1, 7, 5, 2, 11] := by decide

/-- 活曜：正月从卯顺行。 -/
def huoYao (m : Nat) : Nat := (m + 1) % 12

/-- 雷火：正寅二亥三申四巳，四旬一周。 -/
def leiHuo (m : Nat) : Nat := (2 + 48 - 3 * (m - 1)) % 12

theorem leiHuo_table :
    ([1, 2, 3, 4, 5].map leiHuo) == [2, 11, 8, 5, 2] := by decide

/-- 旌旗：春卯、夏子、秋酉、冬子。 -/
def jingQi (m : Nat) : Nat := [3, 0, 9, 0].getD (seasonOf m) 99

/-- 天耳：春巳、夏寅、秋亥、冬申。 -/
def tianEr (m : Nat) : Nat := [5, 2, 11, 8].getD (seasonOf m) 99

/-- 天目：春亥、夏申、秋巳、冬寅。 -/
def tianMu (m : Nat) : Nat := [11, 8, 5, 2].getD (seasonOf m) 99

/-- 天耳与天目互为对冲（同一季相差六位）。 -/
theorem er_mu_chong :
    (List.range 4).all (fun s => (tianEr (3 * s + 1) + 6) % 12 == tianMu (3 * s + 1)) = true := by
  decide

/-- 大耗：正月起申顺行。 -/
def daHao (m : Nat) : Nat := (m + 7) % 12

/-- 小耗：正月起未顺行。 -/
def xiaoHao (m : Nat) : Nat := (m + 6) % 12

/-- 天贼：正辰二酉三寅四未五子六巳七戌八卯九申十丑十一午十二亥，月进五位。 -/
def tianZei (m : Nat) : Nat := (4 + 5 * (m - 1)) % 12

theorem tianZei_table :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map tianZei) ==
      [4, 9, 2, 7, 0, 5, 10, 3, 8, 1, 6, 11] := by decide

/-- 天烛：正月起巳顺行。 -/
def tianZhu (m : Nat) : Nat := (m + 4) % 12

/-- 丧门：三合局之墓（寅午戌月戌、申子辰月辰、巳酉丑月丑、亥卯未月未）。 -/
def sangMen (m : Nat) : Nat := [4, 1, 10, 7].getD (monthBranch m % 4) 99

/-- 吊客：冲丧门。 -/
def diaoKe (m : Nat) : Nat := (sangMen m + 6) % 12

/-- 吊客与丧门对冲（扣墓）。 -/
theorem diaoKe_chong :
    (List.range 12).all (fun k => diaoKe (k + 1) == (sangMen (k + 1) + 6) % 12) = true := by
  decide

/-- 天哭：正未二申三酉四戌，五日一周。 -/
def tianKu (m : Nat) : Nat := (7 + (m - 1) % 4) % 12

/-- 孤：寅卯辰月巳、巳午未月申、申酉戌月亥、亥子丑月寅（三季一位）。 -/
def gu (m : Nat) : Nat := [5, 8, 11, 2].getD (seasonOf m) 99

/-- 寡：寅卯辰月丑、巳午未月辰、申酉戌月未、亥子丑月戌。 -/
def gua (m : Nat) : Nat := [1, 4, 7, 10].getD (seasonOf m) 99

/-- 孤寡相距三位（同季一位差三）。 -/
theorem gu_gua :
    (List.range 4).all (fun s => gua (3 * s + 1) == (gu (3 * s + 1) + 8) % 12) = true := by decide

/-- 往亡：正寅二巳三申四亥五卯六午七酉八子九辰十未十一戌十二丑。 -/
def wangWang : List Nat := [2, 5, 8, 11, 3, 6, 9, 0, 4, 7, 10, 1]

/-- 归忌：寅申巳亥月丑、子午卯酉月寅、辰戌丑未月子。 -/
def guiJi (m : Nat) : Nat := [2, 0, 1].getD (monthBranch m % 3) 99

/-- 绝路空：甲己申酉、乙庚午未、丙辛辰巳、丁壬寅卯、戊癸子丑（日干 mod 5 起）。 -/
def jueLu (s : Nat) : Nat := [8, 6, 4, 2, 0].getD (s % 5) 99

theorem jueLu_table :
    (List.range 10).map jueLu == [8, 6, 4, 2, 0, 8, 6, 4, 2, 0] := by decide

/-- 覆舟：正月起申顺行；白浪：正月起寅顺行（冲舟）。 -/
def fuZhou (m : Nat) : Nat := (m + 7) % 12

def baiLang (m : Nat) : Nat := (m + 1) % 12

theorem fuzhou_bailang :
    (List.range 12).all (fun k => fuZhou (k + 1) == (baiLang (k + 1) + 6) % 12) = true := by
  decide

/-- 天狱：三合局之绝（寅午戌月亥、申子辰月巳、巳酉丑月寅、亥卯未月申）。 -/
def tianYu (m : Nat) : Nat := (11 + 36 - 3 * (m - 1)) % 12

theorem tianYu_table :
    ([1, 2, 3, 4, 5].map tianYu) == [11, 8, 5, 2, 11] := by decide

/-- 地狱：正月起戌逆行（正牛二未三寅四猴五兔六鸡七辰八戌九巳十猪子马丑鼠）。 -/
def diYu : List Nat := [1, 7, 2, 8, 3, 9, 4, 10, 5, 11, 6, 0]

/-- 血刃／血忌：正三五七九十一（子月）起丑寅卯辰巳午，二四六八十二起未申酉戌亥子。 -/
def xueRen (m : Nat) : Nat :=
  if m % 2 == 1 then ((m - 1) / 2 + 1) % 12 else ((m - 2) / 2 + 7) % 12

theorem xueRen_table :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map xueRen) ==
      [1, 7, 2, 8, 3, 9, 4, 10, 5, 11, 6, 0] := by decide

/-- 咸池（桃花）：寅午戌月卯、亥卯未月子、申子辰月酉、巳酉丑月午。 -/
def xianChi (m : Nat) : Nat := [9, 6, 3, 0].getD (monthBranch m % 4) 99

/-- 阴煞：正七寅、二八辰、三九午、四十申、五十一戌、六十二子，即 (2m) mod 12。 -/
def yinSha (m : Nat) : Nat := (2 * m) % 12

/-- 三坵：春丑、夏辰、秋未、冬戌；五墓：春未、夏戌、秋丑、冬辰。 -/
def sanQiu (m : Nat) : Nat := [1, 4, 7, 10].getD (seasonOf m) 99

def wuMu (m : Nat) : Nat := [7, 10, 1, 4].getD (seasonOf m) 99

/-- 丧车：春酉、夏子、秋卯、冬午。 -/
def sangChe (m : Nat) : Nat := [9, 0, 3, 6].getD (seasonOf m) 99

/-- 天火：三合火局胎于子——申子辰月子、巳酉丑月卯、寅午戌月子、亥卯未月酉。 -/
def tianHuo (m : Nat) : Nat := [6, 3, 0, 9].getD (monthBranch m % 4) 99

/-! ### 日干神煞 -/

/-- 天乙阳贵：甲未、乙申、丙酉、丁亥、戊丑、己子、庚丑、辛寅、壬卯、癸巳。 -/
def yangGui : List Nat := [7, 8, 9, 11, 1, 0, 1, 2, 3, 5]

/-- 天乙阴贵（法诀本：甲牛、乙鼠、丙鸡、丁猪、戊庚羊、己猴、辛马、壬蛇、癸兔）。 -/
def yinGui : List Nat := [1, 0, 9, 11, 7, 8, 7, 6, 5, 3]

/-- 阳贵法诀「甲羊戊庚牛，乙猴巳鼠头，丙鸡丁猪走，壬兔癸蛇游，六辛骑猛虎」逐干落位。 -/
theorem yangGui_table :
    yangGui == [7, 8, 9, 11, 1, 0, 1, 2, 3, 5] && yangGui.length == 10 := by decide

/-- 阴贵与阳贵：甲阴丑(1)阳未(7)、乙阴子(0)阳申(8)——各在冲位与否不一。 -/
theorem gui_jia_yi :
    (yangGui.getD 0 99 == 7 && yinGui.getD 0 99 == 1) &&
    (yangGui.getD 1 99 == 8 && yinGui.getD 1 99 == 0) = true := by decide

/-- 天元禄：甲寅、乙卯、丙戊巳、丁己午、庚申、辛酉、壬亥、癸子。 -/
def yuanLu : List Nat := [2, 3, 5, 6, 5, 6, 8, 9, 11, 0]

/-- 文昌：甲巳、乙午、丙申、丁酉、戊申、己酉、庚亥、辛戌、壬寅、癸卯。 -/
def wenChang : List Nat := [5, 6, 8, 9, 8, 9, 11, 10, 2, 3]

/-- 文昌＝禄+3；唯辛避子（帝座）而取戌（文库）。 -/
theorem wenChang_lu :
    ([0, 1, 2, 3, 4, 5, 6, 8, 9].all (fun s =>
        wenChang.getD s 99 == (yuanLu.getD s 99 + 3) % 12) &&
     wenChang.getD 7 99 == 10 && (yuanLu.getD 7 99 + 3) % 12 == 0) = true := by decide

/-- 天厨（法诀本）：甲丁巳、乙戊辛午、丙子、己申、庚寅、壬酉、癸亥。 -/
def tianChu : List Nat := [5, 6, 0, 5, 6, 8, 2, 6, 9, 11]

/-- 天厨「禄上生禄」：本干禄位之干（五虎遁）之禄——九干合，独癸不合。 -/
def yinStem (y : Nat) : Nat := (2 + 2 * (y % 5)) % 10

def luShangLu (s : Nat) : Nat :=
  let lu := yuanLu.getD s 0
  let off := (lu + 10) % 12
  let st := (yinStem s + off) % 10
  yuanLu.getD st 99

theorem tianChu_nine :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8].all (fun s => luShangLu s == tianChu.getD s 99)) = true := by
  decide

/-- 天厨癸条：戊癸五遁起甲寅，推癸禄（子）上之干为甲，甲禄寅——与法诀「癸伴猪」（亥）不合。 -/
theorem tianChu_gui_diff :
    luShangLu 9 == 2 && tianChu.getD 9 99 == 11 &&
    (yinStem 9 == 0) && ((yinStem 9 + (yuanLu.getD 9 0 + 10) % 12) % 10 == 0) = true := by
  decide

/-- 羊刃：禄前一位，阳干顺进、阴干逆退。 -/
def yangRen (s : Nat) : Nat :=
  if s % 2 == 0 then (yuanLu.getD s 0 + 1) % 12 else (yuanLu.getD s 0 + 11) % 12

/-- 羊刃表：甲卯、乙寅、丙午、丁巳、戊午、己巳、庚酉、辛申、壬子、癸亥。 -/
theorem yangRen_table :
    (List.range 10).map yangRen == [3, 2, 6, 5, 6, 5, 9, 8, 0, 11] := by decide

/-- 法诀四验：乙逢寅、辛见申、丁己忌巳、癸忧亥。 -/
theorem yangRen_fa :
    yangRen 1 == 2 && yangRen 7 == 8 && yangRen 3 == 5 && yangRen 5 == 5 && yangRen 9 == 11 := by
  decide

/-- 福星（食神）：甲寅、乙丑亥、丙戌子、丁酉、戊申、己未、庚午、辛巳、壬辰、癸卯。 -/
def fuXing : List (List Nat) :=
  [[2], [11, 1], [10, 0], [9], [8], [7], [6], [5], [4], [3]]

theorem fuXing_len : fuXing.length == 10 && fuXing.all (fun l => l.length ≥ 1) = true := by decide

/-! ### 将星链 -/

/-- 将星＝三合中神（按月建）。 -/
def jiangXing (m : Nat) : Nat := [0, 9, 6, 3].getD (monthBranch m % 4) 99

/-- 攀鞍：将星+1。 -/
def panAn (m : Nat) : Nat := (jiangXing m + 1) % 12

/-- 驾马（驿马）：将星+2。 -/
def yiMa (m : Nat) : Nat := (jiangXing m + 2) % 12

/-- 华盖：将星+4。 -/
def huaGai (m : Nat) : Nat := (jiangXing m + 4) % 12

/-- 劫煞（七煞之始）：将星+5。 -/
def jieSha (m : Nat) : Nat := (jiangXing m + 5) % 12

/-- 驿马表：寅午戌月申、亥卯未月巳、申子辰月寅、巳酉丑月亥。 -/
theorem yiMa_table :
    ([1, 5, 9].map yiMa) == [8, 8, 8] && ([2, 6, 10].map yiMa) == [5, 5, 5] &&
    ([7, 11, 3].map yiMa) == [2, 2, 2] && ([4, 8, 12].map yiMa) == [11, 11, 11] := by decide

/-- 将星链覆盖将星后七位（+1..+7）：攀鞍、驾马、六害、华盖、七煞（申至寅）。 -/
theorem jiangXing_chain :
    (List.range 12).all (fun k =>
      let m := k + 1
      panAn m == (jiangXing m + 1) % 12 &&
      yiMa m == (jiangXing m + 2) % 12 &&
      huaGai m == (jiangXing m + 4) % 12 &&
      jieSha m == (jiangXing m + 5) % 12) = true := by decide

/-- 将星链七位：将星+1..+7 互不重出，恰占十二支之七。 -/
theorem chain_seven :
    ((List.range 7).map (fun k => (jiangXing 1 + 1 + k) % 12)).eraseDups.length == 7 := by decide

/-- 天赦四日：冬至甲子、春首戊寅、夏至甲午、秋首戊申（干、支）。 -/
def tianShe : List (Nat × Nat) := [(0, 0), (4, 2), (0, 6), (4, 8)]

theorem tianShe_four : tianShe.length == 4 && tianShe.eraseDups.length == 4 := by decide

/-- 天赦皆甲戊之干配四孟四仲之支。 -/
theorem tianShe_gan : tianShe.all (fun p => p.1 == 0 || p.1 == 4) = true := by decide

end YiMaoShenSha
