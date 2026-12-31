/-!
# 阴基、阳宅风水资料 · 二十四山龙运山运起例与年表（材料之十七，p90–p94）

底本 p90–p92 起例、p92–p94 年表（1993–1997 五年，二十四山 × 龙运／山运）。

起例（原文）：以十天干配辰戌丑未四库论纳音；阳干（甲丙戊庚壬）与阴干（乙丁己辛癸）
各配某山，逐年顺排，五年一周（干进二位、支不变），周而复始。
每山各有「龙运」与「山运」两起：起年（1994／1996／1997）与起干支（甲辰、甲戌、乙丑、乙未四种）。

本轮读图所得钉死之事实：
1. 「其他各山依次推法」共 23 条，**丑山重出**一次，**缺子山、癸山**（二山只在前文举例中给出：
   子山龙运、山运皆 1997 甲辰；癸山龙运 1996 乙未、山运 1997 甲辰）。补齐后二十四山齐（`yjly_qili_24`）。
2. 起年只 1994／1996／1997 三种，地支只 辰戌丑未 四种（`yjly_qili_24`）。
3. 按起例复算 1993、1994 两年 24 山 × 2（龙／山）＝ 96 格，与影印读出者 **合 83 格、不合 13 格**
   （`yjly_match_count`），不合者逐格列名（`yjly_bad_list`）。
4. 年表自身亦不相接：丙山龙运 93 作「癸丑」而 94 作「甲戌」（支变）、卯山与艮山山运 93「乙未」而
   94「辛未」（干跳四位，非五年周之次），书影如此（`yjly_tab_inconsistent`）。
5. 故起例与年表两存，不能以一套起例统一复算；本模块只钉死「起例 24 条」「读出 96 格」与比勘结果。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace YinJiLongYun

/-- 十天干。 -/
def yjlyGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 二十四山（自壬起）。 -/
def yjlyShan : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 起例：山、龙运起年、龙运起干支、山运起年、山运起干支（p90–p92 读出；子、癸取前文举例）。 -/
def yjlyQiLi : List (String × Nat × String × Nat × String) :=
  [("壬",1997,"甲辰",1994,"甲戌"),("子",1997,"甲辰",1997,"甲辰"),("癸",1996,"乙未",1997,"甲辰"),
   ("丑",1994,"乙丑",1997,"甲辰"),("艮",1994,"甲戌",1996,"乙未"),("寅",1994,"乙未",1997,"甲辰"),
   ("甲",1996,"乙未",1997,"甲辰"),("卯",1994,"甲戌",1996,"乙未"),("乙",1994,"甲戌",1994,"甲戌"),
   ("辰",1994,"甲戌",1997,"甲戌"),("巽",1994,"甲戌",1997,"甲辰"),("巳",1994,"乙未",1996,"乙未"),
   ("丙",1994,"甲戌",1994,"甲戌"),("午",1994,"甲戌",1994,"甲戌"),("丁",1994,"乙丑",1997,"乙丑"),
   ("未",1994,"乙丑",1997,"甲辰"),("坤",1994,"乙丑",1997,"甲辰"),("申",1994,"乙丑",1997,"甲辰"),
   ("庚",1994,"乙丑",1997,"甲辰"),("酉",1997,"甲辰",1997,"乙未"),("辛",1997,"甲辰",1997,"甲戌"),
   ("戌",1994,"甲戌",1997,"甲辰"),("乾",1994,"乙丑",1994,"乙丑"),("亥",1996,"乙未",1994,"乙丑")]

/-- 起例条之取项：龙运起年、龙运起干支、山运起年、山运起干支。 -/
def yjlyQLongY0 (t : String × Nat × String × Nat × String) : Nat := t.2.1
def yjlyQLongGz (t : String × Nat × String × Nat × String) : String := t.2.2.1
def yjlyQShanY0 (t : String × Nat × String × Nat × String) : Nat := t.2.2.2.1
def yjlyQShanGz (t : String × Nat × String × Nat × String) : String := t.2.2.2.2

/-- 字符串拆单字。 -/
def yjlyChars (s : String) : List String := s.toList.map (fun c => String.ofList [c])

/-- 起例之复算：起年 y0、起干支 gz0，求 y 年干支（干进二位、支不变、五年一周）。 -/
def yjlyGz (y0 : Nat) (gz0 : String) (y : Nat) : String :=
  let cs := yjlyChars gz0
  let g := cs.headD ""
  let z := cs.getD 1 ""
  let i := (yjlyGan.findIdx? (fun x => x == g)).getD 0
  let k := ((y % 5) + 5 - (y0 % 5)) % 5
  (yjlyGan.getD ((i + 2 * k) % 10) "") ++ z

/-- 某山之起例条。 -/
def yjlyOf (s : String) : Nat × String × Nat × String :=
  let r := yjlyQiLi.filter (fun t => t.1 == s)
  match r with
  | [(_, a, b, c, d)] => (a, b, c, d)
  | _ => (0, "", 0, "")

/-- 按起例复算之某年龙运。 -/
def yjlyLong (s : String) (y : Nat) : String :=
  let q := yjlyOf s
  yjlyGz q.1 q.2.1 y

/-- 按起例复算之某年山运。 -/
def yjlyShanYun (s : String) (y : Nat) : String :=
  let q := yjlyOf s
  yjlyGz q.2.2.1 q.2.2.2 y

/-- 年表读出：山、龙运93、龙运94、山运93、山运94（p92–p93 影印逐格读出）。 -/
def yjlyRead : List (String × String × String × String × String) :=
  [("壬","丙辰","戊辰","壬戌","甲戌"),("子","丙辰","戊辰","丙辰","戊辰"),("癸","己未","辛未","丙辰","戊辰"),
   ("丑","癸丑","乙丑","丙辰","戊辰"),("艮","壬戌","甲戌","乙未","辛未"),("寅","己未","辛未","丙辰","戊辰"),
   ("甲","己未","辛未","丙辰","戊辰"),("卯","壬戌","甲戌","乙未","辛未"),("乙","壬戌","甲戌","壬戌","甲戌"),
   ("辰","壬戌","甲戌","丙戌","戊戌"),("巽","壬戌","甲戌","丙辰","戊辰"),("巳","癸丑","乙丑","己未","辛未"),
   ("丙","癸丑","甲戌","壬戌","甲戌"),("午","壬戌","甲戌","壬戌","甲戌"),("丁","癸丑","乙丑","癸丑","乙丑"),
   ("未","癸丑","乙丑","丙辰","戊辰"),("坤","癸丑","乙丑","丙辰","戊辰"),("申","癸丑","乙丑","丙辰","戊辰"),
   ("庚","癸丑","乙丑","丙辰","戊辰"),("酉","丙辰","戊辰","癸丑","乙丑"),("辛","丙辰","戊辰","丙辰","戊辰"),
   ("戌","壬戌","甲戌","丙辰","戊辰"),("乾","癸丑","乙丑","癸丑","乙丑"),("亥","己未","辛未","癸丑","乙丑")]

/-- 读出之年表行。 -/
def yjlyRowOf (s : String) : String × String × String × String :=
  let r := yjlyRead.filter (fun t => t.1 == s)
  match r with
  | [(_, a, b, c, d)] => (a, b, c, d)
  | _ => ("", "", "", "")

/-- 复算与读出之比对：返回不合格之（山, 项, 读出, 复算）。 -/
def yjlyBad : List (String × String × String × String) :=
  yjlyRead.flatMap (fun t =>
    let s := t.1
    let rd := yjlyRowOf s
    let pd := (yjlyLong s 1993, yjlyLong s 1994, yjlyShanYun s 1993, yjlyShanYun s 1994)
    let names := ["龙93","龙94","山93","山94"]
    let rs := [rd.1, rd.2.1, rd.2.2.1, rd.2.2.2]
    let ps := [pd.1, pd.2.1, pd.2.2.1, pd.2.2.2]
    (List.range 4).filterMap (fun i =>
      if rs.getD i "" == ps.getD i "" then none
      else some (s, names.getD i "", rs.getD i "", ps.getD i "")))

/-- 起例二十四山齐：24 条、山名无重、起年只 1994／1996／1997、地支只 辰戌丑未、干支皆二字。 -/
theorem yjly_qili_24 :
    yjlyQiLi.length == 24 ∧
    (yjlyQiLi.map (·.1)).eraseDups.length == 24 ∧
    (yjlyShan.all (fun s => (yjlyQiLi.filter (fun t => t.1 == s)).length == 1)) = true ∧
    (yjlyQiLi.all (fun t => ([1994,1996,1997] : List Nat).contains (yjlyQLongY0 t)
        && ([1994,1996,1997] : List Nat).contains (yjlyQShanY0 t))) = true ∧
    (yjlyQiLi.all (fun t => ["辰","戌","丑","未"].contains ((yjlyChars (yjlyQShanGz t)).getD 1 ""))) = true ∧
    (yjlyQiLi.all (fun t => (yjlyChars (yjlyQLongGz t)).length == 2
        && (yjlyChars (yjlyQShanGz t)).length == 2)) = true := by decide

/-- 起例两种起步：阳干起（甲）与阴干起（乙）；五年一周、干进二位。 -/
theorem yjly_qili_step :
    (yjlyQiLi.all (fun t => (yjlyChars (yjlyQLongGz t)).headD "" == "甲"
        || (yjlyChars (yjlyQLongGz t)).headD "" == "乙")) = true ∧
    yjlyGz 1997 "甲辰" 1997 == "甲辰" ∧
    yjlyGz 1997 "甲辰" 1998 == "丙辰" ∧
    yjlyGz 1997 "甲辰" 1999 == "戊辰" ∧
    yjlyGz 1997 "甲辰" 2000 == "庚辰" ∧
    yjlyGz 1997 "甲辰" 2001 == "壬辰" ∧
    yjlyGz 1997 "甲辰" 2002 == "甲辰" ∧
    yjlyGz 1996 "乙未" 1996 == "乙未" ∧
    yjlyGz 1996 "乙未" 1997 == "丁未" ∧
    yjlyGz 1996 "乙未" 1998 == "己未" ∧
    yjlyGz 1996 "乙未" 1999 == "辛未" ∧
    yjlyGz 1996 "乙未" 2000 == "癸未" ∧
    yjlyGz 1996 "乙未" 2001 == "乙未" := by decide

/-- 复算 1993、1994 两年 96 格与影印读出者：合 83 格、不合 13 格。 -/
theorem yjly_match_count :
    yjlyBad.length == 13 ∧
    yjlyRead.length == 24 ∧
    (yjlyRead.all (fun t => (yjlyRowOf t.1).1 == t.2.1 && (yjlyRowOf t.1).2.1 == t.2.2.1
      && (yjlyRowOf t.1).2.2.1 == t.2.2.2.1 && (yjlyRowOf t.1).2.2.2 == t.2.2.2.2)) = true ∧
    (24 * 4 - yjlyBad.length) == 83 := by decide

/-- 13 处不合逐格列名（山, 项, 读出, 复算）。 -/
theorem yjly_bad_list :
    yjlyBad =
      [("艮","山93","乙未","己未"),("寅","龙93","己未","癸未"),("寅","龙94","辛未","乙未"),
       ("卯","山93","乙未","己未"),("巳","龙93","癸丑","癸未"),("巳","龙94","乙丑","乙未"),
       ("丙","龙93","癸丑","壬戌"),("丁","山93","癸丑","丁丑"),("丁","山94","乙丑","己丑"),
       ("酉","山93","癸丑","丁未"),("酉","山94","乙丑","己未"),("辛","山93","丙辰","丙戌"),
       ("辛","山94","戊辰","戊戌")] := by decide

/-- 年表自身亦不相接：丙山龙运 93「癸丑」→ 94「甲戌」地支变；卯山、艮山山运 93「乙未」→ 94「辛未」干跳四位。 -/
theorem yjly_tab_inconsistent :
    (yjlyRowOf "丙").1 == "癸丑" ∧ (yjlyRowOf "丙").2.1 == "甲戌" ∧
    ((yjlyChars (yjlyRowOf "丙").1).getD 1 "") != ((yjlyChars (yjlyRowOf "丙").2.1).getD 1 "") ∧
    (yjlyRowOf "卯").2.2.1 == "乙未" ∧ (yjlyRowOf "卯").2.2.2 == "辛未" ∧
    (yjlyRowOf "艮").2.2.1 == "乙未" ∧ (yjlyRowOf "艮").2.2.2 == "辛未" := by decide

end YinJiLongYun
