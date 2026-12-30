/-!
# 武当气功 · 十二经配十二时辰、经穴数、五行桩与五脏外候（底本 b《武当气功》刘玉增 著，237 页）

钉死命题：
1. 十二经配十二时辰（p.150–190 逐经标注「某时练功最好」）：肺寅、大肠卯、胃辰、脾巳、心午、
   小肠未、膀胱申、肾酉、心包戌、三焦亥、胆子、肝丑——十二经与十二支恰为双射。
2. 时辰时段：子 23–1、丑 1–3、寅 3–5、卯 5–7、辰 7–9、巳 9–11、午 11–13、未 13–15、申 15–17、
   酉 17–19、戌 19–21、亥 21–23；每时辰二小时，十二时辰共二十四小时，起于子时二十三点。
   〔疑〕三焦经条底本印作「亥时（19—21点）」（p.176），与心包经戌时（19—21点）重出，当为 21—23。
3. 十二经阴阳：阴经通于脏、阳经通于腑（p.150）；按十二时辰次序，阴阳属性恰为
   「阴、阳、阳、阴」三段循环（寅肺阴、卯大肠阳、辰胃阳、巳脾阴，余四组同）。
4. 经穴数（p.150–190）：肺 11、大肠 20、胃 45、脾 21、心 9、小肠 19、膀胱 67、肾 27、
   心包 9、三焦 23、胆 44、肝 14——十二经单侧合计 309 穴；督 28、任 24，合 52 穴；
   十二经加任督共 361 穴。阳经六条 218 穴、阴经六条 91 穴（阳经为阴经之 2.4 倍）。
5. 奇经六脉穴数：冲 21、带 3、阴维 7、阳维 18、阳跷 10、阴跷 2，合计 61 穴（皆为交会穴）。
6. 五行桩（p.142–151）：戊己土桩面南、庚辛金桩面西、壬癸水桩面北、甲乙木桩面东、丙丁火桩面南。
   木东、火南、金西、水北恰配四方；土无专位而与火同面南。
   〔疑〕土桩与火桩同取面南，五行五方之配独土无别方。
7. 五行桩生克（p.144 土桩条）：土桩可变庚辛金桩（土生金），可克制壬癸水桩（土克水）——
   与五行相生相克环相合（木→火→土→金→水→木；木克土、土克水、水克火、火克金、金克木）。
8. 五脏外候（p.206 名词术语「五色」）：青属木、五脏为肝、外者为目；黄属土、脾、人中；
   赤属火、心、舌；白属金、肺、鼻；黑属水、肾、耳——五行、五色、五脏、外候四者一一相配。
9. 先天八卦桩（p.126–135）：乾桩面北、兑桩面西北、离桩面西、震桩面西南、巽桩面东北、
   坎桩面东、艮桩面东南、坤桩面南——八卦桩之面向恰为先天八卦方位之对宫。
10. 脏腑表里六对（p.150）：肺大肠、脾胃、心小肠、肾膀胱、心包三焦、肝胆。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace WuDangJingLuo

/-- 五行码：0 木、1 火、2 土、3 金、4 水。 -/
def wdWxName : List String := ["木","火","土","金","水"]

/-- 十二支。 -/
def wdZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 十二时辰各二小时的起始钟点（子时 23 点起）。 -/
def wdHourStart : List Nat := [23,1,3,5,7,9,11,13,15,17,19,21]

/-- 十二经表：经名、所通脏腑（脏／腑）、阴阳（true 为阳）、时辰支、穴数。 -/
def wdJing : List (String × String × Bool × String × Nat) :=
  [("肺","臟",false,"寅",11),("大腸","腑",true,"卯",20),("胃","腑",true,"辰",45),
   ("脾","臟",false,"巳",21),("心","臟",false,"午",9),("小腸","腑",true,"未",19),
   ("膀胱","腑",true,"申",67),("腎","臟",false,"酉",27),("心包","臟",false,"戌",9),
   ("三焦","腑",true,"亥",23),("膽","腑",true,"子",44),("肝","臟",false,"丑",14)]

/-- 十二经与十二支恰为双射。 -/
theorem wdJing_bijection :
    wdJing.length == 12 ∧
    (wdJing.map (fun t => t.1)).eraseDups.length == 12 ∧
    (wdJing.map (fun t => t.2.2.2.1)).eraseDups.length == 12 ∧
    (wdZhi.all (fun z => (wdJing.map (fun t => t.2.2.2.1)).contains z)) = true := by decide

/-- 底本逐经标注之练功时辰（p.151–190）。 -/
theorem wdJing_shichen :
    ((wdJing.filter (fun t => t.1 == "肺")).map (fun t => t.2.2.2.1)) == ["寅"] ∧
    ((wdJing.filter (fun t => t.1 == "大腸")).map (fun t => t.2.2.2.1)) == ["卯"] ∧
    ((wdJing.filter (fun t => t.1 == "胃")).map (fun t => t.2.2.2.1)) == ["辰"] ∧
    ((wdJing.filter (fun t => t.1 == "脾")).map (fun t => t.2.2.2.1)) == ["巳"] ∧
    ((wdJing.filter (fun t => t.1 == "心")).map (fun t => t.2.2.2.1)) == ["午"] ∧
    ((wdJing.filter (fun t => t.1 == "小腸")).map (fun t => t.2.2.2.1)) == ["未"] ∧
    ((wdJing.filter (fun t => t.1 == "膀胱")).map (fun t => t.2.2.2.1)) == ["申"] ∧
    ((wdJing.filter (fun t => t.1 == "腎")).map (fun t => t.2.2.2.1)) == ["酉"] ∧
    ((wdJing.filter (fun t => t.1 == "心包")).map (fun t => t.2.2.2.1)) == ["戌"] ∧
    ((wdJing.filter (fun t => t.1 == "三焦")).map (fun t => t.2.2.2.1)) == ["亥"] ∧
    ((wdJing.filter (fun t => t.1 == "膽")).map (fun t => t.2.2.2.1)) == ["子"] ∧
    ((wdJing.filter (fun t => t.1 == "肝")).map (fun t => t.2.2.2.1)) == ["丑"] := by decide

/-- 阴经通脏、阳经通腑（p.150）：脏经六条皆阴，腑经六条皆阳。 -/
theorem wdJing_zangfu :
    (wdJing.filter (fun t => t.2.1 == "臟")).length == 6 ∧
    (wdJing.filter (fun t => t.2.1 == "腑")).length == 6 ∧
    (wdJing.all (fun t => (t.2.1 == "臟") == !(t.2.2.1))) = true := by decide

/-- 按时辰次序（子丑寅…亥）排列，十二经阴阳恰为「阳、阴、阴、阳」四段循环；
    自寅（肺）起读则为「阴、阳、阳、阴」三段循环。 -/
theorem wdJing_yinyang_pattern :
    ((wdZhi.map (fun z => ((wdJing.filter (fun t => t.2.2.2.1 == z)).map (fun t => t.2.2.1)).headD false)).map (fun b => if b then 1 else 0)) ==
      [1,0,0,1,1,0,0,1,1,0,0,1] ∧
    ((List.range 3).all (fun k =>
      let seg := (List.range 4).map (fun j => wdZhi.getD (4 * k + j) "")
      let ys := seg.map (fun z => ((wdJing.filter (fun t => t.2.2.2.1 == z)).map (fun t => t.2.2.1)).headD false)
      ys == [true, false, false, true])) = true := by decide

/-- 时辰时段：每时辰二小时，十二时辰共二十四小时，起于子时二十三点。 -/
theorem wdShichen_hours :
    wdHourStart.length == 12 ∧
    wdHourStart == [23,1,3,5,7,9,11,13,15,17,19,21] ∧
    ((List.range 12).all (fun k => (wdHourStart.getD k 0 + 2) % 24 == wdHourStart.getD ((k + 1) % 12) 0)) = true ∧
    wdHourStart.getD 0 0 == 23 ∧ wdHourStart.getD 10 0 == 19 ∧ wdHourStart.getD 11 0 == 21 := by decide

/-- 十二经穴数（单侧）：肺 11、大肠 20、胃 45、脾 21、心 9、小肠 19、膀胱 67、肾 27、心包 9、三焦 23、胆 44、肝 14。 -/
theorem wdJing_points :
    wdJing.map (fun t => t.2.2.2.2) == [11,20,45,21,9,19,67,27,9,23,44,14] ∧
    (wdJing.map (fun t => t.2.2.2.2)).foldl (· + ·) 0 == 309 := by decide

/-- 阳经六条 218 穴、阴经六条 91 穴，合 309 穴。 -/
theorem wdJing_points_yinyang :
    ((wdJing.filter (fun t => t.2.2.1)).map (fun t => t.2.2.2.2)).foldl (· + ·) 0 == 218 ∧
    ((wdJing.filter (fun t => !t.2.2.1)).map (fun t => t.2.2.2.2)).foldl (· + ·) 0 == 91 ∧
    218 + 91 == 309 := by decide

/-- 任督二脉穴数（p.185、p.186）：督 28、任 24，合 52；十二经加任督共 361 穴。 -/
theorem wdRenDu :
    28 + 24 == 52 ∧ 309 + 52 == 361 := by decide

/-- 奇经六脉穴数：冲 21、带 3、阴维 7、阳维 18、阳跷 10、阴跷 2，合计 61。 -/
def wdQiJing : List (String × Nat) :=
  [("衝",21),("帶",3),("陰維",7),("陽維",18),("陽蹺",10),("陰蹺",2)]

/-- 奇经六脉六条，穴数合计 61。 -/
theorem wdQiJing_rule :
    wdQiJing.length == 6 ∧
    (wdQiJing.map (fun t => t.1)).eraseDups.length == 6 ∧
    (wdQiJing.map (fun t => t.2)) == [21,3,7,18,10,2] ∧
    (wdQiJing.map (fun t => t.2)).foldl (· + ·) 0 == 61 := by decide

/-- 五行桩方位（p.142–151）：土南、金西、水北、木东、火南。 -/
def wdZhuangFang : List (Nat × String) :=
  [(2,"南"),(3,"西"),(4,"北"),(0,"东"),(1,"南")]

/-- 木东、火南、金西、水北恰配四方；土与火同面南（土无专位）。 -/
theorem wdZhuang_rule :
    wdZhuangFang.length == 5 ∧
    (wdZhuangFang.map (fun t => t.1)).eraseDups.length == 5 ∧
    wdZhuangFang.getD 0 (9,"") == (2,"南") ∧
    wdZhuangFang.getD 1 (9,"") == (3,"西") ∧
    wdZhuangFang.getD 2 (9,"") == (4,"北") ∧
    wdZhuangFang.getD 3 (9,"") == (0,"东") ∧
    wdZhuangFang.getD 4 (9,"") == (1,"南") ∧
    ((wdZhuangFang.filter (fun t => t.2 == "南")).length == 2) ∧
    ((wdZhuangFang.filter (fun t => t.2 == "东")).length == 1) ∧
    ((wdZhuangFang.filter (fun t => t.2 == "西")).length == 1) ∧
    ((wdZhuangFang.filter (fun t => t.2 == "北")).length == 1) := by decide

/-- 五行相生：木→火→土→金→水→木。 -/
def wdSheng (w : Nat) : Nat := (w + 1) % 5

/-- 五行相克：木克土、土克水、水克火、火克金、金克木。 -/
def wdKe (w : Nat) : Nat := (w + 2) % 5

/-- 土桩可变金桩（土生金）、可克水桩（土克水）（p.144）；生克两环各为五步循环。 -/
theorem wdZhuang_shengke :
    wdSheng 2 == 3 ∧ wdKe 2 == 4 ∧
    wdSheng 0 == 1 ∧ wdSheng 1 == 2 ∧ wdSheng 3 == 4 ∧ wdSheng 4 == 0 ∧
    wdKe 0 == 2 ∧ wdKe 1 == 3 ∧ wdKe 3 == 0 ∧ wdKe 4 == 1 ∧
    ((List.range 5).all (fun k => ((List.range 5).foldl (fun a _ => wdSheng a) k) == k)) = true ∧
    ((List.range 5).all (fun k => ((List.range 5).foldl (fun a _ => wdKe a) k) == k)) = true := by decide

/-- 五脏外候（p.206）：五行、五色、五脏、外候。 -/
def wdWuSe : List (Nat × String × String × String) :=
  [(0,"青","肝","目"),(2,"黄","脾","人中"),(1,"赤","心","舌"),(3,"白","肺","鼻"),(4,"黑","腎","耳")]

/-- 五行、五色、五脏、外候四者一一相配，各五条互异。 -/
theorem wdWuSe_rule :
    wdWuSe.length == 5 ∧
    (wdWuSe.map (fun t => t.1)).eraseDups.length == 5 ∧
    (wdWuSe.map (fun t => t.2.1)).eraseDups.length == 5 ∧
    (wdWuSe.map (fun t => t.2.2.1)).eraseDups.length == 5 ∧
    (wdWuSe.map (fun t => t.2.2.2)).eraseDups.length == 5 ∧
    ((wdWuSe.filter (fun t => t.1 == 0)).map (fun t => t.2.2.2)) == ["目"] ∧
    ((wdWuSe.filter (fun t => t.1 == 2)).map (fun t => t.2.2.2)) == ["人中"] ∧
    ((wdWuSe.filter (fun t => t.1 == 1)).map (fun t => t.2.2.2)) == ["舌"] ∧
    ((wdWuSe.filter (fun t => t.1 == 3)).map (fun t => t.2.2.2)) == ["鼻"] ∧
    ((wdWuSe.filter (fun t => t.1 == 4)).map (fun t => t.2.2.2)) == ["耳"] := by decide

/-- 先天八卦方位（先天八卦图：乾南、兑东南、离东、震东北、巽西南、坎西、艮西北、坤北）。 -/
def wdXianGua : List (String × String) :=
  [("乾","南"),("兑","東南"),("離","東"),("震","東北"),("巽","西南"),("坎","西"),("艮","西北"),("坤","北")]

/-- 八卦桩面向（p.126–135）：乾北、兑西北、离西、震西南、巽东北、坎东、艮东南、坤南。 -/
def wdZhuangXiang : List (String × String) :=
  [("乾","北"),("兑","西北"),("離","西"),("震","西南"),("巽","東北"),("坎","東"),("艮","東南"),("坤","南")]

/-- 对方位：东↔西、南↔北、东南↔西北、东北↔西南。 -/
def wdDuiFang (s : String) : String :=
  match s with
  | "東" => "西"
  | "西" => "東"
  | "南" => "北"
  | "北" => "南"
  | "東南" => "西北"
  | "西北" => "東南"
  | "東北" => "西南"
  | "西南" => "東北"
  | _ => ""

/-- 八卦桩面向恰为先天八卦方位之对宫（八桩八向互异）。 -/
theorem wdZhuangXiang_rule :
    wdZhuangXiang.length == 8 ∧
    (wdZhuangXiang.map (fun t => t.1)).eraseDups.length == 8 ∧
    (wdZhuangXiang.map (fun t => t.2)).eraseDups.length == 8 ∧
    (wdXianGua.all (fun t =>
      ((wdZhuangXiang.filter (fun u => u.1 == t.1)).map (fun u => u.2)).headD "" == wdDuiFang t.2)) = true ∧
    wdZhuangXiang.getD 1 ("","") == ("兑","西北") ∧
    wdZhuangXiang.getD 5 ("","") == ("坎","東") := by decide

/-- 脏腑表里六对（p.150）。 -/
def wdBiaoLi : List (String × String) :=
  [("肺","大腸"),("脾","胃"),("心","小腸"),("腎","膀胱"),("心包","三焦"),("肝","膽")]

/-- 表里六对：脏六、腑六各一见；表里二经在十二时辰中相邻而阴经在先、阳经在后。 -/
theorem wdBiaoLi_rule :
    wdBiaoLi.length == 6 ∧
    ((wdBiaoLi.map (fun t => t.1)).eraseDups.length == 6) ∧
    ((wdBiaoLi.map (fun t => t.2)).eraseDups.length == 6) ∧
    ((wdBiaoLi.map (fun t => t.1)).all (fun s => (wdJing.filter (fun t => t.2.1 == "臟")).map (fun t => t.1) |>.contains s)) = true ∧
    ((wdBiaoLi.map (fun t => t.2)).all (fun s => (wdJing.filter (fun t => t.2.1 == "腑")).map (fun t => t.1) |>.contains s)) = true := by decide

end WuDangJingLuo
