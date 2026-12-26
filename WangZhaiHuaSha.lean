/-!
# 旺宅化煞 · 文昌文曲、三煞、太岁、流年五黄、河图合数（底本《旺宅化煞22部经法》第三、四、五、十二法）

钉死命题：
1. 十干禄：甲寅 乙卯 丙巳 丁午 戊巳 己午 庚申 辛酉 壬亥 癸子（八支，巳午两见）。
2. 年命文昌、文曲各十干一表；「禄前四位为文昌、禄后四位为文曲」即
   文昌＝禄支顺数四位（禄+3），文曲＝禄支逆数四位（禄−3）；十干逐干核对。
3. 三煞：申子辰年在南（巳午未）、寅午戌年在北（亥子丑）、亥卯未年在西（申酉戌）、
   巳酉丑年在东（寅卯辰）；四组三合各领三支，年支十二全覆盖，煞方四组三支互不相交、合十二支。
4. 三煞即三合局五行（水申、火寅、木亥、金巳起长生）的绝、胎、养三方
   （绝＝劫杀、胎＝灾杀、养＝岁杀）；亦即冲局旺支（三合局帝旺支之对宫）的三会三支。
5. 太岁＝年支方，十二支各主一方，为十二支的恒等对应。
6. 流年五黄：五黄逐年沿紫白飞星序退行一位，第 Y 年所在宫＝飞星序第 (5＋(Y−1991)) mod 9 位；
   底本 1991–2030 四十年表四十条逐条核对全同；五黄入中之年为 (Y−1991) mod 9＝4，九年一复。
7. 河图合数：一六共宗、二七同道、三八为朋、四九作友，五十居中不用；
   合数＝本数±5（1↔6 2↔7 3↔8 4↔9），五无合；洛书方位数 北1 西南2 东3 东南4 中5 西北6 西7 东北8 南9；
   合方在飞星序中与本宫相差四位（故向北之吉方在西北、向西之吉方在西南，与底本二例合）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 十天干。 -/
def wzGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 十二地支。 -/
def wzZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 表内下标。 -/
def wzIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + wzIdx s t

/-- 查表取字（键为 String）。 -/
def wzVal (l : List (String × String)) (p : String) : String :=
  match l with
  | [] => ""
  | (a, v) :: t => if a == p then v else wzVal t p

/-- 查表取数。 -/
def wzValN (l : List (String × Nat)) (p : String) : Nat :=
  match l with
  | [] => 0
  | (a, v) :: t => if a == p then v else wzValN t p

/-- 地支顺移 k 位。 -/
def wzShift (z : String) (k : Nat) : String :=
  wzZhi.getD ((wzIdx z wzZhi + k) % 12) ""

/-- 十干禄。 -/
def wzLu : List (String × String) :=
  [("甲","寅"),("乙","卯"),("丙","巳"),("丁","午"),("戊","巳"),
   ("己","午"),("庚","申"),("辛","酉"),("壬","亥"),("癸","子")]

/-- 年命文昌（底本表）。 -/
def wzWenChang : List (String × String) :=
  [("甲","巳"),("乙","午"),("丙","申"),("丁","酉"),("戊","申"),
   ("己","酉"),("庚","亥"),("辛","子"),("壬","寅"),("癸","卯")]

/-- 年命文曲（底本表）。 -/
def wzWenQu : List (String × String) :=
  [("甲","亥"),("乙","子"),("丙","寅"),("丁","卯"),("戊","寅"),
   ("己","卯"),("庚","巳"),("辛","午"),("壬","申"),("癸","酉")]

/-- 三合局五行与三支（水申子辰、火寅午戌、木亥卯未、金巳酉丑）。 -/
def wzSanHe : List (String × List String) :=
  [("水",["申","子","辰"]),("火",["寅","午","戌"]),("木",["亥","卯","未"]),("金",["巳","酉","丑"])]

/-- 十二长生阳干长生起支：水申、火寅、木亥、金巳。 -/
def wzChangSheng : List (String × String) :=
  [("水","申"),("火","寅"),("木","亥"),("金","巳")]

/-- 三煞方（底本口诀）。 -/
def wzShaTab : List (String × List String) :=
  [("申",["巳","午","未"]),("子",["巳","午","未"]),("辰",["巳","午","未"]),
   ("寅",["亥","子","丑"]),("午",["亥","子","丑"]),("戌",["亥","子","丑"]),
   ("亥",["申","酉","戌"]),("卯",["申","酉","戌"]),("未",["申","酉","戌"]),
   ("巳",["寅","卯","辰"]),("酉",["寅","卯","辰"]),("丑",["寅","卯","辰"])]

/-- 某年支的三煞方。 -/
def wzShaOf (z : String) : List String :=
  match wzShaTab.filter (fun p => p.1 == z) with
  | [] => []
  | p :: _ => p.2

/-- 年支所属三合局的五行。 -/
def wzWxOf (z : String) : String :=
  match wzSanHe.filter (fun p => p.2.contains z) with
  | [] => ""
  | p :: _ => p.1

/-- 某五行的绝、胎、养三方（长生顺行：绝 +9、胎 +10、养 +11）。 -/
def wzJueTaiYang (wx : String) : List String :=
  let c := wzVal wzChangSheng wx
  [wzShift c 9, wzShift c 10, wzShift c 11]

/-- 紫白飞星序。 -/
def wzFei : List String := ["中","乾","兑","艮","离","坎","坤","震","巽"]

/-- 九宫方位名。 -/
def wzFangWei : List (String × String) :=
  [("坎","北"),("坤","西南"),("震","东"),("巽","东南"),("中","中央"),
   ("乾","西北"),("兑","西"),("艮","东北"),("离","南")]

/-- 洛书方位数。 -/
def wzLuoShu : List (String × Nat) :=
  [("北",1),("西南",2),("东",3),("东南",4),("中央",5),("西北",6),("西",7),("东北",8),("南",9)]

/-- 河图合数：一六、二七、三八、四九，五无合（0）。 -/
def wzHeTu (n : Nat) : Nat :=
  match n with
  | 1 => 6 | 6 => 1 | 2 => 7 | 7 => 2 | 3 => 8 | 8 => 3 | 4 => 9 | 9 => 4 | _ => 0

/-- 流年五黄所在宫：飞星序第 (5＋(Y−1991)) mod 9 位。 -/
def wzWuHuangGong (Y : Nat) : String :=
  wzFei.getD ((5 + (Y - 1991)) % 9) ""

/-- 流年五黄所在方位。 -/
def wzWuHuang (Y : Nat) : String :=
  wzVal wzFangWei (wzWuHuangGong Y)

/-- 底本 1991–2030 四十年流年五黄表。 -/
def wzWuHuangTab : List (Nat × String) :=
  [(1991,"北"),(1992,"西南"),(1993,"东"),(1994,"东南"),(1995,"中央"),
   (1996,"西北"),(1997,"西"),(1998,"东北"),(1999,"南"),(2000,"北"),
   (2001,"西南"),(2002,"东"),(2003,"东南"),(2004,"中央"),(2005,"西北"),
   (2006,"西"),(2007,"东北"),(2008,"南"),(2009,"北"),(2010,"西南"),
   (2011,"东"),(2012,"东南"),(2013,"中央"),(2014,"西北"),(2015,"西"),
   (2016,"东北"),(2017,"南"),(2018,"北"),(2019,"西南"),(2020,"东"),
   (2021,"东南"),(2022,"中央"),(2023,"西北"),(2024,"西"),(2025,"东北"),
   (2026,"南"),(2027,"北"),(2028,"西南"),(2029,"东"),(2030,"东南")]

/-! ## 一、十干禄与文昌文曲 -/

/-- 十干禄：十干十禄，八支（巳、午各两见：丙戊同巳、丁己同午）。 -/
theorem wzLu_10 :
    wzLu.length = 10 ∧
    wzLu.all (fun p => wzGan.contains p.1) = true ∧
    wzLu.all (fun p => wzZhi.contains p.2) = true ∧
    (wzLu.map (·.2)).eraseDups.length = 8 ∧
    (wzLu.filter (fun p => p.2 == "巳")).map (·.1) = ["丙","戊"] ∧
    (wzLu.filter (fun p => p.2 == "午")).map (·.1) = ["丁","己"] := by decide

/-- 文昌、文曲各十干一条；所落皆十二地支，且十干内文昌值八支、文曲值八支。 -/
theorem wzWenChangQu_tab :
    wzWenChang.length = 10 ∧ wzWenQu.length = 10 ∧
    wzWenChang.all (fun p => wzZhi.contains p.2) = true ∧
    wzWenQu.all (fun p => wzZhi.contains p.2) = true ∧
    (wzWenChang.map (·.2)).eraseDups.length = 8 ∧
    (wzWenQu.map (·.2)).eraseDups.length = 8 ∧
    wzWenChang.all (fun p => p.2 != wzVal wzLu p.1) = true ∧
    wzWenQu.all (fun p => p.2 != wzVal wzLu p.1) = true := by decide

/-- 禄前四位为文昌：十干文昌皆＝禄支顺移三位（含禄为四位）。 -/
theorem wzWenchang_shift :
    wzGan.all (fun g => wzVal wzWenChang g == wzShift (wzVal wzLu g) 3) = true := by decide

/-- 禄后四位为文曲：十干文曲皆＝禄支逆移三位（顺移九位）。 -/
theorem wzWenqu_shift :
    wzGan.all (fun g => wzVal wzWenQu g == wzShift (wzVal wzLu g) 9) = true := by decide

/-- 文昌与文曲在禄之两侧对称：文昌＋6＝文曲（同一支的对冲）。 -/
theorem wzWenchangQu_opposite :
    wzGan.all (fun g => wzShift (wzVal wzWenChang g) 6 == wzVal wzWenQu g) = true := by decide

/-- 底本口诀与表逐干相合（甲岁亥巳、乙逢马鼠、丙戊申寅、六丁鸡兔、庚亥巳、壬遇虎猴、癸兔酉、辛子上马）。 -/
theorem wzKouJue :
    wzVal wzWenChang "甲" = "巳" ∧ wzVal wzWenQu "甲" = "亥" ∧
    wzVal wzWenChang "乙" = "午" ∧ wzVal wzWenQu "乙" = "子" ∧
    wzVal wzWenChang "丙" = "申" ∧ wzVal wzWenQu "丙" = "寅" ∧
    wzVal wzWenChang "丁" = "酉" ∧ wzVal wzWenQu "丁" = "卯" ∧
    wzVal wzWenChang "庚" = "亥" ∧ wzVal wzWenQu "庚" = "巳" ∧
    wzVal wzWenChang "辛" = "子" ∧ wzVal wzWenQu "辛" = "午" ∧
    wzVal wzWenChang "壬" = "寅" ∧ wzVal wzWenQu "壬" = "申" ∧
    wzVal wzWenChang "癸" = "卯" ∧ wzVal wzWenQu "癸" = "酉" := by decide

/-! ## 二、三煞 -/

/-- 十二支各有三煞方，各三条且互异；四组三合年支各三条，合十二支。 -/
theorem wzSha_12 :
    wzZhi.all (fun z => (wzShaOf z).length == 3 && (wzShaOf z).eraseDups.length == 3) = true ∧
    (wzShaTab.map (·.1)).eraseDups.length = 12 ∧
    wzShaTab.all (fun p => wzZhi.contains p.1) = true := by decide

/-- 四组煞方：巳午未、亥子丑、申酉戌、寅卯辰，互不相交，合十二支。 -/
theorem wzSha_four :
    wzShaOf "申" = ["巳","午","未"] ∧ wzShaOf "子" = ["巳","午","未"] ∧ wzShaOf "辰" = ["巳","午","未"] ∧
    wzShaOf "寅" = ["亥","子","丑"] ∧ wzShaOf "午" = ["亥","子","丑"] ∧ wzShaOf "戌" = ["亥","子","丑"] ∧
    wzShaOf "亥" = ["申","酉","戌"] ∧ wzShaOf "卯" = ["申","酉","戌"] ∧ wzShaOf "未" = ["申","酉","戌"] ∧
    wzShaOf "巳" = ["寅","卯","辰"] ∧ wzShaOf "酉" = ["寅","卯","辰"] ∧ wzShaOf "丑" = ["寅","卯","辰"] := by decide

/-- 三煞即三合局五行的绝、胎、养三方（底本「每年占绝胎养三方，绝为劫杀、胎为灾杀、养为岁杀」）。 -/
theorem wzSha_jueTaiYang :
    wzZhi.all (fun z => wzShaOf z == wzJueTaiYang (wzWxOf z)) = true := by decide

/-- 三煞方即冲局旺支的三会三支：旺支＝长生+4，冲旺＝+6，煞方＝冲旺±1。 -/
theorem wzSha_chongwang :
    wzZhi.all (fun z =>
      let c := wzVal wzChangSheng (wzWxOf z)
      let wang := wzShift c 4
      let chong := wzShift wang 6
      wzShaOf z == [wzShift chong 11, chong, wzShift chong 1]) = true := by decide

/-- 三煞方不含当年年支，亦不含本年支所值三合局之三支。 -/
theorem wzSha_disjoint :
    wzZhi.all (fun z =>
      !(wzShaOf z).contains z &&
      (wzShaOf z).all (fun s => !(wzWxOf s == wzWxOf z))) = true := by decide

/-- 三合四局：每局三支、五行各异，四局合十二支。 -/
theorem wzSanHe_4 :
    wzSanHe.length = 4 ∧
    (wzSanHe.map (·.1)).eraseDups.length = 4 ∧
    (wzSanHe.flatMap (·.2)).eraseDups.length = 12 ∧
    wzZhi.all (fun z => (wzSanHe.flatMap (·.2)).contains z) = true := by decide

/-- 太岁＝年支方：十二支各主一方，为一对一。 -/
theorem wzTaiSui :
    wzZhi.all (fun z => wzShaTab.any (fun p => p.1 == z)) = true ∧
    (wzZhi.map (fun z => z)).eraseDups.length = 12 := by decide

/-! ## 三、流年五黄 -/

/-- 底本四十年表四十条与公式逐条全同（1991 北 … 2030 东南）。 -/
theorem wzWuHuang_tab :
    wzWuHuangTab.length = 40 ∧
    wzWuHuangTab.all (fun p => wzWuHuang p.1 == p.2) = true := by decide

/-- 五黄九年一复：1991–2030 内相隔九年的方位相同。 -/
theorem wzWuHuang_period :
    (List.range 31).all (fun i => wzWuHuang (1991 + i) == wzWuHuang (2000 + i)) = true := by decide

/-- 五黄入中之年：(Y−1991) mod 9＝4；底本所列 2013–2085 九条皆中宫，且相邻九年。 -/
theorem wzWuHuang_zhong :
    wzWuHuangGong 2013 = "中" ∧ wzWuHuangGong 2022 = "中" ∧
    wzWuHuangGong 2031 = "中" ∧ wzWuHuangGong 2040 = "中" ∧
    wzWuHuangGong 2049 = "中" ∧ wzWuHuangGong 2058 = "中" ∧
    wzWuHuangGong 2067 = "中" ∧ wzWuHuangGong 2076 = "中" ∧
    wzWuHuangGong 2085 = "中" ∧
    (List.range 9).all (fun i => wzWuHuangGong (2013 + 9 * i) == "中") = true := by decide

/-- 一运九年内五黄遍历九宫，恰一宫一次。 -/
theorem wzWuHuang_perm :
    ((List.range 9).map (fun i => wzWuHuangGong (1991 + i))).eraseDups.length = 9 ∧
    (List.range 9).all (fun i => wzFei.contains (wzWuHuangGong (1991 + i))) = true := by decide

/-- 五黄所在宫即飞星序中五黄逐年退一位（1991 在坎，1995 入中）。 -/
theorem wzWuHuang_step :
    wzWuHuangGong 1991 = "坎" ∧ wzWuHuangGong 1995 = "中" ∧
    wzWuHuangGong 1996 = "乾" ∧ wzWuHuangGong 2026 = "离" := by decide

/-! ## 四、河图合数与洛书方位数 -/

/-- 河图合数：1↔6、2↔7、3↔8、4↔9 为对合，五无合；合数恒为本数±5。 -/
theorem wzHeTu_pairs :
    wzHeTu 1 = 6 ∧ wzHeTu 6 = 1 ∧ wzHeTu 2 = 7 ∧ wzHeTu 7 = 2 ∧
    wzHeTu 3 = 8 ∧ wzHeTu 8 = 3 ∧ wzHeTu 4 = 9 ∧ wzHeTu 9 = 4 ∧
    wzHeTu 5 = 0 ∧
    (List.range 9).all (fun i =>
      let n := i + 1
      wzHeTu (wzHeTu n) == (if n == 5 then 0 else n) &&
      (if n == 5 then wzHeTu n == 0
       else if n ≤ 4 then wzHeTu n == n + 5 else wzHeTu n == n - 5)) = true := by decide

/-- 洛书方位数：九方九数各一，1..9 全覆盖。 -/
theorem wzLuoShu_9 :
    wzLuoShu.length = 9 ∧
    (wzLuoShu.map (·.1)).eraseDups.length = 9 ∧
    (wzLuoShu.map (·.2)).eraseDups.length = 9 ∧
    wzLuoShu.all (fun p => 1 <= p.2 && p.2 <= 9) = true ∧
    wzValN wzLuoShu "北" = 1 ∧ wzValN wzLuoShu "西北" = 6 ∧ wzValN wzLuoShu "西" = 7 := by decide

/-- 洛书方位数即飞星序位次加五折回：飞星序第 k 位之数为 ((k+4) mod 9)+1。 -/
theorem wzLuoShu_fei :
    (List.range 9).all (fun k =>
      wzValN wzLuoShu (wzVal wzFangWei (wzFei.getD k "")) == ((k + 4) % 9) + 1) = true := by decide

/-- 城门吉方（底本第一法）：与向方数字相合之方；向北（1）合西北（6），向西（7）合西南（2）。 -/
theorem wzChengMen_heTu :
    wzHeTu (wzValN wzLuoShu "北") = wzValN wzLuoShu "西北" ∧
    wzHeTu (wzValN wzLuoShu "西") = wzValN wzLuoShu "西南" ∧
    wzHeTu (wzValN wzLuoShu "东") = wzValN wzLuoShu "东北" ∧
    wzHeTu (wzValN wzLuoShu "南") = wzValN wzLuoShu "东南" := by decide

/-- 合方在飞星序中与本宫相差四位：1–4 之合进五位（即退四位），6–9 之合退四位（即进四位），五无合。 -/
theorem wzHeTu_fei_shift :
    (List.range 9).all (fun k =>
      let g := wzFei.getD k ""
      let n := wzValN wzLuoShu (wzVal wzFangWei g)
      if n == 5 then true
      else
        let k2 := if n ≤ 4 then (k + 5) % 9 else (k + 4) % 9
        wzHeTu n == wzValN wzLuoShu (wzVal wzFangWei (wzFei.getD k2 ""))) = true := by decide
