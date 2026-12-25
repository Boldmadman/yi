/-!
# 六爻阳宅 · 京房纳甲、六亲、世应与四例复算

底本《六爻阳宅风水断解讲义》例释四例。本轮把纳甲表与四例入模：

钉死命题：
1. 八卦纳甲：八经卦各纳六干支（内三爻、外三爻），共 48 干支。
2. 48 干支全部「干支同阴阳」：阳干配阳支、阴干配阴支（净阴净阳）。
3. 六亲＝宫五行与爻五行的生克关系：同我兄弟、生我父母、我生子孙、克我官鬼、我克妻财。
4. 八宫六十四卦：每宫八卦（本宫、一世至五世、游魂、归魂），八宫恰得 64 卦名不重不漏。
5. 世位：本宫六、一世一、二世二、三世三、四世四、五世五、游魂四、归魂三；应为世之对宫（隔三位）。
6. 四例复算：大有（乾宫归魂，世三）、履（艮宫五世，世五）、损（艮宫三世，世三）、
   涣（离宫五世，世五）、师（坎宫归魂，世三）、解（震宫二世，世二）、蒙（离宫四世，世四）。
7. 大有卦六亲逐爻：子孙、妻财、父母、兄弟、父母、官鬼（与底本例一卦式全同）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 天干。 -/
def lyGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]
/-- 地支。 -/
def lyZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 阳干：甲丙戊庚壬；阳支：子寅辰午申戌。 -/
def lyYangGan : List String := ["甲","丙","戊","庚","壬"]
def lyYangZhi : List String := ["子","寅","辰","午","申","戌"]

/-- 八卦纳甲（初爻至上爻）。 -/
def lyNaJia : List (String × List (String × String)) :=
  [("乾", [("甲","子"),("甲","寅"),("甲","辰"),("壬","午"),("壬","申"),("壬","戌")]),
   ("坤", [("乙","未"),("乙","巳"),("乙","卯"),("癸","丑"),("癸","亥"),("癸","酉")]),
   ("震", [("庚","子"),("庚","寅"),("庚","辰"),("庚","午"),("庚","申"),("庚","戌")]),
   ("巽", [("辛","丑"),("辛","亥"),("辛","酉"),("辛","未"),("辛","巳"),("辛","卯")]),
   ("坎", [("戊","寅"),("戊","辰"),("戊","午"),("戊","申"),("戊","戌"),("戊","子")]),
   ("离", [("己","卯"),("己","丑"),("己","亥"),("己","酉"),("己","未"),("己","巳")]),
   ("艮", [("丙","辰"),("丙","午"),("丙","申"),("丙","戌"),("丙","子"),("丙","寅")]),
   ("兑", [("丁","巳"),("丁","卯"),("丁","丑"),("丁","亥"),("丁","酉"),("丁","未")])]

/-- 八经卦各纳六干支，共 48 个。 -/
theorem lyNaJia_48 :
    lyNaJia.length = 8 ∧ lyNaJia.all (fun r => r.2.length == 6) = true ∧
    (lyNaJia.map (·.2)).flatten.eraseDups.length = 48 := by decide

/-- 48 干支全部干支同阴阳（净阴净阳）。 -/
theorem lyNaJia_tongYinYang :
    ((lyNaJia.map (·.2)).flatten).all (fun gz =>
      (lyYangGan.contains gz.1) == (lyYangZhi.contains gz.2)) = true := by decide

/-- 十二支五行。 -/
def lyZhiWuXing : List (String × String) :=
  [("子","水"),("丑","土"),("寅","木"),("卯","木"),("辰","土"),("巳","火"),
   ("午","火"),("未","土"),("申","金"),("酉","金"),("戌","土"),("亥","水")]

/-- 五行相生：木火土金水。 -/
def lySheng : List (String × String) :=
  [("木","火"),("火","土"),("土","金"),("金","水"),("水","木")]

/-- 五行相克。 -/
def lyKe : List (String × String) :=
  [("木","土"),("土","水"),("水","火"),("火","金"),("金","木")]

/-- 六亲：宫五行 g、爻五行 x。 -/
def lyLiuQin (g x : String) : String :=
  if x == g then "兄弟"
  else if (lySheng.filter (fun p => p.2 == g)).map (·.1) == [x] then "父母"
  else if (lySheng.filter (fun p => p.1 == g)).map (·.2) == [x] then "子孙"
  else if (lyKe.filter (fun p => p.2 == g)).map (·.1) == [x] then "官鬼"
  else "妻财"

/-- 五行生序：木 0 火 1 土 2 金 3 水 4。 -/
def lyWuXing5 : List String := ["木","火","土","金","水"]

/-- 五行在生序中的序号。 -/
def lyIdx5 (s : String) : Nat := (lyWuXing5.findIdx? (fun t => t == s)).getD 0

/-- 生序上相生为 +1、相克为 +2（模 5）。 -/
theorem lyShengKe_mod5 :
    lySheng.all (fun p => (lyIdx5 p.2 + 5 - lyIdx5 p.1) % 5 == 1) = true ∧
    lyKe.all (fun p => (lyIdx5 p.2 + 5 - lyIdx5 p.1) % 5 == 2) = true := by decide

/-- 六亲只由「爻五行 − 宫五行」模 5 的差决定：0 兄弟、1 子孙、2 妻财、3 官鬼、4 父母。 -/
def lyLiuQinMod (g x : String) : String :=
  match (lyIdx5 x + 5 - lyIdx5 g) % 5 with
  | 0 => "兄弟" | 1 => "子孙" | 2 => "妻财" | 3 => "官鬼" | _ => "父母"

/-- 25 组（宫五行 × 爻五行）逐对核对：六亲＝模 5 之差，与生克函数逐字一致。 -/
theorem lyLiuQin_is_mod5 :
    (lyWuXing5.all (fun g => lyWuXing5.all (fun x => lyLiuQin g x == lyLiuQinMod g x))) = true := by decide

/-- 六亲五类各归一。 -/
theorem lyLiuQin_five :
    lyLiuQin "金" "金" = "兄弟" ∧ lyLiuQin "金" "土" = "父母" ∧
    lyLiuQin "金" "水" = "子孙" ∧ lyLiuQin "金" "火" = "官鬼" ∧
    lyLiuQin "金" "木" = "妻财" := by decide

/-- 八宫卦名（本宫、一世、二世、三世、四世、五世、游魂、归魂）。 -/
def lyBaGong : List (String × List String) :=
  [("乾", ["乾","姤","遁","否","观","剥","晋","大有"]),
   ("坎", ["坎","节","屯","既济","革","丰","明夷","师"]),
   ("艮", ["艮","贲","大畜","损","睽","履","中孚","渐"]),
   ("震", ["震","豫","解","恒","升","井","大过","随"]),
   ("巽", ["巽","小畜","家人","益","无妄","噬嗑","颐","蛊"]),
   ("离", ["离","旅","鼎","未济","蒙","涣","讼","同人"]),
   ("坤", ["坤","复","临","泰","大壮","夬","需","比"]),
   ("兑", ["兑","困","萃","咸","蹇","谦","小过","归妹"])]

/-- 八宫恰得 64 卦名，不重不漏。 -/
theorem lyBaGong_64 :
    lyBaGong.length = 8 ∧
    (lyBaGong.map (·.2)).flatten.length = 64 ∧
    (lyBaGong.map (·.2)).flatten.eraseDups.length = 64 := by decide

/-- 世位序列：本宫 6、一世 1、二世 2、三世 3、四世 4、五世 5、游魂 4、归魂 3。 -/
def lyShiWei : List Nat := [6, 1, 2, 3, 4, 5, 4, 3]

/-- 应位＝世位对宫（隔三位，模六）。 -/
def lyYingWei (s : Nat) : Nat := if s ≤ 3 then s + 3 else s - 3

theorem lyShiYing :
    lyShiWei.length = 8 ∧
    (lyShiWei.map lyYingWei) = [3, 4, 5, 6, 1, 2, 1, 6] := by decide

/-- 查卦：给卦名，回（宫，世位）。 -/
def lyCha (g : String) : Option (String × Nat) :=
  lyBaGong.findSome? (fun row =>
    match row.2.findIdx? (· == g) with
    | some i => some (row.1, lyShiWei[i]!)
    | none => none)

/-- 四例查宫与世位。 -/
theorem lySiLi :
    lyCha "大有" = some ("乾", 3) ∧ lyCha "履" = some ("艮", 5) ∧
    lyCha "损" = some ("艮", 3) ∧ lyCha "涣" = some ("离", 5) ∧
    lyCha "师" = some ("坎", 3) ∧ lyCha "解" = some ("震", 2) ∧
    lyCha "蒙" = some ("离", 4) := by decide

/-- 大有卦六亲（乾宫金，纳甲：乾内甲子甲寅甲辰、离外己酉己未己巳）。 -/
def lyDaYouLiuQin : List String :=
  [("甲","子"),("甲","寅"),("甲","辰"),("己","酉"),("己","未"),("己","巳")].map (fun gz =>
    lyLiuQin "金" ((lyZhiWuXing.filter (fun p => p.1 == gz.2)).map (·.2)).head!)

/-- 大有六亲逐爻与底本例一卦式全同：子孙、妻财、父母、兄弟、父母、官鬼。 -/
theorem lyDaYou_liuQin :
    lyDaYouLiuQin = ["子孙","妻财","父母","兄弟","父母","官鬼"] := by decide
