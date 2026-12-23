import HanLongXing

/-!
# 撼龙经 · 剥换次第、变星多数决、间星与三台

《撼龙经》论「剥换」：星峰一路变易，变易有定序、有定数。
本轮把可点数的部分入模：

钉死命题：
1. 剥换七曜循环「证出贪巨禄文廉，武破周而复始定」：
   贪→巨→禄→文→廉→武→破→贪，七步回原。
2. 「自贪至破为次第，颠倒乱行龙失序」：倒序六对相邻星，无一是顺次后继。
3. 变星取主「变星便看何星多，多者为主分恶善」：多数决；两星各一票时无定主。
4. 间星四对：贪—廉、文—弼、武—破、禄—巨；覆盖八星，独缺左辅。
5. 三台＝三阶（上台、中台、下台）× 两星＝六星；双尖出贪狼、双圆出武曲。
6. 三台六星、文昌六星、穿星六星皆六；「六曜星」却列七名（见 HanLongXing）。
7. 九星剥换形只举五（贪抛球、禄蜈蚣节、文梭带线、廉梳齿、破夹两枪），缺巨门、武曲。
8. 雌雄二判：低肥为雌、高瘠为雄；雌为龙则雄作应，雄为龙则雌听命。
9. 华盖三峰品字立；「一山便断为一代」；「博龙换处有九段」与七曜次第不同数。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 剥换七曜次第：贪、巨、禄、文、廉、武、破。 -/
def hlBianCycle : List String :=
  ["贪狼", "巨门", "禄存", "文曲", "廉贞", "武曲", "破军"]

/-- 剥换顺次后继（「周而复始」）。 -/
def hlNext : String → String
  | "贪狼" => "巨门"
  | "巨门" => "禄存"
  | "禄存" => "文曲"
  | "文曲" => "廉贞"
  | "廉贞" => "武曲"
  | "武曲" => "破军"
  | "破军" => "贪狼"
  | _ => ""

/-- 七曜逐位进一。 -/
theorem hlNext_cycle :
    hlBianCycle.map hlNext = ["巨门", "禄存", "文曲", "廉贞", "武曲", "破军", "贪狼"] := by decide

/-- 周而复始：七步回原。 -/
theorem hlNext_seven :
    hlBianCycle.map (fun s =>
      hlNext (hlNext (hlNext (hlNext (hlNext (hlNext (hlNext s))))))) = hlBianCycle := by decide

/-- 倒序失序：倒排六对相邻星，无一是顺次后继。 -/
theorem hlNext_reverse_never :
    (hlBianCycle.reverse.zip (hlBianCycle.reverse.drop 1)).all
      (fun p => (hlNext p.1 != p.2)) = true := by decide

/-- 七曜次第与九星九名之比：七曜去辅弼。 -/
theorem hlBianCycle_sub :
    hlBianCycle = hlJiuXing.filter (fun s => s != "左辅" && s != "右弼") := by decide

/-- 变星计数。 -/
def hlCountOf (s : String) (xs : List String) : Nat :=
  (xs.filter (fun x => x == s)).length

/-- 「变星便看何星多，多者为主」：三票对一票，文曲为主。 -/
theorem hlDuoZhe_weiZhu :
    hlCountOf "文曲" ["文曲", "廉贞", "文曲", "文曲"] = 3 ∧
    hlCountOf "廉贞" ["文曲", "廉贞", "文曲", "文曲"] = 1 := by decide

/-- 平局无主：各一票时原书未给断法。 -/
theorem hlDuoZhe_tie :
    hlCountOf "文曲" ["文曲", "廉贞"] = 1 ∧
    hlCountOf "廉贞" ["文曲", "廉贞"] = 1 := by decide

/-- 「九星皆挟文曲行，若无文曲星无变」：文曲在九星、在四凶。 -/
theorem hlWenQu_biJia : hlJiuXing.contains "文曲" ∧ hlSiXiong.contains "文曲" := by decide

/-- 间星四对：贪中有廉、文有弼、武有破军、禄存或有巨。 -/
def hlJianXing : List (String × String) :=
  [("贪狼", "廉贞"), ("文曲", "右弼"), ("武曲", "破军"), ("禄存", "巨门")]

/-- 间星四对覆盖八星，独缺左辅。 -/
theorem hlJianXing_que :
    hlJianXing.length = 4 ∧
    ((hlJianXing.map (·.1)) ++ (hlJianXing.map (·.2))).eraseDups.length = 8 ∧
    (hlJiuXing.filter (fun s =>
      !(((hlJianXing.map (·.1)) ++ (hlJianXing.map (·.2))).contains s))) = ["左辅"] := by decide

/-- 三台：上台、中台、下台，三阶。 -/
def hlSanTai : List String := ["上台", "中台", "下台"]

/-- 三台星辰号三阶，六星两两（3 × 2 ＝ 6）。 -/
theorem hlSanTai_six : hlSanTai.length * 2 = 6 := by decide

/-- 双尖出贪狼、双圆出武曲。 -/
def hlSanTaiXing : List (String × String) := [("双尖", "贪狼"), ("双圆", "武曲")]

/-- 三台双星只分贪、武二星。 -/
theorem hlSanTaiXing_two :
    hlSanTaiXing.length = 2 ∧
    hlSanTaiXing.map (·.2) = ["贪狼", "武曲"] := by decide

/-- 三台六星、文昌六星、穿星六星皆六。 -/
def hlLiuShu : List (String × Nat) :=
  [("三台", 6), ("文昌", 6), ("穿星", 6)]

/-- 三组六星数目一致；独「六曜星」列七名（hlOrderB.length = 7）。 -/
theorem hlLiuShu_six :
    hlLiuShu.all (fun p => p.2 == 6) = true ∧ hlOrderB.length = 7 := by decide

/-- 九星剥换形五条：贪抛球、禄蜈蚣节、文梭带线、廉梳齿、破夹两枪。 -/
def hlBianXing : List (String × String) :=
  [("贪狼", "抛球"), ("禄存", "蜈蚣节"), ("文曲", "梭带线"), ("廉贞", "梳齿"),
   ("破军", "夹两枪")]

/-- 剥换形只举五，七曜中缺巨门、武曲。 -/
theorem hlBianXing_que :
    hlBianXing.length = 5 ∧
    (hlBianCycle.filter (fun s => !((hlBianXing.map (·.1)).contains s))) = ["巨门", "武曲"] := by decide

/-- 雌雄二判：低肥为雌、高瘠为雄。 -/
def hlCiXiong : List (String × String) := [("低肥", "雌"), ("高瘠", "雄")]

/-- 雌为龙则雄作应，雄为龙则雌听命。 -/
def hlCiXiongYing : List String := ["雌若为龙→雄作应", "雄若为龙→雌听命"]

/-- 雌雄二判与二应。 -/
theorem hlCiXiong_two :
    hlCiXiong.length = 2 ∧ hlCiXiongYing.length = 2 := by decide

/-- 华盖三峰品字立：中峰＋两肩（「两肩分作两护龙」）。 -/
def hlHuaGai : List String := ["中峰", "左肩", "右肩"]

/-- 华盖三峰三名，与三台三阶同数。 -/
theorem hlHuaGai_three :
    hlHuaGai.length = 3 ∧ hlHuaGai.length = hlSanTai.length := by decide

/-- 「博龙换处有九段」与剥换七曜次第不同数（九 ≠ 七）。 -/
theorem hlJiuDuan_ne_qi : 9 ≠ hlBianCycle.length := by decide
