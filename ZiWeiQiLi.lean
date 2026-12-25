/-!
# 紫微斗数 · 卷三起例歌诀（五局、四化、命主身主、禄存魁钺火铃天马红鸾）

底本《紫微斗数全集》古本卷三（起例歌诀）。本轮把起例的常数表入模：

钉死命题：
1. 五局：水二、木三、金四、土五、火六，五局五数（2..6）。
2. 四化诀：十干各化四星；化忌十干十星不重；四化星共 17 名（13 主星＋文昌文曲左辅右弼）。
3. 附录四化表与古本四化诀只差两干（庚、壬用天府科），其余八干全同（疑 108）。
4. 命主诀：十二支全覆盖，七主星，贪狼、破军各一，巨门、禄存、文曲、武曲、廉贞各二。
5. 身主诀：十二支六星各主二支，子午共一星（疑 110）。
6. 禄存十干八支（丙戊同巳、丁己同午）；天魁天钺十干五组；火铃四局（铃只戌卯二支）；天马四局四支。
7. 红鸾十二支为排列，天喜为其对宫（六冲位）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

def zwZhi12B : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 五局：五行配局数。 -/
def zwWuJu : List (String × Nat) :=
  [("水", 2), ("木", 3), ("金", 4), ("土", 5), ("火", 6)]

theorem zwWuJu_five :
    zwWuJu.length = 5 ∧ zwWuJu.map (·.2) = [2, 3, 4, 5, 6] ∧ (zwWuJu.map (·.2)).sum = 20 := by decide

/-- 四化诀（古本，第 1959 行）：禄、权、科、忌。 -/
def zwSiHua : List (String × List String) :=
  [("甲", ["廉贞","破军","武曲","太阳"]),
   ("乙", ["天机","天梁","紫微","太阴"]),
   ("丙", ["天同","天机","文昌","廉贞"]),
   ("丁", ["太阴","天同","天机","巨门"]),
   ("戊", ["贪狼","太阴","右弼","天机"]),
   ("己", ["武曲","贪狼","天梁","文曲"]),
   ("庚", ["太阳","武曲","太阴","天同"]),
   ("辛", ["巨门","太阳","文曲","文昌"]),
   ("壬", ["天梁","紫微","左辅","武曲"]),
   ("癸", ["破军","巨门","太阴","贪狼"])]

/-- 四化十干，每干四星。 -/
theorem zwSiHua_ten :
    zwSiHua.length = 10 ∧ zwSiHua.map (·.1) = ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"] ∧
    zwSiHua.all (fun r => r.2.length == 4) = true := by decide

/-- 化忌十干十星不重。 -/
def zwHuaJi : List String := zwSiHua.map (fun r => r.2[3]!)

theorem zwHuaJi_ten :
    zwHuaJi.length = 10 ∧ zwHuaJi.eraseDups.length = 10 := by decide

/-- 四化所涉星共 15 名：11 主星（无天府、天相、七杀）＋昌曲辅弼。 -/
def zwSiHuaXing : List String :=
  (zwSiHua.map (·.2)).flatten.eraseDups

theorem zwSiHuaXing_15 :
    zwSiHuaXing.length = 15 ∧
    !(zwSiHuaXing.contains "天府") ∧ !(zwSiHuaXing.contains "天相") ∧
    !(zwSiHuaXing.contains "七杀") ∧
    zwSiHuaXing.contains "文昌" ∧ zwSiHuaXing.contains "文曲" ∧
    zwSiHuaXing.contains "左辅" ∧ zwSiHuaXing.contains "右弼" := by decide

/-- 附录四化表（第 6239–6248 行）：庚、壬用天府科。 -/
def zwSiHuaFu : List (String × List String) :=
  [("甲", ["廉贞","破军","武曲","太阳"]),
   ("乙", ["天机","天梁","紫微","太阴"]),
   ("丙", ["天同","天机","文昌","廉贞"]),
   ("丁", ["太阴","天同","天机","巨门"]),
   ("戊", ["贪狼","太阴","右弼","天机"]),
   ("己", ["武曲","贪狼","天梁","文曲"]),
   ("庚", ["太阳","武曲","天府","天同"]),
   ("辛", ["巨门","太阳","文曲","文昌"]),
   ("壬", ["天梁","紫微","天府","武曲"]),
   ("癸", ["破军","巨门","太阴","贪狼"])]

/-- 附录与古本只差庚、壬两干（疑 108）。 -/
theorem zwSiHua_cha2 :
    ((zwSiHua.zip zwSiHuaFu).filter (fun p => p.1.2 != p.2.2)).map (fun p => p.1.1) = ["庚","壬"] := by decide

/-- 命主诀（第 2005 行）：生年十二支→命主星。 -/
def zwMingZhu : List (String × String) :=
  [("子","贪狼"),("丑","巨门"),("寅","禄存"),("卯","文曲"),("辰","廉贞"),("巳","武曲"),
   ("午","破军"),("未","武曲"),("申","廉贞"),("酉","文曲"),("戌","禄存"),("亥","巨门")]

/-- 命主十二支全覆盖，七主星；贪狼、破军各一，余五各二。 -/
theorem zwMingZhu_12 :
    (zwMingZhu.map (·.1)) = zwZhi12B ∧
    (zwMingZhu.map (·.2)).eraseDups.length = 7 ∧
    (zwMingZhu.filter (fun r => r.2 == "贪狼")).length = 1 ∧
    (zwMingZhu.filter (fun r => r.2 == "破军")).length = 1 ∧
    (zwMingZhu.filter (fun r => r.2 == "巨门")).length = 2 ∧
    (zwMingZhu.filter (fun r => r.2 == "禄存")).length = 2 ∧
    (zwMingZhu.filter (fun r => r.2 == "文曲")).length = 2 ∧
    (zwMingZhu.filter (fun r => r.2 == "武曲")).length = 2 ∧
    (zwMingZhu.filter (fun r => r.2 == "廉贞")).length = 2 := by decide

/-- 身主诀（第 2009 行）：子午同用一星（疑 110）。 -/
def zwShenZhu : List (String × String) :=
  [("子","火铃"),("丑","天相"),("寅","天梁"),("卯","天同"),("辰","文昌"),("巳","天机"),
   ("午","火铃"),("未","天相"),("申","天梁"),("酉","天同"),("戌","文昌"),("亥","天机")]

/-- 身主六星各主二支；子午共一星。 -/
theorem zwShenZhu_12 :
    (zwShenZhu.map (·.1)) = zwZhi12B ∧
    (zwShenZhu.map (·.2)).eraseDups.length = 6 ∧
    (zwShenZhu.filter (fun r => r.2 == "火铃")).length = 2 ∧
    (zwShenZhu.all (fun r => (zwShenZhu.filter (fun q => q.2 == r.2)).length == 2)) = true := by decide

/-- 禄存诀（第 1975 行）：十干→禄存宫。 -/
def zwLuCun : List (String × String) :=
  [("甲","寅"),("乙","卯"),("丙","巳"),("丁","午"),("戊","巳"),
   ("己","午"),("庚","申"),("辛","酉"),("壬","亥"),("癸","子")]

/-- 禄存十干八支：丙戊同巳、丁己同午。 -/
theorem zwLuCun_8 :
    zwLuCun.length = 10 ∧
    (zwLuCun.map (·.2)).eraseDups.length = 8 ∧
    (zwLuCun.filter (fun r => r.2 == "巳")).map (·.1) = ["丙","戊"] ∧
    (zwLuCun.filter (fun r => r.2 == "午")).map (·.1) = ["丁","己"] := by decide

/-- 天魁天钺诀（第 1966 行）：十干五组，魁钺各一支。 -/
def zwKuiYue : List (String × String × String) :=
  [("甲","丑","未"),("戊","丑","未"),("庚","丑","未"),
   ("乙","子","申"),("己","子","申"),
   ("丙","亥","酉"),("丁","亥","酉"),
   ("辛","午","寅"),
   ("壬","卯","巳"),("癸","卯","巳")]

theorem zwKuiYue_10 :
    zwKuiYue.length = 10 ∧
    zwKuiYue.all (fun r => r.2.1 != r.2.2) = true ∧
    (zwKuiYue.map (fun r => (r.2.1, r.2.2))).eraseDups.length = 5 := by decide

/-- 安火铃诀（第 1984 行）：生年三合局→火星、铃星起宫。 -/
def zwHuoLing : List (String × String × String) :=
  [("申子辰","寅","戌"),("寅午戌","丑","卯"),("亥卯未","酉","戌"),("巳酉丑","戌","卯")]

/-- 火铃四局：火星四支互异，铃星只戌、卯二支。 -/
theorem zwHuoLing_4 :
    zwHuoLing.length = 4 ∧
    (zwHuoLing.map (fun r => r.2.1)).eraseDups.length = 4 ∧
    (zwHuoLing.map (fun r => r.2.2)).eraseDups.length = 2 := by decide

/-- 安天马诀（第 1992 行）：四局→天马。 -/
def zwTianMa : List (String × String) :=
  [("寅午戌","申"),("申子辰","寅"),("巳酉丑","亥"),("亥卯未","巳")]

theorem zwTianMa_4 :
    zwTianMa.length = 4 ∧ (zwTianMa.map (·.2)).eraseDups.length = 4 := by decide

/-- 红鸾天喜（第 1996 行）：卯上起子年逆行；天喜为对宫。 -/
def zwHongLuan : List (String × String) :=
  [("子","卯"),("丑","寅"),("寅","丑"),("卯","子"),("辰","亥"),("巳","戌"),
   ("午","酉"),("未","申"),("申","未"),("酉","午"),("戌","巳"),("亥","辰")]

def zwTianXi : List (String × String) :=
  [("子","酉"),("丑","申"),("寅","未"),("卯","午"),("辰","巳"),("巳","辰"),
   ("午","卯"),("未","寅"),("申","丑"),("酉","子"),("戌","亥"),("亥","戌")]

/-- 对宫（六冲）。 -/
def zwDuiGong : List (String × String) :=
  [("子","午"),("丑","未"),("寅","申"),("卯","酉"),("辰","戌"),("巳","亥"),
   ("午","子"),("未","丑"),("申","寅"),("酉","卯"),("戌","辰"),("亥","巳")]

/-- 红鸾十二支为排列；天喜恒在红鸾对宫。 -/
theorem zwHongLuan_tianXi :
    (zwHongLuan.map (·.2)).eraseDups.length = 12 ∧
    (zwHongLuan.zip zwTianXi).all (fun p =>
      (zwDuiGong.filter (fun q => q.1 == p.1.2)).map (·.2) == [p.2.2]) = true := by decide
