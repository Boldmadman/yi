/-!
# 后天阳宅必应 · 六十甲子纳音三用（底本 b6_06 李胡山《后天阳宅必应》p79–p96、p109–p113）

钉死命题：
1. 六十甲子纳音五行：三十对干支各管一对（甲子乙丑金、丙寅丁卯火……壬戌癸亥水），
   六十干支五行各十二（金木水火土均分），无遗无重。
2. 六十甲子安床编（p90–p96）：六十年逐年列「年五行＋安床吉方＋孕生男月」，年五行即该年干支之纳音；
   六十条全合纳音（读图补回庚辰、辛巳、壬寅、乙巳、丙辰、戊午、壬戌七条，六十甲子无遗无重）。
3. 一百二十分金＝六十甲子重出两次（每干支二分金）；底本称「实用四十八分金，七十二分金不能用」。
   四十八分金＝天干属丙丁庚辛之二十四干支各二分金：丙六、丁六、庚六、辛六。
4. 四十八分金纳音计数：土八、金四、火四、水四、木四；重出二分金即土十六、金八、火八、水八、木八，
   恰合底本所印「金八、木八、水八、火八、土十六」。
5. 七十二不用之分金＝天干属甲乙戊己壬癸之三十六干支各二；可用与不用四分十干，无交无遗。
6. 二十四山变性五行（p109，外盘阴地用）：乾丙乙子寅辰金、艮庚丁卯巳未水、巽壬辛午申戌木、
   坤甲癸酉亥丑火——四组各六山，无土，每组三支连三加三干维；与第四批吴友本 p30 全同。
7. 二十四山三向（p109）：天向八（乾艮巽坤子午卯酉）、人向八（乙丁辛癸寅申巳亥）、
   地向八（甲丙庚壬辰戌丑未），三组各八山，恰分二十四山。
8. 四维借禄（p109）：巽借丙禄、艮借甲禄、坤借庚禄、乾借壬禄（四维各借邻干之禄）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace HouTianNaYin

/-- 五行码：0 木、1 火、2 土、3 金、4 水。 -/
def htnWxName : List String := ["木","火","土","金","水"]

/-- 十干。 -/
def htnGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 十二支。 -/
def htnZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 六十甲子（阳干配阳支，依次相续）。 -/
def htnJiaZi : List String :=
  (List.range 60).map (fun i => htnGan.getD (i % 10) "" ++ htnZhi.getD (i % 12) "")

/-- 六十甲子纳音五行（三十对，每对同五行）：金火木土金火水土金木水土火木水金火木土金火水土金木水土火木水。 -/
def htnNaYin : List Nat :=
  [3,3,1,1,0,0,2,2,3,3,1,1,4,4,2,2,3,3,0,0,4,4,2,2,1,1,0,0,4,4,
   3,3,1,1,0,0,2,2,3,3,1,1,4,4,2,2,3,3,0,0,4,4,2,2,1,1,0,0,4,4]

/-- 干支之纳音五行。 -/
def htnWxOf (gz : String) : Nat :=
  ((List.range 60).filter (fun i => htnJiaZi.getD i "" == gz)).map (fun i => htnNaYin.getD i 9) |>.headD 9

/-- 六十甲子无遗无重；纳音六十条与干支一一相配；五行各十二。 -/
theorem htn_jiazi60 :
    htnJiaZi.length == 60 ∧ htnJiaZi.eraseDups.length == 60 ∧
    htnNaYin.length == 60 ∧
    (htnNaYin.filter (· == 0)).length == 12 ∧ (htnNaYin.filter (· == 1)).length == 12 ∧
    (htnNaYin.filter (· == 2)).length == 12 ∧ (htnNaYin.filter (· == 3)).length == 12 ∧
    (htnNaYin.filter (· == 4)).length == 12 := by decide

/-- 纳音成对：同对两干支同五行（六十条两两相同，三十对）。 -/
theorem htn_pair :
    ((List.range 30).all (fun k => htnNaYin.getD (2 * k) 9 == htnNaYin.getD (2 * k + 1) 9)) = true ∧
    ((List.range 30).all (fun k => htnJiaZi.getD (2 * k) "" != htnJiaZi.getD (2 * k + 1) "")) = true := by decide

/-- 纳音首末与常见口诀相合：甲子乙丑金、丙寅丁卯火、壬戌癸亥水。 -/
theorem htn_naYin_spot :
    htnWxOf "甲子" == 3 ∧ htnWxOf "乙丑" == 3 ∧ htnWxOf "丙寅" == 1 ∧ htnWxOf "丁卯" == 1 ∧
    htnWxOf "壬戌" == 4 ∧ htnWxOf "癸亥" == 4 ∧ htnWxOf "庚辰" == 3 ∧ htnWxOf "己未" == 1 := by decide

/-- 六十甲子安床编之年五行（六十条）：干支、五行。读图补回庚辰、辛巳、壬寅、乙巳、丙辰、戊午、壬戌七条。 -/
def htnAnChuang : List (String × Nat) :=
  [("癸酉",3),("壬申",3),("辛未",2),("庚午",2),("己巳",0),("乙丑",3),("甲子",3),("戊辰",0),("丁卯",1),("丙寅",1),
   ("甲戌",1),("壬午",0),("己卯",2),("戊寅",2),("丁丑",4),("丙子",4),("乙亥",1),
   ("辛卯",0),("庚寅",0),("癸未",0),("己丑",1),("戊子",1),("丁亥",2),("丙戌",2),("乙酉",4),("甲申",4),
   ("庚子",2),("己亥",0),("戊戌",0),("丁酉",1),("丙申",1),("甲午",3),("癸巳",4),("壬辰",4),("乙未",3),
   ("己酉",2),("戊申",2),("丁未",4),("丙午",4),("甲辰",1),("癸卯",3),("辛丑",2),
   ("丁巳",2),("乙卯",4),("甲寅",4),("癸丑",0),("壬子",0),("辛亥",3),("庚戌",3),
   ("癸亥",4),("辛酉",0),("庚申",0),("己未",1),
   ("庚辰",3),("辛巳",3),("壬寅",3),("乙巳",1),("丙辰",2),("戊午",1),("壬戌",4)]

/-- 安床编六十年年五行全合纳音；六十甲子无遗无重（读图补回七条后满数）。 -/
theorem htn_anchuang_ok :
    htnAnChuang.length == 60 ∧
    (htnAnChuang.all (fun t => htnWxOf t.1 == t.2)) = true ∧
    (htnAnChuang.map (·.1)).eraseDups.length == 60 ∧
    (htnAnChuang.all (fun t => htnJiaZi.contains t.1)) = true ∧
    ((htnJiaZi.filter (fun g => !(htnAnChuang.map (·.1)).contains g)) == []) := by decide

/-- 读图补回七条之安床正吉方（p91/p94/p95/p96 影印）：干支、吉方二十四山。 -/
def htnAnChuangJiFang7 : List (String × List String) :=
  [("庚辰",["酉","丑","巳"]),("辛巳",["午"]),("壬寅",["卯","未"]),
   ("乙巳",["午","戌"]),("丙辰",["酉","丑"]),("戊午",["未"]),("壬戌",["亥"])]

/-- 七条补回之吉方皆在二十四山内，干支皆在六十甲子内，无重。 -/
theorem htn_anchuang_fang7 :
    htnAnChuangJiFang7.length == 7 ∧
    (htnAnChuangJiFang7.map (·.1)).eraseDups.length == 7 ∧
    (htnAnChuangJiFang7.all (fun t => htnJiaZi.contains t.1)) = true ∧
    (htnAnChuangJiFang7.all (fun t => t.2.all (fun s =>
      (["乾","艮","巽","坤","子","午","卯","酉","乙","丁","辛","癸","寅","申","巳","亥",
        "甲","丙","庚","壬","辰","戌","丑","未"]).contains s))) = true := by decide

/-- 丙丁庚辛四干在六十甲子中的位次（四十八分金所取）。 -/
def htnKeIdx : List Nat :=
  (List.range 60).filter (fun i => (["丙","丁","庚","辛"]).contains (htnGan.getD (i % 10) ""))

/-- 四十八分金之二十四干支：天干属丙丁庚辛者（丙六、丁六、庚六、辛六）。 -/
def htnFenJin48 : List String :=
  ["丙寅","丁卯","庚午","辛未","丙子","丁丑","庚辰","辛巳","丙戌","丁亥","庚寅","辛卯",
   "丙申","丁酉","庚子","辛丑","丙午","丁未","庚戌","辛亥","丙辰","丁巳","庚申","辛酉"]

/-- 四十八分金干支即六十甲子中天干属丙丁庚辛者，二十四条无遗无重。 -/
theorem htn_fenjin48_list :
    htnFenJin48.length == 24 ∧ htnFenJin48.eraseDups.length == 24 ∧
    (htnFenJin48 == htnKeIdx.map (fun i => htnJiaZi.getD i "")) ∧
    htnKeIdx.length == 24 ∧
    ((List.range 60).all (fun i => !(htnFenJin48.contains (htnJiaZi.getD i "")) ||
      (["丙","丁","庚","辛"]).contains (htnGan.getD (i % 10) ""))) = true := by decide

/-- 四十八分金纳音计数：土八、金四、火四、水四、木四；重出二分金即土十六、金八、火八、水八、木八。 -/
theorem htn_fenjin48_wx :
    (htnFenJin48.map htnWxOf).length == 24 ∧
    ((htnFenJin48.map htnWxOf).filter (· == 2)).length == 8 ∧
    ((htnFenJin48.map htnWxOf).filter (· == 3)).length == 4 ∧
    ((htnFenJin48.map htnWxOf).filter (· == 1)).length == 4 ∧
    ((htnFenJin48.map htnWxOf).filter (· == 4)).length == 4 ∧
    ((htnFenJin48.map htnWxOf).filter (· == 0)).length == 4 ∧
    8 * 2 == 16 ∧ 4 * 2 == 8 := by decide

/-- 可用与不用四分十干：可用丙丁庚辛（二十四干支），不用甲乙戊己壬癸（三十六干支）；一百二十分金＝六十甲子重出二次。 -/
theorem htn_fenjin_partition :
    htnKeIdx.length == 24 ∧
    ((List.range 60).filter (fun i => (["甲","乙","戊","己","壬","癸"]).contains (htnGan.getD (i % 10) ""))).length == 36 ∧
    24 + 36 == 60 ∧ 48 + 72 == 120 ∧ 24 * 2 == 48 := by decide

/-- 二十四山变性五行（p109，外盘阴地用）：四组各六山，无土。 -/
def htnBian : List (Nat × List String) :=
  [(3,["乾","丙","乙","子","寅","辰"]),
   (4,["艮","庚","丁","卯","巳","未"]),
   (0,["巽","壬","辛","午","申","戌"]),
   (1,["坤","甲","癸","酉","亥","丑"])]

/-- 变性五行四组各六山、无土、二十四山无遗无重，每组三支连三加三干维。 -/
theorem htn_bian_cover :
    htnBian.length == 4 ∧
    (htnBian.all (fun t => t.2.length == 6)) = true ∧
    (htnBian.all (fun t => t.1 != 2)) = true ∧
    ((htnBian.map (fun t => t.2)).flatten).eraseDups.length == 24 ∧
    (htnBian.all (fun t =>
      (t.2.filter (fun s => (["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]).contains s)).length == 3)) = true := by decide

/-- 二十四山三向：天向八、人向八、地向八，恰分二十四山。 -/
def htnTianXiang : List String := ["乾","艮","巽","坤","子","午","卯","酉"]
def htnRenXiang : List String := ["乙","丁","辛","癸","寅","申","巳","亥"]
def htnDiXiang : List String := ["甲","丙","庚","壬","辰","戌","丑","未"]

theorem htn_san_xiang :
    htnTianXiang.length == 8 ∧ htnRenXiang.length == 8 ∧ htnDiXiang.length == 8 ∧
    (htnTianXiang ++ htnRenXiang ++ htnDiXiang).eraseDups.length == 24 ∧
    ((htnTianXiang ++ htnRenXiang ++ htnDiXiang).all (fun s =>
      (htnBian.map (fun t => t.2)).flatten.contains s)) = true := by decide

/-- 四维借禄（p109）：巽借丙禄、艮借甲禄、坤借庚禄、乾借壬禄。 -/
def htnJieLu : List (String × String) :=
  [("巽","丙"),("艮","甲"),("坤","庚"),("乾","壬")]

theorem htn_jielu :
    htnJieLu.length == 4 ∧ (htnJieLu.map (·.1)).eraseDups.length == 4 ∧
    (htnJieLu.all (fun t => htnGan.contains t.2 && (["乾","艮","巽","坤"]).contains t.1)) = true := by decide

end HouTianNaYin
