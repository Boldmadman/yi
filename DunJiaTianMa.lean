/-!
# 遁甲演义 · 月将加时、天三门、地四户、地私门

《遁甲演义》卷一「天三门地四户」：
「正月亥，二月戌，三月酉，四月申，五月未，六月午，七月巳，八月辰，
九月卯，十月寅，十一月丑，十二月子。」（十二月将）
「以月将加时支，顺数也。」
「用时支上加月建，建除满平一顺流……除定危开为地户。」
「六合太阴太常君，三辰元是地私门。」
「自亥至辰，阴阳贵顺行，自巳至戌，阴阳贵逆行。」
「阳贵诗曰：庚戊见牛甲在羊，乙猴己鼠丙鸡方。丁猪癸蛇壬是兔，六辛逢虎贵为阳。」
「阴贵诗曰：甲贵阴牛庚戊羊，乙阴在鼠己猴乡。丙猪丁鸡辛遇马，壬蛇癸兔属阴方。」

钉死命题：
1. 月将正月亥（11）逐月退一支至十二月子（0）；天马＝月将加时顺数至卯所在之支，
   闭式 (4+m+h) mod 12，十二月的十二时 144 组全合；正月午时天马在戌。
2. 天三门＝天马、天马+4、天马+6（太冲、小吉、从魁），正月午时在戌、寅、辰。
3. 地四户＝时支 +1、+4、+7、+10（除、定、危、开），不随月建移位；九月巳时在午酉子卯。
4. 阳贵、阴贵两表各十项，戊庚同宫，阴阳两表逐干皆异。
5. 十二神自贵人起，贵人临亥至辰顺行、临巳至戌逆行；
   地私门三辰＝六合、太常、太阴；书举五例（甲日辰时阳贵、阴贵，甲日卯时阳贵，
   甲日午时阴贵，甲日子时阳贵）逐一吻合。

纯 core Lean 4.36，零 sorry。
-/

/- 十二支序：子0 丑1 寅2 卯3 辰4 巳5 午6 未7 申8 酉9 戌10 亥11。 -/

/-- 月将：正月登明亥11，逐月退一支至十二月神后子0。 -/
def yueJiang (m : Nat) : Nat := (11 + 12 - m) % 12

/-- 十二月将表。 -/
theorem yueJiang_list :
    ((List.range 12).map yueJiang) = [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] := by
  decide

/-- 月将加时：天盘支 x 所临地盘之支。 -/
def diZhiOf (m h x : Nat) : Nat := (h + x + 12 - yueJiang m) % 12

/-- 天马：月将加时，顺数至卯（太冲）所在之支。 -/
def tianMa (m h : Nat) : Nat := diZhiOf m h 3

/-- 天马闭式：正月起辰，逐月逐时各进一支；(4+m+h) mod 12，144 组全合。 -/
theorem tianMa_144 :
    (List.range 12).all (fun m =>
      (List.range 12).all (fun h => tianMa m h == (4 + m + h) % 12)) = true := by
  decide

/-- 天马书例：正月午时天马在戌（10）。 -/
theorem tianMa_zhengYue_wuShi :
    tianMa 0 6 = 10 := by
  decide

/-- 天三门：太冲（天马）、小吉（天马+4）、从魁（天马+6）。 -/
def tianSanMen (m h : Nat) : List Nat :=
  [tianMa m h, (tianMa m h + 4) % 12, (tianMa m h + 6) % 12]

/-- 天三门书例：正月午时在戌（10）、寅（2）、辰（4）。 -/
theorem tianSanMen_zhengYue_wuShi :
    tianSanMen 0 6 = [10, 2, 4] := by
  decide

/-- 亭亭：天马退三支。 -/
def tingTing (m h : Nat) : Nat := (tianMa m h + 9) % 12

/-- 月建：正月建寅（2），逐月进一支。 -/
def yueJian (m : Nat) : Nat := (m + 2) % 12

/-- 地四户：时支 +1、+4、+7、+10（除、定、危、开）。 -/
def diSiHu (h : Nat) : List Nat := [(h + 1) % 12, (h +4) % 12, (h + 7) % 12, (h + 10) % 12]

/-- 地四户书例：九月（建戌）巳时在午（6）、酉（9）、子（0）、卯（3）。 -/
theorem diSiHu_jiuYue_siShi :
    yueJian 8 = 10 ∧ diSiHu 5 = [6, 9, 0, 3] := by
  decide

/-- 阳贵人表（甲起）：甲未、乙申、丙酉、丁亥、戊丑、己子、庚丑、辛寅、壬卯、癸巳。 -/
def yangGui : List Nat := [7, 8, 9, 11, 1, 0, 1, 2, 3, 5]

/-- 阴贵人表（甲起）：甲丑、乙子、丙亥、丁酉、戊未、己申、庚未、辛午、壬巳、癸卯。 -/
def yinGui : List Nat := [1, 0, 11, 9, 7, 8, 7, 6, 5, 3]

/-- 阳贵诗：庚戊见牛（丑）、甲在羊（未）、乙猴（申）、己鼠（子）、丙鸡（酉）、
    丁猪（亥）、癸蛇（巳）、壬兔（卯）、辛虎（寅）。 -/
theorem yangGui_shi :
    yangGui.getD 0 0 = 7 ∧ yangGui.getD 1 0 = 8 ∧ yangGui.getD 2 0 = 9 ∧
    yangGui.getD 3 0 = 11 ∧ yangGui.getD 4 0 = 1 ∧ yangGui.getD 5 0 = 0 ∧
    yangGui.getD 6 0 = 1 ∧ yangGui.getD 7 0 = 2 ∧ yangGui.getD 8 0 = 3 ∧
    yangGui.getD 9 0 = 5 := by
  decide

/-- 阴贵诗：甲牛（丑）、庚戊羊（未）、乙鼠（子）、己猴（申）、丙猪（亥）、
    丁鸡（酉）、辛马（午）、壬蛇（巳）、癸兔（卯）。 -/
theorem yinGui_shi :
    yinGui.getD 0 0 = 1 ∧ yinGui.getD 1 0 = 0 ∧ yinGui.getD 2 0 = 11 ∧
    yinGui.getD 3 0 = 9 ∧ yinGui.getD 4 0 = 7 ∧ yinGui.getD 5 0 = 8 ∧
    yinGui.getD 6 0 = 7 ∧ yinGui.getD 7 0 = 6 ∧ yinGui.getD 8 0 = 5 ∧
    yinGui.getD 9 0 = 3 := by
  decide

/-- 戊庚同宫：阳贵皆丑、阴贵皆未。 -/
theorem wu_geng_tong_gong :
    yangGui.getD 4 0 = yangGui.getD 6 0 ∧ yinGui.getD 4 0 = yinGui.getD 6 0 := by
  decide

/-- 阴阳两表逐干皆异：十干阴阳贵不同位。 -/
theorem yin_yang_gui_differ :
    (List.range 10).all (fun d => yangGui.getD d 0 != yinGui.getD d 0) = true := by
  decide

/-- 十二神（自贵人起）：贵人、螣蛇、朱雀、六合、勾陈、青龙、天空、白虎、太常、玄武、太阴、天后。 -/
def shiErShen : List String :=
  ["贵人", "螣蛇", "朱雀", "六合", "勾陈", "青龙", "天空", "白虎", "太常", "玄武", "太阴", "天后"]

/-- 贵人临地盘之支（月将加时）。 -/
def guiLinDi (m h gui : Nat) : Nat := diZhiOf m h gui

/-- 顺逆：贵人临亥至辰（11、0..4）顺行，临巳至戌（5..10）逆行。 -/
def shunXing (g : Nat) : Bool := g == 11 || g ≤ 4

/-- 第 i 神所临之支：自贵人起顺行或逆行。 -/
def shenAt (gui i : Nat) : Nat :=
  if shunXing gui then (gui + i) % 12 else (gui + 144 - i) % 12

/-- 地私门三辰：六合（3）、太常（8）、太阴（10）。 -/
def diSiMen (m h gui : Nat) : List Nat :=
  let g := guiLinDi m h gui
  [shenAt g 3, shenAt g 8, shenAt g 10]

/-- 例1：正月甲日辰时，阳贵未到子（0），顺行：六合卯3、太常申8、太阴戌10。 -/
theorem diSiMen_li1 :
    guiLinDi 0 4 (yangGui.getD 0 0) = 0 ∧
    diSiMen 0 4 (yangGui.getD 0 0) = [3, 8, 10] := by
  decide

/-- 例2：正月甲日辰时，阴贵丑到午（6），逆行：六合卯3、太常戌10、太阴申8。 -/
theorem diSiMen_li2 :
    guiLinDi 0 4 (yinGui.getD 0 0) = 6 ∧
    diSiMen 0 4 (yinGui.getD 0 0) = [3, 10, 8] := by
  decide

/-- 例3：甲日卯时，阳贵未到亥（11），顺行：六合寅2、太常未7、太阴酉9。 -/
theorem diSiMen_li3 :
    guiLinDi 0 3 (yangGui.getD 0 0) = 11 ∧
    diSiMen 0 3 (yangGui.getD 0 0) = [2, 7, 9] := by
  decide

/-- 例4：甲日午时，阴贵丑到申（8），逆行：六合巳5、太常子0、太阴戌10。 -/
theorem diSiMen_li4 :
    guiLinDi 0 6 (yinGui.getD 0 0) = 8 ∧
    diSiMen 0 6 (yinGui.getD 0 0) = [5, 0, 10] := by
  decide

/-- 例5：甲日子时，阳贵未到申（8），逆行：六合巳5、太常子0、太阴戌10。 -/
theorem diSiMen_li5 :
    guiLinDi 0 0 (yangGui.getD 0 0) = 8 ∧
    diSiMen 0 0 (yangGui.getD 0 0) = [5, 0, 10] := by
  decide
