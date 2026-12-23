import DunJiaSuanLi

/-!
# 遁甲演义 · 三遁

《遁甲演义》卷二「天遁」「地遁」「人遁」三篇：
歌曰「生门六丙合六丁，此为天遁自分明。开门六乙合六己，地遁如斯而已矣。
休门六丁共太阴，欲求人遁无过此。」
经曰：天遁上盘六丙、中盘生门、下盘六丁；地遁上盘六乙、中盘开门、下盘六己；
人遁上盘六丁、中盘休门、下盘太阴。

五则算例：
天遁：阳遁四局乙酉时（丙临丁于一宫）；阴遁六局庚申时（丙临丁于九宫）。
地遁：阳遁一局辛卯时（乙临己于二宫）；阴遁九局丙寅时（乙临己于八宫）。
人遁：阳遁七局丙子时（丁临休门太阴于六宫）。

钉死命题：
1. 天遁：天盘丙、生门、地盘丁同宫；两例（阳四乙酉一宫、阴六庚申九宫）各恰一宫。
2. 地遁：天盘乙、开门、地盘己同宫；两例（阳一辛卯二宫、阴九丙寅八宫）各恰一宫。
3. 人遁：天盘丁、休门、太阴同宫；阳七丙子六宫恰一宫。
4. 五例合起来正合歌诀三条件，无别宫可代。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 时干在地盘之宫（阳遁）。 -/
def shiGanGongYang (k f h : Nat) : Nat := gongOfGanYang k (shiGan f h)

/-- 时干在地盘之宫（阴遁）。 -/
def shiGanGongYin (k f h : Nat) : Nat := gongOfGanYin k (shiGan f h)

/-- 地盘宫 g 是否载 stem（中五寄坤二）。 -/
def diGanAt (k : Nat) (yang : Bool) (g stem : Nat) : Bool :=
  let dp := if yang then dipanYang k g else dipanYin k g
  let dp5 := if yang then dipanYang k 5 else dipanYin k 5
  (dp == stem) || (g == 2 && dp5 == stem)

/-- 天遁：天盘丙、生门、地盘丁同宫。 -/
def tianDunAt (k : Nat) (yang : Bool) (f h g : Nat) : Bool :=
  let zf := if yang then zfGongYang k f else zfGongYin k f
  let dst := if yang then shiGanGongYang k f h else shiGanGongYin k f h
  let zs := if yang then zhiShiGongYang k f h else zhiShiGongYin k f h
  tianGanAt k yang zf dst g 2 && (menAtGong zf zs g == "生") && diGanAt k yang g 3

/-- 地遁：天盘乙、开门、地盘己同宫。 -/
def diDunAt (k : Nat) (yang : Bool) (f h g : Nat) : Bool :=
  let zf := if yang then zfGongYang k f else zfGongYin k f
  let dst := if yang then shiGanGongYang k f h else shiGanGongYin k f h
  let zs := if yang then zhiShiGongYang k f h else zhiShiGongYin k f h
  tianGanAt k yang zf dst g 1 && (menAtGong zf zs g == "开") && diGanAt k yang g 5

/-- 人遁：天盘丁、休门、太阴同宫。 -/
def renDunAt (k : Nat) (yang : Bool) (f h g : Nat) : Bool :=
  let zf := if yang then zfGongYang k f else zfGongYin k f
  let dst := if yang then shiGanGongYang k f h else shiGanGongYin k f h
  let zs := if yang then zhiShiGongYang k f h else zhiShiGongYin k f h
  tianGanAt k yang zf dst g 3 && (menAtGong zf zs g == "休") && (shenGong (ji2 dst) yang 2 == g)

/-- 天遁两例：阳四局乙酉时在一宫；阴六局庚申时在九宫；各恰一宫。 -/
theorem tianDun_liang_li :
    ((List.range 9).filter (fun i => tianDunAt 4 true 2 1 (i + 1))) = [0] ∧
    ((List.range 9).filter (fun i => tianDunAt 6 false 5 6 (i + 1))) = [8] := by
  decide

/-- 地遁两例：阳一局辛卯时在二宫；阴九局丙寅时在八宫；各恰一宫。 -/
theorem diDun_liang_li :
    ((List.range 9).filter (fun i => diDunAt 1 true 2 7 (i + 1))) = [1] ∧
    ((List.range 9).filter (fun i => diDunAt 9 false 0 2 (i + 1))) = [7] := by
  decide

/-- 人遁一例：阳七局丙子时在六宫；恰一宫。 -/
theorem renDun_yi_li :
    ((List.range 9).filter (fun i => renDunAt 7 true 1 2 (i + 1))) = [5] := by
  decide

/-- 五例三遁：三条件同宫，歌诀无误。 -/
theorem sanDun_wu_li :
    tianDunAt 4 true 2 1 1 = true ∧ tianDunAt 6 false 5 6 9 = true ∧
    diDunAt 1 true 2 7 2 = true ∧ diDunAt 9 false 0 2 8 = true ∧
    renDunAt 7 true 1 2 6 = true := by
  decide
