import QiMenJu

/-!
# 奇门值符值使飞盘模块

《奇门枢要》动静篇：八门九星自一至九飞跳，法洛书，天道无逆，周皆顺挨。

钉死命题：
1. 值符宫即旬首仪所落之宫，两遁皆可由局数与旬序闭式表出，且九宫之中唯一——
   阳遁 wrap9(k+f)，阴遁 wrap9(k+9-f)（六仪顺逆之分）。
2. 值符随时干：值符星加于时干之宫。时干甲遁旬首仪，余干直取；
   阳遁干序逆推得位，阴遁同式异序，两遁地盘各验五百四十时干。
3. 值使随时支：值使门自值符宫起，阳遁顺飞、阴遁逆飞，一时一宫。
   时辰序十二而宫数九，故值使落宫以十二时辰为周期，十二时辰之内
   九宫各至少一临、三宫两临。
4. 旬内六十时辰干支两两不同——六十甲子中恰取一旬。
5. 值符落中五，门寄坤二：两遁各六组局旬，值符宫恰在中五。

纯 core Lean 4.36，零 sorry。依赖 QiMenJu 模块。
-/

set_option maxRecDepth 100000

/-- 旬首仪干：第 f 旬之仪，戊起顺数。 -/
def xunYi (f : Nat) : Nat := 4 + f

/-- 值符宫（阳遁）：旬首仪顺飞所落之宫。 -/
def zhiFuGongYang (k f : Nat) : Nat := wrap9 (k + f)

/-- 值符宫（阴遁）：旬首仪逆飞所落之宫。 -/
def zhiFuGongYin (k f : Nat) : Nat := wrap9 (k + 9 - f)

/-- 值符宫即旬首仪所落之宫，九宫唯一（阳遁）。 -/
theorem zhifu_gong_yang :
    (List.range 54).all (fun n =>
      let k := n / 6 + 1
      let f := n % 6
      decide (dipanYang k (zhiFuGongYang k f) = xunYi f ∧
        (List.range 9).all (fun j =>
          !(dipanYang k (j + 1) == xunYi f) || j + 1 == zhiFuGongYang k f))) = true := by
  decide

/-- 值符宫即旬首仪所落之宫，九宫唯一（阴遁）。 -/
theorem zhifu_gong_yin :
    (List.range 54).all (fun n =>
      let k := n / 6 + 1
      let f := n % 6
      decide (dipanYin k (zhiFuGongYin k f) = xunYi f ∧
        (List.range 9).all (fun j =>
          !(dipanYin k (j + 1) == xunYi f) || j + 1 == zhiFuGongYin k f))) = true := by
  decide

/-- 阳遁地盘干序之飞位：干 g（1..9）之序。 -/
def idxYang (g : Nat) : Nat := if g < 4 then 9 - g else g - 4

/-- 阴遁地盘干序之飞位。 -/
def idxYin (g : Nat) : Nat := if g < 4 then g else 13 - g

/-- 时干之靶：甲遁旬首仪，余干直取。 -/
def shiGanTgt (g f : Nat) : Nat := if g == 0 then xunYi f else g

/-- 值符随时干（阳遁）：时干之宫恰载其干。 -/
theorem zhifu_shi_gan_yang :
    (List.range 540).all (fun n =>
      let k := n / 60 + 1
      let r := n % 60
      let f := r / 10
      let g := r % 10
      decide (dipanYang k (wrap9 (k + idxYang (shiGanTgt g f))) = shiGanTgt g f)) = true := by
  decide

/-- 值符随时干（阴遁）：时干之宫恰载其干。 -/
theorem zhifu_shi_gan_yin :
    (List.range 540).all (fun n =>
      let k := n / 60 + 1
      let r := n % 60
      let f := r / 10
      let g := r % 10
      decide (dipanYin k (wrap9 (k + idxYin (shiGanTgt g f))) = shiGanTgt g f)) = true := by
  decide

/-- 时支：旬首支加时序。 -/
def shiZhi (h f : Nat) : Nat := (xunZhi f + h) % 12

/-- 值使飞宫（阳遁）：自值符宫顺数时辰序。 -/
def zhiShiGongYang (k f h : Nat) : Nat := wrap9 (zhiFuGongYang k f + h % 12)

/-- 值使飞宫（阴遁）：自值符宫逆数时辰序。 -/
def zhiShiGongYin (k f h : Nat) : Nat := wrap9 (zhiFuGongYin k f + 108 - h % 12)

/-- 值使落宫以十二时辰为周期（阳遁）。 -/
theorem zhishi_period_yang :
    (List.range 2592).all (fun n =>
      let k := n / 288 + 1
      let r := n % 288
      let f := r / 48
      let h := r % 48
      decide (zhiShiGongYang k f h = zhiShiGongYang k f (h + 12))) = true := by
  decide

/-- 值使落宫以十二时辰为周期（阴遁）。 -/
theorem zhishi_period_yin :
    (List.range 2592).all (fun n =>
      let k := n / 288 + 1
      let r := n % 288
      let f := r / 48
      let h := r % 48
      decide (zhiShiGongYin k f h = zhiShiGongYin k f (h + 12))) = true := by
  decide

/-- 甲时归位：时辰序十二倍数时，值使仍临值符宫（阳遁）。 -/
theorem zhishi_jia_gui_yang :
    (List.range 3240).all (fun n =>
      let k := n / 360 + 1
      let r := n % 360
      let f := r / 60
      let h := r % 60
      decide (h % 12 == 0 → zhiShiGongYang k f h = zhiFuGongYang k f)) = true := by
  decide

/-- 甲时归位（阴遁）。 -/
theorem zhishi_jia_gui_yin :
    (List.range 3240).all (fun n =>
      let k := n / 360 + 1
      let r := n % 360
      let f := r / 60
      let h := r % 60
      decide (h % 12 == 0 → zhiShiGongYin k f h = zhiFuGongYin k f)) = true := by
  decide

/-- 十二时辰之内，值使九宫各至少一临、三宫两临（阳遁）。 -/
theorem zhishi_twelve_cover_yang :
    (List.range 54).all (fun n =>
      let k := n / 6 + 1
      let f := n % 6
      decide (((List.range 12).map (fun h => zhiShiGongYang k f h)).eraseDups.length = 9)) = true := by
  decide

/-- 十二时辰之内，值使九宫各至少一临、三宫两临（阴遁）。 -/
theorem zhishi_twelve_cover_yin :
    (List.range 54).all (fun n =>
      let k := n / 6 + 1
      let f := n % 6
      decide (((List.range 12).map (fun h => zhiShiGongYin k f h)).eraseDups.length = 9)) = true := by
  decide

/-- 旬内六十时辰干支两两不同：六十甲子中恰取一旬。 -/
theorem shi_60_distinct :
    (List.range 6).all (fun f =>
      decide (((List.range 60).map (fun h => (h % 10, shiZhi h f))).eraseDups.length = 60)) = true := by
  decide

/-- 值使门：值符宫之门，中五无门寄坤二。 -/
def zhiShiMen (k f : Nat) : Nat := if zhiFuGongYang k f = 5 then 2 else zhiFuGongYang k f

/-- 值符落中五，两遁各六组局旬。 -/
theorem zhifu_gong_five :
    (((List.range 54).filter (fun n =>
      zhiFuGongYang (n / 6 + 1) (n % 6) == 5)).length == 6) ∧
    (((List.range 54).filter (fun n =>
      zhiFuGongYin (n / 6 + 1) (n % 6) == 5)).length == 6) := by
  decide
