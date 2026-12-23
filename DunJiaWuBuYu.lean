import DunJiaSuanLi

/-!
# 遁甲演义 · 五不遇时

《遁甲演义》卷二「五不遇」：
「甲日庚午时，乙日辛巳时，丙日壬辰时，丁日癸卯时，戊日甲寅时，
己日乙丑时，庚日丙子时，辛日丁酉时，壬日戊申时，癸日己未时，
乃时干克日干，阳克阳干，阴克阴干。」

钉死命题：
1. 时干 = 日干 + 6（mod 10）：甲庚、乙辛、丙壬、丁癸、戊甲、己乙、庚丙、辛丁、壬戊、癸己。
2. 时支 = (6 − 日干) mod 10：十例恰落子至酉十支，无戌亥。
3. 十例由五鼠遁（日干→子时干 = (日干 mod 5)·2）推出，与直陈十例吻合。
4. 阳克阳、阴克阴：日干与时干同奇偶。
5. 时干五行克日干五行：金克木、水克火、木克土、火克金、土克水。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 五不遇时干：日干 + 6（mod 10）。 -/
def wuBuYuGan (d : Nat) : Nat := (d + 6) % 10

/-- 五不遇时支：(6 − 日干) mod 10，即旬内位置。 -/
def wuBuYuZhi (d : Nat) : Nat := (6 + 10 - d) % 10

/-- 五鼠遁：日干 d 之子时干 = (d mod 5)·2。 -/
def wuShuDun (d : Nat) : Nat := (d % 5) * 2

/-- 五不遇十例：时干由五鼠遁推出，与日干 + 6 一致。 -/
theorem wuBuYu_shi_gan :
    (List.range 10).all (fun d =>
      decide ((wuShuDun d + wuBuYuZhi d) % 10 = wuBuYuGan d)) = true := by
  decide

/-- 十例干支对：甲日庚午 … 癸日己未。 -/
theorem wuBuYu_shi_li :
    ((List.range 10).map (fun d => (d, wuBuYuGan d, wuBuYuZhi d))) =
      [(0,6,6),(1,7,5),(2,8,4),(3,9,3),(4,0,2),(5,1,1),(6,2,0),(7,3,9),(8,4,8),(9,5,7)] := by
  decide

/-- 时支只落子至酉十支，无戌亥。 -/
theorem wuBuYu_zhi_range :
    ((List.range 10).map wuBuYuZhi) = [6,5,4,3,2,1,0,9,8,7] ∧
    (List.range 10).all (fun d => decide (wuBuYuZhi d ≤ 9)) = true := by
  decide

/-- 阳克阳、阴克阴：日干与时干同奇偶。 -/
theorem wuBuYu_tong_qiou :
    (List.range 10).all (fun d => decide (d % 2 = wuBuYuGan d % 2)) = true := by
  decide

/-- 干五行：甲乙木0 丙丁火1 戊己土2 庚辛金3 壬癸水4。 -/
def ganWx (d : Nat) : Nat := [0, 0, 1, 1, 2, 2, 3, 3, 4, 4].getD d 0

/-- 五行相克：木克土、土克水、水克火、火克金、金克木。 -/
def wxKe (a b : Nat) : Bool :=
  (a == 0 && b == 2) || (a == 2 && b == 4) || (a == 4 && b == 1) ||
  (a == 1 && b == 3) || (a == 3 && b == 0)

/-- 时干五行克日干五行（五类日干各两例）。 -/
theorem wuBuYu_ke :
    (List.range 10).all (fun d => wxKe (ganWx (wuBuYuGan d)) (ganWx d)) = true := by
  decide
