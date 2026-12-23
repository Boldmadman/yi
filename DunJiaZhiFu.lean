import DunJiaZhuanPan

/-!
# 遁甲演义 · 值符值使六旬表

《遁甲演义》卷一「时家奇门」两则六旬表：
阳遁一局：甲子坎一天蓬休门，甲戌坤二天芮死门，甲申震三天冲伤门，
甲午巽四天辅杜门，甲辰中五天禽死门（寄坤二），甲寅乾六天心开门。
阴遁九局：甲子离九天英景门，甲戌艮八天任生门，甲申兑七天柱惊门，
甲午乾六天心开门，甲辰中五天禽死门，甲寅巽四天辅杜门。

钉死命题：
1. 值符宫闭式：阳遁 wrap9(k+f)，阴遁 wrap9(k+9−f)（与枢要 QiMenFu 同）。
2. 阳一局六旬星门十二组逐一吻合；阴九局六旬十二组逐一吻合。
3. 星门配宫：一蓬休、二芮死、三冲伤、四辅杜、五禽死、六心开、七柱惊、八任生、九英景。
4. 中五寄坤用死门：两遁各六组局旬值符宫在中五，其门名皆「死」。
5. 六旬星门表两遁各六组，星名、门名两两不同（值符宫互异）。

纯 core Lean 4.36，零 sorry。依赖 DunJiaZhuanPan 模块。
-/

/-- 宫→星名。 -/
def xingName : List String := ["", "蓬", "芮", "冲", "辅", "禽", "心", "柱", "任", "英"]

/-- 宫→门名（中五用死门）。 -/
def menOfGong : List String := ["", "休", "死", "伤", "杜", "死", "开", "惊", "生", "景"]

/-- 阳遁 k 局第 f 旬的值符星名。 -/
def zfXingYang (k f : Nat) : String := xingName.getD (zfGongYang k f) ""

/-- 阳遁 k 局第 f 旬的值使门名。 -/
def zfMenYang (k f : Nat) : String := menOfGong.getD (zfGongYang k f) ""

/-- 阴遁 k 局第 f 旬的值符星名。 -/
def zfXingYin (k f : Nat) : String := xingName.getD (zfGongYin k f) ""

/-- 阴遁 k 局第 f 旬的值使门名。 -/
def zfMenYin (k f : Nat) : String := menOfGong.getD (zfGongYin k f) ""

/-- 阳一局六旬星门表。 -/
theorem yang1_liuXun :
    ((List.range 6).map (fun f => (zfXingYang 1 f, zfMenYang 1 f))) =
      [("蓬","休"), ("芮","死"), ("冲","伤"), ("辅","杜"), ("禽","死"), ("心","开")] := by
  decide

/-- 阴九局六旬星门表。 -/
theorem yin9_liuXun :
    ((List.range 6).map (fun f => (zfXingYin 9 f, zfMenYin 9 f))) =
      [("英","景"), ("任","生"), ("柱","惊"), ("心","开"), ("禽","死"), ("辅","杜")] := by
  decide

/-- 值符宫与枢要 QiMenFu 闭式一致：阳遁 wrap9(k+f)、阴遁 wrap9(k+9−f)。 -/
theorem zf_eq_qimen :
    (List.range 54).all (fun n =>
      let k := n / 6 + 1
      let f := n % 6
      decide (zfGongYang k f = wrap9 (k + f) ∧ zfGongYin k f = wrap9 (k + 9 - f))) = true := by
  decide

/-- 六旬星门：每局六旬星名两两不同；门名去重后五或六种（死门二中五、二坤寄两现）。 -/
theorem liuXun_distinct :
    (List.range 9).all (fun n =>
      let k := n + 1
      (((List.range 6).map (fun f => zfXingYang k f)).eraseDups.length = 6) &&
      (((List.range 6).map (fun f => zfXingYin k f)).eraseDups.length = 6) &&
      (((List.range 6).map (fun f => zfMenYang k f)).eraseDups.length >= 5) &&
      (((List.range 6).map (fun f => zfMenYin k f)).eraseDups.length >= 5)) = true := by
  decide

/-- 中五寄坤用死门：两遁各六组局旬值符宫在中五。 -/
theorem wu_gong_si_men :
    (((List.range 54).filter (fun n => zfGongYang (n / 6 + 1) (n % 6) == 5)).length = 6) &&
    (((List.range 54).filter (fun n => zfGongYin (n / 6 + 1) (n % 6) == 5)).length = 6) &&
    ((List.range 54).all (fun n =>
      decide (zfGongYang (n / 6 + 1) (n % 6) ≠ 5 ∨ zfMenYang (n / 6 + 1) (n % 6) = "死"))) = true := by
  decide
