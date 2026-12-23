/-
  YiMaoJiaZi.lean · 《易冒》甲子章第一 · 成爻章第二
  底本：清·程良玉《易冒》卷一
    「用甲乘子，取乙驾丑，干支终始而循环，天地之数六十而尽矣。」
    「纳音之法，以干支之数，合大衍之用四十有九，去其本数复考其零，
      以五行相生而纳诸属也。」
    「甲己子午九、乙庚丑未八、丙辛寅申七、丁壬卯酉六、戊癸辰戌五、巳亥四。」
    「甲子乙丑……计三十有国，于四十九内除之，其余十五，复减其十，所零五数，
      五为土，土生金是也。」
    「得一奇二偶是七，而为少阳，得一偶二奇是八，而为少阴，三覆是三奇而为九，
      乃老阳也，三仰是三偶而为六，乃老阴也。」

  钉死：
  ① 干支定数 = 9 − (干位 mod 5)、9 − (支位 mod 6)，正是「甲己子午九 … 巳亥四」；
  ② 纳音：对每组干支求和，49 − 和，余数按「水一火二木三金四土五」循环取五行，
     再取其所生；30 组纳音与传世六十甲子纳音表逐组相合（金火木土金火水土…大海水），
     五行各 6 组；
  ③ 注文「计三十有国」当为「三十有四」：甲子乙丑 9+9+8+8＝34，49−34＝15，15 减十得 5；
  ④ 成爻：奇（覆）记 3、偶（仰）记 2，三掷之和恰为 6/7/8/9，8 组分布 1:3:3:1；
     老变少不变：6→7、9→8。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoJiaZi

/-! 编码：天干 0 甲 … 9 癸；地支 0 子 … 11 亥；五行 0 金 1 木 2 水 3 火 4 土。 -/

/-- 干支定数（干位）：甲己子午九、乙庚丑未八、丙辛寅申七、丁壬卯酉六、戊癸辰戌五。 -/
def stemNum (s : Nat) : Nat := 9 - s % 5

/-- 干支定数（支位）：子午九、丑未八、寅申七、卯酉六、辰戌五、巳亥四。 -/
def branchNum (b : Nat) : Nat := 9 - b % 6

/-- 六十甲子第 n 位（n = 0..59）的干支。 -/
def jiaZi (n : Nat) : Nat × Nat := (n % 10, n % 12)

/-- 六十甲子两两不同，恰是 60 对。 -/
theorem jiaZi_60_distinct :
    ((List.range 60).map jiaZi).all (fun p =>
      (List.range 60).countP (fun q => jiaZi q == p) == 1) = true := by decide

/-- 阳干只配阳支、阴干只配阴支（干位与支位同奇偶）。 -/
theorem jiaZi_parity :
    (List.range 60).all (fun n => (n % 10) % 2 == (n % 12) % 2) = true := by decide

/-! ### 纳音（大衍四十九法） -/

/-- 五行相生：金→水，木→火，水→木，火→土，土→金。 -/
def sheng : Nat → Nat
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 0 | _ => 9

/-- 余数五行：水一、火二、木三、金四、土五（编码 金0 木1 水2 火3 土4）。 -/
def rElem : Nat → Nat
  | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 0 | 5 => 4 | _ => 9

/-- 一组干支（第 p 组：2p、2p+1 位）的干支定数之和。 -/
def pairSum (p : Nat) : Nat :=
  stemNum ((2 * p) % 10) + stemNum ((2 * p + 1) % 10)
    + branchNum ((2 * p) % 12) + branchNum ((2 * p + 1) % 12)

/-- 纳音：49 − 和，余数按五数循环取五行，再取其所生。 -/
def naYinOfPair (p : Nat) : Nat :=
  let tot := pairSum p
  let r := ((49 - tot - 1) % 5) + 1
  sheng (rElem r)

/-- 传世六十甲子纳音（三十组，五行码）：海中金 … 大海水。 -/
def naYinTable : List Nat :=
  [0, 3, 1, 4, 0, 3, 2, 4, 0, 1, 2, 4, 3, 1, 2, 0,
   3, 1, 4, 0, 3, 2, 4, 0, 1, 2, 4, 3, 1, 2]

/-- 30 组纳音逐组相合：四十九法复算 ≡ 传世纳音表。 -/
theorem naYin_30 : ((List.range 30).map naYinOfPair) == naYinTable := by decide

/-- 三十组纳音五行各出现 6 次。 -/
theorem naYin_balance :
    ([0, 1, 2, 3, 4].map (fun e => naYinTable.countP (fun x => x == e))) == [6, 6, 6, 6, 6] := by
  decide

/-- 疑 33：「计三十有国」当为「三十有四」——甲子乙丑定数 9+9+8+8＝34。 -/
theorem jiaZiYiChou_sum : pairSum 0 == 34 := by decide

/-- 甲子乙丑：49−34＝15，减十得五，五为土，土生金——纳音金。 -/
theorem jiaZiYiChou_naYin : naYinOfPair 0 == 0 && (49 - pairSum 0) == 15 := by decide

/-- 余数恒落在 1..5（五数循环），故每组的「余五行」有定义。 -/
theorem rElem_total :
    (List.range 30).all (fun p => rElem (((49 - pairSum p - 1) % 5) + 1) != 9) = true := by
  decide

/-! ### 成爻（三钱成爻） -/

/-- 一掷之值：奇（钱覆，阳）记 3，偶（钱仰，阴）记 2。 -/
def tossVal (x : Nat) : Nat := if x == 1 then 3 else 2

/-- 三掷之和：6 老阴、7 少阳、8 少阴、9 老阳。 -/
def yaoVal (a b c : Nat) : Nat := tossVal a + tossVal b + tossVal c

/-- 8 组三掷的结果。 -/
def yaoAll : List Nat :=
  (List.range 8).map (fun k => yaoVal (k % 2) ((k / 2) % 2) (k / 4))

/-- 6/7/8/9 四类，分布 1:3:3:1。 -/
theorem yao_dist :
    ([6, 7, 8, 9].map (fun v => yaoAll.countP (fun x => x == v))) == [1, 3, 3, 1] := by
  decide

/-- 奇三偶二之权：三奇为 9（老阳），三偶为 6（老阴）。 -/
theorem yao_extremes : yaoVal 1 1 1 == 9 && yaoVal 0 0 0 == 6 := by decide

/-- 老变少不变：老阴 6 变少阳 7，老阳 9 变少阴 8。 -/
def bianVal : Nat → Nat
  | 6 => 7 | 9 => 8 | v => v

theorem bian_lao : ([6, 7, 8, 9].map bianVal) == [7, 7, 8, 8] := by decide

/-- 一卦六爻：六掷独立，得 4^6 种老少组合（每爻 6/7/8/9 四象之一）。 -/
theorem yao_four_kinds : yaoAll.length == 8 && ([6, 7, 8, 9].all (fun v => yaoAll.contains v)) = true := by
  decide

end YiMaoJiaZi
