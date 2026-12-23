import QiMenJu

/-!
# 遁甲演义 · 转盘环与八神

《遁甲演义》卷二「九星」「八门」诸段与卷一「烟波钓叟赋」：
「直符前三六合位，太阴之神在前二。后一宫中为九天，后二之神为九地。」
「阳遁直符前二宫为太阴，阴遁直符后二宫为太阴。」
全书天盘干、八门、八神三者同走一个八宫方位环（后天八卦方位）：
坎一 → 艮八 → 震三 → 巽四 → 离九 → 坤二 → 兑七 → 乾六，模 8，中五寄坤二；
阳遁顺行，阴遁逆行。

钉死命题：
1. 转盘环 [1,8,3,4,9,2,7,6] 是八宫（一至九去五）的排列，环上走八步归位。
2. 环上走四步 = 九宫镜像 g ↦ 10−g（反吟之对合）。
3. 八神歌四等式（阳遁）：六合 = 前 3、太阴 = 前 2、九天 = 后 1、九地 = 后 2。
4. 八神歌四等式（阴遁）：九天 = 前 1、九地 = 前 2、六合 = 前 5、太阴 = 后 2
   （卷二作「前七为太阴」，与卷一同段「后二为太阴」及阴九局例不合，当以后二为是）。
5. 八神十六位（人遁段阳一局丙寅直符 8、阴九局丙寅直符 2）逐一吻合。
6. 八神落八宫，一宫一神，不重不漏。

纯 core Lean 4.36，零 sorry。依赖 QiMenDi 模块。
-/

/-- 转盘环：后天八卦方位，坎一艮八震三巽四离九坤二兑七乾六。 -/
def ring : List Nat := [1, 8, 3, 4, 9, 2, 7, 6]

/-- 环上索引：宫 → 0..7。 -/
def ridx : Nat → Nat
  | 1 => 0
  | 8 => 1
  | 3 => 2
  | 4 => 3
  | 9 => 4
  | 2 => 5
  | 7 => 6
  | 6 => 7
  | _ => 0

/-- 环上走 k 步。 -/
def rstep (g k : Nat) : Nat := ring.getD ((ridx g + k) % 8) 0

/-- 环是八宫排列：八个元素互异、皆非中五。 -/
theorem ring_perm :
    ring.length = 8 ∧ ring.eraseDups.length = 8 ∧ ring.all (fun g => g != 5) = true := by
  decide

/-- 环上走八步归位。 -/
theorem rstep_eight :
    (ring.all fun g => rstep g 8 == g) = true := by
  decide

/-- 环步可加：rstep (rstep g a) b = rstep g (a+b)。 -/
theorem rstep_add :
    (ring.all fun g =>
      (List.range 8).all fun a =>
        (List.range 8).all fun b =>
          rstep (rstep g a) b == rstep g (a + b)) = true := by
  decide

/-- 环上走四步 = 九宫镜像 g ↦ 10−g（反吟）。 -/
theorem rstep_four_mirror :
    (ring.all fun g => rstep g 4 == 10 - g) = true := by
  decide

/-- 八神：值符、螣蛇、太阴、六合、白虎、玄武、九地、九天。 -/
def baShen : List String :=
  ["值符", "螣蛇", "太阴", "六合", "白虎", "玄武", "九地", "九天"]

/-- 八神落宫：值符起于 zf 宫；阳遁顺行 i 步，阴遁逆行 i 步（即顺行 8−i）。 -/
def shenGong (zf : Nat) (yang : Bool) (i : Nat) : Nat :=
  if yang then rstep zf i else rstep zf (8 - i % 8)

/-- 阳遁歌：六合前 3、太阴前 2、九天后 1、九地后 2。 -/
theorem song_yang :
    (List.range 9).all (fun n =>
      let zf := ring.getD n 0
      decide (shenGong zf true 3 = rstep zf 3 ∧
              shenGong zf true 2 = rstep zf 2 ∧
              shenGong zf true 7 = rstep zf (8 - 1) ∧
              shenGong zf true 6 = rstep zf (8 - 2))) = true := by
  decide

/-- 阴遁歌：九天前 1、九地前 2、六合前 5、太阴后 2。 -/
theorem song_yin :
    (List.range 9).all (fun n =>
      let zf := ring.getD n 0
      decide (shenGong zf false 7 = rstep zf 1 ∧
              shenGong zf false 6 = rstep zf 2 ∧
              shenGong zf false 3 = rstep zf 5 ∧
              shenGong zf false 2 = rstep zf (8 - 2))) = true := by
  decide

/-- 卷二「阴遁前七为太阴」不合：太阴实为后二（前 6），与「前 7」不同。 -/
theorem yin_taiyin_qianqi_buhe :
    (List.range 8).all (fun n =>
      let zf := ring.getD n 0
      decide (shenGong zf false 2 ≠ rstep zf 7)) = true := by
  decide

/-- 八神落八宫，一宫一神，不重不漏。 -/
theorem shen_cover :
    (List.range 8).all (fun n =>
      let zf := ring.getD n 0
      (((List.range 8).map (fun i => shenGong zf true i)).eraseDups.length = 8) &&
      (((List.range 8).map (fun i => shenGong zf false i)).eraseDups.length = 8)) = true := by
  decide

/-- 八神十六位：阳一局丙寅直符 8 宫。 -/
theorem shen_16_yang :
    ((List.range 8).map (fun i => shenGong 8 true i)) = [8, 3, 4, 9, 2, 7, 6, 1] := by
  decide

/-- 八神十六位：阴九局丙寅直符 2 宫。 -/
theorem shen_16_yin :
    ((List.range 8).map (fun i => shenGong 2 false i)) = [2, 9, 4, 3, 8, 1, 6, 7] := by
  decide

/-- 人遁段阳一局例：太阴四宫、六合九宫、九天一宫、九地六宫。 -/
theorem renDun_yang1_li :
    shenGong 8 true 2 = 4 ∧ shenGong 8 true 3 = 9 ∧
    shenGong 8 true 7 = 1 ∧ shenGong 8 true 6 = 6 := by
  decide

/-- 人遁段阴九局例：九天七宫、九地六宫、太阴四宫、六合三宫。 -/
theorem renDun_yin9_li :
    shenGong 2 false 7 = 7 ∧ shenGong 2 false 6 = 6 ∧
    shenGong 2 false 2 = 4 ∧ shenGong 2 false 3 = 3 := by
  decide

/-! ### 转盘全盘：值符星落宫、天盘干、八门 -/

/-- 中五寄坤二：宫五并作宫二。 -/
def ji2 (g : Nat) : Nat := if g = 5 then 2 else g

/-- 值符星自本位 zf 移加时干之宫 dst 的环上位移。 -/
def shift8 (zf dst : Nat) : Nat := (ridx (ji2 dst) + 8 - ridx (ji2 zf)) % 8

/-- 值符宫（阳遁）：旬首仪所落之宫。 -/
def zfGongYang (k f : Nat) : Nat := wrap9 (k + f)

/-- 值符宫（阴遁）。 -/
def zfGongYin (k f : Nat) : Nat := wrap9 (k + 9 - f)

/-- 值使落宫（阳遁）：自值符宫顺数时辰序 h（用中五本位，不寄坤）。 -/
def zhiShiGongYang (k f h : Nat) : Nat := wrap9 (k + f + h)

/-- 值使落宫（阴遁）：自值符宫逆数时辰序 h。 -/
def zhiShiGongYin (k f h : Nat) : Nat := wrap9 (k + 9 + 108 - f - h)

/-- 八门原宫：宫一休、二死、三伤、四杜、五死、六开、七惊、八生、九景。 -/
def menName : List String := ["", "休", "死", "伤", "杜", "死", "开", "惊", "生", "景"]

/-- 八门随值使门转：自值使门原宫转到值使落宫的环上位移。 -/
def menShift (zf : Nat) (zs : Nat) : Nat := (ridx (ji2 zs) + 8 - ridx (ji2 zf)) % 8

/-- 门落宫 g 的门名。 -/
def menAtGong (zf zs g : Nat) : String :=
  menName.getD (ring.getD ((ridx g + 8 - menShift zf zs) % 8) 0) ""

/-- 天盘干：天盘宫 g 所载地盘之干（含中五寄坤二）。 -/
def tianGanAt (k : Nat) (yang : Bool) (zf dst g stem : Nat) : Bool :=
  let gg := ring.getD ((ridx g + 8 - shift8 zf dst) % 8) 0
  let dp := if yang then dipanYang k gg else dipanYin k gg
  (dp == stem) || (gg == 2 && (if yang then dipanYang k 5 else dipanYin k 5) == stem)

/-- 天盘星：天盘宫 g 所乘之星的本来宫（星随宫走，中五寄坤二）。 -/
def tianXingHome (zf dst g : Nat) : Nat :=
  ring.getD ((ridx g + 8 - shift8 zf dst) % 8) 0
