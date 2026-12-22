/-
  TaiYiCalendar.lean · 四计同构：岁、月、日、时共用一条模数管线
  底本：《太乙金镜式经》卷一（推太岁所在、积太乙所在法、推天目所在法、
        推计神所在法、推太岁支合神法）
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  核心定理：岁计（积年）、月计（积月）、日计（积日）推太乙行宫皆走
  ÷周纪法360 → ÷元法72 → ÷小周24 → ÷3 → 命起一宫顺行八宫不游中五。
  因 24 | 72 | 360，外层两重取余对行宫不起作用——管线坍缩为 mod 24。
  四计是同一状态机在四个时间尺度上的实例。
-/
import TaiYiPalace

/-- 四计通用的太乙行宫管线：积数 n ÷360 ÷72 ÷24 ÷3，命起一宫顺行八宫不游中五。 -/
def taiyiPalaceByCount (n : Nat) : Nat := palaceOf (n % 360 % 72 % 24 / 3)

/-- 管线坍缩定理：周纪法 360 与元法 72 对行宫无贡献（24 整除 72 整除 360），
    行宫只依赖 n mod 24。 -/
theorem pipeline_collapses (n : Nat) : taiyiPalaceByCount n = palaceOf (n % 24 / 3) := by
  unfold taiyiPalaceByCount
  rw [show n % 360 % 72 % 24 = n % 24 by omega]

/-- 四计行宫以 24 为周期。 -/
theorem taiyiPalaceByCount_period (n : Nat) :
    taiyiPalaceByCount (n + 24) = taiyiPalaceByCount n := by
  rw [pipeline_collapses, pipeline_collapses]
  unfold palaceOf
  rw [show (n + 24) % 24 = n % 24 by omega]

/-- 卷一：上元甲子至开元十二年甲子积 1937281 算；其行宫只看 mod 24，
    1937281 ≡ 1 (mod 24)，宫数 0，太乙在一宫。 -/
example : 1937281 % 24 = 1 := by decide

/-!
### 十六神与天目十八周期
以天有十二次配地十二辰，以天有四时配地有四维，通之十六。
卷二【推十六神所主法】顺序（以地支/维位编号，子＝0）：
0地主(子) 1阳德(丑) 2和德(艮) 3吕申(寅) 4高丛(卯) 5太阳(辰) 6太灵(巽)
7太神(巳) 8大威(午) 9天道(未) 10大武(坤) 11武德(申) 12太簇(酉)
13阴主(戌) 14阴德(乾) 15大义(亥)
-/

/-- 天目十八周期·甲变体：遇阴德(14)、大武(10)重留——月计、大游天目口径。 -/
def seqA : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 14, 15]

/-- 天目十八周期·乙变体：遇大武(10)、武德(11)重留——卷一岁计口径。 -/
def seqB : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 13, 14, 15]

def tianMuA (n : Nat) : Nat := seqA.getD (n % 18) 0
def tianMuB (n : Nat) : Nat := seqB.getD (n % 18) 0

/-- 十六位两处重留，恰得十八周期：16 + 2 = 18（天目周法十八）。 -/
example : seqA.length = 18 := rfl
example : seqB.length = 18 := rfl

theorem tianMuA_period (n : Nat) : tianMuA (n + 18) = tianMuA n := by
  unfold tianMuA
  rw [show (n + 18) % 18 = n % 18 by omega]

theorem tianMuB_period (n : Nat) : tianMuB (n + 18) = tianMuB n := by
  unfold tianMuB
  rw [show (n + 18) % 18 = n % 18 by omega]

/-- 甲变体：十六神全数经过，唯阴德(14)与大武(10)各临两次。 -/
theorem seqA_double :
    (List.range 16).all (fun g =>
      (seqA.filter (fun x => x == g)).length ==
        if g == 10 || g == 14 then 2 else 1) = true := by
  decide

/-- 乙变体：十六神全数经过，唯大武(10)与武德(11)各临两次。 -/
theorem seqB_double :
    (List.range 16).all (fun g =>
      (seqB.filter (fun x => x == g)).length ==
        if g == 10 || g == 11 then 2 else 1) = true := by
  decide

/-- 两变体只在重留位上不同：卷一岁计作「武德大武」，月计与大游作「阴德大武」，
    孰为旧术待对勘四库本；二者皆十八周期，行度结构不变。 -/
example : seqA != seqB := by decide

/--
  合神：太岁支 z 的六合之神。子合丑、寅合亥、卯合戌、辰合酉、巳合申、午合未，
  即反射对合 z ↦ 1 − z (mod 12)——与奇门 QiMenYing 六合＝反射对合同一定理。
-/
def heShen (z : Nat) : Nat := (13 - z % 12) % 12

example : heShen 0 = 1 := rfl    -- 太岁在子，合神在丑
example : heShen 2 = 11 := rfl   -- 寅合亥

/-- 合神是对合：合之又合，复归本位。 -/
theorem heShen_involutive :
    (List.range 12).all (fun z => heShen (heShen z) == z) = true := by
  decide

/-- 合神无不动点：六合并合，无支自合。 -/
theorem heShen_no_fixed :
    (List.range 12).all (fun z => !(heShen z == z)) = true := by
  decide

/-- 计神：命起寅，逆行十二辰，纪法六十（卷一【推计神所在法】）。寅＝2。 -/
def jiShen (n : Nat) : Nat := (14 - n % 12) % 12

example : jiShen 0 = 2 := rfl     -- 起寅
example : jiShen 1 = 1 := rfl     -- 逆行：丑
theorem jiShen_period (n : Nat) : jiShen (n + 12) = jiShen n := by
  unfold jiShen
  rw [show (n + 12) % 12 = n % 12 by omega]
