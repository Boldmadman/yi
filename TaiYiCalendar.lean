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

/-- 天目十八槽位表（r = 积年 mod 18，积年以 1 基年号计）：
    命起武德，起拍即重留（武德占 r=0,1），阴德重留（占 r=4,5）。
    卷一岁计作「遇武德大武重留」、月计作「遇阴德大武重留」——两处各命中一个真重留，
    而「大武」之重留在周法十八内不可达：r ≤ 17，第 18 拍之后大武的第二临永不出现。
    九条算例（六纪月建六条 + 卷三卷五局例三条）钉死可观察重留为 {武德, 阴德}。 -/
def tianMuSeq : List Nat := [11, 11, 12, 13, 14, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def tianMu (n : Nat) : Nat := tianMuSeq.getD (n % 18) 0

/-- 十六位两处重留，恰得十八周期：16 + 2 = 18（天目周法十八）。 -/
example : tianMuSeq.length = 18 := rfl

theorem tianMu_period (n : Nat) : tianMu (n + 18) = tianMu n := by
  unfold tianMu
  rw [show (n + 18) % 18 = n % 18 by omega]

/-- 十八槽位覆盖十六神：武德、阴德各临两次，大武恰一次（第二临不可达），余各一次。 -/
theorem tianMu_coverage :
    (List.range 16).all (fun g =>
      (tianMuSeq.filter (fun x => x == g)).length ==
        if g == 11 || g == 14 then 2 else 1) = true := by
  decide

/-! ### 天目九条算例（ground truth 钉死）
六纪月建：纪 k 首年积年 ≡ 60(k−1)+1（1 基），天目依次 武德 地主 大灵 武德 地主 大灵。
卷三卷五局例：局数即积年（第一纪内），E306「第二局」与其计神自差一年，系原文讹或日计算例，不列入。 -/

example : tianMu 1   = 11 := by decide   -- 纪1：武德
example : tianMu 61  = 0  := by decide   -- 纪2：地主
example : tianMu 121 = 6  := by decide   -- 纪3：大灵（太灵）
example : tianMu 181 = 11 := by decide   -- 纪4：武德
example : tianMu 241 = 0  := by decide   -- 纪5：地主
example : tianMu 301 = 6  := by decide   -- 纪6：大灵（太灵）
example : tianMu 13  = 6  := by decide   -- 卷五：第一纪十三局，大灵为天目
example : tianMu 22  = 14 := by decide   -- 卷五：二十二局，阴德为天目
example : tianMu 28  = 3  := by decide   -- 卷五：二十八局，吕申为天目

/-- 与天目配套的太乙行宫交叉验证：yearPalace 以同一 1 基年号计。 -/
example : yearPalace 1   = 1 := by decide   -- 纪1：一宫
example : yearPalace 61  = 6 := by decide   -- 纪2：六宫
example : yearPalace 121 = 1 := by decide   -- 纪3：一宫
example : yearPalace 13  = 6 := by decide   -- 十三局：六宫
example : yearPalace 22  = 9 := by decide   -- 二十二局：九宫
example : yearPalace 28  = 2 := by decide   -- 二十八局：二宫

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

/-- 计神：命起寅，逆行十二辰，纪法六十（卷一【推计神所在法】）。寅＝2。
    「算外」口径：积年 ≡ 1 (mod 60) 时计神在寅——纪1首年「计神寅」与
    卷五三局例（十三局寅、二十二局巳、二十八局亥）共同钉死。 -/
def jiShen (n : Nat) : Nat := (15 - n % 12) % 12

example : jiShen 1  = 2  := rfl   -- 纪1首年：寅
example : jiShen 13 = 2  := rfl   -- 十三局：寅
example : jiShen 22 = 5  := rfl   -- 二十二局：巳
example : jiShen 28 = 11 := rfl   -- 二十八局：亥
theorem jiShen_period (n : Nat) : jiShen (n + 12) = jiShen n := by
  unfold jiShen
  rw [show (n + 12) % 12 = n % 12 by omega]
