/-
  BuShiGuaShen.lean · 《卜筮正宗》安月卦身
  底本：启蒙节要「安月卦身诀」；锚点取 03 卦爻呈象表（姤身午、否身申）

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死（诀曰「阴世则从午月起，阳世还从子月生，欲得识其卦中意，从初数至世方真」）：
  ① 以世爻阴阳分两途：世爻为阳则初爻起子月，世爻为阴则初爻起午月；
  ② 自初爻起顺数至世爻所在，所得之月支即卦身；
  ③ 故阳世卦身支 ∈ 子…巳，阴世卦身支 ∈ 午…亥；世位只取 1..6，卦身只取 12 支之内。

  疑点（存而不改）：
  · 02 装卦表「宫」行另标干支（乾宫甲午、兑宫丙辰、离宫庚寅、震宫…），
    与月卦身诀所推（如乾为天世六阳 → 卦身巳）不合，其义书无明文，本模块不用作锚，
    只按诀立算；待后考。
-/

namespace BuShiGuaShen

/-- 三爻位码（自下而上，阳 1 阴 0）：乾7 兑3 离5 震1 巽6 坎2 艮4 坤0。 -/
def trigramBits : Nat → Nat
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 0 | _ => 99

/-- 翻爻掩码：k 世翻 1..k；游魂翻 1,2,3,5；归魂翻 5。 -/
def flipMask : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | 6 => 23 | 7 => 16 | _ => 0

/-- 六爻位码（位 0 为初爻，阳 1 阴 0）。 -/
def guaBits (g : Nat) : Nat :=
  let t := trigramBits (g / 8)
  (t + 8 * t) ^^^ flipMask (g % 8)

/-- 世位（依卦序）：本宫 6、一世 1 … 五世 5、游魂 4、归魂 3。 -/
def shiPos : Nat → Nat
  | 0 => 6 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 4 | 7 => 3 | _ => 0

/-- 第 pos 爻（1..6）是否阳爻。 -/
def yaoYang (g : Nat) (pos : Nat) : Bool :=
  (guaBits g / 2 ^ (pos - 1)) % 2 == 1

/-- 月卦身（地支码 0 子 … 11 亥）：阳世初起子，阴世初起午，顺数至世。 -/
def guaShen (g : Nat) : Nat :=
  let s := shiPos (g % 8)
  if yaoYang g s then (s - 1) % 12 else (6 + (s - 1)) % 12

/-- 03 呈象表锚点：天风姤（g=1，世初，初爻阴）身午（6）；天地否（g=3，世三，三爻阴）身申（8）。 -/
theorem anchors :
    guaShen 1 = 6 && guaShen 3 = 8 := by decide

/-- 乾为天：世六，上爻阳 → 初子数至六为巳（5）。 -/
theorem qian_shen : guaShen 0 = 5 := by decide

/-- 卦身恒在十二支之内。 -/
theorem guaShen_bound :
    (List.range 64).all (fun g => guaShen g < 12) = true := by decide

/-- 阳世身支 ∈ 子…巳（0..5），阴世身支 ∈ 午…亥（6..11）。 -/
theorem guaShen_yang_yin :
    (List.range 64).all (fun g =>
      let s := shiPos (g % 8)
      if yaoYang g s then guaShen g == s - 1 else guaShen g == 6 + (s - 1)) = true := by decide

/-- 卦身支分布：寅卯申酉 各 8 卦，余八支各 4 卦（世三、世四各两见所致）。 -/
theorem guaShen_distribution :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map
      (fun b => (List.range 64).countP (fun g => guaShen g == b))
      = [4, 4, 8, 8, 4, 4, 4, 4, 8, 8, 4, 4] := by decide

end BuShiGuaShen
