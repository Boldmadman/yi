/-
  TaiYiRenDaoTianPan.lean · 《太乙人道命法》卷六百九十八：定天盘、定命宫、定身宫
  底本：《古今图书集成·博物汇编·艺术典》卷六百九十八《太乙人道命法二》
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  地支编码：子 0、丑 1、寅 2、卯 3、辰 4、巳 5、午 6、未 7、申 8、酉 9、戌 10、亥 11。

  定天盘：「將本人生月支加生時支，逆行布十二支。不論男女陰陽皆逆行」。
    例：己月（巳 5）加地盤寅時（2）→ 寅上巳、丑上午、子上未、亥上申……卯上辰。
    即地盘支 p 上的天盘支 = (m + h − p) mod 12。
  定命宫：「用本人生年支加生月支，看生日干支，陰男逆、女順、陽男順、陽女逆，數至生時」。
    例：辰年（4）己月（5）辛未日（辛 7，陰）男 → 逆 → 命宮在地盤未（7）。
    即 順：m + (h − y)；逆：m − (h − y)。
  定身宫：「將本人生月支加生日支，如命順則身逆，如命逆則身順，數至生時支」。
    例：己月（5）未日（7）寅時（2），命逆 → 身順 → 地盤辰（4）。
    即 身順：d + (h − m)；身逆：d − (h − m)。
  命宫起順布十二宮：命、兄弟、妻妾、男女、財帛、田宅、官祿、婢僕、疾厄、福德、相貌、父母。
-/

/-! ### 十二支编码 -/

/-- 十二支名：子 0 … 亥 11。 -/
def zhiName (i : Nat) : String :=
  match i % 12 with
  | 0 => "子" | 1 => "丑" | 2 => "寅" | 3 => "卯" | 4 => "辰" | 5 => "巳"
  | 6 => "午" | 7 => "未" | 8 => "申" | 9 => "酉" | 10 => "戌" | _ => "亥"

/-! ### 定天盘 -/

/-- 天盘：生月支 m 加生时支 h，逆行布十二支；地盘支 p 上的天盘支。 -/
def tianPan (m h p : Nat) : Nat := (m % 12 + h % 12 + 24 - p % 12) % 12

/-- 地盘位：天盘支 b 所在的地盘宫（天盘布的逆映射）。 -/
def diPos (m h b : Nat) : Nat := (m % 12 + h % 12 + 24 - b % 12) % 12

/-- 卷首算例：己月（5）寅时（2），寅上巳、丑上午、子上未、亥上申、卯上辰。 -/
example : tianPan 5 2 2 = 5 := by decide   -- 寅上巳
example : tianPan 5 2 1 = 6 := by decide   -- 丑上午
example : tianPan 5 2 0 = 7 := by decide   -- 子上未
example : tianPan 5 2 11 = 8 := by decide  -- 亥上申
example : tianPan 5 2 3 = 4 := by decide   -- 卯上辰

/-- 己月寅时天盘全表：地盘 p 上为 (7 − p) mod 12。 -/
theorem tianPan_example_full :
    (List.range 12).all (fun p => tianPan 5 2 p == (19 - p) % 12) = true := by
  decide

/-- 天盘与地盘互逆：对全部 m、h、b（各 mod 12），diPos 恰为天盘支 b 的地盘位。 -/
theorem tianPan_diPos (m h b : Nat) :
    tianPan (m % 12) (h % 12) (diPos m h b) = b % 12 := by
  unfold tianPan diPos
  have hb : b % 12 < 12 := Nat.mod_lt _ (by decide)
  have hm : m % 12 < 12 := Nat.mod_lt _ (by decide)
  have hh : h % 12 < 12 := Nat.mod_lt _ (by decide)
  omega

/-- 天盘是十二支上的双射（有限表核对：m、h、p₁、p₂ 各遍历十二支）。 -/
theorem tianPan_inj :
    (List.range 12).all (fun m => (List.range 12).all (fun h =>
      (List.range 12).all (fun p₁ => (List.range 12).all (fun p₂ =>
        (tianPan m h p₁ == tianPan m h p₂) == (p₁ == p₂))))) = true := by
  decide

/-! ### 定命宫 -/

/-- 日干阴阳：甲丙戊庚壬（0、2、4、6、8）为阳，乙丁己辛癸为阴。 -/
def ganYang (g : Nat) : Bool := g % 2 == 0

/-- 命宫顺逆：阳男顺、阴女顺、阴男逆、阳女逆 —— 顺 iff（日干为阳）＝（男）。 -/
def mingShun (dayGan : Nat) (male : Bool) : Bool := ganYang dayGan == male

/-- 命宫顺数：生年支 y 加生月支 m，顺数至生时支 h。 -/
def mingGongShun (y m h : Nat) : Nat := (m % 12 + 24 + h % 12 - y % 12) % 12

/-- 命宫逆数：生年支 y 加生月支 m，逆数至生时支 h。 -/
def mingGongNi (y m h : Nat) : Nat := (m % 12 + 24 + y % 12 - h % 12) % 12

/-- 命宫：顺逆由日干阴阳与男女定。 -/
def mingGong (y m h : Nat) (shun : Bool) : Nat :=
  if shun then mingGongShun y m h else mingGongNi y m h

/-- 卷首算例：辰年（4）、己月（5）、辛未日（辛 7 为阴）、男 → 逆 → 地盤未（7）。 -/
example : mingShun 7 true = false := by decide
example : mingGong 4 5 2 (mingShun 7 true) = 7 := by decide

/-- 顺逆互易：逆数（y, m, h）恰等于顺数（h, m, y）——「年时对调，顺逆互换」。 -/
theorem mingGongNi_eq_shun (y m h : Nat) :
    mingGongNi y m h = mingGongShun h m y := rfl

/-! ### 定身宫 -/

/-- 身宫顺数：生月支 m 加生日支 d，顺数至生时支 h。 -/
def shenGongShun (m d h : Nat) : Nat := (d % 12 + 24 + h % 12 - m % 12) % 12

/-- 身宫逆数：生月支 m 加生日支 d，逆数至生时支 h。 -/
def shenGongNi (m d h : Nat) : Nat := (d % 12 + 24 + m % 12 - h % 12) % 12

/-- 身宫：命顺则身逆、命逆则身顺。 -/
def shenGong (m d h : Nat) (mingShunB : Bool) : Nat :=
  if mingShunB then shenGongNi m d h else shenGongShun m d h

/-- 卷首算例：己月（5）、未日（7）、寅时（2），命逆 → 身顺 → 地盤辰（4）。 -/
example : shenGong 5 7 2 false = 4 := by decide

/-- 身顺身逆互易：逆数（m, d, h）恰等于顺数（h, d, m）——「月时对调，顺逆互换」。 -/
theorem shenGongNi_eq_shun (m d h : Nat) :
    shenGongNi m d h = shenGongShun h d m := rfl

/-! ### 十二宫 -/

/-- 十二宫名：命宫起順布。 -/
def gongName (k : Nat) : String :=
  match k % 12 with
  | 0 => "命" | 1 => "兄弟" | 2 => "妻妾" | 3 => "男女" | 4 => "财帛" | 5 => "田宅"
  | 6 => "官禄" | 7 => "婢仆" | 8 => "疾厄" | 9 => "福德" | 10 => "相貌" | _ => "父母"

/-- 命宫起順布十二宫：第 k 宫所在的地支位。 -/
def gongPos (ming k : Nat) : Nat := (ming + k) % 12

/-- 宫名与位：命宫在未（7）时，官禄（第 6 宫）在丑（1），相貌（第 10 宫）在巳（5）。 -/
example : gongPos 7 6 = 1 := by decide
example : gongName 6 = "官禄" := by decide
example : gongPos 7 10 = 5 := by decide
example : gongName 10 = "相貌" := by decide

/-- 十二宫顺布一周恰回命宫。 -/
theorem gongPos_cycle (ming : Nat) : gongPos ming 12 = ming % 12 := by
  unfold gongPos
  omega
