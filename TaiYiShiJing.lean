/-
  TaiYiShiJing.lean · 十精太乙：天皇、帝符、天时、太尊、飞鸟、五行、
  三风、五风、八风、太乙数——十条互相独立的模数轨道
  底本：《太乙金镜式经》卷七【推太乙积年法】【推太乙数法】
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  十精各置小周：天皇二十、帝符二十、天时十二、太尊四、飞鸟九、五行五、
  三风九、五风九、八风九、太乙数七十二。诸精同式：「置积年，以小周去之，
  不尽 r，命起 X，顺行，筭外即所在」。

  口径（与 TaiYiCalendar 天目、计神一致）：r = 积年 mod 周法，r = 1 落在
  命起之神——五风「上元甲子岁起一宫」、八风「上元甲子岁起二宫」钉死
  n = 1 起拍；r = 0 为起拍神前一槽。天目起拍神武德自重留，故 r = 0,1
  同为武德，是同一口径在「起拍即重留」时的退化情形。

  十六神编号从 TaiYiCalendar（卷二【推十六神所主法】，子＝0）：
  0地主 1阳德 2和德 3吕申 4高丛 5太阳 6太灵 7太神
  8大威 9天道 10大武 11武德 12太簇 13阴主 14阴德 15大义
-/

/-! ### 天皇：小周二十，命起武德，顺行十六神，阴德、大炅、大武、和德重留

  「大炅」即太灵（炅／灵形近，四库本卷七作「大炅」）。起武德顺行：
  武德 太簇 阴主 阴德〔重留〕 大义 地主 阳德 和德〔重留〕 吕申 高丛
  太阳 太灵〔重留〕 太神 大威 天道 大武〔重留〕——16 神 + 4 重留 = 20。
  与天目同起武德、同顺行十六神，惟重留集与周法不同
  （天目周法十八，重留 {武德, 阴德}）。四重留神在行序中每隔四位一位，
  故重留槽恰为 r = 4,5 / 9,10 / 14,15 / 19,20。
-/

/-- 天皇二十槽位（r = 积年 mod 20；r = 1 武德起拍，r = 0 为起拍前槽）。 -/
def tianHuangSeq : List Nat :=
  [10, 11, 12, 13, 14, 14, 15, 0, 1, 2, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10]

def tianHuang (n : Nat) : Nat := tianHuangSeq.getD (n % 20) 0

example : tianHuangSeq.length = 20 := rfl

theorem tianHuang_period (n : Nat) : tianHuang (n + 20) = tianHuang n := by
  unfold tianHuang
  rw [show (n + 20) % 20 = n % 20 by omega]

/-- 十六神各临，阴德、和德、太灵（大炅）、大武重留，余恰一次。 -/
theorem tianHuang_coverage :
    (List.range 16).all (fun g =>
      (tianHuangSeq.filter (fun x => x == g)).length ==
        if g == 14 || g == 2 || g == 6 || g == 10 then 2 else 1) = true := by
  decide

example : tianHuang 1 = 11 := by decide   -- 命起武德

/-! ### 帝符：小周二十，从阴主顺行十六神，地主、高丛、大威、太蔟重留

  起阴主顺行：阴主 阴德 大义 地主〔重留〕 阳德 和德 吕申 高丛〔重留〕
  太阳 太灵 太神 大威〔重留〕 天道 大武 武德 太簇〔重留〕——16 + 4 = 20。
  重留神与天皇不同，且同为每隔四位一位。
-/

/-- 帝符二十槽位（r = 积年 mod 20；r = 1 阴主起拍）。 -/
def diFuSeq : List Nat :=
  [12, 13, 14, 15, 0, 0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12]

def diFu (n : Nat) : Nat := diFuSeq.getD (n % 20) 0

example : diFuSeq.length = 20 := rfl

theorem diFu_period (n : Nat) : diFu (n + 20) = diFu n := by
  unfold diFu
  rw [show (n + 20) % 20 = n % 20 by omega]

/-- 十六神各临，地主、高丛、大威、太簇重留，余恰一次。 -/
theorem diFu_coverage :
    (List.range 16).all (fun g =>
      (diFuSeq.filter (fun x => x == g)).length ==
        if g == 0 || g == 4 || g == 8 || g == 12 then 2 else 1) = true := by
  decide

example : diFu 1 = 13 := by decide   -- 从阴主起

/-! ### 天时：小周十二，命起吕申，顺行十二辰 -/

def tianShiSeq : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1]

def tianShi (n : Nat) : Nat := tianShiSeq.getD (n % 12) 0

theorem tianShi_period (n : Nat) : tianShi (n + 12) = tianShi n := by
  unfold tianShi
  rw [show (n + 12) % 12 = n % 12 by omega]

/-- 天时轨道即吕申（寅）起的十二辰顺行。 -/
theorem tianShi_orbit :
    tianShiSeq = (List.range 12).map (fun c => (c + 2) % 12) := by
  decide

example : tianShi 1 = 3 := by decide   -- 命起吕申

/-! ### 太尊：小周四，命起八宫，顺行四正宫

  四正宫取太乙宫号之二、四、六、八（依 TaiYiPalace：八宫坎子、二宫离午、
  四宫震卯、六宫兑酉，子午卯酉四正之地）；顺行依宫号升行。
  传文未列四正宫序，此读依卷二宫位义与全书「顺行＝宫号升行」通例，
  存疑待考。
-/

def taiZunSeq : List Nat := [6, 8, 2, 4]

def taiZun (n : Nat) : Nat := taiZunSeq.getD (n % 4) 0

theorem taiZun_period (n : Nat) : taiZun (n + 4) = taiZun n := by
  unfold taiZun
  rw [show (n + 4) % 4 = n % 4 by omega]

/-- 太尊四拍不出四正宫（太乙宫号二、四、六、八）。 -/
theorem taiZun_four_zheng :
    taiZunSeq.all (fun p => p == 2 || p == 4 || p == 6 || p == 8) = true := by
  decide

example : taiZun 1 = 8 := by decide   -- 命起八宫

/-! ### 飞鸟：小周九，命起一宫，顺行九宫（中五亦与） -/

def feiNiaoSeq : List Nat := [9, 1, 2, 3, 4, 5, 6, 7, 8]

def feiNiao (n : Nat) : Nat := feiNiaoSeq.getD (n % 9) 0

theorem feiNiao_period (n : Nat) : feiNiao (n + 9) = feiNiao n := by
  unfold feiNiao
  rw [show (n + 9) % 9 = n % 9 by omega]

/-- 飞鸟轨道＝一宫起逐宫顺行（+1 mod 9，宫号 1..9）。 -/
theorem feiNiao_orbit :
    feiNiaoSeq = (List.range 9).map (fun c => (c + 8) % 9 + 1) := by
  decide

example : feiNiao 1 = 1 := by decide   -- 命起一宫

/-! ### 五行：小周五，命起一宫，以三五七九二四六八

  轨道取「+2 mod 9」圈一、三、五、七、九前五位——五行太乙独游奇宫，
  中五与其数（五星之使）。与飞鸟同起一宫而周法异（九 vs 五）。
-/

def wuXingSeq : List Nat := [9, 1, 3, 5, 7]

def wuXing (n : Nat) : Nat := wuXingSeq.getD (n % 5) 0

theorem wuXing_period (n : Nat) : wuXing (n + 5) = wuXing n := by
  unfold wuXing
  rw [show (n + 5) % 5 = n % 5 by omega]

/-- 五行五拍恰历一、三、五、七、九（奇宫，含中五）。 -/
theorem wuXing_odd :
    (List.range 5).all (fun i => wuXing (i + 1) == 2 * i + 1) = true := by
  decide

example : wuXing 1 = 1 := by decide   -- 命起一宫

/-! ### 三风：小周九，命起三宫，次行七二六一五九四八（+4 mod 9 轨道） -/

def sanFengSeq : List Nat := [8, 3, 7, 2, 6, 1, 5, 9, 4]

def sanFeng (n : Nat) : Nat := sanFengSeq.getD (n % 9) 0

theorem sanFeng_period (n : Nat) : sanFeng (n + 9) = sanFeng n := by
  unfold sanFeng
  rw [show (n + 9) % 9 = n % 9 by omega]

/-- 三风轨道＝三宫起每步加四（mod 9，宫号 1..9）。 -/
theorem sanFeng_orbit :
    sanFengSeq = (List.range 9).map (fun c => (4 * c + 7) % 9 + 1) := by
  decide

example : sanFeng 1 = 3 := by decide   -- 命起三宫

/-! ### 五风：小周九，上元甲子岁起一宫，次行三五七九二四六八（+2 mod 9 轨道）

  「上元甲子岁起一宫」钉死 n = 1 起拍口径。
-/

def wuFengSeq : List Nat := [8, 1, 3, 5, 7, 9, 2, 4, 6]

def wuFeng (n : Nat) : Nat := wuFengSeq.getD (n % 9) 0

theorem wuFeng_period (n : Nat) : wuFeng (n + 9) = wuFeng n := by
  unfold wuFeng
  rw [show (n + 9) % 9 = n % 9 by omega]

/-- 五风轨道＝一宫起每步加二（mod 9）。 -/
theorem wuFeng_orbit :
    wuFengSeq = (List.range 9).map (fun c => (2 * c + 7) % 9 + 1) := by
  decide

example : wuFeng 1 = 1 := by decide   -- 上元甲子岁起一宫

/-! ### 八风：小周九，上元甲子岁起二宫，顺行九宫

  传文列「二三五六七八九一」八字而周法为九，缺「四」；「顺行九宫」与
  小周九既定，四宫不当缺——依同卷飞鸟（一宫起顺行九宫）补为二宫起
  逐宫顺行（+1 mod 9）。校补存疑，以注为凭。
-/

def baFengSeq : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

def baFeng (n : Nat) : Nat := baFengSeq.getD (n % 9) 0

theorem baFeng_period (n : Nat) : baFeng (n + 9) = baFeng n := by
  unfold baFeng
  rw [show (n + 9) % 9 = n % 9 by omega]

/-- 八风轨道＝二宫起逐宫顺行（+1 mod 9）。 -/
theorem baFeng_orbit :
    baFengSeq = (List.range 9).map (fun c => c % 9 + 1) := by
  decide

example : baFeng 1 = 2 := by decide   -- 上元甲子岁起二宫

/-! ### 太乙数：局法七十二，命起一算

  r = 积年 mod 72，r = 1 落一算，r = 0 为第七十二算（起拍前槽）。
-/

def taiYiShu (n : Nat) : Nat := (n + 71) % 72 + 1

theorem taiYiShu_period (n : Nat) : taiYiShu (n + 72) = taiYiShu n := by
  unfold taiYiShu
  omega

theorem taiYiShu_range (n : Nat) : 1 ≤ taiYiShu n ∧ taiYiShu n ≤ 72 := by
  unfold taiYiShu
  omega

example : taiYiShu 1 = 1 := by decide   -- 命起一算

/-!
### 十精周法总表
天皇 20 ＝ 帝符 20 ＞ 太乙数 72 之外，天时 12、太尊 4、
飞鸟 9、五行 5、三风 9、五风 9、八风 9。
天皇、帝符与天目同律（十六神 + 重留），余七精皆干净等差或截段轨道；
卷七末【阳九】【百六】二法（4560/4330 元、移邦之制）另属灾厄推步，未入本模。
-/
