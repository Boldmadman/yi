/-
  TaiYiRenDaoXian.lean · 《太乙人道命法》卷六百九十八：大游真限、阳九限、大运、百六限
  底本：《古今图书集成·博物汇编·艺术典》卷六百九十八《太乙人道命法二》
        「定大游真限」「大游限」「阳九限」「大运」「百六限」「起大限小限式」
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  大游真限：看时支，从六合支辰行起（寅→亥），逐宫按图列年数周而复始。
    图列（自丑起）：丑五 酉六 午七 亥七 寅十一 巳四 子四 卯十三 辰十二 未六 申五 戌五，合 85 年。
    例：寅时生 → 六合亥 → 亥宫 1–7 岁，次 8–18 岁入寅宫（十一年），次 19–22 岁入巳宫（四年）。
  阳九限：日干化气长生宫起（甲己化土→午、乙庚化金→巳、丙辛化水→申、
    丁壬化木→亥、戊癸化火→寅），化气宫住五年（至六岁移宫），后每十年一宫，男顺女逆。
  大运：生月之宫住五年，后各住十年；阳男阴女顺，阴男阳女逆。
  百六限：生日、生时干支数并纳音后天数相加，再加天地成数五十五，
    以六十除之，余数自生日起数至受气日。
    例（辛未日庚寅时）：辛7 未8 纳音土15 = 30；庚8 寅7 纳音木11 = 26；总 56；
      56 + 55 = 111；111 − 60 = 51；自辛未「退後数五十一日得壬戌日」。
    按六十甲子：辛未为第 8 位（0 起 7），顺数 51 → 58（壬戌）✓；
    逆数 51 → 16（庚辰）✗ —— 原文「退一位逆數」与所举壬戌不合（疑 59）。
-/

/-! ### 六合与大游真限 -/

/-- 六合：子丑、寅亥、卯戌、辰酉、巳申、午未。 -/
def liuHe (b : Nat) : Nat :=
  if b % 12 < 2 then 1 - b % 12 else 13 - b % 12

/-- 六合全表核对：寅时合亥。 -/
theorem liuHe_table :
    liuHe 0 = 1 ∧ liuHe 1 = 0 ∧ liuHe 2 = 11 ∧ liuHe 3 = 10 ∧ liuHe 4 = 9 ∧
    liuHe 5 = 8 ∧ liuHe 6 = 7 ∧ liuHe 7 = 6 ∧ liuHe 8 = 5 ∧ liuHe 9 = 4 ∧
    liuHe 10 = 3 ∧ liuHe 11 = 2 := by decide

/-- 大游限宫序（自丑起周而复始）：丑 酉 午 亥 寅 巳 子 卯 辰 未 申 戌。 -/
def daYouPalaces : List Nat := [1, 9, 6, 11, 2, 5, 0, 3, 4, 7, 8, 10]

/-- 大游限各宫年数（与上表同序）：5 6 7 7 11 4 4 13 12 6 5 5。 -/
def daYouYears : List Nat := [5, 6, 7, 7, 11, 4, 4, 13, 12, 6, 5, 5]

/-- 地支在宫序表中的位置。 -/
def ringIdx (b : Nat) : Nat :=
  match b % 12 with
  | 1 => 0 | 9 => 1 | 6 => 2 | 11 => 3 | 2 => 4 | 5 => 5
  | 0 => 6 | 3 => 7 | 4 => 8 | 7 => 9 | 8 => 10 | _ => 11

/-- 起限宫序：时支六合所在。 -/
def daYouStart (hour : Nat) : Nat := ringIdx (liuHe (hour % 12))

/-- 第 k 限所在之宫。 -/
def daYouPalace (hour k : Nat) : Nat :=
  daYouPalaces.getD ((daYouStart hour + k) % 12) 0

/-- 第 k 限所主年数。 -/
def daYouLen (hour k : Nat) : Nat :=
  daYouYears.getD ((daYouStart hour + k) % 12) 0

/-- 第 k 限止岁：累加各限年数。 -/
def daYouEnd (hour k : Nat) : Nat :=
  (List.range (k + 1)).foldl
    (fun acc i => acc + daYouYears.getD ((daYouStart hour + i) % 12) 0) 0

/-- 卷首算例：寅时生 → 六合亥 → 亥宫 1–7 岁（七年）。 -/
example : daYouPalace 2 0 = 11 := by decide
example : daYouLen 2 0 = 7 := by decide
example : daYouEnd 2 0 = 7 := by decide

/-- 次 8–18 岁入寅宫（十一年）。 -/
example : daYouPalace 2 1 = 2 := by decide
example : daYouLen 2 1 = 11 := by decide
example : daYouEnd 2 1 = 18 := by decide

/-- 次 19–22 岁入巳宫（四年）。 -/
example : daYouPalace 2 2 = 5 := by decide
example : daYouLen 2 2 = 4 := by decide
example : daYouEnd 2 2 = 22 := by decide

/-- 十二限年数合计八十五年（图列十二数之和）。 -/
theorem daYou_sum : daYouEnd 2 11 = 85 := by decide

/-- 限岁只依时支（mod 12）。 -/
theorem daYouEnd_mod (hour k : Nat) : daYouEnd (hour % 12) k = daYouEnd hour k := by
  unfold daYouEnd daYouStart
  simp only [Nat.mod_mod]

/-- 十二限合计与起时无关，恒为八十五年。 -/
theorem daYou_sum_all (hour : Nat) : daYouEnd hour 11 = 85 := by
  have hcheck : (List.range 12).all (fun h => daYouEnd h 11 == 85) = true := by decide
  have hmem : hour % 12 ∈ List.range 12 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp hcheck (hour % 12) hmem
  simp only [beq_iff_eq] at h
  rw [← daYouEnd_mod hour 11, h]

/-! ### 阳九限（日干化气长生宫） -/

/-- 日干化气长生宫：甲己→午（6）、乙庚→巳（5）、丙辛→申（8）、丁壬→亥（11）、戊癸→寅（2）。 -/
def huaQiGong (gan : Nat) : Nat :=
  match gan % 10 with
  | 0 => 6 | 5 => 6
  | 1 => 5 | 6 => 5
  | 2 => 8 | 7 => 8
  | 3 => 11 | 8 => 11
  | _ => 2

/-- 化气五行先天生数：水一、火二、木三、金四、土五。 -/
def huaQiShu (gan : Nat) : Nat :=
  match gan % 10 with
  | 0 => 5 | 5 => 5   -- 甲己化土，数五
  | 1 => 4 | 6 => 4   -- 乙庚化金，数四
  | 2 => 1 | 7 => 1   -- 丙辛化水，数一
  | 3 => 3 | 8 => 3   -- 丁壬化木，数三
  | _ => 2            -- 戊癸化火，数二

/-- 化气宫表核对。 -/
theorem huaQiGong_table :
    huaQiGong 0 = 6 ∧ huaQiGong 5 = 6 ∧ huaQiGong 1 = 5 ∧ huaQiGong 6 = 5 ∧
    huaQiGong 2 = 8 ∧ huaQiGong 7 = 8 ∧ huaQiGong 3 = 11 ∧ huaQiGong 8 = 11 ∧
    huaQiGong 4 = 2 ∧ huaQiGong 9 = 2 := by decide

/-- 化气生数表核对：土五、金四、水一、木三、火二。 -/
theorem huaQiShu_table :
    huaQiShu 0 = 5 ∧ huaQiShu 1 = 4 ∧ huaQiShu 2 = 1 ∧ huaQiShu 3 = 3 ∧ huaQiShu 4 = 2 := by
  decide

/-- 阳九限：化气宫住五年（至六岁移宫），后每十年一宫，男顺女逆。 -/
def yangJiuXian (dayGan : Nat) (male : Bool) (age : Nat) : Nat :=
  let base := huaQiGong dayGan
  let k := if age ≤ 5 then 0 else (age - 6) / 10 + 1
  if male then (base + k) % 12 else (base + 12 - k % 12) % 12

/-- 原文例：甲己日化土生于午，午宫起限住五年，至六岁方移次宫（男顺 → 未）。 -/
example : yangJiuXian 0 true 1 = 6 := by decide
example : yangJiuXian 0 true 5 = 6 := by decide
example : yangJiuXian 0 true 6 = 7 := by decide
example : yangJiuXian 0 true 15 = 7 := by decide
example : yangJiuXian 0 true 16 = 8 := by decide

/-- 女命逆行：六岁移至巳宫。 -/
example : yangJiuXian 0 false 6 = 5 := by decide

/-! ### 大运 -/

/-- 大运：生月之宫住五年，后各住十年；顺逆由阳男阴女 / 阴男阳女定。 -/
def daYun (monthPalace : Nat) (shun : Bool) (age : Nat) : Nat :=
  let k := if age ≤ 5 then 0 else (age - 6) / 10 + 1
  if shun then (monthPalace + k) % 12 else (monthPalace + 12 - k % 12) % 12

/-- 例：生月宫在巳（5），顺行 → 1–5 岁巳、6–15 岁午、16–25 岁未。 -/
example : daYun 5 true 1 = 5 ∧ daYun 5 true 5 = 5 := by decide
example : daYun 5 true 6 = 6 ∧ daYun 5 true 15 = 6 := by decide
example : daYun 5 true 16 = 7 := by decide

/-- 逆行则 6–15 岁在辰。 -/
example : daYun 5 false 6 = 4 := by decide

/-- 阳九限与大运同构：宫位公式相同，唯起宫不同（化气长生宫 vs 生月宫）。 -/
theorem xian_daYun_same_rule (g : Nat) (b : Bool) (a : Nat) :
    yangJiuXian g b a = daYun (huaQiGong g) b a := rfl

/-! ### 百六限：干支数、纳音后天数与受气日 -/

/-- 天干数：甲9 乙8 丙7 丁6 戊5 己9 庚8 辛7 壬6 癸5。 -/
def ganShu (g : Nat) : Nat := [9, 8, 7, 6, 5, 9, 8, 7, 6, 5].getD (g % 10) 0

/-- 地支数：子9 丑8 寅7 卯6 辰5 巳4 午9 未8 申7 酉6 戌5 亥4。 -/
def zhiShu (z : Nat) : Nat := [9, 8, 7, 6, 5, 4, 9, 8, 7, 6, 5, 4].getD (z % 12) 0

/-- 纳音后天数（每两甲子一音，30 组）：金13 火9 木11 土15 水7。 -/
def naYinTable : List Nat :=
  [13, 9, 11, 15, 13, 9, 7, 15, 13, 11,
   7, 15, 9, 11, 7, 13, 9, 11, 15, 13,
   9, 7, 15, 13, 11, 7, 15, 9, 11, 7]

/-- 纳音后天数：六十甲子序号（0 起）所在音，取后天数。 -/
def naYinHouTian (jiaziIdx : Nat) : Nat := naYinTable.getD (jiaziIdx % 60 / 2) 0

/-- 辛未（序号 7）纳音路旁土 → 15；庚寅（序号 26）纳音松柏木 → 11。 -/
example : naYinHouTian 7 = 15 := by decide
example : naYinHouTian 26 = 11 := by decide

/-- 天地成数（大衍之数）：五十五。 -/
def daYan : Nat := 55

/-- 起大限小限式：生日干支数与纳音、生时干支数与纳音相加，再加五十五。 -/
def baiLiuSum (dayIdx hourIdx : Nat) : Nat :=
  ganShu (dayIdx % 10) + zhiShu (dayIdx % 12) + naYinHouTian dayIdx +
  ganShu (hourIdx % 10) + zhiShu (hourIdx % 12) + naYinHouTian hourIdx + daYan

/-- 原文例：辛未（7）日庚寅（26）时，六数相加 56，再加 55 得 111。 -/
theorem baiLiu_56 : ganShu 7 + zhiShu 7 + naYinHouTian 7 +
    ganShu 6 + zhiShu 2 + naYinHouTian 26 = 56 := by decide

/-- 111 除六十余五十一。 -/
theorem baiLiu_111 : baiLiuSum 7 26 = 111 ∧ baiLiuSum 7 26 % 60 = 51 := by decide

/-- 顺数五十一：自辛未（7）进至 58 = 壬戌 —— 原文所举「壬戌日」。 -/
theorem baiLiu_forward : (7 + 51) % 60 = 58 := by decide
example : 58 % 10 = 8 ∧ 58 % 12 = 10 := by decide   -- 壬戌

/-- 逆数五十一：自辛未（7）退至 16 = 庚辰 —— 「退一位逆数」所当得。 -/
theorem baiLiu_backward : (7 + 60 - 51) % 60 = 16 := by decide
example : 16 % 10 = 6 ∧ 16 % 12 = 4 := by decide   -- 庚辰

/-- 疑 59：原文「從本人生日退一位逆數」得庚辰，而原文作壬戌——
    算例实为顺数，与「逆數」字面相反。 -/
theorem baiLiu_issue59 : (7 + 51) % 60 ≠ (7 + 60 - 51) % 60 := by decide

/-- 百六大限：受气日干化气长生宫起，每宫三年；男逆女顺。 -/
def baiLiuDaXian (start : Nat) (male : Bool) (year : Nat) : Nat :=
  let k := (year - 1) / 3
  if male then (start + 12 - k % 12) % 12 else (start + k) % 12

/-- 百六小限：同起宫，一年一宫；男逆女顺。 -/
def baiLiuXiaoXian (start : Nat) (male : Bool) (year : Nat) : Nat :=
  let k := year - 1
  if male then (start + 12 - k % 12) % 12 else (start + k) % 12

/-- 原文例：壬化水，长生死在亥宫（11）起三年——男命 1–3 岁在亥，4–6 岁在戌。 -/
example : baiLiuDaXian 11 true 1 = 11 ∧ baiLiuDaXian 11 true 3 = 11 := by decide
example : baiLiuDaXian 11 true 4 = 10 := by decide
example : baiLiuDaXian 11 false 4 = 0 := by decide

/-- 小限一年一移：男命 1 岁亥、2 岁戌、3 岁酉。 -/
example : baiLiuXiaoXian 11 true 1 = 11 ∧ baiLiuXiaoXian 11 true 2 = 10 ∧
    baiLiuXiaoXian 11 true 3 = 9 := by decide
