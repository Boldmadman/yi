/-
  TaiYiYangJiu.lean · 阳九百六：卷七末二法（灾厄推步）
  底本：《太乙金镜式经》卷七【推太岁有阳九之灾法】【推太乙有百六之厄法】
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  n = 演纪积年，上元甲寅岁记 0。卷七自纪：上元甲寅至开元十二年甲子
  积 13331 算——13331 ≡ 11 (mod 60)，甲寅 + 11 = 甲子，干支自洽。
  二法同律：变易之年 n ≡ 1 (mod 周期)，即「命起」之年（与十精 r=1 落命起
  同口径）；n = 0 为起拍前槽（上一周期末位）。

  阳九：456 年一阳九，十段 4560 年一元（传文「四千五百六十一为一元」
  系首尾并计读法，456×10 = 4560）。
  百六：288 年一周，24 年移一邦，十二邦恰尽一周；十五周 4320 年一元
  （传文「四千三百三十」与 288×15 = 4320 不合，从 4320，疑讹）。

  算例钉死（n 由开元十二年 13331 与公元年差回推）：
  阳九 平王二十年(前751)入第七、赧王二十年(前295)入第八、延熹五年(162)入第九、
  义宁二年/武德元年(618)入第十；开元十二年后恰 350 年（n = 13681，1074）会阳九之数。
  百六 敬王九年(前511)入第十三、始皇二十四年(前223)入第十四、永平九年(66)入第十五、
  永和十年(354)入次元一百六、贞观十六年(642)入次元二百六——元内序五点全合，
  惟传文「第二元」与上元甲寅锚计得第四元差二，疑点另册（文本疑点清单.md）。
-/

/-! ### 阳九：456 年一段，十段一元 -/

/-- 入第几阳九（元内序 1..10）。 -/
def yangJiuIndex (n : Nat) : Nat := ((n + 4559) % 4560) / 456 + 1

/-- 阳九元序（1 基）。 -/
def yangJiuYuan (n : Nat) : Nat := (n + 4559) / 4560

/-- 阳九所在邦：十三年移一邦，命起寅邦顺行十二邦（寅 = 2）。
    邦轨 156 年自循环，与 456 段法不整除，相位无算例锚定，
    取与全书一致的 n ≡ 1 命起约定，存疑待考。 -/
def yangJiuBang (n : Nat) : Nat := (2 + ((n + 155) % 156) / 13) % 12

theorem yangJiuIndex_period (n : Nat) : yangJiuIndex (n + 4560) = yangJiuIndex n := by
  unfold yangJiuIndex
  omega

theorem yangJiuIndex_range (n : Nat) : 1 ≤ yangJiuIndex n ∧ yangJiuIndex n ≤ 10 := by
  unfold yangJiuIndex
  omega

theorem yangJiuYuan_period (n : Nat) : yangJiuYuan (n + 4560) = yangJiuYuan n + 1 := by
  unfold yangJiuYuan
  omega

theorem yangJiuBang_period (n : Nat) : yangJiuBang (n + 156) = yangJiuBang n := by
  unfold yangJiuBang
  omega

/-- 十三段邦轨：命起寅，每十三年移一邦，顺行十二邦。 -/
theorem yangJiuBang_track :
    (List.range 12).all (fun j => yangJiuBang (j * 13 + 1) == (j + 2) % 12) = true := by
  decide

/-- 十阳九各踞其位：第 k 段起于 n = 456(k−1)+1。 -/
theorem yangJiu_slots :
    (List.range 10).all (fun k => yangJiuIndex (k * 456 + 1) == k + 1) = true := by
  decide

-- 算例（ground truth）
example : 13331 % 60 = 11 := by decide            -- 甲寅+11=甲子，卷七积年干支自洽
example : yangJiuIndex 11857 = 7 := by decide    -- 平王二十年(前751)入第七
example : yangJiuIndex 12313 = 8 := by decide    -- 赧王二十年(前295)入第八
example : yangJiuIndex 12769 = 9 := by decide    -- 延熹五年(162)入第九
example : yangJiuIndex 13225 = 10 := by decide   -- 义宁二年/武德元年(618)入第十
example : yangJiuIndex 13331 = 10 := by decide   -- 开元十二年犹在第十
example : 13681 - 13331 = 350 := rfl             -- 「以后三百五十年方会」恰合
example : yangJiuIndex 13681 = 1 := by decide    -- 1074 入次元第一阳九

/-! ### 百六：288 年一周，24 年移邦，十五周一元 -/

/-- 入第几百六（元内序 1..15）。 -/
def baiLiuIndex (n : Nat) : Nat := ((n + 4319) % 4320) / 288 + 1

/-- 百六元序（1 基；传文元序与上元甲寅锚差二，见疑点清单）。 -/
def baiLiuYuan (n : Nat) : Nat := (n + 4319) / 4320

/-- 百六所在邦：二十四年移一邦，命起寅邦顺行十二邦（寅 = 2）。 -/
def baiLiuBang (n : Nat) : Nat := (2 + ((n + 287) % 288) / 24) % 12

theorem baiLiuIndex_period (n : Nat) : baiLiuIndex (n + 4320) = baiLiuIndex n := by
  unfold baiLiuIndex
  omega

theorem baiLiuIndex_range (n : Nat) : 1 ≤ baiLiuIndex n ∧ baiLiuIndex n ≤ 15 := by
  unfold baiLiuIndex
  omega

theorem baiLiuYuan_period (n : Nat) : baiLiuYuan (n + 4320) = baiLiuYuan n + 1 := by
  unfold baiLiuYuan
  omega

theorem baiLiuBang_period (n : Nat) : baiLiuBang (n + 288) = baiLiuBang n := by
  unfold baiLiuBang
  omega

/-- 十二邦轨：命起寅，每二十四年移一邦，恰尽 288 一周。 -/
theorem baiLiuBang_track :
    (List.range 12).all (fun j => baiLiuBang (j * 24 + 1) == (j + 2) % 12) = true := by
  decide

/-- 十五百六各踞其位：第 k 周起于 n = 288(k−1)+1。 -/
theorem baiLiu_slots :
    (List.range 15).all (fun k => baiLiuIndex (k * 288 + 1) == k + 1) = true := by
  decide

-- 算例（ground truth，五点间隔均恰 288）
example : baiLiuIndex 12097 = 13 := by decide    -- 敬王九年(前511)入第十三
example : baiLiuIndex 12385 = 14 := by decide    -- 始皇二十四年(前223)入第十四
example : baiLiuIndex 12673 = 15 := by decide    -- 永平九年(66)入第十五
example : baiLiuIndex 12961 = 1 := by decide     -- 永和十年(354)入次元一百六
example : baiLiuIndex 13249 = 2 := by decide     -- 贞观十六年(642)入次元二百六
example : baiLiuBang 12961 = 2 := by decide      -- 入周之岁命起寅邦
example : baiLiuBang 13249 = 2 := by decide
example : 12961 - 12673 = 288 := rfl
example : 13249 - 12961 = 288 := rfl

/-!
### 阳九百六与十精的关系
二法与十精同用「置积年以周法去之、不尽命起、筭外所在」的模数管线，
惟周期巨大（456/4560、288/4320）且变易之年 n ≡ 1 (mod 周期)——与十精
r = 1 落命起同口径。阳九邦轨（13 年移邦）与段法 456 不整除，是全书
唯一不成整周期的子轨，疑点另册。百六元序与上元甲寅锚差二，亦另册。
-/
