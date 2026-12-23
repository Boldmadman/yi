/-
  BuShiXunKong.lean · 《卜筮正宗》旬空 · 月破 · 真空
  底本：03 通玄赋「六甲旬空起例」「月破定例」「用神空亡诀」；04 旬空论

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死：
  ① 旬空：六十甲子十日一旬，旬首地支 h 起，顺行十位；旬内所无之二支即空——
     空支 = h+10、h+11（mod 12），即旬首前两位；
     六旬：甲子旬戌亥、甲戌旬申酉、甲申旬午未、甲午旬辰巳、甲辰旬寅卯、甲寅旬子丑；
  ② 月破：月建所冲之支，即建支 +6（mod 12）；
  ③ 真空（用神空亡诀）：「春土夏金秋树木，三冬逢火是真空」——春土、夏金、秋木、冬火
     遇旬空谓之真空。
-/

namespace BuShiXunKong

/-- 六十甲子日：第 i 日 干 = i%10，支 = i%12（i = 0..59）。 -/
def days : List (Nat × Nat) := (List.range 60).map (fun i => (i % 10, i % 12))

/-- 旬首地支：h = 日支 − 日干（mod 12）。 -/
def xunHead (stem branch : Nat) : Nat := (branch + 12 - stem) % 12

/-- 旬空二支：旬首前两位（h+10、h+11 mod 12）。 -/
def kong (stem branch : Nat) : List Nat :=
  let h := xunHead stem branch
  [(h + 10) % 12, (h + 11) % 12]

/-- 一旬十日的日支（自旬首顺行十位）。 -/
def xunBranches (h : Nat) : List Nat := (List.range 10).map (fun k => (h + k) % 12)

/-- 六旬空表（旬首子、戌、申、午、辰、寅 → 空支）。 -/
theorem xun_table :
    (List.range 6).map (fun k =>
      let h := (12 - 2 * k) % 12
      kong 0 h) =
    [[10, 11], [8, 9], [6, 7], [4, 5], [2, 3], [0, 1]] := by decide

/-- 六旬空表与书逐句相合：甲子旬戌亥、甲戌旬申酉、甲申旬午未、甲午旬辰巳、甲辰旬寅卯、甲寅旬子丑。 -/
theorem xun_table_book :
    kong 0 0 = [10, 11] ∧    -- 甲子旬 戌亥
    kong 0 10 = [8, 9] ∧     -- 甲戌旬 申酉
    kong 0 8 = [6, 7] ∧      -- 甲申旬 午未
    kong 0 6 = [4, 5] ∧      -- 甲午旬 辰巳
    kong 0 4 = [2, 3] ∧      -- 甲辰旬 寅卯
    kong 0 2 = [0, 1] := by decide  -- 甲寅旬 子丑

/-- 旬空二支不在旬内十日之支中（旬内无此二支故曰空）。 -/
theorem kong_not_in_xun :
    days.all (fun d =>
      let h := xunHead d.1 d.2
      (xunBranches h).all (fun b => !(kong d.1 d.2).contains b) &&
      (kong d.1 d.2).all (fun b => !(xunBranches h).contains b)) = true := by decide

/-- 旬内十支 + 空支二支 = 十二支无重无漏。 -/
theorem xun_plus_kong_is_12 :
    (List.range 6).all (fun k =>
      let h := (12 - 2 * k) % 12
      (xunBranches h ++ kong 0 h).length == 12 &&
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].all (fun b =>
        (xunBranches h ++ kong 0 h).count b == 1)) = true := by decide

/-- 每一支在六十日中恰有十日旬空（六旬 × 二支 × 十日 ÷ 十二支 = 10）。 -/
theorem kong_count :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map (fun b =>
      days.countP (fun d => (kong d.1 d.2).contains b)) =
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10] := by decide

/-- 空支恒二支且互异。 -/
theorem kong_two :
    days.all (fun d =>
      let k := kong d.1 d.2
      k.length == 2 && k.eraseDups.length == 2) = true := by decide

/-! ### 月破 -/

/-- 月破：月建所冲之支（+6 mod 12）。 -/
def monthPo (m : Nat) : Nat := (m + 6) % 12

/-- 十二月建月破与书「月破定例」逐句相合：建寅破申、建卯破酉、建辰破戌、建巳破亥、
    建午破子、建未破丑、建申破寅、建酉破卯、建戌破辰、建亥破巳、建子破午、建丑破未。 -/
theorem monthPo_table :
    [monthPo 2, monthPo 3, monthPo 4, monthPo 5, monthPo 6, monthPo 7,
     monthPo 8, monthPo 9, monthPo 10, monthPo 11, monthPo 0, monthPo 1]
      = [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7] := by decide

/-- 月破为无不动点之对合（破破复还）。 -/
theorem monthPo_invol :
    (List.range 12).all (fun m => monthPo (monthPo m) == m && monthPo m != m) = true := by decide

/-! ### 真空（用神空亡诀） -/

/-- 四季：0 春，1 夏，2 秋，3 冬；真空之五行：春土(4)、夏金(0)、秋木(1)、冬火(3)。 -/
def zhenKong : Nat → Nat
  | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 3 | _ => 9

/-- 真空四时：春土夏金秋木冬火。 -/
theorem zhenKong_table : [zhenKong 0, zhenKong 1, zhenKong 2, zhenKong 3] = [4, 0, 1, 3] := by decide

end BuShiXunKong
