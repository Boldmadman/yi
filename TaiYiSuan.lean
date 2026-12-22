/-
  TaiYiSuan.lean · 主客置算：大将、参将的约简规则
  底本：《太乙金镜式经》卷二【推太乙式仪法】第八条 + 七术全部算例
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  经文规则：「若得十，置一；若得二十四，弃二十，置四，余皆以例而推之。」
  钉法：以七术十例为 ground truth。十个算例中九个由
    大将 = 算 mod 10，参将 = 3 × 大将 mod 10
  解释；唯一例外「客计三十，大将三，参将九」要求余零时取十位
  （30 → 3，再 3×3 = 9）。此修正同时使「得十置一」（10 → 1）成立。
  「得二十四弃二十置四」两读皆通：大将 24 → 4（mod 10），
  或参将 3 × 8 = 24 → 4——与两定义均相容。
-/

/-- 大将：算满十去十取余；余零则取十位（得十置一、得三十置三）。 -/
def daJiang (s : Nat) : Nat :=
  let r := s % 10
  if r = 0 then s / 10 % 10 else r

/-- 参将：三倍大将而弃十位（3 × 8 = 24，弃二十置四）。 -/
def canJiang (s : Nat) : Nat := (3 * daJiang s) % 10

/-! ### 七术十例全数核对（ground truth） -/

-- 白云卷空：主算七，大将七，参将一
example : daJiang 7 = 7 ∧ canJiang 7 = 1 := ⟨rfl, rfl⟩
-- 白云卷空：客算十三，大将三，参将九
example : daJiang 13 = 3 ∧ canJiang 13 = 9 := ⟨rfl, rfl⟩
-- 太乙当时：主算二十九，主大将九宫，主参将七宫
example : daJiang 29 = 9 ∧ canJiang 29 = 7 := ⟨rfl, rfl⟩
-- 太乙当时：客算单四，客大将四宫，客参将二宫
example : daJiang 4 = 4 ∧ canJiang 4 = 2 := ⟨rfl, rfl⟩
-- 雷公入水：主算十八，大将八，参将四
example : daJiang 18 = 8 ∧ canJiang 18 = 4 := ⟨rfl, rfl⟩
-- 雷公入水：客算十九，大将九，参将七
example : daJiang 19 = 9 ∧ canJiang 19 = 7 := ⟨rfl, rfl⟩
-- 白龙得云：主算十六，大将六，参将八
example : daJiang 16 = 6 ∧ canJiang 16 = 8 := ⟨rfl, rfl⟩
-- 白龙得云：客计三十，大将三，参将九——钉死「余零取十位」
example : daJiang 30 = 3 ∧ canJiang 30 = 9 := ⟨rfl, rfl⟩
-- 回军无言：主算十四，大将四，参将二
example : daJiang 14 = 4 ∧ canJiang 14 = 2 := ⟨rfl, rfl⟩
-- 回军无言：客计得九，大将九，参将七
example : daJiang 9 = 9 ∧ canJiang 9 = 7 := ⟨rfl, rfl⟩

/-! ### 经文规则核对 -/

/-- 「若得十，置一」：算十，大将一。 -/
example : daJiang 10 = 1 := rfl
/-- 「得二十四弃二十置四」读作大将约简：算二十四，大将四。 -/
example : daJiang 24 = 4 := rfl
/-- 同句读作参将约简：算八，参将 3×8 = 24 → 4。两读与两定义均相容。 -/
example : canJiang 8 = 4 := rfl

/-! ### 结构性质 -/

/-- 参将由大将完全决定。 -/
theorem canJiang_eq (s : Nat) : canJiang s = (3 * daJiang s) % 10 := rfl

/-- 大将、参将皆在宫号 1–9 之内（算 1–45 的全部实用范围；算零不入式）。 -/
theorem daJiang_in_range :
    (List.range 46).all (fun s =>
      s == 0 ||
        Decidable.decide (1 ≤ daJiang s ∧ daJiang s ≤ 9 ∧ 1 ≤ canJiang s ∧ canJiang s ≤ 9)) = true := by
  decide
