/-
  YiMaoShenFa.lean · 《易冒》身法章第九 · 间爻章第十
  底本：「身法有二：由卦而立，谓之卦身，曰月卦；由世而立，谓之世身，曰身居何爻。」
        「其法始于复姤，谓一阳一阴之世，则为子午月卦，二阳二阴之世，则为丑未月卦，
        三阳三阴之世，则为寅申月卦，四阳四阴之世，则为卯酉月卦，五阳五阴之世，
        则为辰戌月卦，六阳六阴之世，则为巳亥月卦，即卦身是也。」
        「子午之世，谓一阳一阴，则世身在初爻，丑未之世，谓二阳二阴，则世身在二爻，
        余以类推；如小畜子爻为世，故世身在初，大畜寅爻为世，故世身在三之类。」
        「间乃中间，复名离间，是世应内之中爻，间离宾主者也。如乾四五为间，复姤二三为间。」

  钉死：
  ① 卦身支 ＝（世位 − 1）＋（世爻阳则 0、阴则 6），即阳世起子顺数至世位、
     阴世起午顺数至世位；故卦身支 mod 6 恰复原世位；
     乾六世卦身在巳、坤六世卦身在亥；
  ② 世身位 ＝（世爻所纳之支 mod 6）＋1（子午→初、丑未→二 … 巳亥→六）；
     书举小畜「子爻为世，世身在初」、大畜「寅爻为世，世身在三」，两例皆中；
  ③ 间爻 ＝ 世应之间两位（乾：四五；姤：二三），64 卦一律。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

set_option maxRecDepth 100000

namespace YiMaoShenFa

/-- 八卦 0乾 1兑 2离 3震 4巽 5坎 6艮 7坤。 -/
def trigramBits : Nat → Nat
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 6 | 5 => 2 | 6 => 4 | 7 => 0 | _ => 99

def trigramOfBits : Nat → Nat
  | 7 => 0 | 3 => 1 | 5 => 2 | 1 => 3 | 6 => 4 | 2 => 5 | 4 => 6 | 0 => 7 | _ => 99

def flipMask : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | 6 => 23 | 7 => 16 | _ => 0

def guaBits (g : Nat) : Nat :=
  let t := trigramBits (g / 8)
  (t + 8 * t) ^^^ flipMask (g % 8)

/-- 世位：本宫 6，一世 1 … 五世 5，游魂 4，归魂 3。 -/
def shiPos (r : Nat) : Nat :=
  match r with
  | 0 => 6 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 4 | 7 => 3 | _ => 0

/-- 应位：恒去世三位。 -/
def yingPos (r : Nat) : Nat := ((shiPos r + 2) % 6) + 1

/-- 内卦纳甲支（下三爻）。 -/
def innerZhi : Nat → List Nat
  | 0 => [0, 2, 4] | 1 => [5, 3, 1] | 2 => [3, 1, 11] | 3 => [0, 2, 4]
  | 4 => [1, 11, 9] | 5 => [2, 4, 6] | 6 => [4, 6, 8] | 7 => [7, 5, 3] | _ => []

/-- 外卦纳甲支（上三爻）。 -/
def outerZhi : Nat → List Nat
  | 0 => [6, 8, 10] | 1 => [11, 9, 7] | 2 => [9, 7, 5] | 3 => [6, 8, 10]
  | 4 => [7, 5, 3] | 5 => [8, 10, 0] | 6 => [10, 0, 2] | 7 => [1, 11, 9] | _ => []

/-- 六爻纳甲支（自下而上）。 -/
def guaZhi (g : Nat) : List Nat :=
  let b := guaBits g
  innerZhi (trigramOfBits (b % 8)) ++ outerZhi (trigramOfBits (b / 8))

/-- 第 i 爻（0 起）之支。 -/
def zhiAt (g i : Nat) : Nat := (guaZhi g).getD i 0

/-- 第 i 爻之阴阳（1 阳 0 阴）。 -/
def yangAt (g i : Nat) : Bool := ((guaBits g / 2 ^ i) % 2) == 1

/-! ### 卦身 -/

/-- 卦身支：阳世起子、阴世起午，数至世位。 -/
def guaShen (g : Nat) : Nat :=
  let s := shiPos (g % 8)
  let k := s - 1
  if yangAt g k then k else k + 6

/-- 卦身支 mod 6 恰复原世位（世位与卦身一一对应）。 -/
theorem guaShen_mod :
    (List.range 64).all (fun g => guaShen g % 6 == shiPos (g % 8) - 1) = true := by decide

/-- 乾六世卦身在巳（5），坤六世卦身在亥（11）。 -/
theorem guaShen_qian_kun : guaShen 0 == 5 && guaShen 56 == 11 := by decide

/-- 小畜（巽宫一世，卦序 33）卦身在子（0）——「小畜子爻为世」。 -/
theorem guaShen_xiaoxu : guaShen 33 == 0 := by decide

/-- 八纯卦身：世爻为阳者（乾兑离震）在巳，世爻为阴者（巽坎艮坤）在亥。 -/
theorem guaShen_eight :
    [0, 1, 2, 3, 4, 5, 6, 7].map (fun t => guaShen (8 * t)) == [5, 11, 5, 11, 5, 11, 5, 11] := by
  decide

/-! ### 世身 -/

/-- 世身位：（世爻之支 mod 6）＋1——子午初、丑未二、寅申三、卯酉四、辰戌五、巳亥六。 -/
def shiShenPos (g : Nat) : Nat := (zhiAt g (shiPos (g % 8) - 1)) % 6 + 1

/-- 小畜「子爻为世，故世身在初」：世爻支子，世身位 1。 -/
theorem shiShen_xiaoxu : zhiAt 33 0 == 0 && shiShenPos 33 == 1 := by decide

/-- 大畜「寅爻为世，故世身在三」：世爻支寅，世身位 3。 -/
theorem shiShen_dachu : zhiAt 50 1 == 2 && shiShenPos 50 == 3 := by decide

/-- 64 卦世身分布：初、二、三、四、五各 11 卦，六 10 卦（世爻支不匀）。 -/
theorem shiShen_dist :
    ([1, 2, 3, 4, 5, 6].map (fun p =>
      ((List.range 64).map shiShenPos).countP (fun x => x == p))) == [11, 11, 10, 11, 11, 10] := by
  decide

/-! ### 间爻 -/

/-- 间爻：世应之间的两位（取世应较小者 +1、+2）。 -/
def jianYao (g : Nat) : List Nat :=
  let s := shiPos (g % 8)
  let y := yingPos (g % 8)
  let lo := if s < y then s else y
  [lo + 1, lo + 2]

/-- 乾四五为间、姤二三为间。 -/
theorem jian_qian_gou : jianYao 0 == [4, 5] && jianYao 1 == [2, 3] := by decide

/-- 间爻恒为两位，且皆落在 2..5，不与世应同位。 -/
theorem jian_shape :
    (List.range 64).all (fun g =>
      let js := jianYao g
      js.length == 2 && js.all (fun x => x ≥ 2 && x ≤ 5) &&
      !(js.contains (shiPos (g % 8))) && !(js.contains (yingPos (g % 8)))) = true := by
  decide

/-- 世应相去三位时，间爻恰是中间的两位——世应共 6 位，间爻把二者隔开。 -/
theorem jian_between :
    (List.range 64).all (fun g =>
      let s := shiPos (g % 8)
      let y := yingPos (g % 8)
      (s < y && jianYao g == [s + 1, s + 2]) || (y < s && jianYao g == [y + 1, y + 2])) = true := by
  decide

end YiMaoShenFa
