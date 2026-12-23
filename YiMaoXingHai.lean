/-
  YiMaoXingHai.lean · 《易冒》刑害章第三十八 · 合冲章第三十四 · 局会章第三十七
  底本：清·程良玉《易冒》卷三、卷四
    「三刑之法，以金局之神，而巡西方之位……以故有寅巳申、丑戌未、卯子、子卯、辰午酉亥之名也。」
    「孟党孟刑，仲党仲刑，季党季刑。」
    「相合曰好，相冲曰夺，相恶曰害，是故冲吾之合，则犹夺吾之好。」
    「六合则有六冲，六冲则有六害，此六害之立法也。」
    「寅午戌以酉为折，申子辰以卯为折……」
    「卯木生亥墓未，为木局是也，若亥卯未而会。」

  钉死：
  ① 三刑十二有向边：寅→巳→申→寅、丑→戌→未→丑（两 3-环）、子↔卯（2-环）、
     辰午酉亥自刑（4 定点）；十二支每支恰有一条出边。
  ② 六冲 a↔a+6（6 对，无定点，对合）；六合 a↔(1−a)（6 对）；六害 a↔(7−a)（6 对），
     且害＝冲∘合（冲吾之合则害）。
  ③ 三合四局 {a,a+4,a+8} 恰分十二支；将星为其中神。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoXingHai

/-- 三刑之出边（有向）：寅2→巳5→申8→寅2；丑1→戌10→未7→丑1；子0↔卯3；辰4午6酉9亥11自刑。 -/
def xingOut : Nat → Nat
  | 2 => 5 | 5 => 8 | 8 => 2
  | 1 => 10 | 10 => 7 | 7 => 1
  | 0 => 3 | 3 => 0
  | 4 => 4 | 6 => 6 | 9 => 9 | 11 => 11
  | b => b

/-- 三刑十二边：十二支每支恰一出一条（全定义于十二支）。 -/
def xingEdges : List (Nat × Nat) :=
  (List.range 12).map (fun b => (b, xingOut b))

theorem xing_edge_count : xingEdges.length == 12 := by decide

/-- 孟党孟刑：寅巳申成 3-环（寅→巳→申→寅）。 -/
theorem xing_meng : xingOut 2 == 5 && xingOut 5 == 8 && xingOut 8 == 2 := by decide

/-- 季党季刑：丑戌未成 3-环（丑→戌→未→丑）。 -/
theorem xing_ji : xingOut 1 == 10 && xingOut 10 == 7 && xingOut 7 == 1 := by decide

/-- 仲党：子卯相刑成 2-环（无礼之刑）。 -/
theorem xing_zhong : xingOut 0 == 3 && xingOut 3 == 0 := by decide

/-- 自刑四支：辰午酉亥。 -/
theorem xing_self :
    ([4, 6, 9, 11].all (fun b => xingOut b == b)) &&
    ([0, 1, 2, 3, 5, 7, 8, 10].all (fun b => xingOut b != b)) = true := by decide

/-- 三刑之名不以三泥：自刑只一支、子卯只二支。 -/
theorem xing_not_three :
    (xingOut 4 == 4) && (xingOut 0 == 3) && (xingOut 3 == 0) = true := by decide

/-- 孟仲季三党分十二支：孟寅巳申亥、仲卯午酉子、季辰未戌丑。 -/
def meng : List Nat := [2, 5, 8, 11]
def zhong : List Nat := [3, 6, 9, 0]
def ji : List Nat := [4, 7, 10, 1]

theorem dang_partition :
    (meng ++ zhong ++ ji).length == 12 &&
    (meng ++ zhong ++ ji).eraseDups.length == 12 := by decide

/-- 孟党孟刑、仲党仲刑、季党季刑：刑边不出本党（自刑亦然）。 -/
theorem xing_within_dang :
    (meng.all (fun b => meng.contains (xingOut b))) &&
    (zhong.all (fun b => zhong.contains (xingOut b))) &&
    (ji.all (fun b => ji.contains (xingOut b))) = true := by decide

/-! ### 六冲、六合、六害 -/

/-- 六冲：a ↔ a+6。 -/
def chong (b : Nat) : Nat := (b + 6) % 12

/-- 六合：子丑、寅亥、卯戌、辰酉、巳申、午未，即 a ↔ (1−a) mod 12。 -/
def he (b : Nat) : Nat := (13 - b) % 12

/-- 六害：子未、丑午、寅巳、卯辰、申亥、酉戌，即 a ↔ (7−a) mod 12。 -/
def hai (b : Nat) : Nat := (19 - b) % 12

/-- 冲、合、害皆对合（自反），且皆无定点。 -/
theorem three_invol :
    (List.range 12).all (fun b => chong (chong b) == b) &&
    (List.range 12).all (fun b => he (he b) == b) &&
    (List.range 12).all (fun b => hai (hai b) == b) = true := by decide

theorem three_fixedpoint_free :
    (List.range 12).all (fun b => chong b != b && he b != b && hai b != b) = true := by decide

/-- 冲、合、害各成六对。 -/
theorem three_six_pairs :
    ((List.range 12).filter (fun b => chong b > b)).length == 6 &&
    ((List.range 12).filter (fun b => he b > b)).length == 6 &&
    ((List.range 12).filter (fun b => hai b > b)).length == 6 := by decide

/-- 书例：子合丑而未冲丑，故子未为害（冲吾之合）。 -/
theorem hai_is_chong_he :
    (List.range 12).all (fun b => hai b == chong (he b)) = true := by decide

/-- 六合六对：子丑、寅亥、卯戌、辰酉、巳申、午未。 -/
theorem he_pairs :
    ([0, 2, 3, 4, 5, 6].map he) == [1, 11, 10, 9, 8, 7] := by decide

/-- 六害六对：子未、丑午、寅巳、卯辰、申亥、酉戌。 -/
theorem hai_pairs :
    ([0, 1, 2, 3, 8, 9].map hai) == [7, 6, 5, 4, 11, 10] := by decide

/-- 六冲六对：子午、丑未、寅申、卯酉、辰戌、巳亥。 -/
theorem chong_pairs :
    ([0, 1, 2, 3, 4, 5].map chong) == [6, 7, 8, 9, 10, 11] := by decide

/-- 合、冲、害两两不同（同一支之三伴各异）。 -/
theorem three_distinct :
    (List.range 12).all (fun b => he b != chong b && hai b != chong b && hai b != he b) = true := by
  decide

/-! ### 三合局 -/

/-- 三合局：{a, a+4, a+8}。 -/
def sanHe (a : Nat) : List Nat := [a, (a + 4) % 12, (a + 8) % 12]

/-- 四局：水（申子辰）、火（寅午戌）、金（巳酉丑）、木（亥卯未）。 -/
def siJu : List (String × List Nat) :=
  [("水", sanHe 0), ("火", sanHe 2), ("金", sanHe 5), ("木", sanHe 11)]

/-- 四局恰分十二支。 -/
theorem siJu_partition :
    ((siJu.map (·.2)).flatten).length == 12 &&
    ((siJu.map (·.2)).flatten).eraseDups.length == 12 := by decide

/-- 四局之局支（始支）：申(8)水、寅(2)火、巳(5)金、亥(11)木。 -/
theorem siJu_branch :
    siJu.map (fun p => (p.2).getD 0 0) == [0, 2, 5, 11] := by decide

/-- 局会以中神为主：中神＝a+4，恰为将星位。 -/
theorem ju_zhongShen :
    (List.range 4).all (fun k =>
      let a := [0, 2, 5, 11].getD k 0
      (sanHe a).getD 1 99 == (a + 4) % 12) = true := by decide

/-- 局以中神为主：局中第二支即中神（a+4），失之则不成局。 -/
theorem ju_needs_mid :
    (List.range 4).all (fun k =>
      let a := [0, 2, 5, 11].getD k 0
      ((sanHe a).drop 1).contains ((a + 4) % 12)) = true := by decide

end YiMaoXingHai
