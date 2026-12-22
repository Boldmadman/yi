/-!
# 大衍筮法概率模块：四营三变

大衍之数五十，其用四十九。一爻三变：分二、挂一、揲四、归奇。
余数整除者以四计，加挂一为奇。

经典口径：每一变的四个余数类均匀。
- 一变（挂一后四十八策，揲四余零）：奇不五则九，五者三、九者一。
- 二三变（挂一后策数余三）：奇不四则八，四者二、八者二。
- 爻值 = 49 − 三奇。四余数类组合共 4×4×4 = 64 种等可能：
  老阳 36 者十二，少阴 32 者二十八，少阳 28 者二十，老阴 24 者四——
  即十六分之三、七、五、一。

另钉严格模型：若按分二均匀（左手 0..48 共四十九种分法），
一变之奇九者恰十三、五者恰三十六——十三比四十九不等于四分之一，
经典口径是余数类均匀，不是分法均匀；二三变则两口径恰好一致（各居其半）。

纯 core Lean 4.36，零 sorry。独立模块。
-/

/-- 余数归奇：整除者以四计。 -/
def norm4 (r : Nat) : Nat := if r = 0 then 4 else r

/-- 一变之奇（二、三变同式）：左右余数加挂一。 -/
def qi (a b : Nat) : Nat := norm4 a + norm4 b + 1

/-- 一变：揲四余零，奇不五则九。 -/
theorem qi1_bounds :
    (List.range 4).all (fun a => (List.range 4).all (fun b =>
      decide ((a + b) % 4 = 0 → qi a b = 5 ∨ qi a b = 9))) = true := by
  decide

/-- 二三变：揲四余三，奇不四则八。 -/
theorem qi3_bounds :
    (List.range 4).all (fun a => (List.range 4).all (fun b =>
      decide ((a + b) % 4 = 3 → qi a b = 4 ∨ qi a b = 8))) = true := by
  decide

/-- 一变的四种余数类组合。 -/
def valid1 : List (Nat × Nat) :=
  (List.range 4).flatMap (fun a => (List.range 4).filterMap (fun b =>
    if (a + b) % 4 = 0 then some (a, b) else none))

/-- 二三变的四种余数类组合。 -/
def valid3 : List (Nat × Nat) :=
  (List.range 4).flatMap (fun a => (List.range 4).filterMap (fun b =>
    if (a + b) % 4 = 3 then some (a, b) else none))

/-- 一变之奇：五者三、九者一。 -/
theorem qi1_count :
    (valid1.filter (fun p => qi p.1 p.2 == 9)).length = 1 ∧
    (valid1.filter (fun p => qi p.1 p.2 == 5)).length = 3 := by
  decide

/-- 二三变之奇：四者二、八者二。 -/
theorem qi3_count :
    (valid3.filter (fun p => qi p.1 p.2 == 8)).length = 2 ∧
    (valid3.filter (fun p => qi p.1 p.2 == 4)).length = 2 := by
  decide

/-- 三变成爻：四余数类组合的六十四种等可能。 -/
def triples : List ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) :=
  valid1.flatMap (fun p1 => valid3.flatMap (fun p2 => valid3.map (fun p3 => (p1, p2, p3))))

/-- 六十四种组合。 -/
theorem triples_len : triples.length = 64 := by decide

/-- 爻值：四十九减三奇。 -/
def yao3 (t : (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) : Nat :=
  49 - qi t.1.1 t.1.2 - qi t.2.1.1 t.2.1.2 - qi t.2.2.1 t.2.2.2

/-- 老阳十二：十六分之三。 -/
theorem laoyang : (triples.filter (fun t => yao3 t = 36)).length = 12 := by decide

/-- 少阴二十八：十六分之七。 -/
theorem shaoyin : (triples.filter (fun t => yao3 t = 32)).length = 28 := by decide

/-- 少阳二十：十六分之五。 -/
theorem shaoyang : (triples.filter (fun t => yao3 t = 28)).length = 20 := by decide

/-- 老阴四：十六分之一。 -/
theorem laoyin : (triples.filter (fun t => yao3 t = 24)).length = 4 := by decide

/-- 四者尽，共六十四。 -/
theorem yao_total : 12 + 28 + 20 + 4 = 64 := by decide

/-- 阳爻居半，动爻居四分之一。 -/
theorem yang_wen : 12 + 20 = 32 ∧ 12 + 4 = 16 := by decide

/-- 十六分之比：十二即十六分之三，二十八即十六分之七，
    二十即十六分之五，四即十六分之一。 -/
theorem sixteenths :
    12 * 4 = 3 * 16 ∧ 28 * 4 = 7 * 16 ∧ 20 * 4 = 5 * 16 ∧ 4 * 4 = 1 * 16 := by
  decide

/-- 严格模型：分二均匀，左手 0..48 共四十九种分法。
    一变之奇为九者恰十三（两手皆揲尽），五者恰三十六。 -/
theorem exact_qi1 :
    ((List.range 49).filter (fun L => qi (L % 4) ((48 - L) % 4) == 9)).length = 13 ∧
    ((List.range 49).filter (fun L => qi (L % 4) ((48 - L) % 4) == 5)).length = 36 := by
  decide

/-- 严格模型二三变：不论余四十四或四十，奇八者恰居其半——
    严格口径与经典口径在二三变一致，分歧只在一变。 -/
theorem exact_qi23 :
    ((List.range 44).filter (fun L => qi (L % 4) ((43 - L) % 4) == 8)).length = 22 ∧
    ((List.range 40).filter (fun L => qi (L % 4) ((39 - L) % 4) == 8)).length = 20 := by
  decide
