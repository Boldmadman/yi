/-
  TaiYiPalace.lean · 太乙九宫：差一位映射、不游中五、阴阳二宫
  底本：《太乙金镜式经》卷二【推九宫之法】【推太乙所在法】
  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  卷二显式表：一宫在乾、二宫在离、三宫在艮、四宫在震、六宫在兑、七宫在坤、
  八宫在坎、九宫在巽（四库本讹作「冀」；九宫主扬州属东南分野，巽正主东南，
  且唯此读法使阳宫「八三四九」恰为北东半、阴宫「二七六一」恰为南西半）。
  「九宫皆差一位」的精确含义：太乙宫号 k 位于洛书行序
  C = (1,8,3,4,9,2,7,6) 中 k 的前一位；中五不动。
-/

/-- 洛书行序（顺时针地理轮转）：坎1→艮8→震3→巽4→离9→坤2→兑7→乾6。中五居中不动。 -/
def luoCycle : List Nat := [1, 8, 3, 4, 9, 2, 7, 6]

/-- 太乙宫号 → 洛书宫位：沿洛书行序后退一步（「九宫皆差一位」），中五不动。 -/
def taiyiToLuo : Nat → Nat
  | 1 => 6 | 2 => 9 | 3 => 8 | 4 => 3 | 6 => 7 | 7 => 2 | 8 => 1 | 9 => 4 | k => k

/-- 前进一步（差一位映射的逆）。 -/
def luoNext : Nat → Nat
  | 6 => 1 | 9 => 2 | 8 => 3 | 3 => 4 | 7 => 6 | 2 => 7 | 1 => 8 | 4 => 9 | k => k

/-- 八宫（不含中五）。 -/
def palaces : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

-- 卷二显式表逐条核对
example : taiyiToLuo 1 = 6 := rfl   -- 一宫在乾
example : taiyiToLuo 2 = 9 := rfl   -- 二宫在离
example : taiyiToLuo 3 = 8 := rfl   -- 三宫在艮
example : taiyiToLuo 4 = 3 := rfl   -- 四宫在震
example : taiyiToLuo 6 = 7 := rfl   -- 六宫在兑
example : taiyiToLuo 7 = 2 := rfl   -- 七宫在坤
example : taiyiToLuo 8 = 1 := rfl   -- 八宫在坎
example : taiyiToLuo 9 = 4 := rfl   -- 九宫在巽（四库本讹作「冀」）

/-- 中五为洞：太乙之中五即洛书之中五，不动。 -/
example : taiyiToLuo 5 = 5 := rfl

/-- 差一位是八宫上的双射：先退后进回到原位。 -/
theorem taiyiToLuo_luoNext_id :
    palaces.all (fun k => taiyiToLuo (luoNext k) == k) = true := by
  decide

/-- 先进后退亦然。 -/
theorem luoNext_taiyiToLuo_id :
    palaces.all (fun k => luoNext (taiyiToLuo k) == k) = true := by
  decide

/-- 卷二：「八、三、四、九为阳，二、七、六、一为阴。」 -/
def isYangTaiyi (k : Nat) : Bool := k == 8 || k == 3 || k == 4 || k == 9

/-- 洛书侧的北东半：坎1、艮8、震3、巽4。 -/
def luoYang : List Nat := [1, 8, 4, 3]

/-- 洛书侧的南西半：离9、坤2、兑7、乾6。 -/
def luoYin : List Nat := [9, 2, 7, 6]

/-- 阳宫经差一位映射恰落在洛书北东半（坎北、艮东北、震东、巽东南），
    阴宫恰落在南西半（离南、坤西南、兑西、乾西北）——
    「九宫在巽」的读法由此内部证成：唯巽读使阴阳二分与方位半区重合。 -/
theorem yang_is_north_east :
    palaces.all (fun k => isYangTaiyi k == luoYang.contains (taiyiToLuo k)) = true := by
  decide

theorem yin_is_south_west :
    palaces.all (fun k => !(isYangTaiyi k) == luoYin.contains (taiyiToLuo k)) = true := by
  decide

/-- 纯阳一宫在乾（戌亥之地），纯阴九宫在巽（辰巳之地）——卷二「戌亥在一宫之地」「辰巳在九宫之地」。 -/
example : taiyiToLuo 1 = 6 ∧ taiyiToLuo 9 = 4 := ⟨rfl, rfl⟩

/-- 绝气之地：二宫离＝午、八宫坎＝子，「二午八子，冬夏之至位」。 -/
example : taiyiToLuo 2 = 9 ∧ taiyiToLuo 8 = 1 := ⟨rfl, rfl⟩

/-!
### 太乙行宫：顺行八宫，不游中五，三年一宫
  卷一【积太乙所在法】：小周法二十四，以三约之为宫数，命起一宫顺行八宫不游中五。
-/

/-- 太乙顺行八宫的宫序。 -/
def walk8 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

/-- 第 i 步所在宫（周期 8）。 -/
def palaceOf (i : Nat) : Nat := walk8.getD (i % 8) 0

/-- 不游中五：行宫序列永不经过宫五。 -/
theorem walk8_no_five : walk8.all (fun p => !(p == 5)) = true := by
  decide

/-- 行宫周期为八。 -/
theorem palaceOf_period (i : Nat) : palaceOf (i + 8) = palaceOf i := by
  unfold palaceOf
  rw [show (i + 8) % 8 = i % 8 by omega]

/-- 三年一宫：入宫第 y 年所在宫（y 以小周 24 为周期）。 -/
def yearPalace (y : Nat) : Nat := palaceOf (y % 24 / 3)

theorem yearPalace_period (y : Nat) : yearPalace (y + 24) = yearPalace y := by
  unfold yearPalace palaceOf
  rw [show (y + 24) % 24 = y % 24 by omega]

/-- 二十四年小周之内，每宫恰居三年，且宫五不与。 -/
theorem yearPalace_three_each :
    (List.range 24).all (fun y => yearPalace y == walk8.getD (y / 3) 0 &&
      !(yearPalace y == 5)) = true := by
  decide
