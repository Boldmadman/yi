/-!
# 阳宅阴宅秘旨 · 二十四山阴阳龙与十二支向表

底本《阳宅阴宅秘旨》（大六壬玉藻金英系）阴宅篇与阳宅篇。

钉死命题：
1. 二十四山：壬子癸丑艮寅甲卯乙辰巽巳丙午丁未坤申庚酉辛戌乾亥。
2. 阳龙十二字（乾甲坤乙子癸申辰壬午寅戌）、阴龙十一字（丙巽辛酉丁巳丑卯庚亥未），
   并集 23 山，二十四山减并集恰为「艮」——阴阳龙表独缺一山（疑 91）。
3. 阴宅篇十二支「宜作…向」与阳宅篇十二支「上宜作…向」逐字互异者六支：
   子、丑、巳、未、申、亥（疑 92）。
4. 其中「未」两支只差字序（甲卯乾亥／乾亥甲卯），按集合比只五支互异：
   子、丑、巳、申、亥。
5. 阳宅篇子、丑两支首选向只记二字（「上局申辰」「上宜作巽巳」），余十支三至四字。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 二十四山。 -/
def yyShan24 : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 阳龙十二字。 -/
def yyYangLong : List String :=
  ["乾","甲","坤","乙","子","癸","申","辰","壬","午","寅","戌"]

/-- 阴龙十一字。 -/
def yyYinLong : List String :=
  ["丙","巽","辛","酉","丁","巳","丑","卯","庚","亥","未"]

/-- 阳龙十二、阴龙十一，并集 23 山，独缺「艮」（疑 91）。 -/
theorem yyLong_queGen :
    yyYangLong.length = 12 ∧ yyYinLong.length = 11 ∧
    (yyYangLong ++ yyYinLong).eraseDups.length = 23 ∧
    (yyShan24.filter (fun s => !((yyYangLong ++ yyYinLong).contains s))) = ["艮"] := by decide

/-- 阴阳龙无重字：阳龙与阴龙不相犯。 -/
theorem yyLong_disjoint :
    yyYangLong.all (fun s => !(yyYinLong.contains s)) = true := by decide

/-- 阴宅篇十二支「宜作…向」（首选向，按支序 子丑寅卯辰巳午未申酉戌亥）。 -/
def yyXiangYinZhai : List (String × List String) :=
  [("子", ["乙","辰","坤","申"]), ("丑", ["巽","巳","庚","酉"]), ("寅", ["丙","午","辛","戌"]),
   ("卯", ["乾","亥","丁","未"]), ("辰", ["壬","子","坤","申"]), ("巳", ["庚","酉","癸","丑"]),
   ("午", ["艮","寅","辛","戌"]), ("未", ["甲","卯","乾","亥"]), ("申", ["乙","辰","壬","子"]),
   ("酉", ["巽","巳","癸","丑"]), ("戌", ["艮","寅","丙","午"]), ("亥", ["卯","丁","未"])]

/-- 阳宅篇十二支「上宜作…向」（首选向，按支序）。 -/
def yyXiangYangZhai : List (String × List String) :=
  [("子", ["申","辰"]), ("丑", ["巽","巳"]), ("寅", ["丙","午","辛","戌"]),
   ("卯", ["乾","亥","丁","未"]), ("辰", ["壬","子","坤","申"]), ("巳", ["庚","酉","丑","艮"]),
   ("午", ["艮","寅","辛","戌"]), ("未", ["乾","亥","甲","卯"]), ("申", ["壬","卯","辰","乙"]),
   ("酉", ["巽","巳","癸","丑"]), ("戌", ["艮","寅","丙","午"]), ("亥", ["甲","卯","丁","未"])]

/-- 逐字比较：两篇首选向互异者六支——子、丑、巳、未、申、亥（疑 92）。 -/
theorem yyXiang_cha6 :
    ((yyXiangYinZhai.zip yyXiangYangZhai).filter (fun p => p.1.2 != p.2.2)).map (fun p => p.1.1)
      = ["子","丑","巳","未","申","亥"] := by decide

/-- 同字异序的判定：两串所含字相同。 -/
def yySameSet (xs ys : List String) : Bool :=
  xs.all (fun c => ys.contains c) && ys.all (fun c => xs.contains c)

/-- 按集合比：互异者五支——子、丑、巳、申、亥。 -/
theorem yyXiang_set_cha5 :
    ((yyXiangYinZhai.zip yyXiangYangZhai).filter
        (fun p => !(yySameSet p.1.2 p.2.2))).map (fun p => p.1.1)
      = ["子","丑","巳","申","亥"] := by decide

/-- 唯一「同字异序」的一支是「未」：甲卯乾亥 vs 乾亥甲卯。 -/
theorem yyXiang_wei_perm :
    ((yyXiangYinZhai.zip yyXiangYangZhai).filter
        (fun p => yySameSet p.1.2 p.2.2 && p.1.2 != p.2.2)).map (fun p => p.1.1)
      = ["未"] := by decide

/-- 阴宅篇首选向一律 3–4 字；阳宅篇只子、丑两支为 2 字（「上局申辰」「上宜作巽巳」）。 -/
theorem yyXiang_len :
    yyXiangYinZhai.length = 12 ∧ yyXiangYangZhai.length = 12 ∧
    yyXiangYinZhai.all (fun p => p.2.length ≥ 3) = true ∧
    ((yyXiangYangZhai.filter (fun p => p.2.length = 2)).map (fun (p : String × List String) => p.1))
      = (["子","丑"] : List String) := by decide
