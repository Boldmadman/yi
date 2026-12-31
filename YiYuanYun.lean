/-!
# 易缘真传阳宅风水玄机 · 二元八运、三元九运与九神数（底本 b6_10 易缘《真传阳宅风水玄机》35 页）

钉死命题：
1. 先天八卦阳爻数：乾三、兑二、离二、震一、巽二、坎一、艮一、坤零（先天三爻，阳为一）。
2. 二元八运（先天体运，p9）年数＝九乘阳爻数＋六乘阴爻数＝18＋3×阳爻数：
   一运坤 18、二运巽 24、三运离 24、四运兑 24、六运艮 21、七运坎 21、八运震 21、九运乾 27。
3. 二元八运起讫年连续无隙：1864 起，一运 1864–1882、二运 1883–1905、三运 1906–1929、
   四运 1930–1953、六运 1954–1974、七运 1975–1995、八运 1996–2016、九运 2017–2043；
   上元（一至四）90 年、下元（六至九）90 年，共 180 年；无五运。
4. 三元九运（后天用运，p10）：九运各 20 年，一运坎 1864–1883、二运坤 1884–1903、三运震 1904–1923、
   四运巽 1924–1943、五运中 1944–1963、六运乾 1964–1983、七运兑 1984–2003、八运艮 2004–2023、
   九运离 2024–2043；上元（一至三）、中元（四至六）、下元（七至九）各 60 年，共 180 年。
5. 两表同域：皆起 1864、迄 2043，同 180 年；二元八运按爻数不均分，三元九运均分二十年。
6. 九神数吉凶三分（p11）：吉 1（催丁）、2（催财）、6（官贵）、8（贵人）、9（同八）五数；
   凶 3（绝嗣）、5（疾病）、7（败家）三数；半凶半吉 4 一数——恰分 1 至 9，无遗无重。
7. 二十四山坐向分金表（p27–p29）五十二条：正针五（子山午向、乙山辛向、巳山亥向、酉山卯向、乾山巽向），
   兼向四十七；子、乙、巳、乾四山各列三（二兼一正），酉山列二（一正一兼），余十九山各列二兼。
   〔疑〕二十四山二兼应四十八兼，表实列四十七，酉山缺一兼（兼庚甲一条未见）。
8. 二十四山挨星图（p14–p19，二十四图，每图八宫神数）底本未立起例，自云「元运衰旺用法在面授弟子班中点破」，
   本模不入图数，只立其神数含义与运表。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace YiYuanYun

/-- 先天八卦三爻阳爻数（乾三、兑二、离二、震一、巽二、坎一、艮一、坤零）。 -/
def yyyYao : List (String × Nat) :=
  [("乾",3),("兑",2),("离",2),("震",1),("巽",2),("坎",1),("艮",1),("坤",0)]

/-- 卦之阳爻数。 -/
def yyyYangOf (g : String) : Nat := ((yyyYao.filter (fun t => t.1 == g)).map (·.2)).headD 0

/-- 先天体运年数：九乘阳爻数加六乘阴爻数（三爻之阴数＝3−阳数）。 -/
def yyyYears (g : String) : Nat := 9 * yyyYangOf g + 6 * (3 - yyyYangOf g)

/-- 先天八卦阳爻数合十二；年数式等于 18＋3×阳爻数。 -/
theorem yyy_yao_rule :
    yyyYao.length == 8 ∧ (yyyYao.map (·.1)).eraseDups.length == 8 ∧
    (yyyYao.map (·.2)).sum == 12 ∧
    (yyyYao.all (fun t => yyyYears t.1 == 18 + 3 * t.2)) = true ∧
    (yyyYao.all (fun t => yyyYears t.1 == 9 * t.2 + 6 * (3 - t.2))) = true := by decide

/-- 二元八运（先天体运）：运数、卦、起年、止年、年数（底本 p9 所印）。 -/
def yyyErYuan : List (Nat × String × Nat × Nat × Nat) :=
  [(1,"坤",1864,1882,18),(2,"巽",1883,1905,24),(3,"离",1906,1929,24),(4,"兑",1930,1953,24),
   (6,"艮",1954,1974,21),(7,"坎",1975,1995,21),(8,"震",1996,2016,21),(9,"乾",2017,2043,27)]

/-- 二元八运八运所系之卦互异、无五运；年数皆合先天爻数式，总 180 年。 -/
theorem yyy_eryuan_table :
    yyyErYuan.length == 8 ∧
    (yyyErYuan.map (fun t => t.2.1)).eraseDups.length == 8 ∧
    !((yyyErYuan.map (fun t => t.1)).contains 5) ∧
    (yyyErYuan.all (fun t => t.2.2.2.2 == yyyYears t.2.1)) = true ∧
    (yyyErYuan.map (fun t => t.2.2.2.2)).sum == 180 := by decide

/-- 二元八运起讫年连续：起 1864、迄 2043，每运止年之下一年即次运起年。 -/
theorem yyy_eryuan_contig :
    (yyyErYuan.getD 0 (0,"",0,0,0)).2.2.1 == 1864 ∧
    (yyyErYuan.getD 7 (0,"",0,0,0)).2.2.2.1 == 2043 ∧
    ((List.range 7).all (fun k =>
      (yyyErYuan.getD k (0,"",0,0,0)).2.2.2.1 + 1 == (yyyErYuan.getD (k + 1) (0,"",0,0,0)).2.2.1)) = true ∧
    (yyyErYuan.map (fun t => t.2.2.2.2)).sum == 180 := by decide

/-- 〔疑〕二元八运起讫与年数之差：一运起讫含十九年而印「十八年」、二运含二十三年而印「二十四年」，
    余六运皆合；八运年数总和与年域仍合 180，当是一运／二运分界处起讫年有一年之差。 -/
theorem yyy_eryuan_offbyone :
    (yyyErYuan.filter (fun t => t.2.2.2.2 != t.2.2.2.1 - t.2.2.1 + 1)).map (fun t => t.1) == [1,2] ∧
    (yyyErYuan.filter (fun t => t.2.2.2.2 == t.2.2.2.1 - t.2.2.1 + 1)).length == 6 ∧
    (yyyErYuan.getD 0 (0,"",0,0,0)).2.2.2.1 - (yyyErYuan.getD 0 (0,"",0,0,0)).2.2.1 + 1 == 19 ∧
    (yyyErYuan.getD 1 (0,"",0,0,0)).2.2.2.1 - (yyyErYuan.getD 1 (0,"",0,0,0)).2.2.1 + 1 == 23 := by decide

/-- 二元八运上下二元：一至四运 90 年、六至九运 90 年，两元合 180 年。 -/
theorem yyy_eryuan_two_yuan :
    (yyyErYuan.filter (fun t => t.1 ≤ 4)).map (fun t => t.2.2.2.2) == [18,24,24,24] ∧
    (yyyErYuan.filter (fun t => t.1 ≥ 6)).map (fun t => t.2.2.2.2) == [21,21,21,27] ∧
    18 + 24 + 24 + 24 == 90 ∧ 21 + 21 + 21 + 27 == 90 ∧ 90 + 90 == 180 := by decide

/-- 三元九运（后天用运）：运数、卦、起年、止年（底本 p10 所印，各二十年）。 -/
def yyySanYuan : List (Nat × String × Nat × Nat) :=
  [(1,"坎",1864,1883),(2,"坤",1884,1903),(3,"震",1904,1923),
   (4,"巽",1924,1943),(5,"中",1944,1963),(6,"乾",1964,1983),
   (7,"兑",1984,2003),(8,"艮",2004,2023),(9,"离",2024,2043)]

/-- 三元九运九运各二十年，起讫连续，起 1864、迄 2043；九运卦名互异。 -/
theorem yyy_sanyuan_table :
    yyySanYuan.length == 9 ∧
    (yyySanYuan.map (fun t => t.2.1)).eraseDups.length == 9 ∧
    (yyySanYuan.all (fun t => t.2.2.2 - t.2.2.1 + 1 == 20)) = true ∧
    ((List.range 8).all (fun k =>
      (yyySanYuan.getD k (0,"",0,0)).2.2.2 + 1 == (yyySanYuan.getD (k + 1) (0,"",0,0)).2.2.1)) = true ∧
    (yyySanYuan.getD 0 (0,"",0,0)).2.2.1 == 1864 ∧
    (yyySanYuan.getD 8 (0,"",0,0)).2.2.2 == 2043 := by decide

/-- 三元九运上中下三元各三运六十年（一至三、四至六、七至九）。 -/
theorem yyy_sanyuan_three_yuan :
    (yyySanYuan.filter (fun t => t.1 ≤ 3)).length == 3 ∧
    (yyySanYuan.filter (fun t => t.1 ≥ 4 && t.1 ≤ 6)).length == 3 ∧
    (yyySanYuan.filter (fun t => t.1 ≥ 7)).length == 3 ∧
    3 * 20 == 60 ∧ 60 * 3 == 180 := by decide

/-- 两表同域：皆起 1864、迄 2043，同 180 年；二元不均分（18／21／24／27），三元均分二十年。 -/
theorem yyy_two_tables_same_span :
    (yyyErYuan.getD 0 (0,"",0,0,0)).2.2.1 == (yyySanYuan.getD 0 (0,"",0,0)).2.2.1 ∧
    (yyyErYuan.getD 7 (0,"",0,0,0)).2.2.2.1 == (yyySanYuan.getD 8 (0,"",0,0)).2.2.2 ∧
    (yyyErYuan.map (fun t => t.2.2.2.2)).sum == (yyySanYuan.map (fun t => t.2.2.2 - t.2.2.1 + 1)).sum ∧
    (yyyErYuan.map (fun t => t.2.2.2.2)).eraseDups == [18,24,21,27] ∧
    (yyySanYuan.map (fun t => t.2.2.2 - t.2.2.1 + 1)).eraseDups == [20] := by decide

/-- 九神数吉凶（p11）：吉 1、2、6、8、9；凶 3、5、7；半凶半吉 4。 -/
def yyyJiShu : List Nat := [1,2,6,8,9]
def yyyXiongShu : List Nat := [3,5,7]
def yyyBanShu : List Nat := [4]

/-- 九神数三分恰尽 1 至 9，无遗无重（五吉、三凶、一半）。 -/
theorem yyy_shenshu :
    (yyyJiShu ++ yyyXiongShu ++ yyyBanShu).length == 9 ∧
    ((yyyJiShu ++ yyyXiongShu ++ yyyBanShu).eraseDups.length == 9) ∧
    ((List.range 9).all (fun k => (yyyJiShu ++ yyyXiongShu ++ yyyBanShu).contains (k + 1))) = true ∧
    yyyJiShu.length == 5 ∧ yyyXiongShu.length == 3 ∧ yyyBanShu.length == 1 := by decide

/-- 神数「九同八」：九数与八数同列吉类。 -/
theorem yyy_jiuming_ba :
    yyyJiShu.contains 8 ∧ yyyJiShu.contains 9 ∧ !(yyyXiongShu.contains 9) := by decide

/-- 二十四山坐向分金表（p27–p29）：山、条数、是否列正针。 -/
def yyyFenJinShan : List (String × Nat × Bool) :=
  [("壬",2,false),("子",3,true),("癸",2,false),("丑",2,false),("艮",2,false),("寅",2,false),
   ("甲",2,false),("卯",2,false),("乙",3,true),("辰",2,false),("巽",2,false),("巳",3,true),
   ("丙",2,false),("午",2,false),("丁",2,false),("未",2,false),("申",2,false),("坤",2,false),
   ("庚",2,false),("酉",2,true),("辛",2,false),("戌",2,false),("乾",3,true),("亥",2,false)]

/-- 分金表五十二条：二十四山各二兼应四十八兼，表实列四十七兼、五正针（子、乙、巳、酉、乾）。 -/
theorem yyy_fenjin52 :
    yyyFenJinShan.length == 24 ∧
    (yyyFenJinShan.map (fun t => t.2.1)).sum == 52 ∧
    (yyyFenJinShan.filter (fun t => t.2.2)).length == 5 ∧
    (yyyFenJinShan.map (fun t => t.2.1 - (if t.2.2 then 1 else 0))).sum == 47 ∧
    (yyyFenJinShan.filter (fun t => t.2.2)).map (fun t => t.1) == ["子","乙","巳","酉","乾"] ∧
    (yyyFenJinShan.filter (fun t => t.2.1 == 3)).map (fun t => t.1) == ["子","乙","巳","乾"] := by decide

/-- 〔疑〕酉山列二条（一正一兼），较其余列正针之四山少一兼：四十八兼实缺其一。 -/
theorem yyy_fenjin_que :
    ((yyyFenJinShan.filter (fun t => t.2.1 == 2 && t.2.2)).map (fun t => t.1)) == ["酉"] ∧
    ((yyyFenJinShan.filter (fun t => t.2.1 == 2 && !t.2.2)).length == 19) ∧
    19 * 2 + 4 * 2 + 1 + 5 == 52 ∧ 48 - 47 == 1 := by decide

end YiYuanYun
