/-!
# 河洛二十四山分金表（底本 张成达《河洛阴阳宅堪舆班教材》第四章第一节、第七章）

钉死命题：
1. 二十四山次序（壬子癸丑艮寅甲卯乙辰巽巳丙午丁未坤申庚酉辛戌乾亥），
   正针＝指针偏二度之内，兼线＝偏三度，空亡线＝两山分界线或偏二度之内。
2. 可兼之诀十对（戌乾、壬子、子癸、丑艮、寅甲、乙辰、巳丙、丁未、坤申、庚酉）
   与不可兼之诀十四对，恰为二十四山相邻二十四对的划分（10＋14＝24）。
3. 二十四山分金表 52 条：正针 5 条（子、乙、巳、酉、乾），
   子乙巳乾四山各 3 条，余二十山各 2 条（4×3＋20×2＝52）。
4. 镜像律：兼线「坐山兼甲、向兼乙」须乙＝甲＋12（mod 24），52 条中仅第 35 条
   「未山丑向兼坤癸」违律（坤之对为艮，当为「兼坤艮」）。
5. 自兼律：兼字须为坐山邻山，仅第 29 条「丙山壬向兼丙壬」以本山自兼，违律
   （按镜像律及可兼诀当为「兼午子」）。
6. 吉凶律：分金断辞之吉凶，恰由「向侧兼线」是否属可兼十对决定——
   可兼则吉、不可兼则凶；52 条中 51 条相合，唯第 35 条（误字）不合，
   改「坤癸」为「坤艮」后仅余第 29 条（自兼）不合，再改「丙壬」为「午子」则全表皆合。
7. 正针五条断辞皆吉（子山午向、乙山辛向、巳山亥向、酉山卯向、乾山巽向）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace HeLuoFenJin

/-- 二十四山次序。 -/
def hlShan : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 山名取序（找不到给 99）。 -/
def hlIdx (s : String) : Nat :=
  let r := (List.range 24).find? (fun i => hlShan.getD i "" == s)
  r.getD 99

/-- 可兼之诀十对（无序相邻对）。 -/
def hlKeJian : List (Nat × Nat) :=
  [(21,22),(0,1),(1,2),(3,4),(5,6),(8,9),(11,12),(14,15),(16,17),(18,19)]

/-- 不可兼之诀十四对。 -/
def hlBuKeJian : List (Nat × Nat) :=
  [(20,21),(22,23),(23,0),(2,3),(4,5),(6,7),(7,8),(9,10),(10,11),
   (12,13),(13,14),(15,16),(17,18),(19,20)]

/-- 二十四山相邻二十四对（首尾相接）。 -/
def hlAdjacent : List (Nat × Nat) := (List.range 24).map (fun i => (i, (i + 1) % 24))

/-- 一对是否与给定对集合同（不计先后）。 -/
def hlInPairs (pairs : List (Nat × Nat)) (p : Nat × Nat) : Bool :=
  pairs.any (fun q => (q.1 == p.1 && q.2 == p.2) || (q.1 == p.2 && q.2 == p.1))

/-- 分金表条目：坐山序、坐侧兼字序（99 表正针）、向侧兼字序、断辞吉凶。 -/
structure HLFenJin where
  zuo : Nat
  jian : Nat
  xiang : Nat
  ji : Bool
  deriving DecidableEq, Repr

/-- 正针条目构造。 -/
def hlZZ (z : Nat) (j : Bool) : HLFenJin := ⟨z, 99, 99, j⟩

/-- 二十四山分金表 52 条（书第四章第一节「河洛二十四山坐向分金表」）。 -/
def hlTable : List HLFenJin :=
  [ ⟨0,23,11,true⟩,  ⟨0,1,13,false⟩,  hlZZ 1 true,    ⟨1,2,14,false⟩, ⟨1,0,12,false⟩,
    ⟨2,3,15,true⟩,   ⟨2,1,13,false⟩,  ⟨3,2,14,true⟩,  ⟨3,4,16,false⟩, ⟨4,3,15,false⟩,
    ⟨4,5,17,true⟩,   ⟨5,4,16,true⟩,   ⟨5,6,18,false⟩, ⟨6,5,17,false⟩, ⟨6,7,19,true⟩,
    ⟨7,6,18,true⟩,   ⟨7,8,20,false⟩,  hlZZ 8 true,    ⟨8,7,19,false⟩, ⟨8,9,21,false⟩,
    ⟨9,8,20,false⟩,  ⟨9,10,22,true⟩,  ⟨10,9,21,true⟩, ⟨10,11,23,false⟩, hlZZ 11 true,
    ⟨11,10,22,false⟩,⟨11,12,0,false⟩, ⟨12,11,23,false⟩,⟨12,12,0,true⟩, ⟨13,12,0,true⟩,
    ⟨13,14,2,true⟩,  ⟨14,13,1,true⟩,  ⟨14,15,3,false⟩,⟨15,14,2,false⟩, ⟨15,16,2,true⟩,
    ⟨17,16,4,false⟩, ⟨17,18,6,true⟩,  ⟨16,15,3,true⟩, ⟨16,17,5,false⟩, ⟨18,17,5,true⟩,
    ⟨18,19,7,false⟩, hlZZ 19 true,    ⟨19,20,8,false⟩,⟨20,21,9,true⟩,  ⟨20,19,7,false⟩,
    ⟨21,20,8,true⟩,  ⟨21,22,10,false⟩,hlZZ 22 true,   ⟨22,21,9,false⟩, ⟨22,23,11,false⟩,
    ⟨23,22,10,false⟩,⟨23,0,12,true⟩ ]

/-- 该条是否正针。 -/
def hlIsZZ (e : HLFenJin) : Bool := e.jian == 99

/-- 向位序：坐山 ＋ 12。 -/
def hlXiangPos (e : HLFenJin) : Nat := (e.zuo + 12) % 24

/-- 镜像律：向侧兼字 ＝ 坐侧兼字 ＋ 12。 -/
def hlMirror (e : HLFenJin) : Bool := e.xiang == (e.jian + 12) % 24

/-- 邻山律：坐侧兼字须为坐山前一山或后一山。 -/
def hlNeighbor (e : HLFenJin) : Bool :=
  e.jian == (e.zuo + 23) % 24 || e.jian == (e.zuo + 1) % 24

/-- 吉凶律预测：向侧兼线属可兼十对则吉，否则凶。 -/
def hlPredJi (e : HLFenJin) : Bool := hlInPairs hlKeJian (hlXiangPos e, e.xiang)

/-- 取表第 i 条（0 起）。 -/
def hlAt (i : Nat) : HLFenJin := hlTable.getD i ⟨0,0,0,false⟩

/-! ## 定理 -/

/-- 二十四山名序互查：壬＝0、子＝1、巽＝10、亥＝23。 -/
theorem hl_idx :
    hlIdx "壬" = 0 ∧ hlIdx "子" = 1 ∧ hlIdx "巽" = 10 ∧ hlIdx "亥" = 23 := by decide

/-- 可兼十对、不可兼十四对，合计二十四对。 -/
theorem hl_kejian_count :
    hlKeJian.length = 10 ∧ hlBuKeJian.length = 14 ∧
    hlKeJian.length + hlBuKeJian.length = 24 := by decide

/-- 可兼十对＋不可兼十四对恰为二十四山相邻二十四对的划分（每对恰属其一）。 -/
theorem hl_pair_partition :
    hlAdjacent.all (fun p =>
      (hlInPairs hlKeJian p && !hlInPairs hlBuKeJian p) ||
      (!hlInPairs hlKeJian p && hlInPairs hlBuKeJian p)) = true := by decide

/-- 可兼十对与不可兼十四对互不相交。 -/
theorem hl_pair_disjoint :
    hlKeJian.all (fun p => !hlInPairs hlBuKeJian p) = true := by decide

/-- 分金表 52 条。 -/
theorem hl_table_len : hlTable.length = 52 := by decide

/-- 正针五条：子、乙、巳、酉、乾。 -/
theorem hl_zhengzhen :
    (hlTable.filter hlIsZZ).map (fun e => e.zuo) = [1, 8, 11, 19, 22] := by decide

/-- 正针五条断辞皆吉。 -/
theorem hl_zhengzhen_ji :
    (hlTable.filter hlIsZZ).all (fun e => e.ji) = true := by decide

/-- 各山条数：子乙巳乾四山各 3 条，余二十山各 2 条（4×3＋20×2＝52）。 -/
theorem hl_per_shan :
    (List.range 24).map (fun i => (hlTable.filter (fun e => e.zuo == i)).length) =
    [2,3,2,2,2,2,2,2,3,2,2,3,2,2,2,2,2,2,2,2,2,2,3,2] := by decide

/-- 兼线条数 47（52−5）。 -/
theorem hl_jian_count : (hlTable.filter (fun e => !hlIsZZ e)).length = 47 := by decide

/-- 断辞吉凶统计：吉 25 条、凶 27 条。 -/
theorem hl_ji_count :
    (hlTable.filter (fun e => e.ji)).length = 25 ∧
    (hlTable.filter (fun e => !e.ji)).length = 27 := by decide

/-- 镜像律：52 条中唯第 35 条（索引 34）违律。 -/
theorem hl_mirror :
    (List.range 52).filter (fun i => hlIsZZ (hlAt i) || hlMirror (hlAt i)) =
      (List.range 52).filter (fun i => i != 34) := by decide

/-- 邻山律：52 条中唯第 29 条（索引 28）以本山自兼。 -/
theorem hl_neighbor :
    (List.range 52).filter (fun i => hlIsZZ (hlAt i) || hlNeighbor (hlAt i)) =
      (List.range 52).filter (fun i => i != 28) := by decide

/-- 吉凶律：可兼则吉、不可兼则凶，52 条中唯第 29、35 两条不合。 -/
theorem hl_jixiong :
    (List.range 52).filter (fun i => hlIsZZ (hlAt i) || ((hlAt i).ji == hlPredJi (hlAt i))) =
      (List.range 52).filter (fun i => i != 28 && i != 34) := by decide

/-- 第 35 条原文：未山丑向兼坤癸，断辞吉，而按镜像律当为坤艮（丑之邻为癸、艮）。 -/
theorem hl_no35 :
    hlAt 34 = ⟨15, 16, 2, true⟩ ∧ hlMirror (hlAt 34) = false ∧
    hlInPairs hlKeJian (3, 2) = false ∧ hlInPairs hlKeJian (3, 4) = true := by decide

/-- 第 29 条原文：丙山壬向兼丙壬，断辞吉，而以本山自兼（丙之邻为巳、午）。 -/
theorem hl_no29 :
    hlAt 28 = ⟨12, 12, 0, true⟩ ∧ hlNeighbor (hlAt 28) = false ∧
    hlInPairs hlKeJian (0, 12) = false ∧ hlInPairs hlKeJian (0, 1) = true := by decide

/-- 校改后全表皆合：第 29 条改「兼午子」、第 35 条改「兼坤艮」，镜像、邻山、吉凶三律齐。 -/
theorem hl_corrected :
    let fixed : List HLFenJin :=
      (hlTable.set 28 ⟨12, 13, 1, true⟩).set 34 ⟨15, 16, 4, true⟩
    fixed.length = 52 ∧
    fixed.all (fun e => hlIsZZ e || (hlMirror e && hlNeighbor e && (e.ji == hlPredJi e))) = true := by
  decide

/-- 可兼十对逐对核验：每对皆有至少一条断辞为吉的兼线（向侧落此对）。 -/
theorem hl_kejian_witness :
    hlKeJian.all (fun p =>
      hlTable.any (fun e => !hlIsZZ e && hlInPairs [p] (hlXiangPos e, e.xiang) && e.ji)) = true := by
  decide

/-- 不可兼十四对逐对核验：每对皆有至少一条断辞为凶的兼线。 -/
theorem hl_bukejian_witness :
    hlBuKeJian.all (fun p =>
      hlTable.any (fun e => !hlIsZZ e && hlInPairs [p] (hlXiangPos e, e.xiang) && !e.ji)) = true := by
  decide

end HeLuoFenJin
