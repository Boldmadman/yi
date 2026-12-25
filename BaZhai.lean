/-!
# 八宅 · 八星即卦位异或（三爻变的八种掩码）

底本《完整阳宅讲义笔记版》（八宅八星、爻变口诀、大游年歌诀、命卦）与《阳宅犯煞的化解方法归纳》（八宅文昌位表）。

钉死命题：
1. 八宅八星＝三爻变的八种掩码：不变伏位、下变祸害、中变绝命、中下变天医、
   上变生气、上下变六煞、上中变五鬼、全变延年——八星与八掩码一一对应（双射）。
2. 大游年歌诀八句（乾六天五祸绝延生 … 兑生祸延绝六五天）逐门逐位与「门卦 XOR 位卦」表全同：
   歌诀不是另立一套，是这张异或表的韵文口诀。
3. 八星吉凶四分：生气、天医、延年、伏位为吉；绝命、五鬼、六煞、祸害为凶。
4. 八星五行：木二（生气、伏位）、土二（天医、祸害）、金二（延年、绝命）、火一（五鬼）、水一（六煞）。
5. 东四卦（坎离震巽）与西四卦（乾坤艮兑）恰分八卦。
6. 八宅文昌位表 8 行 9 答案：巽宅作「中宫、东南方」两答案，余七宅各一答（疑 96）。
7. 五黄无卦：男寄坤、女寄艮。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 后天八卦位次与三爻位值（bit0 初爻、bit1 中爻、bit2 上爻；阳为 1）。 -/
def bzGua : List (String × Nat) :=
  [("坎", 2), ("艮", 4), ("震", 1), ("巽", 6), ("离", 5), ("坤", 0), ("兑", 3), ("乾", 7)]

/-- 后天位次（用于歌诀顺布）。 -/
def bzOrder : List String := ["坎","艮","震","巽","离","坤","兑","乾"]

/-- 掩码→星名。 -/
def bzMaskStar : List (Nat × String) :=
  [(0,"伏位"),(1,"祸害"),(2,"绝命"),(3,"天医"),(4,"生气"),(5,"六煞"),(6,"五鬼"),(7,"延年")]

/-- 卦位值。 -/
def bzVal (g : String) : Nat := ((bzGua.filter (fun p => p.1 == g)).map (·.2)).head!

/-- 星名。 -/
def bzStarName (m : Nat) : String := ((bzMaskStar.filter (fun p => p.1 == m)).map (·.2)).head!

/-- 门卦与位卦定星：门卦位值 XOR 位卦位值。 -/
def bzStar (door pos : String) : String := bzStarName (bzVal door ^^^ bzVal pos)

/-- 八星与八掩码一一对应（双射）。 -/
theorem bzStar_eight :
    bzMaskStar.length = 8 ∧ (bzMaskStar.map (·.2)).eraseDups.length = 8 := by decide

/-- 爻变口诀逐条对上：上变生气、中下变天医、全变延年、不变伏位、中变绝命、上中变五鬼、上下变六煞、下变祸害。 -/
theorem bzYaoBian :
    bzStarName 4 = "生气" ∧ bzStarName 3 = "天医" ∧ bzStarName 7 = "延年" ∧
    bzStarName 0 = "伏位" ∧ bzStarName 2 = "绝命" ∧ bzStarName 6 = "五鬼" ∧
    bzStarName 5 = "六煞" ∧ bzStarName 1 = "祸害" := by decide

/-- 大游年歌诀（七字一句，自门卦后一位起顺布后天位次）。 -/
def bzGe : List (String × List String) :=
  [("乾", ["六煞","天医","五鬼","祸害","绝命","延年","生气"]),
   ("坎", ["五鬼","天医","生气","延年","绝命","祸害","六煞"]),
   ("艮", ["六煞","绝命","祸害","生气","延年","天医","五鬼"]),
   ("震", ["延年","生气","祸害","绝命","五鬼","天医","六煞"]),
   ("巽", ["天医","五鬼","六煞","祸害","生气","绝命","延年"]),
   ("离", ["六煞","五鬼","绝命","延年","祸害","生气","天医"]),
   ("坤", ["天医","延年","绝命","生气","祸害","五鬼","六煞"]),
   ("兑", ["生气","祸害","延年","绝命","六煞","五鬼","天医"])]

/-- 门卦后一位的位卦（后天次序循环）。 -/
def bzNext (door : String) (k : Nat) : String :=
  let i := (bzOrder.findIdx? (· == door)).getD 0
  bzOrder[(i + 1 + k) % 8]!

/-- 大游年歌诀逐门逐位＝异或表。 -/
theorem bzGe_eq_xor :
    bzGe.all (fun row =>
      (List.range 7).all (fun k => bzStar row.1 (bzNext row.1 k) == row.2[k]!)) = true := by decide

/-- 八星吉凶四分。 -/
def bzJiXing : List String := ["生气","天医","延年","伏位"]
def bzXiongXing : List String := ["绝命","五鬼","六煞","祸害"]

theorem bzJiXiong :
    bzJiXing.length = 4 ∧ bzXiongXing.length = 4 ∧
    (bzJiXing ++ bzXiongXing).eraseDups.length = 8 ∧
    (bzJiXing ++ bzXiongXing).all (fun s => (bzMaskStar.map (·.2)).contains s) = true := by decide

/-- 八星五行。 -/
def bzWuXing : List (String × String) :=
  [("生气","木"),("天医","土"),("延年","金"),("伏位","木"),
   ("绝命","金"),("五鬼","火"),("六煞","水"),("祸害","土")]

/-- 八星五行分布：木二、土二、金二、火一、水一。 -/
theorem bzWuXing_fen :
    (bzWuXing.filter (fun p => p.2 == "木")).length = 2 ∧
    (bzWuXing.filter (fun p => p.2 == "土")).length = 2 ∧
    (bzWuXing.filter (fun p => p.2 == "金")).length = 2 ∧
    (bzWuXing.filter (fun p => p.2 == "火")).length = 1 ∧
    (bzWuXing.filter (fun p => p.2 == "水")).length = 1 := by decide

/-- 东四卦与西四卦。 -/
def bzDongSi : List String := ["坎","离","震","巽"]
def bzXiSi : List String := ["乾","坤","艮","兑"]

/-- 东西四卦恰分八卦。 -/
theorem bzDongXiSi :
    (bzDongSi ++ bzXiSi).length = 8 ∧ (bzDongSi ++ bzXiSi).eraseDups.length = 8 ∧
    (bzDongSi ++ bzXiSi).all (fun g => (bzGua.map (·.1)).contains g) = true := by decide

/-- 八宅文昌位表（04 第 259–263 行）：座向→文昌位。 -/
def bzWenChang : List (String × List String) :=
  [("座北朝南", ["东北方"]), ("座南朝北", ["正南方"]), ("座东朝西", ["西北方"]),
   ("座西朝东", ["西南方"]), ("座东南朝西北", ["中宫","东南方"]),
   ("座西北朝东南", ["正东方"]), ("座东北朝西南", ["正北方"]), ("座西南朝东北", ["正西方"])]

/-- 八宅文昌位 8 行 9 答案；巽宅（座东南朝西北）两答案（疑 96）。 -/
theorem bzWenChang_9 :
    bzWenChang.length = 8 ∧
    (bzWenChang.map (·.2)).flatten.length = 9 ∧
    (bzWenChang.filter (fun r => r.1 == "座东南朝西北")).map (·.2) = [["中宫","东南方"]] := by decide

/-- 五黄无卦：男寄坤、女寄艮。 -/
def bzWuHuangJi : List (String × String) := [("男","坤"),("女","艮")]

theorem bzWuHuang_ji :
    bzWuHuangJi.length = 2 ∧
    bzWuHuangJi.all (fun p => (bzGua.map (·.1)).contains p.2) = true := by decide
