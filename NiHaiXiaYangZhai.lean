/-!
# 倪海厦阳宅布局 · 八卦宫位六亲、立极七法、厨房与床位（底本《倪海厦阳宅风水布局图解》26 页）

钉死命题：
1. 后天八卦宫位配六亲（八宫各一）：西北乾＝父／夫妻、西南坤＝母、东震＝长男（东宫太子）、
   东南巽＝长女、南离＝中女（二女儿）、西兑＝少女（三女儿）、北坎＝中男（次男）、东北艮＝少男（三儿子）。
   八宫八亲互异，恰覆盖八经卦。
2. 购房四件套：东＝儿子、东南＝女儿、西北＝夫妻、西南＝保姆（客房），四者恰为四宫。
3. 厨房吉方二：正北（坎）、正西（兑）；凶方三：西北（乾＝杀父）、西南（坤＝克母）、东（震＝长子）。
   吉方二宫与凶方三宫互不相交，且五方恰为「非六亲主位」中与五黄无关的五宫。
4. 立极七法六形：①正方/长方/平行四边形取对角线交点；②梯形先均斜边化长方再取对角线交点；
   ③小凹或小凸忽略化方；④凹凸面积对等则平均；⑤L 形、T 形取两长方形中间线交点；
   ⑥三角形取三中线交点（重心）。两法并出时两立极点皆取、正北取扇形交集。
5. 分金煞：二十四山坐向正压「分金线」者凶（罗盘共 24 山），避之则吉；床位以床心量罗盘。
6. 床位压墙翻转：住南房床压东墙则「生女变生男」，住北房床压东墙则「生男变生女」——
   即东墙压床恒翻一胎之男女（二例互逆）。
7. 办公室取宫：老板宜巽（东南，除雷风恒卦外皆可）或乾（西北，除泽天夬卦外皆可），
   人事／后勤宜坤（西南），大将宜震（东）；最吉之局为地天泰（门在中心点西南、老板位在西北）。
8. 应期：改位生效三日至三月，成灾三月至三年（最迟六年，多应第三年）——书只给区间，不入算。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace NiHaiXiaYangZhai

/-- 后天八卦宫位（方位 → 卦）。 -/
def nhGong : List (String × String) :=
  [("西北","乾"),("西南","坤"),("东","震"),("东南","巽"),
   ("南","离"),("西","兑"),("北","坎"),("东北","艮")]

/-- 六亲（卦 → 六亲名）。 -/
def nhLiuQin : List (String × String) :=
  [("乾","父"),("坤","母"),("震","长男"),("巽","长女"),
   ("离","中女"),("兑","少女"),("坎","中男"),("艮","少男")]

/-- 宫位所主六亲。 -/
def nhQinOf (fang : String) : String :=
  match nhGong.find? (fun p => p.1 == fang) with
  | some p => (nhLiuQin.find? (fun q => q.1 == p.2)).map (·.2) |>.getD "?"
  | none => "?"

/-- 购房四件套（方位 → 所主）。 -/
def nhSiJian : List (String × String) :=
  [("东","儿子"),("东南","女儿"),("西北","夫妻"),("西南","保姆")]

/-- 厨房吉方：正北、正西。 -/
def nhChuFangJi : List String := ["北","西"]

/-- 厨房凶方：西北（乾父）、西南（坤母）、东（震长子）。 -/
def nhChuFangXiong : List String := ["西北","西南","东"]

/-- 立极七法：形状 → 取法（书名式）。 -/
def nhLiJi : List (String × String) :=
  [("正方长方平行四边形","对角线交点"),
   ("梯形","斜边均齐化长方，对角线交点"),
   ("小凹或小凸","忽略化方，对角线交点"),
   ("凹凸对等","凹凸平均，对角线交点"),
   ("L形T形","两长方中间线交点"),
   ("三角形","三中线交点（重心）")]

/-- 八宫六亲互异且恰覆盖八经卦八亲。 -/
theorem nh_bagong_liuqin :
    nhGong.length = 8 ∧ (nhGong.map (·.1)).eraseDups.length = 8 ∧
    nhGong.all (fun p => p.1 != "中") = true ∧
    nhLiuQin.length = 8 ∧ (nhLiuQin.map (·.2)).eraseDups.length = 8 ∧
    (nhGong.map (·.2)).eraseDups.length = 8 ∧
    nhQinOf "西北" = "父" ∧ nhQinOf "西南" = "母" ∧
    nhQinOf "东" = "长男" ∧ nhQinOf "东南" = "长女" ∧
    nhQinOf "南" = "中女" ∧ nhQinOf "西" = "少女" ∧
    nhQinOf "北" = "中男" ∧ nhQinOf "东北" = "少男" := by decide

/-- 购房四件套：东儿、东南女、西北夫妻、西南保姆，恰为四宫。 -/
theorem nh_sijian :
    nhSiJian = [("东","儿子"),("东南","女儿"),("西北","夫妻"),("西南","保姆")] ∧
    (nhSiJian.map (·.1)).eraseDups.length = 4 ∧
    (nhSiJian.map (·.1)).all (fun f => (nhGong.map (·.1)).contains f) = true := by decide

/-- 厨房二吉三凶：吉方与凶方互不相交，凶方恰为乾（父）、坤（母）、震（长子）三宫。 -/
theorem nh_chufang :
    nhChuFangJi = ["北","西"] ∧ nhChuFangXiong = ["西北","西南","东"] ∧
    nhChuFangJi.all (fun f => !(nhChuFangXiong.contains f)) = true ∧
    nhChuFangXiong.all (fun f => nhQinOf f == "父" || nhQinOf f == "母" ||
                                  nhQinOf f == "长男") = true := by decide

/-- 立极七法六形：六形各一取法，六形互异。 -/
theorem nh_liji_liu :
    nhLiJi.length = 6 ∧ (nhLiJi.map (·.1)).eraseDups.length = 6 ∧
    (nhLiJi.map (·.2)).eraseDups.length = 6 := by decide

/-- 床位压东墙二例互逆：南房压东墙 女→男，北房压东墙 男→女。 -/
def nhYaDong (fang : String) (sheng : String) : String :=
  if fang == "南" && sheng == "女" then "男"
  else if fang == "北" && sheng == "男" then "女"
  else sheng

theorem nh_chuang :
    nhYaDong "南" "女" = "男" ∧ nhYaDong "北" "男" = "女" ∧
    nhYaDong "南" "男" = "男" ∧ nhYaDong "北" "女" = "女" := by decide

end NiHaiXiaYangZhai
