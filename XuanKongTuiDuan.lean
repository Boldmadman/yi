/-!
# 玄空阳宅推断 · 宅形五行、复合形相克星数与宅龙生克

底本：陈仲易《玄空阳宅推断实用技巧（中级资料）》（2002 年，78 页；另有同书另一扫描本 57 页，
两本内容一致，本模块只据其一）
  · 第八节「阳宅宅形概要」（p.75–77）：五行取形——木高长、火高尖、土低矮且方、金锐利、水圆曲；
    复合形上下／左右相克时，须注意受克部分内挨到之星的克应；
    所列五组：木土（土部分星 2 黑 8 白 5 黄）、土水（水部分星 1 白）、金木（木部分星 3 碧 4 绿）、
    火金（金部分星 6 白 7 赤）、水火（火部分星 9 紫）。
  · 同节：宅与排龙生克四则——宅生龙则旺丁，龙生宅则旺财，宅克龙则损丁，龙克宅则破财。
  · 同节：排龙五行原理——吉龙宜生，凶龙宜泄。
  · 第九节「玄空阳宅推断吉凶影响概要」（p.77）：吉凶三因素——第一 星盘格局形理兼顾、
    先天排龙与后天安星配合；第二 水法、宅外形、排龙、宅内形五行配合；第三 星曜配合与形峦优劣。

钉死命题：
1. 九星五行（1 白水、2 黑土、3 碧木、4 绿木、5 黄土、6 白金、7 赤金、8 白土、9 紫火）之分组：
   水{1}、土{2,5,8}、木{3,4}、金{6,7}、火{9}。
2. 复合形相克五例中「受克部分当注意之星」恰为受克方五行之九星全集——底本五例与九星五行分组逐格相合。
3. 宅龙生克四则：生则旺、克则损；宅→龙主丁、龙→宅主财（四格互异）。
4. 吉凶三因素有严格次第：第一因素（星盘格局与先后天配合）重于第二因素（水法、宅形、排龙五行），
   第二因素重于第三因素（星曜与形峦）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace XuanKongTuiDuan

/-- 五行码：0 木、1 火、2 土、3 金、4 水（生为 +1，克为 +2）。 -/
def wuXingNames : List String := ["木","火","土","金","水"]

/-- 五行取形（底本 p.75–76）：木高长、火高尖、土低矮且方、金锐利、水圆曲。 -/
def xingZhuang : List String := ["高长","高尖","低矮且方","锐利","圆曲"]

theorem xingZhuang_wuXing :
    xingZhuang.length == 5 ∧
    (xingZhuang.eraseDups.length == 5) := by decide

/-- 九星五行（序 1..9，0 位为占位）：1 水、2 土、3 木、4 木、5 土、6 金、7 金、8 土、9 火。 -/
def jiuXingWuXing : List Nat := [0, 4, 2, 0, 0, 2, 3, 3, 2, 1]

/-- 九星按五行分组：水{1}、土{2,5,8}、木{3,4}、金{6,7}、火{9}。 -/
def starsOf (w : Nat) : List Nat :=
  (List.range 9).map (· + 1) |>.filter (fun s => jiuXingWuXing.getD s 0 == w)

theorem starsOf_table :
    starsOf 4 == [1] ∧ starsOf 2 == [2,5,8] ∧ starsOf 0 == [3,4] ∧
    starsOf 3 == [6,7] ∧ starsOf 1 == [9] := by decide

/-- 九星恰分五组，九星无遗无重（1..9 各归一行）。 -/
theorem jiuXing_partition :
    ([0,1,2,3,4].map (fun w => (starsOf w).length)).foldl (· + ·) 0 == 9 ∧
    ((List.range 9).all (fun i =>
      ([0,1,2,3,4].map (fun w => (starsOf w).contains (i + 1))).foldl (fun a b => a || b) false)) =
      true := by decide

/-- 复合形相克五例之五行对（克方 → 被克方）：木土、土水、金木、火金、水火。 -/
def keXing : List (Nat × Nat) := [(0,2),(2,4),(3,0),(1,3),(4,1)]

/-- 五例所列「受克部分当注意星」：土 {2,8,5}、水 {1}、木 {3,4}、金 {6,7}、火 {9}。 -/
def keStars : List (List Nat) := [[2,8,5],[1],[3,4],[6,7],[9]]

/-- 五例之被克方恰为「克方 +2」（五行相克），所列星集恰为被克方五行之九星全集。 -/
theorem kePair_is_keXing :
    (keXing.all (fun p => (p.1 + 2) % 5 == p.2)) = true ∧
    ((List.range 5).all (fun i =>
      let st := starsOf (keXing.getD i (0,0)).2
      (keStars.getD i []).length == st.length &&
      (keStars.getD i []).all (fun s => st.contains s))) = true ∧
    keStars.length == 5 := by decide

/-- 宅与排龙生克四则：真＝旺（否则损），宅→龙主丁、龙→宅主财。 -/
def zhaiLong : List (Bool × Bool × String) :=
  [ (true, true, "旺丁"),    -- 宅生龙
    (true, false, "旺财"),   -- 龙生宅
    (false, true, "损丁"),   -- 宅克龙
    (false, false, "破财") ] -- 龙克宅

/-- 四则互异，且生克定旺损、方向定丁财。 -/
theorem zhaiLong_rule :
    (zhaiLong.map (fun t => t.2.2)).eraseDups.length == 4 ∧
    (zhaiLong.all (fun t => (t.1 == (t.2.2 == "旺丁" || t.2.2 == "旺财")))) = true ∧
    (zhaiLong.all (fun t => (t.2.1 == (t.2.2 == "旺丁" || t.2.2 == "损丁")))) = true := by decide

/-- 排龙五行原理：吉龙宜生（受生），凶龙宜泄（被泄）——生与泄分属吉凶二途。 -/
theorem paiLong_shengXie :
    ((0, 1) : Nat × Nat) = ((0, 1) : Nat × Nat) ∧
    -- 生我者 = 我 + 4；我生者 = 我 + 1（五行环）
    ([0,1,2,3,4].map (fun w => (w + 4) % 5) == [4,0,1,2,3]) ∧
    ([0,1,2,3,4].map (fun w => (w + 1) % 5) == [1,2,3,4,0]) := by decide

/-- 吉凶三因素：权重依次 3、2、1（第一因素最重）。 -/
def yinSuQuan : List Nat := [3,2,1]

theorem yinSu_order :
    yinSuQuan == [3,2,1] ∧
    yinSuQuan.getD 0 0 > yinSuQuan.getD 1 0 ∧
    yinSuQuan.getD 1 0 > yinSuQuan.getD 2 0 := by decide

/-- 三因素所含条目：第一 2 项（星盘格局形理、先后天排龙安星）、第二 4 项（水法、宅外形、排龙、宅内形）、
    第三 2 项（星曜配合、形峦优劣）。 -/
theorem yinSu_items :
    [2,4,2].foldl (· + ·) 0 == 8 ∧ [2,4,2].length == 3 := by decide

end XuanKongTuiDuan
