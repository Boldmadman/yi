import DunJiaSuanLi

/-!
# 遁甲演义 · 六仪击刑与三合之刑

《遁甲演义》烟波钓叟赋：
「六仪击刑何太凶，甲子值符愁向东。戌刑未上申刑虎，寅巳辰辰午刑午。」

钉死命题：
1. 演义击刑宫 [3,2,8,9,4,4] 与《奇门枢要》击刑宫六项全同。
2. 击刑宫即旬首支方向刑所及之支所在之宫，且此宫唯一。
3. 三合局：水（申子辰）、火（寅午戌）、金（巳酉丑）、木（亥卯未）；
   四局恰为模 4 的四个剩余类（各局三支同余），十二支恰分四局。
4. 六甲旬首支只落水、火二局（甲子甲申甲辰水，甲戌甲午甲寅火）。
5. 水局刑方寅卯辰、火局刑方巳午未；六甲击刑宫所藏地支皆在刑方之内。

纯 core Lean 4.36，零 sorry。依赖 DunJiaSuanLi 模块。
-/

/-- 演义六仪击刑宫：甲子震三、甲戌坤二、甲申艮八、甲午离九、甲辰巽四、甲寅巽四。 -/
def dunJiaJiXingGong : List Nat := [3, 2, 8, 9, 4, 4]

/-- 演义击刑宫与《奇门枢要》击刑宫一致。 -/
theorem jiXing_eq_qimen :
    (List.range 6).all (fun f => dunJiaJiXingGong.getD f 0 == jiXingGong f) = true := by
  decide

/-- 击刑宫即旬首支方向刑所及之支所在之宫，且九宫中唯一。 -/
theorem jiXing_gong_unique :
    (List.range 6).all (fun f =>
      (gongZhiAt (dunJiaJiXingGong.getD f 0)).any (fun z => xingDir (xunZhi f) z) &&
        (List.range 9).all (fun g =>
          g + 1 == dunJiaJiXingGong.getD f 0 ||
            !((gongZhiAt (g + 1)).any (fun z => xingDir (xunZhi f) z)))) = true := by
  decide

/-- 三合局：水（申子辰）、火（寅午戌）、金（巳酉丑）、木（亥卯未）。 -/
def sanHeJu : List (List Nat) :=
  [[8, 0, 4], [2, 6, 10], [5, 9, 1], [11, 3, 7]]

/-- 地支所属三合局编号：0 水、1 火、2 金、3 木。 -/
def juOfZhi (z : Nat) : Nat :=
  ((List.range 4).find? (fun j => (sanHeJu.getD j []).contains z)).getD 0

/-- 十二支恰分四局：每支只属一局。 -/
theorem sanHeJu_partition :
    (List.range 12).all (fun z =>
      ((List.range 4).filter (fun j => (sanHeJu.getD j []).contains z)).length == 1) = true := by
  decide

/-- 每局恰为模 4 的一个剩余类（同局三支 mod 4 同余）。 -/
theorem sanHeJu_mod4 :
    (List.range 4).all (fun j =>
      (sanHeJu.getD j []).all (fun z =>
        z % 4 == (sanHeJu.getD j []).getD 0 0 % 4)) = true := by
  decide

/-- 四局余数两两不同（模 4 四类齐备）。 -/
theorem sanHeJu_mod4_distinct :
    (sanHeJu.map (fun l => l.getD 0 0 % 4)) = [0, 2, 1, 3] := by
  decide

/-- 六甲旬首支只落水、火二局。 -/
theorem liuJia_only_shuiHuo :
    (List.range 6).all (fun f => juOfZhi (xunZhi f) ≤ 1) = true := by
  decide

/-- 六甲旬首局序：水、火、水、火、水、火（甲子甲申甲辰水，甲戌甲午甲寅火）。 -/
theorem liuJia_ju_seq :
    ((List.range 6).map (fun f => juOfZhi (xunZhi f))) = [0, 1, 0, 1, 0, 1] := by
  decide

/-- 刑方：水局刑寅卯辰、火局刑巳午未。 -/
def xingFang : List (List Nat) := [[2, 3, 4], [5, 6, 7]]

/-- 六甲击刑宫所藏地支皆在水火刑方之内。 -/
theorem jiXing_gong_has_xingFang :
    (List.range 6).all (fun f =>
      (gongZhiAt (dunJiaJiXingGong.getD f 0)).any
        (fun z => (xingFang.getD (juOfZhi (xunZhi f)) []).contains z)) = true := by
  decide
