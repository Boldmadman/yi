import XuanKongGongQi

/-!
# 玄空四局·合十·伏吟（底本 b9_03 黄荣泰《玄空八宅经纬》第一篇「玄空经纬」）

底本：黄荣泰编著《玄空八宅经纬》，进源书局 堪舆丛书 1053（PDF 251 页，b9_03）。
第一篇 p24–31「玄空四局」、p32「夫妇合十」、p69–70「反伏吟」。

本模块只用 `XuanKongGongQi` 的九运下卦排盘（运盘顺飞、山向二星依元龙阴阳顺逆），
把书中的四种局格与两种「满盘」格局算成可判定谓词，并核对书中所报局数：

1. **玄空四局**（书 p26–27）：旺星（当运之星）之落宫分四类——
   到山到向（旺山旺向）、上山下水、双星到山、双星到向；此外为「其他」。
   复算九运 × 二十四山 ＝ 216 局：到山到向 48、上山下水 48、双星到山 60、双星到向 60。
   书 p29 引《青囊序》「二十四山分顺逆，共成四十有八局」、p26「五运成局最多，得十二局，
   合之为四十八局」：五运到山到向恰 12 局，全运恰 48 局。
   书 p32「如一九两运即全无旺山旺向者」：一运、九运到山到向 0 局。
2. **全盘合十**（书 p32）：山盘（或向盘）与运盘逐宫合十（两数相加为十）。
   书列「一九运乾巽巳亥八局、二八运丑未四局、三七运子午癸丁八局、四六运庚甲四局，
   合共二十四局」：复算恰 24 局，逐运山名与书全合。
3. **伏吟**（书 p69–70「凡山向二星，五入中宫顺飞者，其八宫数字皆本宫洛数相同」）：
   山盘或向盘恰等于洛书本宫数（坎一坤二震三巽四中五乾六兑七艮八离九）。
   复算 24 局，逐运山名与书所举「四运巽乾巳亥、二八运艮坤寅申、三七运甲庚、一九运壬丙」全合。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

set_option maxRecDepth 50000

namespace XuanKongSiJu

open XuanKongGongQi

/-- 二十四山名（依 `xkShan` 次序）。 -/
def sjShan : List String := xkShanNames

/-- 坐山宫之格位序（宫序→格位序）。 -/
def sjSitCell (s : String) : Nat := xkGongCell.getD (xkLookup s).1 0

/-- 向首宫之格位序（对宫同元龙，宫序 +4 模 8）。 -/
def sjXiangCell (s : String) : Nat := xkGongCell.getD (((xkLookup s).1 + 4) % 8) 0

/-- 山盘旺星到坐山宫。 -/
def sjShanDaoSit (s : String) (y : Nat) : Bool :=
  (xkShanPan s y).getD (sjSitCell s) 0 == y

/-- 山盘旺星到向首宫。 -/
def sjShanDaoXiang (s : String) (y : Nat) : Bool :=
  (xkShanPan s y).getD (sjXiangCell s) 0 == y

/-- 向盘旺星到坐山宫。 -/
def sjXiangDaoSit (s : String) (y : Nat) : Bool :=
  (xkXiangPan s y).getD (sjSitCell s) 0 == y

/-- 向盘旺星到向首宫。 -/
def sjXiangDaoXiang (s : String) (y : Nat) : Bool :=
  (xkXiangPan s y).getD (sjXiangCell s) 0 == y

/-- 到山到向（旺山旺向）：山盘旺星到坐、向盘旺星到向。 -/
def sjDaoShanDaoXiang (s : String) (y : Nat) : Bool :=
  sjShanDaoSit s y && sjXiangDaoXiang s y

/-- 上山下水：山盘旺星到向、向盘旺星到坐。 -/
def sjShangShanXiaShui (s : String) (y : Nat) : Bool :=
  sjShanDaoXiang s y && sjXiangDaoSit s y

/-- 双星到山：山盘、向盘旺星俱到坐山宫。 -/
def sjShuangShan (s : String) (y : Nat) : Bool :=
  sjShanDaoSit s y && sjXiangDaoSit s y

/-- 双星到向：山盘、向盘旺星俱到向首宫。 -/
def sjShuangXiang (s : String) (y : Nat) : Bool :=
  sjShanDaoXiang s y && sjXiangDaoXiang s y

/-- 局格编号：1 到山到向、2 上山下水、3 双星到山、4 双星到向、0 其他。 -/
def sjJu (s : String) (y : Nat) : Nat :=
  if sjDaoShanDaoXiang s y then 1
  else if sjShangShanXiaShui s y then 2
  else if sjShuangShan s y then 3
  else if sjShuangXiang s y then 4
  else 0

/-- 某运某局格之山数（二十四山计数）。 -/
def sjCount (y k : Nat) : Nat :=
  (sjShan.filter (fun s => sjJu s y == k)).length

/-- 全运九运某局格之山数。 -/
def sjCountAll (k : Nat) : Nat :=
  ((List.range 9).map (fun i => sjCount (i+1) k)).foldl (· + ·) 0

/-- 某运「全盘合十」之山：山盘或向盘与运盘逐宫合十。 -/
def sjHeShi (s : String) (y : Nat) : Bool :=
  let yp := xkYunPan y
  let ok := fun (p : List Nat) => (List.range 9).all (fun i => p.getD i 0 + yp.getD i 0 == 10)
  ok (xkShanPan s y) || ok (xkXiangPan s y)

/-- 某运合十之山数。 -/
def sjHeShiCount (y : Nat) : Nat :=
  (sjShan.filter (fun s => sjHeShi s y)).length

/-- 洛书本宫数（格位序：0 巽 1 离 2 坤 3 震 4 中 5 兑 6 艮 7 坎 8 乾）。 -/
def sjLuoShu : List Nat := [4, 9, 2, 3, 5, 7, 8, 1, 6]

/-- 伏吟：山盘或向盘逐宫等于洛书本宫数。 -/
def sjFuYin (s : String) (y : Nat) : Bool :=
  let ok := fun (p : List Nat) => (List.range 9).all (fun i => p.getD i 0 == sjLuoShu.getD i 0)
  ok (xkShanPan s y) || ok (xkXiangPan s y)

/-- 某运伏吟之山数。 -/
def sjFuYinCount (y : Nat) : Nat :=
  (sjShan.filter (fun s => sjFuYin s y)).length

/-- 某运伏吟之山名表。 -/
def sjFuYinShan (y : Nat) : List String :=
  sjShan.filter (fun s => sjFuYin s y)

/-- 某运合十之山名表。 -/
def sjHeShiShan (y : Nat) : List String :=
  sjShan.filter (fun s => sjHeShi s y)

/-- 四类计数之和（互斥性之有限核验用）。 -/
def sjClassSum (s : String) (y : Nat) : Nat :=
  (if sjDaoShanDaoXiang s y then 1 else 0) + (if sjShangShanXiaShui s y then 1 else 0) +
  (if sjShuangShan s y then 1 else 0) + (if sjShuangXiang s y then 1 else 0)

/-- 四局互斥且穷尽：216 局每局恰入一类（故无「其他」）。 -/
theorem sj_class_exactly_one :
    (List.range 9).all (fun i => sjShan.all (fun s => sjClassSum s (i+1) == 1)) = true := by
  decide

/-- 九运 × 二十四山 ＝ 216 局。 -/
theorem sj_total_216 :
    ((List.range 9).map (fun i => sjCount (i+1) 0 + sjCount (i+1) 1 +
      sjCount (i+1) 2 + sjCount (i+1) 3 + sjCount (i+1) 4)).foldl (· + ·) 0 = 216 := by
  decide

/-- 到山到向 48 局（书 p29「共成四十有八局」）。 -/
theorem sj_daoshan_48 : sjCountAll 1 = 48 := by decide

/-- 上山下水 48 局。 -/
theorem sj_shangshan_48 : sjCountAll 2 = 48 := by decide

/-- 双星到山 60 局、双星到向 60 局。 -/
theorem sj_shuang_60 : sjCountAll 3 = 60 ∧ sjCountAll 4 = 60 := by decide

/-- 四类合共 216 局，无「其他」。 -/
theorem sj_ju_sum : sjCountAll 1 + sjCountAll 2 + sjCountAll 3 + sjCountAll 4 = 216 ∧
    sjCountAll 0 = 0 := by decide

/-- 五运到山到向恰 12 局（书 p26「五运成局最多，得十二局」）。 -/
theorem sj_wuyun_12 : sjCount 5 1 = 12 := by decide

/-- 一运、九运全无到山到向（书 p32「一九两运即全无旺山旺向者」）。 -/
theorem sj_19_no_wang : sjCount 1 1 = 0 ∧ sjCount 9 1 = 0 := by decide

/-- 逐运局格分布：一、九运只有双星（12/12）；五运 12/12 到山到向与上山下水；
    二三四六七八运各 6/6/6/6。 -/
theorem sj_per_yun :
    (List.range 9).map (fun i => (sjCount (i+1) 1, sjCount (i+1) 2, sjCount (i+1) 3, sjCount (i+1) 4))
    = [(0,0,12,12), (6,6,6,6), (6,6,6,6), (6,6,6,6), (12,12,0,0),
       (6,6,6,6), (6,6,6,6), (6,6,6,6), (0,0,12,12)] := by decide

/-- 全盘合十共 24 局（书 p32「合共二十四局」）。 -/
theorem sj_heshi_24 :
    ((List.range 9).map (fun i => sjHeShiCount (i+1))).foldl (· + ·) 0 = 24 := by decide

/-- 逐运合十局数：4 2 4 2 0 2 4 2 4。 -/
theorem sj_heshi_per_yun :
    (List.range 9).map (fun i => sjHeShiCount (i+1)) = [4,2,4,2,0,2,4,2,4] := by decide

/-- 合十之山逐运与书所列全合：一运乾巽巳亥、二运丑未、三运子午癸丁、四运庚甲、
    六运甲庚、七运子癸午丁、八运丑未、九运乾巽巳亥（五运无）。 -/
theorem sj_heshi_names :
    (List.range 9).map (fun i => sjHeShiShan (i+1))
    = [ ["巽","巳","乾","亥"], ["丑","未"], ["子","癸","午","丁"], ["甲","庚"], [],
        ["甲","庚"], ["子","癸","午","丁"], ["丑","未"], ["巽","巳","乾","亥"] ] := by decide

/-- 合十山数恒为偶数、且五运恰无合十。 -/
theorem sj_heshi_wuyun_none : sjHeShiCount 5 = 0 := by decide

/-- 伏吟共 24 局。 -/
theorem sj_fuyin_24 :
    ((List.range 9).map (fun i => sjFuYinCount (i+1))).foldl (· + ·) 0 = 24 := by decide

/-- 逐运伏吟之山：一运壬丙、二运艮寅坤申、三运甲庚、四运巽巳乾亥、五运无、
    六运巽巳乾亥、七运甲庚、八运艮寅坤申、九运壬丙（书 p70 所举全合）。 -/
theorem sj_fuyin_names :
    (List.range 9).map (fun i => sjFuYinShan (i+1))
    = [ ["壬","丙"], ["艮","寅","坤","申"], ["甲","庚"], ["巽","巳","乾","亥"], [],
        ["巽","巳","乾","亥"], ["甲","庚"], ["艮","寅","坤","申"], ["壬","丙"] ] := by decide

/-- 逐运伏吟山数：2 4 2 4 0 4 2 4 2。 -/
theorem sj_fuyin_per_yun :
    (List.range 9).map (fun i => sjFuYinCount (i+1)) = [2,4,2,4,0,4,2,4,2] := by decide

end XuanKongSiJu
