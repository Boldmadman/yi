/-!
# 玄空七星打劫 · 父母三般卦、打劫宫位与六十四局（底本：朱祖夏《阳宅实用风水讲义》第三章至第四章）

钉死命题：
1. 排盘复算：二十四山环序、一卦管三山（地元/天元/人元）、阳十二阴十二；
   运盘以当运数入中，沿「中→乾→兑→艮→离→坎→坤→震→巽」顺飞（星数递增），逆飞则星数递减；
   山星以坐山宫运星入中、向星以向首宫运星入中，各取该星所配卦宫中与坐/向同元龙之山定顺逆
   （五黄入中无卦，用本山阴阳）。与底本七运子山午向图、四运乾山巽向（五黄入中顺飞）图逐格相同。
2. 二百一十六下卦局恰四分：双星到向 60、双星到坐 60、上山下水 48、旺山旺向 48。
3. 父母三般卦：一四七、二五八、三六九三组；双星到向局中双星数所在组即其三般卦组。
4. 七星打劫六十四局：离宫打劫 24（双星到向且双星宫在离震乾）、坎宫打劫 24（双星到向且双星宫在坎巽兑）、
   三般巧卦 16（全局三般卦，恰为艮坤宫上山下水局：艮坤寅申二五八运、丑未四六运）。
5. 打劫三宫：双星在离震乾者，离震乾三宫山向飞星为 (n,n)(a,b)(b,a)，a、b 即该组另二数；
   双星在坎巽兑者同理。底本「三方位上的山向飞星相同」只对双星宫成立，另二宫实为互换。
6. 反伏吟：山星或向星入中为五黄者共 48 局（九运各六局，五运无），底本所标七局皆在其中。
7. 底本六十四局表所列与复算之差（疑）：
   · 离宫表 24 行中壬山丙向「七运」重出，实缺壬山丙向四运一局；
   · 坎宫表「甲山壬向」二、九运当为「甲山庚向」（甲山壬向二、九运非双星到向），又缺丁山癸向九运一局；
   · 「巳山乾向」当为「巳山亥向」；
   · 丁山癸向七运标「犯反伏吟」，但该局山星入中二黑、向星入中三碧，皆非五黄，不合底本自定判据
     （同表其余六处反伏吟标注皆合：壬丙九运、巽乾六运、巳亥六运、丙壬一运、乾巽四运、亥巳四运）；
   · 三般巧卦表实列 13 局：缺申山寅向二、五、八运三局，未山丑向误作七运（应为六运，七运未丑为双星到坐）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace XuanKongDaJie

/-- 二十四山环序。 -/
def djRing : List String :=
  ["壬","子","癸","丑","艮","寅","甲","卯","乙","辰","巽","巳",
   "丙","午","丁","未","坤","申","庚","酉","辛","戌","乾","亥"]

/-- 紫白飞星宫序：中、乾、兑、艮、离、坎、坤、震、巽。 -/
def djFei : List String := ["中","乾","兑","艮","离","坎","坤","震","巽"]

/-- 一卦管三山（地元、天元、人元）。 -/
def djSanShan : List (String × List String) :=
  [("坎",["壬","子","癸"]),("艮",["丑","艮","寅"]),("震",["甲","卯","乙"]),
   ("巽",["辰","巽","巳"]),("离",["丙","午","丁"]),("坤",["未","坤","申"]),
   ("兑",["庚","酉","辛"]),("乾",["戌","乾","亥"])]

/-- 山所属卦宫。 -/
def djPalace (s : String) : String :=
  match djSanShan.find? (fun p => p.2.contains s) with
  | some p => p.1
  | none => "?"

/-- 元龙序：地元 0、天元 1、人元 2。 -/
def djYuan (s : String) : Nat :=
  match djSanShan.find? (fun p => p.2.contains s) with
  | some p => p.2.idxOf s % 3
  | none => 0

/-- 三元龙阴阳：阳十二山。 -/
def djYang (s : String) : Bool :=
  ["甲","庚","壬","丙","乾","坤","艮","巽","寅","申","巳","亥"].contains s

/-- 紫白数所配卦（五黄无卦）。 -/
def djGuaOfNum (n : Nat) : String :=
  match n with
  | 1 => "坎" | 2 => "坤" | 3 => "震" | 4 => "巽"
  | 6 => "乾" | 7 => "兑" | 8 => "艮" | 9 => "离" | _ => "?"

/-- 卦宫三山。 -/
def djSanShanOf (g : String) : List String :=
  match djSanShan.find? (fun p => p.1 == g) with
  | some p => p.2
  | none => []

/-- 入中星 n 与山 m 相配之山（同元龙；五黄用本山）。 -/
def djPei (n : Nat) (m : String) : String :=
  if n == 5 then m else (djSanShanOf (djGuaOfNum n)).getD (djYuan m) m

/-- 飞布九宫：center 入中，fwd 顺飞（星数沿宫序递增），否则逆飞（星数递减）。 -/
def djPan (center : Nat) (fwd : Bool) : List (String × Nat) :=
  djFei.mapIdx (fun k pal =>
    (pal, if fwd then (center - 1 + k) % 9 + 1 else (center - 1 + 9 - k) % 9 + 1))

/-- 运盘：当运数入中顺飞。 -/
def djYunPan (yun : Nat) : List (String × Nat) := djPan yun true

/-- 某星入中盘的九宫值（宫序同 djFei）。 -/
def djVals (pan : List (String × Nat)) : List Nat := pan.map (·.2)

/-- 盘上某宫之星。 -/
def djAt (pan : List (String × Nat)) (pal : String) : Nat :=
  match pan.find? (fun p => p.1 == pal) with
  | some p => p.2
  | none => 0

/-- 盘值按九宫格序（上排巽离坤、中排震中兑、下排艮坎乾）。 -/
def djGrid (pan : List (String × Nat)) : List Nat :=
  ["巽","离","坤","震","中","兑","艮","坎","乾"].map (fun p => djAt pan p)

/-- 山星盘：坐山宫运星入中，按相配之山阴阳定顺逆。 -/
def djStarPan (yun : Nat) (m : String) : List (String × Nat) :=
  let n := djAt (djYunPan yun) (djPalace m)
  djPan n (djYang (djPei n m))

/-- 对宫（相隔十二山）。 -/
def djDui (s : String) : String :=
  djRing.getD ((djRing.idxOf s + 12) % 24) "?"

/-- 双星到向：山星与向星之当运旺星同到向首宫。 -/
def djShuangXiang (yun : Nat) (shan : String) : Bool :=
  let xiang := djDui shan
  let sp := djStarPan yun shan
  let xp := djStarPan yun xiang
  djAt sp (djPalace xiang) == yun && djAt xp (djPalace xiang) == yun

/-- 双星到坐：山向两旺星同到坐山宫。 -/
def djShuangZuo (yun : Nat) (shan : String) : Bool :=
  let xiang := djDui shan
  let sp := djStarPan yun shan
  let xp := djStarPan yun xiang
  djAt sp (djPalace shan) == yun && djAt xp (djPalace shan) == yun

/-- 上山下水：山盘旺星到向、向盘旺星到坐。 -/
def djShangShanXiaShui (yun : Nat) (shan : String) : Bool :=
  let xiang := djDui shan
  let sp := djStarPan yun shan
  let xp := djStarPan yun xiang
  djAt sp (djPalace xiang) == yun && djAt xp (djPalace shan) == yun

/-- 旺山旺向：山盘旺星到坐、向盘旺星到向。 -/
def djWangShanWangXiang (yun : Nat) (shan : String) : Bool :=
  let xiang := djDui shan
  let sp := djStarPan yun shan
  let xp := djStarPan yun xiang
  djAt sp (djPalace shan) == yun && djAt xp (djPalace xiang) == yun

/-- 反伏吟：山星或向星入中为五黄（五黄顺飞则伏吟、逆飞则反吟）。 -/
def djFanFu (yun : Nat) (shan : String) : Bool :=
  let xiang := djDui shan
  djAt (djStarPan yun shan) "中" == 5 || djAt (djStarPan yun xiang) "中" == 5

/-- 打劫宫组：离震乾为离宫打劫，坎巽兑为坎宫打劫。 -/
def djZuLi : List String := ["离","震","乾"]
def djZuKan : List String := ["坎","巽","兑"]

/-- 双星到向且双星宫属离宫组（离宫打劫）。 -/
def djLiJie (yun : Nat) (shan : String) : Bool :=
  djShuangXiang yun shan && djZuLi.contains (djPalace (djDui shan))

/-- 双星到向且双星宫属坎宫组（坎宫打劫）。 -/
def djKanJie (yun : Nat) (shan : String) : Bool :=
  djShuangXiang yun shan && djZuKan.contains (djPalace (djDui shan))

/-- 三般卦组号：1/4/7 → 1，2/5/8 → 2，3/6/9 → 3。 -/
def djZuOf (n : Nat) : Nat :=
  let r := n % 3
  if r == 1 then 1 else if r == 2 then 2 else 3

/-- 全局三般卦：八宫加中宫，山星、向星、运星三数皆属同一三般卦组。 -/
def djSanBanQiao (yun : Nat) (shan : String) : Bool :=
  let xiang := djDui shan
  let yp := djYunPan yun
  let sp := djStarPan yun shan
  let xp := djStarPan yun xiang
  (djFei.all (fun p => djZuOf (djAt sp p) == djZuOf (djAt yp p) &&
                        djZuOf (djAt xp p) == djZuOf (djAt yp p)))

/-- 全书 216 下卦局枚举（运 1..9 × 山 24）。 -/
def djAll : List (Nat × String) :=
  (List.range 9).flatMap (fun i => djRing.map (fun s => (i + 1, s)))

/-- 底本七运子山午向图（p.69）：山星、向星逐宫（巽离坤震兑艮坎乾序）。 -/
theorem dj_qi_yun_zi_wu :
    djGrid (djStarPan 7 "子") = [4, 8, 6, 5, 3, 1, 9, 7, 2] ∧
    djGrid (djStarPan 7 "午") = [1, 6, 8, 9, 2, 4, 5, 7, 3] ∧
    djGrid (djYunPan 7) = [6, 2, 4, 5, 7, 9, 1, 3, 8] := by decide

/-- 底本四运乾山巽向（五黄入中，乾为天元属阳故顺飞）山盘图（p.69）。 -/
theorem dj_wu_huang_qian_xun :
    djGrid (djStarPan 4 "乾") = [4, 9, 2, 3, 5, 7, 8, 1, 6] := by decide

/-- 一卦管三山、三元龙、阴阳各十二：表结构自检。 -/
theorem dj_ring_ok :
    djRing.length = 24 ∧ djRing.eraseDups.length = 24 ∧
    (djSanShan.flatMap (·.2)) == djRing ∧
    (djRing.filter djYang).length = 12 := by decide

/-- 216 下卦局四分：双星到向 60、双星到坐 60、上山下水 48、旺山旺向 48（合 216）。 -/
theorem dj_fen_ju :
    (djAll.filter (fun p => djShuangXiang p.1 p.2)).length = 60 ∧
    (djAll.filter (fun p => djShuangZuo p.1 p.2)).length = 60 ∧
    (djAll.filter (fun p => djShangShanXiaShui p.1 p.2)).length = 48 ∧
    (djAll.filter (fun p => djWangShanWangXiang p.1 p.2)).length = 48 := by decide

/-- 七星打劫六十四局：离宫 24、坎宫 24、三般巧卦 16；且打劫 48 局与三般巧卦 16 局互不相交。 -/
theorem dj_dajie_64 :
    (djAll.filter (fun p => djLiJie p.1 p.2)).length = 24 ∧
    (djAll.filter (fun p => djKanJie p.1 p.2)).length = 24 ∧
    (djAll.filter (fun p => djSanBanQiao p.1 p.2)).length = 16 ∧
    (djAll.filter (fun p => djLiJie p.1 p.2 || djKanJie p.1 p.2 ||
                            djSanBanQiao p.1 p.2)).length = 64 := by decide

/-- 三般巧卦恰为艮坤宫上山下水局：艮坤寅申二五八运、丑未四六运，共十六局。 -/
theorem dj_sanbanqiao_16 :
    (djAll.filter (fun p => djSanBanQiao p.1 p.2)) =
      [(2,"艮"),(2,"寅"),(2,"坤"),(2,"申"),(4,"丑"),(4,"未"),
       (5,"艮"),(5,"寅"),(5,"坤"),(5,"申"),(6,"丑"),(6,"未"),
       (8,"艮"),(8,"寅"),(8,"坤"),(8,"申")] ∧
    (djAll.filter (fun p => djSanBanQiao p.1 p.2)).all
      (fun p => djShangShanXiaShui p.1 p.2 && (djPalace p.2 == "艮" || djPalace p.2 == "坤")) = true := by decide

/-- 反伏吟四十八局：九运各六局（五运无）；底本所标七局皆在其中。 -/
theorem dj_fanfu_48 :
    (djAll.filter (fun p => djFanFu p.1 p.2)).length = 48 ∧
    (djAll.filter (fun p => djFanFu p.1 p.2 && p.1 == 5)).length = 0 ∧
    djFanFu 9 "壬" ∧ djFanFu 6 "巽" ∧ djFanFu 6 "巳" ∧ djFanFu 1 "丙" ∧
    djFanFu 4 "乾" ∧ djFanFu 4 "亥" := by decide

/-- 底本所标「丁山癸向七运犯反伏吟」与其自定判据不合：该局山星入中二黑、向星入中三碧，均非五黄。 -/
theorem dj_fanfu_ding :
    !djFanFu 7 "丁" ∧ djAt (djStarPan 7 "丁") "中" = 2 ∧
    djAt (djStarPan 7 "癸") "中" = 3 ∧ djKanJie 7 "丁" := by decide

/-- 打劫三宫：双星在离震乾者，三宫山向飞星为 (n,n) 与另二数互换（非三宫全同）。
    此处逐局枚举 48 个打劫局，全部满足「三宫中恰一宫山向同星（即双星数），另二宫互换」。 -/
def djSanGongOk (yun : Nat) (shan : String) : Bool :=
  let xiang := djDui shan
  let sp := djStarPan yun shan
  let xp := djStarPan yun xiang
  let grp := if djZuLi.contains (djPalace xiang) then djZuLi else djZuKan
  let vals := grp.map (fun p => (djAt sp p, djAt xp p))
  let same := vals.filter (fun q => q.1 == q.2)
  let swap := vals.filter (fun q => q.1 != q.2)
  same.length == 1 && swap.length == 2 &&
  same.all (fun q => q.1 == yun) &&
  swap.all (fun q => q.1 != q.2 && q.1 % 3 == yun % 3 && q.2 % 3 == yun % 3) &&
  (swap.map (·.1)).eraseDups.length == 2

theorem dj_sangong :
    (djAll.filter (fun p => djLiJie p.1 p.2 || djKanJie p.1 p.2)).all
      (fun p => djSanGongOk p.1 p.2) = true := by decide

/-- 底本六十四局表之刊误核对：
    · 壬山丙向七运确为离宫打劫（故表中重出），四运亦为离宫打劫（表中缺）；
    · 甲山庚向二、九运为坎宫打劫，而甲山壬向二、九运不是；
    · 丁山癸向九运为坎宫打劫（表中缺）；
    · 未山丑向六运为全局三般卦，七运不是（七运未丑为双星到坐）；
    · 申山寅向二、五、八运为全局三般卦（表中缺）。 -/
theorem dj_kanwu :
    djLiJie 7 "壬" ∧ djLiJie 4 "壬" ∧
    djKanJie 2 "甲" ∧ djKanJie 9 "甲" ∧
    !(djKanJie 2 "甲" && djDui "甲" == "壬") ∧
    djKanJie 9 "丁" ∧
    djSanBanQiao 6 "未" ∧ !(djSanBanQiao 7 "未") ∧ djShuangZuo 7 "未" ∧
    djSanBanQiao 2 "申" ∧ djSanBanQiao 5 "申" ∧ djSanBanQiao 8 "申" := by decide

end XuanKongDaJie
