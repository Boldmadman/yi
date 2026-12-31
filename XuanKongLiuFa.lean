/-!
# 八运玄空阳宅秘诀：玄空大卦六十四卦五行卦运与八卦飞爻

底本：李哲明《八运玄空阳宅秘诀》（育林出版社，2004）「河图之根源」「解说八卦飞爻」
「罗盘第十四层（八卦飞交共六十四卦）」及全书六十四卦目录。

钉死命题：
1. 先天八卦数：乾1、兑2、离3、震4、巽5、坎6、艮7、坤8；三爻自初而上，阳1阴0。
2. 六十四卦＝上卦数 u × 下卦数 d 的 8×8 表，卦名依「上象＋下象」，
   八纯作「某为某」（乾为天、兑为泽……）。
3. 卦运：以 (u−1) xor (d−1) 取表 [1,6,7,2,8,3,4,9]；
   八纯卦皆一运；卦运对称（上下卦互换同运）；每宫八卦八运各见其一（无五运）。
   底本目录所标卦运逐卦相合（乾1、夬6、大有7、大壮2、小畜8、需3、大畜4、泰9……）。
4. 九星配卦运：一贪狼、二巨门、三禄存、四文曲、六武曲、七破军、八左辅、九右弼。
5. 玄空五行数＝十减卦运，依河图数取五行：一六水、二七火、三八木、四九金。
   故玄空五行与卦运两两相配（运1,6→金；2,7→木；3,8→火；4,9→水），四行各十六卦。
   底本目录「火天大有（玄空五行3火）」当为「3木」，系刻本/录入之误。
6. 八卦飞爻：八宫卦各八：本卦、初爻变、二爻变、三爻变、四爻变、五爻变（五世）、
   游魂（第四爻复变）、归魂（游魂下三爻全变）；世爻 本卦六、一至五世各世其爻、
   游魂四、归魂三，应爻＝世爻对宫（相隔三位）。
7. 乾宫八卦依次为 乾为天、天风姤、天山遯、天地否、风地观、山地剥、火地晋、火天大有，
   其卦运依次 1、8、4、9、2、6、3、7。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace XuanKongLiuFa

/-- 先天八卦数序（1乾 2兑 3离 4震 5巽 6坎 7艮 8坤）。 -/
def lfGua : List String := ["乾","兑","离","震","巽","坎","艮","坤"]

/-- 八卦象名（天泽火雷风水山地）。 -/
def lfXiang : List String := ["天","泽","火","雷","风","水","山","地"]

/-- 八卦三爻（自初而上，阳1阴0）：乾111 兑110 离101 震100 巽011 坎010 艮001 坤000。 -/
def lfYao (g : Nat) : List Nat :=
  match g with
  | 1 => [1,1,1] | 2 => [1,1,0] | 3 => [1,0,1] | 4 => [1,0,0]
  | 5 => [0,1,1] | 6 => [0,1,0] | 7 => [0,0,1] | 8 => [0,0,0]
  | _ => []

/-- 三爻（初、二、上）→ 卦数（1..8）。 -/
def lfGuaOfYao (y : List Nat) : Nat :=
  match y with
  | [1,1,1] => 1 | [1,1,0] => 2 | [1,0,1] => 3 | [1,0,0] => 4
  | [0,1,1] => 5 | [0,1,0] => 6 | [0,0,1] => 7 | [0,0,0] => 8
  | _ => 0

/-- 六爻卦：初、二、三、四、五、上。 -/
def lfLiuYao (u d : Nat) : List Nat := lfYao d ++ lfYao u

/-- 六爻卦 → 上下卦数对。 -/
def lfPairOfYao (y : List Nat) : Nat × Nat :=
  (lfGuaOfYao (y.drop 3), lfGuaOfYao (y.take 3))

/-- 六十四卦卦名表（行＝上卦 乾兑离震巽坎艮坤，列＝下卦 乾兑离震巽坎艮坤）。 -/
def lfNames : List (List String) :=
  [["乾为天","天泽履","天火同人","天雷无妄","天风姤","天水讼","天山遯","天地否"],
   ["泽天夬","兑为泽","泽火革","泽雷随","泽风大过","泽水困","泽山咸","泽地萃"],
   ["火天大有","火泽睽","离为火","火雷噬嗑","火风鼎","火水未济","火山旅","火地晋"],
   ["雷天大壮","雷泽归妹","雷火丰","震为雷","雷风恒","雷水解","雷山小过","雷地豫"],
   ["风天小畜","风泽中孚","风火家人","风雷益","巽为风","风水涣","风山渐","风地观"],
   ["水天需","水泽节","水火既济","水雷屯","水风井","坎为水","水山蹇","水地比"],
   ["山天大畜","山泽损","山火贲","山雷颐","山风蛊","山水蒙","艮为山","山地剥"],
   ["地天泰","地泽临","地火明夷","地雷复","地风升","地水师","地山谦","坤为地"]]

/-- 卦名：上卦 u、下卦 d。 -/
def lfName (u d : Nat) : String :=
  (lfNames.getD (u - 1) []).getD (d - 1) "?"

/-- 卦运表（以 (u−1) xor (d−1) 取值）。 -/
def lfYunTab : List Nat := [1,6,7,2,8,3,4,9]

/-- 卦运：上卦 u、下卦 d。 -/
def lfYun (u d : Nat) : Nat :=
  lfYunTab.getD (((u - 1) ^^^ (d - 1)) % 8) 0

/-- 玄空五行数＝十减卦运。 -/
def lfWuXingNum (u d : Nat) : Nat := 10 - lfYun u d

/-- 河图五行：一六水、二七火、三八木、四九金。 -/
def lfWuXing (n : Nat) : String :=
  match n % 5 with
  | 1 => "水" | 2 => "火" | 3 => "木" | 4 => "金" | _ => "土"

/-- 九星名（卦运所配）。 -/
def lfJiuXing (n : Nat) : String :=
  match n with
  | 1 => "贪狼" | 2 => "巨门" | 3 => "禄存" | 4 => "文曲"
  | 6 => "武曲" | 7 => "破军" | 8 => "左辅" | 9 => "右弼" | _ => "廉贞"

/-- 变第 k 爻（0 初爻…5 上爻）。 -/
def lfBian (y : List Nat) (k : Nat) : List Nat :=
  y.modify k (fun b => 1 - b)

/-- 八宫卦序：本卦、一至五世、游魂、归魂。 -/
def lfGong8 (g : Nat) : List (Nat × Nat) :=
  let y0 := lfLiuYao g g
  let y1 := lfBian y0 0
  let y2 := lfBian y1 1
  let y3 := lfBian y2 2
  let y4 := lfBian y3 3
  let y5 := lfBian y4 4
  let y6 := lfBian y5 3            -- 游魂：第四爻复变
  let y7 := (y6.take 3).map (fun b => 1 - b) ++ y6.drop 3  -- 归魂：下三爻全变
  [lfPairOfYao y0, lfPairOfYao y1, lfPairOfYao y2, lfPairOfYao y3,
   lfPairOfYao y4, lfPairOfYao y5, lfPairOfYao y6, lfPairOfYao y7]

/-- 八宫卦世爻：本卦六、一世初、二世二、三世三、四世四、五世五、游魂四、归魂三。 -/
def lfShiYao : List Nat := [6,1,2,3,4,5,4,3]

/-- 应爻＝世爻对宫（相隔三位，以 1..6 计）。 -/
def lfYingYao (shi : Nat) : Nat := (shi + 2) % 6 + 1

/-- 先天八卦数即三爻编码的反查：乾1、兑2、离3、震4、巽5、坎6、艮7、坤8。 -/
theorem lf_yao_gua :
    (List.range 8).map (fun i => lfGuaOfYao (lfYao (i + 1))) = [1,2,3,4,5,6,7,8] := by decide

/-- 六十四卦卦名表：六十四名互不重，八纯作「某为某」。 -/
theorem lf_names_ok :
    lfNames.flatten.length = 64 ∧ lfNames.flatten.eraseDups.length = 64 ∧
    (List.range 8).map (fun i => lfName (i + 1) (i + 1)) =
    ["乾为天","兑为泽","离为火","震为雷","巽为风","坎为水","艮为山","坤为地"] := by decide

/-- 乾上八卦（下卦乾兑离震巽坎艮坤）：乾为天、天泽履、天火同人、天雷无妄、
天风姤、天水讼、天山遯、天地否。 -/
theorem lf_names_qian_row :
    (List.range 8).map (fun i => lfName 1 (i + 1)) =
    ["乾为天","天泽履","天火同人","天雷无妄","天风姤","天水讼","天山遯","天地否"] := by decide

/-- 乾宫（下卦乾）八卦名：本卦、姤、遯、否、观、剥、晋、大有。 -/
theorem lf_gong_qian_names :
    (lfGong8 1).map (fun p => lfName p.1 p.2) =
    ["乾为天","天风姤","天山遯","天地否","风地观","山地剥","火地晋","火天大有"] := by decide

/-- 乾宫八卦卦运：1、8、4、9、2、6、3、7。 -/
theorem lf_gong_qian_yun :
    (lfGong8 1).map (fun p => lfYun p.1 p.2) = [1,8,4,9,2,6,3,7] := by decide

/-- 乾上八卦（下卦乾、兑、离、震、巽、坎、艮、坤）卦运与底本目录相合：
1、6、7、2、8、3、4、9。 -/
theorem lf_yun_qian_row :
    (List.range 8).map (fun i => lfYun 1 (i + 1)) = [1,6,7,2,8,3,4,9] := by decide

/-- 兑上八卦卦运：6、1、2、7、3、8、9、4（与底本履6、兑1、睽2、归妹7、中孚3、节8、损9、临4合）。 -/
theorem lf_yun_dui_row :
    (List.range 8).map (fun i => lfYun 2 (i + 1)) = [6,1,2,7,3,8,9,4] := by decide

/-- 离上八卦卦运：7、2、1、6、4、9、8、3（与底本同人7、革2、离1、丰6、家人4、既济9、贲8、明夷3合）。 -/
theorem lf_yun_li_row :
    (List.range 8).map (fun i => lfYun 3 (i + 1)) = [7,2,1,6,4,9,8,3] := by decide

/-- 八纯卦皆一运。 -/
theorem lf_chun_yun1 :
    (List.range 8).all (fun i => lfYun (i + 1) (i + 1) == 1) = true := by decide

/-- 卦运上下对称：换上下卦运不变。 -/
theorem lf_yun_sym :
    (List.range 8).all (fun i => (List.range 8).all (fun j =>
      lfYun (i + 1) (j + 1) == lfYun (j + 1) (i + 1))) = true := by decide

/-- 每宫八卦八运各见其一：无五运，余八运各一次。 -/
theorem lf_gong_yun_each :
    (List.range 8).all (fun g =>
      (lfGong8 (g + 1)).all (fun p => lfYun p.1 p.2 != 5) &&
      ((lfGong8 (g + 1)).map (fun p => lfYun p.1 p.2)).length == 8 &&
      (List.range 8).all (fun k => (lfYunTab.getD k 0) == 1 ||
        ((lfGong8 (g + 1)).map (fun p => lfYun p.1 p.2)).count (lfYunTab.getD k 0) == 1)) = true := by decide

/-- 六十四卦卦运分布：八运各八卦（六十四卦中每一运恰八见）。 -/
theorem lf_yun_dist :
    (List.range 8).map (fun u => (List.range 8).map (fun d => lfYun (u + 1) (d + 1))) =
    [[1,6,7,2,8,3,4,9],[6,1,2,7,3,8,9,4],[7,2,1,6,4,9,8,3],[2,7,6,1,9,4,3,8],
     [8,3,4,9,1,6,7,2],[3,8,9,4,6,1,2,7],[4,9,8,3,7,2,1,6],[9,4,3,8,2,7,6,1]] := by decide

/-- 玄空五行数＝十减卦运：乾为天 9、泽天夬 4、火天大有 3、雷天大壮 8、
风天小畜 2、水天需 7、山天大畜 6、地天泰 1（与底本目录数合）。 -/
theorem lf_wuxing_num :
    (List.range 8).map (fun i => lfWuXingNum 1 (i + 1)) = [9,4,3,8,2,7,6,1] := by decide

/-- 玄空五行：乾为天金、泽天夬金、火天大有木、雷天大壮木、风天小畜火、
水天需火、山天大畜水、地天泰水。 -/
theorem lf_wuxing_row :
    (List.range 8).map (fun i => lfWuXing (lfWuXingNum 1 (i + 1))) =
    ["金","金","木","木","火","火","水","水"] := by decide

/-- 六十四卦玄空五行四行各十六卦（水16、火16、木16、金16），无土。 -/
theorem lf_wuxing_dist :
    (List.range 8).all (fun u => (List.range 8).all (fun d =>
      lfWuXing (lfWuXingNum (u + 1) (d + 1)) != "土")) = true ∧
    ((List.range 64).map (fun k =>
      lfWuXing (lfWuXingNum (k / 8 + 1) (k % 8 + 1)))).count "水" = 16 ∧
    ((List.range 64).map (fun k =>
      lfWuXing (lfWuXingNum (k / 8 + 1) (k % 8 + 1)))).count "火" = 16 ∧
    ((List.range 64).map (fun k =>
      lfWuXing (lfWuXingNum (k / 8 + 1) (k % 8 + 1)))).count "木" = 16 ∧
    ((List.range 64).map (fun k =>
      lfWuXing (lfWuXingNum (k / 8 + 1) (k % 8 + 1)))).count "金" = 16 := by decide

/-- 九星配卦运：一贪狼、二巨门、三禄存、四文曲、六武曲、七破军、八左辅、九右弼。 -/
theorem lf_jiuxing :
    [1,2,3,4,6,7,8,9].map lfJiuXing =
    ["贪狼","巨门","禄存","文曲","武曲","破军","左辅","右弼"] := by decide

/-- 八宫卦结构：本卦上下皆本宫；一世二世三世变下卦而上卦仍本宫（三世下卦为本宫三爻全变）；
归魂上卦为本宫二爻变、下卦复归本宫。 -/
theorem lf_gong_structure :
    (List.range 8).all (fun g =>
      let e := lfGong8 (g + 1)
      let y := lfYao (g + 1)
      e.getD 0 (0,0) == (g + 1, g + 1) &&
      e.getD 1 (0,0) == (g + 1, lfGuaOfYao (lfBian y 0)) &&
      e.getD 2 (0,0) == (g + 1, lfGuaOfYao (lfBian (lfBian y 0) 1)) &&
      e.getD 3 (0,0) == (g + 1, lfGuaOfYao (y.map (fun b => 1 - b))) &&
      e.getD 7 (0,0) == (lfGuaOfYao (lfBian y 1), g + 1)) = true := by decide

/-- 八宫卦各不重：八宫六十四卦恰为全部 64 卦。 -/
theorem lf_64_bijection :
    ((List.range 8).map (fun g => lfGong8 (g + 1))).flatten.length = 64 ∧
    ((List.range 8).map (fun g => lfGong8 (g + 1))).flatten.eraseDups.length = 64 := by decide

/-- 世爻：本卦六、一至五世各世其爻、游魂四、归魂三；应爻相隔三位。 -/
theorem lf_shiyin :
    lfShiYao = [6,1,2,3,4,5,4,3] ∧
    lfShiYao.map lfYingYao = [3,4,5,6,1,2,1,6] := by decide

/-- 乾宫一至五世及游魂归魂卦名与底本「解说八卦飞爻」相合（游魂火地晋、归魂火天大有）。 -/
theorem lf_qian_youhun_guihun :
    lfName (lfGong8 1)[6]!.1 (lfGong8 1)[6]!.2 = "火地晋" ∧
    lfName (lfGong8 1)[7]!.1 (lfGong8 1)[7]!.2 = "火天大有" := by decide

end XuanKongLiuFa
