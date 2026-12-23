/-
  YiMaoTaiChan.lean · 《易冒》胎产章第五十二（定男女三法：卦包／动变／子属）
  底本：清·程良玉《易冒》卷六（识典本·康熙三年蟾溪草堂刻本；通行底本脱「动变」「子属」两法大段，
        此据识典本补）
    「如定男女，先以卦之阴包阳者为男，阳包阴者为女，坎离自包同焉。其次以动爻阴变阳者为男，
      阳变阴者为女，子为宰主，爻分等次。其三非包非动而安静者，则以子孙属阳为男，属阴为女。」
    「欲定男女，其法有三：一曰卦包，二曰动变，三曰子属。如坎、大过、小过、咸、恒谓之阴包阳，
      离、颐、中孚、益、损谓之阳包阴。谦、豫、履、小畜、升、萃、无妄、大畜则非。
      卦包之后，则考动爻，变阳为男，变阴为女。若二爻动，则主上爻，三爻动，则主中爻，
      四五爻皆动，则主阴阳属多之爻，六爻动及阴阳等动，则主内卦变爻，或中有子动者，
      竟取子孙变以定男女也。动变之后，卦静则考子孙阳男阴女定之。如或两现，舍其疾而用其不疾。
      如或飞无而伏复空，则以伏神子孙单折而分男女，不可因空破而他求也。」

  编码：六爻位码 b（0..63），bit i = 第 i 爻（0 初…5 上），1 阳 0 阴；动爻掩码 m（同 6 位）。
  三爻卦码（位码）：0坤 1震 2坎 3兑 4艮 5离 6巽 7乾。

  读法声明（文本含糊处，取下列读法入模；证的是该读法下的自洽，非文本真义）：
    R1 一爻动：主该爻；
    R2 二爻动：主上爻（位高者）；
    R3 三爻动：主中爻（升序第二位）；
    R4 四/五爻动：以变阳之爻数与变阴之爻数多者为断（变阳多→男，变阴多→女）；两数相等（等动）转 R5；
    R5 六爻动及等动（四动 2:2）：主内卦（下卦三爻）变爻——取内卦动爻中位高者；内卦无动则取内卦上爻（位 2）；
    R6 「中有子动者，竟取子孙变」：依赖六亲子孙位，本模块以参数 ziSun 承载，不入 nanNv 计算。

  钉死：
  ① 卦包十卦（阴包阳 5＋阳包阴 5）与 YiMaoGuaYan 名单同；包十 / 非包 54（书明列 8，余 46 未列）；
  ② 三法划分：包→法一；非包有动→法二；非包无动→法三（64×64 全枚举，恰落一类）；
  ③ 动变取主：一/二/三动各得单主且唯一（6＋15＋20 全枚举）；四/五/六动无单主，归多数或内卦；
  ④ 六动恒归内卦（变阳＋变阴＝6，不必 3:3）；等动仅四动可能（恰 2:2）；内卦取主位必在 0..2；
  ⑤ 法一、法三与名单/子孙阴阳逐项吻合；法二「变阳为男」与爻位阴阳逐项吻合。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

set_option maxRecDepth 100000

namespace YiMaoTaiChan

/-- 第 i 爻（0 初 … 5 上）：1 阳，0 阴。 -/
def bit (b i : Nat) : Nat := (b / 2 ^ i) % 2

/-- 动爻位（升序）。 -/
def dongList (m : Nat) : List Nat :=
  (List.range 6).filter (fun i => (m / 2 ^ i) % 2 == 1)

def dongCount (m : Nat) : Nat := (dongList m).length

def maskCount (k : Nat) : List Nat := (List.range 64).filter (fun m => dongCount m == k)

/-! ### 法一：卦包 -/

/-- 阴包阳五：坎、大过、小过、咸、恒。 -/
def yinBao : List Nat := [18, 30, 12, 28, 14]

/-- 阳包阴五：离、颐、中孚、益、损。 -/
def yangBao : List Nat := [45, 33, 51, 49, 35]

/-- 书明列非包八：谦、豫、履、小畜、升、萃、无妄、大畜。 -/
def feiBao : List Nat := [4, 8, 59, 55, 6, 24, 57, 39]

def baoAll : List Nat := yinBao ++ yangBao

def isBao (b : Nat) : Bool := baoAll.contains b

theorem bao_ten : baoAll.length == 10 && baoAll.eraseDups.length == 10 := by decide

theorem feiBao_eight : feiBao.length == 8 && feiBao.eraseDups.length == 8 := by decide

theorem bao_disjoint : baoAll.all (fun g => !feiBao.contains g) = true := by decide

theorem feiBao_nonbao : feiBao.all (fun g => !isBao g) = true := by decide

/-- 六十四卦中包卦恰十。 -/
theorem bao_count : ((List.range 64).filter isBao).length == 10 := by decide

/-- 非包五十四。 -/
theorem fei_count : ((List.range 64).filter (fun b => !isBao b)).length == 54 := by decide

/-- 非包五十四中，书只明列八，余四十六未列。 -/
theorem fei_unlisted :
    ((List.range 64).filter (fun b => !isBao b && !feiBao.contains b)).length == 46 := by decide

/-! ### 法二：动变取主 -/

/-- 动爻中位高者（上爻）。 -/
def topYao (m : Nat) : Option Nat := (dongList m).reverse.head?

/-- 动爻中位次第二（三动之中爻）。 -/
def midYao (m : Nat) : Option Nat :=
  match dongList m with
  | [_, b, _] => some b
  | _ => none

/-- 取主（R1–R3）：一爻动主该爻、二爻动主上爻、三爻动主中爻；其余无单主。 -/
def zhuYao (m : Nat) : Option Nat :=
  match dongList m with
  | [] => none
  | [a] => some a
  | [a, b] => some (max a b)
  | [_, b, _] => some b
  | _ => none

theorem zhu_one :
    (maskCount 1).all (fun m => zhuYao m == (dongList m).head?) = true := by decide

theorem zhu_two :
    (maskCount 2).all (fun m => zhuYao m == topYao m) = true := by decide

theorem zhu_three :
    (maskCount 3).all (fun m => zhuYao m == midYao m) = true := by decide

theorem zhu_none :
    (maskCount 0 ++ maskCount 4 ++ maskCount 5 ++ maskCount 6).all
      (fun m => zhuYao m == none) = true := by decide

/-- 动爻数分布：0..6 各 1、6、15、20、15、6、1 种掩码。 -/
theorem mask_counts :
    (maskCount 0).length == 1 && (maskCount 1).length == 6 && (maskCount 2).length == 15 &&
    (maskCount 3).length == 20 && (maskCount 4).length == 15 && (maskCount 5).length == 6 &&
    (maskCount 6).length == 1 := by decide

/-! ### 多数决与内卦取主（R4–R5） -/

/-- 动爻变阳者（原爻为阴）：变阳为男。 -/
def yangBianCount (b m : Nat) : Nat :=
  ((dongList m).filter (fun i => bit b i == 0)).length

/-- 动爻变阴者（原爻为阳）：变阴为女。 -/
def yinBianCount (b m : Nat) : Nat :=
  ((dongList m).filter (fun i => bit b i == 1)).length

/-- 内卦（下卦）动爻。 -/
def neiDong (m : Nat) : List Nat := (dongList m).filter (fun i => i < 3)

/-- 内卦取主：内卦动爻中位高者；内卦无动则取内卦上爻（位 2，读法补）。 -/
def neiZhu (m : Nat) : Nat :=
  match neiDong m with
  | [] => 2
  | l => l.getLast!

theorem neiZhu_lt3 : (List.range 64).all (fun m => neiZhu m < 3) = true := by decide

/-- 六爻全动：变阳数＋变阴数恒为六（多寡随本卦阴阳，不必 3:3）。 -/
theorem liu_dong_sum :
    (List.range 64).all (fun b => yangBianCount b 63 + yinBianCount b 63 == 6) = true := by
  decide

/-- 四动之等动恰为 2:2（五动和为五，必不可等）。 -/
theorem si_deng :
    (List.range 64).all (fun b => (maskCount 4).all
      (fun m => (yangBianCount b m == yinBianCount b m) == (yangBianCount b m == 2))) = true := by
  decide

/-! ### 三法划分与总决策 -/

inductive Fa where
  | guaBao
  | dongBian
  | ziShu
  deriving DecidableEq, BEq

/-- 三法分类：包→卦包；非包有动→动变；非包无动→子属。 -/
def classify (b m : Nat) : Fa :=
  if isBao b then .guaBao else if m == 0 then .ziShu else .dongBian

/-- 六十四卦 × 六十四种动爻，全落三法之一。 -/
theorem sanFa_cover :
    ((List.range 64).flatMap (fun b => (List.range 64).map (fun m => classify b m))).all
      (fun f => f == .guaBao || f == .dongBian || f == .ziShu) = true := by decide

/-- 三法皆有用例（各至少一例）。 -/
theorem sanFa_nonempty :
    classify 18 0 == .guaBao && classify 0 1 == .dongBian && classify 0 0 == .ziShu := by
  decide

/-- 定男女总决策（读法 R1–R5；ziSun = 卦静时子孙爻属阳）。 -/
def nanNv (b m : Nat) (ziSun : Bool) : Bool :=
  if isBao b then yinBao.contains b
  else if m == 0 then ziSun
  else
    let k := dongCount m
    if k == 1 || k == 2 || k == 3 then
      match zhuYao m with
      | some i => bit b i == 0
      | none => false
    else if k == 6 || yangBianCount b m == yinBianCount b m then
      bit b (neiZhu m) == 0
    else
      decide (yangBianCount b m > yinBianCount b m)

/-- 法一：包卦定男女，与动爻无关（64 掩码全枚举）。 -/
theorem nanNv_bao :
    baoAll.all (fun b => (List.range 64).all
      (fun m => nanNv b m true == yinBao.contains b)) = true := by decide

/-- 法三：非包静卦，取子孙阴阳（阳男阴女）。 -/
theorem nanNv_jing :
    ((List.range 64).filter (fun b => !isBao b)).all
      (fun b => nanNv b 0 true == true && nanNv b 0 false == false) = true := by decide

/-- 法二（一、二、三动）：变阳为男、变阴为女，逐卦逐掩码吻合。 -/
theorem nanNv_zhu :
    ((List.range 64).filter (fun b => !isBao b)).all (fun b =>
      (maskCount 1 ++ maskCount 2 ++ maskCount 3).all (fun m =>
        match zhuYao m with
        | some i => nanNv b m true == (bit b i == 0)
        | none => false)) = true := by decide

/-- 法二（四、五动）：多数决；等动转内卦。 -/
theorem nanNv_siWu :
    ((List.range 64).filter (fun b => !isBao b)).all (fun b =>
      (maskCount 4 ++ maskCount 5).all (fun m =>
        if yangBianCount b m != yinBianCount b m then
          nanNv b m true == decide (yangBianCount b m > yinBianCount b m)
        else
          nanNv b m true == (bit b (neiZhu m) == 0))) = true := by decide

/-- 法二（六动）：六爻动径主内卦变爻，不论变阳变阴多寡。 -/
theorem nanNv_liu :
    ((List.range 64).filter (fun b => !isBao b)).all
      (fun b => nanNv b 63 true == (bit b (neiZhu 63) == 0)) = true := by decide

end YiMaoTaiChan
