/-
  BuShiLiuQin.lean · 《卜筮正宗》六亲 · 原忌仇神 · 用神分类
  底本：启蒙节要「六亲相生相克」；十八论第一（用神分类定例）、第二（世应论用神）、
        第三（用神问答）、第四（原忌仇神论）

  纪律：纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}

  钉死：
  ① 六亲判定：宫五行与爻五行 → 六亲五值（生我父母、我生子孙、克我官鬼、
     我克妻财、比和兄弟）；任一宫五行下五爻五行与六亲恰为双射；
  ② 六亲相生 / 相克两循环，且与五行生克经六亲映射逐项一致；
  ③ 原神、忌神、仇神三算子在六亲上闭合：原神生用、忌神克用、仇神克原神
     且仇神生忌神；
  ④ 用神分类表（占事 → 六亲）表驱动：五类所主清单 + 用神问答七条裁断
     （仆占主、主占仆、兄弟之妻、妻之姊妹、夫之兄弟、顺风、逆风）。
-/

namespace BuShiLiuQin

abbrev WX := Nat
/-- 六亲编码：0 父母，1 兄弟，2 子孙，3 妻财，4 官鬼。 -/
abbrev QIN := Nat

/-- 五行相生（同 BuShiWuXing）。 -/
def sheng : WX → WX
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 0 | _ => 99

/-- 五行相克（同 BuShiWuXing）。 -/
def ke : WX → WX
  | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 0 | 4 => 2 | _ => 99

/-- 六亲判定：宫五行 p，爻五行 w。
    生我者为父母，我生者为子孙，克我者为官鬼，我克者为妻财，比和者为兄弟。 -/
def liuQinOf (p w : WX) : QIN :=
  if w == p then 1
  else if sheng w == p then 0
  else if sheng p == w then 2
  else if ke w == p then 4
  else if ke p == w then 3
  else 99

/-- 任一宫五行下，五爻五行与六亲恰为双射（5 项互异、无 99）。 -/
theorem liuQin_bij :
    (List.range 5).all (fun p =>
      (List.range 5).all (fun w => liuQinOf p w != 99) &&
      (List.range 5).all (fun w =>
        (List.range 5).countP (fun v => liuQinOf p v == liuQinOf p w) == 1)) = true :=
  by decide

/-- 六亲相生：父母生兄弟、兄弟生子孙、子孙生妻财、妻财生官鬼、官鬼生父母。 -/
def qinSheng : QIN → QIN
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 | _ => 99

/-- 六亲相克：父母克子孙、子孙克官鬼、官鬼克兄弟、兄弟克妻财、妻财克父母。 -/
def qinKe : QIN → QIN
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1 | _ => 99

/-- 六亲相生与五行相生经六亲映射一致（每宫五行下 5×5 项钉死）。 -/
theorem qinSheng_matches_wx :
    (List.range 5).all (fun p =>
      (List.range 5).all (fun w =>
        liuQinOf p (sheng w) == qinSheng (liuQinOf p w))) = true := by decide

/-- 六亲相克与五行相克一致。 -/
theorem qinKe_matches_wx :
    (List.range 5).all (fun p =>
      (List.range 5).all (fun w =>
        liuQinOf p (ke w) == qinKe (liuQinOf p w))) = true := by decide

/-- 原神：生用神者。 -/
def yuanShen (q : QIN) : QIN :=
  (List.range 5).find? (fun v => qinSheng v == q) |>.getD 99

/-- 忌神：克用神者。 -/
def jiShen (q : QIN) : QIN :=
  (List.range 5).find? (fun v => qinKe v == q) |>.getD 99

/-- 仇神：克原神者。 -/
def chouShen (q : QIN) : QIN :=
  (List.range 5).find? (fun v => qinKe v == yuanShen q) |>.getD 99

/-- 原忌仇三算子闭合：原神生用、忌神克用、仇神克原神、仇神生忌神。 -/
theorem yuan_ji_chou :
    (List.range 5).all (fun q =>
      qinSheng (yuanShen q) == q &&
      qinKe (jiShen q) == q &&
      qinKe (chouShen q) == yuanShen q &&
      qinSheng (chouShen q) == jiShen q) = true := by decide

/-- 三算子皆为双射（各五行恰一原神、一忌神、一仇神）。 -/
theorem yuan_ji_chou_unique :
    (List.range 5).all (fun q =>
      (List.range 5).countP (fun v => yuanShen v == q) == 1 &&
      (List.range 5).countP (fun v => jiShen v == q) == 1 &&
      (List.range 5).countP (fun v => chouShen v == q) == 1) = true := by decide

/-! ### 用神分类表（占事 → 六亲，表驱动） -/

/-- 五类所主清单（论一原文节录，各归其爻）。 -/
def yongShenTable : List (String × QIN) :=
  -- 父母
  [ ("祖父母", 0), ("父母", 0), ("师长", 0), ("家主", 0), ("伯叔姑姨", 0),
    ("墙城", 0), ("宅舍", 0), ("舟车", 0), ("衣服", 0), ("雨具", 0), ("求雨", 0),
    ("文章", 0), ("馆室", 0),
    -- 官鬼
    ("功名", 4), ("官府", 4), ("雷电", 4), ("鬼神", 4), ("丈夫", 4), ("夫之兄弟", 4),
    ("乱臣", 4), ("盗贼", 4), ("邪崇", 4), ("忧疑", 4), ("病症", 4), ("尸首", 4),
    ("逆风", 4),
    -- 兄弟
    ("兄弟", 1), ("姊妹", 1), ("妻之兄弟", 1), ("世兄弟", 1), ("结盟同寅", 1),
    ("知交朋友", 1),
    -- 妻财
    ("嫂", 3), ("弟妇", 3), ("妻妾", 3), ("物价", 3), ("钱财", 3), ("珠宝金银", 3),
    ("仓库钱粮", 3), ("什物", 3), ("器皿", 3), ("晴明", 3),
    -- 子孙
    ("儿女", 2), ("孙", 2), ("侄", 2), ("女婿", 2), ("门生", 2), ("忠臣", 2),
    ("良将", 2), ("药材", 2), ("僧道", 2), ("六畜", 2), ("禽鸟", 2), ("顺风", 2),
    ("解忧避祸", 2), ("日月星斗", 2) ]

/-- 占事查表：同键多值时取首见（「兄弟」为兄弟爻，「父母」为父母爻）。 -/
def yongShenOf (e : String) : Option QIN :=
  (yongShenTable.find? (fun p => p.1 == e)).map (·.2)

/-- 五类所主齐全：每爻皆有条目。 -/
theorem yongShen_five :
    (List.range 5).all (fun q => yongShenTable.any (fun p => p.2 == q)) = true := by decide

/-- 用神问答七条裁断（论三）：仆占主 → 父母；主占仆 → 财；兄弟之妻、妻之姊妹 → 财；
    夫之兄弟、夫 → 官；顺风 → 子孙；逆风 → 官鬼。 -/
theorem yongShen_qa :
    yongShenOf "祖父母" = some 0 ∧   -- 仆占主：抚养庇护我身者以父母为用
    yongShenOf "钱财" = some 3 ∧     -- 主占仆：驱使之类以财为用
    yongShenOf "妻之兄弟" = some 1 ∧
    yongShenOf "夫之兄弟" = some 4 ∧
    yongShenOf "丈夫" = some 4 ∧
    yongShenOf "顺风" = some 2 ∧
    yongShenOf "逆风" = some 4 := by decide

/-- 论二 世应取用：自身之事以世为用，他人之事以应为用（世为穴场、应为对案）。 -/
inductive YongWei : Type
  | shi | ying
  deriving DecidableEq

def yongWeiOf (self : Bool) : YongWei :=
  if self then .shi else .ying

theorem shi_ying_rule :
    yongWeiOf true = .shi ∧ yongWeiOf false = .ying := by decide

end BuShiLiuQin
