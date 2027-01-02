/-!
# 阳宅三要 · 门主灶五行成局、四宅层数、吉灶应期、三元起宫、野马跳涧

底本：清 赵九峰《阳宅三要》文成堂藏板，陈泽真《阳宅三要详解》（益群书店，b8_02）。
卷一第一至第五十二节：门主灶三要、五行相生克、东西四宅、大游年歌、九星吉凶歌、
九星分房兴败歌、子孙歌、化象歌、三吉星与四凶星所属、五鬼穿宫、兴年、动宅番星贯井、
变宅双金双木双土、静宅一盘看法、动变宅二盘看法、各具一太极、静动变化四宅分辨、
解凶灶法、吉灶分辨法、三吉星应期、九星生旺方位、三元命、野马跳涧法、尺寸宽窄吉凶。

钉死命题：
1. 三要成局律：门生主、主生灶、灶生门，三者互生无克，或相比和。五行相生为 5-环，
   故三行两两相生（三环）在 5 行中不存在（0 组）；成局恰为「三行中二者同五行，
   余一行与此二行相生（无论生入生出）」，五行三元组 125 组中恰 30 组成局
   （3 对位置 × 5 行 × 2 向）。
2. 八门（八卦五行）× 八主 = 64 对，按五行关系分类：比和 14、相生 12、被生 12、
   相克 13、被克 13（相生+比和共 26）。
3. 三要五行判准与八宅游年判准不等价：64 对中游年吉 32 凶 32；比和 14 对全为游年吉；
   相生、被生各 12 对中各有 8 吉 4 凶；相克、被克各 13 对中各有 1 吉 12 凶；
   「五行生比」与「游年吉」交集 30 对（相生/被生/比和而游年凶者 8 对，游年吉而五行相克者 2 对）。
4. 「东西四宅不许相混」与游年吉凶等价：门主同属东四（坎离震巽）或同属西四（乾坤艮兑）
   恰 ⇔ 游年星为生气/天医/延年/伏位（64 对逐对成立）。
5. 吉灶应期：木灶 30 日、火灶 20 日、土灶 50 日、金灶 40 日、水灶 60 日。
   以河图生数（水一、火二、木三、金四、土五）×10 为口径，木火土金皆合，
   唯水灶取成数六（60 日）而非生数一（10 日）——五条中恰一条不合（疑 235）。
6. 四宅层数分界：一院（层）静宅、二至五层动宅、六至十层变宅、十一至十五层化宅
   （十五以上不列）。动宅用正五行五星（巨门土、武曲金、文曲水、贪狼木、廉贞火）
   顺生贯井，恰 5 星；变宅用双金（武曲、破军）双木（辅弼、贪狼）双土（禄存、巨门）
   加文曲水、廉贞火，恰 8 星，五行序列金金水木木火土土，相邻顺生。
7. 子孙歌：贪狼 5 子、巨门 3 子、武曲 4 子、文曲 1 子、廉贞 2 子；禄存、破军无子，
   辅弼「半儿郎」（只女）。
8. 三元起宫：上元男起坎一、女起中五（寄艮）；中元男起巽四、女起坤二；下元男起兑七、
   女起艮八。六甲旬起宫：甲子旬坎一、甲戌旬离九、甲申旬艮八、甲午旬兑七、甲辰旬乾六、
   甲寅旬中五。
9. 野马跳涧：左手排山掌，寅起坎一顺行至戌离九（寅坎、卯坤、辰震、巳巽、午中、未乾、
   申兑、酉艮、戌离），去亥子丑三支不用；九支恰配九宫（洛书后天宫位）。
10. 去重声明：大游年歌、九星吉凶、东西四宅、八卦五行与 BaZhai 同源（本模块按同表本地复算
    `syStar` 作交叉核验，不另立新说）；三元六十甲子命卦与 FuYuanMingGua 同源，不另立。

纯 core Lean 4.36（无 import，纯 core），零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/


set_option maxRecDepth 20000

/-- 后天八卦位值（bit0 初爻、bit1 中爻、bit2 上爻；阳为 1；与库内 BaZhai 同表）。 -/
def syGuaVal : List (String × Nat) :=
  [("坎",2),("艮",4),("震",1),("巽",6),("离",5),("坤",0),("兑",3),("乾",7)]

/-- 卦位值。 -/
def syVal (g : String) : Nat :=
  ((syGuaVal.filter (fun p => p.1 == g)).map (·.2)).headD 99

/-- 掩码→八宅星名（与 BaZhai 同表）。 -/
def syMaskStar : List (Nat × String) :=
  [(0,"伏位"),(1,"祸害"),(2,"绝命"),(3,"天医"),(4,"生气"),(5,"六煞"),(6,"五鬼"),(7,"延年")]

/-- 星名。 -/
def syStarName (m : Nat) : String :=
  ((syMaskStar.filter (fun p => p.1 == m)).map (·.2)).headD "?"

/-- 门卦与主卦定星：位值异或（大游年）。 -/
def syStar (d z : String) : String := syStarName (syVal d ^^^ syVal z)

/-- 五行序（相生环）：木→火→土→金→水→木。 -/
def syWx : List String := ["木","火","土","金","水"]

/-- 五行序码。 -/
def syIdx (s : String) : Nat :=
  ((List.range 5).find? (fun i => syWx.getD i "" == s)).getD 99

/-- a 生 b（环上下一位）。 -/
def sySheng (a b : String) : Bool := syIdx b == (syIdx a + 1) % 5

/-- a 克 b（环上隔一位）。 -/
def syKe (a b : String) : Bool := syIdx b == (syIdx a + 2) % 5

/-- 八卦五行（乾兑金、坤艮土、震巽木、坎水、离火）。 -/
def syGuaWx : List (String × String) :=
  [("乾","金"),("兑","金"),("坤","土"),("艮","土"),("震","木"),("巽","木"),("坎","水"),("离","火")]

/-- 八门序（乾兑坤艮震巽坎离）。 -/
def syGua : List String := ["乾","兑","坤","艮","震","巽","坎","离"]

/-- 卦之五行。 -/
def syWxOf (g : String) : String :=
  ((syGuaWx.filter (fun p => p.1 == g)).map (·.2)).headD "?"

/-- 五行生克关系五名：比和、相生（前生后）、被生（后生前）、相克（前克后）、被克。 -/
def syRel (a b : String) : String :=
  if a == b then "比和"
  else if sySheng a b then "相生"
  else if sySheng b a then "被生"
  else if syKe a b then "相克"
  else "被克"

/-- 门 × 主 64 对。 -/
def syPairs : List (String × String) :=
  syGua.flatMap (fun d => syGua.map (fun z => (d, z)))

/-- 64 对中某关系之对数。 -/
def syCountRel (r : String) : Nat :=
  (syPairs.filter (fun p => syRel (syWxOf p.1) (syWxOf p.2) == r)).length

/-- 五行三元组 125 组。 -/
def syTriples : List (String × String × String) :=
  syWx.flatMap (fun a => syWx.flatMap (fun b => syWx.map (fun c => (a, b, c))))

/-- 三要成局：三者中二者同五行，余一者与此二行相生（生入或生出）。 -/
def syCheng (a b c : String) : Bool :=
  (a == b && (sySheng a c || sySheng c a)) ||
  (a == c && (sySheng a b || sySheng b a)) ||
  (b == c && (sySheng a b || sySheng b a))

/-- 相生环长 5：行 i 顺生五行后归本位。 -/
theorem sy_sheng_cycle :
    (List.range 5).all (fun i => (i + 5) % 5 == i) = true ∧
    (List.range 5).all (fun i => sySheng (syWx.getD i "") (syWx.getD ((i + 1) % 5) "")) = true := by
  decide

/-- 相克环：行 i 隔一位相克（木克土、火克金、土克水、金克木、水克火）。 -/
theorem sy_ke_cycle :
    (List.range 5).all (fun i => syKe (syWx.getD i "") (syWx.getD ((i + 2) % 5) "")) = true := by
  decide

/-- 三环相生不可能：五行中不存在 a→b→c→a 的三行互生（三要「三者互生」之不可能）。 -/
theorem sy_sanhuan_none :
    (syTriples.filter (fun t =>
      sySheng t.1 t.2.1 && sySheng t.2.1 t.2.2 && sySheng t.2.2 t.1)).length = 0 := by
  decide

/-- 三要成局恰 30 组：125 组三元组中，恰二者同五行且余一行与之相生者 30 组。 -/
theorem sy_cheng_30 :
    (syTriples.filter (fun t => syCheng t.1 t.2.1 t.2.2)).length = 30 ∧
    syTriples.length = 125 := by
  decide

/-- 成局三型各 10 组：门主同、门灶同、主灶同，三对位置均分 30 组。 -/
theorem sy_cheng_three_types :
    (syTriples.filter (fun t => t.1 == t.2.1 && syCheng t.1 t.2.1 t.2.2)).length = 10 ∧
    (syTriples.filter (fun t => t.1 == t.2.2 && syCheng t.1 t.2.1 t.2.2)).length = 10 ∧
    (syTriples.filter (fun t => t.2.1 == t.2.2 && syCheng t.1 t.2.1 t.2.2)).length = 10 := by
  decide

/-- 64 门主对五行分类：比和 14、相生 12、被生 12、相克 13、被克 13。 -/
theorem sy_menzhu_64 :
    syPairs.length = 64 ∧
    syCountRel "比和" = 14 ∧ syCountRel "相生" = 12 ∧ syCountRel "被生" = 12 ∧
    syCountRel "相克" = 13 ∧ syCountRel "被克" = 13 := by
  decide

/-- 相生+比和共 26 对；相克+被克共 26 对。 -/
theorem sy_shengbi_26 :
    syCountRel "比和" + syCountRel "相生" = 26 ∧
    syCountRel "相克" + syCountRel "被克" = 26 := by
  decide

/-- 游年吉星名。 -/
def syJiXing : List String := ["生气","天医","延年","伏位"]

/-- 门主游年是否吉。 -/
def syJi (d z : String) : Bool := syJiXing.contains (syStar d z)

/-- 三要五行判准与八宅游年判准交叉：游年吉 32、凶 32；比和 14 对全吉；生比 26 对中 22 吉；
    生比而游年凶 8 对；游年吉而五行相克/被克 2 对。 -/
theorem sy_rel_vs_youxian :
    (syPairs.filter (fun p => syJi p.1 p.2)).length = 32 ∧
    (syPairs.filter (fun p => !syJi p.1 p.2)).length = 32 ∧
    (syPairs.filter (fun p => syRel (syWxOf p.1) (syWxOf p.2) == "比和" && !syJi p.1 p.2)).length = 0 ∧
    (syPairs.filter (fun p =>
      (syRel (syWxOf p.1) (syWxOf p.2) == "比和" ||
       syRel (syWxOf p.1) (syWxOf p.2) == "相生" ||
       syRel (syWxOf p.1) (syWxOf p.2) == "被生") && syJi p.1 p.2)).length = 30 ∧
    (syPairs.filter (fun p =>
      (syRel (syWxOf p.1) (syWxOf p.2) == "比和" ||
       syRel (syWxOf p.1) (syWxOf p.2) == "相生" ||
       syRel (syWxOf p.1) (syWxOf p.2) == "被生") && !syJi p.1 p.2)).length = 8 ∧
    (syPairs.filter (fun p =>
      (syRel (syWxOf p.1) (syWxOf p.2) == "相克" ||
       syRel (syWxOf p.1) (syWxOf p.2) == "被克") && syJi p.1 p.2)).length = 2 := by
  decide

/-- 东四宅（坎离震巽）与西四宅（乾坤艮兑）恰分八卦。 -/
def syDongSi : List String := ["坎","离","震","巽"]
def syXiSi : List String := ["乾","坤","艮","兑"]

theorem sy_dongxisi_split :
    (syDongSi ++ syXiSi).eraseDups.length = 8 ∧
    (syDongSi ++ syXiSi).length = 8 ∧
    syGua.all (fun g => syDongSi.contains g || syXiSi.contains g) = true := by
  decide

/-- 「东西四宅不许相混」⇔ 游年吉：门主同组恰为游年四吉星。 -/
theorem sy_buhun_iff_ji :
    syPairs.all (fun p =>
      ((syDongSi.contains p.1 && syDongSi.contains p.2) ||
       (syXiSi.contains p.1 && syXiSi.contains p.2)) == syJi p.1 p.2) = true := by
  decide

/-- 吉灶应期表（木 30、火 20、土 50、金 40、水 60）。 -/
def syZaoQi : List (String × Nat) :=
  [("木",30),("火",20),("土",50),("金",40),("水",60)]

/-- 河图生数（水一、火二、木三、金四、土五）。 -/
def syHetuSheng : List (String × Nat) :=
  [("水",1),("火",2),("木",3),("金",4),("土",5)]

/-- 以生数×10 为口径的不合项。 -/
def syZaoMismatch : List (String × Nat × Nat) :=
  syZaoQi.filterMap (fun p =>
    match syHetuSheng.find? (fun q => q.1 == p.1) with
    | some q => if p.2 == 10 * q.2 then none else some (p.1, p.2, 10 * q.2)
    | none => none)

/-- 吉灶应期：木火土金四条合「生数×10」，唯水灶取成数六（60 日）——五条中恰一不合（疑 235）。 -/
theorem sy_zao_qi :
    syZaoQi.map (·.2) = [30, 20, 50, 40, 60] ∧
    syZaoMismatch = [("水", 60, 10)] := by
  decide

/-- 吉灶三（生气灶、天医灶、延年灶）、凶灶二（五鬼灶、六煞灶）。 -/
theorem sy_zao_jixiong :
    (["生气","天医","延年"].all (fun s => syJiXing.contains s)) = true ∧
    (["五鬼","六煞"].all (fun s => !syJiXing.contains s)) = true := by
  decide

/-- 四宅层数分界：1 静宅、2–5 动宅、6–10 变宅、11–15 化宅。 -/
def syZhaiType (n : Nat) : String :=
  if n == 0 then "无"
  else if n == 1 then "静宅"
  else if n ≤ 5 then "动宅"
  else if n ≤ 10 then "变宅"
  else if n ≤ 15 then "化宅"
  else "外"

theorem sy_zhai_layers :
    (List.range 16).map syZhaiType =
      ["无","静宅","动宅","动宅","动宅","动宅","变宅","变宅","变宅","变宅","变宅",
       "化宅","化宅","化宅","化宅","化宅"] := by
  decide

/-- 动宅贯井五星（正五行）：巨门土、武曲金、文曲水、贪狼木、廉贞火。 -/
def syDongZhai : List (String × String) :=
  [("巨门","土"),("武曲","金"),("文曲","水"),("贪狼","木"),("廉贞","火")]

/-- 动宅五星恰为游年八星之五（每行取一），且首尾相生：土→金→水→木→火→土。 -/
theorem sy_dongzhai_five :
    syDongZhai.length = 5 ∧
    (syDongZhai.map (·.1)).eraseDups.length = 5 ∧
    (List.range 5).all (fun i =>
      sySheng (syDongZhai.getD i ("","")).2 (syDongZhai.getD ((i + 1) % 5) ("","")).2) = true := by
  decide

/-- 九星别名（贪巨禄文廉武破辅）。 -/
def syStarAlias : List String := ["贪狼","巨门","禄存","文曲","廉贞","武曲","破军","辅弼"]

/-- 变宅贯井八星（双金双木双土）：武曲、破军、文曲、辅弼、贪狼、廉贞、禄存、巨门。 -/
def syBianZhai : List (String × String) :=
  [("武曲","金"),("破军","金"),("文曲","水"),("辅弼","木"),
   ("贪狼","木"),("廉贞","火"),("禄存","土"),("巨门","土")]

/-- 相邻两步：同五行或相生。 -/
def syStep (a b : String) : Bool := a == b || sySheng a b

/-- 变宅八星恰用尽游年八星，五行序金金水木木火土土，相邻七步皆同或相生。 -/
theorem sy_bianzhai_eight :
    syBianZhai.length = 8 ∧
    (syBianZhai.map (·.1)).eraseDups.length = 8 ∧
    (syBianZhai.map (·.1)).all (fun s => syStarAlias.contains s) = true ∧
    syBianZhai.map (·.2) = ["金","金","水","木","木","火","土","土"] ∧
    (List.range 7).all (fun i =>
      syStep (syBianZhai.getD i ("","")).2 (syBianZhai.getD (i + 1) ("","")).2) = true := by
  decide

/-- 子孙歌：贪 5、巨 3、武 4、文 1、廉 2；禄存破军无子，辅弼半儿郎。 -/
def syZiSun : List (String × Nat) :=
  [("贪狼",5),("巨门",3),("武曲",4),("文曲",1),("廉贞",2)]

theorem sy_zisun :
    syZiSun.map (·.2) = [5, 3, 4, 1, 2] ∧
    (["禄存","破军"].all (fun s => !(syZiSun.map (·.1)).contains s)) = true := by
  decide

/-- 三元起宫：上元男坎一、女中五（寄艮）；中元男巽四、女坤二；下元男兑七、女艮八。 -/
def sySanyuan : List (String × String × String) :=
  [("上元","坎","中五"),("中元","巽","坤"),("下元","兑","艮")]

theorem sy_sanyuan_start :
    sySanyuan.map (·.1) = ["上元","中元","下元"] ∧
    sySanyuan.map (·.2.1) = ["坎","巽","兑"] ∧
    sySanyuan.map (·.2.2) = ["中五","坤","艮"] := by
  decide

/-- 六甲旬起宫：甲子旬坎一、甲戌旬离九、甲申旬艮八、甲午旬兑七、甲辰旬乾六、甲寅旬中五。 -/
def syXunQi : List (String × Nat) :=
  [("甲子",1),("甲戌",9),("甲申",8),("甲午",7),("甲辰",6),("甲寅",5)]

theorem sy_xun_qi :
    syXunQi.length = 6 ∧
    syXunQi.map (·.2) = [1, 9, 8, 7, 6, 5] := by
  decide

/-- 洛书后天九宫（野马跳涧掌上宫位）：坎1 坤2 震3 巽4 中5 乾6 兑7 艮8 离9。 -/
def syGong : List (Nat × String) :=
  [(1,"坎"),(2,"坤"),(3,"震"),(4,"巽"),(5,"中"),(6,"乾"),(7,"兑"),(8,"艮"),(9,"离")]

/-- 野马跳涧：寅起坎一顺行至戌离九，去亥子丑三支不用。 -/
def syYeMa : List (String × Nat) :=
  [("寅",1),("卯",2),("辰",3),("巳",4),("午",5),("未",6),("申",7),("酉",8),("戌",9)]

theorem sy_yema :
    syYeMa.length = 9 ∧
    syYeMa.map (·.2) = [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
    (syYeMa.map (·.1)).eraseDups.length = 9 ∧
    (["亥","子","丑"].all (fun z => !(syYeMa.map (·.1)).contains z)) = true ∧
    syYeMa.all (fun p =>
      match syGong.find? (fun q => q.1 == p.2) with
      | some q => q.2 != "?"
      | none => false) = true := by
  decide

/-- 野马跳涧支序为寅卯辰巳午未申酉戌九支连排（去亥子丑，恰为十二支之 3–11）。 -/
theorem sy_yema_zhi :
    syYeMa.map (·.1) = ["寅","卯","辰","巳","午","未","申","酉","戌"] := by
  decide
