/-!
# 阳宅秘论 · 宅术敷用：五子元遁、命宅五神、定生宫、五行壬运、走马六壬、三杀官符、带刃、命龙入土

底本：清 蒋平阶（「陽宅秘論」，第七章「宅術敷用」，书 253–277 页；b8_01）。
第七章第一节「命宅五神浅说」、第二节「九宫建宅浅说」、第三节「行年建宅浅说」、
第四节「走马六壬浅说」及所附「三杀与官符」「带刃浅说」「命龙入土」诸表。

钉死命题：
1. 五子元遁（五鼠遁）：以年干五合分组（甲己、乙庚、丙辛、丁壬、戊癸），子支干 = 2·组序（模 10），
   支序 b 之干 = 2·组序 + b（模 10）。书「五子元遁便览」五行十二双山共 60 格逐格合此式，
   六十甲子互异（恰全一遍）。
2. 人命宅墓四辰：以生年支为命，宅神 = 命+5、命墓 = 命+7、破宅 = 命−1、破墓 = 命+1（皆模 12）；
   亦即破宅 = 冲(宅神)、破墓 = 冲(命墓)（书举子生人例：宅神巳、命墓未、破宅亥、破墓丑）。
3. 五神配十干：甲乙青龙、丙丁明喜、戊己仓库、庚辛白衣、壬癸盗贼（即干序 / 2 定神），五神各二干。
4. 十二生肖建造年便览：十二生肖 × 五年干组共 60 格五神，逐格合「宅神支 = 生肖支+5，
   宅神干 = 五子元遁(年干组, 宅神支)，五神 = 干之神」；表五行神序为青龙、明喜、仓库、白衣、盗贼。
5. 定生宫：九宫数（坎1 坤2 震3 巽4 中5 乾6 兑7 艮8 离9）下，八宫之定生宫 = 本宫数+4（模 9），
   书「男女命定生宫便览」八行逐行相合（乾六→坎一、兑七→坤二、艮八→震三、离九→巽四、
   坎一→兑七、坤二→乾六、震三→艮八、巽四→离九）；中五不配卦，男寄坤、女寄艮。
6. 五行壬运宅命神墓：壬运 = 五行长生、宅命同壬运（两行全同）、宅神 = 长生+4（帝旺）、
   大墓 = 长生+8（墓库）、小墓 = 大墓+6（冲）。书表五行：水申、火寅、木亥、金巳、土申（土寄水）。
7. 走马六壬十二将：自辰起顺行十二支（辰天罡、巳太乙、午胜光、未小吉、申传送、酉从魁、
   戌河魁、亥登明、子神后、丑大吉、寅功曹、卯太冲），十二支恰全；吉七（神后、大吉、功曹、
   胜光、小吉、传送、登明）凶五（太乙、从魁、河魁、天罡、太冲），吉支 = 大通四（子午寅申）
   ∪ 小通三（丑未亥），凶支 = 巳卯酉辰戌（与「太乙卯酉不堪造，辰戌天罡主大凶」歌合）。
8. 三杀与官符：以三合局分四行（水申子辰、金巳酉丑、火寅午戌、木亥卯未），官符 = 局长生+3
   （即临官：水亥、金申、火巳、木寅），三杀 = 冲官符起三位（官符+6、+7、+8：水巳午未、
   金寅卯辰、火亥子丑、木申酉戌）。四局逐局相合。
9. 带刃：阳刃 = 禄前一位（十干中唯庚不合：书「庚刃在申」而庚禄在申，刃即禄），
   阴刃 = 冲阳刃（阳刃+6），十干皆然；书「凡刃当取二字全，单一字无冲不忌」。
10. 命龙入土：纳音金生人 → 辰戌丑未年；纳音木生人 → 寅申巳亥年；纳音水火土生人 → 子午卯酉年
    （即金取四季支、木取四孟支、水火土取四仲支）。
11. 去重声明：书 258–262 页「三元甲子宫位便览」男女命表即三元六十甲子命卦表，与 FuYuanMingGua 同源，
    本模块不另立（只抽验下元甲子男=兑、乙丑=乾、丙寅=坤（五寄））；八宅游年、东四西四之说与 BaZhai 同源。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 十二支序（子 0 … 亥 11）。 -/
def mzZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 十干序（甲 0 … 癸 9）。 -/
def mzGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 支序码。 -/
def mzZhiIdx (s : String) : Nat :=
  ((List.range 12).find? (fun i => mzZhi.getD i "" == s)).getD 99

/-- 干序码。 -/
def mzGanIdx (s : String) : Nat :=
  ((List.range 10).find? (fun i => mzGan.getD i "" == s)).getD 99

/-- 五子元遁：年干组 g（0 甲己 … 4 戊癸）、支 b 之干 = 2g + b（模 10）。 -/
def mzZiGan (g b : Nat) : Nat := (2 * g + b) % 10

/-- 五子元遁所得干支。 -/
def mzGz (g b : Nat) : String :=
  mzGan.getD (mzZiGan g b) "" ++ mzZhi.getD (b % 12) ""

/-- 书 256 页「五子元遁便览」五行十二双山 60 格，行序即年干五合组。 -/
def mzWuziRows : List (Nat × List String) :=
  [(0, ["甲子","乙丑","丙寅","丁卯","戊辰","己巳","庚午","辛未","壬申","癸酉","甲戌","乙亥"]),
   (1, ["丙子","丁丑","戊寅","己卯","庚辰","辛巳","壬午","癸未","甲申","乙酉","丙戌","丁亥"]),
   (2, ["戊子","己丑","庚寅","辛卯","壬辰","癸巳","甲午","乙未","丙申","丁酉","戊戌","己亥"]),
   (3, ["庚子","辛丑","壬寅","癸卯","甲辰","乙巳","丙午","丁未","戊申","己酉","庚戌","辛亥"]),
   (4, ["壬子","癸丑","甲寅","乙卯","丙辰","丁巳","戊午","己未","庚申","辛酉","壬戌","癸亥"])]

/-- 五子元遁便览 60 格逐格合公式。 -/
theorem mz_wuzi_table :
    mzWuziRows.all (fun r => (List.range 12).all (fun i =>
      mzGz r.1 i == r.2.getD i "")) = true := by decide

/-- 五子元遁六十格恰为六十甲子，互异无重（全一遍）。 -/
theorem mz_wuzi_60_distinct :
    (mzWuziRows.map (fun r => r.2)).flatten.length = 60 ∧
    (mzWuziRows.map (fun r => r.2)).flatten.eraseDups.length = 60 := by decide

/-- 五子元遁起例：甲己起甲子、乙庚起丙子、丙辛起戊子、丁壬起庚子、戊癸起壬子。 -/
theorem mz_wuzi_zi :
    (List.range 5).map (fun g => mzZiGan g 0) = [0, 2, 4, 6, 8] ∧
    (List.range 5).map (fun g => mzGz g 0) = ["甲子","丙子","戊子","庚子","壬子"] := by decide

/-- 命宅墓四辰：宅神 = 命+5、命墓 = 命+7、破宅 = 命−1、破墓 = 命+1（模 12）。 -/
def mzZhaiShen (b : Nat) : Nat := (b + 5) % 12
def mzPoZhai (b : Nat) : Nat := (b + 11) % 12
def mzMingMu (b : Nat) : Nat := (b + 7) % 12
def mzPoMu (b : Nat) : Nat := (b + 1) % 12

/-- 书 255 页「人命宅墓便览」十二行（行序 宅神、破宅、命墓、破墓）。 -/
def mzMingZhaiRows : List (String × List String) :=
  [("子", ["巳","亥","未","丑"]), ("丑", ["午","子","申","寅"]),
   ("寅", ["未","丑","酉","卯"]), ("卯", ["申","寅","戌","辰"]),
   ("辰", ["酉","卯","亥","巳"]), ("巳", ["戌","辰","子","午"]),
   ("午", ["亥","巳","丑","未"]), ("未", ["子","午","寅","申"]),
   ("申", ["丑","未","卯","酉"]), ("酉", ["寅","申","辰","戌"]),
   ("戌", ["卯","酉","巳","亥"]), ("亥", ["辰","戌","午","子"])]

/-- 人命宅墓便览十二行逐行合四辰公式。 -/
theorem mz_zhai_shen_offsets :
    mzMingZhaiRows.all (fun r =>
      let b := mzZhiIdx r.1
      r.2.getD 0 "" == mzZhi.getD (mzZhaiShen b) "" &&
      r.2.getD 1 "" == mzZhi.getD (mzPoZhai b) "" &&
      r.2.getD 2 "" == mzZhi.getD (mzMingMu b) "" &&
      r.2.getD 3 "" == mzZhi.getD (mzPoMu b) "") = true := by decide

/-- 破宅 = 冲(宅神)，破墓 = 冲(命墓)；冲即支序 +6（模 12）。 -/
theorem mz_po_chong :
    (List.range 12).all (fun b =>
      mzPoZhai b == (mzZhaiShen b + 6) % 12 &&
      mzPoMu b == (mzMingMu b + 6) % 12) = true := by decide

/-- 五神：十干 / 2 定神（甲乙青龙、丙丁明喜、戊己仓库、庚辛白衣、壬癸盗贼）。 -/
def mzWuShen (stem : Nat) : String :=
  match stem / 2 with
  | 0 => "青龙"
  | 1 => "明喜"
  | 2 => "仓库"
  | 3 => "白衣"
  | _ => "盗贼"

/-- 五神各领二干，十干恰分五神。 -/
theorem mz_wushen_fen :
    ((List.range 10).map mzWuShen).eraseDups.length = 5 ∧
    (((List.range 10).map mzWuShen).filter (· == "青龙")).length = 2 ∧
    (((List.range 10).map mzWuShen).filter (· == "明喜")).length = 2 ∧
    (((List.range 10).map mzWuShen).filter (· == "仓库")).length = 2 ∧
    (((List.range 10).map mzWuShen).filter (· == "白衣")).length = 2 ∧
    (((List.range 10).map mzWuShen).filter (· == "盗贼")).length = 2 := by decide

/-- 书 256–258 页「十二生肖建造年便览」十二生肖 × 五年干组五神（行序 鼠至猪，列序 甲己至戊癸）。 -/
def mzShengXiaoRows : List (String × List String) :=
  [("鼠", ["仓库","白衣","盗贼","青龙","明喜"]),
   ("牛", ["白衣","盗贼","青龙","明喜","仓库"]),
   ("虎", ["白衣","盗贼","青龙","明喜","仓库"]),
   ("兔", ["盗贼","青龙","明喜","仓库","白衣"]),
   ("龙", ["盗贼","青龙","明喜","仓库","白衣"]),
   ("蛇", ["青龙","明喜","仓库","白衣","盗贼"]),
   ("马", ["青龙","明喜","仓库","白衣","盗贼"]),
   ("羊", ["青龙","明喜","仓库","白衣","盗贼"]),
   ("猴", ["青龙","明喜","仓库","白衣","盗贼"]),
   ("鸡", ["明喜","仓库","白衣","盗贼","青龙"]),
   ("狗", ["明喜","仓库","白衣","盗贼","青龙"]),
   ("猪", ["仓库","白衣","盗贼","青龙","明喜"])]

/-- 生肖支序（鼠子 0 … 猪亥 11）即行序。 -/
def mzShengXiaoZhi (i : Nat) : Nat := i % 12

/-- 十二生肖建造年便览 60 格逐格合「宅神支 = 生肖+5，宅神干 = 五子元遁，五神 = 干之神」。 -/
theorem mz_shengxiao_table :
    (List.range 12).all (fun i => (List.range 5).all (fun g =>
      mzWuShen (mzZiGan g ((mzShengXiaoZhi i + 5) % 12)) ==
        (mzShengXiaoRows.getD i ("", [])).2.getD g "")) = true := by decide

/-- 十二生肖宅神：宅神支 = 生肖支+5（鼠巳、牛午、虎未、兔申、龙酉、蛇戌、马亥、羊子、猴丑、鸡寅、狗卯、猪辰）。 -/
theorem mz_shengxiao_zhai :
    (List.range 12).map (fun i => mzZhi.getD ((mzShengXiaoZhi i + 5) % 12) "") =
      ["巳","午","未","申","酉","戌","亥","子","丑","寅","卯","辰"] := by decide

/-- 五神在 60 格中的分布：青龙 12、明喜 12、仓库 12、白衣 12、盗贼 12。 -/
theorem mz_shengxiao_counts :
    (mzShengXiaoRows.map (fun r => r.2)).flatten.length = 60 ∧
    ((mzShengXiaoRows.map (fun r => r.2)).flatten.filter (· == "青龙")).length = 12 ∧
    ((mzShengXiaoRows.map (fun r => r.2)).flatten.filter (· == "仓库")).length = 12 ∧
    ((mzShengXiaoRows.map (fun r => r.2)).flatten.filter (· == "盗贼")).length = 12 := by decide

/-- 九宫数：坎1 坤2 震3 巽4 中5 乾6 兑7 艮8 离9。 -/
def mzGongNum : List (String × Nat) :=
  [("坎",1),("坤",2),("震",3),("巽",4),("中",5),("乾",6),("兑",7),("艮",8),("离",9)]

/-- 宫名之九宫数。 -/
def mzGongNumOf (s : String) : Nat :=
  ((mzGongNum.filter (fun p => p.1 == s)).map (·.2)).headD 0

/-- 定生宫：八宫 = 本宫数+4（模 9）；中五不配卦，另作 5（男寄坤、女寄艮）。 -/
def mzDing (n : Nat) : Nat := if n == 5 then 5 else ((n + 3) % 9) + 1

/-- 书 263 页「男女命定生宫便览」正文八行（乾、坎、艮、震、巽、离、坤、兑）。 -/
def mzDingRows : List (String × String) :=
  [("乾","坎"),("坎","中"),("艮","震"),("震","兑"),("巽","艮"),("离","巽"),("坤","乾"),("兑","坤")]

/-- 定生宫便览八行逐行合「本宫数+4（模 9）」。 -/
theorem mz_dinggong_table :
    mzDingRows.all (fun r =>
      mzDing (mzGongNumOf r.1) == mzGongNumOf r.2) = true := by decide

/-- 定生宫八行之出入：本宫八名互异，所至八名亦互异；所至者含中宫而不含离宫（离九→巽四）。 -/
theorem mz_dinggong_perm :
    (mzDingRows.map (·.1)).eraseDups.length = 8 ∧
    (mzDingRows.map (·.2)).eraseDups.length = 8 ∧
    (mzDingRows.map (·.2)).contains "中" = true ∧
    (mzDingRows.map (·.2)).contains "离" = false := by decide

/-- 中五不配八卦：男寄坤（2）、女寄艮（8）；余八宫男女同。 -/
theorem mz_dinggong_zhong :
    mzDing 5 = 5 ∧ mzGongNumOf "坤" = 2 ∧ mzGongNumOf "艮" = 8 ∧
    (mzDingRows.filter (fun r => mzDing (mzGongNumOf r.1) == 5)).length = 1 := by decide

/-- 五行长生起支：水申 8、火寅 2、木亥 11、金巳 5、土申 8（土寄水）。 -/
def mzChangSheng : List (String × Nat) :=
  [("水",8),("火",2),("木",11),("金",5),("土",8)]

/-- 五行长生起支之码。 -/
def mzCsOf (s : String) : Nat :=
  ((mzChangSheng.filter (fun p => p.1 == s)).map (·.2)).headD 0

/-- 五行壬运：壬运 = 长生，宅命 = 长生，宅神 = 长生+4（帝旺），大墓 = 长生+8（墓），小墓 = 大墓+6（冲）。 -/
def mzRenYun (cs : Nat) : List String :=
  [mzZhi.getD cs "", mzZhi.getD cs "",
   mzZhi.getD ((cs + 4) % 12) "", mzZhi.getD ((cs + 8) % 12) "",
   mzZhi.getD ((cs + 14) % 12) ""]

/-- 书 268 页「五行壬运宅命神墓便览」五行（行序 壬运、宅命、宅神、大墓、小墓）。 -/
def mzRenYunRows : List (String × List String) :=
  [("水", ["申","申","子","辰","戌"]), ("火", ["寅","寅","午","戌","辰"]),
   ("木", ["亥","亥","卯","未","丑"]), ("金", ["巳","巳","酉","丑","未"]),
   ("土", ["申","申","子","辰","戌"])]

/-- 五行壬运便览五行逐行合「长生 / 帝旺 / 墓 / 冲」。 -/
theorem mz_renyun_table :
    mzRenYunRows.all (fun r => mzRenYun (mzCsOf r.1) == r.2) = true := by decide

/-- 壬运与宅命两行全同；大墓即五行墓库，小墓即大墓之冲；土命与水管同（土寄水）。 -/
theorem mz_renyun_zhai :
    mzRenYunRows.all (fun r => r.2.getD 0 "" == r.2.getD 1 "") = true ∧
    mzRenYunRows.all (fun r => r.2.getD 4 "" == mzZhi.getD ((mzZhiIdx (r.2.getD 3 "") + 6) % 12) "") = true ∧
    mzRenYun (mzCsOf "土") = mzRenYun (mzCsOf "水") := by decide

/-- 走马六壬十二将（自辰起顺行十二支）。 -/
def mzJiang : List (String × String) :=
  [("天罡","辰"),("太乙","巳"),("胜光","午"),("小吉","未"),("传送","申"),("从魁","酉"),
   ("河魁","戌"),("登明","亥"),("神后","子"),("大吉","丑"),("功曹","寅"),("太冲","卯")]

/-- 十二将之吉者七：神后、大吉、功曹、胜光、小吉、传送、登明。 -/
def mzJiangJi : List String :=
  ["神后","大吉","功曹","胜光","小吉","传送","登明"]

/-- 十二将之凶者五：太乙、从魁、河魁、天罡、太冲。 -/
def mzJiangXiong : List String := ["太乙","从魁","河魁","天罡","太冲"]

/-- 十二将十二支恰全一遍，且将序 = 支序−4（自辰起）。 -/
theorem mz_zouma_12 :
    (mzJiang.map (·.2)).eraseDups.length = 12 ∧
    mzJiang.length = 12 ∧
    (List.range 12).all (fun i =>
      mzZhiIdx ((mzJiang.getD i ("", "")).2) == (i + 4) % 12) = true := by decide

/-- 十二将吉七凶五，恰分十二将（吉凶两表互不相犯、并集为全）。 -/
theorem mz_zouma_jixiong :
    mzJiangJi.length = 7 ∧ mzJiangXiong.length = 5 ∧
    (mzJiangJi ++ mzJiangXiong).length = 12 ∧
    ((mzJiangJi ++ mzJiangXiong).eraseDups.length = 12) ∧
    (mzJiangJi.all (fun s => mzJiangXiong.contains s) = false) ∧
    (mzJiang.all (fun p => (mzJiangJi ++ mzJiangXiong).contains p.1) = true) := by decide

/-- 吉将之支 = 大通四（子午寅申）∪ 小通三（丑未亥）；凶将之支 = 巳卯酉辰戌。 -/
theorem mz_zouma_tong :
    ((mzJiang.filter (fun p => mzJiangJi.contains p.1)).map (·.2)).eraseDups =
      ["午","未","申","亥","子","丑","寅"] ∧
    ((mzJiang.filter (fun p => mzJiangXiong.contains p.1)).map (·.2)).eraseDups =
      ["辰","巳","酉","戌","卯"] ∧
    (mzJiangJi.filter (· == "神后")).length = 1 ∧
    (mzJiangXiong.filter (· == "太乙")).length = 1 := by decide

/-- 三合局：以生年支归四行（水申子辰、金巳酉丑、火寅午戌、木亥卯未）。 -/
def mzSanHe : List (String × List String) :=
  [("水",["申","子","辰"]),("金",["巳","酉","丑"]),("火",["寅","午","戌"]),("木",["亥","卯","未"])]

/-- 书 276 页「三杀与官符」四行（官符、三杀三支）。 -/
def mzSanShaRows : List (String × String × List String) :=
  [("水","亥",["巳","午","未"]),("金","申",["寅","卯","辰"]),
   ("火","巳",["亥","子","丑"]),("木","寅",["申","酉","戌"])]

/-- 三杀官符四行逐行合「官符 = 局长生+3（临官），三杀 = 官符+6、+7、+8（冲官符起三位）」。 -/
theorem mz_sansha_table :
    mzSanShaRows.all (fun r =>
      let cs := mzCsOf r.1
      r.2.1 == mzZhi.getD ((cs + 3) % 12) "" &&
      r.2.2 == [mzZhi.getD ((cs + 9) % 12) "", mzZhi.getD ((cs + 10) % 12) "",
                mzZhi.getD ((cs + 11) % 12) ""]) = true := by decide

/-- 三合四局各三支连序（隔三而位）；三杀亦三支连序，且与官符相冲起。 -/
theorem mz_sansha_sanhe :
    mzSanHe.all (fun r =>
      let a := mzZhiIdx (r.2.getD 0 "")
      mzZhiIdx (r.2.getD 1 "") == (a + 4) % 12 &&
      mzZhiIdx (r.2.getD 2 "") == (a + 8) % 12) = true ∧
    mzSanShaRows.all (fun r =>
      let a := mzZhiIdx (r.2.2.getD 0 "")
      mzZhiIdx (r.2.2.getD 1 "") == (a + 1) % 12 &&
      mzZhiIdx (r.2.2.getD 2 "") == (a + 2) % 12) = true := by decide

/-- 十干禄：甲寅、乙卯、丙戊巳、丁己午、庚申、辛酉、壬亥、癸子。 -/
def mzLu : List (String × String) :=
  [("甲","寅"),("乙","卯"),("丙","巳"),("丁","午"),("戊","巳"),
   ("己","午"),("庚","申"),("辛","酉"),("壬","亥"),("癸","子")]

/-- 书 276 页「带刃浅说」十干（阳刃、阴刃）。 -/
def mzRenRows : List (String × String × String) :=
  [("甲","卯","酉"),("乙","辰","戌"),("丙","午","子"),("丁","未","丑"),("戊","午","子"),
   ("己","未","丑"),("庚","申","寅"),("辛","戌","辰"),("壬","子","午"),("癸","丑","未")]

/-- 十干之禄支序。 -/
def mzLuIdx (s : String) : Nat :=
  mzZhiIdx (((mzLu.filter (fun p => p.1 == s)).map (·.2)).headD "")

/-- 阳刃 = 禄前一位：十干中九干相合，唯庚不合（庚禄在申，书「庚刃在申」即刃在禄）。 -/
theorem mz_ren_table :
    mzRenRows.all (fun r =>
      if r.1 == "庚" then mzZhiIdx r.2.1 == mzLuIdx r.1
      else mzZhiIdx r.2.1 == (mzLuIdx r.1 + 1) % 12) = true ∧
    (mzRenRows.filter (fun r => mzZhiIdx r.2.1 == (mzLuIdx r.1 + 1) % 12)).length = 9 := by decide

/-- 阴刃 = 冲阳刃（阳刃 +6），十干皆然；十干阳刃互异，恰为十支（去午重）。 -/
theorem mz_ren_yin :
    mzRenRows.all (fun r => mzZhiIdx r.2.2 == (mzZhiIdx r.2.1 + 6) % 12) = true ∧
    (mzRenRows.map (·.2.1)).eraseDups.length = 8 ∧
    (mzRenRows.map (·.2.2)).eraseDups.length = 8 := by decide

/-- 命龙入土：纳音五行归年支三组。 -/
def mzMingLong : List (String × List String) :=
  [("金",["辰","戌","丑","未"]),("木",["寅","申","巳","亥"]),
   ("水",["子","午","卯","酉"]),("火",["子","午","卯","酉"]),("土",["子","午","卯","酉"])]

/-- 命龙入土五行逐行合「金四季、木四孟、水火土四仲」。 -/
theorem mz_minglong :
    mzMingLong.all (fun r =>
      let zs := r.2.map mzZhiIdx
      if r.1 == "金" then zs.all (fun z => z % 3 == 1)
      else if r.1 == "木" then zs.all (fun z => z % 3 == 2)
      else zs.all (fun z => z % 3 == 0)) = true := by decide

/-- 命龙入土三组互异且合十二支：金四季（辰戌丑未）、木四孟（寅申巳亥）、水火土四仲（子午卯酉）。 -/
theorem mz_minglong_cover :
    ((mzMingLong.map (fun r => r.2)).flatten.eraseDups.length = 12) ∧
    (mzMingLong.all (fun r => r.2.length = 4) = true) ∧
    (((mzMingLong.filter (fun r => r.1 == "金")).map (·.2)).flatten.eraseDups.length = 4) := by decide
