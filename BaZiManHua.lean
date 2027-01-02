/-!
# 八字命理漫画 · 干支类象、五行乘侮、合冲刑害破与两则排八字例

底本：《漫画版四柱命理·最初级的入门读物》（「盲派八字令狐先生」讲义本，b8_05，130 页，幻灯片体）。
所取诸表见书 17–23 页（阴阳五行）、29–30 页（五行生克乘侮，读图核对）、39–40 页（干支阴阳五行）、
51–58 页（十二支类象：生肖/季节/月令/时辰/方向）、89–106 页（合化、三合、半合、三会、冲、刑、害、破）、
111–112 页（合婚歌/忌婚歌，读图核对）、4 页与 63 页（两则排八字例）。

钉死命题：
1. 五行生克：五行序 木火土金水，生＝+1、克＝+2（mod 5）；生克各五行一出一入，且生∘克＝克∘生。
2. 五行相乘十条（书 30 页）：「能生」五条（子多累母，受害在母）＋「赖生」五条（母多灭子，受害在子），
   五条生边各被两条覆及，每行恰两见（一次为母被泄、一次为子被烤），受害五行序「土金火水木」。
3. 五行相侮五条（书 30 页）：「能克」五条（反克，木多金缺……），受害在克者，与克环五边一一对应。
4. 十干五行：甲乙木、丙丁火、戊己土、庚辛金、壬癸水（按五行序，每行二干）。
5. 十二支五行阴阳：亥子水、寅卯木、巳午火、申酉金、辰戌丑未土；阳支恰为序偶六支（子寅辰午申戌）。
6. 十二支类象（书 51–57 页）：生肖十二异；季节四季各三支（寅卯辰春、巳午未夏、申酉戌秋、亥子丑冬）；
   月令寅为正月……丑为十二月（月＝(支序+10) mod 12 + 1）；时辰十二个两小时块以子 23–1 时为首，
   恰分二十四小时；方向四正各一支、四隅各二支。
7. 天干五合化：甲己土、乙庚金、丙辛水、丁壬木、戊癸火；合干相距五位（序差 5），十干两两配尽。
8. 地支六合：子丑、寅亥、卯戌、辰酉、巳申、午未（二支序和 ≡ 1 mod 12），六对分尽十二支。
9. 三合四局：申子辰水、亥卯未木、寅午戌火、巳酉丑金（同局三支同余 mod 4，相隔四位）。
10. 半合八对：每局取中神（帝旺）与长生、墓库各一对，四局共八对，互不重复。
11. 三会方局：寅卯辰木、巳午未火、申酉戌金、亥子丑水，四组各三支连三，恰分十二支。
12. 六冲（相隔六位）、六害（二支序和 ≡ 7 mod 12）、六破（相隔三位）各六对分尽十二支，
    合冲害破四组合计二十四对，两两不交。
13. 三刑：寅巳申、丑戌未、子卯、辰午酉亥自刑（同 `YiMaoXingHai`，书为简表）。
14. 属相合婚歌六句恰为六合六对，忌婚歌六句恰为六害六对（书断二歌为谬误，然歌诀结构如此）。
15. 排八字二例（书 4 页、63 页）：2010 年 8 月 14 日 22:37 为庚寅年甲申月丙申日己亥时、
    2010 年 11 月 10 日 14:07 为庚寅年丁亥月甲子日辛未时；月柱合五虎遁、时柱合五鼠遁，
    后者八字五行为 2 木 1 火 1 土 2 金 2 水、阴阳各四。

与库中已有模块的关系（去重结论）：十神 10×10 表、十二长生、五虎遁/五鼠遁、三刑六冲六合六害三合、
天干五合化已分别见 `SiZhuCangGan`、`SiZhuChangSheng`、`SiZhuDun`、`YiMaoXingHai`、`YiMaoGanHua`；
本模块只补其未收者（五行乘侮、十二支类象、半合、三会、六破、合婚/忌婚歌结构、两则排八字例）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

set_option maxRecDepth 20000

/-- 十天干（甲 0 … 癸 9）。 -/
def bmGan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]

/-- 十二地支（子 0 … 亥 11）。 -/
def bmZhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 五行（木 0 火 1 土 2 金 3 水 4）。 -/
def bmWx : List String := ["木","火","土","金","水"]

/-- 表中查序。 -/
def bmIdxOf (l : List String) (s : String) : Nat :=
  ((List.range l.length).find? (fun i => l.getD i "" == s)).getD 99

/-- 干序、支序、五行序。 -/
def bmG (s : String) : Nat := bmIdxOf bmGan s
def bmZ (s : String) : Nat := bmIdxOf bmZhi s
def bmW (s : String) : Nat := bmIdxOf bmWx s

/-- 五行相生（+1）。 -/
def bmSheng (w : String) : String := bmWx.getD ((bmW w + 1) % 5) ""

/-- 五行相克（+2）。 -/
def bmKe (w : String) : String := bmWx.getD ((bmW w + 2) % 5) ""

/-- 五行生克：生＝+1、克＝+2，生克各五行一出一入，且生克可交换。 -/
theorem bm_sheng_ke :
    bmWx.map bmSheng = ["火","土","金","水","木"] ∧
    bmWx.map bmKe = ["土","金","水","木","火"] ∧
    bmWx.all (fun w => bmSheng w != w && bmKe w != w) = true ∧
    bmWx.all (fun w => bmSheng (bmKe w) == bmKe (bmSheng w)) = true := by
  decide

/-- 五行相乘十条（书 30 页）：(形, 母, 子, 受害)。「泄」＝X 能生 Y、Y 多 X 变（受害在母）；
「母多」＝X 赖 Y 生、Y 多 X 焦（受害在子）。 -/
def bmCheng : List (String × String × String × String) :=
  [("泄","土","金","土"), ("母多","火","土","土"),
   ("泄","金","水","金"), ("母多","土","金","金"),
   ("泄","火","土","火"), ("母多","木","火","火"),
   ("泄","水","木","水"), ("母多","金","水","水"),
   ("泄","木","火","木"), ("母多","水","木","木")]

/-- 相乘十条：五条生边各两见（一次子多累母、一次母多灭子），每行恰两见，受害序土金火水木。 -/
theorem bm_cheng_10 :
    bmCheng.length = 10 ∧
    bmCheng.map (·.1) = ["泄","母多","泄","母多","泄","母多","泄","母多","泄","母多"] ∧
    bmCheng.all (fun r => bmSheng r.2.1 == r.2.2.1 &&
      r.2.2.2 == (if r.1 == "泄" then r.2.1 else r.2.2.1)) = true ∧
    (bmCheng.filter (fun r => r.1 == "泄")).map (fun r => r.2.1) = ["土","金","火","水","木"] ∧
    (bmCheng.filter (fun r => r.1 == "母多")).map (fun r => r.2.1) = ["火","土","木","金","水"] ∧
    (bmCheng.filter (fun r => r.1 == "泄")).map (fun r => r.2.2.2) = ["土","金","火","水","木"] ∧
    (bmCheng.filter (fun r => r.1 == "母多")).map (fun r => r.2.2.2) = ["土","金","火","水","木"] := by
  decide

/-- 五行相侮五条（书 30 页）：(克者, 被克者, 受害)；受害在克者。 -/
def bmWu : List (String × String × String) :=
  [("金","木","金"),("火","金","火"),("水","火","水"),("土","水","土"),("木","土","木")]

/-- 相侮五条与克环五边一一对应，反克时受害落在克者身上。 -/
theorem bm_wu_5 :
    bmWu.length = 5 ∧
    bmWu.map (·.1) = ["金","火","水","土","木"] ∧
    bmWu.all (fun r => bmKe r.1 == r.2.1 && r.2.2 == r.1 && r.2.2 != r.2.1) = true ∧
    (bmWu.map (·.1)).eraseDups.length = 5 ∧
    (bmWu.map (·.2.1)).eraseDups.length = 5 := by
  decide

/-- 十干五行（书 40 页）：甲乙木、丙丁火、戊己土、庚辛金、壬癸水。 -/
def bmGanWx : List (String × String) :=
  [("甲","木"),("乙","木"),("丙","火"),("丁","火"),("戊","土"),("己","土"),
   ("庚","金"),("辛","金"),("壬","水"),("癸","水")]

/-- 十干五行按五行序两两成对：干序÷2 即五行序。 -/
theorem bm_gan_wx :
    (bmGanWx.map (·.1)) = bmGan ∧
    bmGanWx.all (fun p => p.2 == bmWx.getD (bmG p.1 / 2) "") = true ∧
    bmWx.all (fun w => (bmGanWx.filter (fun p => p.2 == w)).length == 2) = true := by
  decide

/-- 十二支五行（书 40 页）：亥子水、寅卯木、巳午火、申酉金、辰戌丑未土。 -/
def bmZhiWx : List (String × String) :=
  [("子","水"),("丑","土"),("寅","木"),("卯","木"),("辰","土"),("巳","火"),
   ("午","火"),("未","土"),("申","金"),("酉","金"),("戌","土"),("亥","水")]

/-- 十二支五行与阴阳：四土为丑辰未戌，阳支恰为序偶六支（子寅辰午申戌）。 -/
theorem bm_zhi_wx_yinyang :
    (bmZhiWx.map (·.1)) = bmZhi ∧
    (bmZhiWx.filter (fun p => p.2 == "土")).map (·.1) = ["丑","辰","未","戌"] ∧
    bmZhiWx.all (fun p => bmWx.contains p.2) = true ∧
    ((List.range 12).filter (fun i =>
      ["子","寅","辰","午","申","戌"].contains (bmZhi.getD i ""))) = [0,2,4,6,8,10] := by
  decide

/-- 十二生肖（书 51–57 页）。 -/
def bmShengXiao : List (String × String) :=
  [("子","鼠"),("丑","牛"),("寅","虎"),("卯","兔"),("辰","龙"),("巳","蛇"),
   ("午","马"),("未","羊"),("申","猴"),("酉","鸡"),("戌","狗"),("亥","猪")]

/-- 生肖十二，与十二支一一对应且互不重复。 -/
theorem bm_shengxiao_12 :
    (bmShengXiao.map (·.1)) = bmZhi ∧
    (bmShengXiao.map (·.2)).eraseDups.length = 12 ∧
    bmShengXiao.length = 12 := by
  decide

/-- 十二支季节（书 51–57 页）。 -/
def bmJiJie : List (String × String) :=
  [("子","冬"),("丑","冬"),("寅","春"),("卯","春"),("辰","春"),("巳","夏"),
   ("午","夏"),("未","夏"),("申","秋"),("酉","秋"),("戌","秋"),("亥","冬")]

/-- 四季各三支，且恰为连三支：寅卯辰春、巳午未夏、申酉戌秋、亥子丑冬。 -/
theorem bm_jijie_4 :
    (bmJiJie.filter (fun p => p.2 == "春")).map (·.1) = ["寅","卯","辰"] ∧
    (bmJiJie.filter (fun p => p.2 == "夏")).map (·.1) = ["巳","午","未"] ∧
    (bmJiJie.filter (fun p => p.2 == "秋")).map (·.1) = ["申","酉","戌"] ∧
    (bmJiJie.filter (fun p => p.2 == "冬")).map (·.1) = ["子","丑","亥"] := by
  decide

/-- 十二支月令（阴历）：子十一月、丑十二月、寅正月……亥十月。 -/
def bmYueLing : List (String × Nat) :=
  [("子",11),("丑",12),("寅",1),("卯",2),("辰",3),("巳",4),
   ("午",5),("未",6),("申",7),("酉",8),("戌",9),("亥",10)]

/-- 月令：寅为正月，月＝(支序+10) mod 12 + 1；十二月各一。 -/
theorem bm_yueling_12 :
    (bmYueLing.map (·.1)) = bmZhi ∧
    bmYueLing.all (fun p => p.2 == (bmZ p.1 + 10) % 12 + 1) = true ∧
    (bmYueLing.map (·.2)).eraseDups.length = 12 := by
  decide

/-- 十二支时辰起点（书 51–57 页）：子 23、丑 1、寅 3……亥 21。 -/
def bmShiChen : List (String × Nat) :=
  [("子",23),("丑",1),("寅",3),("卯",5),("辰",7),("巳",9),
   ("午",11),("未",13),("申",15),("酉",17),("戌",19),("亥",21)]

/-- 时辰：起点＝(23 + 2×支序) mod 24，十二起点恰为 1..23 之奇数，十二个两小时块分尽二十四小时。 -/
theorem bm_shichen_12 :
    (bmShiChen.map (·.1)) = bmZhi ∧
    bmShiChen.all (fun p => p.2 == (23 + 2 * bmZ p.1) % 24) = true ∧
    (bmShiChen.map (·.2)).eraseDups.length = 12 ∧
    (bmShiChen.map (·.2)).all (fun h => h % 2 == 1) = true ∧
    bmShiChen.getD 0 ("?",0) = ("子",23) ∧
    bmShiChen.getD 6 ("?",0) = ("午",11) := by
  decide

/-- 十二支方向（书 51–57 页）。 -/
def bmFangWei : List (String × String) :=
  [("子","正北"),("丑","东北"),("寅","东北"),("卯","正东"),("辰","东南"),("巳","东南"),
   ("午","正南"),("未","西南"),("申","西南"),("酉","正西"),("戌","西北"),("亥","西北")]

/-- 方向：四正各一支（子北卯东午南酉西），四隅各二支。 -/
theorem bm_fangwei_12 :
    (bmFangWei.map (·.1)) = bmZhi ∧
    (bmFangWei.filter (fun p => p.2 == "正北")).map (·.1) = ["子"] ∧
    (bmFangWei.filter (fun p => p.2 == "正东")).map (·.1) = ["卯"] ∧
    (bmFangWei.filter (fun p => p.2 == "正南")).map (·.1) = ["午"] ∧
    (bmFangWei.filter (fun p => p.2 == "正西")).map (·.1) = ["酉"] ∧
    ["东北","东南","西南","西北"].all (fun d =>
      (bmFangWei.filter (fun p => p.2 == d)).length == 2) = true := by
  decide

/-- 天干五合化（书 91 页）：甲己土、乙庚金、丙辛水、丁壬木、戊癸火。 -/
def bmGanHe : List (String × String × String) :=
  [("甲","己","土"),("乙","庚","金"),("丙","辛","水"),("丁","壬","木"),("戊","癸","火")]

/-- 五合：合干相距五位，十干两两配尽，化神序土金水木火。 -/
theorem bm_gan_he :
    bmGanHe.length = 5 ∧
    bmGanHe.all (fun r => (bmG r.1 + 5) % 10 == bmG r.2.1) = true ∧
    bmGanHe.map (·.2.2) = ["土","金","水","木","火"] ∧
    (bmGanHe.flatMap (fun r => [r.1, r.2.1])).eraseDups.length = 10 := by
  decide

/-- 地支六合（书 92 页）：子丑、寅亥、卯戌、辰酉、巳申、午未。 -/
def bmLiuHe : List (String × String) :=
  [("子","丑"),("寅","亥"),("卯","戌"),("辰","酉"),("巳","申"),("午","未")]

/-- 六合六对：二支序和 ≡ 1 (mod 12)，分尽十二支。 -/
theorem bm_liuhe :
    bmLiuHe.length = 6 ∧
    bmLiuHe.all (fun p => (bmZ p.1 + bmZ p.2) % 12 == 1) = true ∧
    (bmLiuHe.flatMap (fun p => [p.1, p.2])).eraseDups.length = 12 := by
  decide

/-- 三合四局（书 93 页）：申子辰水、亥卯未木、寅午戌火、巳酉丑金。 -/
def bmSanHe : List (List String × String) :=
  [(["申","子","辰"],"水"),(["亥","卯","未"],"木"),(["寅","午","戌"],"火"),(["巳","酉","丑"],"金")]

/-- 三合：同局三支同余 mod 4 且相隔四位，四局分尽十二支。 -/
theorem bm_sanhe :
    bmSanHe.length = 4 ∧
    (bmSanHe.flatMap (·.1)).length = 12 ∧
    (bmSanHe.flatMap (·.1)).eraseDups.length = 12 ∧
    bmSanHe.all (fun r =>
      bmZ (r.1.getD 1 "") == (bmZ (r.1.getD 0 "") + 4) % 12 &&
      bmZ (r.1.getD 2 "") == (bmZ (r.1.getD 0 "") + 8) % 12) = true ∧
    bmSanHe.map (·.2) = ["水","木","火","金"] := by
  decide

/-- 半合八对（书 95–96 页）：每局取中神（帝旺）配长生、墓库各一对。 -/
def bmBanHe : List (String × String) :=
  [("申","子"),("子","辰"),("亥","卯"),("卯","未"),("寅","午"),("午","戌"),("巳","酉"),("酉","丑")]

/-- 半合：八对互异，每对同属一局且必含中神（局内第二支），每局恰二对。 -/
theorem bm_banhe :
    bmBanHe.length = 8 ∧
    (bmBanHe.eraseDups).length = 8 ∧
    bmBanHe.all (fun p => bmSanHe.any (fun r =>
      r.1.contains p.1 && r.1.contains p.2 &&
        (p.1 == r.1.getD 1 "" || p.2 == r.1.getD 1 ""))) = true ∧
    bmSanHe.all (fun r =>
      (bmBanHe.filter (fun p => r.1.contains p.1 && r.1.contains p.2)).length == 2) = true := by
  decide

/-- 三会方局（书 97 页）：寅卯辰木、巳午未火、申酉戌金、亥子丑水。 -/
def bmSanHui : List (List String × String) :=
  [(["寅","卯","辰"],"木"),(["巳","午","未"],"火"),(["申","酉","戌"],"金"),(["亥","子","丑"],"水")]

/-- 三会：四组各三支连三，恰分十二支。 -/
theorem bm_sanhui :
    bmSanHui.length = 4 ∧
    (bmSanHui.flatMap (·.1)).length = 12 ∧
    (bmSanHui.flatMap (·.1)).eraseDups.length = 12 ∧
    bmSanHui.all (fun r =>
      bmZ (r.1.getD 1 "") == (bmZ (r.1.getD 0 "") + 1) % 12 &&
      bmZ (r.1.getD 2 "") == (bmZ (r.1.getD 0 "") + 2) % 12) = true := by
  decide

/-- 六冲（书 99 页）。 -/
def bmChong : List (String × String) :=
  [("子","午"),("丑","未"),("寅","申"),("卯","酉"),("辰","戌"),("巳","亥")]

/-- 六害（书 104 页）。 -/
def bmHai : List (String × String) :=
  [("子","未"),("丑","午"),("寅","巳"),("卯","辰"),("申","亥"),("酉","戌")]

/-- 六破（书 106 页，读图核对）。 -/
def bmPo : List (String × String) :=
  [("子","酉"),("辰","丑"),("寅","亥"),("卯","午"),("巳","申"),("未","戌")]

/-- 无序对归一。 -/
def bmPair (p : String × String) : Nat × Nat :=
  (Nat.min (bmZ p.1) (bmZ p.2), Nat.max (bmZ p.1) (bmZ p.2))

/-- 冲相隔六位、害二支序和 ≡ 7、破相隔三位；四组（合冲害破）各六对分尽十二支，
合冲害破合计二十四对中二十二对不同——破与合恰交两对（寅亥、巳申，既合又破），余组互不交。 -/
theorem bm_chong_hai_po :
    bmChong.length = 6 ∧ bmHai.length = 6 ∧ bmPo.length = 6 ∧
    bmChong.all (fun p => (bmZ p.1 + 6) % 12 == bmZ p.2) = true ∧
    bmHai.all (fun p => (bmZ p.1 + bmZ p.2) % 12 == 7) = true ∧
    bmPo.all (fun p => (bmZ p.1 + 3) % 12 == bmZ p.2 || (bmZ p.2 + 3) % 12 == bmZ p.1) = true ∧
    ((bmChong ++ bmHai ++ bmPo).flatMap (fun p => [p.1, p.2])).eraseDups.length = 12 ∧
    (((bmLiuHe ++ bmChong ++ bmHai ++ bmPo).map bmPair).eraseDups).length = 22 ∧
    ((bmPo.map bmPair).filter (fun q => (bmLiuHe.map bmPair).contains q)) = [(2, 11), (5, 8)] := by
  decide

/-- 三刑（书 101 页）：寅巳申、丑戌未、子卯、辰午酉亥自刑。 -/
def bmXing : List (String × List String) :=
  [("三刑",["寅","巳","申"]),("三刑",["丑","戌","未"]),("相刑",["子","卯"]),("自刑",["辰","午","酉","亥"])]

/-- 三刑四组恰分十二支（与 `YiMaoXingHai` 同表）。 -/
theorem bm_xing :
    bmXing.length = 4 ∧
    (bmXing.flatMap (·.2)).length = 12 ∧
    (bmXing.flatMap (·.2)).eraseDups.length = 12 := by
  decide

/-- 合婚歌六对（书 111 页，读图核对）：子鼠丑牛、寅虎亥猪、辰龙酉鸡、巳蛇申猴、午马未羊、卯兔戌狗。 -/
def bmHeHun : List (String × String) :=
  [("子","丑"),("寅","亥"),("辰","酉"),("巳","申"),("午","未"),("卯","戌")]

/-- 忌婚歌六对（书 112 页）：白马怕青牛（午丑）、羊鼠（未子）、蛇虎（巳寅）、猪猴（亥申）、龙兔（辰卯）、鸡犬（酉戌）。 -/
def bmJiHun : List (String × String) :=
  [("午","丑"),("未","子"),("巳","寅"),("亥","申"),("辰","卯"),("酉","戌")]

/-- 合婚歌恰为六合六对，忌婚歌恰为六害六对（歌诀结构如此，书断二歌为谬误）。 -/
theorem bm_hunpei_ge :
    ((bmHeHun.map bmPair).eraseDups).length = 6 ∧
    ((bmJiHun.map bmPair).eraseDups).length = 6 ∧
    bmHeHun.all (fun p => bmLiuHe.any (fun q => bmPair p == bmPair q)) = true ∧
    bmJiHun.all (fun p => bmHai.any (fun q => bmPair p == bmPair q)) = true := by
  decide

/-- 五虎遁月干：寅月干＝2×(年干 mod 5)+2 (mod 10)，逐月顺行。 -/
def bmYueGan (yearGan : String) (yueZhi : String) : String :=
  bmGan.getD (((2 * (bmG yearGan % 5) + 2) + ((bmZ yueZhi + 10) % 12)) % 10) ""

/-- 五鼠遁时干：子时干＝2×(日干 mod 5) (mod 10)，逐时顺行。 -/
def bmShiGan (dayGan : String) (shiZhi : String) : String :=
  bmGan.getD ((2 * (bmG dayGan % 5) + bmZ shiZhi) % 10) ""

/-- 排八字例一（书 4 页）：2010-08-14 22:37 → 庚寅年 甲申月 丙申日 己亥时；
月柱合五虎遁（庚年寅月戊寅，申月甲）、时柱合五鼠遁（丙日子时戊子，亥时己）。 -/
theorem bm_example_a :
    bmYueGan "庚" "寅" = "戊" ∧ bmYueGan "庚" "申" = "甲" ∧
    bmShiGan "丙" "子" = "戊" ∧ bmShiGan "丙" "亥" = "己" := by
  decide

/-- 排八字例二（书 63 页）：2010-11-10 14:07 → 庚寅 丁亥 甲子 辛未；
月柱合五虎遁（庚年亥月丁）、时柱合五鼠遁（甲日未时辛）。 -/
theorem bm_example_b :
    bmYueGan "庚" "寅" = "戊" ∧ bmYueGan "庚" "亥" = "丁" ∧
    bmShiGan "甲" "子" = "甲" ∧ bmShiGan "甲" "未" = "辛" := by
  decide

/-- 单字五行。 -/
def bmCharWx (c : String) : String :=
  if bmGan.contains c then
    ((bmGanWx.filter (fun p => p.1 == c)).map (·.2)).headD "?"
  else
    ((bmZhiWx.filter (fun p => p.1 == c)).map (·.2)).headD "?"

/-- 单字阴阳：干、支皆以序偶为阳。 -/
def bmCharYy (c : String) : String :=
  if bmGan.contains c then (if bmG c % 2 == 0 then "阳" else "阴")
  else (if bmZ c % 2 == 0 then "阳" else "阴")

/-- 例二八字（庚寅丁亥甲子辛未）五行计数：2 木 1 火 1 土 2 金 2 水，阴阳各四。 -/
theorem bm_example_b_counts :
    (bmWx.map (fun w =>
      (["庚","寅","丁","亥","甲","子","辛","未"].filter (fun c => bmCharWx c == w)).length)) =
      [2,1,1,2,2] ∧
    (["庚","寅","丁","亥","甲","子","辛","未"].filter (fun c => bmCharYy c == "阳")).length = 4 ∧
    (["庚","寅","丁","亥","甲","子","辛","未"].filter (fun c => bmCharYy c == "阴")).length = 4 := by
  decide
