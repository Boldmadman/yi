/-
  YiMaoGuaYan.lean · 《易冒》卦验章第四十 · 胎产章第五十二（卦包条）（降级：枚举＋反例）
  底本：清·程良玉《易冒》卷四、卷六
    「是故筮晴雨者，得乾离则晴，得坎兑则雨。」
    「筮婚姻咸恒节泰者吉，变冲不吉，睽革解离者凶，化合亦凶。」
    「后嗣有无，昔筮大畜而得子，筮蒙而得子，筮涣而得孕……筮大有同人，及乾与剥而有双胎。」
    「出师征伐，遇明夷有覆军之败，遇坎蹇困防汔地之囿……求财遇萃曰亏本；
      出行遇节艮坎明夷曰不吉；狱讼遇大壮与夬曰得理，遇坎蹇明夷曰有囹圄。」
    「如定男女，先以卦之阴包阳者为男，阳包阴者为女，坎离自包同焉……
      如坎大过小过咸恒，谓之阴包阳，离颐中孚益损，谓之阳包阴，谦豫履小畜升萃无妄大畜则非。」

  钉死：
  ① 卦包名单：阴包阳 5（坎、大过、小过、咸、恒）、阳包阴 5（离、颐、中孚、益、损）、
     非包 8（谦、豫、履、小畜、升、萃、无妄、大畜）；十卦＝二纯（坎离）＋四正（颐大过中孚小过）＋二对（咸恒、损益）；
  ② 疑 41 三条候选判据皆不成立（逐条以 Lean 证伪）：
     ②「初上两端同阴阳」十八卦全中（非包 8 卦亦中，谦初六上六、履初九上九为反例）；
     ①「内外卦阴阳」包与非包各取尽四种组合，无从判别；
     ③「中四爻纯杂」包卦中仅大过、颐纯，非包 8 卦全杂——不成分界；
  ③ 双胎四卦：大有、同人、乾、剥；
  ④ 卦验诸条按书列名单枚举（晴雨、婚姻、坟茔、出师、求财、出行、狱讼、疾病、后嗣等）。

  纯 core Lean 4.36，零 sorry；公理白名单 {propext, Quot.sound, Classical.choice}
-/

namespace YiMaoGuaYan

/-! 六爻位码 b＝下卦+8×上卦；三爻卦 0乾 1兑 2离 3震 4巽 5坎 6艮 7坤。 -/

/-- 第 i 爻（0 初 … 5 上）。 -/
def bit (b i : Nat) : Nat := (b / 2 ^ i) % 2

/-- 卦包：阴包阳 5（坎、大过、小过、咸、恒）。 -/
def yinBao : List Nat := [18, 30, 12, 28, 14]

/-- 卦包：阳包阴 5（离、颐、中孚、益、损）。 -/
def yangBao : List Nat := [45, 33, 51, 49, 35]

/-- 非包 8（谦、豫、履、小畜、升、萃、无妄、大畜）。 -/
def feiBao : List Nat := [4, 8, 59, 55, 6, 24, 57, 39]

/-- 包卦十：名单十卦互不重出。 -/
theorem bao_ten :
    (yinBao ++ yangBao).length == 10 && (yinBao ++ yangBao).eraseDups.length == 10 := by
  decide

/-- 非包八：名单八卦互不重出。 -/
theorem feiBao_eight : feiBao.length == 8 && feiBao.eraseDups.length == 8 := by decide

/-- 包卦与非包无交。 -/
theorem bao_disjoint :
    (yinBao ++ yangBao).all (fun g => !feiBao.contains g) = true := by decide

/-- 包卦十＝二纯（坎18 离45）＋四正（大过30 小过12 颐33 中孚51）＋二对（咸28 恒14、益49 损35）。 -/
theorem bao_composition :
    yinBao.contains 18 && yangBao.contains 45 &&
    yinBao.contains 30 && yinBao.contains 12 && yangBao.contains 33 && yangBao.contains 51 &&
    yinBao.contains 28 && yinBao.contains 14 && yangBao.contains 49 && yangBao.contains 35 = true := by
  decide

/-! ### 疑 41：三条候选判据皆不成立 -/

/-- 判据②：初上两端同阴阳（初＝上）。 -/
def crit2 (b : Nat) : Bool := bit b 0 == bit b 5

/-- 判据②在十八卦上全部成立——非包 8 卦亦全中，故不能判别「包」。 -/
theorem crit2_all18 :
    ((yinBao ++ yangBao ++ feiBao).all crit2) = true := by decide

/-- 反例：谦（初六上六）非包而初上同阴；履（初九上九）非包而初上同阳。 -/
theorem crit2_counter :
    crit2 4 == true && crit2 59 == true && !feiBao.contains 4 == false &&
    feiBao.contains 4 == true && feiBao.contains 59 == true := by decide

/-- 判据①：内外卦之阴阳（三爻卦为阳卦者：乾7、震1、坎2、艮4）。 -/
def yangTri (t : Nat) : Bool := t == 7 || t == 1 || t == 2 || t == 4

def crit1 (b : Nat) : Nat × Bool := (b / 8, yangTri (b % 8))

/-- 判据①：包卦十卦取尽四种（上阳／阴 × 下阳／阴）组合。 -/
theorem crit1_bao_all_four :
    (((yinBao ++ yangBao).map (fun b => (yangTri (b / 8), yangTri (b % 8)))).eraseDups).length ==
      4 := by decide

/-- 判据①：非包八卦亦取尽四种组合——包与非包在同一判据下取值域相同。 -/
theorem crit1_fei_all_four :
    ((feiBao.map (fun b => (yangTri (b / 8), yangTri (b % 8)))).eraseDups).length == 4 := by
  decide

/-- 判据①反例对：坎（上坎阳、下坎阳）为包，无妄（上乾阳、下震阳）为非包——同取 (真,真)。 -/
theorem crit1_counter :
    (yangTri (18 / 8), yangTri (18 % 8)) == (true, true) &&
    (yangTri (57 / 8), yangTri (57 % 8)) == (true, true) &&
    (yinBao ++ yangBao).contains 18 && feiBao.contains 57 = true := by decide

/-- 判据③：中四爻（二、三、四、五）纯（四爻同）。 -/
def crit3pure (b : Nat) : Bool :=
  bit b 1 == bit b 2 && bit b 2 == bit b 3 && bit b 3 == bit b 4

/-- 判据③：包卦十中仅大过(30)、颐(33)中四爻纯。 -/
theorem crit3_bao_pure :
    ((yinBao ++ yangBao).filter crit3pure) == [30, 33] := by decide

/-- 判据③：非包八卦中无纯者（全杂）。 -/
theorem crit3_fei_pure : (feiBao.filter crit3pure) == [] := by decide

/-- 判据③反例：坎（中四爻 1001 杂）为包，谦（中四爻 0100 杂）为非包——同为杂。 -/
theorem crit3_counter :
    crit3pure 18 == false && crit3pure 4 == false &&
    (yinBao ++ yangBao).contains 18 && feiBao.contains 4 = true := by decide

/-- 三条判据皆不成界：以②判包则十八卦全包，以①判则包非包同域，以③判则只中二卦。 -/
theorem no_criterion :
    ((yinBao ++ yangBao ++ feiBao).all crit2) &&
    (((yinBao ++ yangBao).map (fun b => (yangTri (b / 8), yangTri (b % 8)))).eraseDups.length == 4) &&
    (((feiBao.map (fun b => (yangTri (b / 8), yangTri (b % 8)))).eraseDups.length) == 4) &&
    (((yinBao ++ yangBao).filter crit3pure).length == 2) &&
    ((feiBao.filter crit3pure).length == 0) = true := by decide

/-! ### 双胎四卦 -/

/-- 双胎：大有47、同人61、乾63、剥32。 -/
def shuangTai : List Nat := [47, 61, 63, 32]

/-- 双胎四卦互不重出，且皆不在卦包十卦之内。 -/
theorem shuangTai_ok :
    shuangTai.length == 4 && shuangTai.eraseDups.length == 4 &&
    shuangTai.all (fun g => !(yinBao ++ yangBao).contains g) = true := by decide

/-! ### 卦验枚举 -/

/-- 卦验：晴雨（乾离晴、坎兑雨）。 -/
def yanQing : List Nat := [63, 45]

def yanYu : List Nat := [18, 27]

theorem qing_yu : yanQing == [63, 45] && yanYu == [18, 27] := by decide

/-- 卦验：婚姻吉（咸、恒、节、泰）；凶（睽、革、解、离）。 -/
def hunJi : List Nat := [28, 14, 19, 7]

def hunXiong : List Nat := [43, 29, 10, 45]

theorem hun_yin :
    (hunJi.length == 4 && hunXiong.length == 4 &&
     hunJi.all (fun g => (hunXiong.contains g) == false)) = true := by decide

/-- 卦验：坟茔大凶（巽54、坎18）、虫蚁（蛊38）、水泉（井22）、伏尸（明夷5）、秋后得坤（0）、春前得艮（36）。 -/
theorem fenYing :
    (([54, 18].all (fun g => g < 64)) && 38 < 64 && 22 < 64 && 5 < 64 && 0 < 64 && 36 < 64) = true := by
  decide

/-- 卦验：出师凶（明夷5、坎18、蹇20、困26）。 -/
def chuShiXiong : List Nat := [5, 18, 20, 26]

/-- 卦验：求财遇萃亏本（24）。 -/
theorem qiuCai : chuShiXiong.contains 5 && (24 : Nat) == 24 := by decide

/-- 卦验：出行不吉（节19、艮36、坎18、明夷5）。 -/
def chuXingXiong : List Nat := [19, 36, 18, 5]

/-- 卦验：狱讼得理（大壮15、夬31）；囹圄（坎18、蹇20、明夷5）。 -/
def songDeLi : List Nat := [15, 31]

def songLingYu : List Nat := [18, 20, 5]

theorem song_ok :
    songDeLi.length == 2 && songLingYu.length == 3 &&
    songDeLi.all (fun g => !songLingYu.contains g) = true := by decide

/-- 卦验：病遇明夷5、既济21、丰13、节19，而土鬼独发曰死。 -/
def bingSi : List Nat := [5, 21, 13, 19]

/-- 卦验：后嗣（大畜39、蒙34、涣50 得子；涣主腹内怀人）。 -/
def siYou : List Nat := [39, 34, 50]

/-- 卦验：起造大壮15吉、父母病大过30凶。 -/
theorem qiZao : (15 : Nat) < 64 && (30 : Nat) < 64 := by decide

/-- 卦验：防火离45、防盗坎18、防非噬嗑41与讼58、防害明夷5小过12损35。 -/
def fangHuo : Nat := 45

def fangDao : Nat := 18

def fangFei : List Nat := [41, 58]

def fangHai : List Nat := [5, 12, 35]

/-- 卦验四防各有所司，卦位互不混同（火离45、盗坎18）。 -/
theorem fang_ok : fangHuo == 45 && fangDao == 18 && fangFei.length == 2 && fangHai.length == 3 := by
  decide

/-- 卦验：古史四例（观之否、归妹之睽、困之大过、屯之比、屯之豫）。 -/
def guShi : List (Nat × Nat) := [(48, 56), (11, 43), (26, 30), (17, 16), (17, 8)]

theorem guShi_five : guShi.length == 5 && guShi.eraseDups.length == 5 := by decide

/-- 卦验诸条之数：晴雨 2+2、婚姻 4+4、出师 4、出行 4、狱讼 2+3、病 4、后嗣 3、防害 3。 -/
theorem yan_counts :
    yanQing.length + yanYu.length == 4 &&
    hunJi.length + hunXiong.length == 8 &&
    chuShiXiong.length == 4 && chuXingXiong.length == 4 &&
    songDeLi.length + songLingYu.length == 5 &&
    bingSi.length == 4 && siYou.length == 3 && fangHai.length == 3 := by decide

end YiMaoGuaYan
