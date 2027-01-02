# yi

The received order of the Zhouyi, one hexagram = six bits, bottom line first.

Eight of the sixty-four are their own inverse: 乾 坤 颐 大过 坎 离 中孚 小过.
The other fifty-six pair up under inversion, none left out. Checked, not assumed.

Pure core Lean 4.36. Zero sorry. Axiom footprint: propext, Classical.choice, Quot.sound.

License: MIT. To cite, see `CITATION.cff` (GitHub's "Cite this repository" button).

- `KingWen.lean` — the sequence and its inversion structure (综).
- `YaoStat.lean` — line-statute probe: 用九/用六, per-line yao titles.
- `CeShu.lean` — 二篇之策 11520: any full-coverage sequence gives 192 yang lines.
- `Luoshu.lean` — the three-by-three magic square: uniqueness up to the eight symmetries,
  center pinned at 5 by pure arithmetic.
- `GuoGua.lean` — the complement involution (错): no fixed points, commutes with 综,
  Klein four-group action; orbit structure 64 = 8×2 + 12×4.
- `HuTi.lean` — the interlocking trigrams (互): exactly sixteen distinct 互卦,
  self-互 only 乾坤, second-generation 互 lands in 乾坤既济未济.
- `HuTiParam.lean` — the interlocking parameter family on 2m bits: kernel of size 4
  (m ≥ 2), image of size 2^(2m−2), square image 2^(2m−4) (m ≥ 3), H⁴ = H² exactly
  when m ≤ 3; at m = 3 it matches `HuTi` (image 互卦十六, square image [0,21,42,63]).
  Related: arXiv:2610.33676.
- `DaYan.lean` — the divination probabilities: 3/16, 7/16, 5/16, 1/16 under the
  classical residue-class model; where the exact split-uniform model diverges (first cast only).
- `QuXiang.lean` — the eight trigrams: mnemonics checked line by line, 父母六子,
  hexagram = upper × 8 + lower, 综 and 错 act trigram-wise.
- `QiMenDi.lean` — the qimen ground plate: stem combos and clashes, branch clashes/pairs/
  breaks/punishments, the six jia voids, the six-yi sequence, all eighteen plates;
  yin plate = yang plate mirrored about the ju palace.
- `QiMenXing.lean` — punishments and transformation: 刑 as unordered pairs (involutive)
  vs directional 刑 (what 击刑 uses); the six strike-palaces derived, not tabulated;
  四立 transformation and the hetu numbers.
- `QiMenJu.lean` — the seventy-two yuan-ju table: per term the three ju are distinct
  and congruent mod 3; yang terms wrap (+6, +3), yin terms wrap (+3, +6);
  across 72 entries each ju appears exactly eight times.
- `QiMenFu.lean` — 值符值使 flying: the zhi-fu palace in closed form (yang wrap9(k+f),
  yin wrap9(k+9−f)), unique on the plate; zhi-fu rides the hour-stem, zhi-shi flies the
  hour-branch (yang forward, yin backward), period twelve hours, nine palaces each
  visited with three doubles; sixty hour-pillars per xun, no repeats.
- `QiMenChaiBu.lean` — 拆补: fifteen days per term split three-yuan five-days each,
  no intercalation; 甲己 heads every fifth day, any five consecutive days hold exactly
  one; the full 360-day year gives each ju exactly forty days.
- `QiMenYing.lean` — response timing and transformation: 六合 is the reflection
  involution z ↦ 1−z, 六冲 the translation z ↦ z+6; both fixed-point-free and
  commuting (a Klein four-group action on the twelve branches, three orbits of four);
  the response day to a bound state is well-defined across both paths; void branches
  fill on the 10th and 11th day after the xun head — always a 甲 or 乙 day;
  transformation is a step function: the four corner palaces hold two elements a year,
  the four cardinal palaces and the center hold one.
- `DunJiaCount.lean` — the 遁甲演义 count layer: 4320 = 24·3·5·12 = 72·60 = 4·1080 =
  360·12, 1080 = 2·540 = 18·60, 540 = 9·60; the three-layer scheme checked.
- `DunJiaJu.lean` — the 演义 solar-term three-yuan ju table against QiMenJu: differs at
  one index only (小暑's yin triple inverted), the fixed table equals juTable; the
  yin-dun wrap rule fails at one index after drop12; yang clean; 72 ju uniform.
- `DunJiaDi.lean` — 演义 ground plate: all 18 plates (162 cells) identical to QiMenDi;
  yang-1 / yin-9 verses checked; forward and reverse yi-order laws.
- `DunJiaZhuanPan.lean` — the rotating ring [1,8,3,4,9,2,7,6]: four steps = the mirror
  10−g (反吟), the eight gods start from the zhi-fu star's landing palace (yang forward,
  yin reverse), the yang/yin god songs, 16 positions, two 人遁 examples; shifts and the
  heaven-plate stem/star lookup used by the later modules.
- `DunJiaZhiFu.lean` — 值符值使 six-xun tables for yang 1 and yin 9 match the QiMenFu
  closed forms; six star names distinct; the center lodges in 坤 with 死门.
- `DunJiaSuanLi.lean` — hour-by-hour shifting plus the two full worked examples of
  juan 3 (yang 2 丙午时, yin 3 丙申时) verified plate by plate (ground plate, zhi-fu,
  heaven stars, three wonders, zhi-shi palace).
- `DunJiaSanDun.lean` — 天/地/人 three-dun same-palace conditions; five worked examples
  each yield exactly one palace.
- `DunJiaYuNv.lean` — 玉女守门 h = 6−f: all 108 cases (9 ju × 2 dun × 6 xun), h unique
  mod 12, six anchors; the 值使 palace equals the ground 丁 palace.
- `DunJiaDeShi.lean` — 三奇得使 six (qi, yi, xun) pairs; each qi serves two xun; the
  three overlaps with the inauspicious patterns listed.
- `DunJiaWuBuYu.lean` — 五不遇时: hour stem = day stem + 6, hour branch = 6 − day stem;
  ten cases, same parity, five-phase clash derived.
- `DunJiaRuMu.lean` — 三奇入墓 (乙→坤2, 丙→乾6, 丁→艮8) and the six 时干入墓 cases;
  the mixed burial rule made explicit: 乙 uses 未 (wood), 丁 uses 丑 (yin stem), 丙 both.
- `DunJiaJiXing.lean` — 六仪击刑 [3,2,8,9,4,4] = QiMenXing; the strike palace is the
  unique palace holding the branch the xun head punishes; the four 三合 ju are the four
  mod-4 residue classes; the six xun heads fall only in the water/fire ju.
- `DunJiaMenPo.lean` — 门迫 = gate over palace: the nine book examples all clash; 15
  gate-palace clashes in all, 13 without the center; 伏吟 = zero ring step, 反吟 = four
  steps = mirror; the 天网 high/low readings (赋 / juan 2 / 大全) proved mutually
  inconsistent; the 天网 palace = where the heaven-plate 癸 lands.
- `DunJiaNianJia.lean` — year/month/day 起例: year ju [1,4,7] sixty years each (180-year
  cycle); month ju by 孟/仲/季 branches → [1,7,4], five years a yuan; day ju three days
  per palace skipping the center, the book's 60-day table matched 60/60; flagged: day
  61 would fall on 乾6 but the book restarts at 坎1.
- `DunJiaTianMa.lean` — 月将加时盘: twelve month-generals, 天马 = (4+m+h) mod 12 (144
  checks), 三门 = 天马+{0,4,6}, 地四户 = hour+{1,4,7,10}; 阳贵/阴贵 ten-entry tables
  (戊庚 same palace, yin≠yang); twelve gods forward 亥→辰, backward 巳→戌; five 地私门
  examples verified.
- `DunJiaKeYing.lean` — the ten-stem response table, 20 patterns; four swap pairs
  (白入荧↔荧入白 etc.), nine 庚-on-top patterns, three 伏/飞 swap pairs; the two
  auspicious 丙+戊 / 戊+丙 entries.
- `DunJiaChaoShen.lean` — 超神接气置闰 in integer units (1/3 刻): 2 qi = 9131 units
  (30d5h2k), 24 qi = 109572 = 365.24 d, three-yuan year = 108000 = 360 d; drift 1572 =
  5.24 d; 3 years 4716 > 4500 (15 d), remainder 216 = 0.72 d; threshold 9 days = 2700;
  intercalation only at 芒种 (11) and 大雪 (23); 超/接/正授 by sign of the difference.
- `DunJiaWangXiang.lean` — nine-star 旺相休囚: all 60 table cells derived from the
  definition; header has 9 names for 5 columns and its 4th label 囚 is really 死
  (flagged); the five-phase prose table matches the common rule only in the wood row
  and contradicts the nine-star definition on 相/休 (flagged).
- `DunJiaFenYe.lean` — 演义 nine-palace fenye: each palace with zhou/guo/degree;
  compared with TaiYi juan 8 gongZhou: four exact matches (1,7,8,9), one same-region
  pair (6 周秦/雍州), four different (2–5); center 蔡宋 lodged in 坤2.
- `TaiYiPalace.lean` — the taiyi nine palaces: the one-step offset mapping to Luoshu
  (九宫在巽, the 冀 in the received text is a corruption), 中五 fixed, the eight-palace
  walk skipping the center, yin/yang halves aligned with the NE/SW Luoshu halves.
- `TaiYiCalendar.lean` — the four calendars (岁/月/日/时) as one state machine on four
  time scales; the pipeline ÷360 ÷72 ÷24 collapses to mod 24 for the palace walk;
  the 天目 eighteen-cycle pinned by nine worked examples: the observable double-dwell
  is {武德, 阴德} — each textual variant names one true double plus 大武, whose second
  visit is unreachable within 周法十八; 计神 starts at 寅 for year ≡ 1 (mod 60).
- `TaiYiSuan.lean` — the 大将/参将 reduction: 大将 = 算 mod 10 (zero → tens digit),
  参将 = 3×大将 mod 10; all ten worked examples of the 七术 hit with zero exceptions.
- `TaiYiSiShen.lean` — the four-gods twelve-position track: nine palaces INCLUDING the
  center (the text's own arithmetic forces 中五 into the track: 9+3 = 12 positions ×
  3 years = 36, the 纪 length) followed by 绛宫明堂玉堂; 天乙 = 四神 fifteen years on,
  直符 twelve; the five 纪 heads 甲子庚子丙子壬子戊子 fall out of 36k mod 60.
- `TaiYiShiJing.lean` — the ten-jing module from juan 7: 天皇/帝符 twenty cycles each
  with four dwell-gods (16+4), 天时 twelve, 太尊 four, 飞鸟/三风/五风/八风 nine,
  五行 five (odd palaces only, center included), 太乙数 seventy-two; clean orbits
  (+1/+2/+4 mod 9) pinned by map equalities; start-pin convention r=1 from the
  五风/八风 shangyuan anchors.
- `TaiYiYangJiu.lean` — the calamity cycles from juan 7: 阳九 456×10 = 4560 per yuan,
  百六 288×15 = 4320; transitions pinned at n ≡ 1 (mod period) by five 百六 and four
  阳九 worked dates; 开元 +350 exact; the 百六 yuan numbering is off by two against
  the 甲寅 anchor (see the issues list).
- `FengXi1918.lean` — epoch-stratification probe: 19·s₁ − 18·s₂ = 2 has solution family
  s₁ = 2+18t, s₂ = 2+19t; the unique gapless configuration is (2,2) for s₁ ≤ 17
  (next solution (20,21) pushes the common epoch back ~90 millennia); irreducible
  residual 480 = 2·gcd(4560,4320); joint state lcm 82080.
- `JiuGongFenYe.lean` — juan 8 fenye tables: nine-gong → zhou (twelve entries),
  gan/zhi → guo, the twelve xiu-groups with sky/earth degree sums 328/362
  (mismatch with 365¼, flagged); structural theorem: the zhi order and the xiu-group
  order are mod-12 inverse involutions, ten exact name matches, two synonym pairs.
- `TaiYiJuan9.lean` — juan 9 warfare divination: the eight-palace sacrifice table
  (direction, provisions, silk color); sacrifice direction = home direction rotated
  one step counterclockwise mod 8 (all eight palaces); silk color = five-phase color
  of the sacrifice direction; provision count = palace number for 4/6/7/8/9
  (palaces 1–2 read three, flagged); the 28 mansions in four groups of seven;
  the taisui-ge union exactly the six branches 午~亥.
- `TaiYiZhanLi.lean` — hourly-chart regression: the four juan-9 worked examples
  verified item by item (palace, heaven-eye, count-god, shiji, guest count,
  generals) with zero exceptions. Full hourly rules pinned: ju = hour index within
  a ji (jiazi midnight = 1); taiyi moves one palace per three hours, yang dun from
  palace 1 forward, yin dun from palace 9 backward, continuous across ji (20 moves
  per ji); count-god one step per hour backward from yin (yang) / shen (yin);
  heaven-eye via the 18-slot cycle forward (yang) / backward (yin); shiji =
  (eye − count-god + 2) mod 16 with the count-god branch mapped onto the
  16-position circle; zhu/ke counts = deduped palace-number sum walking the
  16-god circle to the taiyi palace, zheng gods include home, jian gods start
  one later plus one — matching the juan-2 rule text verbatim. Cross-checked
  against the seven-arts examples and the juan-2 example (12 layouts, zero
  exceptions; the juan-6 "second ju" example is self-consistent as ju 1, same
  off-by-one family as E306).
- `TaiYiJuan10.lean` — juan 10, the final juan: twelve-state ganzhi table; cross-juan
  comparison — the gan-fenye agrees with juan 8 exactly at 甲乙丙庚壬 (wu-ji swapped,
  yi/man/rong/di variants), the zhi-fenye differs at all twelve positions: two
  divergent fenye traditions in one book; 月杀 meng-9/zhong-5/ji-1; the 望行人
  lai/bu-lai number pairs satisfy a duiou theorem: each direction's lai set equals
  its opposite's bu-lai set (all four).
- `BuShiNaYin.lean` — the sixty jiazi nayin: two independent mnemonics (5×12 group
  verse and the 30-name list) agree on all 60; 30 names no duplicates; five phases
  twelve each; every name's phase matches its element.
- `BuShiWuXing.lean` — five-phase layer: sheng/ke cycles (ke = sheng²), stem and
  branch phases, hidden stems of the twelve branches, the 02 attribute table checked
  row by row, eight-palace phases, trigram bits and the two bagua numberings.
- `BuShiLiuQin.lean` — six-relatives: five kin ↔ five phase relations bijection,
  sheng/ke consistency, 原神/忌神/仇神 closure and uniqueness, the 用神 classification
  table and the seven question–answer rules.
- `BuShiZhiQian.lean` — coin casting: eight three-coin states → 7/8/9/6 with
  1/3/3/1 distribution, trigram assembly, moving-line flip; changed hexagram = XOR
  mask verified on all 4096 pairs; static hexagrams unchanged.
- `BuShiBaGong.lean` — eight palaces: pure hexagram + flip masks give all 64 as a
  bijection; 世 positions 6/1/2/3/4/5/4/3 and 应 three apart; 64 names match their
  upper/lower trigram images (pure = 某为某, others start 上象下象).
- `BuShiNaJia.lean` — 纳甲: eight trigrams × inner/outer stems and branches; laws
  (outer branch = inner + 6, yang trigram → yang stems, branch step ±2); all 64×6
  branch cells match the 02 装卦表; six-relatives match 380/384 with exactly four
  cells flagged (离宫 four hexagrams' first line: rule gives 寅父, table prints 寅官;
  the 03 table agrees with the rule); 世应 64/64.
- `BuShiLiuShou.lean` — six beasts: day-stem starting beast (甲乙青龙 … 壬癸玄武),
  six-line cycle, the book's 甲乙/丙丁 examples, permutation property, six domain
  summaries.
- `BuShiGuaShen.lean` — monthly body: yang 世 counts from 子, yin 世 from 午 up to the
  世 line; anchors 姤 = 午, 否 = 申; distribution 寅卯申酉 eight each, others four.
- `BuShiXunKong.lean` — void and month break: 60-day xun voids, the six-xun table
  line by line, void branches absent from their own xun, each branch void on ten
  days; 月破 = +6 involution; 真空 by season.
- `BuShiGuanXi.lean` — branch relations: 三合 (four cosets mod 4, equal steps of 4),
  六冲/六合/六害 involutions, 六破 pairs, 三刑 as a permutation with cycle structure
  3+3+2+1+1+1+1.
- `BuShiFanYin.lean` — 反吟 and 伏吟: hexagram fan-yin = the 32 pairs from the four
  opposing trigram pairs (book's four examples pinned); line fan-yin only 坤↔巽;
  伏吟 = branch-identical changes, 18 pairs by the nayin rule (book lists 14; the
  four extra lie in the 乾/震 group).
- `BuShiJinTui.lean` — advancing/retreating spirits: the eight advance pairs, retreat
  as the inverse, same-phase invariant, cycle structure (earth 4-cycle + four 2-cycles),
  the four cardinal branches have neither.
- `BuShiChangSheng.lean` — twelve stages: starts (fire 寅, metal 巳, water/earth 申,
  wood 亥), 墓/绝 matching juan 4, 禄 table (临官 for the four non-earth phases; earth
  follows fire), 驿马 = clash of the san-he head, 贵人 table; 羊刃 absent from the
  body text (noted).
- `BuShiYingQi.lean` — response timing subset (冲空, 填实, 冲飞生伏, 出旬, 冲合
  commute), six worked examples pinned cell by cell, and the 130 case records:
  names resolve to the 64-hexagram order, palace distribution 21/14/19/13/18/15/12/18,
  129 of 130 headers agree with the eight-palace rule (one flagged: 水风井之风泽中孚
  labelled 兑金), void column 127 entries all in the six-xun table.
- `YiMaoJiaZi.lean` — 易冒 juan 1 (甲子/成爻): stem/branch constants 9−(s mod 5), 9−(b mod 6);
  the 49−sum nayin rule reproduces all 30 received nayin groups (each phase six times);
  note 「三十有国」 reads as 三十有四 (9+9+8+8 = 34, 49−34 = 15, 15−10 = 5, earth→metal);
  coin casting: odd 3 even 2, sums 6/7/8/9 in 1:3:3:1, old lines flip 6→7, 9→8.
- `YiMaoNaJia.lean` — 纳甲: eight trigrams × inner/outer stems and branches; outer branch =
  inner + 6; yang trigram forward ±2, yin backward; the 二老时迁 pair (夏至 乾 壬/甲,
  冬至 坤 癸/乙); all 384 branch cells hold each of the 60 jiazi, twelve branches 32 each;
  the six children's 36 cells all distinct.
- `YiMaoShiYing.lean` — 世应: positions (6,1,2,3,4,5,4,3), 应 three apart, 3rd/4th 世 absorb
  游魂/归魂 (16 each); five stars k = 8·gong + rank, star = k mod 5 (镇太白太阴岁星荧惑),
  nine book examples, distribution 13/13/13/13/12; 28 经星 by k mod 28.
- `YiMaoShenFa.lean` — 卦身/世身/间爻: 卦身 = 世位−1 (+6 if 世 is yin), 乾 巳 坤 亥, 八纯
  alternating [5,11,…], 小畜 0; 世身 = 世爻支 mod 6 + 1, 小畜 1, 大畜 3 (book case);
  间爻 brackets 世应 exactly (乾 [4,5], 姤 [2,3], 恒 in 2..5).
- `YiMaoLiuShen.lean` — 六神: day-stem starts (甲乙青龙 … 壬癸玄武), 五子遁 hour stems,
  60×12 and 60×12 tables; 阳贵/阴贵 tables (丙亥丁酉 corrected, text variant kept as issue 36),
  the 阳贵 sweep gives 60 per branch, 司月 six branches with six missing (issue 40),
  the 大六神 起支 龙寅虎申雀巳武亥勾丑蛇辰.
- `YiMaoBianHua.lean` — 变互伏: change = XOR; 互 inner (b/2) mod 8, outer (b/4) mod 8,
  晋's 互 outer = 坎; 飞伏 by rank (纯 → complement; 1–5 世 → 本宫; 游魂 → (本宫, 五世外);
  归魂 → (错本宫, 本宫)); 反吟/伏吟 trigram maps and the book's five worked changes
  (乾→巽, 谦→剥, 归妹→随, 同人→涣, 师→贲); 内/外 反吟 examples 大有→鼎, 大过→恒; 豫 外伏吟→否.
- `YiMaoJinTui.lean` — 进退: advance 亥→子 寅→卯 巳→午 申→酉 and earth +3 (丑辰未戌 cycle),
  retreat the inverse; eight pairs each, every branch appears (earth branches twice);
  three 进 (大进/不进/不能进) and three 退 (实退/不退/不及退) classified from 旺相/日月/空破,
  six book examples pinned (未→戌 大进, 申→酉 不进, 寅→卯 不能进; 卯→寅 实退, 戌→未 不退,
  酉→申 不及退).
- `YiMaoShengJiang.lean` — 卦候 and 升降: eight-term trigram sequence 坎艮震巽离坤兑乾, 45 days
  each = 360 = 72 候×5; 旺相胎没死囚休废 by cyclic offset (冬至 坎旺艮相…乾废, 立春/春分/
  夏至/秋分 all pinned); the 60-hexagram 卦气 table (12 months × 5), all distinct, missing
  exactly the four cardinal 震9 坎18 兑27 离45, 60×6 = 360 lines; twelve 辟卦 yang counts
  [3,4,5,6,5,4,3,2,1,0,1,2] (36+36), 升爻 = yang count, 降爻 = 升−1 (二月 大壮 4/3).
- `YiMaoChangSheng.lean` — 长生: 金巳 木亥 火寅 水土申; ten stems' starts (阳顺阴逆, 火土同宫
  戊从丙 己从丁), yin starts sit at the yang 死位 (+7); twelve stages are a permutation for every
  stem; 临官 = 天元禄 (甲寅…癸子) ten of ten; 帝旺 steps ±1; 墓 = 长生+8, 绝 = 长生+9;
  eight-trigram transformation collapses to 4 (墓,绝) pairs because 水土 share 辰/巳;
  震化坤 未/申, 离化乾 戌/亥; 将星 = 三合中神, four groups partition the twelve; 绝生 five,
  不能生 three.
- `YiMaoXingHai.lean` — 刑害冲合: 三刑 as twelve directed edges (寅→巳→申→寅, 丑→戌→未→丑,
  子↔卯, 辰午酉亥 self), one out-edge per branch, each party punishes inside its own 党;
  冲 = +6, 合 = (13−b) mod 12, 害 = (19−b) mod 12 = 冲∘合, all involutions without fixed
  points, six pairs each, mutually distinct; 三合 {a,a+4,a+8} partitions the twelve, 中神 second.
- `YiMaoKongPo.lean` — 旬空 and 月破: six-xun void table (戌亥,申酉,午未,辰巳,寅卯,子丑) equals
  the two branches absent from the xun, day branch never void; thirteen void rules split
  8 useful (建/动/填/旺相/半/援/安) + 5 guarded (破/绝/真/克/伤); 真空 = what the month phase
  overcomes (spring earth … winter fire; earth months water); 日冲 four (暗动暗破实散) plus
  four names (墓胎克绝) matching b mod 3 classes 4/4/4; 月破 = clash, three rules; six
  can-void / six must-not-void cases.
- `YiMaoGanHua.lean` — 干化: five combinations 甲己土 乙庚金 丙辛水 丁壬木 戊癸火 (s and s+5 agree);
  五虎遁 丙/戊/庚/壬/甲寅, stem at 辰 = start+2 = the transforming stem (ten of ten, 逢辰则化);
  all five transforming stems are yang; 化用 needs no 用神 in 飞伏, 独发, day-stem combination
  and 生扶; book case 丙辛化水 (观之萃, XOR = 40).
- `YiMaoShenSha.lean` — 诸星 (about forty month/stem stars recomputed): 天德 (正月亥, +1),
  月德 (正月未, +1), 月德干, 天财/地财 (2m+2, 2m+3), 天马 (2m+4), 天喜 = 月建+8, 天医 five-day
  cycle, 雷火 four-cycle, 丧门 = 三合墓, 吊客 = 冲, 孤寡 three apart, 天狱 = 三合绝,
  天贼 +5 per month, 羊刃 禄±1 (阳顺阴逆, 乙寅辛申丁己巳癸亥), 咸池, 往亡, 归忌, 绝路空;
  天乙 阳/阴贵 tables; 文昌 = 禄+3 except 辛 (戌, avoiding 子); 天厨 禄上生禄 holds for nine
  stems, 癸 is the exception (issue 43); 将星 chain +1…+7 (攀鞍 驾马 六害 华盖 七煞).
- `YiMaoPanFen.lean` — 类总 (downgraded to enumeration): the eighteen 用神法 graded 8 auspicious
  / 3 half / 7 inauspicious (sum 18), 卦用 eight, 爻用 six, 世应 ten taboos, 刻期 six,
  30 items in all.
- `YiMaoGuaYan.lean` — 卦验 and 卦包 (downgraded): 卦包 ten = two pure (坎离) + four self-inverse
  (颐大过中孚小过) + two pairs (咸恒, 损益), 非包 eight, 双胎 four (大有同人乾剥); the three
  candidate criteria for 卦包 are each refuted in Lean — 初上同阴阳 holds for all 18 (谦 初六上六,
  履 初九上九 counterexamples), 内外卦阴阳 takes all four values in both classes, 中四爻纯
  selects only 大过/颐 among the ten (issue 41); the book's 卦验 lists enumerated (晴雨, 婚姻,
  坟茔, 出师, 求财, 出行, 狱讼, 疾病, 后嗣, 四防, five historical cases).
- `YiMaoZhanFa.lean` — juan 5–10 (downgraded to a lookup table): chapters 42–90 mapped to their
  ruling spirit (财 10, 官 23, 父 9, 兄 1, 子 14, 世应 18, 卦象 1, 爻位 1, 用象 7), 49 rows,
  27 multi-spirit, 22 single; 兄弟 appears only in 胎产 (母孕用兄弟).
- `YiMaoTaiChan.lean` — 胎产章第五十二 (定男女三法: 卦包 / 动变 / 子属), restored from the
  识典本 (康熙三年蟾溪草堂刻本) since the received base text drops the 动变 and 子属 blocks:
  卦包 ten as in `YiMaoGuaYan` (non-bao 54, book lists 8, 46 unlisted); three-way split over
  64×64 (bao → 法一, non-bao moving → 法二, non-bao still → 法三), exhaustive; 动变取主 for
  1/2/3 moving lines unique (该爻 / 上爻 / 中爻); 4–5 moving lines majority of 变阳 vs 变阴,
  tie → inner trigram; 6 moving lines always → inner trigram (变阳＋变阴＝6, not necessarily
  3:3); tie only at 4 lines (2:2); total decision `nanNv` checked against every 卦 × 掩码.
  Readings R1–R6 for the ambiguous clauses are declared in the file header (issue 41).
- `TaiYiRenDaoQiLi.lean` — 太乙人道命法 juan 697–698 opening rules: wan-fen-per-day unit,
  sui-shi 3652425, qi-ce 152184.375, 60-year truncation 314.55 days, the three numbers
  (tian = total mod 720 days, di = mod 72, ren = mod 12); the worked example totals
  153100418.75 with 後八日 but yields 190 days vs the 188 used below — 後六日 gives
  188/44/8 exactly (issue 58); the 小满 table entry is 1000 fen above 10 × qi-ce.
- `TaiYiRenDaoTianPan.lean` — juan 698: heaven plate tianPan(m,h,p) = m+h−p mod 12
  (a bijection, with its inverse diPos), the 命宫 forward/backward counts driven by
  day-stem parity and sex (worked example 辰年己月寅时 → 未), the 身宫 count running
  opposite to 命宫 (→ 辰), and the twelve palace names laid out from 命.
- `TaiYiRenDaoShen.lean` — juan 697 twelve spirits: 小游 (8-palace ring, 24 count cycle),
  文昌 (18 slots, 乾坤 double-held, lodging 乾亥/艮寅/巽巳/坤申), 计神 (12 reversed),
  始击 (from 艮, count to 文昌), and the four gods 四神/飞符/天乙/地乙 sharing one
  twelve-palace order 亥午寅卯辰酉申子巳戌未丑 — all four worked examples fit it.
- `TaiYiRenDaoLuMa.lean` — juan 698 飞禄/飞马: 长生 table, direction from the day stem
  and sex (opposite for 马), 官禄/疾厄 three-year stays, 黑符 stem table (庚 → 申).
- `TaiYiRenDaoSiJi.lean` — juan 698 五福 (19 per palace from 亥), 君基 (30 from 戌),
  臣基 (3 from 戌), 民基 (1 from 戌); the four end-number tables reproduced segment by
  segment; periods 228/360/36/12; 下天盘 positions in the juan-698 example.
- `TaiYiRenDaoXian.lean` — juan 698 limits: 大游真限 (六合 start, 12-palace ring,
  85 years), 阳九限 (day-stem 化气 palace, 5 then 10-year steps), 大运, and 百六限
  (stem/branch numbers + 纳音 + 55 mod 60): the 辛未/庚寅 example sums to 111 → 51,
  forward lands on 壬戌 (as printed) while backward lands on 庚辰 — the example
  contradicts 「退一位逆數」 (issue 59).
- `TongZongJu.lean` — 奇门遁甲统宗 juan 1: the 72-ju song against the 奇门枢要 table
  (24/24 identical; differs from 演义 at 小暑 only, 8,2,5 vs 8,5,2), the 九星值符图 /
  八门值使图 / 值符值使诀 (= 演义), 八节应八门旺相 as a pure cyclic shift (state(i,j) =
  winter-solstice row[(j−i) mod 8]; the 旺 door moves one step per term; the home order of
  the eight doors is the 转盘 ring [1,8,3,4,9,2,7,6]), 定三元 (符头 branch = 子+5k mod 12,
  its 仲/孟/季 group is exactly k mod 3, so the branch mod 3 alone fixes the yuan), and the
  day qimen (branch-paired ju numbers, 休门 three days per palace on the no-center ring,
  天蓬 one day per palace on the flying ring; first fifteen days match).
- `TongZongQiLi.lean` — juan 2: yang-1 six-xun fu-shi table (= 演义), 值符加时干 (乙丑→9,
  丙寅→8, 丁卯→7), 值使加时支 (yang-1 丑2寅3卯4; yin-9 甲子9丑8寅7), yang-2 甲戌 xun
  (fu palace 3 天冲, 戊 on palace 2, 戊寅 hour 伤门 at 7); the 八神 order for yang and yin
  (yin is yang reversed after 值符; differs from 演义 at slots 5–6: 勾陈 for 白虎, 朱雀
  for 玄武) and its walk on the 转盘 ring (yang-2 戊寅 hour 腾蛇 at 7 = 伤门 — the
  八将会门 example closes).
- `TongZongYanGua.lean` — juan 3 奇门演卦: three examples against three candidate rings.
  门方 (丁卯 hour, +3) passes only on the no-center ring (8/8; flying 5/8, 转盘 1/8);
  值符值使 (死门 2+7→9) passes on flying and 转盘 but gives 1 on the no-center ring;
  节候 (死门 2+1→3) passes on no-center and flying, 转盘 gives 7. No single shift rule
  serves both the 门方 and the 值符值使 example; all eight hexagram names are correct
  (井 泰 归妹 渐 同人 困 剥 噬嗑; 值符值使 example 晋, 节候 example 豫).
- `TongZongGe.lean` — juan 1 tables: 四十格 lists 39 entries under a title of forty; the
  迫 table has 11 rows, all door-over-palace, while the full enumeration (8 doors × 8
  palaces, no center) has 13 — missing 伤临二 and 景临七; 六仪受制 has 8 rows, 7 of them
  in 迫, but 生加兑 (8,7) is earth-generating-metal, not a clash, and 6 of the 13 迫 rows
  are not listed; 三奇入墓 / 六仪击刑 / 三奇得使 = 演义; 玉女守门 as 5 day-stem pairs vs
  演义's 6 xun stems (only 丙 乙 己 overlap); 五不遇 as all 10 same-parity stem clashes
  (the book lists the first five).
- `TongZongXing.lean` — juan 1–3: 九星所主 (host palace = palace over star, guest = star
  over palace, 9/9); the month rule (host ⊆ what-it-controls ∪ what-controls-it, guest ⊆
  what-generates-it ∪ same; 冲 辅 英 柱 心 complete, 蓬 host lacks 巳午, 蓬 guest lacks 酉,
  任/禽/芮 guest lack 巳午); two 旺相 systems with the same five grades but two renamed
  slots (juan 1 死/废, juan 3 废/休); 天目 / 地耳 / 地丙 stepping back two branches each;
  德刑 (刑 = clash of 德, 8/8); 宝和义制伏 (five classes of 12 days each, ten examples);
  the year/month/day 孤虚 tables (孤 = 位 one step back, 虚 = its clash, 12/12) and the
  hour rows, which use only the four compass words: 时虚 = clash of 时孤 (12/12), 时孤
  differs from 时位 in four places (7th–10th), and is not 位 one step back (7/12).
- `TongZongXuanJi.lean` — juan 10–12 玄机赋: the 8-spirit × 8-door grid has 60 verses
  (missing 太阴景, 太阴死, 九地伤, 九地杜) and 62 commentaries (missing 太阴景, 九地伤) —
  two cells keep a commentary without a verse, matching the two 「注缺」 notes after which
  the commentary is printed again; 三奇入墓 is given twice (乙坤 in juan 10/12 vs 乙丙乾
  in juan 11 with its own 十二长生 note) — only 乙 differs; the 十干迫制 groups are
  exactly the palaces whose element controls the stem (no center).
- `HanLongXing.lean` — 撼龙经 (one juan, 798 seven-character lines): the nine stars
  (贪狼 巨门 禄存 文曲 廉贞 武曲 破军 左辅 右弼), 三吉 = 贪巨武, 五吉 = 三吉 + 辅弼,
  五吉 ∪ 四凶 (禄文廉破) partition the nine; the seven-star elemental song (wood 1, earth 2,
  metal 2, water 1, fire 1) does not decide good/bad (武曲 metal good vs 破军 metal bad;
  巨门 earth good vs 禄存 earth bad) and its numerals do not agree (metal "一金"/"二金",
  earth "一土" twice); three star orders coexist (卷首 贪巨武辅弼禄文廉破; 六曜 贪巨禄文廉武辅,
  seven names; 剥换 贪巨禄文廉武破); 贪狼's twelve forms = 5 regular + 7 variant, but only six
  variants are glossed ("岩" has no gloss); 禄存's nine forms all present; the 九星作穴 table
  has only eight entries (no 右弼; 禄存 and 廉贞 share 梳齿犁铧头); the 破军 nine transformations
  list only seven (no 文曲破军, no 破军 itself; 武曲 is put before 廉贞); the 36 ghost forms
  (9 × 4) are exemplified for only five stars (廉文破禄: 「不必问他穴后尾」).
- `HanLongBian.lean` — 剥换: the seven-star cycle 贪→巨→禄→文→廉→武→破→贪 closes in seven
  steps, and no reversed pair is a successor step; 变星 by majority vote (ties give no
  master); 间星 four pairs (贪廉 文弼 武破 禄巨) cover eight stars, leaving 左辅 out;
  三台 = 3 tiers × 2 stars = 6, 双尖→贪狼, 双圆→武曲; 三台/文昌/穿星 all six while 六曜星
  lists seven; 剥换 forms only five (no 巨门, 武曲); 雌雄 two readings; 华盖 three peaks.
- `HanLongYuan.lean` — 垣局: three enclosures 紫微 太微 天市 against the opening 「四垣」;
  the nine court ranks cover the nine stars exactly (辅上相 弼次相 破禄宿卫 廉次将 文昌后宫
  武曲贪狼帝星 巨门极星); seven 垣星; three gate systems; four beasts; two law stars;
  御沟; 帝垣 南北虽短东西长; 辅弼 enter the enclosure, 右弼 has no form (隐曜星);
  品字 three peaks = one front + two flanking.
- `HanLongLuo.lean` — 罗城/罗星: four regular shapes 尖圆方匾; the nine-star 罗星 shapes are
  given for eight stars, 文曲 missing; 方尖 for 贪巨, 圆匾 for 辅弼武曲, 破碎 for 禄廉,
  尖破 for 破军; six positions; 关阑 two names; true/false two; 水口三峰; 罗城 four readings.
- `HanLongXue.lean` — 穴法: 明堂 three shapes (横金船 直天心 曲御阶), two noble forms
  (横, 关锁; 直 is not noble); 四水归位; 官鬼 two names and their positions; 空亡 one;
  赐带鬼 four tiers; 缠护 four tiers with one-tier two readings (一代富 / 丞簿尉);
  鬼龙 two forms; 龙虎; 四花穴.
- `HanLongShui.lean` — 平洋 and the base text: five flat-plain rules; the same line twice
  with one character differing (高水一寸即是山 / 即是阿); 4+8+12 = 24 mountains; 六气六秀;
  five 岳; 楼/殿; 聚讲山; sixteen base-text defects (12 missing characters at line indexes
  98 170 265 444 446 469 490 563 621 750 775 787, 3 split characters at 150 442 713, one
  empty box at 171), under 2% of the 798 lines.
- `ZiWeiBiao.lean` — 紫微斗数全集 tables: eleven 吉星 each a permutation of the twelve
  branches; forty-seven 凶星 in 34 branch rows plus 13 structural rows (驿马 孤辰 寡宿
  六害 华盖 劫杀 天杀 地杀 年杀 月杀 亡神 将星 攀鞍), of which 11 are period-4 cycles
  (孤辰/寡宿 form their own pair); the 六害 row contradicts the standard pairing
  (子未 丑午 寅巳 卯辰 申亥 酉戌); the twelve palaces carry two orders agreeing only at
  命宫 and 福德 (ten differ); 洞微十八星; the 紫微庙旺 song names 卯 while the table has
  no 卯 row.
- `ZiWeiQiLi.lean` — 紫微斗数全集 rules: five 局 (2–6); 四化 for ten stems, the base text
  and the modern appendix differing at 庚 and 壬; 化忌 for ten stems; 15 distinct 四化星;
  命主 twelve; 身主 twelve; 禄存 on eight branches (ten stems collapse to 8); 魁钺 ten
  rows, five pairs; 火铃 four 局; 天马 four; 红鸾/天喜 as opposite-palace pairs.
- `LiuYaoNaJia.lean` — 六爻阳宅: the 纳甲 table (eight trigrams × six lines = 48
  stem-branch pairs), all 48 干支同阴阳 (净阴净阳); 六亲 as the 生克 relation between
  palace element and line element (同我兄弟 生我父母 我生子孙 克我官鬼 我克妻财);
  京房八宫: 64 hexagram names, no repeat no gap; 世位 6 1 2 3 4 5 4 3 with 应 three lines
  away; seven worked examples (大有 履 损 涣 师 解 蒙) recomputed; 大有's six 六亲 line
  by line; 生 = +1 and 克 = +2 in the five-element cycle (mod 5), and 六亲 is exactly the
  difference (line element − palace element) mod 5: 0 兄弟 1 子孙 2 妻财 3 官鬼 4 父母,
  checked on all 25 pairs.
- `BaZhai.lean` — 八宅: the eight stars are the eight XOR masks on three lines (Z₂³), the
  大游年 song's eight lines equal the XOR table pointwise; four auspicious, four
  inauspicious; star elements 2/2/2/1/1; 东四/西四; 04's 文昌位 table (eight rows, nine
  answers); 五黄 男坤女艮.
- `ShuBiao.lean` — tables shared across the batch: 纳音 30 groups (six per element; five
  corrupted names in the base text); 120 分金, 48 usable and 72 not; 双山 twelve groups
  in four 三合局; 紫白九星 nine names with four auspicious; flying order
  中乾兑艮离坎坤震巽 = 5,6,7,8,9,1,2,3,4.
- `YinYangLong.lean` — 阳宅阴宅秘旨: the 24 mountains; 阳龙 twelve + 阴龙 eleven = 23,
  the one missing is 艮; the 阴宅 and 阳宅 twelve-branch facing tables differ in six
  branches (子 丑 巳 未 申 亥), five as sets (子 丑 巳 申 亥), 未 being the only
  permutation (甲卯乾亥 / 乾亥甲卯); the 阳宅 子、丑 rows record only two characters.
- `MeiHua.lean` — 太素梅花易数: the 信男 example under three authors — 邵 (9,7 → 乾/艮,
  16 → 4 爻 → 遁→渐), 沈 (10,10 → 兑/兑, 20 → 2 爻 → 兑→随), 张 (10,10 → 兑/兑,
  2+2=4 → 4 爻 → 兑→节); 卦以八除 (period 8, remainder 0 → 坤) and 爻以六除 (period 6,
  remainder 0 → line 6); the eight trigrams as eight distinct 3-bit words; the three
  methods share the moduli and differ only in the counting rule.
- `XuanKongPan.lean` — 玄空飞星 (底本 11 第五篇阳宅运用篇): 24 mountains split 8 palaces
  × 3 yuan (地元/天元/人元), 8 per yuan, 12 阳 / 12 阴; the flying order
  中乾兑艮离坎坤震巽; period plates 7 and 8 equal the book's; mountain/facing star plates:
  the palace's period star enters the centre, direction taken from the same-yuan mountain
  in the period star's trigram palace (阳顺阴逆), and when the star is 5 (五黄无卦) the
  mountain's own polarity decides (七运卯山逆、甲山顺, both checked); the book's four charts
  午山子向、巽山乾向、卯山酉向、丁山癸向 matched cell by cell; 双星会向 (午山子向 7/7 at 坎),
  上山下水 (巽山乾向 山 7 at 乾, 向 7 at 巽), 合十 (丁山癸向 period + facing sums to 10 in
  all nine cells); 八卦配九星 element counts; 五行通关: every 克 pair has a unique 生 bridge.
- `AiXing64.lean` — 三元阳宅六十四卦挨星 (底本 13): 先天卦位 grid (兑乾巽/离中坎/震坤艮) and
  its own flying ring 中艮坎震乾坤巽离兑 (not the 紫白 order); second ring = y entering the
  centre, 阳运 (odd) forward, 阴运 backward; the 5-palace maps 1乾 2巽 3坎 4兑 5中 6艮 7离
  8震 9坤; third ring takes the upper trigram's second-ring number into the 5-palace, forward
  iff same parity as y; 7 and 8 period plates; examples 水天需 (7) and 地雷复 (8); all 72
  inner rings (9 periods × 8 upper trigrams) are permutations of 1..9 and carry that
  trigram's number at the 5-palace; 水天需's eight answers all match, 地雷复's table misses
  exactly two cells (火 9 vs 8, 泽 8 vs 7) — flagged.
- `XiuTable.lean` — 阳宅制劫 二十四山天星廿八宿 (底本 14 pp.12–13): 24 mountains each with
  one 天星, one 宿 and 52 aliases; four extra 宿 (危月燕 心月狐 张月鹿 毕月乌) attached to
  子甲午酉 as 五行宿度, giving all 28 宿 exactly once; the true 28 have four per 七曜, the
  received names show 木4 火3 土3 金4 水6 日4 月4 — four corrupted names (柳木樟 井水犴
  觜水猴 昂日鸡) and one variant (壁水獝); 八卦五行 2/1/2/1/2; 制劫 takes the 克 relation
  (坎卦 亢金龙 金 制 震木).
- `XiaoLiuRen.lean` — 道家小六壬 (底本 18): casting (月＋日＋时支−3) mod 6 with the book's
  three examples (十一月→小吉, 十一月初十→留连, 三月二十三→大安) and period 6; six gods'
  elements and three 吉 / three 凶 (= 三阳宫 / 三阴宫); 六亲 on all 36 pairs (兄弟6 小人2
  父母7 子孙7 官鬼7 妻财7); 体用 five grades plus 比助/比劫 by 五行阴阳 (赤口 with 酉 vs 申);
  数应 six rows (first number = position, 河图/先天 numbers); 藏干 pairs; 月建 branches
  covering all twelve; 方位卦 (four cardinals, 留连 at the four corners, 空亡 none);
  十二宫 (dynamic + static) and 六道十二宫; 三宫具象 8 combinations ↔ 8 trigrams, with two
  flagged slips: the 巽 row printed 阳阴阴 (same key as 艮), and 赤口 called both 阳金 and
  a 三阴宫.
- `XuanKongTi.lean` — 玄空替卦 (底本 a 玄空阳宅风水学理与运用): the thirteen substitution stars
  (甲申→1, 壬卯乙→2, 丑艮丙→7, 巽巳辰→6, 庚寅→9) with the verse; the book's 「不用替十一山」 list
  prints twelve names (寅、壬 duplicated, 亥 missing), true complement eleven; 24-mountain degrees
  (15° each: central 9° 下卦, 3° each side 替卦), 丁山 printed 119.5 for 199.5; substitution chart:
  period star into the centre, same-yuan mountain in the period star's trigram palace, its own star
  substitutes if present (else the period star), direction from that mountain's polarity; 5 has no
  trigram so the mountain's own polarity decides; seven book charts (八运甲山庚向, 七运午山子向,
  七运乾山巽向, 七运卯山酉向 five-huang case, 九运巳山亥向, 七运巽山乾向, 五运巽山乾向) matched
  cell by cell; 八纯卦 chart (五运巽山乾向) 山=向; 兼向入囚 (九运巳山亥向 mountain 9, 七运巽山乾向
  facing 7), exactly two of the seven charts 入囚.
- `XuanKongPaiLong.lean` — 玄空排龙 (底本 a): twelve palaces of two mountains each (子癸/丑艮/…),
  12 阴 (branches) forward, 12 阳 (stems and corners) backward; the 来龙's opposite palace starts
  破军; star sequence 破军右弼廉贞破军武曲贪狼破军左辅文曲破军巨门禄存 (破军 at 0,3,6,9); five 吉
  (右弼左辅武曲贪狼巨门) and seven 凶; three worked dragons (子/壬/癸); same-palace mountains
  mirror; every dragon has exactly five 吉; 吉 offsets [1,4,5,7,10] (阴) / [2,5,7,8,11] (阳);
  破军 palaces are the 三合 class, every third palace.
- `XuanKongChengMen.lean` — 玄空城门与入囚 (底本 a): the gate chart takes the period star of the
  缺口 palace into the centre, direction from the same-yuan mountain's polarity; reverse flight ⇒
  the current period star lands at the gate palace, forward flight ⇒ never (except the centre);
  the gate chart is a permutation; two book examples (一运巽山乾向 坎缺 不吉, 二运同局 吉);
  正向入囚 when the facing palace's period star equals the entering period (七运巽山乾向/辰山戌向
  → 八运入囚, 地运 20 years); 地运 = 20 × the facing palace's rank in the flying order, independent
  of the current period; range and recovery.
- `WangZhaiHuaSha.lean` — 旺宅化煞 (底本 c 旺宅化煞22部经法): ten-stem 禄 table (eight branches,
  巳午 twice); 年命文昌/文曲 tables; 禄前四位/禄后四位 = 禄±3 and the two are opposite (+6); verse
  checked per stem; 三煞 (申子辰→巳午未 etc.) all twelve branches, four groups disjoint covering 12,
  = 绝胎养 of the 三合 局 and = the three-会 opposite the 旺 branch; 太岁 = year branch; 流年五黄
  1991–2030 forty-entry table matched by formula, nine-year period, 入中 at (Y−1991) mod 9 = 4
  (2013–2085 nine entries), nine-year traversal is a permutation; 河图合数 1↔6 2↔7 3↔8 4↔9, 5
  none; 洛书 numbers; the 合方 lies four positions away in the flying ring (向北→西北, 向西→西南).
- `YangZhaiCuoYao.lean` — 阳宅撮要 (底本 e 阴阳宅大全): 24-mountain ring, 12 stems/corners vs 12
  branches; 黄泉 eight symmetric pairs, only the twelve 干维 have 黄泉 (四维 each two, 八干 each one,
  branches none), the pair sits ±2 on the ring; 分房水诀 长男/中房/小男 each eight; the 书页22 verse
  lists only eleven mountains (missing 甲) and conflicts with 分房水诀; 天井放水 26 lines → 22
  directions after 离→午 坎→子, missing 巳庚, four directions twice with different outlets, all
  outlets among the eight stems; 三神 4/4/4, order never descending (96 of 144 ordered pairs pass,
  48 reversed), 阴阳 6/6, steps 1-2/2-3/5-6 each step 9 (4尺5寸 ×2); 乾宅 rooms 3/5/7/9, seven minus
  壬辛 = five, three and nine by trigram.
- `GongDuXiangFa.lean` — 公笃相法 (底本 d): 流年运限 eight segments sum 99 (耳1–14 … 四围地支
  76–99), an exact partition of 1–99; 达摩起运 水1 金3 土4 火5 木2 (a permutation of 1..5); 公笃
  主形 水1 火2 金2 木4 土5 (×2: 2,4,4,8,10; sums 14/28); 兼形 eight of ten pairs: four 克 pairs =
  half the sum, three 生 pairs = the sum, 金水 8 ≠ 4+2 but = 达摩金6+水2 (flagged); 水土、金土
  missing; 十二宫 12 names and 12 parts all distinct; 命宫 two readings 印堂 vs 山根 (flagged);
  五官 five distinct; 五星 five with 耳 twice.
- `SiZhuCangGan.lean` — 四柱 · 支藏人元、十神与四时旺衰 (底本 b4 四柱八字基础知识大全, 846 pp):
  hidden stems of the twelve branches with weights 60/25/15 (午 70/30, 亥 70/30, 四正 100, each
  branch sums 100); one stem 3 branches (子卯酉), two stems 2 (午亥), three stems 7; 本气 element
  = branch element; 十神 10×10 table cell by cell (element + polarity of the day stem), five
  groups of two, each stem's ten names a bijection; 四时旺衰 five-word rule (当令旺、我生相、
  我克死、克我囚、生我休) for all five elements, each season one of each.
- `SiZhuChangSheng.lean` — 四柱 · 十天干十二生死历程 (底本 b4 第七章第二节 + 第十一章第一节):
  the twelve stages 长生沐浴冠带临官帝旺衰病死墓绝胎养; ten stems' 长生 (甲亥 乙午 丙寅 丁酉
  戊寅 己酉 庚巳 辛子 壬申 癸卯), yang forward yin backward, all 120 cells matched; 临官 = 禄;
  帝旺 = 羊刃 (the book's revised reading: 阳干禄+1, 阴干禄−1), the 《星平会海》 禄前一辰 rule
  lands on 冠带 for the five yin stems (flagged); 五行长生 火寅 金巳 水土申 木亥, with 戊寅/己酉
  two readings (flagged).
- `SiZhuDun.lean` — 四柱 · 五虎遁月、五鼠遁时、早子夜子与大运 (底本 b4 第九、十、十二章):
  五虎遁 寅月干 = 2(年干 mod 5)+2 and 五鼠遁 子时干 = 2(日干 mod 5), 120 cells each, the two
  differ by 2; 夜子时干 = next day's 早子时干; 大运 阳男阴女顺、阴男阳女逆, ten years a step;
  起运 3 days = 1 year, 1 day = 4 months, 1 时辰 = 10 days, the four worked examples reproduced;
  the book's example 3 「乙酉年 丁丑月」 contradicts 五虎遁 (甲年's month; flagged).
- `SiZhuShenSha.lean` — 四柱 · 神煞起例 (底本 b4 第十六章 pp.116–137): the eight 三合煞 all one
  长生 offset (桃花 +1, 亡神 +3, 将星 +4, 驿马 +6, 六厄 +7, 华盖 +8, 劫煞 +9, 灾煞 +10), each a
  function of branch mod 4; 空亡 = complement of the xun's ten branches; 孤辰/寡宿 always four
  apart; 天德 never 戊己, 月德 all yang stems, 天医 = month −1; 国印 禄+8, 金舆 禄+2; 魁罡 four
  pairs 壬辰 庚戌 庚辰 戊戌; two-reading items recorded as pairs (天乙 庚, 文昌 辛子/辛戌, 羊刃,
  太极, 金舆 禄前/马前, 天罗地网 戌亥/辰).
- `ShenYunYangZhai.lean` — 神运阳宅 (底本 b9 神运阳宅风水资料（中）, 100 pp): 命卦 男 (100−y) mod 9
  / 女 (y−4) mod 9, zero→9, 五黄 男寄坤 女寄艮, period 9 (the book formula gives 坎 1 for 2000,
  通例 离 9; flagged); 游年歌 eight houses × seven stars, 八星五行, four 吉 four 凶, 应期 by
  三合; 24 山星 all distinct, 12 吉 12 凶; 婚配子女数 5/3/4/2/0.5/1/0/0 = 15; 女禁婚年 closed
  form all twelve, 男禁婚年 申年 printed 午 (flagged); 五行合婚 25 pairs (男克女 5 凶, 相生 10 吉,
  同五行 2 吉 3 凶, 女克男 1 吉 4 凶); 生肖财位, 流年冲克, 灾难年 = 冲∪害 with 丑、巳 two slips
  (flagged); 阴差阳错 closed form, book lists 11 of 12 (flagged); 十二建星, 下轿方位, 伴娘忌,
  和尚煞忌日.
- `XuanKongTuiDuan.lean` — 玄空阳宅推断 (底本 b2/b10 陈仲易 中级资料, 78 pp): 九星五行 grouping
  水{1} 土{2,5,8} 木{3,4} 金{6,7} 火{9}; the five composite-shape 克 examples' flagged stars =
  the full star set of the 克 element; 宅龙生克 four rules (生旺克损, 宅→龙丁, 龙→宅财); the
  three 吉凶 factors strictly ordered.
- `HouTianYangZhai.lean` — 后天派阳宅实证 (底本 b7 吴友, 154 pp): 双山五行 (土六 木二 金二 水一
  火一, 七阳五阴), 24 山五行, 八卦五行 (one house three mountains), 变性五行 (four groups of six),
  九星五行, 十二长生化九星 (seven segments), 八卦九星通 (eight stars ↔ eight 游年 names, 辅弼
  two elements flagged), 十干长生 (阳顺阴逆, 火土同宫), 八宅放水 (阳卦顺 阴卦逆, 正库病死 /
  借库衰绝, all 16 库 matched), 四大水局 (库口 乙辰 丁未 辛戌 癸丑, partition of twelve 双山),
  宅主星 (四土双山 变宫, 四维界 禄线), 运步 (52.8/70.4/88/115.6, the last not a multiple of
  17.6; flagged), 流年门运 (three year tables matched cell by cell).
- `LongMenBaJu.lean` — 龙门八大局 (底本 b6 郑钧蔚 阳宅形局断验篇, 1995 高雄, 98 pp): 先天/后天位
  two bijections, 案劫 = 向首, 宾/客, 天劫 = 后天之后天 restricted to 案之左右 (坤、兑 offside;
  the book says so only for 兑, flagged), 地刑 = mirror, 辅卦 = remainder (艮震 none, 坤兑 two;
  flagged), 库池 (坎 = 坤 = 后天位), 八曜煞 eight distinct branches (missing 子丑未戌), 三曜 24
  (each house three distinct, each branch three times), 元神水法/正窍 8 (five corners, then 辛甲),
  四大水口, 六秀 6 / 八贵 8, 消亡败水 4, 24 山水劫方, 天罗辰 地网戌, 桃花 子午卯酉, 四库, 河图
  楼层 (period 5) and 顺生楼层, 十干配脏腑 (阳干腑 阴干脏), 八卦所应 8.
- `WuDangJingLuo.lean` — 武当气功 (底本 b3 刘玉增, 237 pp): twelve meridians ↔ twelve 时辰
  bijection (肺寅 大肠卯 胃辰 脾巳 心午 小肠未 膀胱申 肾酉 心包戌 三焦亥 胆子 肝丑), two hours
  each from 23:00, 阴经脏 阳经腑, polarity pattern [1,0,0,1]×3; 经穴数 11/20/45/21/9/19/67/27/
  9/23/44/14 = 309 (阳 218 阴 91), 督 28 + 任 24 = 52, total 361; 奇经六脉 21/3/7/18/10/2 = 61;
  五行桩 木东 火南 金西 水北 土南 (土火同南, flagged); 五行生克 cycles; 五脏外候 (五色 五脏
  外候); 先天八卦桩 facing = opposite palace of the 先天 position; 脏腑表里 six pairs.
- `YingZaoFaShi.lean` — 营造法式, juan 4–5 (大木作制度, Siku text: 识典古籍 JZ004, ctext juan 4,
  维基文库 juan 5; the first module of batch 5, 营造法式): 八等材 table in 厘, each rank
  广 = 15 分°, 厚 = 10 分°, 广:厚 = 3:2 (a one-parameter family; 分° lengths 6 / 5.5 / 5 /
  4.8 / 4.4 / 4 / 3.5 / 3 分), 广 strictly decreasing, eight 分° distinct; 殿身 bay spans
  9–11 / 5–7 / 3–5 (three bays each), 副阶 −1 rank, 廊屋 −2; 材 15×10, 栔 6×4, 足材 21×10
  (= 材广 + 栔广, thickness unchanged); five 栱 72/62/62/72/92 分°, 栱头 6+9 = 15 = 材广,
  丁头栱 33 − 5 = 28, jump ≤ 30, five jumps 150; 开栱 openings 5×20, 子荫 10×1, 馀栱 10×8;
  下昂 23 分, 昂栓 4–5 × 2; 上昂铺作 height = n 材 + (n−1) 契 for n = 5..8, jump sums
  47/55/73/84; 耍头 25 分 with 6 分 bevel; 柱径 42–45 / 36 / 21–30 分° (tiers disjoint);
  梁厚 = 2/3 广 (36→24, 45→30, 60→40, 30→20); 阑额 30×20, 檐额 36–45; 举折 1/3 > 27/100 >
  21/80 > 103/400 > 1/4 (the three 四分举一 cases = 1/4 × 1.08 / 1.05 / 1.03), 折屋 =
  举高 / 10 then halving per 缝 (worked example 2000 分 → 200 / 100 / 50 / 25 分).
  23 theorems, zero sorry, and the axiom footprint is empty (no propext, no Classical).
- `YingZaoHaoZhai.lean` — 营造法式, juan 3 壕寨制度 + 补遗〈取正〉〈定平〉〈定功〉 (Siku text,
  识典古籍 JZ004; batch 5, part 2): 取正 圜版 136 分 / 表 40 分, 望筒 180×30 with 5 分 eye,
  水池景表 表 800 分, 池版 1300 分, 景 夏至 300 分 = 冬至 1200 分 / 4 (补遗 reads 1300,
  疑 159); 定平 水平 240×25×20, 池 17×13, 浮子 15×12×1; 立基 5×材 to 6×材 (10→12 半材);
  筑基 布土 50 → 筑实 30 (3/5), 碎砖瓦 30 → 15 (1/2), 杵 6 + 4 + 2 = 12; 筑城 高 40 厚 20,
  斜收 20; 墙 厚 3 高 9 (1:3), 露墙 厚 50 收 20, 抽絍墙 25; 临水基 1800 深, 柴梢 1500;
  补遗 密率 22:7, 方斜 141, 六棱 87/50; 定功 中功 10, 长功 11, 短功 9, 各四月.
  19 theorems, zero sorry, empty axiom set.
- `YingZaoShiZuo.lean` — 营造法式, juan 3 石作制度: 六序 (打剥→磨砻), 雕镌四等 with 斫砟 3/2/1,
  华文 11 品 (8 通用 + 3 柱础); 柱础 方 = 2×柱径, 方 ≤ 140 分厚 80 分/尺 (1.4 尺 → 11.2 寸),
  方 ≥ 300 厚 = 方/2, 方 ≥ 400 厚 300; 覆盆 高 = 方/10, 盆唇 1 分, 仰覆莲华 ×2;
  角石 200 方 40 分厚/尺; 角柱 40 方/尺, 止于 160, 砖坐 5 尺 → 175; 殿阶基 300×200×60,
  垒 500, 露棱 50, 束腰 100, 500/50 = 10 层; 螭首 700 长, 26/17 分每尺 → 182×119, 头 4 身 6;
  斗八 1200 方 29 窠; 踏道 100 → 2×50, 副子 180, 3 层 50+45+40 = 135, 5 层 60+50+40+30+20 = 200;
  钩阑 重台 400×700 / 单 350×600, 望柱 +30/尺, 师子 150, 云栱 27×13.5×8 分;
  门砧 350 长 44/38 分每尺 → 154×133, 卧柣 200×100×60, 立柣 300, 将军石 100+200 = 300,
  止扉石 100+100 = 200; 地栿 500×150×110; 流杯渠 1500 方, 25 段 (5×5) 25×300 = 5×1500,
  斗子 250 方 池 180×100; 坛 3 层 50+100; 水窗 300×200×60; 水槽 700 方 200, 唇 20/尺,
  底 25/尺; 马台 220×380×220 余 180; 井口石 250 方 100 厚, 盖 120, 窍 5; 山棚 200 方 70 厚;
  幡竿颊 1050 长 450 埋 → 600 露; 鳌坐碑 1800 高, 身 40 广 15 厚每尺 → 720×270,
  鳌坐 1440, 土衬 60/30/10 (寸疑尺, 疑 163); 笏头碣 900 (「九尺寸」衍, 疑 164), 坐 20/100.
  28 theorems, zero sorry, empty axiom set.
- `YingZaoXiaoMu.lean` — 营造法式, juan 6 小木作制度一: 版门 700–2400, 楅 5/7/9/11/13 (7/13/19/22/24 尺),
  楅 92 分长 per 尺广, 额 8×3, 门簪 18×4, 门砧 21×9×6; 门关 40 径 at 1 丈, +1.5 分/尺,
  搕锁柱 500×64×26, +10/+4/+1 per 尺; 透栓 20×7, 4 栓 ≥ 1 丈 / 2 栓 < 1 丈, 劄 4 档
  40×32×9 / 40×27×8 / 35×22×7 / 30×18×6; 乌头门 800–2200, 肘 5/3.3 分每尺, 额 +60 分/尺,
  挟门柱 +80 分/尺, 日月版 40×12×1.5; 软门 600–1600, 腰 2:1, 版厚 6/8/5 (7–12 / 13–16 / <7 尺),
  牙头 50 护缝 20 at 1 丈, 楅 92×7×4; 破子棂窗 400–800, 17 棂 +2/尺, 空 10, 棂 98 长
  (5.6×2.8 分 from 4 分方解二条); 睒电窗 200–300, 21 棂, 实 20 曲 27 厚 7, 串 17 at 2 尺;
  版棂窗 200–600, 21 棂, 棂 20×7, 串 20 at 5 尺; 截间版帐 600–1000, 槏柱 4, 额 5×2.5, 版 6;
  照壁屏风骨 two sets (截间 4/1.6, 额 10×3.5, 地栿 8; 四扇 2.5/1.2, 额 7×2.5, 地栿 6),
  搏肘 14/20/16 at 1 丈 +1; 隔截 400–800, 5×3, 3.5×2.5; 露篱 600–1000, 每间 3 小间,
  相连 5 间 16 立旌 (4n − 4); 井屋子 800 共高 = 580 柱头 + 120 井匮 + 100 脊, 柱 75 长 5 方/尺,
  垂鱼 20×12, 惹草 15×10, 井匮版 9×1.2; 地棚 120–150, 敦㮇 47 厚 80 广, 方子 40×34, 版 13,
  遮羞版 53×10. 21 theorems, zero sorry, empty axiom set.
- `YingZaoXiaoMuGe.lean` — 营造法式, juan 7–8 小木作制度二·三: 格子门 600–1200, 腰 2:1,
  四斜毬文 条桱 1.2, 毬径 30–60, 桯 3.5×2.7, 子桯 1.5×1.4, 额 8×3, 地栿 7, 卯 6 分 +0.2/尺;
  四直方格眼 条桱 1×0.8, 桯 3×2.5, 子桯 1.2×1, 额 7×2.8, 地栿 6; 两明 +2.1 / −0.2 / +2.4,
  池槽 5 上 2 下, 搏肘 14/20/16 at 1 丈; 阑槛钓窗 700–1000, 3 扇, 钓窗 500–800,
  子桯 3/1.4 分每尺, 额 11×3.5, 槛面 180–200, 鹅项寻杖 +90/尺, 云栱 60×30×17,
  寻杖 17, 地栿 25×13, 障水版 6×6; 殿内截间 1400–1700, 腰上 2 间 腰下 3 间, 上子桯 3.5×1.6,
  障水子桯 1.8×2, 额 9×3.2, 地栿 7, 上搏柱 6 下 5; 堂阁内 1000×1100, 毬径 50,
  桯 5×3.7, 上下 92/尺, 腰串 46/尺 3.5 广, 子桯 1.6×1.4, 额 8×3.5, 地栿 7,
  门 40 毬径, 肘 2.5, 桯 2×2.5, 子桯 2×1.2, 小难子 5, 手栓 15×15×12;
  照壁版 1000–1400×500–1100, 额 7×4, 搏柱 5, 版 2, 贴 3×1; 障日版 1100×300–500,
  额 6×3, 版 6, 牙头 5, 护缝 2, 难子 1×0.8; 廊屋照壁 1000–1100×150–250, 3 段, 柱 4×3;
  胡梯 1000 高 300 广 12 级, 钩阑 350 斜高 4 间 × 3 卧棂 = 12, 颊 +60/尺 12×2.1,
  望柱 +45/尺 15 方, 寻杖 7, 盆唇 15×5, 卧棂 3; 垂鱼 300–1000, 60 广 25 厚每尺,
  惹草 300–700, 70 广, 每 2 尺 1 福 (1000/200 = 5); 栱眼壁版 54 (重) / 33 (单);
  擗帘竿 1000–1500, 3 方; 平棊 1400×550 段, 背版 6, 桯 40×20, 贴 20, 华子 16/尺², 华文 13 品;
  斗八藻井 530 = 160 + 220 + 150, 方井 800 / 八角 640 / 斗八 420, 材 18×12, 补间 5 朵,
  科槽版 17/尺 25 厚, 压厦版 15; 八角井 7 铺作 8 入角, 随瓣方 40/尺 4×3, 阳马 70/尺
  15×5, 华子 16 or 25; 小斗八 220, 八角井 480, 斗八 80, 材 6×4, 科槽版 90/尺 60 广 8 厚,
  普拍方 3/尺, 随瓣方 45/尺 8×5, 阳马 50/尺 15×7; 拒马叉子 400–600, 21 棂, 连梯 350,
  棂首 +24/尺, 斜长 550 (+110/+2/+1 per 尺), 马衔木 45×25, 上串 55×40, 连梯 50×25;
  义子 200–700, 27 棂, 望柱 560 长 40 方 (+110/+4 per 尺), 棂身 440/450, 上下串 30×20,
  地霞 15×5×1.2, 地栿 60×45; 钩阑 400–450 / 300–360, 望柱 +20/尺 18/20 方,
  云栱 27×13.5×8 / 32×16×10, 地霞 65×15×13, 寻杖 8/10, 盆唇 18/20×6, 上华版 19×3,
  下华版 13.5, 地栿 18×16, 地厌 17×10, 华托柱 14×7, 万字 15×10 子桯 12.5, 钩片 20×11
  子桯 15; 棵笼子 500 高 200/300 广, 柱 4.4/尺, 榥 4×3, 鋜脚版 5×6, 棂 66×2.4;
  井亭子 1100 高 700 方, 材 12×8, 柱 4/尺, 压厦版 +85/壁 62×4, 栿 35×25, 角梁 24×24×16,
  山版 80/尺, 上椽 37/尺, 下椽 45/尺, 瓦陇条 85/尺 方 9 空 9, 搏风版 43/尺 7 厚,
  垂鱼 130 长 60 广每尺, 惹草 70 广, 鸱尾 11 长 4 广; 牌 200–800, 面 80/尺 下 +1,
  首 30 广 4 厚, 带 28, 舌 20, 楅 3/2/1, 例牌 710 = 500+210 / 610 = 500+110 / 420 = 500−80 (疑 168).
  27 theorems, zero sorry, empty axiom set.
- `YingZaoDiaoZuo.lean` — 营造法式, juan 12 雕作·旋作·竹作: 混作 8 品, 写生华 5 品,
  起突卷叶 3 品 (3 卷 > 2 > 1), 剔地洼叶 7 品 but 6 listed (疑 172);
  椽头盘子 50 径 → 10 厚, +2 分/寸, 止 12 分 / 6 分; 宝瓶 100 高 → 60 肚 33 头 20 足, +6 肚/寸;
  莲华柱顶 高 = 径/2, 柱头胡桃子 高 = 径; 浮沤 7.5/寸, 葱台钉 2 径 7 头/寸;
  宝床 香炉 70 → 35, 注子 7 肚/寸 项 3/10, 注碗 8/寸, 酒杯 7/寸, 杯盘 2/寸, 足子 4/寸,
  鼓 7 肚/寸, 鼓坐 35 → 8/寸, 杖鼓 7/6/5/2, 莲子 高 = 径/2, 荷叶 1/寸, 卷荷叶 卷 = 长/2,
  披莲 8/寸, 蓓蕾 7/寸; 佛道帐 火珠 75×30, 滴当 25×4, 瓦头子 长 = 2×径, 瓦钱子 3 止 6 / 2,
  宝柱子 15 长 8 厘/寸 (2 / 4 for 纱窗 / 车槽), 贴络门盘 高 = 径/2, 平棋钱子 10×5,
  角铃 9 件 = 3 + 6, 大铃 20 → 8 肚/寸, 盖 10, 簧 10, 子角铃 5 (20 → 10 → 5), 圆栌枓 20×32,
  虚柱莲华钱子 5 段 40→38→36→34→32, 胎子 6/寸; 造笆 经 4 片, 三档竹径 21–17 / 15–10 / ≤8,
  六椽 32–23, 四椽 12–4; 隔截编道 500 高 4 格 1+3+1 = 5 道, 拱眼壁 200 → 4 道, 150 → 3 道;
  竹栅 4 格; 雀眼网 12 篾 3 分广 10 目, 2 格, 竹贴 4 片, 木贴 20×6;
  棋文簟 1–1.5 分篾, 障日簟 2–4 分; 竹笍索 11 片 × 2 = 22, 5 股 × 4 = 20 / 3 = 15,
  15 广 4 厚, 200 尺. 19 theorems, zero sorry, empty axiom set.
- `YingZaoWaNi.lean` — 营造法式, juan 13 瓦作·泥作: 结瓦 4 + 6 = 10; 燕颔版 30×8 / 20×5, 钉 1/200 分;
  用瓦 6 档 (140×65/160×100, 120×50/140×80, 90×35/120×65, 80×35/100×60, 60×25/85×55,
  40×23/60×45) + 散瓪 3 档 (140×80, 130×70, 120×65); 衬柴栈 1+5 / 1+4 / 1+3 / 1+2, +2 无竹笆,
  荻箔 2 ≡ 苇箔 3; 垒屋脊 31 / 21 / 19 / 11–13 / 17 / 9 / 7–5 / 3, +2 per 2 间 or 2 椽,
  caps 37 / 25 / 19 / 11 / 9 / 7 / 5, 正脊 100–80 厚, 垂脊 −20, 上收 2/10 and 1/10,
  线道瓦 35 / 30 / 25; 走兽 9 品, 隔 3 or 5 瓦, 铁索 50 两头, 10 / 12 / 14 条 (5/7/9 间);
  鸱尾 900–1000 / 700–750 / 500–550 / 400–450 / 300–350 / 250–300 (「八五尺」疑, 疑 169);
  兽头 37→400, 35→350, 33→300, 31→250, 25→350, 23→300, 21→250, 19→200, 9→200, 7→180,
  7→160, 5→140 (同「七层」两值, 疑 173); 套兽/嫔伽/蹲兽/滴当火珠 6 档 120/160/8×100/80,
  100/140/6×90/70, 80/120/4×80/60, 60/100/2×60/50, 60/80/4×60/40, 40/60/4×40/30;
  火珠 150 / 200 / 250 / 300 / 350; 垒墙 400 高 100 厚 (1/4), 斜收 6 (3+3), 「厚加二尺五寸」
  vs 25 分 (疑 165); 用泥 红 15+5, 17+3+11斤8两, 青 10 灰 + 1 墨 / 11 两煤 7 钱胶,
  黄 3:1, 破灰 1:4斤8两, 麻擣 2/30, 矿石灰 8 = 10, +1/30; 画壁 粗泥 5 重 1.5 分,
  沙泥 2:1 + 7 两; 立灶 250 共高, 口径 +5 分/斗 to 1 石, 后门 70×50 +2.5/斗,
  台 150 → 125 (−2.5/斗), 隔烟 20 厚 +100 出, 烟匮 60 广 150 高, 突 300 暂用 60 方 to 120;
  釜灶 60 高, 釜口 160, 门 60×50, +5/寸, 连二 +50; 镬灶 150 高, 口 300, 门 120×90, +30/尺,
  to 800, 突 150, 斜 250 曲 1700 出 400; 茶炉 150, 面 75, 口 35, 深 40, 炒眼 60×30,
  抢风 80, 底 60, 燎杖 8; 射垛 5000 墙 2000 高 = 2000 + 2×1500, 5 峰 200/120/160,
  子垛 减高 100 厚减半, 12 踏 83 高 125 广, 踏台 120×60×40 厚 20 三踏.
  21 theorems, zero sorry, empty axiom set.
- `YingZaoCaiHua.lean` — 营造法式, juan 14 彩画作: 贴金地 5 + 5 遍; 衬色 青 2:1, 绿, 红;
  碾玉地 2 + 2 ≠ 3 (疑 160); 叠晕 4 级 (青华→三青→二青→大青) + 粉地一晕;
  五彩遍装 缘道 20 (梁栿) / 10 (栌栱), 空缘 2/3; 华文 9 品, 琐文 6 品; 飞仙 2, 飞禽 3,
  骑跨人物 5, 走兽 4, 骑跨走兽 3, 云文 2 (total 19); 碾玉 9+1 = 10 华, 6−1 = 5 琐,
  青绿 2 色; 棱间装 20 缘, 2 晕 / 3 晕 / 3 晕带红, 1 + 2 = 3;
  丹粉刷饰 白缘 1/8 (max 10, min 5), 燕尾 50–70, 1 + 2 + 1 = 4, 横白 15,
  望山子 2/3 高 2/4 厚, 八白 5/6/7 分 (100/150/200 广), 7 隔; 影作 3/5, 项子 50 止;
  杂间装 6+4, 3+7, 3+3+4, 5+5, 6+2+2; 炼桐油 5 步. 16 theorems, zero sorry, empty axiom set.
- `YingZaoZhuanYao.lean` — 营造法式, juan 15 砖作·窑作: 方砖 4 等 200/30, 170/28, 150/27, 130/25,
  条砖 130×65×25 and 120×60×20, 压阑 210×110×25, 走趄 120 (55/60/20), 趄条 115/120,
  牛头 130×65 (25/22), 砖辟 115×43, 镇子 65×20; 阶基 砖数 2/3/4/5/6 by 高, 阶头 300–350,
  细砖 10 层 / 内 8 层; 收分 1.5 / 1 / 2 / 2 / 5; 地面 1000 方 → 2 高, 3000 方 → 3,
  阶外 500 垂 2, 600 垂 3, 线道 2 周; 隔减 600–450 (−50) / 500–340 (−60), 无副阶 400–350 /
  300–240, 廊屋 300–250 / 200–160; 踏道 250 底/尺, 踏 40×100, 颊 120, 线道 20,
  8 砖 3 转, +3 砖 +1 周, 20 砖 +1 周; 慢道 500 / 400 斜长, 三瓣 +40/尺, 五瓣 3/4, 露龈 3;
  须弥坐 12 层 vs 「一十三砖」 (疑 167), 收出 10 / 3 / 15 / 7 / 5; 砖墙 50 底/尺 收 10 (粗 13);
  露道 2 + 4 砖; 城壁水道 200×60 3 并, 470 平, 110×60 沟, 180 两边, 600 散水;
  卷輂 2 / 3 并 (6 双眼心内); 接甑口 2 并 1 重; 马台 160 高 2 踏 240 / 100; 马槽 260×300,
  5 并 6 高, 3 高四边, 3 重贴垒; 井 400 水面, 砖 120×60×20 → 100 实收, 600 口 / 50 层
  = 12 口一层, 四周 200 开掘, 旧井 +10 (「每斤广八寸」疑, 疑 170);
  筒瓦 6 等 厚 = 口径/10 (60→6, 50→5, 40→4, 35→3.5, 30→3, 25→2.5);
  瓪瓦 7 等; 烧变 1+1+1+3+1 = 7 日 / 琉璃 5 日; 琉璃药 3 味, 黄丹 3 日;
  窑层 49→98, 28→56, 35→70, 21→42, 100→200, 54→108, 10→20, 5→10, 7→14, 8→16,
  57→114, 40→80 (2 寸 × 层 = 高); 大窑 2240×1800, 门 560×260, 曝窑 1540×1280 门 240,
  踏道 3840. 23 theorems, zero sorry, empty axiom set.
- `YingZaoGongXian.lean` — 营造法式, juan 16–17 功限: 土 60 斤一担, 粗重物 8 人 / 石段 5 人
  每 50 斤一功; 石 143 斤 7 两 5 钱 = 22955 钱 vs 23 × 1000 = 23000 (差 45, 疑 161);
  砖 1400 两 = 14 × 1000 ✓; 瓦 144625 分 vs 145000 分 (差 375, 疑 174);
  木 黄松 400/16 = 25, 白松 320/16 = 20, 山杂木 480/16 = 30 ✓;
  搬运 120 步 / 60 担, 70 − 20 = 50 尺, 330 / 130 担; 条墼 120×60×20 重 10 斤 200 口一功;
  磨砖 6/8/10/18/23/35 口一功; 筑基 8 方 60 尺, 碎砖 ×2; 筑城 50 尺, 供土 150/100/90/75/55
  (「一百五」脱, 疑 171), 草葽 200 / 橛 500 / 城壁 40, 墙基 120, 就土 ×2, 50 尺, 露墙 60;
  穿井 60 尺, 深 ≥5 尺 每尺减 1 至 20 止; 供作 2 / 1 / 0.5 倍;
  石作 平面 15×10 分一功, 褊棱 200 长, 墨蜡 200; 柱础 12 分 +1/1/2/3/4; 雕镌 80/50/120,
  50/30/75/100, 35/5/15/41/65, 14/11/16/26/46/56, 6/2/4/9/14/24, 16−8, 5+8;
  角石 200×80 一功, 雕 16, 师子 +6, 压地 −10, 平钑 −12; 角柱 60 两面, −25, 涩坐 20, 昇龙 15;
  阶基 1/2, 地面 300×200×60 一功, 压阑 20 雕 (−2/−16/−18);
  螭首 700 长 40 + 10, 斗八 1200 方 40 + 300, 二段一功; 踏道 1/2 二功, 副子 2;
  单钩阑 350×600 共 80, 托神 15 ×2 = 30, 华版 +40;
  材 40 尺一功 −4/等 +5/二等; 栱 令 25, 华/泥道/爪子 20, 慢 50, +5 加等,
  −2/−3/−1/−5 减等, 足材 +5/+4/+7; 枓 栌 5 +1/等, 交互 9 / 齐心 10 / 散 11 / 昂 11 一功,
  爵头华头子 1 +0.2/等;
  外檐 8–4 铺作 爪子 7/5/4/2/0, 慢 8/6/5/3/1, 交互 9/7/5/4/2, 齐心 12/10/5/5/3,
  散 36/28/20/16/8 (非二倍, 疑 162), 衬方 120/120/90/90/60, 昂栓 130/115/95/80/50,
  下昂 300/270/170 (8), 270/170 (7), 240/150 (6), 120 (5), 40 插昂 (4);
  身槽内 7–4 爪子 6/4/2/0, 慢 7/5/3/1, 华 4/3/2/1, 交互 8/6/4/2, 齐心 16/12/8/4,
  散 32/24/16/8 = 2×; 平坐 7–4 爪子 3/2/1/0, 华 4/3/2/1 (150/120/90/60), 慢 4/3/2/1,
  交互 4/3/2/1, 齐心 9/7/5/3, 散 18/14/10/6 = 2×, 耍头 270/240/210/180,
  衬方 300/270/240/210; 方桁 11/8/6/4/2 (遮版 9/7/6/4/2), 槽内 9/7/5/3 (8/6/4/2),
  平坐 5/4/3/2 (4/3/2/1), 转角 +4/10.
  28 theorems, zero sorry, empty axiom set.
- `MeiHuaQiGua.lean` — 梅花易数真诀 (李科儒): 年月日时起卦上/下卦 mod 8、动爻 mod 6,
  六十四卦名表、互卦 2·3·4 / 3·4·5 爻、变卦翻动爻、体用随动爻、五行生克 64 对计数
  (比和 14 / 用生体 12 / 体生用 12 / 体克用 13 / 用克体 13)、卦气五分 8×5、字占 ⌊n/2⌋/⌈n/2⌉、书例四验。
  16 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `XuanKongDaJie.lean` — 玄空七星打劫 (朱祖夏 第三–四章): 二十四山环、一卦三山三元龙,
  运/山/向星顺逆飞, 216 下卦局四分 (双星到向 60 / 到坐 60 / 上山下水 48 / 旺山旺向 48),
  父母三般卦 147·258·369, 七星打劫 64 局 (离 24 / 坎 24 / 三般巧卦 16), 打劫三宫 (n,n)(a,b)(b,a),
  反伏吟 48 局 (九运各六, 五运无); 底本六十四局表五处之差记入模块注释。
  10 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `XuanKongFeiXing.lean` — 玄空年月日时刻飞星 (朱祖夏 第十章): 三元九运 1864 起 20 年一运,
  年星逆行, 月星三组 (子午卯酉/辰戌丑未/寅申巳亥) 逆减, 日星六段顺逆 + 六段甲子入中星,
  时星日支三组冬至顺夏至逆, 刻星一时辰八刻顺数。12 theorems, zero sorry,
  axiom footprint propext/Classical.choice/Quot.sound.
- `XiuFangJiXiong.lean` — 修方吉凶诀 (韦旭华、陈泰达): 五虎遁月干、戊己都天煞五局与奇偶位、
  月建五行、四时土、制煞六法与化煞三法、木煞泊宫、驿马与炙退 (马前一位)、天官符 (甲子亥)、
  羊刃/飞刃、天地金神、六十甲子修方图 (月序固定、宫干支＝五虎遁)、十二太岁神煞环、太阳＝太岁+1、
  安床三合、重加真太岁 (辛卯/乙酉)。25 theorems, zero sorry,
  axiom footprint propext/Classical.choice/Quot.sound.
- `HeLuoFenJin.lean` — 河洛二十四山分金 (张成达): 52 条坐向表, 可兼十对 / 不可兼十四对,
  镜像律与邻山, 正针/兼线/空亡线; 表内两处讹字 (丙山壬向当兼午子, 未山丑向当兼坤艮)
  及酉山缺一兼线入模块作订正与见证。18 theorems, zero sorry,
  axiom footprint propext/Classical.choice/Quot.sound.
- `HeLuoShenShu.lean` — 河洛神数 (张成达): 河洛神数 2·8·1·4·3·9·7·6 顺走九宫掌,
  消砂起例 (坐山数+1)、纳水翻卦掌 (8·6·7·5·1·2·3·4)、龙法逆行 (坐山数−1),
  神数五行与宫五行、山宫对应、克格, 五子/五寅/五辰/五午/五甲/五戌 寻月日时表。
  16 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `FuYuanMingGua.lean` — 福元命卦 (古今图书集成·堪舆部 卷 675): 三元甲子 180 年,
  男上元甲子起一宫逆行、中元起巽、下元起兑; 女上元起五宫顺行、中元起坤、下元起艮;
  男五寄坤、女五寄艮; 三元各 60 年男女命卦全表与九宫遍历。11 theorems, zero sorry,
  axiom footprint propext/Classical.choice/Quot.sound.
- `NiHaiXiaYangZhai.lean` — 倪海厦阳宅布局 (26 页讲义): 八宫配六亲, 购房四件套
  (东子·东南女·西北夫妻·西南保姆), 厨房吉二凶三, 立极七法六形, 分金煞 24 山线,
  床位压东墙翻转男女, 办公室取宫 (巽/乾/坤/震)。5 theorems, zero sorry,
  axiom footprint propext/Classical.choice/Quot.sound.
- `JingMingYuanYun.lean` — 增订阳宅井明 (同治丙寅刻本) 卷三: 河图层数 5×5 断
  (层生宅/比和兴旺, 所克美中不足, 宅生层有丁无财, 宅克层有财无丁, 层克宅大凶),
  层五行 1水2火3木4金5土 十层循环, 山五行正五行 (水4 火4 木5 金5 土6),
  比和两反例 (水山一层游荡, 火山二层性烈孤寡), 三元九运 (运 n 山卦 = n, 五运寄坤,
  水卦 = 10 − 山卦, 每运 20 年), 小运五子 60 年一周。
  16 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `JingMingFangShui.lean` — 增订阳宅井明 卷二放水三合四局: 八局纳干 (丙辛庚癸壬乙甲丁),
  八局五行/生支/旺支/旺位双山/倒向 (阳局倒右、阴局倒左, 阴局生旺互换),
  28 条向局分配 (壬2 丙2 庚3 甲1, 余二十山各一), 24 山覆盖; 八局禄位 (读图补, p63–64):
  七局合十干禄、阳局禄即三合临官, 第八局纳丁书影作「辰」当「午」(影印误刻照录)。
  12 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `LvShiDuanFa.lean` — 吕氏阳宅风水断法 (吕文艺著、朱德彰整编): 24 山「山位」断 24 条与
  「水位」断 24 条, 流年财路 24 山宜山/宜水 (13 山 11 水), 三合局配属, 八双山三型
  (全山/全水/山水水), 六冲对合, 排行 (1·4·7 长房…), 男女年龄分界。
  8 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `XuanKongLiuFa.lean` — 八运玄空阳宅秘诀 (李哲明) 六十四卦飞爻: 先天八卦数,
  卦运 = [1,6,7,2,8,3,4,9][(u−1) xor (d−1)], 八纯一运、每宫八运各一,
  玄空五行 = 10 − 卦运 四行各 16 卦, 九星配运, 八宫卦序 (本卦→初→…→游魂→归魂),
  世应爻 [6,1,2,3,4,5,4,3], 64 卦双射。
  20 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `XuanKongJiuQi.lean` — 八运玄空阳宅秘诀 九星飞泊六气: 顺飞九宫序, 星五行,
  六气 (生气/旺气/泄气/死气/煞气/关煞), 每宅一关煞, 八方六气合计 8,
  人命卦九年一周 (民国元年兑、二年乾、三年五黄无卦…), 命卦九星序列。
  9 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YinJiChangSheng.lean` — 阴基阳宅风水资料 材料之八 杨公救贫长生水法: 十二双山,
  四局三合 (水申子辰/金巳酉丑/火寅午戌/木亥卯未), 长生十二位遍历十二双山,
  四生向/四旺向/四墓向十二向出方表 32 条: 正库＝本局墓, 借库＝正库顺行三位,
  禄存水/沐浴＝本局沐浴, 自旺衰方＝本局衰, 正养向绝方＝养局绝位, 墓向绝方＝本局绝位。
  14 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YinJiFangShui.lean` — 阴基阳宅风水资料 材料之十三/十五 二十四山放水两表: 内明堂放水
  24 山各一方 (名目 辅水 10 禄存 6 破军 4 文曲 2 巨门 2), 祖传杨公放水法 24 山 31 组
  (辛山条缺出方, 记书缺; 名目 巨门 8 廉贞 7 文曲 6 禄存 5 破军 5), 两表共用铁律
  「只放天干水或四维水, 不可放地支」; 两推算表 (读图补, p84/p86) 各 64 格:
  表一全合八宅游年九星, 材料十三 31/31 合表一, 材料十五 24/24 合表二,
  两表同字仅 8 格、非同源 (两套并行), 表二每行以「弼」代「辅」缺一星 (疑 195)。
  17 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `HouTianBiYing.lean` — 李胡山《后天阳宅必应》宅主星五层相生链 (b6_06, 118 页): 游年八星五行
  (木二土二金二火一水一), 八星定卦 (生气震阳、延年乾阳、天医艮阳、祸害坤阴、绝命兑阴、五鬼离、
  六煞坎), 二楼以上自梯口星起五行相生逐层上生 (阳链 震离艮乾坎、阴链 巽离坤兑坎, 水火不分阴阳),
  五层一循环 (六楼回梯口星本卦、七楼同二楼), 四正四维八例与多户八例与变宫三例共十九例逐格复算全合,
  六煞五例链阴阳随门卦、五鬼三例尽阳 (疑 213)。
  15 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `HouTianYunBu.lean` — 后天阳宅必应 楼房运补 (p69–p71): 一宫八步、一步二尺二寸、一宫十七尺六寸,
  满三宫二十四步为满, 补宫数＝⌈(步−24)/8⌉, 六档门槛 24/32/40/48/56/64 步＝52.8/70.4/88/105.6/123.2/140.8 尺,
  东四顺补 (卦退一位: 离→巽、震→艮) 西四逆补, 一卦动全盘皆动 (向恒为坐之对宫), 巽乾游年祸害寄坤,
  乙辰山阴干归禄震卦顺补成艮; 与第四批吴友本对勘坐实「115.6 台尺当为 105.6」(疑 151、198)。
  13 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `HouTianNaYin.lean` — 后天阳宅必应 六十甲子纳音三用 (p79–p96、p109–p113): 六十甲子纳音五行各十二,
  安床编六十年年五行全合纳音 (读图补回七条, 60/60 无遗无重, 疑 200; 七条正吉方另立
  `htnAnChuangJiFang7`), 四十八分金＝丙丁庚辛四干二十四干支各二分金,
  纳音土八金四火四水四木四 (重出即底本所印「土十六、金八木八水八火八」), 七十二不用分金三十六干支,
  二十四山变性五行六山一组无土, 天向人向地向各八山, 四维借禄 (巽丙、艮甲、坤庚、乾壬)。
  11 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YiYuanYun.lean` — 易缘《真传阳宅风水玄机》运表 (b6_10, 35 页): 先天八卦阳爻数 (乾三兑二离二震一
  巽二坎一艮一坤零), 二元八运年数＝9×阳爻＋6×阴爻 (坤18 巽24 离24 兑24 艮21 坎21 震21 乾27,
  上下二元各 90 共 180 年), 三元九运九运各 20 年 (上中下三元各 60), 两表同域 1864–2043,
  九神数吉五凶三半一, 二十四山坐向分金表五十二 (正针五、兼向四十七, 酉山缺一兼);
  二元八运一运二运起讫与年数差一年 (疑 210)、挨星图无起例 (疑 211)。
  12 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YiYuanAiXing.lean` — 易缘《真传阳宅风水玄机》二十四山挨星图 (p15–p20, 读图补, 疑 211):
  图以午南在上; 起例＝地母翻卦 (辅星卦) 九星: 自坐山本卦起, 依次变上、中、下、中、上、中、下七爻,
  贪1 巨2 禄3 文4 廉5 武6 破7, 本卦辅弼 8; 二十四图 192 格全与翻卦复算同, 1–8 各一见无 9,
  只八种图、每卦三山共用, 八变归本卦。
  6 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YinJiLongYun.lean` — 阴基阳宅风水资料 材料之十七 二十四山龙运山运 (p90–p94, 读图补, 疑 196):
  起例阳干起甲、阴干起乙, 干进二位、支守辰戌丑未四库, 五年一周; 起例 24 条 (丑山重出、
  缺子癸据前文举例补齐); 1993/1994 年表 96 格读出, 按起例复算合 83/96、不合 13 格逐格列名,
  年表自身两年不相接 (同山 93→94 或支变或干跳四位)。
  5 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YangZhaiAiZhong.lean` — 阳宅爱众篇 (清 张觉正佩, 四卷, 嘉庆庚申, b7_01): 九星五行阴阳表、
  星宫生克五等 (64 对划分, 逐宫吉星数 震巽 4 余六宫 5), 静宅逐门四吉四凶, 动宅基表与逐层相生
  (书二例全合), 变宅八层 (阳先/阴先两表), 四例核对 (七层图 3/7、八层图 8/8、例一 6/8、例二 4/8,
  四例五行次第皆合相生), 二图吉层位次, 化宅九层加右弼逢九还原, 分房兴败歌子息数
  (贪5 巨3 武4 廉2 文1 破2 禄3 辅0半子, 合计 20) 与 b7_02 p107 子息数相合。
  读图补证 (书 69–74 变宅/化宅图十一式, 书末批「右十二式」实只十一幅, 疑 229): 十一式层序、宜高大层位、
  层序方向、是否逆相生照录; 宜位皆在吉位内 (11/11)、相等 10/11 (例外 69 左, 疑 230); 方向自上而下 4、
  自下而上 7; 十幅层序合相生链、唯 73 左逆排; 化宅五幅末层三作右弼、二复归头层 (逢九还原);
  与定则逐层核对全合 6 幅、合 74/87 层 (变宅 34/42、化宅 40/45).
  32 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `XuanKongGongQi.lean` — 玄空下卦·山向飞星九运盘 (b7_02《玄空阳宅实例》书 99–125「廿四山九运宫气图」
  读图补证, 疑 220 结案): 下卦排盘法 (运星入中顺飞 中→乾→兑→艮→离→坎→坤→震→巽; 山星＝坐山宫之运盘星入中,
  向星＝向宫对宫同元龙之运盘星入中; 顺逆取该星本宫中同元龙之山之阴阳, 运盘星为 5 则用本山自身阴阳);
  书 99 子山午向九运×九宫×山向 162 数与复算全合; 书 100 癸山丁向与子山午向全同 (天元人元同宫八对山九运盘皆同),
  二十四山每运只 16 种盘; 书 101 丑山未向整页错位一宫 (所印每格＝复算盘顺时针下一宫, 运星同步错位, 中宫不动;
  二十四山无一相符, 疑 232).
  12 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YangGongFengShui.lean` — 杨公风水 (赣州杨公风水中心 陈荣昌, b7_03): 洪范五行二十四山
  (水8 土5 火4 金4 木3, 与通行洪范五行歌全同), 双山五行十二对, 四墓九星四局
  (起未丑辰戌, 分段 贪4 文4 武3 弼1 巨1 辅1 廉4 破2 禄4, 起处为三合长生双山之前一山),
  三合九星二匝贪狼四组 (六山一组覆满 24 山, 三起贪狼位相隔八山, 恰为生旺墓三双山之前一字),
  纳甲净阴净阳 (八组 2/2/2/2/4/4/4/4, 阳 12 阴 12), 文昌位十干 (8 干合食神之禄, 丙丁合偏财之禄),
  五鬼运财八局 (以龙卦起地母翻卦, 向得廉贞 5、水得巨门 2, 八局全合),
  九星水法变体翻卦 (变爻序 中下中上中下中, 星序 武破廉贪巨禄文, 离卦例全合, 与地母翻卦非同法)。
  19 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `ZiWeiMianXiang.lean` — 紫微面相学 (法云居士, 金星出版社, b7_05): 面相十二宫与紫微十二宫
  名目全同而次序仅三宫同位 (命宫、福德、父母), 对应为双射; 十四主星五行 (木2 金2 土3 火2 水5);
  顺合形局九组尽为五行相生, 逆合形局十一组尽为五行相克; 五行形相归主星
  (木2 金6 土6 火8 水9 条, 十四主星各归一行无一重出)。
  5 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YangZhaiMiLun.lean` — 阳宅秘论 (清 蒋平阶, 第七章「宅术敷用」, b8_01, 148 页):
  五子元遁 (年干五合分组, 子支干 = 2·组序 模 10, 六十甲子互异恰全一遍), 命宅四辰
  (宅神 = 命+5, 命墓 = 命+7, 破宅 = 命−1, 破墓 = 命+1, 亦即破宅 = 冲宅神、破墓 = 冲命墓),
  五神配十干 (青龙/明喜/仓库/白衣/盗贼各二干), 十二生肖建造年便览 60 格全合,
  定生宫 (本宫数+4 模 9, 中五男寄坤女寄艮), 五行壬运 (宅命同壬运, 宅神 = 长生+4 帝旺,
  大墓 = 长生+8 墓库, 小墓 = 大墓+6 冲; 土寄水申), 走马六壬十二将 (自辰起顺行, 吉七凶五,
  吉支 = 大通四 ∪ 小通三), 三杀官符 (官符 = 局长生+3 即临官, 三杀 = 冲官符起三位),
  带刃 (阳刃 = 禄前一位, 十干九合唯庚作「申」即禄, 疑 233; 阴刃 = 冲阳刃十干皆合),
  命龙入土 (纳音金→四季支, 木→四孟支, 水火土→四仲支); 三元六十甲子命卦表与 FuYuanMingGua 同源不另立。
  23 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YangZhaiSanYao.lean` — 阳宅三要详解 (陈泽真, 文成堂藏板, b8_02, 445 页):
  三要成局律 (门生主、主生灶、灶生门, 五行三元组 125 中恰 30 组成局, 五行三环不存在),
  八门×八主 64 对五行分类 (比和 14 相生 12 被生 12 相克 13 被克 13) 与八宅游年判准对照
  (游年吉 32 凶 32; 相生比和 26 对中 8 对游年凶, 游年吉而五行相克 2 对),
  东西四宅不许相混 ⇔ 游年四吉 (64 对逐对成立), 吉灶应期 (木 30 火 20 土 50 金 40 水 60;
  生数×10 五条中恰水灶不合, 疑 235), 四宅层数分界 (1 静 / 2–5 动 / 6–10 变 / 11–15 化),
  动宅五星顺生、变宅双金双木双土八星, 子孙歌 (贪 5 巨 3 武 4 廉 2 文 1, 破禄 0, 辅半),
  三元起宫 (上元男坎女中、中元男巽女坤、下元男兑女艮), 六甲旬起宫, 野马跳涧
  (寅起坎顺行至戌离, 去亥子丑三支); 大游年歌、九星吉凶、三元命卦与 BaZhai／FuYuanMingGua 同源。
  20 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `WangGongShenDuan.lean` — 王公阳宅神断 (金之芒辑, 集文书局, b8_03, 79 页):
  三合双山四局 (申子辰坤壬乙水、亥卯未乾甲丁木、寅午戌艮丙辛火、巳酉丑巽庚癸金, 十二支十二山各一属),
  十二支六冲、六穿、三刑, 八煞歌 (坎辰坤卯震申巽酉离亥兑巳艮寅乾午), 四大黄泉
  (庚丁坤、乙丙巽、甲癸艮、辛壬乾), 十干长生 (阳顺阴逆, 戊附申己附卯即土寄水, 与 b8_01 同口径),
  九进翻卦 (变爻序 初、中、上、中、初、中、上、中, 掩码 1,2,4,2,1,2,4,2, 九进复归本宫伏位,
  与八宅门卦异或位卦同法); 四大黄泉与 YangZhaiCuoYao 同表。
  13 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `YangZhaiChuanXinDeng.lean` — 阳宅传薪灯 (郑照煌, 堪舆丛书 1001, b8_04, 150 页):
  九星吉凶五行 (吉四凶四, 木二土二金二火一水一), 层数三分类 (1–2 静 / 3–5 动 / 6+ 变,
  与 b8_02 的 1/2–5/6–10/11–15、b7_01 的静动变化三法各异), 第一层星三爻异或定
  (坎离延年、坎离震门生气、乾巽祸害、乾巽艮门绝命), 动宅五星环 (延年金→文曲水→贪狼木→廉贞火→巨门土→延年),
  变宅八星环 (祸害土→巨门土→绝命金→延年金→文曲水→辅弼木→贪狼木→廉贞火→祸害, 相邻同/生),
  变宅＝动宅五星＋辅弼绝命祸害, 末层判据 (末层须吉且与坐山相生, 坎山五层两例 [真,假,假,真,假]),
  金先到 (上爻阴坎震坤兑延年先到, 上爻阳离巽乾艮绝命先到)。
  12 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `BaZiManHua.lean` — 八字命理漫画 (盲派令狐先生讲义本, b8_05, 130 页):
  五行生克 (木火土金水, 生 +1 克 +2 模 5, 生克各一出一入), 相乘 10 条
  (能生 5 条泄母、赖生 5 条母多灭子, 受害五行序 土金火水木), 相侮 5 条 (能克反克, 与克环五边一一对应),
  十干五行、十二支五行阴阳 (阳支恰序偶六支), 十二支类象五表 (生肖 12、季节 4、月令 (支序+10) mod 12+1、
  时辰 (23+2·序) mod 24、方向四正四隅), 天干五合化、六合 (和≡1 mod 12)、三合四局、半合 8 对、三会 4 组、
  冲 (差 6) 害 (和≡7) 破 (差 ±3) 各 6 对 (破与合恰交寅亥巳申 2 对, 合冲害破 24 对中 22 对不同), 三刑,
  属相合婚歌＝六合、忌婚歌＝六害, 排八字二例 (2010-08-14 22:37 庚寅甲申丙申己亥; 2010-11-10 14:07 庚寅丁亥甲子辛未,
  五行 2 木 1 火 1 土 2 金 2 水、阴阳各四); 十神、十二长生、遁干、刑冲合害、五合化与 SiZhu*／YiMao* 同表不另立。
  21 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `XuanKongSiJu.lean` — 玄空四局 (黄荣泰《玄空八宅经纬》251 页, b9_03): 运盘 (运星入中顺飞九宫),
  山盘 (坐山宫运星入中, 顺逆取该山阴阳), 向盘 (向宫对宫运星入中, 顺逆取向首阴阳); 九运 × 24 山向:
  216 局四类互斥穷尽 — 到山到向 48 / 上山下水 48 / 双星到山 60 / 双星到向 60 (逐运: 一运 0/0/12/12,
  二至四运 6/6/6/6, 五运 12/12/0/0, 六至八运 6/6/6/6, 九运 0/0/12/12; 一、九运无到山到向),
  全盘合十 24 局 (只在二至四、六至八运, 五运无一), 伏吟 24 局 (山盘或向盘＝洛书; 216 局无山盘＝向盘);
  书举「五运八纯卦」「字字相同」与复算不合 (疑 242), 「合十」两义并见 (疑 241), 四局例图 OCR 不全 (疑 240)。
  16 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `QianJinZhi.lean` — 祖源风水阴阳宅千金指 (现代排印本, 春·基础篇, b9_01, 98 页): 干支数目
  (干数 = 9 − 干序 mod 5, 支数 = 9 − 支序 mod 6, 五行数水火木金土 1 2 3 4 5), 三煞
  (三合局墓支后三支: 寅午戌→亥子丑, 申子辰→巳午未, 巳酉丑→寅卯辰, 亥卯未→申酉戌; 与三合局互补),
  二十四山分八宫 (每宫三字, 首位地、中位天、末位人), 地天人三盘位次 (位次 mod 3),
  双山分金 (阳支配丙庚、阴支配丁辛, 支取本局生或旺支及其六冲, 六组二十四甲子全合),
  九星明五行九行表, 岁数起宫 (每宫十岁, 九宫逆退, 男宫 5 变 2), 女命九变例 = 6 − 男宫 (模 9, 0 记 9),
  东西四命 8/8 分, 三元九运 2004 起下元八运 (八白入中顺飞); 大游年、紫白、三元九运、东西四命、
  三合长生与 BaZhai／XuanKongFeiXing／FuYuanMingGua／YinJiFangShui 同源不另立 (本批只作互校)。
  20 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `MingGuaJieFa.lean` — 玄空八宅经纬第二篇·命卦捷法 (黄荣泰, b9_03, PDF 171–251): 民国纪年捷法
  (数字根 d; 男 = (8 − d) mod 9, 女 = (d − 2) mod 9, 0 记 9), 与三元甲子命卦逐条同解
  (民国 1–300 年男 300/300、女 300/300 合), 上元甲子民国 1、中元 73、下元 145 (周期 180 年),
  五黄男寄坤女寄艮, 东四命 {坎离震巽} 西四命 {乾坤艮兑} 8/8; 底本首例「民国 7 年男命」算式与断语皆误,
  当为坎命 (疑 246, 钉死 `jf_nan7_is_kan`)。
  11 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
- `文本疑点清单.md` — the textual issues list (v44): 248 flagged problems across
  seventy-one books (太乙金镜式经 1–21, 遁甲演义 22–31, 易冒 32–44, 太乙人道命法 45–59,
  奇门遁甲统宗 60–71, 撼龙经 72–87, 第一批八种 88–113, 第二批十种 114–122, 第三批九种 123–134,
  第四批八种 135–157, 营造法式 158–174, 第五批 175–182, 第六批 183–213, 第七批 214–232, 第八批 233–235,
  第九批 236–248; b9_04 与 b7_04 同版异扫, 重出书目另记), each with position, received reading,
  this-round handling and check
  direction; plus the multi-scribe hypothesis (editorial voice in juan 10, Song-era
  additions, cross-juan system conflicts, copyist slips, recurring corrupted characters),
  the edition survey (Siku holdings, 古今图书集成, the 识典本 collations) and the juan 697–698
  retrieval record. Every machine-checked claim is reproducible in this repository.
  v23 (2026-12-24): issue 71 records that the 统宗 is not in the Siku — 术数类 holds only
  遁甲演义 (four juan), 存目 lists 黄帝奇门遁甲图 (one juan) and 奇门遁甲赋 — while the
  twelve-juan 奇门遁甲统宗大全 does print juan 4–9 charts (增补四库未收方术汇刊 19-2;
  故宫珍本丛刊 vol. 426), so the missing tables are an e-text omission, not scribal.
  v24 (2026-12-24): 撼龙经 line, sixteen issues — three star orders (72), 贪狼's unglossed
  「岩」 (73), the 作穴 table lacking 右弼 (74), 破军's seven of nine transformations (75),
  「四垣」 vs 「三垣」 (76), 36 ghost forms but five exemplars (77), five 剥换 forms (78),
  间星 lacking 左辅 (79), 六曜星 with seven names (80), 缠护 one-tier two readings (81),
  品字 three peaks with three owners (82), 高水一寸 山/阿 (83), 罗星 shape lacking 文曲 (84),
  「尖」 good and bad (85), sixteen base-text defects (86), 垣局 八九重 ambiguous (87).
  v25 (2026-12-24): download-block hypothesis assessment (section 18) — user recalled that the
  .txt downloads may have been intercepted by a web page. Checked per base text: 统宗 line 538
  is a plain 「（略）」 omission mark written by the e-text editor (the lines before and after
  run on; truncation would drop lines, not insert a mark) so the hypothesis is excluded there;
  太乙人道命法 starts at 高寿格 in the middle of juan 698 — missing head, complete tail, the
  opposite of a truncated download, so it stays open as a source/retrieval-layer candidate
  alongside the residual-copy layer (juan 697–698 already recovered from 识典本); 易冒 and
  卜筮正宗 are complete head and tail with block omissions in the middle (占诫章 + 胎产 two
  methods; seven blocks in 卜筮正宗), i.e. e-text layer, not interception; 演义, 金镜式经,
  撼龙经 have no block omissions. Also four checks for future .txt downloads (head, tail,
  grep for （略）/（缺）/未完/待续, character count against the catalogue).
  v26 (2026-12-26): 第一批八种 line, twenty-six issues (88–113) across 安宅神咒经, 六爻阳宅
  断解讲义, 阳宅阴宅秘旨, 阳宅犯煞化解归纳, 太素梅花易数, 面相学, 完整阳宅讲义笔记版 and
  紫微斗数全集 — eleven text defects (row counts, missing rows, two palace orders, a 六害
  row off by one, five corrupted 纳音 names, a 庙旺 song naming 卯 with no 卯 row), plus
  the seven Lean modules now in this repository (61 theorems, zero sorry).
  v27 (2026-12-26): 第二批十种 line, nine issues (114–122) across 11 阳宅运用篇, 13 六十四卦
  挨星, 14 阳宅制劫法 and 18 道家小六壬全集 — a chart's answer table off by two cells with a
  wrong heading (114), four corrupted 宿 names plus one variant (115), a duplicated 三宫具象
  key for 巽 (116), 赤口 as both 阳金 and a 三阴宫 (117), a 替卦 chart contradicting its own
  title and a missing chart (118), two books quoting charts with no casting rules (119),
  entry-layer typos (120), the four 宿度 attachments (121), a second flying ring order (122);
  plus the four Lean modules now in this repository (57 theorems, zero sorry).
  v28 (2026-12-26): 第三批十种 line (ten PDFs uploaded, 1,204 pages; the 小六壬全集 is byte-identical
  in text layer to batch 2's no. 18 and is dropped, leaving nine books, 1,125 pages) — twelve issues
  (123–134): the 替卦 「不用替十一山」 list printing twelve names (123), 丁山 degree 119.5 for 199.5
  (124), a 分房 verse with eleven mountains conflicting with 分房水诀 (125), the 天井放水 verse 26
  lines → 22 directions missing 巳庚 (126), 三神 阴/阳 water not defined (127), the 紫微斗数全书 scan
  ending at juan 1 (128), 理气要诀 actually 八宅 door verses (129), 斗数讲义 庙旺 notes differing
  from the quoted text (130), 公笃 金水 4 against 2+1 (131), 命宫 印堂 vs 山根 (132), the illegible
  140-page manuscript (133), the duplicate upload (134); plus the six Lean modules now in this
  repository (104 theorems, zero sorry).
  v29 (2026-12-26): 统宗 疑 60–71 second-witness check against the 1925 文明书局 edition
  (408-page OCR of the same print in GitHub Sudo-Biao/Chinese-Metaphysics-Platform) — 10 of the 11
  items read word-for-word the same as our base text (so the gaps are in the print, not the
  e-text): 四十格 39 entries (60), 玉女守门 (61), 迫表 11 (62), 六仪受制 (63), 九星所主 missing
  巳午 (64), the two 旺相 tables (65), 三奇入墓 two readings (66), 玄机赋 64 cells with four
  missing (68), 日奇门 (70); 演卦 (67) and 孤虚 (69) match on the readable parts only; 疑 71
  (卷四至卷九 局表) closed — the OCR's nine-palace charts are unreadable (32% low-confidence
  blocks, no palace labels recoverable), paid editions dropped.
  v30 (2026-12-30): 第四批十种 line (ten files uploaded, b8 阳宅摘要 = batch 3's 阳宅撮要 another
  scan, b2/b10 = 陈仲易 玄空阳宅推断 two scans of the same book; eight books remain: 690 scanned
  pages read page by page, 846-page 四柱 text layer 816k chars, 100-page 神运阳宅, 阳宅环境学 text
  layer mostly figures) — 23 issues (135–157): 阴宅风水经 no casting rules (135), duplicate scans
  (136, 153), 土/火 五行桩 both facing south (137), 三焦经 printed 19–21 (138), 羊刃 two readings
  (139), 己 长生 at 酉 vs 水土同宫申 (140), example 3 month against 五虎遁 (141), 天乙 庚, 文昌 辛子/
  辛戌, 太极 甲乙/甲己, 金舆 禄前/马前, 天罗地网 戌亥/辰 two readings (142–146), 阳宅环境学 figures
  only (147), 天劫 for 坤兑 offside (148), 辅卦 remainder not universal (149), 辅弼 two elements
  (150), 运步 115.6 not a multiple of 17.6 (151), 十二长生化九星 seven segments (152), 命卦
  formula post-2000 (154), 男禁婚年 申 printed 午 (155), 阴差阳错 11 of 12 (156), 生肖灾难年 two
  slips (157); plus the nine Lean modules now in this repository (179 theorems, zero sorry).
  v31 (2026-12-30): 营造法式 juan 4–5 line (Siku text free in 识典古籍 JZ004; ctext juan 4;
  juan 5 from 维基文库) — one issue (158): juan 4 opens 「皆以材为主」 in the ctext text
  against 「皆以材为祖」 quoted in 王海燕《营造法式译解》 and the common citation; plus the
  YingZaoFaShi module now in this repository (23 theorems, zero sorry, empty axiom set).
  v32 (2026-12-30): 营造法式 juan 3, 6–17 line (same Siku JZ004 text, 191 chapters fetched) —
  16 issues (159–174): 冬至景 1200 vs 补遗 1300 (159), 碾玉地 2+2 ≠ 3 (160), 石 per-cubic-chi
  vs per-cubic-cun off by 4.5 两 (161), 外檐 齐心枓/散枓 not 2× while both other tables are
  (162), 鳌坐碑 寸 for 尺 (163), 笏头碣 九尺寸 (164), 垒墙 厚加二尺五寸 (165), 麦䴹 九斤 (166),
  须弥坐 12 layers vs 13 砖 (167), 牌 首/舌 against the 4.2 寸 rule (168), 鸱尾 八五尺 (169),
  井 底版 每斤广八寸 (170), 筑城 每一百五 (171), 洼叶华 七品 six names (172), 兽头 七层 two
  heights (173), 瓦 per-cubic-chi vs per-cubic-cun off by 3.75 两 (174); plus nine Lean
  modules now in this repository (202 theorems, zero sorry, empty axiom set).
  v33 (2026-12-31): 第五批 b5_01–b5_10 line — 梅花易数真诀, 朱祖夏 阳宅实用风水讲义,
  韦旭华/陈泰达 阳宅修方吉凶诀, 张成达 河洛阴阳宅堪舆班教材, 古今图书集成 福元第二,
  陈雪涛 阳宅心要, 阳宅望门断 (两扫描同版), 邵伟华 中国风水全书 (残本), 倪海厦 阳宅布局;
  8 issues (175–182): 阳宅心要扉页书名「必要」(175), 望门断两扫描同版 (176), 卷末题署「故婆」
  (177), 望门断四局无土局且金局误作雪局 (178), 三元九运「60年一大轮回」(179), 中国风水全书
  260 页残本止于第15章 (180), 聚水二十四宫名缺四宫而甲乙重出 (181), 倪海厦「丁山葵向」与
  八煞黄泉环文 (182); plus eight Lean modules now in this repository (113 theorems, zero sorry,
  axiom footprint propext/Classical.choice/Quot.sound).
  v34 (2026-12-31): 第六批 b6_01–b6_05 line (first five of the ten) — 增订阳宅井明
  (同治丙寅 1866 刻本), 吕文艺/朱德彰 吕氏阳宅风水断法, 李哲明 八运玄空阳宅秘诀 (402 页),
  阴基、阳宅风水资料 (167 页; b6_04 与 b6_05 同扫描重封装, 167/167 内嵌图像 MD5 相同,
  分号入账, 主 b6_04 / 副 b6_05); 15 issues (183–197): 两本同扫描重封装 (183), 二十四山
  纳八宫「戌乾亥处东北方」当作西北方、「戌巳土」当作戊己土 (184), 井明河图层数比和两反例
  (185), 井明放水 G2 生旺 OCR 不清与阴局生旺互换系推定 (186), 井明 28 条兼向分配不齐
  (187), 井明九运水卦 OCR 作「六白」当作「一白」(188), 井明作者署名「井林」待核 (189),
  吕氏 24 山断语 OCR 讹字 (190), 玄空秘诀目录「火天大有 3 火」当作「3 木」(191),
  玄空秘诀 p70「兑宅」实为坤宅 (192), 阴基资料材料十三辛山条缺出方 (193), 阴基资料
  「不出丙午」当作「水出丙午」(194), 阴基资料两表名目互异 (195), 阴基资料龙运/山运起例
  与表不符未入模 (196), 阴基资料门楼玉辇经排法顺逆未明未入模 (197); plus seven Lean
  modules now in this repository (86 theorems, zero sorry, axiom footprint
  propext/Classical.choice/Quot.sound).
  v35 (2026-12-31): 第六批 b6_06–b6_10 line (the last five of the ten) — 李胡山《后天阳宅必应》
  (118 页双页合拍), 民国四年《麻衣相法》全集 (34 页石印), 餐霞道人《阴宅集要》(82 页, 乾隆己巳 1749 序),
  《阳宅汇易》(古本黑版, 上海会文堂民国三年, 版心《阳宅大全》卷五至卷十, 126 页), 易缘《真传阳宅风水玄机》
  (35 页, 皇极玄机风水系列); 16 issues (198–213): 与吴友本同门异书运步/变宫对勘 (198, 坐实疑 151:
  115.6 当为 105.6), 八宅放水两本记法 (199), 安床编七条缺 (200), 四十八分金「戊己土分用」 (201),
  十二长生代换九星取病位 (202), 八宅论长生 (203), 麻衣无起例 (204), 麻衣十二宫异同 (205),
  阴宅集要形法无起例 (206), 阴宅集要水法未列全表 (207), 汇易与八宅游年同构无起例 (208),
  汇易题名与版心卷次 (209), 易缘二元八运一运二运差一年 (210), 易缘挨星图无起例 (211),
  易缘分金表五十二条缺一兼 (212), 六煞五鬼链阴阳未立明文 (213); plus five Lean modules now in this
  repository (50 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound).
  v36 (2027-01-01): 第五、六批读图补证 (batch56 read-map, 170–400 dpi, no OCR) — six items
  re-read: 疑 200 安床编七条补回 (60/60 纳音), 疑 211 易缘挨星图起例破解 (地母翻卦九星, 24 图
  192 格全核, new module YiYuanAiXing), 疑 193 书原文如此, 疑 195 两放水推算表读出且非同源
  (YinJiFangShui +7 theorems), 疑 196 龙运山运起例读出、96 格合 83 (new module YinJiLongYun),
  疑 207 结案 (原书无表); JingMingFangShui +3 禄位 theorems, HouTianNaYin +1 (七条吉方);
  22 new theorems, zero sorry. 余项 (186/188/181/190/199/213/212/177/175) 未及处理.
  v37 (2027-01-01): external catalogue collation (典津 + 广州大典) — 疑 189 结案: 作者清 邓颖出字遂识,
  世居东莞怀德乡, 副题《康宁药石》; 广州大典著录「清 鄧遂識 撰」清刻本 广东省立中山图书馆藏
  (总第 382 册), 《东莞历史文献丛书》第 29 册收四卷首一卷; 「吾友郑子」系「吾友邓子」OCR 讹.
  疑 175 结案: 正名《阳宅心要》 陈雪涛著 台湾武陵出版社 2002 (349 页). 疑 177 部分: 通行题
  《秘传阳宅望门断》 叶九升撰 民国八年上海大成书局石印本 15 页. 同作者另书《阴宅井明》二卷
  (乾隆四十二年刻本) 新见线索. 典津其余六书 0 条. No new theorems.
  v38 (2027-01-01): external same-text / same-source collation — 疑 177 结案: 卷末题署当作
  「故婺葉九升先生著」, 「故婆」为「婺」之 OCR 讹; 同文全文 (微信转录 2026-03-16, 民国八年上海大书局
  印行本) 卷末作「故婺叶九升先生著 全书终」, 识典《地理大成》SDZJ0178 卷首题「古婺葉九升先生手輯」
  互证 (叶泰字九升, 安徽婺源人). 疑 181 对勘补证: 《中国风水全书》第 9 章聚水方向与民间三合派
  《用水法·聚水之吉凶》同源, 据同源本补全书所脱丑辰巽申四宫 (丑同源本亦无名; 辰卧龙水、巽旺气水
  又名青龙伏水、申白虎水), 订三处串行 (甲宫白虎水→申宫白虎水, 震地三阴水→辰地卧龙水,
  乙宫旺气水→巽宫旺气水); 原书 p114 影印未读, 不结案. 未及处理: 疑 186/188/190/199/212/213
  (皆待读图). No new theorems.
  v39 (2027-01-01): 第七批五本 line (b7_01–b7_05) — 清 张觉正佩《阳宅爱众篇》四卷 106 页 (嘉庆庚申,
  八宅派), 张渊理《玄空阳宅实例》170 页 (育林), 赣州杨公风水中心 陈荣昌《阴阳宅风水教程》99 页,
  凌德修《阴阳宅杖眼法》159 页, 法云居士《紫微面相学（全新增订版）》137 页 (金星); 五本共 671 页
  全为无文字层扫描本, 逐页 OCR 通读. 3 new pure-core modules in this repository
  (YangZhaiAiZhong 23 + YangGongFengShui 19 + ZiWeiMianXiang 5 = 47 theorems, zero sorry,
  axiom footprint propext/Classical.choice/Quot.sound): 九星星宫生克与动变二化三宅、分房子息数;
  洪范五行、四墓九星、三合九星二匝贪狼、纳甲净阴净阳、文昌位食神禄、五鬼运财＝地母翻卦、
  九星水法变体翻卦; 面相十二宫与紫微十二宫对应、十四主星五行、顺合逆合形局. 去重: b7_02 玄空飞星/
  城门诸表与库中重, 只取 p107 子息数互补; b7_03 地母翻卦 (YiYuanAiXing)、八宅翻卦 (BaZhai)、
  命卦 (FuYuanMingGua)、紫白飞布 (XuanKongFeiXing)、间层飞星 (HouTianYangZhai) 皆同源不另立;
  b7_04《杖眼法》纯形法案例判不入模 (全书无排盘术语). 疑 214–228 (15 条): 变宅四例与定则不合、
  二图计数方向相反、八层图首层廉贞而图注称绝命、二歌 OCR 残; 玄空大卦挨星诀只十二山、
  五运寄宫口径两说、廿四山九运宫气图 OCR 不可读; 文昌位丙丁不合食神禄、三合九星诀缺第四句、
  五鬼运财与九星水法非同法、放水诀与三合九星同组而异起、流年文昌诀与年干文昌歌不合;
  书名「杖眼」讹作「长眼」; 逆合标目重复、两套流年法并列.
  v40 (2027-01-01): 第七批读图补证 (batch7, 300–450dpi) — 疑 220 廿四山九运宫气图读出: 每山一页, 圆心嵌当运盘,
  下方八小格为余八运; 书 99 子山午向 162 数全合玄空下卦复算 (new pure-core module XuanKongGongQi, 12 theorems),
  书 100 癸山丁向与子山午向全同 (24 山只 16 盘), 书 101 丑山未向整页错位一宫 (疑 232);
  b7_01 书 69–74 变宅/化宅图十一式逐幅读出 (YangZhaiAiZhong 23→32 theorems): 宜位皆在吉位内、相等 10/11,
  方向自上而下 4 自下而上 7, 与定则全合 6 幅、合 74/87 层, 化宅末层三右弼二还九还原; 疑 215/216/220 结案,
  疑 214 增证未结, 新出疑 229 (化宅十二式实十一幅)、230 (69 左图注疑脱「一五」)、231 (74 左/74 右环注作兑宅格局)、
  232 (丑山未向页错位). 21 new theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound.
  v41 (2027-01-02): 第八批五本 (b8_01 清 蒋平阶《阳宅秘论》148 页, b8_02 陈泽真《阳宅三要详解》445 页,
  b8_03 金之芒辑《王公阳宅神断》79 页, b8_04 郑照煌《阳宅传薪灯》150 页, b8_05《八字命理漫画》130 页; 共 952 页)
  逐页 OCR (150dpi) 与关键表读图 (150–220dpi). 5 new pure-core modules in this repository
  (YangZhaiMiLun 23 + YangZhaiSanYao 20 + WangGongShenDuan 13 + YangZhaiChuanXinDeng 12 + BaZiManHua 21
  = 89 theorems, zero sorry, axiom footprint propext/Classical.choice/Quot.sound; 核验 `_check_batch8.lean`
  89 条 #print axioms): 五子元遁与五神、命宅四辰、定生宫、五行壬运、走马六壬、三杀官符、带刃、命龙入土;
  三要成局 30 组、门主 64 对五行与游年对照、东西四宅等价游年吉、吉灶应期、四宅层数、三元起宫、野马跳涧;
  三合双山四局、六冲六穿三刑、八煞、四大黄泉、十干长生、九进翻卦; 九星五行吉凶、层数三分类 1–2/3–5/6+、
  动宅五星环、变宅八星环、末层判据、金先到; 五行乘侮、十二支类象、五合六合三合半合三会、冲害破、婚配歌、排八字例.
  去重四组: 组① b8_02 ↔ 八宅三要系 (BaZhai／FuYuanMingGua 同源), 组② b8_03 ↔ 八宅游年系
  (九进翻卦＝卦位异或; 四大黄泉与 YangZhaiCuoYao 同表), 组③ b8_01/b8_04 ↔ 阳宅撮要／玄空系
  (层数分界三书三法: b8_04 1–2/3–5/6+ vs b8_02 1/2–5/6–10/11–15 vs b7_01 静动变化), 组④ b8_05 ↔ 四柱系
  (与 SiZhu*／YiMao* 同表, 补乘侮、支类象、半合三会六破、婚配歌、排盘例). 疑 233–235 (3 条):
  庚刃在申不合禄前一位; 五虎遁与五子元遁两法并存; 吉灶应期水灶取成数. 89 new theorems, zero sorry.
  v42 (2027-01-02): 第八批疑点外部对勘 — 疑 233 结案 (孤例): 《钦定协纪辨方书》卷三十四「本年禄前一位为羊刃, 对冲为飞刃」, 庚禄申 → 羊刃酉、飞刃卯; 诸家阳刃表亦作庚酉, 本书「庚申」既非刃亦非飞刃, 书数照录. 疑 235 结案 (原文如此): 通行本《阳宅三要》与《重编阳宅三要》同作「水灶应六十日后」, 非陈泽真改字, 属原书取数不纯. 疑 234 未得旁证仍挂. 补缺线索 (未核): b8_03 可查集文书局《王公阳宅神断 金马玉堂宝鉴合编》284 页本; b8_04 可查进源书局 2007《阳宅传薪灯》294 页本. No new theorems.
  v43 (2027-01-02): 第八批两书缺页核清 — 底本 PDF 不缺页, 系 OCR 批次漏跑 (b8_03 p6/7/54/55, b8_04 p64); 补跑后 OCR 全齐 (79/79, 150/150), 内容为歌诀/游年/诸星本位/合村大势/村宅断验/戊己都天煞与堆煞, 无新硬表, 不入模; 候选他本无免费全文, 补缺线索销账. No new theorems.
  v44 (2027-01-02): 第九批五本 (b9_01《祖源风水阴阳宅千金指》98 页, b9_02《安徽相法风水阳宅》401 页,
  b9_03 黄荣泰《玄空八宅经纬》251 页, b9_04 凌德修《阴阳宅杖眼法》158 页, b9_05 蒋大鸿《阳宅指南》83 页
  嘉庆丁卯尹一勺注; 共 991 页) 逐页 OCR 与关键起例表回原图核字. 3 new pure-core modules
  (XuanKongSiJu 16 + QianJinZhi 20 + MingGuaJieFa 11 = 47 theorems, zero sorry, axiom footprint
  propext/Classical.choice/Quot.sound; 核验 `_check_batch9.lean` 47 条 #print axioms: 40 三公理、4 仅 propext、3 无公理):
  玄空四局 216 局四类统计 (48/48/60/60)、全盘合十 24 局、伏吟 24 局; 干支数目、三煞、地天人三盘、双山分金、
  九星明五行、岁数起宫与女命九变、三元九运 2004; 民国纪年命卦捷法 (数字根式) 与三元甲子 300 年逐条同解.
  去重七组: 组① b9_01 游年/紫白/三元/命卦/三合长生 ↔ BaZhai／XuanKongFeiXing／FuYuanMingGua／YinJiFangShui,
  组② b9_01 五项新表 → QianJinZhi, 组③ b9_02 卦象/双山/游年/三煞/楼层/择日神煞/十神 全为库中已有 (不入模),
  组④ b9_03 玄空四局统计 → XuanKongSiJu, 组⑤ b9_03 八宅经纬游年与排山掌同源、命卦捷法 → MingGuaJieFa,
  组⑥ b9_04 ↔ 第七批 b7_04 同版异扫 (重出; 158 页 595×833 pt vs 159 页 273×400 pt; 书页 311/312 缺、
  p112–158 共 47 页同一图重复、无结语页; 疑 226 继续适用; 第九批实际新增底本四本),
  组⑦ b9_05 三元阳宅歌诀无起例表 (卷首 1–21 页全缺、霉斑重, 不入模). 疑 236–248 (13 条):
  干支数目与太玄数分系、三煞段窜句、女命变例衍字、年岁起宫 2004→2006 不合逆退序; 四局例图未核、
  合十两义并见、五运八纯卦与复算不合、命卦捷法首例误; 卷首 21 页全缺、正卦条缺三局、跋年丁巳与刊年丁卯差十年;
  安徽相法章次互见 (p57–63 页眉作第二章、p400 作第十四章)、第五章「依八卦断吉凶」整章脱漏. 47 new theorems, zero sorry.
- `data/` — the base texts the modules were checked against:
  - `Zhouyi.txt` — the received Zhouyi, all ten wings: 彖 象 文言 系辞 说卦 序卦 杂卦
    (说卦/杂卦 collated against the Daizhi repository copy; the rest from the user's source).
  - `TaiYiJinJingShiJing_SK1615.txt` — 太乙金镜式经, ten juan, Siku text (识典古籍 SK1615).
  - `TaiYiRenDao_697.txt`, `TaiYiRenDao_698.txt` — 太乙人道命法, 古今图书集成·艺术典
    juan 697–698 (GJTS17), the two juan restored 2026-12-23: juan 697 noisy OCR (the
    七十二局 tables unusable), juan 698 clean, 467 lines.
  - `TaiYiRenDao_base.txt` — 太乙人道命法 base text as supplied by the user (2,571 lines,
    62,862 non-space chars): begins at 高寿格, the middle of juan 698, and runs to the end of
    juan 702; it lacks juan 697 and the first half of juan 698 (the head), the tail is complete.
  - `DunJiaYanYi.txt` — 遁甲演义, four juan.
  - `YiMao.txt` — 易冒 base text; `YiMao_shidian.txt` — the 识典本 (康熙三年蟾溪草堂刻本),
    which keeps 占诫章第九十一 and the 动变/子属 blocks dropped from the base text.
  - `QiMenTongZong.txt` — 奇门遁甲统宗, twelve juan (849 lines, 46,483 non-space chars);
    juan 4–9, the 72-ju tables, are marked 「（略）」 in the base text, so only the ju
    numbers survive, through the 72-ju song of juan 1.
  - `HanLongJing.txt` — 撼龙经, one juan, seven-character verse (68 lines, 35 paragraphs,
    798 sentences, 12,766 non-space chars), converted from the user's GB18030 file.
  - `BuShiZhengZong.txt` — 卜筮正宗 base text; `BuShiZhengZong_full.txt` — the filled-in
    working text (seven blocks restored from 识典 HY0057 and a collated reference, one
    misnumbered heading corrected, every insertion marked 【补自…】/【补文完】).
- `docs/` — the reading reports (HTML): 太乙金镜式经卷一至五对勘报告,
  太乙人道命法通读与形式化候选, 遁甲演义通读与形式化候选, 易冒通读与形式化候选,
  卜筮正宗通读报告, 卜筮正宗底层四律, 四部古籍底层规律对照, 奇门遁甲统宗通读与形式化候选,
  撼龙经通读与形式化候选, 第一批八种底层规律对照 (七模块落地后：取数→取模、模 5 生克、
  三爻异或、奇偶配对、缺角律), 第二批十种古籍通读与形式化候选, 第二批底层规律对照
  (四模块落地后：两套九位环、一个奇偶、一张五行), 第三批十种古籍通读与形式化候选,
  第三批底层规律对照 (六模块落地后：环序取数、对宫对冲、三元与八干四维、取模 9/12、
  河图±5、九十九岁分段), 第四批十种古籍通读与形式化候选 (九模块落地后：十二长生统一轴、
  九宫取模、双山环、经穴数合计、表里与生成环).

Calibration run for a pipeline: propose, dedup, pin. This one is pinned and known —
exactly what a calibration should catch.
