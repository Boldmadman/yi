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
- `文本疑点清单.md` — the textual issues list (v31): 158 flagged problems across
  forty-one books (太乙金镜式经 1–21, 遁甲演义 22–31, 易冒 32–44, 太乙人道命法 45–59,
  奇门遁甲统宗 60–71, 撼龙经 72–87, 第一批八种 88–113, 第二批十种 114–122, 第三批九种 123–134,
  第四批八种 135–157, 营造法式 158), each with position, received reading,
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
