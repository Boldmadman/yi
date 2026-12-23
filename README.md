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
  Klein four-group action; orbit structure 64 = 4×2 + 12×4.
- `HuTi.lean` — the interlocking trigrams (互): exactly sixteen distinct 互卦,
  self-互 only 乾坤, second-generation 互 lands in 乾坤既济未济.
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
- `文本疑点清单.md` — the textual issues list: twenty flagged problems with positions,
  received readings, and check directions, plus the multi-scribe hypothesis
  (editorial voice in juan 10, Song-era additions, cross-juan system conflicts,
  copyist slips, recurring corrupted characters). Every machine-checked claim is
  reproducible in this repository.
- `data/Zhouyi.txt` — the received text, all ten wings: 彖 象 文言 系辞 说卦 序卦 杂卦.
  说卦/杂卦 collated against the Daizhi repository copy; the rest from the user's source.

Calibration run for a pipeline: propose, dedup, pin. This one is pinned and known —
exactly what a calibration should catch.
