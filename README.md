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
- `文本疑点清单.md` — the textual issues list: twenty flagged problems with positions,
  received readings, and check directions, plus the multi-scribe hypothesis
  (editorial voice in juan 10, Song-era additions, cross-juan system conflicts,
  copyist slips, recurring corrupted characters). Every machine-checked claim is
  reproducible in this repository.
- `data/Zhouyi.txt` — the received text, all ten wings: 彖 象 文言 系辞 说卦 序卦 杂卦.
  说卦/杂卦 collated against the Daizhi repository copy; the rest from the user's source.

Calibration run for a pipeline: propose, dedup, pin. This one is pinned and known —
exactly what a calibration should catch.
