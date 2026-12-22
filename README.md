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
- `data/Zhouyi.txt` — the received text, all ten wings: 彖 象 文言 系辞 说卦 序卦 杂卦.
  说卦/杂卦 collated against the Daizhi repository copy; the rest from the user's source.

Calibration run for a pipeline: propose, dedup, pin. This one is pinned and known —
exactly what a calibration should catch.
