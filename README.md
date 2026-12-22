# yi

The received order of the Zhouyi, one hexagram = six bits, bottom line first.

Eight of the sixty-four are their own inverse: 乾 坤 颐 大过 坎 离 中孚 小过.
The other fifty-six pair up under inversion, none left out. Checked, not assumed.

Pure core Lean 4.36. Zero sorry. Axiom footprint: propext, Classical.choice, Quot.sound.

- `KingWen.lean` — the sequence and its inversion structure.
- `data/Zhouyi.txt` — the received text, all ten wings: 彖 象 文言 系辞 说卦 序卦 杂卦.
  说卦/杂卦 collated against the Daizhi repository copy; the rest from the user's source.

Calibration run for a pipeline: propose, dedup, pin. This one is pinned and known —
exactly what a calibration should catch.
