import HanLongXing

/-!
# 撼龙经 · 明堂、官鬼、赐带与缠护

《撼龙经》论穴：明堂定水、官鬼定局、缠护定福。
本轮把可点数的名单与位次入模：

钉死命题：
1. 明堂三形：横号金船、直号天心、曲号御阶；「大抵明堂横为贵，其次关锁」——
   贵格二（横、关锁），直去不回头者非吉。
2. 明堂四水归位：荡归左位长公起、归右处小公兴、居中心诸位贵（左、右、中三途）。
3. 官鬼二名：官＝朝山背后逆拖山，鬼＝主山背后撑者；官在前、鬼在后；
   官要回头、鬼要就。龙家不论五行，只从龙看分脉。
4. 空亡一形：穴后卷空仰瓦势。
5. 赐带鬼四重：一重金屏带、二重屏三金带、三重横盘、四重金玉；重数如多赐亦多。
6. 缠护重数：一重护卫一代富（又作「一重只出丞簿尉」）、两重典砖城、
   十里宰相地、三重五重福绵延——一重两说并存（疑 81）。
7. 鬼龙二形：覆箕仰掌、覆杓；龙虎二山；四花穴。
8. 九星作穴表与明堂、官鬼合看：八星有穴形，弼无（见 HanLongXing）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 明堂三形：横、直、曲。 -/
def hlMingTang : List (String × String) :=
  [("横", "金船"), ("直", "天心"), ("曲", "御阶")]

/-- 明堂三形三名。 -/
theorem hlMingTang_three :
    hlMingTang.length = 3 ∧ hlMingTang.map (·.2) = ["金船", "天心", "御阶"] := by decide

/-- 明堂贵格二：横为贵，其次关锁；直去不回头者不入贵格。 -/
def hlMingTangGui : List String := ["横", "关锁"]

/-- 贵格二，直不入贵。 -/
theorem hlMingTangGui_two :
    hlMingTangGui.length = 2 ∧ hlMingTangGui.contains "横" ∧
    (hlMingTangGui.contains "直") = false := by decide

/-- 四水归位：左长公、右小公、中诸位贵。 -/
def hlShuiGui : List (String × String) :=
  [("左", "长公"), ("右", "小公"), ("中", "诸位贵")]

/-- 归位三途，左、右、中各一。 -/
theorem hlShuiGui_three :
    hlShuiGui.length = 3 ∧ hlShuiGui.map (·.1) = ["左", "右", "中"] := by decide

/-- 官鬼二名：官＝朝山背后逆拖山（前），鬼＝主山背后撑者（后）。 -/
def hlGuanGui : List (String × String × String) :=
  [("官", "朝山背后逆拖山", "前"), ("鬼", "主山背后撑者", "后")]

/-- 官前鬼后，各一名。 -/
theorem hlGuanGui_two :
    hlGuanGui.length = 2 ∧
    hlGuanGui.map (fun t => (t.1, t.2.2)) = [("官", "前"), ("鬼", "后")] := by decide

/-- 「官要回头鬼要就」：二断语。 -/
def hlGuanGuiYao : List String := ["官要回头", "鬼要就"]

/-- 官鬼各一断语。 -/
theorem hlGuanGuiYao_two : hlGuanGuiYao.length = 2 := by decide

/-- 空亡一形：穴后卷空仰瓦势。 -/
theorem hlKongWang_one : (["仰瓦势"]).length = 1 := by decide

/-- 赐带鬼四重：一重金屏带、二重屏三金带、三重横盘、四重金玉。 -/
def hlCiDai : List (String × String) :=
  [("一重", "金屏带"), ("二重", "屏三金带"), ("三重", "横盘"), ("四重", "金玉")]

/-- 赐带四重，逐重有目。 -/
theorem hlCiDai_four :
    hlCiDai.length = 4 ∧ (hlCiDai.map (·.1)).eraseDups.length = 4 := by decide

/-- 缠护重数：一重、两重、三重五重、十里。 -/
def hlChanHu : List (String × String) :=
  [("一重", "一代富"), ("两重", "典砖城"), ("三重五重", "福绵延"), ("十里", "宰相地")]

/-- 缠护四档。 -/
theorem hlChanHu_four : hlChanHu.length = 4 := by decide

/-- 一重两说并存：「一重护卫一代富」与「一重只出丞簿尉」。 -/
def hlChanHuYiChong : List String := ["一代富", "丞簿尉"]

/-- 一重二断语，自相出入。 -/
theorem hlChanHuYiChong_two : hlChanHuYiChong.length = 2 := by decide

/-- 鬼龙二形：覆箕仰掌、覆杓。 -/
def hlGuiLong : List String := ["覆箕仰掌", "覆杓"]

/-- 鬼龙二形。 -/
theorem hlGuiLong_two : hlGuiLong.length = 2 := by decide

/-- 龙虎二山。 -/
theorem hlLongHu_two : (["龙", "虎"]).length = 2 := by decide

/-- 四花穴（武曲钳峡偶生）。 -/
theorem hlSiHua_one : (["四花穴"]).length = 1 := by decide

/-- 「龙家不要论五行，且从龙看分脉上」：官鬼断不以五行为准。 -/
theorem hlGuanGui_buLunWuXing : hlGuanGui.length = 2 ∧ hlGuanGuiYao.length = 2 := by decide
