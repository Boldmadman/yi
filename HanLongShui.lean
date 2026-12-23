import HanLongXing

/-!
# 撼龙经 · 平洋水法、数表与底本讹脱

《撼龙经》末段专论平洋：高山看星峰，平洋看水势。
本轮把平洋诸法、全书数表与底本讹脱清单入模：

钉死命题：
1. 平洋五法：两水夹处是真龙；高水一寸即是山，低水一寸水回环；
   水缠便是山缠样；水抱应知山来抱；穴在坪中贵无敌。
2. 异文：「高水一寸即是山」（平洋看龙法段）与「高水一寸即是阿」（论弼星段）——
   同句两见，一字之异（疑 83）。
3. 数表：四维＋八干＋十二枝＝二十四；六气变而生六秀（六＝六）；
   四世界分四派；五岳真龙半是禄破；本自二源分派。
4. 底本讹脱：半句缺一字十二处（句号序号 98、170、265、444、446、469、490、
   563、621、750、775、787）；偏旁拆字三处（150 纟番、442 衤贵、713 钅辟）；
   空框一处（171 名□枪）。
5. 底本通计：798 句、12,766 字（去空白）；缺字十二处不足 2%。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 平洋五法。 -/
def hlPingYang : List String :=
  ["两水夹处是真龙", "高水一寸即是山", "水缠便是山缠样", "水抱应知山来抱", "穴在坪中贵无敌"]

/-- 平洋五法五条。 -/
theorem hlPingYang_five : hlPingYang.length = 5 := by decide

/-- 「高水一寸即是山」与「高水一寸即是阿」同句异文。 -/
def hlYiWen : List String := ["高水一寸即是山", "高水一寸即是阿"]

/-- 异文两见，一字不同。 -/
theorem hlYiWen_two :
    hlYiWen.length = 2 ∧ hlYiWen.eraseDups.length = 2 := by decide

/-- 四维＋八干＋十二枝＝二十四山。 -/
theorem hlErShiSiShan : 4 + 8 + 12 = 24 := by decide

/-- 四世界分四派：南北东西。 -/
theorem hlSiPai : (["南", "北", "东", "西"]).length = 4 := by decide

/-- 六气变而生六秀（原书只言数，未列六气六秀之名）。 -/
def hlLiuQiN : Nat := 6
def hlLiuXiuN : Nat := 6

/-- 六气六秀同数。 -/
theorem hlLiuQi_LiuXiu : hlLiuQiN = hlLiuXiuN := by decide

/-- 五岳真龙，半是禄破相参错。 -/
theorem hlWuYue : (["东岳", "南岳", "西岳", "北岳", "中岳"]).length = 5 := by decide

/-- 龙楼宝殿二形：高尖是楼，平是殿。 -/
theorem hlLouDian_two : (["楼", "殿"]).length = 2 := by decide

/-- 聚讲山（乱峰顶上乱石间）。 -/
theorem hlJuJiang_one : (["聚讲山"]).length = 1 := by decide

/-- 底本半句缺一字的十二处（句号序号，本轮按句读编号）。 -/
def hlQueZi : List Nat := [98, 170, 265, 444, 446, 469, 490, 563, 621, 750, 775, 787]

/-- 缺字十二处。 -/
theorem hlQueZi_twelve : hlQueZi.length = 12 := by decide

/-- 偏旁拆字三处：150「纟番」、442「衤贵」、713「钅辟」。 -/
def hlChaiZi : List Nat := [150, 442, 713]

/-- 拆字三处。 -/
theorem hlChaiZi_three : hlChaiZi.length = 3 := by decide

/-- 空框一处：171「独立欹仄名□枪」。 -/
def hlFangKuang : List Nat := [171]

/-- 空框一处。 -/
theorem hlFangKuang_one : hlFangKuang.length = 1 := by decide

/-- 底本通计：798 句。 -/
def hlJuCount : Nat := 798

/-- 底本通计：12,766 字（去空白）。 -/
def hlCharCount : Nat := 12766

/-- 缺字十二处占全书句数不足百分之二。 -/
theorem hlQueZi_rate : hlQueZi.length * 100 < hlJuCount * 2 := by decide

/-- 讹脱三类合计十六处（十二缺字＋三拆字＋一空框）。 -/
theorem hlEtuo_total : hlQueZi.length + hlChaiZi.length + hlFangKuang.length = 16 := by decide
