/-!
# 公笃相法 · 流年运限、起运、十二宫、五官五星（底本《公笃相法》千相老师精华校订版）

钉死命题：
1. 流年运限八段：耳 14、额 16、眉 4、目 6、鼻 10、人中 10、水星 15、四围地支 24，
   合计 99；八段首尾相接恰分 1–99，每岁恰属一段（耳 1–14、额 15–30、眉 31–34、目 35–40、
   鼻 41–50、人中 51–60、水星 61–75、地支 76–99）。男顺女逆只改行运方向，不改分段长度。
2. 达摩起运：水 1、金 3、土 4、火 5、木 2，五数恰为 1..5 的一个排列（合计 15）。
3. 公笃起运：主形 水 1 火 2 金 2 木 4 土 5（合计 14）；底本兼形十对之值以「主形×2」的尺度给出：
   相克四对（金木 6、木土 9、水火 3、金火 4）＝主形二数和之半（主形和 28，半 14 之对半）；
   相生三对（水木 10、木火 12、火土 14）＝主形二数和；
   金水一对 8 ≠ 金 4＋水 2＝6，而恰＝达摩金 6（3×2）＋水 2＝8 → 记作底本自相矛盾之疑点；
   十对（五生五克）中兼形只列八对，缺水土、金土两对。
4. 十二宫部位十二事：命宫印堂、财帛宫鼻、父母宫日角至辅角、弟兄宫两眉、
   妻妾宫目尾奸门鱼尾、子女宫泪堂卧蚕、官禄宫上至发际下至印堂及日月角、田宅宫两目、
   奴仆宫地阁（两腮之侧）、疾厄宫山根年寿之左右、福德宫眉尾稜骨、迁移宫山林下至辅角（边城驿马）；
   十二宫名互异、十二部位互异。
5. 命宫两说：十二宫图说「命宫即印堂」，底本他处屡言「命宫即山根」，两说互异；
   而山根又属疾厄宫（山根年寿之左右），三处并存 → 记作底本异说之疑点。
6. 五官：眉保寿官、目监察官、鼻审辨官、口出纳官、耳采听官，五器官与五官名各各互异。
7. 五星：两耳金木、额火、鼻土、口水，五星各一而部位四处（耳两见）。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 表内下标。 -/
def gdIdx (s : String) (l : List String) : Nat :=
  match l with
  | [] => 0
  | a :: t => if a == s then 0 else 1 + gdIdx s t

/-- 查表取字。 -/
def gdVal (l : List (String × String)) (p : String) : String :=
  match l with
  | [] => ""
  | (a, v) :: t => if a == p then v else gdVal t p

/-- 查表取数。 -/
def gdValN (l : List (String × Nat)) (p : String) : Nat :=
  match l with
  | [] => 0
  | (a, v) :: t => if a == p then v else gdValN t p

/-! ## 一、流年运限 -/

/-- 流年运限八段（底本：耳 14、额 16、眉 4、目 6、鼻 10、人中 10、水星 15、四围地支 24）。 -/
def gdYunXian : List (String × Nat) :=
  [("耳",14),("额",16),("眉",4),("目",6),("鼻",10),("人中",10),("水星",15),("四围地支",24)]

/-- 把段长表展开为起止区间（自 1 起，首尾相接）。 -/
def gdSegsAux (start : Nat) (l : List (String × Nat)) : List (String × Nat × Nat) :=
  match l with
  | [] => []
  | (n, k) :: t => (n, start, start + k - 1) :: gdSegsAux (start + k) t

/-- 流年运限八段之起止岁。 -/
def gdSegs : List (String × Nat × Nat) := gdSegsAux 1 gdYunXian

/-- 流年运限八段：合计 99，八名互异，展开为 1–14 / 15–30 / 31–34 / 35–40 / 41–50 / 51–60 / 61–75 / 76–99。 -/
theorem gdYunXian_99 :
    gdYunXian.length = 8 ∧
    (gdYunXian.map (·.2)).sum = 99 ∧
    (gdYunXian.map (·.1)).eraseDups.length = 8 ∧
    gdYunXian.all (fun p => p.2 > 0) = true ∧
    gdSegs = [("耳",1,14),("额",15,30),("眉",31,34),("目",35,40),
              ("鼻",41,50),("人中",51,60),("水星",61,75),("四围地支",76,99)] := by decide

/-- 九十九岁逐岁归属：每岁恰落一段，八段无重叠无空隙，合为 1–99 全覆盖。 -/
theorem gdYunXian_partition :
    (List.range 99).all (fun k =>
      (gdSegs.filter (fun s => s.2.1 <= k + 1 && k + 1 <= s.2.2)).length == 1) = true := by decide

/-- 段首累进：每段起点＝前段终点加一，末段终点 99。 -/
theorem gdYunXian_chain :
    gdSegs.all (fun s => s.2.1 <= s.2.2) = true ∧
    (gdSegs.map (fun s => s.2.2)).getLast? = some 99 ∧
    gdSegs.getD 1 ("",0,0) = ("额",15,30) ∧
    gdSegs.getD 7 ("",0,0) = ("四围地支",76,99) := by decide

/-! ## 二、达摩起运与公笃起运 -/

/-- 达摩起运：水 1、金 3、土 4、火 5、木 2。 -/
def gdDamo : List (String × Nat) :=
  [("水",1),("金",3),("土",4),("火",5),("木",2)]

/-- 达摩起运以「二数」尺度给出（×2）。 -/
def gdDamo2 : List (String × Nat) := gdDamo.map (fun p => (p.1, 2 * p.2))

/-- 公笃主形起运：水 1、火 2、金 2、木 4、土 5。 -/
def gdMain : List (String × Nat) :=
  [("水",1),("火",2),("金",2),("木",4),("土",5)]

/-- 公笃主形起运以「二数」尺度给出（×2：水 2、火 4、金 4、木 8、土 10）。 -/
def gdMain2 : List (String × Nat) := gdMain.map (fun p => (p.1, 2 * p.2))

/-- 达摩起运：五数恰为 1..5 的排列，合计 15。 -/
theorem gdDamo_perm :
    gdDamo.length = 5 ∧
    (gdDamo.map (·.2)).sum = 15 ∧
    (gdDamo.map (·.2)).eraseDups.length = 5 ∧
    gdDamo.all (fun p => 1 <= p.2 && p.2 <= 5) = true := by decide

/-- 主形起运：合计 14，×2 得 28；与达摩唯水同（1），余四皆异。 -/
theorem gdMain_sum :
    gdMain.length = 5 ∧
    (gdMain.map (·.2)).sum = 14 ∧
    (gdMain2.map (·.2)).sum = 28 ∧
    gdMain2 = [("水",2),("火",4),("金",4),("木",8),("土",10)] ∧
    gdValN gdMain "水" = gdValN gdDamo "水" ∧
    gdValN gdMain "金" != gdValN gdDamo "金" ∧
    gdValN gdMain "土" != gdValN gdDamo "土" ∧
    gdValN gdMain "火" != gdValN gdDamo "火" ∧
    gdValN gdMain "木" != gdValN gdDamo "木" := by decide

/-! ## 三、兼形十对 -/

/-- 五行五名。 -/
def gdWx5 : List String := ["水","火","金","木","土"]

/-- 五行十对（五生五克之无序对，按 gdWx5 顺序取 i<j）。 -/
def gdAllPairs : List (String × String) :=
  [("水","火"),("水","金"),("水","木"),("水","土"),
   ("火","金"),("火","木"),("火","土"),
   ("金","木"),("金","土"),("木","土")]

/-- 底本兼形八对（值以主形×2 的尺度给出）：水木 10、金木 6、木土 9、金水 8、水火 3、木火 12、火土 14、金火 4。 -/
def gdJianXing2 : List (String × Nat) :=
  [("水木",10),("金木",6),("木土",9),("水金",8),
   ("水火",3),("火木",12),("火土",14),("火金",4)]

/-- 兼形八对之无序对。 -/
def gdJianPairs : List (String × String) :=
  [("水","木"),("金","木"),("木","土"),("水","金"),
   ("水","火"),("火","木"),("火","土"),("火","金")]

/-- 相克四对（金克木、木克土、水克火、火克金）。 -/
def gdKePairs : List (String × String) :=
  [("金","木"),("木","土"),("水","火"),("火","金")]

/-- 相生三对（水生木、木生火、火生土；对按五行序写作 水木、火木、火土）。 -/
def gdShengPairs : List (String × String) :=
  [("水","木"),("火","木"),("火","土")]

/-- 兼形八对：无序对互异，皆在十对之中；十对仅缺水土、金土两对。 -/
theorem gdJianXing_8 :
    gdJianXing2.length = 8 ∧
    gdJianPairs.eraseDups.length = 8 ∧
    gdJianPairs.all (fun p => gdAllPairs.contains p) = true ∧
    gdAllPairs.length = 10 ∧
    (gdAllPairs.filter (fun p => !gdJianPairs.contains p)) = [("水","土"),("金","土")] ∧
    gdAllPairs.eraseDups.length = 10 := by decide

/-- 八对分属生克：相克四对、相生四对，各四不重。 -/
theorem gdJianXing_shengke :
    (gdKePairs.filter (fun p => gdJianPairs.contains p)).length = 4 ∧
    (gdShengPairs.filter (fun p => gdJianPairs.contains p)).length = 3 ∧
    gdJianPairs.contains ("水","金") = true ∧
    gdKePairs.all (fun p => gdJianPairs.contains p) = true := by decide

/-- 相克四对＝主形二数和之半（以×2 尺度：兼形值＝二数主形之和折半）。 -/
theorem gdKe_half :
    gdKePairs.all (fun p =>
      gdValN gdJianXing2 (p.1 ++ p.2) ==
        (gdValN gdMain2 p.1 + gdValN gdMain2 p.2) / 2) = true := by decide

/-- 相生三对＝主形二数之和（以×2 尺度：兼形值＝二数主形之和）。 -/
theorem gdSheng_sum :
    gdShengPairs.all (fun p =>
      gdValN gdJianXing2 (p.1 ++ p.2) ==
        gdValN gdMain2 p.1 + gdValN gdMain2 p.2) = true := by decide

/-- 金水一对之疑：底本作 8，而主形金 4＋水 2＝6；改用达摩金 6（3×2）＋水 2 恰为 8。 -/
theorem gdJinShui_anomaly :
    gdValN gdJianXing2 "水金" = 8 ∧
    gdValN gdMain2 "金" + gdValN gdMain2 "水" = 6 ∧
    gdValN gdDamo2 "金" + gdValN gdDamo2 "水" = 8 ∧
    gdValN gdJianXing2 "水金" != gdValN gdMain2 "金" + gdValN gdMain2 "水" := by decide

/-! ## 四、十二宫部位 -/

/-- 十二宫部位十二事（底本十二宫图说）。 -/
def gdGong12 : List (String × String) :=
  [("命宫","印堂"),("财帛宫","鼻"),("父母宫","日角至辅角"),("弟兄宫","两眉"),
   ("妻妾宫","目尾奸门鱼尾"),("子女宫","泪堂卧蚕"),
   ("官禄宫","上至发际下至印堂及日月角"),("田宅宫","两目"),
   ("奴仆宫","地阁（两腮之侧）"),("疾厄宫","山根年寿之左右"),
   ("福德宫","眉尾稜骨"),("迁移宫","山林下至辅角（边城驿马）")]

/-- 十二宫：十二名互异、十二部位互异、无空部位。 -/
theorem gdGong12_distinct :
    gdGong12.length = 12 ∧
    (gdGong12.map (·.1)).eraseDups.length = 12 ∧
    (gdGong12.map (·.2)).eraseDups.length = 12 ∧
    gdGong12.all (fun p => p.2 != "") = true ∧
    gdVal gdGong12 "命宫" = "印堂" ∧
    gdVal gdGong12 "财帛宫" = "鼻" ∧
    gdVal gdGong12 "田宅宫" = "两目" ∧
    gdVal gdGong12 "疾厄宫" = "山根年寿之左右" := by decide

/-- 命宫两说：图说命宫即印堂，底本他处屡言命宫即山根；两说互异，山根又属疾厄宫。 -/
theorem gdMingGong_two :
    gdVal gdGong12 "命宫" = "印堂" ∧
    gdVal gdGong12 "疾厄宫" = "山根年寿之左右" ∧
    "印堂" != "山根" ∧
    gdVal gdGong12 "命宫" != "山根" := by decide

/-! ## 五、五官与五星 -/

/-- 五官：眉保寿官、目监察官、鼻审辨官、口出纳官、耳采听官。 -/
def gdWuGuan : List (String × String) :=
  [("眉","保寿官"),("目","监察官"),("鼻","审辨官"),("口","出纳官"),("耳","采听官")]

/-- 五官：五器官互异、五官名互异，五官名尽以「官」字收尾（底本五名）。 -/
theorem gdWuGuan_5 :
    gdWuGuan.length = 5 ∧
    (gdWuGuan.map (·.1)).eraseDups.length = 5 ∧
    (gdWuGuan.map (·.2)).eraseDups.length = 5 ∧
    gdWuGuan.map (·.1) = ["眉","目","鼻","口","耳"] ∧
    gdWuGuan.map (·.2) = ["保寿官","监察官","审辨官","出纳官","采听官"] := by decide

/-- 五官与十二宫部位之别：五官论官名，十二宫论部位，两表器官名不混（五官之器皆见于十二宫部位首字与否不必论，只记两表各自互异）。 -/
theorem gdWuGuan_distinct :
    (gdWuGuan.map (·.1)).eraseDups.length = 5 ∧
    (gdWuGuan.map (·.2)).eraseDups.length = 5 ∧
    (gdGong12.map (·.1)).eraseDups.length = 12 := by decide

/-- 五星：两耳金木、额火、鼻土、口水。 -/
def gdWuXing : List (String × String) :=
  [("金","耳"),("木","耳"),("火","额"),("土","鼻"),("水","口")]

/-- 五星：五行各一，部位四处而耳两见。 -/
theorem gdWuXing_5 :
    gdWuXing.length = 5 ∧
    (gdWuXing.map (·.1)).eraseDups.length = 5 ∧
    (gdWuXing.map (·.2)).eraseDups.length = 4 ∧
    (gdWuXing.filter (fun p => p.2 == "耳")).length = 2 ∧
    gdWuXing.map (·.1) = ["金","木","火","土","水"] := by decide
