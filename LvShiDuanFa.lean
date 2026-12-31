/-!
# 吕氏阳宅风水断法：二十四山山水断、流年财路、应期与排行

底本：吕文艺著、朱德彰整编《吕氏阳宅风水断法》（五十三章本，pdf 53 页）。

钉死命题：
1. 二十四山位序（书中断语次序）：子丑寅卯辰巳午未申酉戌亥、甲乙丙丁庚辛壬癸、乾坎艮巽。
2. 「山」＝阳性的、刚健的：厨房、土堆、烟囱、大型家具、电视、音响等；
   「水」＝阴性的、柔弱的：厕所、鱼缸、门口、水坑、自来水进出口等。
3. 山位、水位各二十四条流年吉凶断语（山所在方位／水所在方位各 24 条）。
4. 流年财路二十四山山水配属：子山、丑水、寅水、卯山、辰山、巳山、午水、未山、
   申山、酉水、戌水、亥水、甲山、乙山、丙山、丁水、庚水、辛水、壬山、癸山、
   乾水、坤山、巽山、艮水（13 山 11 水）。
5. 应期：吉凶应在「代表该山方位的干或支」的流年，或其「对冲」干支的流年。
6. 排行（胎次）：1·4·7 为长房、2·5·8 为二房、3·6·9 为三房；男女分算，
   流产计男胎，女孩排行不计流产。
7. 年龄阶段：男 1–16 少年、17–32 青年、33–48 中年、49– 老年；
   女 1–14 少女、15–28 青年、29–42 中年、43– 老年。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

namespace LvShiDuanFa

/-- 二十四山位序（书中断语次序）。 -/
def lvShan : List String :=
  ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥",
   "甲","乙","丙","丁","庚","辛","壬","癸","乾","坤","艮","巽"]

/-- 山所在方位的二十四条断语。 -/
def lvShanDuan : List String :=
  ["主男风流好赌，但能发财",
   "主出不正道之人，破财或耗财",
   "主出医师僧道或学易之人，破财或耗财",
   "主能发血光之财，亦主男乱",
   "主发财，亦主出不正派之人",
   "主发财，出文人",
   "主破财，出风流淫乱之人，事业发展受阻",
   "主发财，人丁行为不正",
   "主生女儿漂亮",
   "主口舌官非，血光之灾",
   "主官司打架斗殴",
   "主子女不成器",
   "发财",
   "出文人或官",
   "主子女患眼病，破耗财",
   "主家中有人常年患病",
   "主官司，斗殴",
   "主家中人易患肝肺之疾",
   "发财，女主家",
   "发财，女主家",
   "主老人寿短，家长不主事",
   "主妇女健康能干，勤劳致富",
   "主难生难养男孩，破财",
   "主妇女把持家政，勤劳致富"]

/-- 水所在方位的二十四条断语。 -/
def lvShuiDuan : List String :=
  ["主破财耗财",
   "主发财",
   "主发财",
   "主能富则难得子",
   "主女人有病或风流",
   "主女人从妓或不正道",
   "主发财，事业进步",
   "主出盗贼之人",
   "主女儿风流或夭亡",
   "主发财，但人丁风流易破家",
   "主易出犯法入狱之人",
   "主寿不长",
   "主贫穷",
   "主淫乱乱伦",
   "主发财",
   "主出文人才子",
   "主如有军人易当官",
   "主富贵，女儿倩丽",
   "主贫穷破财",
   "主妇女不易生育",
   "主出文人，寿命长",
   "主妇女淫乱或疾病身",
   "主人聪明，出大中专学生并发财",
   "主女儿风流，易嫁岁数大之人"]

/-- 流年财路：二十四山宜见山（true）或宜见水（false）；末四位依山序为乾水、坤山、艮水、巽山。 -/
def lvCaiLu : List Bool :=
  [true,false,false,true,true,true,false,true,true,false,false,false,
   true,true,true,false,false,false,true,true,false,true,false,true]

/-- 地支六冲。 -/
def lvChong (z : String) : String :=
  match z with
  | "子" => "午" | "午" => "子"
  | "丑" => "未" | "未" => "丑"
  | "寅" => "申" | "申" => "寅"
  | "卯" => "酉" | "酉" => "卯"
  | "辰" => "戌" | "戌" => "辰"
  | "巳" => "亥" | "亥" => "巳"
  | _ => "?"

/-- 胎次（排行）→ 房分：1·4·7 长房、2·5·8 二房、3·6·9 三房。 -/
def lvFang (k : Nat) : Nat := (k - 1) % 3

/-- 男命年龄阶段：0 少年、1 青年、2 中年、3 老年。 -/
def lvAgeMale (a : Nat) : Nat :=
  if a ≤ 16 then 0 else if a ≤ 32 then 1 else if a ≤ 48 then 2 else 3

/-- 女命年龄阶段：0 少女、1 青年、2 中年、3 老年。 -/
def lvAgeFemale (a : Nat) : Nat :=
  if a ≤ 14 then 0 else if a ≤ 28 then 1 else if a ≤ 42 then 2 else 3

/-- 山位、水位断语各二十四条，与二十四山一一对应。 -/
theorem lv_duan_len :
    lvShan.length = 24 ∧ lvShanDuan.length = 24 ∧ lvShuiDuan.length = 24 := by decide

/-- 断语次序与山序对齐：首条为子（男风流好赌能发财／破财耗财），
末条为巽（妇女把持家政／女儿风流易嫁岁数大之人）。 -/
theorem lv_duan_ends :
    lvShan.getD 0 "" = "子" ∧ lvShanDuan.getD 0 "" = "主男风流好赌，但能发财" ∧
    lvShuiDuan.getD 0 "" = "主破财耗财" ∧
    lvShan.getD 23 "" = "巽" ∧ lvShanDuan.getD 23 "" = "主妇女把持家政，勤劳致富" ∧
    lvShuiDuan.getD 23 "" = "主女儿风流，易嫁岁数大之人" := by decide

/-- 流年财路二十四山：宜山者 13、宜水者 11。 -/
theorem lv_cailu_counts :
    lvCaiLu.length = 24 ∧ lvCaiLu.count true = 13 ∧ lvCaiLu.count false = 11 := by decide

/-- 三合局中水局三山（申子辰）皆宜见山，火局三山（寅午戌）皆宜见水。 -/
theorem lv_cailu_sanhe :
    [0,4,8].map (fun i => lvCaiLu.getD i false) = [true,true,true] ∧
    [2,6,10].map (fun i => lvCaiLu.getD i false) = [false,false,false] ∧
    [1,5,9].map (fun i => lvCaiLu.getD i false) = [false,true,false] ∧
    [3,7,11].map (fun i => lvCaiLu.getD i false) = [true,true,false] := by decide

/-- 八双山（壬子癸／丑艮寅／甲卯乙／辰巽巳／丙午丁／未坤申／庚酉辛／戌乾亥）
的山水配属只有三型：全山（壬子癸、甲卯乙、辰巽巳、未坤申）、全水（丑艮寅、庚酉辛、戌乾亥）、山水水（丙午丁）。 -/
theorem lv_cailu_shuangshan :
    [18,0,19].map (fun i => lvCaiLu.getD i false) = [true,true,true] ∧
    [1,22,2].map (fun i => lvCaiLu.getD i false) = [false,false,false] ∧
    [12,3,13].map (fun i => lvCaiLu.getD i false) = [true,true,true] ∧
    [14,6,15].map (fun i => lvCaiLu.getD i false) = [true,false,false] ∧
    [7,21,8].map (fun i => lvCaiLu.getD i false) = [true,true,true] ∧
    [4,23,5].map (fun i => lvCaiLu.getD i false) = [true,true,true] ∧
    [16,9,17].map (fun i => lvCaiLu.getD i false) = [false,false,false] ∧
    [10,20,11].map (fun i => lvCaiLu.getD i false) = [false,false,false] := by decide

/-- 应期：六冲为对合，无自冲，且冲其所冲复归本位。 -/
theorem lv_chong :
    lvChong "子" = "午" ∧ lvChong "午" = "子" ∧
    lvChong "丑" = "未" ∧ lvChong "未" = "丑" ∧
    lvChong "寅" = "申" ∧ lvChong "申" = "寅" ∧
    lvChong "卯" = "酉" ∧ lvChong "酉" = "卯" ∧
    lvChong "辰" = "戌" ∧ lvChong "戌" = "辰" ∧
    lvChong "巳" = "亥" ∧ lvChong "亥" = "巳" := by decide

/-- 排行：胎次一至九依次为长、二、三、长、二、三、长、二、三房。 -/
theorem lv_fang :
    (List.range 9).map (fun i => lvFang (i + 1)) = [0,1,2,0,1,2,0,1,2] := by decide

/-- 年龄阶段分界：男 16/17、32/33、48/49；女 14/15、28/29、42/43。 -/
theorem lv_age :
    lvAgeMale 16 = 0 ∧ lvAgeMale 17 = 1 ∧ lvAgeMale 32 = 1 ∧ lvAgeMale 33 = 2 ∧
    lvAgeMale 48 = 2 ∧ lvAgeMale 49 = 3 ∧
    lvAgeFemale 14 = 0 ∧ lvAgeFemale 15 = 1 ∧ lvAgeFemale 28 = 1 ∧ lvAgeFemale 29 = 2 ∧
    lvAgeFemale 42 = 2 ∧ lvAgeFemale 43 = 3 := by decide

end LvShiDuanFa
