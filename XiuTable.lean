/-!
# 阳宅制劫 · 二十四山天星廿八宿表（底本《陈雪涛 阳宅制劫法》pp.12–13）

钉死命题：
1. 二十四山各配一天星、一正宿；24 天星互异、24 正宿互异。
2. 另有四宿（危月燕、心月狐、张月鹿、毕月乌）作「五行宿度」附于子、甲、午、酉四山：
   24 正宿＋4 附宿＝28 宿，二十八宿全齐且无重。
3. 正字二十八宿按七曜（木火土金水日月）各四宿；底本宿名五行分布为 木4 火3 土3 金4 水6 日4 月4，
   差在四处讹字：柳木樟（柳土獐）、井水犴（井木犴）、觜水猴（觜火猴）、昂日鸡（昴日鸡）；
   另壁水獝为壁水貐之异体（疑）。
4. 八卦五行：乾兑金、离火、震巽木、坎水、艮坤土（金2 火1 木2 水1 土2）。
5. 制劫取克：坐坎卦山正曜在辰为亢金龙（金），劫在震（木），以金克木制之。

纯 core Lean 4.36，零 sorry，公理面在 {propext, Classical.choice, Quot.sound} 内。
-/

/-- 一山一行：山、天星、正宿、附宿（五行宿度）、天星异名。 -/
structure XiuRow where
  shan : String
  tianxing : String
  su : String
  fu : List String
  alias : List String
  deriving Inhabited

/-- 二十四山表（书 pp.12–13，右起列序，宿名存底本字形）。 -/
def xiuRows : List XiuRow :=
  [⟨"壬","天辅","室火猪",[],["阴权"]⟩,
   ⟨"子","天垒","虚日鼠",["危月燕"],["阳光","太阴"]⟩,
   ⟨"癸","阴光","女土蝠",[],["天漠","瑶光","北道"]⟩,
   ⟨"丑","天厨","牛金牛",[],["牵牛"]⟩,
   ⟨"艮","天市","斗木獬",[],["阳枢","天枢"]⟩,
   ⟨"寅","天培","箕水豹",[],["功曹"]⟩,
   ⟨"甲","阴玑","尾火虎",["心月狐"],["天统","天苑"]⟩,
   ⟨"卯","天命","房日兔",[],["天理","阳衡","廉贞","阿香"]⟩,
   ⟨"乙","天官","氐土貉",[],["骑官"]⟩,
   ⟨"辰","天罡","亢金龙",[],["天罗","地户","亢金"]⟩,
   ⟨"巽","太乙","角木蛟",[],["阳璇"]⟩,
   ⟨"巳","天屏","轸水蚓",[],["天堂","明堂","赤蛇"]⟩,
   ⟨"丙","太微","翼火蛇",[],["天贵","阴枢"]⟩,
   ⟨"午","阳权","星日马",["张月鹿"],["天马","天广","太阳","游魂","炎精"]⟩,
   ⟨"丁","南极","柳木樟",[],["天柱","寿星","阴闇"]⟩,
   ⟨"未","天常","鬼金羊",[],["太常","鬼金"]⟩,
   ⟨"坤","天镜","井水犴",[],["天钺","老阴","阴玄","玄戈"]⟩,
   ⟨"申","天关","参水猿",[],["传送"]⟩,
   ⟨"庚","天汉","觜水猴",[],["阴衡"]⟩,
   ⟨"酉","少微","昂日鸡",["毕月乌"],["阳闿"]⟩,
   ⟨"辛","天乙","胃土雉",[],["阴璇"]⟩,
   ⟨"戌","天魁","娄金狗",[],["鼓盆","娄金"]⟩,
   ⟨"乾","天廄","奎木狼",[],["阳机","北极","亢阳","节钺"]⟩,
   ⟨"亥","天皇","壁水獝",[],["天门","紫微"]⟩]

/-- 正字二十八宿（同序：廿四正宿在前，四附宿在后）。 -/
def xiuZheng : List String :=
  ["室火猪","虚日鼠","女土蝠","牛金牛","斗木獬","箕水豹","尾火虎","房日兔",
   "氐土貉","亢金龙","角木蛟","轸水蚓","翼火蛇","星日马","柳土獐","鬼金羊",
   "井木犴","参水猿","觜火猴","昴日鸡","胃土雉","娄金狗","奎木狼","壁水貐",
   "危月燕","心月狐","张月鹿","毕月乌"]

/-- 廿八宿（底本字形）总表：廿四正宿＋四附宿。 -/
def xiuAll : List String :=
  xiuRows.map (·.su) ++ (xiuRows.map (·.fu)).flatten

/-- 宿名第二字为五行（七曜）：角木蛟取「木」。 -/
def xiuWxOf (su : String) : String :=
  match su.toList with
  | _ :: c :: _ =>
    (match c with
     | '木' => "木"
     | '火' => "火"
     | '土' => "土"
     | '金' => "金"
     | '水' => "水"
     | '日' => "日"
     | '月' => "月"
     | _ => "")
  | _ => ""

/-- 数某五行之宿。 -/
def xiuCount (l : List String) (wx : String) : Nat :=
  (l.filter (fun s => xiuWxOf s == wx)).length

/-- 八卦五行。 -/
def xiuGuaWx : List (String × String) :=
  [("乾","金"),("兑","金"),("离","火"),("震","木"),("巽","木"),("坎","水"),("艮","土"),("坤","土")]

/-- 取卦之五行。 -/
def xiuGuaWxOf (g : String) : String :=
  ((xiuGuaWx.filter (fun p => p.1 == g)).map (·.2)).headD ""

/-- 五行相克。 -/
def xiuKe : List (String × String) :=
  [("金","木"),("木","土"),("土","水"),("水","火"),("火","金")]

/-! ## 一、二十四山表 -/

/-- 二十四山：24 行、24 山互异、24 天星互异、24 正宿互异。 -/
theorem xiuRows_24 :
    xiuRows.length = 24 ∧
    (xiuRows.map (·.shan)).eraseDups.length = 24 ∧
    (xiuRows.map (·.tianxing)).eraseDups.length = 24 ∧
    (xiuRows.map (·.su)).eraseDups.length = 24 := by decide

/-- 四附宿恰在子、甲、午、酉四山。 -/
theorem xiuFu_4 :
    (xiuRows.filter (fun r => !r.fu.isEmpty)).map (·.shan) = ["子","甲","午","酉"] ∧
    (xiuRows.map (·.fu)).flatten = ["危月燕","心月狐","张月鹿","毕月乌"] := by decide

/-- 二十四山天星异名共 52 条。 -/
theorem xiuAlias_52 :
    (xiuRows.map (·.alias)).flatten.length = 52 := by decide

/-! ## 二、二十八宿 -/

/-- 廿四正宿＋四附宿＝28 宿，全齐且无重。 -/
theorem xiuSu_28 :
    xiuAll.length = 28 ∧ xiuAll.eraseDups.length = 28 ∧
    xiuAll.length = xiuRows.length + (xiuRows.map (·.fu)).flatten.length := by decide

/-- 底本宿名与正字二十八宿异者五处（四讹一异体）。 -/
theorem xiuSu_diff :
    (xiuAll.zip xiuZheng).filter (fun p => p.1 != p.2) =
      [("柳木樟","柳土獐"),("井水犴","井木犴"),("觜水猴","觜火猴"),
       ("昂日鸡","昴日鸡"),("壁水獝","壁水貐")] := by decide

/-- 正字二十八宿七曜各四。 -/
theorem xiuZheng_wx4 :
    xiuZheng.length = 28 ∧ xiuZheng.eraseDups.length = 28 ∧
    xiuCount xiuZheng "木" = 4 ∧ xiuCount xiuZheng "火" = 4 ∧
    xiuCount xiuZheng "土" = 4 ∧ xiuCount xiuZheng "金" = 4 ∧
    xiuCount xiuZheng "水" = 4 ∧ xiuCount xiuZheng "日" = 4 ∧
    xiuCount xiuZheng "月" = 4 := by decide

/-- 底本宿名五行分布：木4 火3 土3 金4 水6 日4 月4。 -/
theorem xiuDiBen_wx :
    xiuCount xiuAll "木" = 4 ∧ xiuCount xiuAll "火" = 3 ∧
    xiuCount xiuAll "土" = 3 ∧ xiuCount xiuAll "金" = 4 ∧
    xiuCount xiuAll "水" = 6 ∧ xiuCount xiuAll "日" = 4 ∧
    xiuCount xiuAll "月" = 4 := by decide

/-! ## 三、八卦五行与制劫 -/

/-- 八卦五行：八卦全，金2 火1 木2 水1 土2。 -/
theorem xiuGuaWx_8 :
    xiuGuaWx.length = 8 ∧ (xiuGuaWx.map (·.1)).eraseDups.length = 8 ∧
    (xiuGuaWx.filter (fun p => p.2 == "金")).length = 2 ∧
    (xiuGuaWx.filter (fun p => p.2 == "火")).length = 1 ∧
    (xiuGuaWx.filter (fun p => p.2 == "木")).length = 2 ∧
    (xiuGuaWx.filter (fun p => p.2 == "水")).length = 1 ∧
    (xiuGuaWx.filter (fun p => p.2 == "土")).length = 2 := by decide

/-- 制劫取克：坎卦正曜亢金龙（金）制震木之劫。 -/
theorem xiuZhiJie :
    xiuWxOf "亢金龙" = "金" ∧
    xiuGuaWxOf "震" = "木" ∧
    xiuGuaWxOf "坎" = "水" ∧
    xiuKe.contains ("金","木") = true := by decide

/-- 相克表五条：五行各一出一入。 -/
theorem xiuKe_5 :
    xiuKe.length = 5 ∧ (xiuKe.map (·.1)).eraseDups.length = 5 ∧
    (xiuKe.map (·.2)).eraseDups.length = 5 := by decide
