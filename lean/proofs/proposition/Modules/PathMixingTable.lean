import PathMixingTableSeven

noncomputable section
namespace A60.Words.Table

theorem w8_nil (n s : ℚ) :
    walks n s 8 (M []) = 1680*n^4 + 3360*n^3*s^2 - 5040*n^3 + 840*n^2*s^4 - 5040*n^2*s^2 + 5740*n^2 + 56*n*s^6 - 420*n*s^4 + 2240*n*s^2 - 2310*n + s^8 := by
  rw [go n s 7 _ (by decide +kernel), advance_nil]
  simp only [w7_nil,
    w7_1]
  ring

theorem w8_1 (n s : ℚ) :
    walks n s 8 (M [1]) = 6720*n^3*s + 3360*n^2*s^3 - 20160*n^2*s + 336*n*s^5 - 5040*n*s^3 + 22960*n*s + 8*s^7 - 168*s^5 + 2240*s^3 - 9240*s := by
  rw [go n s 7 _ (by decide +kernel), advance_1]
  simp only [w7_1,
    w7_11,
    w7_2,
    w7_nil]
  ring

theorem w8_11 (n s : ℚ) :
    walks n s 8 (M [1,1]) = 6720*n^3 + 10080*n^2*s^2 - 30240*n^2 + 1680*n*s^4 - 25200*n*s^2 + 51520*n + 56*s^6 - 1680*s^4 + 18480*s^2 - 31920 := by
  rw [go n s 7 _ (by decide +kernel), advance_11]
  simp only [w7_11,
    w7_111,
    w7_12,
    w7_1]
  ring

theorem w8_111 (n s : ℚ) :
    walks n s 8 (M [1,1,1]) = 20160*n^2*s + 6720*n*s^3 - 70560*n*s + 336*s^5 - 10080*s^3 + 70560*s := by
  rw [go n s 7 _ (by decide +kernel), advance_111]
  simp only [w7_111,
    w7_1111,
    w7_112,
    w7_11]
  ring

theorem w8_1111 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1]) = 20160*n^2 + 20160*n*s^2 - 90720*n + 1680*s^4 - 40320*s^2 + 114240 := by
  rw [go n s 7 _ (by decide +kernel), advance_1111]
  simp only [w7_1111,
    w7_11111,
    w7_1112,
    w7_111]
  ring

theorem w8_11111 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,1]) = 40320*n*s + 6720*s^3 - 100800*s := by
  rw [go n s 7 _ (by decide +kernel), advance_11111]
  simp only [w7_11111,
    w7_111111,
    w7_11112,
    w7_1111]
  ring

theorem w8_111111 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,1,1]) = 40320*n + 20160*s^2 - 120960 := by
  rw [go n s 7 _ (by decide +kernel), advance_111111]
  simp only [w7_111111,
    w7_1111111,
    w7_111112,
    w7_11111]
  ring

theorem w8_1111111 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,1,1,1]) = 40320*s := by
  rw [go n s 7 _ (by decide +kernel), advance_1111111]
  simp only [w7_1111111,
    cutoff n s 7 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    w7_111111]
  ring

theorem w8_11111111 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,1,1,1,1]) = 40320 := by
  rw [go n s 7 _ (by decide +kernel), advance_11111111]
  simp only [cutoff n s 7 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,1,1,2]) (by decide +kernel),
    w7_1111111]
  ring

theorem w8_1111112 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,1,1,2]) = 20160 := by
  rw [go n s 7 _ (by decide +kernel), advance_1111112]
  simp only [cutoff n s 7 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,1,3]) (by decide +kernel),
    w7_1111111,
    cutoff n s 7 (M [1,1,1,1,1,2,2]) (by decide +kernel),
    w7_111112]
  ring

theorem w8_111112 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,1,2]) = 20160*s := by
  rw [go n s 7 _ (by decide +kernel), advance_111112]
  simp only [w7_111112,
    cutoff n s 7 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,3]) (by decide +kernel),
    w7_111111,
    cutoff n s 7 (M [1,1,1,1,2,2]) (by decide +kernel),
    w7_11112]
  ring

theorem w8_111113 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,1,3]) = 6720 := by
  rw [go n s 7 _ (by decide +kernel), advance_111113]
  simp only [cutoff n s 7 (M [1,1,1,1,1,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,1,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,4]) (by decide +kernel),
    w7_111112,
    cutoff n s 7 (M [1,1,1,1,2,3]) (by decide +kernel),
    w7_11113]
  ring

theorem w8_11112 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,2]) = 20160*n + 10080*s^2 - 53760 := by
  rw [go n s 7 _ (by decide +kernel), advance_11112]
  simp only [w7_11112,
    w7_111112,
    w7_11113,
    w7_11111,
    w7_11122,
    w7_1112]
  ring

theorem w8_111122 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,2,2]) = 10080 := by
  rw [go n s 7 _ (by decide +kernel), advance_111122]
  simp only [cutoff n s 7 (M [1,1,1,1,2,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,2,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,2,3]) (by decide +kernel),
    w7_111112,
    cutoff n s 7 (M [1,1,1,2,2,2]) (by decide +kernel),
    w7_11122]
  ring

theorem w8_11113 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,3]) = 6720*s := by
  rw [go n s 7 _ (by decide +kernel), advance_11113]
  simp only [w7_11113,
    cutoff n s 7 (M [1,1,1,1,1,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,4]) (by decide +kernel),
    w7_11112,
    cutoff n s 7 (M [1,1,1,2,3]) (by decide +kernel),
    w7_1113]
  ring

theorem w8_11114 (n s : ℚ) :
    walks n s 8 (M [1,1,1,1,4]) = 1680 := by
  rw [go n s 7 _ (by decide +kernel), advance_11114]
  simp only [cutoff n s 7 (M [1,1,1,1,4]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,1,4]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,5]) (by decide +kernel),
    w7_11113,
    cutoff n s 7 (M [1,1,1,2,4]) (by decide +kernel),
    w7_1114]
  ring

theorem w8_1112 (n s : ℚ) :
    walks n s 8 (M [1,1,1,2]) = 20160*n*s + 3360*s^3 - 43680*s := by
  rw [go n s 7 _ (by decide +kernel), advance_1112]
  simp only [w7_1112,
    w7_11112,
    w7_1113,
    w7_1111,
    w7_1122,
    w7_112]
  ring

theorem w8_11122 (n s : ℚ) :
    walks n s 8 (M [1,1,1,2,2]) = 10080*s := by
  rw [go n s 7 _ (by decide +kernel), advance_11122]
  simp only [w7_11122,
    cutoff n s 7 (M [1,1,1,1,2,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,2,3]) (by decide +kernel),
    w7_11112,
    cutoff n s 7 (M [1,1,2,2,2]) (by decide +kernel),
    w7_1122]
  ring

theorem w8_11123 (n s : ℚ) :
    walks n s 8 (M [1,1,1,2,3]) = 3360 := by
  rw [go n s 7 _ (by decide +kernel), advance_11123]
  simp only [cutoff n s 7 (M [1,1,1,2,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,2,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,2,4]) (by decide +kernel),
    w7_11122,
    cutoff n s 7 (M [1,1,1,3,3]) (by decide +kernel),
    w7_11113,
    cutoff n s 7 (M [1,1,2,2,3]) (by decide +kernel),
    w7_1123]
  ring

theorem w8_1113 (n s : ℚ) :
    walks n s 8 (M [1,1,1,3]) = 6720*n + 3360*s^2 - 15120 := by
  rw [go n s 7 _ (by decide +kernel), advance_1113]
  simp only [w7_1113,
    w7_11113,
    w7_1114,
    w7_1112,
    w7_1123,
    w7_113]
  ring

theorem w8_1114 (n s : ℚ) :
    walks n s 8 (M [1,1,1,4]) = 1680*s := by
  rw [go n s 7 _ (by decide +kernel), advance_1114]
  simp only [w7_1114,
    cutoff n s 7 (M [1,1,1,1,4]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,5]) (by decide +kernel),
    w7_1113,
    cutoff n s 7 (M [1,1,2,4]) (by decide +kernel),
    w7_114]
  ring

theorem w8_1115 (n s : ℚ) :
    walks n s 8 (M [1,1,1,5]) = 336 := by
  rw [go n s 7 _ (by decide +kernel), advance_1115]
  simp only [cutoff n s 7 (M [1,1,1,5]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,1,5]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,6]) (by decide +kernel),
    w7_1114,
    cutoff n s 7 (M [1,1,2,5]) (by decide +kernel),
    w7_115]
  ring

theorem w8_112 (n s : ℚ) :
    walks n s 8 (M [1,1,2]) = 10080*n^2 + 10080*n*s^2 - 38640*n + 840*s^4 - 16800*s^2 + 41160 := by
  rw [go n s 7 _ (by decide +kernel), advance_112]
  simp only [w7_112,
    w7_1112,
    w7_113,
    w7_111,
    w7_122,
    w7_12]
  ring

theorem w8_1122 (n s : ℚ) :
    walks n s 8 (M [1,1,2,2]) = 10080*n + 5040*s^2 - 23520 := by
  rw [go n s 7 _ (by decide +kernel), advance_1122]
  simp only [w7_1122,
    w7_11122,
    w7_1123,
    w7_1112,
    w7_1222,
    w7_122]
  ring

theorem w8_11222 (n s : ℚ) :
    walks n s 8 (M [1,1,2,2,2]) = 5040 := by
  rw [go n s 7 _ (by decide +kernel), advance_11222]
  simp only [cutoff n s 7 (M [1,1,2,2,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,2,2,2]) (by decide +kernel),
    cutoff n s 7 (M [1,1,2,2,3]) (by decide +kernel),
    w7_11122,
    cutoff n s 7 (M [1,2,2,2,2]) (by decide +kernel),
    w7_1222]
  ring

theorem w8_1123 (n s : ℚ) :
    walks n s 8 (M [1,1,2,3]) = 3360*s := by
  rw [go n s 7 _ (by decide +kernel), advance_1123]
  simp only [w7_1123,
    cutoff n s 7 (M [1,1,1,2,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,2,4]) (by decide +kernel),
    w7_1122,
    cutoff n s 7 (M [1,1,3,3]) (by decide +kernel),
    w7_1113,
    cutoff n s 7 (M [1,2,2,3]) (by decide +kernel),
    w7_123]
  ring

theorem w8_1124 (n s : ℚ) :
    walks n s 8 (M [1,1,2,4]) = 840 := by
  rw [go n s 7 _ (by decide +kernel), advance_1124]
  simp only [cutoff n s 7 (M [1,1,2,4]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,2,4]) (by decide +kernel),
    cutoff n s 7 (M [1,1,2,5]) (by decide +kernel),
    w7_1123,
    cutoff n s 7 (M [1,1,3,4]) (by decide +kernel),
    w7_1114,
    cutoff n s 7 (M [1,2,2,4]) (by decide +kernel),
    w7_124]
  ring

theorem w8_113 (n s : ℚ) :
    walks n s 8 (M [1,1,3]) = 6720*n*s + 1120*s^3 - 11760*s := by
  rw [go n s 7 _ (by decide +kernel), advance_113]
  simp only [w7_113,
    w7_1113,
    w7_114,
    w7_112,
    w7_123,
    w7_13]
  ring

theorem w8_1133 (n s : ℚ) :
    walks n s 8 (M [1,1,3,3]) = 1120 := by
  rw [go n s 7 _ (by decide +kernel), advance_1133]
  simp only [cutoff n s 7 (M [1,1,3,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,3,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,3,4]) (by decide +kernel),
    w7_1123,
    cutoff n s 7 (M [1,2,3,3]) (by decide +kernel),
    w7_133]
  ring

theorem w8_114 (n s : ℚ) :
    walks n s 8 (M [1,1,4]) = 1680*n + 840*s^2 - 3024 := by
  rw [go n s 7 _ (by decide +kernel), advance_114]
  simp only [w7_114,
    w7_1114,
    w7_115,
    w7_113,
    w7_124,
    w7_14]
  ring

theorem w8_115 (n s : ℚ) :
    walks n s 8 (M [1,1,5]) = 336*s := by
  rw [go n s 7 _ (by decide +kernel), advance_115]
  simp only [w7_115,
    cutoff n s 7 (M [1,1,1,5]) (by decide +kernel),
    cutoff n s 7 (M [1,1,6]) (by decide +kernel),
    w7_114,
    cutoff n s 7 (M [1,2,5]) (by decide +kernel),
    w7_15]
  ring

theorem w8_116 (n s : ℚ) :
    walks n s 8 (M [1,1,6]) = 56 := by
  rw [go n s 7 _ (by decide +kernel), advance_116]
  simp only [cutoff n s 7 (M [1,1,6]) (by decide +kernel),
    cutoff n s 7 (M [1,1,1,6]) (by decide +kernel),
    cutoff n s 7 (M [1,1,7]) (by decide +kernel),
    w7_115,
    cutoff n s 7 (M [1,2,6]) (by decide +kernel),
    w7_16]
  ring

theorem w8_12 (n s : ℚ) :
    walks n s 8 (M [1,2]) = 10080*n^2*s + 3360*n*s^3 - 28560*n*s + 168*s^5 - 3920*s^3 + 22680*s := by
  rw [go n s 7 _ (by decide +kernel), advance_12]
  simp only [w7_12,
    w7_112,
    w7_13,
    w7_11,
    w7_22,
    w7_2]
  ring

theorem w8_122 (n s : ℚ) :
    walks n s 8 (M [1,2,2]) = 10080*n*s + 1680*s^3 - 18480*s := by
  rw [go n s 7 _ (by decide +kernel), advance_122]
  simp only [w7_122,
    w7_1122,
    w7_123,
    w7_112,
    w7_222,
    w7_22]
  ring

theorem w8_1222 (n s : ℚ) :
    walks n s 8 (M [1,2,2,2]) = 5040*s := by
  rw [go n s 7 _ (by decide +kernel), advance_1222]
  simp only [w7_1222,
    cutoff n s 7 (M [1,1,2,2,2]) (by decide +kernel),
    cutoff n s 7 (M [1,2,2,3]) (by decide +kernel),
    w7_1122,
    cutoff n s 7 (M [2,2,2,2]) (by decide +kernel),
    w7_222]
  ring

theorem w8_1223 (n s : ℚ) :
    walks n s 8 (M [1,2,2,3]) = 1680 := by
  rw [go n s 7 _ (by decide +kernel), advance_1223]
  simp only [cutoff n s 7 (M [1,2,2,3]) (by decide +kernel),
    cutoff n s 7 (M [1,1,2,2,3]) (by decide +kernel),
    cutoff n s 7 (M [1,2,2,4]) (by decide +kernel),
    w7_1222,
    cutoff n s 7 (M [1,2,3,3]) (by decide +kernel),
    w7_1123,
    cutoff n s 7 (M [2,2,2,3]) (by decide +kernel),
    w7_223]
  ring

theorem w8_123 (n s : ℚ) :
    walks n s 8 (M [1,2,3]) = 3360*n + 1680*s^2 - 6440 := by
  rw [go n s 7 _ (by decide +kernel), advance_123]
  simp only [w7_123,
    w7_1123,
    w7_124,
    w7_122,
    w7_133,
    w7_113,
    w7_223,
    w7_23]
  ring

theorem w8_124 (n s : ℚ) :
    walks n s 8 (M [1,2,4]) = 840*s := by
  rw [go n s 7 _ (by decide +kernel), advance_124]
  simp only [w7_124,
    cutoff n s 7 (M [1,1,2,4]) (by decide +kernel),
    cutoff n s 7 (M [1,2,5]) (by decide +kernel),
    w7_123,
    cutoff n s 7 (M [1,3,4]) (by decide +kernel),
    w7_114,
    cutoff n s 7 (M [2,2,4]) (by decide +kernel),
    w7_24]
  ring

theorem w8_125 (n s : ℚ) :
    walks n s 8 (M [1,2,5]) = 168 := by
  rw [go n s 7 _ (by decide +kernel), advance_125]
  simp only [cutoff n s 7 (M [1,2,5]) (by decide +kernel),
    cutoff n s 7 (M [1,1,2,5]) (by decide +kernel),
    cutoff n s 7 (M [1,2,6]) (by decide +kernel),
    w7_124,
    cutoff n s 7 (M [1,3,5]) (by decide +kernel),
    w7_115,
    cutoff n s 7 (M [2,2,5]) (by decide +kernel),
    w7_25]
  ring

theorem w8_13 (n s : ℚ) :
    walks n s 8 (M [1,3]) = 3360*n^2 + 3360*n*s^2 - 10080*n + 280*s^4 - 4200*s^2 + 8288 := by
  rw [go n s 7 _ (by decide +kernel), advance_13]
  simp only [w7_13,
    w7_113,
    w7_14,
    w7_12,
    w7_23,
    w7_3]
  ring

theorem w8_133 (n s : ℚ) :
    walks n s 8 (M [1,3,3]) = 1120*s := by
  rw [go n s 7 _ (by decide +kernel), advance_133]
  simp only [w7_133,
    cutoff n s 7 (M [1,1,3,3]) (by decide +kernel),
    cutoff n s 7 (M [1,3,4]) (by decide +kernel),
    w7_123,
    cutoff n s 7 (M [2,3,3]) (by decide +kernel),
    w7_33]
  ring

theorem w8_134 (n s : ℚ) :
    walks n s 8 (M [1,3,4]) = 280 := by
  rw [go n s 7 _ (by decide +kernel), advance_134]
  simp only [cutoff n s 7 (M [1,3,4]) (by decide +kernel),
    cutoff n s 7 (M [1,1,3,4]) (by decide +kernel),
    cutoff n s 7 (M [1,3,5]) (by decide +kernel),
    w7_133,
    cutoff n s 7 (M [1,4,4]) (by decide +kernel),
    w7_124,
    cutoff n s 7 (M [2,3,4]) (by decide +kernel),
    w7_34]
  ring

theorem w8_14 (n s : ℚ) :
    walks n s 8 (M [1,4]) = 1680*n*s + 280*s^3 - 2184*s := by
  rw [go n s 7 _ (by decide +kernel), advance_14]
  simp only [w7_14,
    w7_114,
    w7_15,
    w7_13,
    w7_24,
    w7_4]
  ring

theorem w8_15 (n s : ℚ) :
    walks n s 8 (M [1,5]) = 336*n + 168*s^2 - 448 := by
  rw [go n s 7 _ (by decide +kernel), advance_15]
  simp only [w7_15,
    w7_115,
    w7_16,
    w7_14,
    w7_25,
    w7_5]
  ring

theorem w8_16 (n s : ℚ) :
    walks n s 8 (M [1,6]) = 56*s := by
  rw [go n s 7 _ (by decide +kernel), advance_16]
  simp only [w7_16,
    cutoff n s 7 (M [1,1,6]) (by decide +kernel),
    cutoff n s 7 (M [1,7]) (by decide +kernel),
    w7_15,
    cutoff n s 7 (M [2,6]) (by decide +kernel),
    w7_6]
  ring

theorem w8_17 (n s : ℚ) :
    walks n s 8 (M [1,7]) = 8 := by
  rw [go n s 7 _ (by decide +kernel), advance_17]
  simp only [cutoff n s 7 (M [1,7]) (by decide +kernel),
    cutoff n s 7 (M [1,1,7]) (by decide +kernel),
    cutoff n s 7 (M [1,8]) (by decide +kernel),
    w7_16,
    cutoff n s 7 (M [2,7]) (by decide +kernel),
    w7_7]
  ring

theorem w8_2 (n s : ℚ) :
    walks n s 8 (M [2]) = 3360*n^3 + 5040*n^2*s^2 - 11760*n^2 + 840*n*s^4 - 9240*n*s^2 + 14840*n + 28*s^6 - 560*s^4 + 4620*s^2 - 6384 := by
  rw [go n s 7 _ (by decide +kernel), advance_2]
  simp only [w7_2,
    w7_12,
    w7_3,
    w7_1]
  ring

theorem w8_22 (n s : ℚ) :
    walks n s 8 (M [2,2]) = 5040*n^2 + 5040*n*s^2 - 15960*n + 420*s^4 - 6720*s^2 + 13720 := by
  rw [go n s 7 _ (by decide +kernel), advance_22]
  simp only [w7_22,
    w7_122,
    w7_23,
    w7_12]
  ring

theorem w8_222 (n s : ℚ) :
    walks n s 8 (M [2,2,2]) = 5040*n + 2520*s^2 - 10080 := by
  rw [go n s 7 _ (by decide +kernel), advance_222]
  simp only [w7_222,
    w7_1222,
    w7_223,
    w7_122]
  ring

theorem w8_2222 (n s : ℚ) :
    walks n s 8 (M [2,2,2,2]) = 2520 := by
  rw [go n s 7 _ (by decide +kernel), advance_2222]
  simp only [cutoff n s 7 (M [2,2,2,2]) (by decide +kernel),
    cutoff n s 7 (M [1,2,2,2,2]) (by decide +kernel),
    cutoff n s 7 (M [2,2,2,3]) (by decide +kernel),
    w7_1222]
  ring

theorem w8_223 (n s : ℚ) :
    walks n s 8 (M [2,2,3]) = 1680*s := by
  rw [go n s 7 _ (by decide +kernel), advance_223]
  simp only [w7_223,
    cutoff n s 7 (M [1,2,2,3]) (by decide +kernel),
    cutoff n s 7 (M [2,2,4]) (by decide +kernel),
    w7_222,
    cutoff n s 7 (M [2,3,3]) (by decide +kernel),
    w7_123]
  ring

theorem w8_224 (n s : ℚ) :
    walks n s 8 (M [2,2,4]) = 420 := by
  rw [go n s 7 _ (by decide +kernel), advance_224]
  simp only [cutoff n s 7 (M [2,2,4]) (by decide +kernel),
    cutoff n s 7 (M [1,2,2,4]) (by decide +kernel),
    cutoff n s 7 (M [2,2,5]) (by decide +kernel),
    w7_223,
    cutoff n s 7 (M [2,3,4]) (by decide +kernel),
    w7_124]
  ring

theorem w8_23 (n s : ℚ) :
    walks n s 8 (M [2,3]) = 3360*n*s + 560*s^3 - 4760*s := by
  rw [go n s 7 _ (by decide +kernel), advance_23]
  simp only [w7_23,
    w7_123,
    w7_24,
    w7_22,
    w7_33,
    w7_13]
  ring

theorem w8_233 (n s : ℚ) :
    walks n s 8 (M [2,3,3]) = 560 := by
  rw [go n s 7 _ (by decide +kernel), advance_233]
  simp only [cutoff n s 7 (M [2,3,3]) (by decide +kernel),
    cutoff n s 7 (M [1,2,3,3]) (by decide +kernel),
    cutoff n s 7 (M [2,3,4]) (by decide +kernel),
    w7_223,
    cutoff n s 7 (M [3,3,3]) (by decide +kernel),
    w7_133]
  ring

theorem w8_24 (n s : ℚ) :
    walks n s 8 (M [2,4]) = 840*n + 420*s^2 - 1232 := by
  rw [go n s 7 _ (by decide +kernel), advance_24]
  simp only [w7_24,
    w7_124,
    w7_25,
    w7_23,
    w7_34,
    w7_14]
  ring

theorem w8_25 (n s : ℚ) :
    walks n s 8 (M [2,5]) = 168*s := by
  rw [go n s 7 _ (by decide +kernel), advance_25]
  simp only [w7_25,
    cutoff n s 7 (M [1,2,5]) (by decide +kernel),
    cutoff n s 7 (M [2,6]) (by decide +kernel),
    w7_24,
    cutoff n s 7 (M [3,5]) (by decide +kernel),
    w7_15]
  ring

theorem w8_26 (n s : ℚ) :
    walks n s 8 (M [2,6]) = 28 := by
  rw [go n s 7 _ (by decide +kernel), advance_26]
  simp only [cutoff n s 7 (M [2,6]) (by decide +kernel),
    cutoff n s 7 (M [1,2,6]) (by decide +kernel),
    cutoff n s 7 (M [2,7]) (by decide +kernel),
    w7_25,
    cutoff n s 7 (M [3,6]) (by decide +kernel),
    w7_16]
  ring

theorem w8_3 (n s : ℚ) :
    walks n s 8 (M [3]) = 3360*n^2*s + 1120*n*s^3 - 6720*n*s + 56*s^5 - 840*s^3 + 3528*s := by
  rw [go n s 7 _ (by decide +kernel), advance_3]
  simp only [w7_3,
    w7_13,
    w7_4,
    w7_2]
  ring

theorem w8_33 (n s : ℚ) :
    walks n s 8 (M [3,3]) = 1120*n + 560*s^2 - 1680 := by
  rw [go n s 7 _ (by decide +kernel), advance_33]
  simp only [w7_33,
    w7_133,
    w7_34,
    w7_23]
  ring

theorem w8_34 (n s : ℚ) :
    walks n s 8 (M [3,4]) = 280*s := by
  rw [go n s 7 _ (by decide +kernel), advance_34]
  simp only [w7_34,
    cutoff n s 7 (M [1,3,4]) (by decide +kernel),
    cutoff n s 7 (M [3,5]) (by decide +kernel),
    w7_33,
    cutoff n s 7 (M [4,4]) (by decide +kernel),
    w7_24]
  ring

theorem w8_35 (n s : ℚ) :
    walks n s 8 (M [3,5]) = 56 := by
  rw [go n s 7 _ (by decide +kernel), advance_35]
  simp only [cutoff n s 7 (M [3,5]) (by decide +kernel),
    cutoff n s 7 (M [1,3,5]) (by decide +kernel),
    cutoff n s 7 (M [3,6]) (by decide +kernel),
    w7_34,
    cutoff n s 7 (M [4,5]) (by decide +kernel),
    w7_25]
  ring

theorem w8_4 (n s : ℚ) :
    walks n s 8 (M [4]) = 840*n^2 + 840*n*s^2 - 1764*n + 70*s^4 - 672*s^2 + 952 := by
  rw [go n s 7 _ (by decide +kernel), advance_4]
  simp only [w7_4,
    w7_14,
    w7_5,
    w7_3]
  ring

theorem w8_44 (n s : ℚ) :
    walks n s 8 (M [4,4]) = 70 := by
  rw [go n s 7 _ (by decide +kernel), advance_44]
  simp only [cutoff n s 7 (M [4,4]) (by decide +kernel),
    cutoff n s 7 (M [1,4,4]) (by decide +kernel),
    cutoff n s 7 (M [4,5]) (by decide +kernel),
    w7_34]
  ring

theorem w8_5 (n s : ℚ) :
    walks n s 8 (M [5]) = 336*n*s + 56*s^3 - 280*s := by
  rw [go n s 7 _ (by decide +kernel), advance_5]
  simp only [w7_5,
    w7_15,
    w7_6,
    w7_4]
  ring

theorem w8_6 (n s : ℚ) :
    walks n s 8 (M [6]) = 56*n + 28*s^2 - 48 := by
  rw [go n s 7 _ (by decide +kernel), advance_6]
  simp only [w7_6,
    w7_16,
    w7_7,
    w7_5]
  ring

theorem w8_7 (n s : ℚ) :
    walks n s 8 (M [7]) = 8*s := by
  rw [go n s 7 _ (by decide +kernel), advance_7]
  simp only [w7_7,
    cutoff n s 7 (M [1,7]) (by decide +kernel),
    cutoff n s 7 (M [8]) (by decide +kernel),
    w7_6]
  ring

theorem w8_8 (n s : ℚ) :
    walks n s 8 (M [8]) = 1 := by
  rw [go n s 7 _ (by decide +kernel), advance_8]
  simp only [cutoff n s 7 (M [8]) (by decide +kernel),
    cutoff n s 7 (M [1,8]) (by decide +kernel),
    cutoff n s 7 (M [9]) (by decide +kernel),
    w7_7]
  ring

end A60.Words.Table
end
