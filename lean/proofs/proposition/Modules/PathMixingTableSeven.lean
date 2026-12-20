import PathMixingTableLow

noncomputable section
namespace A60.Words.Table

theorem w7_nil (n s : ℚ) :
    walks n s 7 (M []) = 840*n^3*s + 420*n^2*s^3 - 1260*n^2*s + 42*n*s^5 - 210*n*s^3 + 560*n*s + s^7 := by
  rw [go n s 6 _ (by decide +kernel), advance_nil]
  simp only [w6_nil,
    w6_1]
  ring

theorem w7_1 (n s : ℚ) :
    walks n s 7 (M [1]) = 840*n^3 + 1260*n^2*s^2 - 2520*n^2 + 210*n*s^4 - 1890*n*s^2 + 2870*n + 7*s^6 - 105*s^4 + 840*s^2 - 1155 := by
  rw [go n s 6 _ (by decide +kernel), advance_1]
  simp only [w6_1,
    w6_11,
    w6_2,
    w6_nil]
  ring

theorem w7_11 (n s : ℚ) :
    walks n s 7 (M [1,1]) = 2520*n^2*s + 840*n*s^3 - 6300*n*s + 42*s^5 - 840*s^3 + 4620*s := by
  rw [go n s 6 _ (by decide +kernel), advance_11]
  simp only [w6_11,
    w6_111,
    w6_12,
    w6_1]
  ring

theorem w7_111 (n s : ℚ) :
    walks n s 7 (M [1,1,1]) = 2520*n^2 + 2520*n*s^2 - 8820*n + 210*s^4 - 3780*s^2 + 8820 := by
  rw [go n s 6 _ (by decide +kernel), advance_111]
  simp only [w6_111,
    w6_1111,
    w6_112,
    w6_11]
  ring

theorem w7_1111 (n s : ℚ) :
    walks n s 7 (M [1,1,1,1]) = 5040*n*s + 840*s^3 - 10080*s := by
  rw [go n s 6 _ (by decide +kernel), advance_1111]
  simp only [w6_1111,
    w6_11111,
    w6_1112,
    w6_111]
  ring

theorem w7_11111 (n s : ℚ) :
    walks n s 7 (M [1,1,1,1,1]) = 5040*n + 2520*s^2 - 12600 := by
  rw [go n s 6 _ (by decide +kernel), advance_11111]
  simp only [w6_11111,
    w6_111111,
    w6_11112,
    w6_1111]
  ring

theorem w7_111111 (n s : ℚ) :
    walks n s 7 (M [1,1,1,1,1,1]) = 5040*s := by
  rw [go n s 6 _ (by decide +kernel), advance_111111]
  simp only [w6_111111,
    cutoff n s 6 (M [1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,1,2]) (by decide +kernel),
    w6_11111]
  ring

theorem w7_1111111 (n s : ℚ) :
    walks n s 7 (M [1,1,1,1,1,1,1]) = 5040 := by
  rw [go n s 6 _ (by decide +kernel), advance_1111111]
  simp only [cutoff n s 6 (M [1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    w6_111111]
  ring

theorem w7_111112 (n s : ℚ) :
    walks n s 7 (M [1,1,1,1,1,2]) = 2520 := by
  rw [go n s 6 _ (by decide +kernel), advance_111112]
  simp only [cutoff n s 6 (M [1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,1,3]) (by decide +kernel),
    w6_111111,
    cutoff n s 6 (M [1,1,1,1,2,2]) (by decide +kernel),
    w6_11112]
  ring

theorem w7_11112 (n s : ℚ) :
    walks n s 7 (M [1,1,1,1,2]) = 2520*s := by
  rw [go n s 6 _ (by decide +kernel), advance_11112]
  simp only [w6_11112,
    cutoff n s 6 (M [1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,3]) (by decide +kernel),
    w6_11111,
    cutoff n s 6 (M [1,1,1,2,2]) (by decide +kernel),
    w6_1112]
  ring

theorem w7_11113 (n s : ℚ) :
    walks n s 7 (M [1,1,1,1,3]) = 840 := by
  rw [go n s 6 _ (by decide +kernel), advance_11113]
  simp only [cutoff n s 6 (M [1,1,1,1,3]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,1,3]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,4]) (by decide +kernel),
    w6_11112,
    cutoff n s 6 (M [1,1,1,2,3]) (by decide +kernel),
    w6_1113]
  ring

theorem w7_1112 (n s : ℚ) :
    walks n s 7 (M [1,1,1,2]) = 2520*n + 1260*s^2 - 5460 := by
  rw [go n s 6 _ (by decide +kernel), advance_1112]
  simp only [w6_1112,
    w6_11112,
    w6_1113,
    w6_1111,
    w6_1122,
    w6_112]
  ring

theorem w7_11122 (n s : ℚ) :
    walks n s 7 (M [1,1,1,2,2]) = 1260 := by
  rw [go n s 6 _ (by decide +kernel), advance_11122]
  simp only [cutoff n s 6 (M [1,1,1,2,2]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,2,2]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,2,3]) (by decide +kernel),
    w6_11112,
    cutoff n s 6 (M [1,1,2,2,2]) (by decide +kernel),
    w6_1122]
  ring

theorem w7_1113 (n s : ℚ) :
    walks n s 7 (M [1,1,1,3]) = 840*s := by
  rw [go n s 6 _ (by decide +kernel), advance_1113]
  simp only [w6_1113,
    cutoff n s 6 (M [1,1,1,1,3]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,4]) (by decide +kernel),
    w6_1112,
    cutoff n s 6 (M [1,1,2,3]) (by decide +kernel),
    w6_113]
  ring

theorem w7_1114 (n s : ℚ) :
    walks n s 7 (M [1,1,1,4]) = 210 := by
  rw [go n s 6 _ (by decide +kernel), advance_1114]
  simp only [cutoff n s 6 (M [1,1,1,4]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,1,4]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,5]) (by decide +kernel),
    w6_1113,
    cutoff n s 6 (M [1,1,2,4]) (by decide +kernel),
    w6_114]
  ring

theorem w7_112 (n s : ℚ) :
    walks n s 7 (M [1,1,2]) = 2520*n*s + 420*s^3 - 4200*s := by
  rw [go n s 6 _ (by decide +kernel), advance_112]
  simp only [w6_112,
    w6_1112,
    w6_113,
    w6_111,
    w6_122,
    w6_12]
  ring

theorem w7_1122 (n s : ℚ) :
    walks n s 7 (M [1,1,2,2]) = 1260*s := by
  rw [go n s 6 _ (by decide +kernel), advance_1122]
  simp only [w6_1122,
    cutoff n s 6 (M [1,1,1,2,2]) (by decide +kernel),
    cutoff n s 6 (M [1,1,2,3]) (by decide +kernel),
    w6_1112,
    cutoff n s 6 (M [1,2,2,2]) (by decide +kernel),
    w6_122]
  ring

theorem w7_1123 (n s : ℚ) :
    walks n s 7 (M [1,1,2,3]) = 420 := by
  rw [go n s 6 _ (by decide +kernel), advance_1123]
  simp only [cutoff n s 6 (M [1,1,2,3]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,2,3]) (by decide +kernel),
    cutoff n s 6 (M [1,1,2,4]) (by decide +kernel),
    w6_1122,
    cutoff n s 6 (M [1,1,3,3]) (by decide +kernel),
    w6_1113,
    cutoff n s 6 (M [1,2,2,3]) (by decide +kernel),
    w6_123]
  ring

theorem w7_113 (n s : ℚ) :
    walks n s 7 (M [1,1,3]) = 840*n + 420*s^2 - 1470 := by
  rw [go n s 6 _ (by decide +kernel), advance_113]
  simp only [w6_113,
    w6_1113,
    w6_114,
    w6_112,
    w6_123,
    w6_13]
  ring

theorem w7_114 (n s : ℚ) :
    walks n s 7 (M [1,1,4]) = 210*s := by
  rw [go n s 6 _ (by decide +kernel), advance_114]
  simp only [w6_114,
    cutoff n s 6 (M [1,1,1,4]) (by decide +kernel),
    cutoff n s 6 (M [1,1,5]) (by decide +kernel),
    w6_113,
    cutoff n s 6 (M [1,2,4]) (by decide +kernel),
    w6_14]
  ring

theorem w7_115 (n s : ℚ) :
    walks n s 7 (M [1,1,5]) = 42 := by
  rw [go n s 6 _ (by decide +kernel), advance_115]
  simp only [cutoff n s 6 (M [1,1,5]) (by decide +kernel),
    cutoff n s 6 (M [1,1,1,5]) (by decide +kernel),
    cutoff n s 6 (M [1,1,6]) (by decide +kernel),
    w6_114,
    cutoff n s 6 (M [1,2,5]) (by decide +kernel),
    w6_15]
  ring

theorem w7_12 (n s : ℚ) :
    walks n s 7 (M [1,2]) = 1260*n^2 + 1260*n*s^2 - 3570*n + 105*s^4 - 1470*s^2 + 2835 := by
  rw [go n s 6 _ (by decide +kernel), advance_12]
  simp only [w6_12,
    w6_112,
    w6_13,
    w6_11,
    w6_22,
    w6_2]
  ring

theorem w7_122 (n s : ℚ) :
    walks n s 7 (M [1,2,2]) = 1260*n + 630*s^2 - 2310 := by
  rw [go n s 6 _ (by decide +kernel), advance_122]
  simp only [w6_122,
    w6_1122,
    w6_123,
    w6_112,
    w6_222,
    w6_22]
  ring

theorem w7_1222 (n s : ℚ) :
    walks n s 7 (M [1,2,2,2]) = 630 := by
  rw [go n s 6 _ (by decide +kernel), advance_1222]
  simp only [cutoff n s 6 (M [1,2,2,2]) (by decide +kernel),
    cutoff n s 6 (M [1,1,2,2,2]) (by decide +kernel),
    cutoff n s 6 (M [1,2,2,3]) (by decide +kernel),
    w6_1122,
    cutoff n s 6 (M [2,2,2,2]) (by decide +kernel),
    w6_222]
  ring

theorem w7_123 (n s : ℚ) :
    walks n s 7 (M [1,2,3]) = 420*s := by
  rw [go n s 6 _ (by decide +kernel), advance_123]
  simp only [w6_123,
    cutoff n s 6 (M [1,1,2,3]) (by decide +kernel),
    cutoff n s 6 (M [1,2,4]) (by decide +kernel),
    w6_122,
    cutoff n s 6 (M [1,3,3]) (by decide +kernel),
    w6_113,
    cutoff n s 6 (M [2,2,3]) (by decide +kernel),
    w6_23]
  ring

theorem w7_124 (n s : ℚ) :
    walks n s 7 (M [1,2,4]) = 105 := by
  rw [go n s 6 _ (by decide +kernel), advance_124]
  simp only [cutoff n s 6 (M [1,2,4]) (by decide +kernel),
    cutoff n s 6 (M [1,1,2,4]) (by decide +kernel),
    cutoff n s 6 (M [1,2,5]) (by decide +kernel),
    w6_123,
    cutoff n s 6 (M [1,3,4]) (by decide +kernel),
    w6_114,
    cutoff n s 6 (M [2,2,4]) (by decide +kernel),
    w6_24]
  ring

theorem w7_13 (n s : ℚ) :
    walks n s 7 (M [1,3]) = 840*n*s + 140*s^3 - 1050*s := by
  rw [go n s 6 _ (by decide +kernel), advance_13]
  simp only [w6_13,
    w6_113,
    w6_14,
    w6_12,
    w6_23,
    w6_3]
  ring

theorem w7_133 (n s : ℚ) :
    walks n s 7 (M [1,3,3]) = 140 := by
  rw [go n s 6 _ (by decide +kernel), advance_133]
  simp only [cutoff n s 6 (M [1,3,3]) (by decide +kernel),
    cutoff n s 6 (M [1,1,3,3]) (by decide +kernel),
    cutoff n s 6 (M [1,3,4]) (by decide +kernel),
    w6_123,
    cutoff n s 6 (M [2,3,3]) (by decide +kernel),
    w6_33]
  ring

theorem w7_14 (n s : ℚ) :
    walks n s 7 (M [1,4]) = 210*n + 105*s^2 - 273 := by
  rw [go n s 6 _ (by decide +kernel), advance_14]
  simp only [w6_14,
    w6_114,
    w6_15,
    w6_13,
    w6_24,
    w6_4]
  ring

theorem w7_15 (n s : ℚ) :
    walks n s 7 (M [1,5]) = 42*s := by
  rw [go n s 6 _ (by decide +kernel), advance_15]
  simp only [w6_15,
    cutoff n s 6 (M [1,1,5]) (by decide +kernel),
    cutoff n s 6 (M [1,6]) (by decide +kernel),
    w6_14,
    cutoff n s 6 (M [2,5]) (by decide +kernel),
    w6_5]
  ring

theorem w7_16 (n s : ℚ) :
    walks n s 7 (M [1,6]) = 7 := by
  rw [go n s 6 _ (by decide +kernel), advance_16]
  simp only [cutoff n s 6 (M [1,6]) (by decide +kernel),
    cutoff n s 6 (M [1,1,6]) (by decide +kernel),
    cutoff n s 6 (M [1,7]) (by decide +kernel),
    w6_15,
    cutoff n s 6 (M [2,6]) (by decide +kernel),
    w6_6]
  ring

theorem w7_2 (n s : ℚ) :
    walks n s 7 (M [2]) = 1260*n^2*s + 420*n*s^3 - 2310*n*s + 21*s^5 - 280*s^3 + 1155*s := by
  rw [go n s 6 _ (by decide +kernel), advance_2]
  simp only [w6_2,
    w6_12,
    w6_3,
    w6_1]
  ring

theorem w7_22 (n s : ℚ) :
    walks n s 7 (M [2,2]) = 1260*n*s + 210*s^3 - 1680*s := by
  rw [go n s 6 _ (by decide +kernel), advance_22]
  simp only [w6_22,
    w6_122,
    w6_23,
    w6_12]
  ring

theorem w7_222 (n s : ℚ) :
    walks n s 7 (M [2,2,2]) = 630*s := by
  rw [go n s 6 _ (by decide +kernel), advance_222]
  simp only [w6_222,
    cutoff n s 6 (M [1,2,2,2]) (by decide +kernel),
    cutoff n s 6 (M [2,2,3]) (by decide +kernel),
    w6_122]
  ring

theorem w7_223 (n s : ℚ) :
    walks n s 7 (M [2,2,3]) = 210 := by
  rw [go n s 6 _ (by decide +kernel), advance_223]
  simp only [cutoff n s 6 (M [2,2,3]) (by decide +kernel),
    cutoff n s 6 (M [1,2,2,3]) (by decide +kernel),
    cutoff n s 6 (M [2,2,4]) (by decide +kernel),
    w6_222,
    cutoff n s 6 (M [2,3,3]) (by decide +kernel),
    w6_123]
  ring

theorem w7_23 (n s : ℚ) :
    walks n s 7 (M [2,3]) = 420*n + 210*s^2 - 595 := by
  rw [go n s 6 _ (by decide +kernel), advance_23]
  simp only [w6_23,
    w6_123,
    w6_24,
    w6_22,
    w6_33,
    w6_13]
  ring

theorem w7_24 (n s : ℚ) :
    walks n s 7 (M [2,4]) = 105*s := by
  rw [go n s 6 _ (by decide +kernel), advance_24]
  simp only [w6_24,
    cutoff n s 6 (M [1,2,4]) (by decide +kernel),
    cutoff n s 6 (M [2,5]) (by decide +kernel),
    w6_23,
    cutoff n s 6 (M [3,4]) (by decide +kernel),
    w6_14]
  ring

theorem w7_25 (n s : ℚ) :
    walks n s 7 (M [2,5]) = 21 := by
  rw [go n s 6 _ (by decide +kernel), advance_25]
  simp only [cutoff n s 6 (M [2,5]) (by decide +kernel),
    cutoff n s 6 (M [1,2,5]) (by decide +kernel),
    cutoff n s 6 (M [2,6]) (by decide +kernel),
    w6_24,
    cutoff n s 6 (M [3,5]) (by decide +kernel),
    w6_15]
  ring

theorem w7_3 (n s : ℚ) :
    walks n s 7 (M [3]) = 420*n^2 + 420*n*s^2 - 840*n + 35*s^4 - 315*s^2 + 441 := by
  rw [go n s 6 _ (by decide +kernel), advance_3]
  simp only [w6_3,
    w6_13,
    w6_4,
    w6_2]
  ring

theorem w7_33 (n s : ℚ) :
    walks n s 7 (M [3,3]) = 140*s := by
  rw [go n s 6 _ (by decide +kernel), advance_33]
  simp only [w6_33,
    cutoff n s 6 (M [1,3,3]) (by decide +kernel),
    cutoff n s 6 (M [3,4]) (by decide +kernel),
    w6_23]
  ring

theorem w7_34 (n s : ℚ) :
    walks n s 7 (M [3,4]) = 35 := by
  rw [go n s 6 _ (by decide +kernel), advance_34]
  simp only [cutoff n s 6 (M [3,4]) (by decide +kernel),
    cutoff n s 6 (M [1,3,4]) (by decide +kernel),
    cutoff n s 6 (M [3,5]) (by decide +kernel),
    w6_33,
    cutoff n s 6 (M [4,4]) (by decide +kernel),
    w6_24]
  ring

theorem w7_4 (n s : ℚ) :
    walks n s 7 (M [4]) = 210*n*s + 35*s^3 - 168*s := by
  rw [go n s 6 _ (by decide +kernel), advance_4]
  simp only [w6_4,
    w6_14,
    w6_5,
    w6_3]
  ring

theorem w7_5 (n s : ℚ) :
    walks n s 7 (M [5]) = 42*n + 21*s^2 - 35 := by
  rw [go n s 6 _ (by decide +kernel), advance_5]
  simp only [w6_5,
    w6_15,
    w6_6,
    w6_4]
  ring

theorem w7_6 (n s : ℚ) :
    walks n s 7 (M [6]) = 7*s := by
  rw [go n s 6 _ (by decide +kernel), advance_6]
  simp only [w6_6,
    cutoff n s 6 (M [1,6]) (by decide +kernel),
    cutoff n s 6 (M [7]) (by decide +kernel),
    w6_5]
  ring

theorem w7_7 (n s : ℚ) :
    walks n s 7 (M [7]) = 1 := by
  rw [go n s 6 _ (by decide +kernel), advance_7]
  simp only [cutoff n s 6 (M [7]) (by decide +kernel),
    cutoff n s 6 (M [1,7]) (by decide +kernel),
    cutoff n s 6 (M [8]) (by decide +kernel),
    w6_6]
  ring


end A60.Words.Table
end
