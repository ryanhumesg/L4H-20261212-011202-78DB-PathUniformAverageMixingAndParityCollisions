import PathMixingTableAdvance

noncomputable section
namespace A60.Words.Table

theorem w0_nil (n s : ℚ) :
    walks n s 0 (M []) = 1 := by
  rfl

theorem w1_nil (n s : ℚ) :
    walks n s 1 (M []) = s := by
  rw [go n s 0 _ (by decide +kernel), advance_nil]
  simp only [w0_nil,
    cutoff n s 0 (M [1]) (by decide +kernel)]
  ring

theorem w1_1 (n s : ℚ) :
    walks n s 1 (M [1]) = 1 := by
  rw [go n s 0 _ (by decide +kernel), advance_1]
  simp only [cutoff n s 0 (M [1]) (by decide +kernel),
    cutoff n s 0 (M [1,1]) (by decide +kernel),
    cutoff n s 0 (M [2]) (by decide +kernel),
    w0_nil]
  ring

theorem w2_nil (n s : ℚ) :
    walks n s 2 (M []) = 2*n + s^2 := by
  rw [go n s 1 _ (by decide +kernel), advance_nil]
  simp only [w1_nil,
    w1_1]
  ring

theorem w2_1 (n s : ℚ) :
    walks n s 2 (M [1]) = 2*s := by
  rw [go n s 1 _ (by decide +kernel), advance_1]
  simp only [w1_1,
    cutoff n s 1 (M [1,1]) (by decide +kernel),
    cutoff n s 1 (M [2]) (by decide +kernel),
    w1_nil]
  ring

theorem w2_11 (n s : ℚ) :
    walks n s 2 (M [1,1]) = 2 := by
  rw [go n s 1 _ (by decide +kernel), advance_11]
  simp only [cutoff n s 1 (M [1,1]) (by decide +kernel),
    cutoff n s 1 (M [1,1,1]) (by decide +kernel),
    cutoff n s 1 (M [1,2]) (by decide +kernel),
    w1_1]
  ring

theorem w2_2 (n s : ℚ) :
    walks n s 2 (M [2]) = 1 := by
  rw [go n s 1 _ (by decide +kernel), advance_2]
  simp only [cutoff n s 1 (M [2]) (by decide +kernel),
    cutoff n s 1 (M [1,2]) (by decide +kernel),
    cutoff n s 1 (M [3]) (by decide +kernel),
    w1_1]
  ring

theorem w3_nil (n s : ℚ) :
    walks n s 3 (M []) = 6*n*s + s^3 := by
  rw [go n s 2 _ (by decide +kernel), advance_nil]
  simp only [w2_nil,
    w2_1]
  ring

theorem w3_1 (n s : ℚ) :
    walks n s 3 (M [1]) = 6*n + 3*s^2 - 3 := by
  rw [go n s 2 _ (by decide +kernel), advance_1]
  simp only [w2_1,
    w2_11,
    w2_2,
    w2_nil]
  ring

theorem w3_11 (n s : ℚ) :
    walks n s 3 (M [1,1]) = 6*s := by
  rw [go n s 2 _ (by decide +kernel), advance_11]
  simp only [w2_11,
    cutoff n s 2 (M [1,1,1]) (by decide +kernel),
    cutoff n s 2 (M [1,2]) (by decide +kernel),
    w2_1]
  ring

theorem w3_111 (n s : ℚ) :
    walks n s 3 (M [1,1,1]) = 6 := by
  rw [go n s 2 _ (by decide +kernel), advance_111]
  simp only [cutoff n s 2 (M [1,1,1]) (by decide +kernel),
    cutoff n s 2 (M [1,1,1,1]) (by decide +kernel),
    cutoff n s 2 (M [1,1,2]) (by decide +kernel),
    w2_11]
  ring

theorem w3_12 (n s : ℚ) :
    walks n s 3 (M [1,2]) = 3 := by
  rw [go n s 2 _ (by decide +kernel), advance_12]
  simp only [cutoff n s 2 (M [1,2]) (by decide +kernel),
    cutoff n s 2 (M [1,1,2]) (by decide +kernel),
    cutoff n s 2 (M [1,3]) (by decide +kernel),
    w2_11,
    cutoff n s 2 (M [2,2]) (by decide +kernel),
    w2_2]
  ring

theorem w3_2 (n s : ℚ) :
    walks n s 3 (M [2]) = 3*s := by
  rw [go n s 2 _ (by decide +kernel), advance_2]
  simp only [w2_2,
    cutoff n s 2 (M [1,2]) (by decide +kernel),
    cutoff n s 2 (M [3]) (by decide +kernel),
    w2_1]
  ring

theorem w3_3 (n s : ℚ) :
    walks n s 3 (M [3]) = 1 := by
  rw [go n s 2 _ (by decide +kernel), advance_3]
  simp only [cutoff n s 2 (M [3]) (by decide +kernel),
    cutoff n s 2 (M [1,3]) (by decide +kernel),
    cutoff n s 2 (M [4]) (by decide +kernel),
    w2_2]
  ring

theorem w4_nil (n s : ℚ) :
    walks n s 4 (M []) = 12*n^2 + 12*n*s^2 - 6*n + s^4 := by
  rw [go n s 3 _ (by decide +kernel), advance_nil]
  simp only [w3_nil,
    w3_1]
  ring

theorem w4_1 (n s : ℚ) :
    walks n s 4 (M [1]) = 24*n*s + 4*s^3 - 12*s := by
  rw [go n s 3 _ (by decide +kernel), advance_1]
  simp only [w3_1,
    w3_11,
    w3_2,
    w3_nil]
  ring

theorem w4_11 (n s : ℚ) :
    walks n s 4 (M [1,1]) = 24*n + 12*s^2 - 24 := by
  rw [go n s 3 _ (by decide +kernel), advance_11]
  simp only [w3_11,
    w3_111,
    w3_12,
    w3_1]
  ring

theorem w4_111 (n s : ℚ) :
    walks n s 4 (M [1,1,1]) = 24*s := by
  rw [go n s 3 _ (by decide +kernel), advance_111]
  simp only [w3_111,
    cutoff n s 3 (M [1,1,1,1]) (by decide +kernel),
    cutoff n s 3 (M [1,1,2]) (by decide +kernel),
    w3_11]
  ring

theorem w4_1111 (n s : ℚ) :
    walks n s 4 (M [1,1,1,1]) = 24 := by
  rw [go n s 3 _ (by decide +kernel), advance_1111]
  simp only [cutoff n s 3 (M [1,1,1,1]) (by decide +kernel),
    cutoff n s 3 (M [1,1,1,1,1]) (by decide +kernel),
    cutoff n s 3 (M [1,1,1,2]) (by decide +kernel),
    w3_111]
  ring

theorem w4_112 (n s : ℚ) :
    walks n s 4 (M [1,1,2]) = 12 := by
  rw [go n s 3 _ (by decide +kernel), advance_112]
  simp only [cutoff n s 3 (M [1,1,2]) (by decide +kernel),
    cutoff n s 3 (M [1,1,1,2]) (by decide +kernel),
    cutoff n s 3 (M [1,1,3]) (by decide +kernel),
    w3_111,
    cutoff n s 3 (M [1,2,2]) (by decide +kernel),
    w3_12]
  ring

theorem w4_12 (n s : ℚ) :
    walks n s 4 (M [1,2]) = 12*s := by
  rw [go n s 3 _ (by decide +kernel), advance_12]
  simp only [w3_12,
    cutoff n s 3 (M [1,1,2]) (by decide +kernel),
    cutoff n s 3 (M [1,3]) (by decide +kernel),
    w3_11,
    cutoff n s 3 (M [2,2]) (by decide +kernel),
    w3_2]
  ring

theorem w4_13 (n s : ℚ) :
    walks n s 4 (M [1,3]) = 4 := by
  rw [go n s 3 _ (by decide +kernel), advance_13]
  simp only [cutoff n s 3 (M [1,3]) (by decide +kernel),
    cutoff n s 3 (M [1,1,3]) (by decide +kernel),
    cutoff n s 3 (M [1,4]) (by decide +kernel),
    w3_12,
    cutoff n s 3 (M [2,3]) (by decide +kernel),
    w3_3]
  ring

theorem w4_2 (n s : ℚ) :
    walks n s 4 (M [2]) = 12*n + 6*s^2 - 8 := by
  rw [go n s 3 _ (by decide +kernel), advance_2]
  simp only [w3_2,
    w3_12,
    w3_3,
    w3_1]
  ring

theorem w4_22 (n s : ℚ) :
    walks n s 4 (M [2,2]) = 6 := by
  rw [go n s 3 _ (by decide +kernel), advance_22]
  simp only [cutoff n s 3 (M [2,2]) (by decide +kernel),
    cutoff n s 3 (M [1,2,2]) (by decide +kernel),
    cutoff n s 3 (M [2,3]) (by decide +kernel),
    w3_12]
  ring

theorem w4_3 (n s : ℚ) :
    walks n s 4 (M [3]) = 4*s := by
  rw [go n s 3 _ (by decide +kernel), advance_3]
  simp only [w3_3,
    cutoff n s 3 (M [1,3]) (by decide +kernel),
    cutoff n s 3 (M [4]) (by decide +kernel),
    w3_2]
  ring

theorem w4_4 (n s : ℚ) :
    walks n s 4 (M [4]) = 1 := by
  rw [go n s 3 _ (by decide +kernel), advance_4]
  simp only [cutoff n s 3 (M [4]) (by decide +kernel),
    cutoff n s 3 (M [1,4]) (by decide +kernel),
    cutoff n s 3 (M [5]) (by decide +kernel),
    w3_3]
  ring

theorem w5_nil (n s : ℚ) :
    walks n s 5 (M []) = 60*n^2*s + 20*n*s^3 - 30*n*s + s^5 := by
  rw [go n s 4 _ (by decide +kernel), advance_nil]
  simp only [w4_nil,
    w4_1]
  ring

theorem w5_1 (n s : ℚ) :
    walks n s 5 (M [1]) = 60*n^2 + 60*n*s^2 - 90*n + 5*s^4 - 30*s^2 + 40 := by
  rw [go n s 4 _ (by decide +kernel), advance_1]
  simp only [w4_1,
    w4_11,
    w4_2,
    w4_nil]
  ring

theorem w5_11 (n s : ℚ) :
    walks n s 5 (M [1,1]) = 120*n*s + 20*s^3 - 120*s := by
  rw [go n s 4 _ (by decide +kernel), advance_11]
  simp only [w4_11,
    w4_111,
    w4_12,
    w4_1]
  ring

theorem w5_111 (n s : ℚ) :
    walks n s 5 (M [1,1,1]) = 120*n + 60*s^2 - 180 := by
  rw [go n s 4 _ (by decide +kernel), advance_111]
  simp only [w4_111,
    w4_1111,
    w4_112,
    w4_11]
  ring

theorem w5_1111 (n s : ℚ) :
    walks n s 5 (M [1,1,1,1]) = 120*s := by
  rw [go n s 4 _ (by decide +kernel), advance_1111]
  simp only [w4_1111,
    cutoff n s 4 (M [1,1,1,1,1]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,2]) (by decide +kernel),
    w4_111]
  ring

theorem w5_11111 (n s : ℚ) :
    walks n s 5 (M [1,1,1,1,1]) = 120 := by
  rw [go n s 4 _ (by decide +kernel), advance_11111]
  simp only [cutoff n s 4 (M [1,1,1,1,1]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,2]) (by decide +kernel),
    w4_1111]
  ring

theorem w5_1112 (n s : ℚ) :
    walks n s 5 (M [1,1,1,2]) = 60 := by
  rw [go n s 4 _ (by decide +kernel), advance_1112]
  simp only [cutoff n s 4 (M [1,1,1,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,1,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,3]) (by decide +kernel),
    w4_1111,
    cutoff n s 4 (M [1,1,2,2]) (by decide +kernel),
    w4_112]
  ring

theorem w5_112 (n s : ℚ) :
    walks n s 5 (M [1,1,2]) = 60*s := by
  rw [go n s 4 _ (by decide +kernel), advance_112]
  simp only [w4_112,
    cutoff n s 4 (M [1,1,1,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,3]) (by decide +kernel),
    w4_111,
    cutoff n s 4 (M [1,2,2]) (by decide +kernel),
    w4_12]
  ring

theorem w5_113 (n s : ℚ) :
    walks n s 5 (M [1,1,3]) = 20 := by
  rw [go n s 4 _ (by decide +kernel), advance_113]
  simp only [cutoff n s 4 (M [1,1,3]) (by decide +kernel),
    cutoff n s 4 (M [1,1,1,3]) (by decide +kernel),
    cutoff n s 4 (M [1,1,4]) (by decide +kernel),
    w4_112,
    cutoff n s 4 (M [1,2,3]) (by decide +kernel),
    w4_13]
  ring

theorem w5_12 (n s : ℚ) :
    walks n s 5 (M [1,2]) = 60*n + 30*s^2 - 70 := by
  rw [go n s 4 _ (by decide +kernel), advance_12]
  simp only [w4_12,
    w4_112,
    w4_13,
    w4_11,
    w4_22,
    w4_2]
  ring

theorem w5_122 (n s : ℚ) :
    walks n s 5 (M [1,2,2]) = 30 := by
  rw [go n s 4 _ (by decide +kernel), advance_122]
  simp only [cutoff n s 4 (M [1,2,2]) (by decide +kernel),
    cutoff n s 4 (M [1,1,2,2]) (by decide +kernel),
    cutoff n s 4 (M [1,2,3]) (by decide +kernel),
    w4_112,
    cutoff n s 4 (M [2,2,2]) (by decide +kernel),
    w4_22]
  ring

theorem w5_13 (n s : ℚ) :
    walks n s 5 (M [1,3]) = 20*s := by
  rw [go n s 4 _ (by decide +kernel), advance_13]
  simp only [w4_13,
    cutoff n s 4 (M [1,1,3]) (by decide +kernel),
    cutoff n s 4 (M [1,4]) (by decide +kernel),
    w4_12,
    cutoff n s 4 (M [2,3]) (by decide +kernel),
    w4_3]
  ring

theorem w5_14 (n s : ℚ) :
    walks n s 5 (M [1,4]) = 5 := by
  rw [go n s 4 _ (by decide +kernel), advance_14]
  simp only [cutoff n s 4 (M [1,4]) (by decide +kernel),
    cutoff n s 4 (M [1,1,4]) (by decide +kernel),
    cutoff n s 4 (M [1,5]) (by decide +kernel),
    w4_13,
    cutoff n s 4 (M [2,4]) (by decide +kernel),
    w4_4]
  ring

theorem w5_2 (n s : ℚ) :
    walks n s 5 (M [2]) = 60*n*s + 10*s^3 - 40*s := by
  rw [go n s 4 _ (by decide +kernel), advance_2]
  simp only [w4_2,
    w4_12,
    w4_3,
    w4_1]
  ring

theorem w5_22 (n s : ℚ) :
    walks n s 5 (M [2,2]) = 30*s := by
  rw [go n s 4 _ (by decide +kernel), advance_22]
  simp only [w4_22,
    cutoff n s 4 (M [1,2,2]) (by decide +kernel),
    cutoff n s 4 (M [2,3]) (by decide +kernel),
    w4_12]
  ring

theorem w5_23 (n s : ℚ) :
    walks n s 5 (M [2,3]) = 10 := by
  rw [go n s 4 _ (by decide +kernel), advance_23]
  simp only [cutoff n s 4 (M [2,3]) (by decide +kernel),
    cutoff n s 4 (M [1,2,3]) (by decide +kernel),
    cutoff n s 4 (M [2,4]) (by decide +kernel),
    w4_22,
    cutoff n s 4 (M [3,3]) (by decide +kernel),
    w4_13]
  ring

theorem w5_3 (n s : ℚ) :
    walks n s 5 (M [3]) = 20*n + 10*s^2 - 15 := by
  rw [go n s 4 _ (by decide +kernel), advance_3]
  simp only [w4_3,
    w4_13,
    w4_4,
    w4_2]
  ring

theorem w5_4 (n s : ℚ) :
    walks n s 5 (M [4]) = 5*s := by
  rw [go n s 4 _ (by decide +kernel), advance_4]
  simp only [w4_4,
    cutoff n s 4 (M [1,4]) (by decide +kernel),
    cutoff n s 4 (M [5]) (by decide +kernel),
    w4_3]
  ring

theorem w5_5 (n s : ℚ) :
    walks n s 5 (M [5]) = 1 := by
  rw [go n s 4 _ (by decide +kernel), advance_5]
  simp only [cutoff n s 4 (M [5]) (by decide +kernel),
    cutoff n s 4 (M [1,5]) (by decide +kernel),
    cutoff n s 4 (M [6]) (by decide +kernel),
    w4_4]
  ring

theorem w6_nil (n s : ℚ) :
    walks n s 6 (M []) = 120*n^3 + 180*n^2*s^2 - 180*n^2 + 30*n*s^4 - 90*n*s^2 + 80*n + s^6 := by
  rw [go n s 5 _ (by decide +kernel), advance_nil]
  simp only [w5_nil,
    w5_1]
  ring

theorem w6_1 (n s : ℚ) :
    walks n s 6 (M [1]) = 360*n^2*s + 120*n*s^3 - 540*n*s + 6*s^5 - 60*s^3 + 240*s := by
  rw [go n s 5 _ (by decide +kernel), advance_1]
  simp only [w5_1,
    w5_11,
    w5_2,
    w5_nil]
  ring

theorem w6_11 (n s : ℚ) :
    walks n s 6 (M [1,1]) = 360*n^2 + 360*n*s^2 - 900*n + 30*s^4 - 360*s^2 + 660 := by
  rw [go n s 5 _ (by decide +kernel), advance_11]
  simp only [w5_11,
    w5_111,
    w5_12,
    w5_1]
  ring

theorem w6_111 (n s : ℚ) :
    walks n s 6 (M [1,1,1]) = 720*n*s + 120*s^3 - 1080*s := by
  rw [go n s 5 _ (by decide +kernel), advance_111]
  simp only [w5_111,
    w5_1111,
    w5_112,
    w5_11]
  ring

theorem w6_1111 (n s : ℚ) :
    walks n s 6 (M [1,1,1,1]) = 720*n + 360*s^2 - 1440 := by
  rw [go n s 5 _ (by decide +kernel), advance_1111]
  simp only [w5_1111,
    w5_11111,
    w5_1112,
    w5_111]
  ring

theorem w6_11111 (n s : ℚ) :
    walks n s 6 (M [1,1,1,1,1]) = 720*s := by
  rw [go n s 5 _ (by decide +kernel), advance_11111]
  simp only [w5_11111,
    cutoff n s 5 (M [1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,1,2]) (by decide +kernel),
    w5_1111]
  ring

theorem w6_111111 (n s : ℚ) :
    walks n s 6 (M [1,1,1,1,1,1]) = 720 := by
  rw [go n s 5 _ (by decide +kernel), advance_111111]
  simp only [cutoff n s 5 (M [1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,1,1,1,1]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,1,1,2]) (by decide +kernel),
    w5_11111]
  ring

theorem w6_11112 (n s : ℚ) :
    walks n s 6 (M [1,1,1,1,2]) = 360 := by
  rw [go n s 5 _ (by decide +kernel), advance_11112]
  simp only [cutoff n s 5 (M [1,1,1,1,2]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,1,1,2]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,1,3]) (by decide +kernel),
    w5_11111,
    cutoff n s 5 (M [1,1,1,2,2]) (by decide +kernel),
    w5_1112]
  ring

theorem w6_1112 (n s : ℚ) :
    walks n s 6 (M [1,1,1,2]) = 360*s := by
  rw [go n s 5 _ (by decide +kernel), advance_1112]
  simp only [w5_1112,
    cutoff n s 5 (M [1,1,1,1,2]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,3]) (by decide +kernel),
    w5_1111,
    cutoff n s 5 (M [1,1,2,2]) (by decide +kernel),
    w5_112]
  ring

theorem w6_1113 (n s : ℚ) :
    walks n s 6 (M [1,1,1,3]) = 120 := by
  rw [go n s 5 _ (by decide +kernel), advance_1113]
  simp only [cutoff n s 5 (M [1,1,1,3]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,1,3]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,4]) (by decide +kernel),
    w5_1112,
    cutoff n s 5 (M [1,1,2,3]) (by decide +kernel),
    w5_113]
  ring

theorem w6_112 (n s : ℚ) :
    walks n s 6 (M [1,1,2]) = 360*n + 180*s^2 - 600 := by
  rw [go n s 5 _ (by decide +kernel), advance_112]
  simp only [w5_112,
    w5_1112,
    w5_113,
    w5_111,
    w5_122,
    w5_12]
  ring

theorem w6_1122 (n s : ℚ) :
    walks n s 6 (M [1,1,2,2]) = 180 := by
  rw [go n s 5 _ (by decide +kernel), advance_1122]
  simp only [cutoff n s 5 (M [1,1,2,2]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,2,2]) (by decide +kernel),
    cutoff n s 5 (M [1,1,2,3]) (by decide +kernel),
    w5_1112,
    cutoff n s 5 (M [1,2,2,2]) (by decide +kernel),
    w5_122]
  ring

theorem w6_113 (n s : ℚ) :
    walks n s 6 (M [1,1,3]) = 120*s := by
  rw [go n s 5 _ (by decide +kernel), advance_113]
  simp only [w5_113,
    cutoff n s 5 (M [1,1,1,3]) (by decide +kernel),
    cutoff n s 5 (M [1,1,4]) (by decide +kernel),
    w5_112,
    cutoff n s 5 (M [1,2,3]) (by decide +kernel),
    w5_13]
  ring

theorem w6_114 (n s : ℚ) :
    walks n s 6 (M [1,1,4]) = 30 := by
  rw [go n s 5 _ (by decide +kernel), advance_114]
  simp only [cutoff n s 5 (M [1,1,4]) (by decide +kernel),
    cutoff n s 5 (M [1,1,1,4]) (by decide +kernel),
    cutoff n s 5 (M [1,1,5]) (by decide +kernel),
    w5_113,
    cutoff n s 5 (M [1,2,4]) (by decide +kernel),
    w5_14]
  ring

theorem w6_12 (n s : ℚ) :
    walks n s 6 (M [1,2]) = 360*n*s + 60*s^3 - 420*s := by
  rw [go n s 5 _ (by decide +kernel), advance_12]
  simp only [w5_12,
    w5_112,
    w5_13,
    w5_11,
    w5_22,
    w5_2]
  ring

theorem w6_122 (n s : ℚ) :
    walks n s 6 (M [1,2,2]) = 180*s := by
  rw [go n s 5 _ (by decide +kernel), advance_122]
  simp only [w5_122,
    cutoff n s 5 (M [1,1,2,2]) (by decide +kernel),
    cutoff n s 5 (M [1,2,3]) (by decide +kernel),
    w5_112,
    cutoff n s 5 (M [2,2,2]) (by decide +kernel),
    w5_22]
  ring

theorem w6_123 (n s : ℚ) :
    walks n s 6 (M [1,2,3]) = 60 := by
  rw [go n s 5 _ (by decide +kernel), advance_123]
  simp only [cutoff n s 5 (M [1,2,3]) (by decide +kernel),
    cutoff n s 5 (M [1,1,2,3]) (by decide +kernel),
    cutoff n s 5 (M [1,2,4]) (by decide +kernel),
    w5_122,
    cutoff n s 5 (M [1,3,3]) (by decide +kernel),
    w5_113,
    cutoff n s 5 (M [2,2,3]) (by decide +kernel),
    w5_23]
  ring

theorem w6_13 (n s : ℚ) :
    walks n s 6 (M [1,3]) = 120*n + 60*s^2 - 150 := by
  rw [go n s 5 _ (by decide +kernel), advance_13]
  simp only [w5_13,
    w5_113,
    w5_14,
    w5_12,
    w5_23,
    w5_3]
  ring

theorem w6_14 (n s : ℚ) :
    walks n s 6 (M [1,4]) = 30*s := by
  rw [go n s 5 _ (by decide +kernel), advance_14]
  simp only [w5_14,
    cutoff n s 5 (M [1,1,4]) (by decide +kernel),
    cutoff n s 5 (M [1,5]) (by decide +kernel),
    w5_13,
    cutoff n s 5 (M [2,4]) (by decide +kernel),
    w5_4]
  ring

theorem w6_15 (n s : ℚ) :
    walks n s 6 (M [1,5]) = 6 := by
  rw [go n s 5 _ (by decide +kernel), advance_15]
  simp only [cutoff n s 5 (M [1,5]) (by decide +kernel),
    cutoff n s 5 (M [1,1,5]) (by decide +kernel),
    cutoff n s 5 (M [1,6]) (by decide +kernel),
    w5_14,
    cutoff n s 5 (M [2,5]) (by decide +kernel),
    w5_5]
  ring

theorem w6_2 (n s : ℚ) :
    walks n s 6 (M [2]) = 180*n^2 + 180*n*s^2 - 330*n + 15*s^4 - 120*s^2 + 165 := by
  rw [go n s 5 _ (by decide +kernel), advance_2]
  simp only [w5_2,
    w5_12,
    w5_3,
    w5_1]
  ring

theorem w6_22 (n s : ℚ) :
    walks n s 6 (M [2,2]) = 180*n + 90*s^2 - 240 := by
  rw [go n s 5 _ (by decide +kernel), advance_22]
  simp only [w5_22,
    w5_122,
    w5_23,
    w5_12]
  ring

theorem w6_222 (n s : ℚ) :
    walks n s 6 (M [2,2,2]) = 90 := by
  rw [go n s 5 _ (by decide +kernel), advance_222]
  simp only [cutoff n s 5 (M [2,2,2]) (by decide +kernel),
    cutoff n s 5 (M [1,2,2,2]) (by decide +kernel),
    cutoff n s 5 (M [2,2,3]) (by decide +kernel),
    w5_122]
  ring

theorem w6_23 (n s : ℚ) :
    walks n s 6 (M [2,3]) = 60*s := by
  rw [go n s 5 _ (by decide +kernel), advance_23]
  simp only [w5_23,
    cutoff n s 5 (M [1,2,3]) (by decide +kernel),
    cutoff n s 5 (M [2,4]) (by decide +kernel),
    w5_22,
    cutoff n s 5 (M [3,3]) (by decide +kernel),
    w5_13]
  ring

theorem w6_24 (n s : ℚ) :
    walks n s 6 (M [2,4]) = 15 := by
  rw [go n s 5 _ (by decide +kernel), advance_24]
  simp only [cutoff n s 5 (M [2,4]) (by decide +kernel),
    cutoff n s 5 (M [1,2,4]) (by decide +kernel),
    cutoff n s 5 (M [2,5]) (by decide +kernel),
    w5_23,
    cutoff n s 5 (M [3,4]) (by decide +kernel),
    w5_14]
  ring

theorem w6_3 (n s : ℚ) :
    walks n s 6 (M [3]) = 120*n*s + 20*s^3 - 90*s := by
  rw [go n s 5 _ (by decide +kernel), advance_3]
  simp only [w5_3,
    w5_13,
    w5_4,
    w5_2]
  ring

theorem w6_33 (n s : ℚ) :
    walks n s 6 (M [3,3]) = 20 := by
  rw [go n s 5 _ (by decide +kernel), advance_33]
  simp only [cutoff n s 5 (M [3,3]) (by decide +kernel),
    cutoff n s 5 (M [1,3,3]) (by decide +kernel),
    cutoff n s 5 (M [3,4]) (by decide +kernel),
    w5_23]
  ring

theorem w6_4 (n s : ℚ) :
    walks n s 6 (M [4]) = 30*n + 15*s^2 - 24 := by
  rw [go n s 5 _ (by decide +kernel), advance_4]
  simp only [w5_4,
    w5_14,
    w5_5,
    w5_3]
  ring

theorem w6_5 (n s : ℚ) :
    walks n s 6 (M [5]) = 6*s := by
  rw [go n s 5 _ (by decide +kernel), advance_5]
  simp only [w5_5,
    cutoff n s 5 (M [1,5]) (by decide +kernel),
    cutoff n s 5 (M [6]) (by decide +kernel),
    w5_4]
  ring

theorem w6_6 (n s : ℚ) :
    walks n s 6 (M [6]) = 1 := by
  rw [go n s 5 _ (by decide +kernel), advance_6]
  simp only [cutoff n s 5 (M [6]) (by decide +kernel),
    cutoff n s 5 (M [1,6]) (by decide +kernel),
    cutoff n s 5 (M [7]) (by decide +kernel),
    w5_5]
  ring


end A60.Words.Table
end
