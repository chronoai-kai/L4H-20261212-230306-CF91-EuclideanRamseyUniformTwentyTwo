import IntegerMaximum
import TwentyTwoTable08

namespace TwentyTwoTable09

private theorem column0 : collisionColumnCheck 33 22 15 4 15 2 0 = true := by
  decide +kernel

private theorem column1 : collisionColumnCheck 33 22 15 4 15 2 1 = true := by
  decide +kernel

private theorem column2 : collisionColumnCheck 33 22 15 4 15 2 2 = true := by
  decide +kernel

private theorem column3 : collisionColumnCheck 33 22 15 4 15 2 3 = true := by
  decide +kernel

private theorem column4 : collisionColumnCheck 33 22 15 4 15 2 4 = true := by
  decide +kernel

private theorem column5 : collisionColumnCheck 33 22 15 4 15 2 5 = true := by
  decide +kernel

private theorem column6 : collisionColumnCheck 33 22 15 4 15 2 6 = true := by
  decide +kernel

private theorem column7 : collisionColumnCheck 33 22 15 4 15 2 7 = true := by
  decide +kernel

private theorem column8 : collisionColumnCheck 33 22 15 4 15 2 8 = true := by
  decide +kernel

private theorem column9 : collisionColumnCheck 33 22 15 4 15 2 9 = true := by
  decide +kernel

private theorem column10 : collisionColumnCheck 33 22 15 4 15 2 10 = true := by
  decide +kernel

private theorem column11 : collisionColumnCheck 33 22 15 4 15 2 11 = true := by
  decide +kernel

private theorem column12 : collisionColumnCheck 33 22 15 4 15 2 12 = true := by
  decide +kernel

private theorem column13 : collisionColumnCheck 33 22 15 4 15 2 13 = true := by
  decide +kernel

private theorem column14 : collisionColumnCheck 33 22 15 4 15 2 14 = true := by
  decide +kernel

private theorem column15 : collisionColumnCheck 33 22 15 4 15 2 15 = true := by
  decide +kernel

private theorem column16 : collisionColumnCheck 33 22 15 4 15 2 16 = true := by
  decide +kernel

private theorem column17 : collisionColumnCheck 33 22 15 4 15 2 17 = true := by
  decide +kernel

private theorem column18 : collisionColumnCheck 33 22 15 4 15 2 18 = true := by
  decide +kernel

private theorem column19 : collisionColumnCheck 33 22 15 4 15 2 19 = true := by
  decide +kernel

private theorem column20 : collisionColumnCheck 33 22 15 4 15 2 20 = true := by
  decide +kernel

private theorem column21 : collisionColumnCheck 33 22 15 4 15 2 21 = true := by
  decide +kernel

theorem gap_le :
    ramseyMaxGap 33 22 ((15 : ℝ)/4) ≤ (15 : ℝ)/2 := by
  simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one] using
    (twentyTwo_integer_maximum_le 33 15 15
      4 2 (by decide) (by decide) (by decide) (by
        intro j
        fin_cases j
        · exact column0
        · exact column1
        · exact column2
        · exact column3
        · exact column4
        · exact column5
        · exact column6
        · exact column7
        · exact column8
        · exact column9
        · exact column10
        · exact column11
        · exact column12
        · exact column13
        · exact column14
        · exact column15
        · exact column16
        · exact column17
        · exact column18
        · exact column19
        · exact column20
        · exact column21
))

end TwentyTwoTable09
