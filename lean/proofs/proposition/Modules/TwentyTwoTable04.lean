import IntegerMaximum
import TwentyTwoTable03

namespace TwentyTwoTable04

private theorem column0 : collisionColumnCheck 17 22 3 5 39 10 0 = true := by
  decide +kernel

private theorem column1 : collisionColumnCheck 17 22 3 5 39 10 1 = true := by
  decide +kernel

private theorem column2 : collisionColumnCheck 17 22 3 5 39 10 2 = true := by
  decide +kernel

private theorem column3 : collisionColumnCheck 17 22 3 5 39 10 3 = true := by
  decide +kernel

private theorem column4 : collisionColumnCheck 17 22 3 5 39 10 4 = true := by
  decide +kernel

private theorem column5 : collisionColumnCheck 17 22 3 5 39 10 5 = true := by
  decide +kernel

private theorem column6 : collisionColumnCheck 17 22 3 5 39 10 6 = true := by
  decide +kernel

private theorem column7 : collisionColumnCheck 17 22 3 5 39 10 7 = true := by
  decide +kernel

private theorem column8 : collisionColumnCheck 17 22 3 5 39 10 8 = true := by
  decide +kernel

private theorem column9 : collisionColumnCheck 17 22 3 5 39 10 9 = true := by
  decide +kernel

private theorem column10 : collisionColumnCheck 17 22 3 5 39 10 10 = true := by
  decide +kernel

private theorem column11 : collisionColumnCheck 17 22 3 5 39 10 11 = true := by
  decide +kernel

private theorem column12 : collisionColumnCheck 17 22 3 5 39 10 12 = true := by
  decide +kernel

private theorem column13 : collisionColumnCheck 17 22 3 5 39 10 13 = true := by
  decide +kernel

private theorem column14 : collisionColumnCheck 17 22 3 5 39 10 14 = true := by
  decide +kernel

private theorem column15 : collisionColumnCheck 17 22 3 5 39 10 15 = true := by
  decide +kernel

private theorem column16 : collisionColumnCheck 17 22 3 5 39 10 16 = true := by
  decide +kernel

private theorem column17 : collisionColumnCheck 17 22 3 5 39 10 17 = true := by
  decide +kernel

private theorem column18 : collisionColumnCheck 17 22 3 5 39 10 18 = true := by
  decide +kernel

private theorem column19 : collisionColumnCheck 17 22 3 5 39 10 19 = true := by
  decide +kernel

private theorem column20 : collisionColumnCheck 17 22 3 5 39 10 20 = true := by
  decide +kernel

private theorem column21 : collisionColumnCheck 17 22 3 5 39 10 21 = true := by
  decide +kernel

theorem gap_le :
    ramseyMaxGap 17 22 ((3 : ℝ)/5) ≤ (39 : ℝ)/10 := by
  simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one] using
    (twentyTwo_integer_maximum_le 17 3 39
      5 10 (by decide) (by decide) (by decide) (by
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

end TwentyTwoTable04
