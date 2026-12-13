import IntegerMaximum
import TwentyTwoInterval31

namespace TwentyTwoTable00

private theorem column0 : collisionColumnCheck 17 22 1 1 4 1 0 = true := by
  decide +kernel

private theorem column1 : collisionColumnCheck 17 22 1 1 4 1 1 = true := by
  decide +kernel

private theorem column2 : collisionColumnCheck 17 22 1 1 4 1 2 = true := by
  decide +kernel

private theorem column3 : collisionColumnCheck 17 22 1 1 4 1 3 = true := by
  decide +kernel

private theorem column4 : collisionColumnCheck 17 22 1 1 4 1 4 = true := by
  decide +kernel

private theorem column5 : collisionColumnCheck 17 22 1 1 4 1 5 = true := by
  decide +kernel

private theorem column6 : collisionColumnCheck 17 22 1 1 4 1 6 = true := by
  decide +kernel

private theorem column7 : collisionColumnCheck 17 22 1 1 4 1 7 = true := by
  decide +kernel

private theorem column8 : collisionColumnCheck 17 22 1 1 4 1 8 = true := by
  decide +kernel

private theorem column9 : collisionColumnCheck 17 22 1 1 4 1 9 = true := by
  decide +kernel

private theorem column10 : collisionColumnCheck 17 22 1 1 4 1 10 = true := by
  decide +kernel

private theorem column11 : collisionColumnCheck 17 22 1 1 4 1 11 = true := by
  decide +kernel

private theorem column12 : collisionColumnCheck 17 22 1 1 4 1 12 = true := by
  decide +kernel

private theorem column13 : collisionColumnCheck 17 22 1 1 4 1 13 = true := by
  decide +kernel

private theorem column14 : collisionColumnCheck 17 22 1 1 4 1 14 = true := by
  decide +kernel

private theorem column15 : collisionColumnCheck 17 22 1 1 4 1 15 = true := by
  decide +kernel

private theorem column16 : collisionColumnCheck 17 22 1 1 4 1 16 = true := by
  decide +kernel

private theorem column17 : collisionColumnCheck 17 22 1 1 4 1 17 = true := by
  decide +kernel

private theorem column18 : collisionColumnCheck 17 22 1 1 4 1 18 = true := by
  decide +kernel

private theorem column19 : collisionColumnCheck 17 22 1 1 4 1 19 = true := by
  decide +kernel

private theorem column20 : collisionColumnCheck 17 22 1 1 4 1 20 = true := by
  decide +kernel

private theorem column21 : collisionColumnCheck 17 22 1 1 4 1 21 = true := by
  decide +kernel

theorem gap_le :
    ramseyMaxGap 17 22 ((1 : ℝ)/1) ≤ (4 : ℝ)/1 := by
  simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one] using
    (twentyTwo_integer_maximum_le 17 1 4
      1 1 (by decide) (by decide) (by decide) (by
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

end TwentyTwoTable00
