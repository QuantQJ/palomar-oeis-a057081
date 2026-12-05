module

import Solution

/-! Prints, fully elaborated, the definitions and the types of the theorems of `Solution.lean`.
Run: `lake env lean verification/PrintSolution.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print OeisA057081.a
#print OeisA057081.s
#check @OeisA057081.finite_sum
#check @OeisA057081.infinite_sum
