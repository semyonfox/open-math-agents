import OMAStatements.S_mo_474394
import Mathlib

open OMA.S_mo_474394

/-- Ian Wanless's balanced frequency square of order `6` on the symbols `0, 1, 2`. -/
def W : Fin 6 → Fin 6 → Fin 3 :=
  ![![0, 0, 1, 2, 1, 2],
    ![0, 0, 2, 1, 2, 1],
    ![1, 2, 1, 2, 0, 0],
    ![2, 1, 2, 1, 0, 0],
    ![1, 2, 0, 0, 1, 2],
    ![2, 1, 0, 0, 2, 1]]

-- every row and column has each symbol twice, but no 3 x 3 subsquare sees all symbols in each line
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474394.main) := fun h =>
  absurd (h 3 2 (by norm_num) (by norm_num) W (by decide) (by decide)) (by decide +kernel)
