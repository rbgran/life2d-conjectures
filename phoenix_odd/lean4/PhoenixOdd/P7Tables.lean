import PhoenixOdd.P5Certs

namespace PhoenixOdd

open Std.Sat

/-- The 9 cells of the 3×3 neighborhood centered at (0, 0) in row-major order. -/
def cells3x3 : Fin 9 → Int × Int
  | ⟨0, _⟩ => (-1, -1) | ⟨1, _⟩ => (0, -1) | ⟨2, _⟩ => (1, -1)
  | ⟨3, _⟩ => (-1,  0) | ⟨4, _⟩ => (0,  0) | ⟨5, _⟩ => (1,  0)
  | ⟨6, _⟩ => (-1,  1) | ⟨7, _⟩ => (0,  1) | ⟨8, _⟩ => (1,  1)

/-- 10-variable prime-implicate clauses for the 99 allowed phoenix 3×3→next states. -/
def pi99 : List (List (Fin 10 × Bool)) :=
[
  [(0, false), (1, false), (2, false)],
  [(0, false), (1, false), (3, false)],
  [(0, false), (2, false), (3, false), (5, true), (8, true), (9, true)],
  [(1, false), (2, false), (3, false)],
  [(0, false), (1, false), (4, false)],
  [(0, false), (2, false), (4, false)],
  [(1, false), (2, false), (4, false)],
  [(0, false), (3, false), (4, false)],
  [(1, false), (3, false), (4, false)],
  [(2, false), (3, false), (4, false)],
  [(0, false), (1, false), (5, false)],
  [(0, false), (2, false), (3, true), (5, false), (6, true), (9, true)],
  [(1, false), (2, false), (5, false)],
  [(0, false), (2, true), (3, false), (5, false), (8, true), (9, true)],
  [(1, false), (3, false), (5, false)],
  [(0, true), (2, false), (3, false), (5, false), (6, true), (9, true)],
  [(0, false), (4, false), (5, false)],
  [(1, false), (4, false), (5, false)],
  [(2, false), (4, false), (5, false)],
  [(3, false), (4, false), (5, false)],
  [(0, false), (1, false), (6, false), (7, true), (8, true), (9, true)],
  [(0, false), (2, false), (5, true), (6, false), (7, true), (8, true), (9, true)],
  [(1, false), (2, false), (6, false), (7, true), (8, true), (9, true)],
  [(0, false), (3, false), (6, false)],
  [(1, false), (3, false), (6, false)],
  [(2, false), (3, false), (5, true), (6, false), (8, true), (9, true)],
  [(0, false), (4, false), (6, false)],
  [(1, false), (4, false), (6, false)],
  [(2, false), (4, false), (6, false)],
  [(3, false), (4, false), (6, false)],
  [(0, false), (2, true), (5, false), (6, false), (8, true), (9, true)],
  [(1, false), (5, false), (6, false), (9, true)],
  [(0, true), (2, false), (3, true), (5, false), (6, false), (9, true)],
  [(2, true), (3, false), (5, false), (6, false), (8, true), (9, true)],
  [(4, false), (5, false), (6, false)],
  [(0, false), (1, false), (6, true), (7, false), (8, true), (9, true)],
  [(0, false), (2, false), (6, true), (7, false), (8, true), (9, true)],
  [(1, false), (2, false), (6, true), (7, false), (8, true), (9, true)],
  [(0, false), (3, false), (7, false)],
  [(1, false), (3, false), (7, false)],
  [(2, false), (3, false), (7, false), (9, true)],
  [(0, false), (4, false), (7, false)],
  [(1, false), (4, false), (7, false)],
  [(2, false), (4, false), (7, false)],
  [(3, false), (4, false), (7, false)],
  [(0, false), (5, false), (7, false), (9, true)],
  [(1, false), (5, false), (7, false)],
  [(2, false), (5, false), (7, false)],
  [(3, false), (5, false), (7, false)],
  [(4, false), (5, false), (7, false)],
  [(0, false), (1, true), (2, true), (6, false), (7, false), (9, true)],
  [(0, true), (1, false), (2, true), (6, false), (7, false), (9, true)],
  [(0, true), (1, true), (2, false), (6, false), (7, false), (9, true)],
  [(3, false), (6, false), (7, false)],
  [(4, false), (6, false), (7, false)],
  [(5, false), (6, false), (7, false)],
  [(0, false), (1, false), (6, true), (7, true), (8, false), (9, true)],
  [(0, false), (2, false), (3, true), (6, true), (7, true), (8, false), (9, true)],
  [(1, false), (2, false), (6, true), (7, true), (8, false), (9, true)],
  [(0, false), (2, true), (3, false), (5, true), (8, false), (9, true)],
  [(1, false), (3, false), (8, false), (9, true)],
  [(0, true), (2, false), (3, false), (6, true), (8, false), (9, true)],
  [(0, false), (4, false), (8, false)],
  [(1, false), (4, false), (8, false)],
  [(2, false), (4, false), (8, false)],
  [(3, false), (4, false), (8, false)],
  [(0, false), (3, true), (5, false), (6, true), (8, false), (9, true)],
  [(1, false), (5, false), (8, false)],
  [(2, false), (5, false), (8, false)],
  [(0, true), (3, false), (5, false), (6, true), (8, false), (9, true)],
  [(4, false), (5, false), (8, false)],
  [(0, false), (1, true), (2, true), (5, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, true), (2, false), (3, true), (6, false), (8, false), (9, true)],
  [(2, true), (3, false), (5, true), (6, false), (8, false), (9, true)],
  [(4, false), (6, false), (8, false)],
  [(0, true), (3, true), (5, false), (6, false), (8, false), (9, true)],
  [(0, false), (1, true), (2, true), (7, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (7, false), (8, false), (9, true)],
  [(0, true), (1, true), (2, false), (7, false), (8, false), (9, true)],
  [(3, false), (7, false), (8, false)],
  [(4, false), (7, false), (8, false)],
  [(5, false), (7, false), (8, false)],
  [(6, false), (7, false), (8, false)],
  [(3, true), (5, true), (6, true), (7, true), (8, true), (9, false)],
  [(2, true), (5, true), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (5, true), (6, true), (7, true), (8, true), (9, false)],
  [(2, true), (3, true), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, true), (3, true), (5, true), (7, true), (8, true), (9, false)],
  [(1, true), (2, true), (5, true), (7, true), (8, true), (9, false)],
  [(0, true), (2, true), (5, true), (7, true), (8, true), (9, false)],
  [(1, true), (2, true), (5, true), (6, true), (8, true), (9, false)],
  [(0, true), (1, true), (3, true), (6, true), (8, true), (9, false)],
  [(0, true), (2, true), (6, true), (8, true), (9, false)],
  [(0, true), (1, true), (2, true), (5, true), (8, true), (9, false)],
  [(0, true), (1, true), (2, true), (3, true), (8, true), (9, false)],
  [(1, true), (2, true), (3, true), (5, true), (6, true), (7, true), (9, false)],
  [(0, true), (2, true), (3, true), (6, true), (7, true), (9, false)],
  [(0, true), (1, true), (3, true), (6, true), (7, true), (9, false)],
  [(0, true), (1, true), (2, true), (5, true), (6, true), (9, false)],
  [(0, true), (1, true), (2, true), (3, true), (6, true), (9, false)],
  [(0, true), (1, true), (2, true), (3, true), (5, true), (9, false)],
  [(1, false), (6, true), (7, true), (8, true), (9, false)],
  [(2, true), (3, false), (5, true), (8, true), (9, false)],
  [(1, false), (3, false), (8, true), (9, false)],
  [(4, false), (9, false)],
  [(0, true), (3, true), (5, false), (6, true), (9, false)],
  [(1, false), (5, false), (6, true), (9, false)],
  [(0, false), (2, false), (3, false), (5, false), (9, false)],
  [(0, false), (2, false), (5, false), (6, false), (9, false)],
  [(2, false), (3, false), (5, false), (6, false), (9, false)],
  [(0, true), (1, true), (2, true), (7, false), (9, false)],
  [(2, true), (3, false), (7, false), (9, false)],
  [(0, true), (5, false), (7, false), (9, false)],
  [(0, false), (1, false), (6, false), (7, false), (9, false)],
  [(0, false), (2, false), (6, false), (7, false), (9, false)],
  [(1, false), (2, false), (6, false), (7, false), (9, false)],
  [(0, false), (2, false), (3, false), (8, false), (9, false)],
  [(0, false), (3, false), (5, false), (8, false), (9, false)],
  [(0, false), (1, false), (6, false), (8, false), (9, false)],
  [(0, false), (2, false), (6, false), (8, false), (9, false)],
  [(1, false), (2, false), (6, false), (8, false), (9, false)],
  [(2, false), (3, false), (6, false), (8, false), (9, false)],
  [(0, false), (5, false), (6, false), (8, false), (9, false)],
  [(3, false), (5, false), (6, false), (8, false), (9, false)],
  [(0, false), (1, false), (7, false), (8, false), (9, false)],
  [(0, false), (2, false), (7, false), (8, false), (9, false)],
  [(1, false), (2, false), (7, false), (8, false), (9, false)]
]

/-- 10-variable prime-implicate clauses for the 95 states (99 minus orbit 8). -/
def pi95 : List (List (Fin 10 × Bool)) :=
[
  [(0, false), (1, false), (2, false)],
  [(0, false), (1, false), (3, false)],
  [(0, false), (2, false), (3, false), (5, true), (8, true), (9, true)],
  [(1, false), (2, false), (3, false)],
  [(0, false), (1, false), (4, false)],
  [(0, false), (2, false), (4, false)],
  [(1, false), (2, false), (4, false)],
  [(0, false), (3, false), (4, false)],
  [(1, false), (3, false), (4, false)],
  [(2, false), (3, false), (4, false)],
  [(0, false), (1, false), (5, false)],
  [(0, false), (2, false), (3, true), (5, false), (6, true), (9, true)],
  [(1, false), (2, false), (5, false)],
  [(0, false), (2, true), (3, false), (5, false), (8, true), (9, true)],
  [(1, false), (3, false), (5, false)],
  [(0, true), (2, false), (3, false), (5, false), (6, true), (9, true)],
  [(0, false), (4, false), (5, false)],
  [(1, false), (4, false), (5, false)],
  [(2, false), (4, false), (5, false)],
  [(3, false), (4, false), (5, false)],
  [(0, false), (1, false), (6, false), (7, true), (8, true), (9, true)],
  [(0, false), (2, false), (5, true), (6, false), (7, true), (8, true), (9, true)],
  [(1, false), (2, false), (6, false), (7, true), (8, true), (9, true)],
  [(0, false), (3, false), (6, false)],
  [(1, false), (3, false), (6, false)],
  [(2, false), (3, false), (5, true), (6, false), (8, true), (9, true)],
  [(0, false), (4, false), (6, false)],
  [(1, false), (4, false), (6, false)],
  [(2, false), (4, false), (6, false)],
  [(3, false), (4, false), (6, false)],
  [(0, false), (2, true), (5, false), (6, false), (8, true), (9, true)],
  [(1, false), (5, false), (6, false)],
  [(0, true), (2, false), (3, true), (5, false), (6, false), (9, true)],
  [(2, true), (3, false), (5, false), (6, false), (8, true), (9, true)],
  [(4, false), (5, false), (6, false)],
  [(0, false), (1, false), (6, true), (7, false), (8, true), (9, true)],
  [(0, false), (2, false), (6, true), (7, false), (8, true), (9, true)],
  [(1, false), (2, false), (6, true), (7, false), (8, true), (9, true)],
  [(0, false), (3, false), (7, false)],
  [(1, false), (3, false), (7, false)],
  [(2, false), (3, false), (7, false)],
  [(0, false), (4, false), (7, false)],
  [(1, false), (4, false), (7, false)],
  [(2, false), (4, false), (7, false)],
  [(3, false), (4, false), (7, false)],
  [(0, false), (5, false), (7, false)],
  [(1, false), (5, false), (7, false)],
  [(2, false), (5, false), (7, false)],
  [(3, false), (5, false), (7, false)],
  [(4, false), (5, false), (7, false)],
  [(0, false), (1, true), (2, true), (6, false), (7, false), (9, true)],
  [(0, true), (1, false), (2, true), (6, false), (7, false), (9, true)],
  [(0, true), (1, true), (2, false), (6, false), (7, false), (9, true)],
  [(3, false), (6, false), (7, false)],
  [(4, false), (6, false), (7, false)],
  [(5, false), (6, false), (7, false)],
  [(0, false), (1, false), (6, true), (7, true), (8, false), (9, true)],
  [(0, false), (2, false), (3, true), (6, true), (7, true), (8, false), (9, true)],
  [(1, false), (2, false), (6, true), (7, true), (8, false), (9, true)],
  [(0, false), (2, true), (3, false), (5, true), (8, false), (9, true)],
  [(1, false), (3, false), (8, false)],
  [(0, true), (2, false), (3, false), (6, true), (8, false), (9, true)],
  [(0, false), (4, false), (8, false)],
  [(1, false), (4, false), (8, false)],
  [(2, false), (4, false), (8, false)],
  [(3, false), (4, false), (8, false)],
  [(0, false), (3, true), (5, false), (6, true), (8, false), (9, true)],
  [(1, false), (5, false), (8, false)],
  [(2, false), (5, false), (8, false)],
  [(0, true), (3, false), (5, false), (6, true), (8, false), (9, true)],
  [(4, false), (5, false), (8, false)],
  [(0, false), (1, true), (2, true), (5, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, true), (2, false), (3, true), (6, false), (8, false), (9, true)],
  [(2, true), (3, false), (5, true), (6, false), (8, false), (9, true)],
  [(4, false), (6, false), (8, false)],
  [(0, true), (3, true), (5, false), (6, false), (8, false), (9, true)],
  [(0, false), (1, true), (2, true), (7, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (7, false), (8, false), (9, true)],
  [(0, true), (1, true), (2, false), (7, false), (8, false), (9, true)],
  [(3, false), (7, false), (8, false)],
  [(4, false), (7, false), (8, false)],
  [(5, false), (7, false), (8, false)],
  [(6, false), (7, false), (8, false)],
  [(3, true), (5, true), (6, true), (7, true), (8, true), (9, false)],
  [(2, true), (5, true), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (5, true), (6, true), (7, true), (8, true), (9, false)],
  [(2, true), (3, true), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, true), (3, true), (5, true), (7, true), (8, true), (9, false)],
  [(1, true), (2, true), (5, true), (7, true), (8, true), (9, false)],
  [(0, true), (2, true), (5, true), (7, true), (8, true), (9, false)],
  [(0, true), (2, true), (3, true), (7, true), (8, true), (9, false)],
  [(1, true), (2, true), (5, true), (6, true), (8, true), (9, false)],
  [(0, true), (1, true), (5, true), (6, true), (8, true), (9, false)],
  [(1, true), (2, true), (3, true), (6, true), (8, true), (9, false)],
  [(0, true), (1, true), (3, true), (6, true), (8, true), (9, false)],
  [(0, true), (2, true), (6, true), (8, true), (9, false)],
  [(0, true), (1, true), (2, true), (5, true), (8, true), (9, false)],
  [(0, true), (1, true), (2, true), (3, true), (8, true), (9, false)],
  [(1, true), (2, true), (3, true), (5, true), (6, true), (7, true), (9, false)],
  [(0, true), (2, true), (5, true), (6, true), (7, true), (9, false)],
  [(0, true), (2, true), (3, true), (6, true), (7, true), (9, false)],
  [(0, true), (1, true), (3, true), (6, true), (7, true), (9, false)],
  [(0, true), (1, true), (2, true), (5, true), (6, true), (9, false)],
  [(0, true), (1, true), (2, true), (3, true), (6, true), (9, false)],
  [(0, true), (1, true), (2, true), (3, true), (5, true), (9, false)],
  [(1, false), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, false), (2, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, false), (2, true), (6, true), (7, true), (9, false)],
  [(0, true), (3, false), (5, true), (6, true), (8, true), (9, false)],
  [(2, true), (3, false), (5, true), (8, true), (9, false)],
  [(0, true), (2, true), (3, false), (5, true), (6, true), (9, false)],
  [(1, false), (3, false), (9, false)],
  [(4, false), (9, false)],
  [(2, true), (3, true), (5, false), (6, true), (8, true), (9, false)],
  [(0, true), (2, true), (3, true), (5, false), (8, true), (9, false)],
  [(0, true), (3, true), (5, false), (6, true), (9, false)],
  [(1, false), (5, false), (9, false)],
  [(0, false), (2, false), (3, false), (5, false), (9, false)],
  [(0, false), (2, false), (5, false), (6, false), (9, false)],
  [(2, false), (3, false), (5, false), (6, false), (9, false)],
  [(1, true), (2, true), (6, true), (7, false), (8, true), (9, false)],
  [(0, true), (1, true), (6, true), (7, false), (8, true), (9, false)],
  [(0, true), (1, true), (2, true), (7, false), (9, false)],
  [(3, false), (7, false), (9, false)],
  [(5, false), (7, false), (9, false)],
  [(0, false), (1, false), (6, false), (7, false), (9, false)],
  [(0, false), (2, false), (6, false), (7, false), (9, false)],
  [(1, false), (2, false), (6, false), (7, false), (9, false)],
  [(0, false), (2, false), (3, false), (8, false), (9, false)],
  [(0, false), (3, false), (5, false), (8, false), (9, false)],
  [(0, false), (1, false), (6, false), (8, false), (9, false)],
  [(0, false), (2, false), (6, false), (8, false), (9, false)],
  [(1, false), (2, false), (6, false), (8, false), (9, false)],
  [(2, false), (3, false), (6, false), (8, false), (9, false)],
  [(0, false), (5, false), (6, false), (8, false), (9, false)],
  [(3, false), (5, false), (6, false), (8, false), (9, false)],
  [(0, false), (1, false), (7, false), (8, false), (9, false)],
  [(0, false), (2, false), (7, false), (8, false), (9, false)],
  [(1, false), (2, false), (7, false), (8, false), (9, false)]
]

/-- 10-variable prime-implicate clauses for the 87 states (95 minus orbit 3). -/
def pi87 : List (List (Fin 10 × Bool)) :=
[
  [(0, false), (1, false), (2, false)],
  [(0, false), (1, false), (3, false)],
  [(0, false), (2, false), (3, false), (5, true), (8, true)],
  [(1, false), (2, false), (3, false)],
  [(0, false), (1, false), (4, false)],
  [(0, false), (2, false), (4, false)],
  [(1, false), (2, false), (4, false)],
  [(0, false), (3, false), (4, false)],
  [(1, false), (3, false), (4, false)],
  [(2, false), (3, false), (4, false)],
  [(0, false), (1, false), (5, false)],
  [(0, false), (2, false), (3, true), (5, false), (6, true)],
  [(1, false), (2, false), (5, false)],
  [(0, false), (2, true), (3, false), (5, false), (8, true), (9, true)],
  [(1, false), (3, false), (5, false)],
  [(0, true), (2, false), (3, false), (5, false), (6, true), (9, true)],
  [(0, false), (4, false), (5, false)],
  [(1, false), (4, false), (5, false)],
  [(2, false), (4, false), (5, false)],
  [(3, false), (4, false), (5, false)],
  [(0, false), (1, false), (6, false), (7, true), (8, true)],
  [(0, false), (2, false), (5, true), (6, false), (7, true), (8, true), (9, true)],
  [(1, false), (2, false), (6, false), (7, true), (8, true), (9, true)],
  [(0, false), (3, false), (6, false)],
  [(1, false), (3, false), (6, false)],
  [(2, false), (3, false), (5, true), (6, false), (8, true), (9, true)],
  [(0, false), (4, false), (6, false)],
  [(1, false), (4, false), (6, false)],
  [(2, false), (4, false), (6, false)],
  [(3, false), (4, false), (6, false)],
  [(0, false), (2, true), (5, false), (6, false), (8, true), (9, true)],
  [(1, false), (5, false), (6, false)],
  [(0, true), (2, false), (3, true), (5, false), (6, false), (9, true)],
  [(2, true), (3, false), (5, false), (6, false), (8, true), (9, true)],
  [(4, false), (5, false), (6, false)],
  [(0, false), (1, false), (6, true), (7, false), (8, true), (9, true)],
  [(0, false), (2, false), (6, true), (7, false), (8, true), (9, true)],
  [(1, false), (2, false), (6, true), (7, false), (8, true), (9, true)],
  [(0, false), (3, false), (7, false)],
  [(1, false), (3, false), (7, false)],
  [(2, false), (3, false), (7, false)],
  [(0, false), (4, false), (7, false)],
  [(1, false), (4, false), (7, false)],
  [(2, false), (4, false), (7, false)],
  [(3, false), (4, false), (7, false)],
  [(0, false), (5, false), (7, false)],
  [(1, false), (5, false), (7, false)],
  [(2, false), (5, false), (7, false)],
  [(3, false), (5, false), (7, false)],
  [(4, false), (5, false), (7, false)],
  [(0, false), (1, true), (2, true), (6, false), (7, false)],
  [(0, true), (1, false), (2, true), (6, false), (7, false), (9, true)],
  [(0, true), (1, true), (2, false), (6, false), (7, false), (9, true)],
  [(3, false), (6, false), (7, false)],
  [(4, false), (6, false), (7, false)],
  [(5, false), (6, false), (7, false)],
  [(0, false), (1, false), (6, true), (7, true), (8, false), (9, true)],
  [(0, false), (2, false), (3, true), (6, true), (7, true), (8, false), (9, true)],
  [(1, false), (2, false), (6, true), (7, true), (8, false)],
  [(0, false), (2, true), (3, false), (5, true), (8, false), (9, true)],
  [(1, false), (3, false), (8, false)],
  [(0, true), (2, false), (3, false), (6, true), (8, false), (9, true)],
  [(0, false), (4, false), (8, false)],
  [(1, false), (4, false), (8, false)],
  [(2, false), (4, false), (8, false)],
  [(3, false), (4, false), (8, false)],
  [(0, false), (3, true), (5, false), (6, true), (8, false), (9, true)],
  [(1, false), (5, false), (8, false)],
  [(2, false), (5, false), (8, false)],
  [(0, true), (3, false), (5, false), (6, true), (8, false), (9, true)],
  [(4, false), (5, false), (8, false)],
  [(0, false), (1, true), (2, true), (5, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, true), (2, false), (3, true), (6, false), (8, false), (9, true)],
  [(2, true), (3, false), (5, true), (6, false), (8, false)],
  [(4, false), (6, false), (8, false)],
  [(0, true), (3, true), (5, false), (6, false), (8, false)],
  [(0, false), (1, true), (2, true), (7, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (7, false), (8, false), (9, true)],
  [(0, true), (1, true), (2, false), (7, false), (8, false)],
  [(3, false), (7, false), (8, false)],
  [(4, false), (7, false), (8, false)],
  [(5, false), (7, false), (8, false)],
  [(6, false), (7, false), (8, false)],
  [(5, true), (6, true), (7, true), (8, true), (9, false)],
  [(3, true), (6, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, true), (3, true), (5, true), (7, true), (8, true), (9, false)],
  [(2, true), (5, true), (7, true), (8, true), (9, false)],
  [(0, true), (2, true), (3, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, true), (5, true), (6, true), (8, true), (9, false)],
  [(1, true), (2, true), (3, true), (6, true), (8, true), (9, false)],
  [(0, true), (2, true), (6, true), (8, true), (9, false)],
  [(1, true), (2, true), (5, true), (8, true), (9, false)],
  [(1, true), (2, true), (3, true), (5, true), (6, true), (7, true), (9, false)],
  [(0, true), (2, true), (5, true), (6, true), (7, true), (9, false)],
  [(0, true), (3, true), (6, true), (7, true), (9, false)],
  [(0, true), (1, true), (3, true), (6, true), (9, false)],
  [(0, true), (1, true), (2, true), (5, true), (9, false)],
  [(0, true), (1, true), (2, true), (3, true), (9, false)],
  [(1, false), (6, true), (7, true), (8, true), (9, false)],
  [(1, false), (2, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, false), (6, true), (7, true), (9, false)],
  [(0, false), (1, false), (7, true), (8, true), (9, false)],
  [(0, false), (2, false), (6, true), (7, true), (8, true), (9, false)],
  [(1, false), (2, false), (6, true), (7, true), (9, false)],
  [(3, false), (5, true), (6, true), (8, true), (9, false)],
  [(2, true), (3, false), (5, true), (8, true), (9, false)],
  [(0, true), (2, true), (3, false), (5, true), (9, false)],
  [(0, false), (3, false), (5, true), (8, true), (9, false)],
  [(1, false), (3, false), (9, false)],
  [(0, false), (2, false), (3, false), (9, false)],
  [(4, false), (9, false)],
  [(3, true), (5, false), (6, true), (8, true), (9, false)],
  [(0, true), (3, true), (5, false), (6, true), (9, false)],
  [(0, true), (2, true), (3, true), (5, false), (9, false)],
  [(1, false), (5, false), (9, false)],
  [(2, false), (3, true), (5, false), (6, true), (9, false)],
  [(0, false), (2, false), (5, false), (9, false)],
  [(0, false), (2, true), (5, true), (6, false), (8, true), (9, false)],
  [(0, false), (1, false), (6, false), (9, false)],
  [(2, true), (3, false), (5, true), (6, false), (9, false)],
  [(2, false), (3, false), (5, false), (6, false), (9, false)],
  [(1, true), (2, true), (7, false), (8, true), (9, false)],
  [(0, true), (1, true), (6, true), (7, false), (9, false)],
  [(0, true), (1, true), (2, true), (7, false), (9, false)],
  [(3, false), (7, false), (9, false)],
  [(5, false), (7, false), (9, false)],
  [(1, true), (2, true), (6, false), (7, false), (9, false)],
  [(0, false), (6, false), (7, false), (9, false)],
  [(1, false), (2, false), (6, false), (7, false), (9, false)],
  [(0, true), (2, false), (3, true), (6, true), (8, false), (9, false)],
  [(1, false), (2, false), (8, false), (9, false)],
  [(0, true), (3, true), (5, false), (8, false), (9, false)],
  [(0, false), (3, false), (5, false), (8, false), (9, false)],
  [(0, true), (1, true), (2, true), (6, false), (8, false), (9, false)],
  [(0, false), (2, false), (6, false), (8, false), (9, false)],
  [(3, false), (6, false), (8, false), (9, false)],
  [(5, false), (6, false), (8, false), (9, false)],
  [(0, true), (1, true), (7, false), (8, false), (9, false)],
  [(0, false), (1, false), (7, false), (8, false), (9, false)],
  [(2, false), (7, false), (8, false), (9, false)]
]

/-- 10-variable prime-implicate clauses for the 79 states (87 minus orbit 4). -/
def pi79 : List (List (Fin 10 × Bool)) :=
[
  [(0, false), (1, false), (2, false)],
  [(0, false), (1, false), (3, false)],
  [(0, false), (2, false), (3, false), (5, true), (8, true)],
  [(1, false), (2, false), (3, false)],
  [(0, false), (1, false), (4, false)],
  [(0, false), (2, false), (4, false)],
  [(1, false), (2, false), (4, false)],
  [(0, false), (3, false), (4, false)],
  [(1, false), (3, false), (4, false)],
  [(2, false), (3, false), (4, false)],
  [(0, false), (1, false), (5, false)],
  [(0, false), (2, false), (3, true), (5, false), (6, true)],
  [(1, false), (2, false), (5, false)],
  [(0, false), (2, true), (3, false), (5, false), (8, true)],
  [(1, false), (3, false), (5, false)],
  [(0, true), (2, false), (3, false), (5, false), (6, true)],
  [(0, false), (4, false), (5, false)],
  [(1, false), (4, false), (5, false)],
  [(2, false), (4, false), (5, false)],
  [(3, false), (4, false), (5, false)],
  [(0, false), (1, false), (6, false), (7, true), (8, true)],
  [(0, false), (2, false), (5, true), (6, false), (7, true), (8, true), (9, true)],
  [(1, false), (2, false), (6, false), (7, true), (8, true), (9, true)],
  [(0, false), (3, false), (6, false)],
  [(1, false), (3, false), (6, false)],
  [(2, false), (3, false), (5, true), (6, false), (8, true), (9, true)],
  [(0, false), (4, false), (6, false)],
  [(1, false), (4, false), (6, false)],
  [(2, false), (4, false), (6, false)],
  [(3, false), (4, false), (6, false)],
  [(0, false), (2, true), (5, false), (6, false), (8, true), (9, true)],
  [(1, false), (5, false), (6, false)],
  [(0, true), (2, false), (3, true), (5, false), (6, false), (9, true)],
  [(2, true), (3, false), (5, false), (6, false), (8, true)],
  [(4, false), (5, false), (6, false)],
  [(0, false), (1, false), (6, true), (7, false), (8, true)],
  [(0, false), (2, false), (6, true), (7, false), (8, true), (9, true)],
  [(1, false), (2, false), (6, true), (7, false), (8, true)],
  [(0, false), (3, false), (7, false)],
  [(1, false), (3, false), (7, false)],
  [(2, false), (3, false), (7, false)],
  [(0, false), (4, false), (7, false)],
  [(1, false), (4, false), (7, false)],
  [(2, false), (4, false), (7, false)],
  [(3, false), (4, false), (7, false)],
  [(0, false), (5, false), (7, false)],
  [(1, false), (5, false), (7, false)],
  [(2, false), (5, false), (7, false)],
  [(3, false), (5, false), (7, false)],
  [(4, false), (5, false), (7, false)],
  [(0, false), (1, true), (2, true), (6, false), (7, false)],
  [(0, true), (1, false), (2, true), (6, false), (7, false)],
  [(0, true), (1, true), (2, false), (6, false), (7, false), (9, true)],
  [(3, false), (6, false), (7, false)],
  [(4, false), (6, false), (7, false)],
  [(5, false), (6, false), (7, false)],
  [(0, false), (1, false), (6, true), (7, true), (8, false), (9, true)],
  [(0, false), (2, false), (3, true), (6, true), (7, true), (8, false), (9, true)],
  [(1, false), (2, false), (6, true), (7, true), (8, false)],
  [(0, false), (2, true), (3, false), (5, true), (8, false), (9, true)],
  [(1, false), (3, false), (8, false)],
  [(0, true), (2, false), (3, false), (6, true), (8, false), (9, true)],
  [(0, false), (4, false), (8, false)],
  [(1, false), (4, false), (8, false)],
  [(2, false), (4, false), (8, false)],
  [(3, false), (4, false), (8, false)],
  [(0, false), (3, true), (5, false), (6, true), (8, false), (9, true)],
  [(1, false), (5, false), (8, false)],
  [(2, false), (5, false), (8, false)],
  [(0, true), (3, false), (5, false), (6, true), (8, false)],
  [(4, false), (5, false), (8, false)],
  [(0, false), (1, true), (2, true), (5, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (6, false), (8, false), (9, true)],
  [(0, true), (1, true), (2, false), (3, true), (6, false), (8, false), (9, true)],
  [(2, true), (3, false), (5, true), (6, false), (8, false)],
  [(4, false), (6, false), (8, false)],
  [(0, true), (3, true), (5, false), (6, false), (8, false)],
  [(0, false), (1, true), (2, true), (7, false), (8, false), (9, true)],
  [(0, true), (1, false), (2, true), (7, false), (8, false)],
  [(0, true), (1, true), (2, false), (7, false), (8, false)],
  [(3, false), (7, false), (8, false)],
  [(4, false), (7, false), (8, false)],
  [(5, false), (7, false), (8, false)],
  [(6, false), (7, false), (8, false)],
  [(6, true), (7, true), (8, true), (9, false)],
  [(0, true), (1, true), (3, true), (5, true), (7, true), (8, true), (9, false)],
  [(2, true), (6, true), (8, true), (9, false)],
  [(0, true), (6, true), (8, true), (9, false)],
  [(2, true), (5, true), (8, true), (9, false)],
  [(0, true), (2, true), (8, true), (9, false)],
  [(1, true), (2, true), (3, true), (5, true), (6, true), (7, true), (9, false)],
  [(0, true), (3, true), (6, true), (9, false)],
  [(0, true), (2, true), (6, true), (9, false)],
  [(0, true), (1, true), (2, true), (9, false)],
  [(1, false), (6, true), (8, true), (9, false)],
  [(1, false), (2, true), (8, true), (9, false)],
  [(0, true), (1, false), (6, true), (9, false)],
  [(0, false), (1, false), (8, true), (9, false)],
  [(1, false), (2, false), (6, true), (9, false)],
  [(3, false), (6, true), (8, true), (9, false)],
  [(2, true), (3, false), (8, true), (9, false)],
  [(0, true), (2, true), (3, false), (9, false)],
  [(0, false), (3, false), (8, true), (9, false)],
  [(1, false), (3, false), (9, false)],
  [(0, false), (2, false), (3, false), (9, false)],
  [(4, false), (9, false)],
  [(5, false), (6, true), (8, true), (9, false)],
  [(0, true), (5, false), (6, true), (9, false)],
  [(0, true), (2, true), (5, false), (9, false)],
  [(1, false), (5, false), (9, false)],
  [(2, false), (5, false), (6, true), (9, false)],
  [(0, false), (2, false), (5, false), (9, false)],
  [(3, false), (5, false), (9, false)],
  [(0, false), (1, false), (6, false), (9, false)],
  [(2, true), (3, false), (6, false), (9, false)],
  [(2, true), (7, false), (8, true), (9, false)],
  [(0, true), (6, true), (7, false), (9, false)],
  [(0, true), (2, true), (7, false), (9, false)],
  [(1, false), (7, false), (9, false)],
  [(3, false), (7, false), (9, false)],
  [(5, false), (7, false), (9, false)],
  [(2, true), (6, false), (7, false), (9, false)],
  [(0, false), (6, false), (7, false), (9, false)],
  [(1, false), (2, false), (8, false), (9, false)],
  [(0, true), (5, false), (8, false), (9, false)],
  [(0, false), (2, false), (6, false), (8, false), (9, false)],
  [(3, false), (6, false), (8, false), (9, false)],
  [(5, false), (6, false), (8, false), (9, false)],
  [(0, true), (7, false), (8, false), (9, false)],
  [(2, false), (7, false), (8, false), (9, false)]
]

/-- Semantic predicate for a valid 99-state 3×3 neighborhood (b0..b8) and next center bn. -/
def valid99Bool (b0 b1 b2 b3 b4 b5 b6 b7 b8 bn : Bool) : Bool :=
  let noHeavy :=
    ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) < 3) &&
    ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) < 3) &&
    ((if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) < 3) &&
    ((if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) < 3)
  let noLine :=
    !(b0 && b1 && b2) && !(b3 && b4 && b5) && !(b6 && b7 && b8) &&
    !(b0 && b3 && b6) && !(b1 && b4 && b7) && !(b2 && b5 && b8)
  let noKD :=
    !(b0 && b3 && b7) && !(b0 && b1 && b5) && !(b2 && b5 && b7) && !(b2 && b1 && b3) &&
    !(b6 && b3 && b1) && !(b6 && b7 && b5) && !(b8 && b5 && b1) && !(b8 && b7 && b3)
  let noOT :=
    !(b3 && b1 && b7) && !(b5 && b1 && b7) && !(b1 && b3 && b5) && !(b7 && b3 && b5)
  let noX5 := !(b4 && b0 && b2 && b6 && b8)
  let k := count8 b0 b1 b2 b3 b5 b6 b7 b8
  let phOk := (!b4 || !bn) && (bn == (k == 3 || (b4 && k == 2)))
  noHeavy && noLine && noKD && noOT && noX5 && phOk

/-- Check whether the 8 neighbors (b0,b1,b2,b3,b5,b6,b7,b8) with center b4=false match any D4 image of orb8. -/
def isOrb8Bool (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  !b4 && (
    (b0 && !b1 && !b2 && !b3 && b5 && !b6 && b7 && !b8) ||
    (!b0 && !b1 && b2 && b3 && !b5 && !b6 && b7 && !b8) ||
    (!b0 && b1 && !b2 && !b3 && b5 && b6 && !b7 && !b8) ||
    (!b0 && b1 && !b2 && b3 && !b5 && !b6 && !b7 && b8))

/-- Check whether the 8 neighbors with center b4=false match any D4 image of orb3. -/
def isOrb3Bool (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  !b4 && (
    (b0 && !b1 && b2 && b3 && !b5 && !b6 && !b7 && !b8) ||
    (b0 && !b1 && b2 && !b3 && b5 && !b6 && !b7 && !b8) ||
    (!b0 && !b1 && !b2 && b3 && !b5 && b6 && !b7 && b8) ||
    (!b0 && !b1 && !b2 && !b3 && b5 && b6 && !b7 && b8) ||
    (b0 && b1 && !b2 && !b3 && !b5 && b6 && !b7 && !b8) ||
    (b0 && !b1 && !b2 && !b3 && !b5 && b6 && b7 && !b8) ||
    (!b0 && b1 && b2 && !b3 && !b5 && !b6 && !b7 && b8) ||
    (!b0 && !b1 && b2 && !b3 && !b5 && !b6 && b7 && b8))

/-- Check whether the 8 neighbors with center b4=false match any D4 image of orb4. -/
def isOrb4Bool (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  !b4 && (
    (b0 && !b1 && !b2 && b3 && b5 && !b6 && !b7 && !b8) ||
    (!b0 && !b1 && b2 && b3 && b5 && !b6 && !b7 && !b8) ||
    (!b0 && !b1 && !b2 && b3 && b5 && b6 && !b7 && !b8) ||
    (!b0 && !b1 && !b2 && b3 && b5 && !b6 && !b7 && b8) ||
    (b0 && b1 && !b2 && !b3 && !b5 && !b6 && b7 && !b8) ||
    (!b0 && b1 && b2 && !b3 && !b5 && !b6 && b7 && !b8) ||
    (!b0 && b1 && !b2 && !b3 && !b5 && b6 && b7 && !b8) ||
    (!b0 && b1 && !b2 && !b3 && !b5 && !b6 && b7 && b8))

/-- Evaluate a list of 10-var prime-implicate clauses on 10 booleans. -/
def evalPI (pi : List (List (Fin 10 × Bool))) (f : Fin 10 → Bool) : Bool :=
  pi.all fun cl => cl.any fun (i, pol) => f i == pol

def mkF10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 bn : Bool) : Fin 10 → Bool
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 | ⟨8, _⟩ => b8 | ⟨9, _⟩ => bn

theorem pi99_sound (b0 b1 b2 b3 b4 b5 b6 b7 b8 bn : Bool)
    (h : valid99Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 bn = true) :
    evalPI pi99 (mkF10 b0 b1 b2 b3 b4 b5 b6 b7 b8 bn) = true := by
  revert h; revert b0 b1 b2 b3 b4 b5 b6 b7 b8 bn; native_decide

theorem pi95_sound (b0 b1 b2 b3 b4 b5 b6 b7 b8 bn : Bool)
    (h1 : valid99Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 bn = true)
    (h2 : isOrb8Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = false) :
    evalPI pi95 (mkF10 b0 b1 b2 b3 b4 b5 b6 b7 b8 bn) = true := by
  revert h1 h2; revert b0 b1 b2 b3 b4 b5 b6 b7 b8 bn; native_decide

theorem pi87_sound (b0 b1 b2 b3 b4 b5 b6 b7 b8 bn : Bool)
    (h1 : valid99Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 bn = true)
    (h2 : isOrb8Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = false)
    (h3 : isOrb3Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = false) :
    evalPI pi87 (mkF10 b0 b1 b2 b3 b4 b5 b6 b7 b8 bn) = true := by
  revert h1 h2 h3; revert b0 b1 b2 b3 b4 b5 b6 b7 b8 bn; native_decide

theorem pi79_sound (b0 b1 b2 b3 b4 b5 b6 b7 b8 bn : Bool)
    (h1 : valid99Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 bn = true)
    (h2 : isOrb8Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = false)
    (h3 : isOrb3Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = false)
    (h4 : isOrb4Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = false) :
    evalPI pi79 (mkF10 b0 b1 b2 b3 b4 b5 b6 b7 b8 bn) = true := by
  revert h1 h2 h3 h4; revert b0 b1 b2 b3 b4 b5 b6 b7 b8 bn; native_decide

/-- Instantiate a 10-var prime-implicate list at cell (x, y, t) on period p, radius R. -/
def instPI (p R : Nat) (x y : Int) (t : Nat) (pi : List (List (Fin 10 × Bool))) : List (List (Nat × Bool)) :=
  let v10 : Fin 10 → Nat := fun i =>
    match i with
    | ⟨0, _⟩ => vid p R (x - 1) (y - 1) t
    | ⟨1, _⟩ => vid p R x       (y - 1) t
    | ⟨2, _⟩ => vid p R (x + 1) (y - 1) t
    | ⟨3, _⟩ => vid p R (x - 1) y       t
    | ⟨4, _⟩ => vid p R x       y       t
    | ⟨5, _⟩ => vid p R (x + 1) y       t
    | ⟨6, _⟩ => vid p R (x - 1) (y + 1) t
    | ⟨7, _⟩ => vid p R x       (y + 1) t
    | ⟨8, _⟩ => vid p R (x + 1) (y + 1) t
    | ⟨9, _⟩ => vid p R x       y       ((t + 1) % p)
  pi.map fun cl => cl.map fun (i, pol) => (v10 i, pol)

/-- Add prime-implicate clauses for all interior cells [-R+1, R-1]^2 and t in 0..p-1. -/
def addInteriorPI (p R : Nat) (pi : List (List (Fin 10 × Bool))) (cnf : CNF Nat) : CNF Nat :=
  let coords := intRange (-(R : Int) + 1) (2 * R - 1)
  (List.range p).foldl (init := cnf) fun acc t =>
    coords.foldl (init := acc) fun acc y =>
      coords.foldl (init := acc) fun acc x =>
        addClauses acc (instPI p R x y t pi)

/-- CNF for Stage 0: p=7 heavy 2×2 at (0,0),(1,0),(0,1) at t=0, radius 5. -/
def p7HeavyCNF : CNF Nat :=
  addInteriorTransitions 7 5
    (addClauses CNF.empty [[(vid 7 5 0 0 0, true)], [(vid 7 5 1 0 0, true)], [(vid 7 5 0 1 0, true)]])

/-- CNF for Stage 1: p=7 positive motif pts at t=0 with no heavy 2×2 squares, radius 3. -/
def p7MotifCNF (pts : List (Int × Int)) : CNF Nat :=
  addNoHeavyAndTransitions 7 3
    (addClauses CNF.empty (pts.map fun (x, y) => [(vid 7 3 x y 0, true)]))

/-- CNF for Stages 2–5: p=7 orbit + optional history of (0,0) at t=2..5 + prime-implicate table. -/
def p7OrbitPICNF (R : Nat) (orb : List (Int × Int)) (hist : Option (List Bool))
    (pi : List (List (Fin 10 × Bool))) : CNF Nat :=
  let unit0 : List (List (Nat × Bool)) := [[(vid 7 R 0 0 0, true)]]
  let unitNbrs : List (List (Nat × Bool)) :=
    nbrOffsets.map fun (dx, dy) => [(vid 7 R dx dy 6, orb.contains (dx, dy))]
  let unitHist : List (List (Nat × Bool)) :=
    match hist with
    | none => []
    | some hs => (List.range hs.length).zip hs |>.map fun (k, val) => [(vid 7 R 0 0 (2 + k), val)]
  addInteriorPI 7 R pi (addClauses CNF.empty (unit0 ++ unitNbrs ++ unitHist))

theorem eval_instPI_eq (p R : Nat) (S : Config) (x y : Int) (t : Nat)
    (hx : -(R : Int) + 1 ≤ x ∧ x ≤ (R : Int) - 1)
    (hy : -(R : Int) + 1 ≤ y ∧ y ≤ (R : Int) - 1)
    (pi : List (List (Fin 10 × Bool))) :
    (instPI p R x y t pi).all (evalLits (cfgAssign p R S)) =
      evalPI pi (mkF10
        (steps (t % p) S (x - 1) (y - 1)) (steps (t % p) S x (y - 1)) (steps (t % p) S (x + 1) (y - 1))
        (steps (t % p) S (x - 1) y)       (steps (t % p) S x y)       (steps (t % p) S (x + 1) y)
        (steps (t % p) S (x - 1) (y + 1)) (steps (t % p) S x (y + 1)) (steps (t % p) S (x + 1) (y + 1))
        (steps ((t + 1) % p) S x y)) := by
  unfold instPI evalPI
  rw [List.all_map]
  apply List.all_congr rfl
  intro cl
  simp only [Function.comp, evalLits, List.any_map]
  apply List.any_congr rfl
  intro ⟨i, pol⟩
  simp only [Function.comp]
  match i with
  | ⟨0, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S (x - 1) (y - 1) t (by omega) (by omega)]
  | ⟨1, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S x (y - 1) t (by omega) (by omega)]
  | ⟨2, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S (x + 1) (y - 1) t (by omega) (by omega)]
  | ⟨3, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S (x - 1) y t (by omega) (by omega)]
  | ⟨4, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S x y t (by omega) (by omega)]
  | ⟨5, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S (x + 1) y t (by omega) (by omega)]
  | ⟨6, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S (x - 1) (y + 1) t (by omega) (by omega)]
  | ⟨7, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S x (y + 1) t (by omega) (by omega)]
  | ⟨8, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S (x + 1) (y + 1) t (by omega) (by omega)]
  | ⟨9, _⟩ => simp only [mkF10]; rw [cfgAssign_vid p R S x y ((t + 1) % p) (by omega) (by omega), Nat.mod_mod]

theorem addInteriorPI_sat (p R : Nat) (S : Config) (pi : List (List (Fin 10 × Bool)))
    (hpi : ∀ t x y,
      evalPI pi (mkF10
        (steps (t % p) S (x - 1) (y - 1)) (steps (t % p) S x (y - 1)) (steps (t % p) S (x + 1) (y - 1))
        (steps (t % p) S (x - 1) y)       (steps (t % p) S x y)       (steps (t % p) S (x + 1) y)
        (steps (t % p) S (x - 1) (y + 1)) (steps (t % p) S x (y + 1)) (steps (t % p) S (x + 1) (y + 1))
        (steps ((t + 1) % p) S x y)) = true)
    (cnf : CNF Nat) (hcnf : cnf.eval (cfgAssign p R S) = true) :
    (addInteriorPI p R pi cnf).eval (cfgAssign p R S) = true := by
  unfold addInteriorPI
  apply foldl_eval_true _ _ _ _ hcnf
  intro acc t _ hacc
  apply foldl_eval_true _ _ _ _ hacc
  intro acc y hy hacc
  apply foldl_eval_true _ _ _ _ hacc
  intro acc x hx hacc
  rw [eval_addClauses, hacc, Bool.true_and]
  have hyb : -(R : Int) + 1 ≤ y ∧ y ≤ (R : Int) - 1 := by
    unfold intRange at hy
    rcases List.mem_map.1 hy with ⟨i, hi, rfl⟩
    have := List.mem_range.1 hi; omega
  have hxb : -(R : Int) + 1 ≤ x ∧ x ≤ (R : Int) - 1 := by
    unfold intRange at hx
    rcases List.mem_map.1 hx with ⟨i, hi, rfl⟩
    have := List.mem_range.1 hi; omega
  rw [eval_instPI_eq p R S x y t hxb hyb pi]
  exact hpi t x y

end PhoenixOdd
