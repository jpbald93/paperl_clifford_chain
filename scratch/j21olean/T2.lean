import J21Base
open Clifford.MorleyKernel
example (k : ℕ) : (Fin (2 * (k + 1) + 2)) = Fin (2 * k + 4) := rfl
example (k : ℕ) : (Fin (2 * (k + 1) + 3)) = Fin (2 * k + 5) := rfl
example (k : ℕ) : (Fin (2 * (k + 2) + 2)) = Fin (2 * k + 5 + 1) := rfl
