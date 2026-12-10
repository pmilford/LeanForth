-- Pinned Lean's wrong twins of tests/front/tactics/universes/w-*.lf (statement slice A):
-- each must fail with the first line LeanForth's file prints (tactic_check.py --lean).
-- No universe name is bound automatically, as in LeanForth.
set_option autoImplicit false

theorem w_level_term.{u} (x : u + 1) (p : Prop) (h : p) : p := h
theorem w_universe_term.{u} (x : u) (p : Prop) (h : p) : p := h
theorem w_max_term.{u, v} (x : max u v) (p : Prop) (h : p) : p := h
theorem w_imax_term.{u, v} (x : imax u v) (p : Prop) (h : p) : p := h
theorem w_offset.{u} (x : Type (u + 33)) (p : Prop) (h : p) : p := h
theorem w_imax_holes (x : imax _ 1) (p : Prop) (h : p) : p := h
theorem w_max_nested.{u} (x : max (max _ 1) u) (p : Prop) (h : p) : p := h
theorem w_list_prod (p : List (Prod Nat Nat)) (q : List (Prod Nat Nat)) (h : p = q) : q = p := by
  exact h
