module
public section
/-- A number above 2^64: its literal is a big number (GMP's layout in the module file). -/
def big : Nat := 1267650600228229401496703205376
def text : String := "région"
theorem big_pos : 0 < big := Nat.zero_lt_succ _
end
private def secret : Nat := big + 1
