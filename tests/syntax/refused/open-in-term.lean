-- The term `open Int in e`: e is parsed with Int's scoped syntax active, so
-- LeanForth stops (exit 2) at the command.
def x : Int := open Int in -[3+1]
