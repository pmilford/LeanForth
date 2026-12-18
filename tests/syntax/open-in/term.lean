-- The term `open Int in e`: e is parsed with Int's scoped syntax active.
def x : Int := open Int in -[3+1]
