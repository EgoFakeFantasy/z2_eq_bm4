namespace Item1OpenCommandSyntax

inductive Cmd where
  | absurd (x : Nat)
  | jump1 (f x : Nat)
  | jump2 (f x k : Nat)
  | save1 (body next : Cmd)
  | save2 (body next : Cmd)

/-- Upper bound on the allocations before a transfer, including every possible
stored body as another entry point. It is computed entirely from the open code. -/
def Cmd.bound : Cmd → Nat
  | .absurd .. | .jump1 .. | .jump2 .. => 0
  | .save1 body next | .save2 body next => max body.bound next.bound + 1

end Item1OpenCommandSyntax
