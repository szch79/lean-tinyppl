import TinyPPL

open TinyPPL

/-! ## Simple tests -/

def test1 : Ex := [ppl| flip 0.3]

#eval test1.queryBDD.toString
#eval test1.infer.run'

def test2 : Ex :=
  [ppl|
    let x = flip 0.5 in
      let y = flip 0.7 in
        if x then y else false]

#eval test2.queryBDD.toString
#eval test2.infer.run'

def tower : Ex :=
  [ppl|
    let x1 = flip 0.5 in
      let x2 = if x1 then flip 0.6 else flip 0.7 in
        if x2 then flip 0.8 else flip 0.9]

#eval tower.queryBDD.toString
#eval tower.infer.run'

/-! ## Observe -/

def observeTest : Ex :=
  [ppl|
    let x = flip 0.5 in
      let y = flip 0.7 in
        observe x in y]

#eval observeTest.queryBDD.toString
#eval observeTest.infer.run'

def observeTower : Ex :=
  [ppl|
    let x1 = flip 0.5 in
      let x2 = if x1 then flip 0.6 else flip 0.7 in
        observe x1 in x2]

#eval observeTower.queryBDD.toString
#eval observeTower.infer.run'

--- For executable.

def runTest (t : Ex) (name : String) : IO Unit := do
  IO.println s!"----- {name} -----\n{t}"
  IO.println <| "".pushn '-' (name.length + 12)
  IO.println s!"Bompiled BDD: {t.queryBDD}"
  IO.println s!"Inference result: {t.infer.run'}"
  IO.println <| "".pushn '-' (name.length + 12)
  IO.println ""

def main : IO Unit := do
  for (t, n) in #[(test1, "P(flip 0.3)"),
                  (test2, "P(x ∧ y)"),
                  (tower, "Tower"),
                  (observeTest, "P(y | x)"),
                  (observeTower, "Tower Conditional")] do
    runTest t n
