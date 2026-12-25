import FTQCLean.FT.Tower.AGP.MalignantPairs
open AGP CSSTower

def toW (n : ℕ) : W7 := fun i => n.testBit i.val
def ofW (w : W7) : ℕ := (List.finRange 7).foldl (fun s i => s + if w i then 2 ^ i.val else 0) 0
def bN (b : Bool) : ℕ := if b then 1 else 0
def faultOf (p : Bool) (f : PF) : Fault := if p then (0, f) else (f, 0)

#eval IO.println (toString ((List.range 128).map fun n => (cl (toW n), bN (dec (toW n)))))
#eval IO.println (toString (listUE.map fun u => [false, true].map fun p => listPF.map fun f =>
  let F : UE → Fault := Pi.single u (faultOf p f)
  (ofW (einn p F), ofW (eres p F), ofW (ev p F))))
#eval IO.println (toString (encL.map fun e => [false, true].map fun p => listPF.map fun f =>
  ofW (aw false p (Pi.single (.inl (false, e)) (faultOf p f)) 0)))
#eval IO.println (toString (listPF.map fun f => (bN f.1.1, bN f.1.2, bN f.2)))
