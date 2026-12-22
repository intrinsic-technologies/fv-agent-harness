import X86Proofs.Lift.Literal

namespace JobChannel.Startup

theorem sectionBytes (read : Nat → UInt8) {n : Nat} {bs : List UInt8}
    (eq : (List.range bs.length).map (fun i => read (0x1000 + (n+i))) = bs)
    (i : Fin bs.length) : read (0x1000 + (n+i.val)) = bs[i.val] := by
  have e := congrArg (fun xs => xs[i.val]?) eq
  simp only [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
    List.getElem?_eq_getElem i.isLt] at e
  exact Option.some.inj e

end JobChannel.Startup
