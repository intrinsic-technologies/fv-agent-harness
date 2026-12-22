import Kernel.Proofs.NicBarSites

namespace Kernel.Proofs.Direct.NicBar
open X86Proofs Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxHeartbeats 320000

private theorem execByte {bytes : List UInt8}
    (enc : Encoded KernelLinkMap.pinned.execCloexecPc bytes)
    (h : 0 < bytes.length) : bytes[0]? = some 0x55 := by
  have first := congrArg (fun bs : List UInt8 => bs[0]?) enc.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using h :
    0 < (List.range bytes.length).length),List.getElem_range,Option.map_some] at first
  exact first.symm.trans (by decide +kernel)

theorem At.notExec {pc next base : Addr} {reg : BitVec 5} {off : Nat} {src : Source}
    (site : At pc next reg base off src) : pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  rintro rfl
  obtain ⟨ext,am,site,_⟩ := site
  have mismatch : (encoding ext am src)[0]? ≠ some 0x55 := by
    cases ext <;> cases src <;> simp [encoding,prefixes]
  exact mismatch (execByte site.bytes (by cases ext <;> cases src <;> simp [encoding,prefixes]))

end Kernel.Proofs.Direct.NicBar
