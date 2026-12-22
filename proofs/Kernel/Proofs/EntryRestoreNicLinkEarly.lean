import Kernel.Proofs.EntryRestoreNicLinkTailSites
import Kernel.Proofs.EntryRestoreNicLinkCert

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Link
open X86 X86.Helpers X86.Machine X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

structure Early (start p reject : Addr) : Prop where
  clear : Site start (Form.xor32 0xf6)
  mark : Site (start+2) (Form.imm32 0xba 1)
  check : Site (start+2+5) (PrepCert.Form.cmpByteX 0x41 0xf8 1)
  above : Site (start+2+5+4) (Form.jcc 7 0xde)
  taken : start+2+5+4+2+(0xde#8).signExtend 64 = reject
  fall : start+2+5+4+2 = p
  low : reject.toNat < 2^30

theorem firstEarly : Early 0x209227 0x209234 0x209212 :=
  ⟨ip209227,ip209229,ip20922e,ip209232,by decide,by decide,by decide⟩

theorem secondEarly : Early 0x20936f 0x20937c 0x20935a :=
  ⟨ip20936f,ip209371,ip209376,ip20937a,by decide,by decide,by decide⟩

variable {x : View} {start p reject payload other : Addr}

def marked (r : Regs) : Regs := Vector.set (Vector.set r 6 0) 2 1

abbrev bad (r : Regs) := 1 < (r[8].setWidth 8).toNat

def checkedCost (r : Regs) := 4 + if bad r then 0 else cost r[9] r[13]

theorem Early.cert (h : Early start p reject) (ip : x.pc = start) :
    Cert 4 x (fun y => y.pc = (if bad x.regs then reject else p) ∧
      y.regs = marked x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc ip
  refine .issue h.clear rfl trivial fun q => ?_
  let old := x.regs[6].setWidth 32
  let f := (xorSpec (oracleBit q.oracle) old old).2.store x.flags
  change Cert 3 ⟨start+2,Vector.set x.regs 6
    ((xorSpec (oracleBit q.oracle) old old).1.setWidth 64),f,x.ram⟩ _
  rw [Form.xor_self]
  refine .issue h.mark rfl trivial fun _ => ?_
  change Cert 2 ⟨start+2+5,marked x.regs,f,x.ram⟩ _
  refine .issue h.check rfl trivial fun _ => ?_
  change Cert 1 ⟨start+2+5+4,marked x.regs,
    (cmpSpec ((marked x.regs)[8].setWidth 8) 1).store f,x.ram⟩ _
  refine Cert.jcc h.above reject p h.taken h.fall h.low rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq,
    show (marked x.regs)[8] = x.regs[8] by simp [marked]]
  rfl

end Kernel.Proofs.Direct.EntryRestore.Nic.Link
