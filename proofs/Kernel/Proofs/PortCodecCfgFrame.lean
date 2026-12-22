import Kernel.Proofs.PortCodecCfgRegs
import Kernel.Proofs.PrepPciStack

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs PrepPci
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {j : Nat} {x y z t : View} {r : Ram}

theorem CfgSetup.kept (out : CfgSetup j x y) (back : Low x.ram) :
    PrepPci.Kept 0x123feb8 x.ram y.ram := by
  rw [out.ram]
  exact ((PrepPci.Kept.refl _ back).push 0x123feb0 x.regs[5] (by decide)).push
    0x123fea8 0x20b6f9 (by decide)

theorem CfgSetup.saved (out : CfgSetup j x y) :
    memLoad y.ram 0x123fea8 64 = 0x20b6f9 ∧ memLoad y.ram 0x123feb0 64 = x.regs[5] := by
  direct_readback [out.ram]

theorem CfgSetup.live (out : CfgSetup j x y) (k : PrepPci.Kept 0x123fea8 y.ram r) :
    memLoad r 0x123fea8 64 = 0x20b6f9 ∧ memLoad r 0x123feb0 64 = x.regs[5] :=
  ⟨(k.load _ (by decide)).trans out.saved.1,(k.load _ (by decide)).trans out.saved.2⟩

theorem CfgReturn.keeps (ret : CfgReturn z t) (sp : x.sp = 0x123feb8)
    (out : CfgSetup j x y) (regs : z.regs = y.regs) (k : PrepPci.Kept 0x123fea8 y.ram z.ram) :
    KeepsRegs [0,2,6,7] x.regs t.regs := by
  intro i hi keep
  by_cases rsp : i = 4
  · subst i
    exact ret.sp.trans sp.symm
  by_cases rbp : i = 5
  · subst i
    exact ret.bp.trans (out.live k).2
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
  obtain ⟨n0,n2,n6,n7⟩ := keep
  rw [ret.keep i hi (by simp [n2,rsp,rbp,n7]),regs]
  exact out.keep i hi (by simp [n0,n2,rsp,rbp,n6,n7])

end Kernel.Proofs.Direct.PortCodec
