import Kernel.Proofs.ProcessRunArch
import Kernel.Proofs.UserMapRunSlotRegs
import Kernel.Proofs.UserMapRunFlush

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace SlotModel
slot_rule ProcessRun.ip2013a0
slot_rule ProcessRun.ip2013a7
slot_rule ProcessRun.ip2013ae
slot_rule ProcessRun.ip2013b0
slot_rule ProcessRun.ip2013b3
slot_rule ProcessRun.ip2013b7
slot_rule ProcessRun.ip2013b9
slot_rule ProcessRun.ip2013c0
slot_rule ProcessRun.ip2013c8
slot_rule ProcessRun.ip2013d8
slot_rule ProcessRun.ip2013da
slot_rule ProcessRun.ip2013db
slot_rule ProcessRun.ip2013de
slot_rule ProcessRun.ip2013e1
slot_rule ProcessRun.ip2013e6
slot_rule ProcessRun.ip2013e8
slot_rule ProcessRun.ip2013e9
slot_rule ProcessRun.ip2013c5
slot_rule ProcessRun.ip2013cc
slot_rule ProcessRun.archCheck

namespace ProcessRun
open Kernel.Proofs.Direct.ProcessRun

theorem ip2013d2 : Site 0x2013d2 (Direct.UserMap.cmpMem32Reg 0 (.rip 0xbe18)) :=
  ⟨UserMap.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.UserMap.cmpMem32Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem archRejected (rs : Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (bad : ¬ ArchPrctlOk rs[6] rs[2]) :
    Cert (archCost rs + 1) ⟨0x2013a0,rs,fl,m⟩ (ArchReturn rs m 0xffffffffffffffea) := by
  apply Cert.bind (archCheck rs fl m)
  intro y h
  have pc := h.pc
  rw [ite_eq_right bad] at pc
  have stack := (h.keep 4 (by decide) (by decide)).trans sp
  apply Cert.atPc pc
  refine Cert.retTo ip2013e9 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [stack]
  · rw [stack,h.ram]
    exact ret
  apply Cert.done
  refine ⟨rfl,by simp [stack],?_,?_,h.ram⟩
  · simpa using h.ax
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.2.2.2.1]
    exact h.keep j hj (by simp [keep.1,keep.2.1])

variable {rs : Regs} {m : Ram} {i : Fin 16} {x y : View}

def archRam (rs : Regs) (m : Ram) (i : Fin 16) := memStore m (fieldAddr i 736) rs[2]

theorem archReturnWord (i : Fin 16) (rs : Regs)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    memLoad (archRam rs m i) 0x123ff18 64 = 0x200cae := by
  unfold archRam
  refine (read_past _ _ _ _ _ ?_).trans ret
  unfold Separate
  rw [field_nat i (by decide)]
  simp
  omega

structure ArchChoice (rs : Regs) (m : Ram) (i : Fin 16) (x : View) : Prop where
  pc : x.pc = if Direct.UserMap.current m i then 0x2013da else 0x2013ea
  keep : KeepsRegs [0,1,7] rs x.regs
  ram : x.ram = archRam rs m i
  bound : FsBound x.ram i

def archCalledRam (rs : Regs) (m : Ram) (i : Fin 16) : Ram :=
  memStore (memStore (archRam rs m i) 0x123ff10 rs[5]) 0x123ff08 (0x2013e6 : Addr)

structure ArchAtBase (rs : Regs) (m : Ram) (i : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x207520
  sp : x.regs[4] = 0x123ff08
  arg : x.regs[7] = rs[2]
  low : x.regs[7].toNat < 2^47
  keep : KeepsRegs [0,1,4,5,7] rs x.regs
  ram : x.ram = archCalledRam rs m i
  fetch : memLoad x.ram 0x123ff08 64 = 0x2013e6

end ProcessRun
end SlotModel
end Kernel.Proofs.Direct
