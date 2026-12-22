import Kernel.Proofs.FlowCertFeatureSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def getGroupsStackRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123fde0 0#64)
    0x123fe18 0#64)
    0x123fe10 0#64)
    0x123fe08 0#64)
    0x123fe00 0#64)
    0x123fdf8 0#64)
    0x123fdf0 0#64)
    0x123fde8 0#64)
    0x123fde2 8#8)
    0x123fdf1 0x1a#8

theorem getGroupsStack {x : View} (pc : x.pc = 0x209a8e) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 10 x (fun y => y = ⟨0x209ae8,x.regs,x.flags,getGroupsStackRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209a8e [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def setGroupsStackRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123fe20 0#64)
    0x123fe58 0#64)
    0x123fe50 0#64)
    0x123fe48 0#64)
    0x123fe40 0#64)
    0x123fe38 0#64)
    0x123fe30 0#64)
    0x123fe28 0#64)
    0x123fe22 9#8)
    0x123fe31 0x1a#8)
    0x123fe34 0#32

theorem setGroupsStack {x : View} (pc : x.pc = 0x209b2a) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 11 x (fun y => y = ⟨0x209b79,x.regs,x.flags,setGroupsStackRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209b2a [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def setMtuStackRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123fe20 0#64)
    0x123fe58 0#64)
    0x123fe50 0#64)
    0x123fe48 0#64)
    0x123fe40 0#64)
    0x123fe38 0#64)
    0x123fe30 0#64)
    0x123fe28 0#64)
    0x123fe22 9#8)
    0x123fe31 0xe#8)
    0x123fe34 0x5dc#32)
    0x123fe38 0#32

theorem setMtuStack {x : View} (pc : x.pc = 0x209ba6) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 12 x (fun y => y = ⟨0x209bfc,x.regs,x.flags,setMtuStackRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209ba6 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def disableStackRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff60 0#64)
    0x123ff98 0#64)
    0x123ff90 0#64)
    0x123ff88 0#64)
    0x123ff80 0#64)
    0x123ff78 0#64)
    0x123ff70 0#64)
    0x123ff68 0#64)
    0x123ff62 9#8)
    0x123ff71 0x1a#8)
    0x123ff74 0#32)
    0x123ff78 0#32

theorem disableStack {x : View} (pc : x.pc = 0x2092b0) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 12 x (fun y => y = ⟨0x209306,x.regs,x.flags,disableStackRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_2092b0 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

end Kernel.Proofs.Direct.FlowCert
