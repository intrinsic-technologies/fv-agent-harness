import Kernel.Proofs.NicExecQueueSites

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def txCqZeroRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff60 0#64)
    0x123ff98 0#64)
    0x123ff90 0#64)
    0x123ff88 0#64)
    0x123ff80 0#64)
    0x123ff78 0#64)
    0x123ff70 0#64)
    0x123ff68 0#64

theorem txCqZero {x : View} (pc : x.pc = 0x208f24) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 8 x (fun y => y = ⟨0x208f64,x.regs,x.flags,txCqZeroRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208f24 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def txCqPatchRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore m
    0x123ff62 3#8)
    0x123ff65 2#8)
    0x123ff66 0x100#16)
    0x123ff68 0xffffffff#32)
    0x123ff6c 0x1603000#64

theorem txCqPatch {x : View} (pc : x.pc = 0x208f64) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 5 x (fun y => y = ⟨0x208f81,x.regs,x.flags,txCqPatchRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208f64 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def txSqZeroRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff63 0#64)
    0x123ff6b 0#64)
    0x123ff73 0#64)
    0x123ff98 0#64)
    0x123ff93 0#64)
    0x123ff8b 0#64)
    0x123ff83 0#64)
    0x123ff7b 0#64

theorem txSqZero {x : View} (pc : x.pc = 0x208fab) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 8 x (fun y => y = ⟨0x208feb,x.regs,x.flags,txSqZeroRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208fab [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def txSqPatchRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore m
    0x123ff60 0#16)
    0x123ff62 1#8)
    0x123ff64 0x20#8)
    0x123ff66 0x101#16

theorem txSqPatch {x : View} (pc : x.pc = 0x208feb) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 4 x (fun y => y = ⟨0x208fff,x.regs,x.flags,txSqPatchRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208feb [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def txSqTailRam (m : Ram) : Ram :=
  memStore (memStore m
    0x123ff6a 0x100#16)
    0x123ff6c 0x1604000#64

theorem txSqTail {x : View} (pc : x.pc = 0x20900a) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 2 x (fun y => y = ⟨0x209018,x.regs,x.flags,txSqTailRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_20900a [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def rxCqZeroRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff60 0#64)
    0x123ff98 0#64)
    0x123ff90 0#64)
    0x123ff88 0#64)
    0x123ff80 0#64)
    0x123ff78 0#64)
    0x123ff70 0#64)
    0x123ff68 0#64

theorem rxCqZero {x : View} (pc : x.pc = 0x209030) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 8 x (fun y => y = ⟨0x209070,x.regs,x.flags,rxCqZeroRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209030 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def rxCqPatchRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore m
    0x123ff62 3#8)
    0x123ff65 4#8)
    0x123ff66 0x100#16)
    0x123ff68 0xffffffff#32)
    0x123ff6c 0x1605000#64

theorem rxCqPatch {x : View} (pc : x.pc = 0x209070) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 5 x (fun y => y = ⟨0x20908d,x.regs,x.flags,rxCqPatchRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209070 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def rxSqZeroRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff63 0#64)
    0x123ff6b 0#64)
    0x123ff73 0#64)
    0x123ff98 0#64)
    0x123ff93 0#64)
    0x123ff8b 0#64)
    0x123ff83 0#64)
    0x123ff7b 0#64

theorem rxSqZero {x : View} (pc : x.pc = 0x2090b7) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 8 x (fun y => y = ⟨0x2090f7,x.regs,x.flags,rxSqZeroRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_2090b7 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def rxSqPatchRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore m
    0x123ff60 0#16)
    0x123ff62 1#8)
    0x123ff64 0x40#8)
    0x123ff66 0x101#16

theorem rxSqPatch {x : View} (pc : x.pc = 0x2090f7) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 4 x (fun y => y = ⟨0x20910b,x.regs,x.flags,rxSqPatchRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_2090f7 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def rxSqTailRam (m : Ram) : Ram :=
  memStore (memStore m
    0x123ff6a 0x100#16)
    0x123ff6c 0x1606000#64

theorem rxSqTail {x : View} (pc : x.pc = 0x209116) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 2 x (fun y => y = ⟨0x209124,x.regs,x.flags,rxSqTailRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209116 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

end Kernel.Proofs.Direct.NicExec.Queue
