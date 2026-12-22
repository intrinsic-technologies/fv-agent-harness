import Kernel.Proofs.NicBarRxWrite
import Kernel.Proofs.FsRecoveryForms

namespace Kernel.Proofs.Direct.NicBar.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32} {r : BitVec 3}

theorem loadByte (site : Site pc (Form.read8 r (.rip d))) (next : Addr)
    (addr : pc + 7 + d.signExtend 64 = 0x62a9ea#64) (succ : pc + 7 = next) (ip : x.pc = pc)
    (cont : GuardCert n ⟨next,x.put (gprNumber 0 0 r) ((memLoad x.ram 0x62a9ea#64 8).setWidth 64),
      x.flags,x.ram⟩ Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 1
    rw [ip,addr]
    exact tailInput.sub 0 1 (by decide)
  · change GuardCert n ⟨x.pc+7,x.put (gprNumber 0 0 r)
      ((memLoad x.ram (x.pc+7+d.signExtend 64) 8).setWidth 64),x.flags,x.ram⟩ Q
    rw [ip,addr,succ]
    exact cont

theorem loadHalf (site : Site pc (FsRecovery.Form16.read16 r (.rip d))) (next : Addr)
    (addr : pc + 7 + d.signExtend 64 = 0x62a9ea#64) (succ : pc + 7 = next) (ip : x.pc = pc)
    (cont : GuardCert n ⟨next,x.put (gprNumber 0 0 r) ((memLoad x.ram 0x62a9ea#64 16).setWidth 64),
      x.flags,x.ram⟩ Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 2
    rw [ip,addr]
    exact tailInput
  · change GuardCert n ⟨x.pc+7,x.put (gprNumber 0 0 r)
      ((memLoad x.ram (x.pc+7+d.signExtend 64) 16).setWidth 64),x.flags,x.ram⟩ Q
    rw [ip,addr,succ]
    exact cont

theorem saveHalf (site : Site pc (store16 r (.rip d))) (next : Addr)
    (addr : pc + 7 + d.signExtend 64 = 0x62a9ea#64) (succ : pc + 7 = next) (ip : x.pc = pc)
    (cont : GuardCert n ⟨next,x.regs,x.flags,memStore x.ram 0x62a9ea#64
      ((x.reg (gprNumber 0 0 r)).setWidth 16)⟩ Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 2
    rw [ip,addr]
    exact tailWorkspace
  · change SafeJournal (Write.store (x.pc+7+d.signExtend 64)
      ((x.reg (gprNumber 0 0 r)).setWidth 16)).journal
    rw [ip,addr]
    exact SafeJournal.store (by decide) (by decide)
  · change GuardCert n ⟨x.pc+7,x.regs,x.flags,memStore x.ram (x.pc+7+d.signExtend 64)
      ((x.reg (gprNumber 0 0 r)).setWidth 16)⟩ Q
    rw [ip,addr,succ]
    exact cont

end Kernel.Proofs.Direct.NicBar.Rx
