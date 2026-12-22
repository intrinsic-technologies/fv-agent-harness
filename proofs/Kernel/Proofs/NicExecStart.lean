import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.NicExecBss
import Kernel.Proofs.NicExecAllocate
import Kernel.Proofs.ProcessRunGuard

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

variable {x y : View} {n : Nat} {Q : View → Prop}

theorem ip208c90 : Site 0x208c90 (ProcessRun.cmpDword (.rip 0x421d45) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208c97 : Site 0x208c97 (Form.jcc 4 1) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem GuardCert.cmpRipZero {pc a next : Addr} {d : BitVec 32}
    (site : Site pc (ProcessRun.cmpDword (.rip d) 0))
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Inputs a 4)
    (cont : GuardCert n ⟨next,x.regs,(cmpSpec (memLoad x.ram a 32) 0).store x.flags,x.ram⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.pc+7+d.signExtend 64) 4
    rw [ip,hd]
    exact safe
  · change GuardCert n ⟨x.pc+7,x.regs,
      (cmpSpec (memLoad x.ram (x.pc+7+d.signExtend 64) 32) 0).store x.flags,x.ram⟩ Q
    rw [ip,hd,hf]
    exact cont

theorem firstBoot (pc : x.pc = 0x208c90) (h : Fresh x.ram) :
    GuardCert 2 x (· = ⟨0x208c9a,x.regs,(cmpSpec 0#32 0).store x.flags,x.ram⟩) := by
  refine GuardCert.cmpRipZero (a := 0x62a9dc) (next := 0x208c97) ip208c90
    (by decide +kernel) (by decide) pc (by direct_guard []) ?_
  rw [h.result]
  refine GuardCert.jcc ip208c97 0x208c9a 0x208c99 (by decide +kernel) (by decide)
    (by decide) rfl ?_
  apply GuardCert.done
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem guardedCall {pc dest ret stack : Addr} {disp : BitVec 32}
    (site : Site pc (Form.call disp)) (ip : x.pc = pc)
    (target : pc+5+disp.signExtend 64 = dest) (next : pc+5 = ret) (low : dest.toNat < 2^30)
    (sp : x.regs[4] - 8 = stack) (ok : Inside Workspace stack 8) (above : 0x62a9dc ≤ stack.toNat) :
    GuardCert 1 x (Called dest ret stack x) := by
  change x.sp - 8 = stack at sp
  refine GuardCert.call site dest ret target next low ip (by rw [sp]; exact ok)
    (by rw [sp]; exact above) (.done ?_)
  rw [sp]
  refine ⟨rfl,?_,?_,rfl,rfl,word64_at _ _ _⟩
  · simp [View.put]
  · intro j hj ne
    simp at ne
    simp [View.put,Ne.symm ne]

theorem guardNic (pc : x.pc = 0x20802d) (sp : x.regs[4] = 0x123ffe0) :
    GuardCert 1 x (Called 0x208c90 0x208032 0x123ffd8 x) :=
  guardedCall ip20802d pc (by decide +kernel) (by decide) (by decide)
    (by rw [sp]; decide) (by direct_guard []) (by decide)

theorem guardSave (pc : x.pc = 0x208c9a) (sp : x.regs[4] = 0x123ffd8)
    (ret : memLoad x.ram 0x123ffd8 64 = 0x208032) : GuardCert 7 x (Pushed x) := by
  apply GuardCert.atPc pc
  guard_step ip208c9a with [sp]
  · direct_guard [sp]
  guard_step ip208c9b with [sp]
  guard_step ip208c9e with [sp]
  · direct_guard [sp]
  guard_step ip208ca0 with [sp]
  · direct_guard [sp]
  guard_step ip208ca2 with [sp]
  · direct_guard [sp]
  guard_step ip208ca4 with [sp]
  · direct_guard [sp]
  guard_step ip208ca6 with [sp]
  · direct_guard [sp]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl,rfl,pushed_saved ret⟩
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

theorem GuardCert.storeResult {pc next : Addr} {d v : BitVec 32}
    (site : Site pc (Form.legacyStoreImm32 (.rip d) v))
    (hd : pc+10+d.signExtend 64 = 0x62a9dc) (hf : pc+10 = next) (ip : x.pc = pc)
    (cont : GuardCert n ⟨next,x.regs,x.flags,memStore x.ram 0x62a9dc v⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (x.pc+10+d.signExtend 64) 4
    rw [ip,hd]
    direct_guard []
  · change SafeJournal (Write.store (x.pc+10+d.signExtend 64) (v.signExtend 32)).journal
    rw [ip,hd]
    exact .store (by decide) (by decide)
  · change GuardCert n ⟨x.pc+10,x.regs,x.flags,
      memStore x.ram (x.pc+10+d.signExtend 64) (v.signExtend 32)⟩ Q
    rw [ip,hd,hf,BitVec.signExtend_eq]
    exact cont

theorem guardAllocate (pc : x.pc = 0x208ca7) (sp : x.regs[4] = 0x123ffa8)
    (bp : x.regs[5] = 0x123ffd0) : GuardCert 3 x (Allocated x) := by
  apply GuardCert.atPc pc
  guard_step ip208ca7 with [Form.subImm32,Form.sub_value]
  guard_step ip208cae with [Form.imm32X]
  refine GuardCert.storeResult (next := 0x208cbe) ip208cb4 (by decide +kernel) (by decide) rfl ?_
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [sp]
  · simp [bp]
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

end Kernel.Proofs.Direct.NicExec
