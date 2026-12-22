import Kernel.Proofs.NicAdminPollStart
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.BranchNear
import Kernel.Proofs.EntryRestoreNicSites

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip208d1c : Site 0x208d1c (Form.jcc 4 0x24) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209cab : Site 0x209cab (Form.jcc 4 0x23) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208d4e : Site 0x208d4e (Form.jcc32 5 0x17c) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ce1 : Site 0x209ce1 (Form.jcc 5 7) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {x : View} {pc : Addr} {n : Nat} {Q : View → Prop}

theorem near {cc : BitVec 4} {d : BitVec 32} (site : Site pc (Form.jcc32 cc d))
    (dest fall : Addr) (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall)
    (low : dest.toNat < 2^30) (ip : x.pc = pc)
    (cont : GuardCert n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
      dest else fall} Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change GuardCert n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 6 + d.signExtend 64 else x.pc+6} Q
    rw [ip,hd,hf]
    exact cont

structure Branch (next : Addr) (x y : View) : Prop where
  pc : y.pc = next
  regs : y.regs = x.regs
  ram : y.ram = x.ram

def route (x : View) (tag : Fin 32) (hit retry : Addr) : Addr :=
  if x.regs[0].setWidth 16 = x.regs[tag.val].setWidth 16 then hit else retry

theorem caps_id (ip : x.pc = 0x208d18) :
    GuardCert 2 x (Branch (route x 15 0x208d42 0x208d1e) x) := by
  apply GuardCert.atPc ip
  refine GuardCert.issue EntryRestore.Nic.ip208d18 rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x208d1c,x.regs,
    (cmpSpec (x.regs[0].setWidth 16) (x.regs[15].setWidth 16)).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip208d1c 0x208d42 0x208d1e (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq,route]
  rfl

theorem status_id (ip : x.pc = 0x209ca8) :
    GuardCert 2 x (Branch (route x 3 0x209cd0 0x209cad) x) := by
  apply GuardCert.atPc ip
  refine GuardCert.issue EntryRestore.Nic.ip209ca8 rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x209cab,x.regs,
    (cmpSpec (x.regs[0].setWidth 16) (x.regs[3].setWidth 16)).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip209cab 0x209cd0 0x209cad (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq,route]
  rfl

theorem caps_off (ip : x.pc = 0x208d4a) (off : x.regs[0].setWidth 16 = 8) :
    GuardCert 2 x (Branch 0x208d54 x) := by
  apply GuardCert.atPc ip
  refine GuardCert.issue EntryRestore.Nic.ip208d4a rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x208d4e,x.regs,(cmpSpec (x.regs[0].setWidth 16) 8).store x.flags,x.ram⟩ _
  refine near ip208d4e 0x208ed0 0x208d54 (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,rfl,rfl⟩
  simp [StatusFlags.ofRFLAGS_store,off] <;> decide

theorem status_off (ip : x.pc = 0x209cd8) (off : x.regs[0].setWidth 16 = 0x58) :
    GuardCert 3 x (fun y => y.pc = 0x209ce3 ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc ip
  guard_step EntryRestore.Nic.ip209cd8 with [Form.imm32]
  guard_step EntryRestore.Nic.ip209cdd with [PrepPci.cmpAx]
  refine GuardCert.jcc ip209ce1 0x209cea 0x209ce3 (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,off] <;> decide
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.NicAdmin.Probe
