import Kernel.Proofs.RoleLoaderJournalRoot
import Kernel.Proofs.RoleLoaderJournalCalls

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View}

theorem work_index (pc : x.pc = 0x2080aa) (work : memLoad x.ram 0x4292f0#64 32 = 3#32) :
    GuardCert 2 x (fun y => y.pc = 0x2080b7 ∧ y.regs[0] = 3#64 ∧ y.regs[1] = 0x6138#64 ∧
      y.regs[4] = x.regs[4] ∧ y.regs[5] = x.regs[5] ∧ y.ram = x.ram) := by
  have load : x.pc + 6#64 + (0x221240#32).signExtend 64 = 0x4292f0#64 := by
    rw [pc]; decide
  have next : x.pc + 6#64 = 0x2080b0#64 := by rw [pc]; decide
  refine GuardCert.issue ip2080aa pc ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc + 6#64 + (0x221240#32).signExtend 64) 4
    rw [load]
    direct_bounds
  change GuardCert 1 ⟨x.pc+6#64,x.put 0
    ((memLoad x.ram (x.pc+6#64+(0x221240#32).signExtend 64) 32).setWidth 64),x.flags,x.ram⟩ _
  rw [load,next,work]
  journal_extra_step ip2080b0 with [Form.mul_value]
  apply GuardCert.done
  exact ⟨rfl,by simp,by simp,by simp,by simp,rfl⟩

theorem set_cwd (pc : x.pc = 0x2080bd) (ino : x.regs[0] = 3#64) :
    GuardCert 1 x (fun y => y.pc = 0x2080c3 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x20d874#64 3#32) := by
  apply GuardCert.atPc pc
  journal_direct_step ip2080bd with [ino]
  · direct_guard [ino]
  rw [ino]
  exact .done ⟨rfl,rfl,rfl⟩

theorem directory (pc : x.pc = 0x2080a4) (work : memLoad x.ram 0x4292f0 32 = 3) :
    GuardCert 5 x (Directory x) := by
  have sub := ref_dec (a := 0x222b00#64) (next := 0x2080aa) ip2080a4 pc
    (by simp only [View.ea,pc]; decide) (by decide) (by direct_bounds) ⟨by decide,by decide⟩
  refine sub.bind (m := 4) fun u first => ?_
  have ino : memLoad u.ram 0x4292f0#64 32 = 3#32 := by
    rw [first.2.2,read_past _ _ _ _ _ (by decide)]
    exact work
  refine (work_index first.1 ino).bind (m := 2) fun v h => ?_
  obtain ⟨ip,ax,cx,sp,bp,ram⟩ := h
  have addr : v.ea (.base 1 (.d32 0x222b00)) 6 = 0x228c38#64 := by
    change v.regs[1] + 0x222b00#64 = _
    rw [cx]; decide
  refine (ref_inc (next := 0x2080bd) ip2080b7 ip addr (by decide) (by direct_bounds) ⟨by decide,by decide⟩).bind
    (m := 1) fun t inc => ?_
  apply (set_cwd inc.1 (by rw [inc.2.1,ax])).weaken
  rintro z ⟨endPc,regs,mem⟩
  refine ⟨endPc,by rw [regs,inc.2.1,sp,first.2.1],by rw [regs,inc.2.1,bp,first.2.1],?_⟩
  rw [mem,inc.2.2,ram,first.2.2,read_past _ _ _ _ _ (by decide)]
  rfl

theorem private_argument (pc : x.pc = 0x20812c)
    (pa : x.regs[0] = privatePage.base) (layout : UserMap.LayoutWords x.ram) :
    GuardCert 10 x (fun y => y.pc = 0x208158 ∧ y.regs[4] = x.regs[4] ∧ y.regs[5] = x.regs[5] ∧
      y.regs[7] = 0xffff800000000000 + privatePage.base ∧ y.ram = x.ram) := by
  have layout0 : memLoad x.ram 0x20d020#64 64 = 0xbc0000000#64 := (layout.base 0).read
  have addr : x.regs[0] = 0xbc3ef0000#64 := pa
  apply GuardCert.atPc pc
  journal_direct_step ip20812c with []
  journal_reg_step ip208131 with [Form.addLoad64,layout0]
  · direct_bounds
  journal_byte_step ip208138 with [addr,layout0]
  journal_direct_jcc ip20813b to 0x208162 else 0x20813d
  journal_direct_step ip20813d with [addr]
  journal_reg_step ip208140 with [addr]
  journal_reg_step ip208144 with [addr]
  journal_reg_step ip20814e with [addr]
  journal_reg_step ip208151 with [addr]
  journal_reg_step ip208154 with [addr]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  simp
  rfl

end Kernel.Proofs.Direct.RoleLoader.Journal
