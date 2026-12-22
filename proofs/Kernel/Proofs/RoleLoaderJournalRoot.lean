import Kernel.Proofs.RoleLoaderJournalFields
import Kernel.Proofs.RoleLoaderRoot

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
open FsRecovery.Fork (incMem32)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {r : Role} {w : InitialWorld} {x y z t a : View} {i : Fin 16}

theorem ref_inc {pc next a : Addr} {am : AddrMode}
    (site : Site pc (incMem32 am)) (ip : x.pc = pc)
    (ea : x.ea am (2+am.tail.length) = a)
    (endPc : pc + bump (2+am.tail.length) = next) (safe : Inside Workspace a 4)
    (off : ColdGuard.OffMac a 4) :
    GuardCert 1 x (fun y => y.pc = next ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram a (memLoad x.ram a 32 + 1)) := by
  refine GuardCert.issue site ip ?_ (fun _ => ?_) (fun _ => .done ⟨?_,rfl,?_⟩)
  · change Inside Workspace (x.ea am (2+am.tail.length)) 4
    rw [ea]; exact safe
  · simp only [incMem32,ea]
    exact off.store _
  · change x.pc + bump (2+am.tail.length) = next
    rw [ip,endPc]
  · simp only [incMem32,Effect.apply,Write.ram,Form.inc_value,ea]

theorem ref_dec {pc next a : Addr} {am : AddrMode}
    (site : Site pc (decMem32 am)) (ip : x.pc = pc)
    (ea : x.ea am (2+am.tail.length) = a)
    (endPc : pc + bump (2+am.tail.length) = next) (safe : Inside Workspace a 4)
    (off : ColdGuard.OffMac a 4) :
    GuardCert 1 x (fun y => y.pc = next ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram a (memLoad x.ram a 32 - 1)) := by
  refine GuardCert.issue site ip ?_ (fun _ => ?_) (fun _ => .done ⟨?_,rfl,?_⟩)
  · change Inside Workspace (x.ea am (2+am.tail.length)) 4
    rw [ea]; exact safe
  · simp only [decMem32,ea]
    exact off.store _
  · change x.pc + bump (2+am.tail.length) = next
    rw [ip,endPc]
  · simp only [decMem32,Effect.apply,Write.ram,ea,decSpec]

theorem root_ref (pc : x.pc = 0x200e6f) :
    GuardCert 1 x (fun y => y.pc = 0x200e75 ∧ y.regs = x.regs ∧ y.ram = rootRef x.ram) := by
  exact ref_inc (a := 0x222b00#64) ip200e6f pc
    (by simp only [View.ea,pc]; decide) (by decide) (by direct_bounds) ⟨by decide,by decide⟩

theorem slot_pml4 (pc : x.pc = 0x2050b0) (sp : x.regs[4] = 0x123ff58)
    (arg : x.regs[7] = bump i.val) (ret : memLoad x.ram 0x123ff58 64 = 0x200e68)
    (layout : UserMap.LayoutWords x.ram) : GuardCert 6 x (SlotResult i x) := by
  have input := SlotInit.slot_input i
  have low := SlotInit.move_low (k := i.val) (by omega)
  have fetch : memLoad x.ram 0x123ff58#64 64 = 0x200e68#64 := ret
  apply GuardCert.atPc pc
  journal_direct_step ip2050b0 with [sp]
  · direct_guard [sp]
  journal_direct_step ip2050b1 with []
  journal_reg_step ip2050b4 with [sp,arg,low]
  journal_read_step ip2050b6 with [SlotInit.slot_add,slot_read (x := x) layout i]
  · direct_guard [SlotInit.slot_add,slot_read (x := x) layout i]
  journal_direct_step ip2050be with []
  · direct_bounds
  journal_direct_return ip2050bf to 0x200e68 with [fetch]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  intro j hj free
  simp at free
  by_cases bp : j = 5
  · subst j; simp (disch := decide) [read_back]
  · simp (disch := first | omega | decide) [read_back]

theorem root_call (pc : x.pc = 0x200e60) (sp : x.regs[4] = 0x123ff60) (h : InitRegs r x) :
    GuardCert 2 x (RootCall r x) := by
  have push : x.regs[4]-8#64 = 0x123ff58#64 := by rw [sp]; decide
  apply GuardCert.atPc pc
  journal_reg_step ip200e60 with [PrepCert.Form.move32X]
  journal_direct_call ip200e63 to 0x2050b0 return 0x200e68 with [sp]
  · direct_guard [push]
  rw [push]
  apply GuardCert.done
  refine ⟨rfl,by simp,?_,?_,?_,rfl⟩
  · simpa [h.slot] using pipe_cast r.slot (by decide)
  · simpa using h.bx
  · simpa using h.offset

theorem put_root (pc : z.pc = 0x200e68) (off : z.regs[15] = bump (912*r.slot.val))
    (root : z.regs[0] = c6iMetalLayout.slotPml4 r.slot) :
    GuardCert 1 z (fun t => t.pc = 0x200e6f ∧ t.regs = z.regs ∧
      t.ram = memStore z.ram (proc r.slot + 728) (c6iMetalLayout.slotPml4 r.slot)) := by
  apply GuardCert.atPc pc
  refine GuardCert.issue ip200e68 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_wide
  · rw [off,field728]; exact (proc_inside _).sub 728 8 (by decide)
  · rw [off,field728]
    exact ((proc_off r.slot).sub 728 8 (by decide) (by decide)).store _
  rw [off,field728,root]
  exact .done ⟨rfl,rfl,rfl⟩

theorem install_root (pc : x.pc = 0x200e60) (sp : x.regs[4] = 0x123ff60)
    (h : InitRegs r x) (layout : UserMap.LayoutWords x.ram) : GuardCert 9 x (Rooted r x) := by
  refine (root_call pc sp h).bind (m := 7) fun y c => ?_
  have ret : memLoad y.ram 0x123ff58 64 = 0x200e68 := by rw [c.mem,word64_at]; rfl
  have live : UserMap.LayoutWords y.ram := by
    refine layout.frame (c.frame.mono ?_)
    intro p hp; unfold UserMap.layoutArea Window at hp; unfold Window; omega
  refine (slot_pml4 c.pc c.sp c.arg ret live).bind (m := 1) fun z s => ?_
  have off := (s.regs 15 (by decide) (by decide)).trans c.offset
  apply (put_root (r := r) s.pc off s.root).weaken
  rintro t ⟨endPc,regs,mem⟩
  refine ⟨endPc,by rw [regs,s.sp],?_,by rw [regs,off],?_,?_⟩
  · rw [regs]; exact (s.regs 3 (by decide) (by decide)).trans c.bx
  · rw [mem,word64_at]
  · rw [mem]; exact root_frame c s

theorem prepare_fx (h : Rooted r x y) : GuardCert 6 y (FxArgs r y) := by
  refine (root_ref h.pc).bind (m := 5) fun z inc => ?_
  have off : z.regs[15] = bump (912*r.slot.val) := by rw [inc.2.1,h.offset]
  apply GuardCert.atPc inc.1
  refine GuardCert.issue ip200e75 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.storeImm32,off,field724]
  · exact (proc_inside _).sub 724 4 (by decide)
  · exact ((proc_off r.slot).sub 724 4 (by decide) (by decide)).store _
  journal_direct_step ip200e80 with []
  journal_direct_step ip200e85 with []
  journal_direct_step ip200e8a with []
  journal_direct_step ip200e8d with []
  rw [inc.2.2]
  apply GuardCert.done
  exact ⟨rfl,by simp [inc.2.1,h.sp]; decide,by simp [inc.2.1,h.bx],by simp,by simp [bump],rfl⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
