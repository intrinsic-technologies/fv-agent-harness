import Kernel.Proofs.RoleLoaderJournalCalls
import Kernel.Proofs.RoleLoaderJournalReset
import Kernel.Proofs.RoleLoaderValidate
import Kernel.Proofs.RoleLoaderMode
import Kernel.Proofs.RoleLoaderStack

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y z a : View} {r : Role} {entry sp endVa s : Addr}

theorem mode_index (pc : x.pc = 0x20181a) (bx : x.regs[3] = proc i) :
    GuardCert 6 x (Indexed i x) := by
  apply GuardCert.atPc pc
  refine GuardCert.issue ip20181a rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.regs[3]+0x2cc#64) 4
    rw [bx]
    exact (proc_inside i).sub 716 4 (by decide)
  · change SafeJournal (Write.store (x.regs[3]+0x2cc#64) 1#32).journal
    rw [bx]
    exact ((proc_off i).sub 716 4 (by decide) (by decide)).store _
  change GuardCert 5 ⟨0x201824,x.regs,x.flags,memStore x.ram (x.regs[3]+0x2cc#64) 1#32⟩ _
  rw [bx]
  journal_direct_step ip201824 with []
  journal_direct_step ip201829 with []
  journal_reg_step ip20182c with [bx,UserMap.sub64,UserMap.sub_value]
  journal_reg_step ip20182f with [bx]
  journal_reg_step ip201833 with [UserMap.imul32Imm32,UserMap.imul_value]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simpa [proc] using UserMap.proc_slot32 i
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem skip_owners (pc : x.pc = 0x201839) (idx : x.regs[0] = bump i.val)
    (owner : memLoad x.ram 0x20d1f8 32 = 0xffffffff)
    (current : memLoad x.ram 0x20d1f0 32 = 0xffffffff) :
    GuardCert 4 x (Skipped x) := by
  change memLoad x.ram 0x20d1f8#64 32 = 0xffffffff#32 at owner
  change memLoad x.ram 0x20d1f0#64 32 = 0xffffffff#32 at current
  have first : condHolds 5#4 (cmpSpec (memLoad x.ram 0x20d1f8#64 32)
      (x.regs[0].setWidth 32)) = true := by rw [owner,idx,idle_branch]
  have second : condHolds 5#4 (cmpSpec (memLoad x.ram 0x20d1f0#64 32)
      (x.regs[0].setWidth 32)) = true := by rw [current,idx,idle_branch]
  apply GuardCert.atPc pc
  refine GuardCert.issue ip201839 rfl ?_ (fun _ => .nil) fun _ => ?_
  · exact (by direct_bounds : Inside Inputs 0x20d1f8 4)
  change GuardCert 3 ⟨0x20183f,x.regs,(cmpSpec (memLoad x.ram 0x20d1f8#64 32)
      (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  journal_direct_jcc ip20183f to 0x20184b else 0x201841
  simp only [first,ite_true]
  refine GuardCert.issue ip20184b rfl ?_ (fun _ => .nil) fun _ => ?_
  · exact (by direct_bounds : Inside Inputs 0x20d1f0 4)
  change GuardCert 1 ⟨0x201851,x.regs,(cmpSpec (memLoad x.ram 0x20d1f0#64 32)
      (x.regs[0].setWidth 32)).store _,x.ram⟩ _
  journal_direct_jcc ip201851 to 0x20185a else 0x201853
  apply GuardCert.done
  exact ⟨ite_eq_left second,rfl,rfl⟩

theorem boot_mode (pc : x.pc = 0x20181a) (bx : x.regs[3] = proc i)
    (saved : Saved x.ram i entry sp) (fx : Fx x.ram (proc i))
    {pid : BitVec 32} (old : Counters x.ram pid) :
    GuardCert 10 x (ModeReady i entry sp x) := by
  refine (mode_index pc bx).bind (m := 4) fun y id => ?_
  have c := id.counters old
  apply (skip_owners id.pc id.slot c.owner c.current).weaken
  intro z skip
  refine ⟨skip.pc,?_,?_,?_⟩
  · rw [skip.regs]; exact id.regs
  · rw [skip.mem]; exact id.context saved fx
  · rw [skip.mem]; exact id.frame

theorem zero_result (pc : x.pc = 0x20186c) :
    GuardCert 1 x (fun y => y.pc = 0x20186f ∧ y.regs[12] = 0 ∧ y.regs[4] = x.regs[4] ∧
      y.ram = x.ram) := by
  apply GuardCert.atPc pc
  journal_reg_step ip20186c with [PrepCert.Form.xor32X]
  apply GuardCert.done
  exact ⟨rfl,by simp,by simp,rfl⟩

theorem release (pc : x.pc = 0x20186f) (sp : x.regs[4] = s+16) :
    GuardCert 2 x (Released s x) := by
  apply GuardCert.atPc pc
  journal_direct_step ip20186f with []
  journal_direct_step ip201872 with []
  apply GuardCert.done
  refine ⟨rfl,?_,by simp,rfl⟩
  simp [sp,Form.add_value,BitVec.add_assoc]

theorem role_success (pc : y.pc = 0x2081d4) (sp : y.regs[4] = 0x123ffa0)
    (ok : y.regs[0] = 0) (words : SpillWords x r.next y.ram) :
    GuardCert 8 y (Restored x y r.next) := by
  have test : GuardCert 2 y (fun z => z.pc = 0x2081d9 ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
    apply GuardCert.atPc pc
    journal_reg_step ip2081d4 with [ok]
    journal_direct_jcc ip2081d7 to 0x2081e2 else 0x2081d9
    exact .done ⟨rfl,rfl,rfl⟩
  refine test.bind (m := 6) fun z hz => ?_
  have stack : z.regs[4] = 0x123ffa0 := by rw [hz.2.1,sp]
  have live : SpillWords x r.next z.ram := by rw [hz.2.2]; exact words
  apply (restore .role hz.1 stack r.target live).weaken
  intro u out
  exact ⟨out.pc,out.sp,out.bp,out.bx,out.r12,out.r14,out.r15,out.mem.trans hz.2.2⟩

theorem image_return (pc : x.pc = 0x2016c0) (sp : x.regs[4] = 0x123ff50)
    (ret : memLoad x.ram 0x123ff98 64 = 0x2081d4) :
    GuardCert 5 x (fun y => y.pc = 0x2081d4 ∧ y.regs[4] = 0x123ffa0 ∧
      y.regs[0] = x.regs[0] ∧ y.ram = x.ram) := by
  have fetch : memLoad x.ram 0x123ff98#64 64 = 0x2081d4#64 := ret
  apply GuardCert.atPc pc
  journal_direct_step ip2016c0 with [sp,Form.add_value]
  journal_direct_step ip2016c4 with [sp,Form.add_value]
  · direct_guard [sp,Form.add_value]
  journal_reg_step ip2016c5 with [sp,Form.add_value]
  · direct_guard [sp,Form.add_value]
  journal_direct_step ip2016c7 with [sp,Form.add_value]
  · direct_guard [sp,Form.add_value]
  journal_direct_return ip2016c8 to 0x2081d4 with [fetch]
  apply GuardCert.done
  exact ⟨rfl,by simp,by simp,rfl⟩

theorem complete_role (pc : x.pc = 0x2016c0) (sp : x.regs[4] = 0x123ff50)
    (ret : memLoad x.ram 0x123ff98 64 = 0x2081d4) (ok : x.regs[0] = 0)
    (words : SpillWords a r.next x.ram) : GuardCert 13 x (Restored a x r.next) := by
  refine (image_return pc sp ret).bind (m := 8) fun y post => ?_
  obtain ⟨ip,rsp,ax,ram⟩ := post
  have live : SpillWords a r.next y.ram := by rw [ram]; exact words
  apply (role_success ip rsp (ax.trans ok) live).weaken
  intro z out
  exact ⟨out.pc,out.sp,out.bp,out.bx,out.r12,out.r14,out.r15,out.mem.trans ram⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
