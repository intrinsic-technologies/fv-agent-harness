import Kernel.Proofs.FamilyExecCommitReturnSites
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.FamilyExecCommitInode

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Direct.ProcessRun (entryAddr)
open Direct.RoleLoader (CommitReturn StackCall stackPage mapFirst)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y z : View} {i : Fin 16}

structure ExecElfBranch (i : Fin 16) (x y z : View) : Prop extends ExecLoadFrame i x z where
  pc : z.pc = if y.regs[0] = 0 then 0x201709 else 0x20186f
  sp : z.regs[4] = 0x123fe50
  status : z.regs[12] = y.regs[0]
  ram : z.ram = y.ram

theorem ExecElfReturn.branch (h : ExecElfReturn i x y) :
    PhysicalJournal.Cert 3 y (ExecElfBranch i x y) := by
  have test (af : Bool) (v : Addr) : condHolds 5#4 (testSpec af v v) = !(v == 0) := by
    change (!(v &&& v == 0)) = _
    rw [BitVec.and_self]
  have target (af : Bool) (v : Addr) :
      (if condHolds 5#4 (testSpec af v v) then (0x20186f : Addr) else 0x201709) =
        (if v = 0 then 0x201709 else 0x20186f) := by
    rw [test]
    by_cases eq : v = 0
    · subst v; rfl
    · rewrite [ite_eq_right eq,beq_eq_false_iff_ne.mpr eq]; rfl
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2016fd rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201700 rfl unchanged rfl) with [Direct.Form.test64]
  refine AvoidCert.jcc32 (markOther _ _ SlotModel.RoleLoader.ip201703 rfl unchanged rfl)
    0x20186f 0x201709 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  refine ⟨⟨h.start,by simpa using h.bp,by simpa using h.bx,by simpa using h.r14,
    by simpa using h.r15,h.words⟩,?_,by simpa using h.sp,by simp,rfl⟩
  exact target _ y.regs[0]

theorem execCommitExit (pc : y.pc = 0x20186f) (sp : y.regs[4] = 0x123fe50)
    (words : Direct.UserCopy.Words 0x123fe68 0x201c36 x y.ram) :
    PhysicalJournal.Cert 9 y (CommitReturn 0x123fe40 0x201c36 x y) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20186f rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201872 rfl unchanged rfl) with
    [sp,Direct.Form.add_value]
  slot_avoid_step (markOther _ _ (SlotModel.UserCopy.popBX Direct.RoleLoader.commit_pops)
    rfl unchanged rfl) with []
  · slot_guard []
  slot_avoid_step (markOther _ _ (SlotModel.UserCopy.pop12 Direct.RoleLoader.commit_pops)
    rfl unchanged rfl) with []
  · slot_guard []
  slot_avoid_step (markOther _ _ (SlotModel.UserCopy.pop13 Direct.RoleLoader.commit_pops)
    rfl unchanged rfl) with []
  · slot_guard []
  slot_avoid_step (markOther _ _ (SlotModel.UserCopy.pop14 Direct.RoleLoader.commit_pops)
    rfl unchanged rfl) with []
  · slot_guard []
  slot_avoid_step (markOther _ _ (SlotModel.UserCopy.pop15 Direct.RoleLoader.commit_pops)
    rfl unchanged rfl) with []
  · slot_guard []
  slot_avoid_step (markOther _ _ (SlotModel.UserCopy.popBP Direct.RoleLoader.commit_pops)
    rfl unchanged rfl) with []
  · slot_guard []
  refine AvoidCert.retTo (markOther _ _ (SlotModel.UserCopy.returnSite Direct.RoleLoader.commit_pops)
    rfl unchanged rfl) 0x201c36 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact words.target
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals try simp
  all_goals first
    | exact words.bx | exact words.bp | exact words.r12 | exact words.r13
    | exact words.r14 | exact words.r15

structure ExecExitCall (i : Fin 16) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x200f70
  sp : z.regs[4] = 0x123fe98
  arg : z.regs[7] = entryAddr i
  status : z.regs[6] = 9
  ret : memLoad z.ram 0x123fe98 64 = 0x201c48
  ram : z.ram = memStore m 0x123fe98 0x201c48#64

theorem execFailureCall (start : ImageCommitStart i x)
    (h : CommitReturn 0x123fe40 0x201c36 x y z) (err : y.regs[12] ≠ 0) :
    PhysicalJournal.Cert 5 z (ExecExitCall i y.ram) := by
  have sp : z.regs[4] = 0x123fea0 := h.sp
  have nz : z.regs[0] ≠ 0 := by rw [h.result]; exact err
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ SlotModel.ProcessRun.ip201c36 rfl unchanged rfl) with [Direct.Form.test64]
  refine AvoidCert.jcc (markOther _ _ SlotModel.ProcessRun.ip201c39 rfl unchanged rfl)
    0x201c48 0x201c3b (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq,nz,ite_false]
  slot_avoid_step (markOther _ _ SlotModel.ProcessRun.ip201c3b rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.ProcessRun.ip201c3e rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ SlotModel.ProcessRun.ip201c43 rfl unchanged rfl)
    0x200f70 0x201c48 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact PhysicalJournal.above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp [h.bx,start.bx],by simp,?_,by simp [sp,h.mem]⟩
  simp [sp,word64_at]

theorem ExecElfReturn.short (h : ExecElfReturn i x y) (err : y.regs[0] ≠ 0) :
    PhysicalJournal.Cert 17 y (ExecExitCall i y.ram) := by
  refine PhysicalJournal.Cert.bind (m := 14) h.branch fun u br => ?_
  have pc : u.pc = 0x20186f := br.pc.trans (ite_eq_right err)
  refine PhysicalJournal.Cert.bind (m := 5) (execCommitExit pc br.sp br.words) fun v ret => ?_
  rw [← br.ram]
  exact execFailureCall br.start ret (by rw [br.status]; exact err)

structure ExecFirstCall (i : Fin 16) (m : Ram) (z : View) : Prop
    extends StackCall i 0x123fe40 0 0x201722 z where
  base : z.regs[14] = stackPage 0
  ram : z.ram = mapFirst 0x123fe40 0x123fea8 m

theorem ExecElfReturn.first (h : ExecElfReturn i x y) (ok : y.regs[0] = 0) :
    PhysicalJournal.Cert 8 y (ExecFirstCall i y.ram) := by
  refine PhysicalJournal.Cert.bind (m := 5) h.branch fun u br => ?_
  have pc : u.pc = 0x201709 := br.pc.trans (ite_eq_left ok)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201709 rfl unchanged rfl) with [br.bp,br.r14]
  · slot_guard [br.bp]
  · exact PhysicalJournal.above (by decide) (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20170d rfl unchanged rfl) with [Direct.Form.imm64]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201717 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20171a rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ SlotModel.RoleLoader.ip20171d rfl unchanged rfl)
    0x2053e0 0x201722 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [br.sp]
  · rw [br.sp]
    exact PhysicalJournal.above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [br.sp],by simp [br.bp],by simpa using br.bx,by simpa using br.bx,
    by simp [stackPage],?_⟩,by simp [stackPage],?_⟩
  · simp [br.sp,word64_at]
  · simp [br.sp,br.ram,mapFirst]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
