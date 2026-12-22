import Kernel.Proofs.FamilyExecCommitMode
import Kernel.Proofs.DwordCompareSharedSlot
import Kernel.Proofs.LoaderBoundarySlot

namespace Kernel.Proofs.Direct.ProcessRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem ip201853 : Site 0x201853 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201855 : Site 0x201855 (Form.call 0x5ca0) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

slot_rule RoleLoader.ip20183f
slot_rule RoleLoader.ip201851
slot_rule ProcessRun.ip201853
slot_rule ProcessRun.ip201855

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RoleLoader (StackRegs proc)
open Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {x y : View} {i : Fin 16}

theorem execOwnerAvoid :
    Avoids (Widen Journal.kept) (Write.store 0x20d1f8 0xffffffff#32).journal := by
  refine Avoids.store (.store (by decide) (by decide)) ?_ (by decide)
  intro q hq hit
  change Window 0x20d1f8 4 q at hq
  unfold Window at hq
  rcases hit with (⟨u,h⟩ | ⟨v,h⟩ | h) | ((h | ⟨u,h⟩) | h | (h | h) | h | h)
  all_goals try unfold Direct.NetRun.BudgetBytes at h
  all_goals try unfold Window at h
  all_goals omega

theorem execClearOwner (pc : x.pc = 0x201839)
    (owner : memLoad x.ram 0x20d1f8 32 = x.regs[0].setWidth 32) :
    PhysicalJournal.Cert 3 x (fun y => y.pc = 0x20184b ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x20d1f8 0xffffffff#32) := by
  change memLoad x.ram 0x20d1f8#64 32 = x.regs[0].setWidth 32 at owner
  have branch : condHolds 5 (cmpSpec (memLoad x.ram 0x20d1f8#64 32)
      (x.regs[0].setWidth 32)) = false := by rw [neq_branch,owner]; simp
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (markOther _ _ SlotModel.DwordCompare.ip201839 rfl unchanged rfl)
    rfl ?_ (fun _ => .nil) fun _ => ?_
  · exact (by direct_bounds : Inside Direct.Inputs 0x20d1f8 4)
  change PhysicalJournal.Cert 2 ⟨0x20183f,x.regs,(cmpSpec (memLoad x.ram 0x20d1f8#64 32)
      (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip20183f rfl unchanged rfl)
    0x20184b 0x201841 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hz =>
    have no : false = true := branch.symm.trans hz
    contradiction
  exact AvoidCert.issue (markOther _ _ SlotModel.LoaderBoundary.ip201841 rfl unchanged rfl)
    rfl SlotModel.fpuOwner (fun _ => execOwnerAvoid) fun _ => .done ⟨rfl,rfl,rfl⟩

structure ExecSegCall (i : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x2074fa
  sp : y.regs[4] = 0x123fe48
  bp : y.regs[5] = 0x123fe90
  bx : y.regs[3] = proc i
  info : y.regs[15] = 0x123fea8
  base : y.regs[7] = 0
  ret : memLoad y.ram 0x123fe48 64 = 0x20185a

theorem execSegCall (pc : x.pc = 0x20184b)
    (cur : memLoad x.ram 0x20d1f0 32 = x.regs[0].setWidth 32)
    (regs : StackRegs i 0x123fe40 x) (info : x.regs[15] = 0x123fea8) :
    PhysicalJournal.Cert 4 x (fun y => ExecSegCall i y ∧
      y.ram = memStore x.ram 0x123fe48 0x20185a#64) := by
  have sp : x.regs[4] = 0x123fe50 := regs.sp
  change memLoad x.ram 0x20d1f0#64 32 = x.regs[0].setWidth 32 at cur
  have branch : condHolds 5 (cmpSpec (memLoad x.ram 0x20d1f0#64 32)
      (x.regs[0].setWidth 32)) = false := by rw [neq_branch,cur]; simp
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (markOther _ _ SlotModel.DwordCompare.ip20184b rfl unchanged rfl)
    rfl ?_ (fun _ => .nil) fun _ => ?_
  · exact (by direct_bounds : Inside Direct.Inputs 0x20d1f0 4)
  change PhysicalJournal.Cert 3 ⟨0x201851,x.regs,(cmpSpec (memLoad x.ram 0x20d1f0#64 32)
      (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip201851 rfl unchanged rfl)
    0x20185a 0x201853 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hz =>
    have no : false = true := branch.symm.trans hz
    contradiction
  slot_avoid_step (markOther _ _ SlotModel.ProcessRun.ip201853 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ SlotModel.ProcessRun.ip201855 rfl unchanged rfl)
    0x2074fa 0x20185a (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact PhysicalJournal.above (by decide) (by decide)
  apply AvoidCert.done
  exact ⟨⟨rfl,by simp [sp],by simpa using regs.bp,by simpa using regs.bx,
    by simpa using info,by simp,by simp [sp,word64_at]⟩,by simp [sp]⟩

theorem execOwnerCall (pc : x.pc = 0x201839)
    (owner : memLoad x.ram 0x20d1f8 32 = x.regs[0].setWidth 32)
    (cur : memLoad x.ram 0x20d1f0 32 = x.regs[0].setWidth 32)
    (regs : StackRegs i 0x123fe40 x) (info : x.regs[15] = 0x123fea8) :
    PhysicalJournal.Cert 7 x (fun y => ExecSegCall i y ∧
      y.ram = memStore (memStore x.ram 0x20d1f8 0xffffffff#32) 0x123fe48 0x20185a#64) := by
  refine PhysicalJournal.Cert.bind (m := 4) (execClearOwner pc owner) ?_
  rintro z ⟨ip,gpr,ram⟩
  have now : memLoad z.ram 0x20d1f0 32 = z.regs[0].setWidth 32 := by
    rw [ram,gpr,read_past _ _ _ _ _ (by decide),cur]
  have pos : StackRegs i 0x123fe40 z :=
    ⟨by rw [gpr,regs.sp],by rw [gpr,regs.bp],by rw [gpr,regs.bx]⟩
  rw [← ram]
  exact execSegCall ip now pos (by rw [gpr,info])

theorem ExecSegCall.actual (h : ExecSegCall i x) (mt : Matches x y) : ExecSegCall i y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.bx],
    by rw [mt.regs,h.info],by rw [mt.regs,h.base],(mt.mem.load (by direct_bounds)).trans h.ret⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
