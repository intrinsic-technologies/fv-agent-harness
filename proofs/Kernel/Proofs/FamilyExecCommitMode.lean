import Kernel.Proofs.FamilyExecCommitFxPlan
import Kernel.Proofs.RoleLoaderMode
import Kernel.Proofs.UserMapRunSlotRegs
import Kernel.Proofs.LoaderBoundarySlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

slot_rule RoleLoader.ip20181a
slot_rule RoleLoader.ip201824
slot_rule RoleLoader.ip201829
slot_rule RoleLoader.ip20182c
slot_rule RoleLoader.ip20182f
slot_rule RoleLoader.ip201833
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RoleLoader (StackRegs proc Indexed Context)
open Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {j l t k n : Nat} {ip : Addr} {m : Ram} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem execModeIndex (pc : x.pc = 0x20181a) (bx : x.regs[3] = proc i) :
    PhysicalJournal.Cert 6 x (Indexed i x) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (markOther _ _ SlotModel.RoleLoader.ip20181a rfl unchanged rfl)
    rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside SlotModel.Workspace (x.regs[3]+0x2cc#64) 4
    rw [bx]
    exact (execProcessRange i).sub 716 4 (by decide)
  · change Avoids (Widen Journal.kept) (Write.store (x.regs[3]+0x2cc#64) 1#32).journal
    rw [bx]
    exact execProcessAvoid i 716 1#32 (by decide)
  change PhysicalJournal.Cert 5 ⟨0x201824,x.regs,x.flags,memStore x.ram (x.regs[3]+0x2cc#64) 1#32⟩ _
  rw [bx]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201824 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201829 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20182c rfl unchanged rfl)
    with [bx,Direct.UserMap.sub64,Direct.UserMap.sub_value]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20182f rfl unchanged rfl) with [bx]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201833 rfl unchanged rfl)
    with [Direct.UserMap.imul32Imm32,Direct.UserMap.imul_value]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simpa [proc] using Direct.UserMap.proc_slot32 i
  · intro q hq free
    simp at free
    simp (disch := omega)

structure ExecIndexed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  pc : (view f).pc = 0x201839
  regs : StackRegs i 0x123fe40 (view f)
  info : (view f).regs[15] = 0x123fea8
  slot : (view f).regs[0] = bump i.val
  context : Context f.cpu.external i (memLoad m 0x123fea8 64) (memLoad m 0x123fe60 64)
  frame : Frame (ExecResetKeep i) m f.cpu.external

theorem ExecFxReturned.indexPlan (v : ExecFxReturned w e sig b i j a m t d)
    (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 6 t d (ExecIndexed w e sig b i j a m) := by
  have run := execModeIndex v.pc v.regs.bx
  have plan := v.toExecKernelVisit.resetLeafPlan hb run fun h =>
    h.frame.mono fun _ hp hit => hp.outside (.inr (.inr hit))
  apply plan.weaken
  intro l f out
  obtain ⟨z,h,mt⟩ := out.result
  have regs : StackRegs i 0x123fe40 z :=
    ⟨(h.regs 4 (by decide) (by decide)).trans v.regs.sp,
      (h.regs 5 (by decide) (by decide)).trans v.regs.bp,
      (h.regs 3 (by decide) (by decide)).trans v.regs.bx⟩
  refine ⟨out.toExecKernelVisit,mt.pc.trans h.pc,execActualRegs regs mt,?_,by rw [mt.regs,h.slot],
    (h.context v.saved v.fx).frame (mt.mem.mono fun _ hp => execContextInput hp),
    v.frame.trans out.frame⟩
  rw [mt.regs]
  exact (h.regs 15 (by decide) (by decide)).trans v.info

def execResetCost : Nat := ((5 + Direct.Fill.cost 176) + (11 + Direct.HighCopy.cost 512)) + 6

theorem ExecVectors.resetPlan (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) execResetCost t d
      (ExecIndexed w e sig b i j a d.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  exact (v.fxPlan cut here.boot).bind fun fx => fx.indexPlan here.boot

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
