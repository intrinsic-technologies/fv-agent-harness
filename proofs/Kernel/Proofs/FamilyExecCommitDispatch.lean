import Kernel.Proofs.FamilyExecCommitBranch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackCall stackPage)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t : Nat} {p ip : Addr} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecReplyBytes.unmap (hp : ExecReplyBytes p) (i : Fin 16) :
    Direct.RoleLoader.OutsideUnmap i 0x123fe40 p := by
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold Direct.RoleLoader.OutsideUnmap Direct.UserMap.leaves Window
  rw [Direct.UserMap.count_nat]
  unfold ExecReplyBytes Window at hp
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecReplyBytes.load (hp : ExecReplyBytes p) (i : Fin 16) :
    Direct.ProcRecovery.Load.outside i 0x123fe40 p := by
  have := (BootPT.slot_bounds i).1
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold Direct.ProcRecovery.Load.outside Direct.ProcRecovery.Load.entries
    Direct.ProcRecovery.Load.data Window
  rw [Direct.UserMap.count_nat]
  unfold ExecReplyBytes Window at hp
  simp only [BitVec.reduceToNat]
  omega

theorem ExecLoaded.replyFrame (v : ExecLoaded w e sig b k i j a n l f) :
    Frame ExecReplyBytes a.cpu.external f.cpu.external := by
  obtain ⟨_,_,load,_,_,_,_,_,_,_,post,mt,_⟩ := v.result.route
  obtain ⟨_,_,img,unmap,_⟩ := load.route
  obtain ⟨_,call,back⟩ := unmap.caller
  exact (img.frame.mono fun _ hp => ExecReplyBytes.caller hp).trans
    ((call.frame.mono fun _ hp => ExecReplyBytes.unmap hp i).trans
      ((back.mem.mono fun _ hp => ExecReplyBytes.input hp).trans
        (((execElfFrame post).mono fun _ hp => ExecReplyBytes.load hp i).trans
          (mt.direct.mem.mono fun _ hp => ExecReplyBytes.input hp))))

structure ExecBranchVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  header : Frame ExecHeader a.cpu.external f.cpu.external
  reply : Frame ExecReplyBytes a.cpu.external f.cpu.external
  saved : ∃ rs m, ExecSaved rs m f.cpu.external
  route : ∃ t d, ExecLoaded w e sig b k i j a n t d ∧
    (((view d).regs[0] = 0 ∧
      ExecLeafVisit w e sig b i j a t d 8 (ExecFirstCall i d.cpu.external) l f ∧
      StackCall i 0x123fe40 0 0x201722 (view f) ∧ (view f).regs[14] = stackPage 0) ∨
    ((view d).regs[0] = Direct.ProcRecovery.Load.enoexec ∧
      ExecLeafVisit w e sig b i j a t d 17 (ExecExitCall i d.cpu.external) l f ∧
      ExecExitStart i (view f)))

theorem ExecLoaded.dispatch (v : ExecLoaded w e sig b k i j a n t d)
    (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecLeafTick w e sig) cost t d
      (ExecBranchVisit w e sig b k i j a n) := by
  obtain ⟨rs,m,saved⟩ := v.saved
  obtain ⟨_,_,_,back⟩ := v.result.actual
  rcases back.status with ok | short
  · refine ⟨8,(v.firstPlan hb ok).weaken ?_⟩
    rintro l f ⟨visit,call⟩
    exact ⟨visit.toExecKernelVisit,v.header.trans (visit.frame.mono fun _ hp => .inl hp),
      v.replyFrame.trans (visit.frame.mono fun _ hp => .inr (.inr (.inr (.inr hp)))),
      ⟨rs,m,saved.keep (visit.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))⟩,
      t,d,v,.inl ⟨ok,visit,call⟩⟩
  · have err : (view d).regs[0] ≠ 0 := by rw [short]; decide
    refine ⟨17,(v.shortPlan hb err).weaken ?_⟩
    rintro l f ⟨visit,call⟩
    exact ⟨visit.toExecKernelVisit,v.header.trans (visit.frame.mono fun _ hp => .inl hp),
      v.replyFrame.trans (visit.frame.mono fun _ hp => .inr (.inr (.inr (.inr hp)))),
      ⟨rs,m,saved.keep (visit.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))⟩,
      t,d,v,.inr ⟨short,visit,call⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
