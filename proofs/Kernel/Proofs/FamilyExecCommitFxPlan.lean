import Kernel.Proofs.FamilyExecCommitFxTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs proc proc_nat ResetCall exec_stack Fx Saved SavedRegion ContextRegion)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {j l t k n : Nat} {ip entry sp p : Addr} {m : Ram} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem execContextInput (hp : ContextRegion i p) : Inputs p := by
  have := proc_nat i
  unfold ContextRegion SavedRegion Window at hp
  exact .inl (.inl ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem execFxSaved (copy : ExecFxResult i x y) (saved : Saved x.ram i entry sp) :
    Saved y.ram i entry sp := by
  apply saved.frame
  apply copy.frame.mono
  intro q hq
  have := proc_nat i
  unfold SavedRegion Window at hq
  unfold Direct.HighCopy.outside Window
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execFxActual (fx : Fx x.ram (proc i)) (mt : Matches x y) : Fx y.ram (proc i) := by
  intro u hu
  have := proc_nat i
  refine (mt.mem _ (execContextInput (i := i) (.inr (.inl ?_)))).trans (fx u hu)
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

structure ExecFxCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  call : ExecFxArgs i (view f)
  bp : (view f).regs[5] = 0x123fe90
  bx : (view f).regs[3] = proc i
  info : (view f).regs[15] = 0x123fea8
  saved : Saved f.cpu.external i (memLoad m 0x123fea8 64) (memLoad m 0x123fe60 64)
  frame : Frame (ExecResetKeep i) m f.cpu.external

theorem ExecCleared.storePlan (v : ExecCleared w e sig b i j a m t d) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 11 t d (ExecFxCall w e sig b i j a m) := by
  have sp := v.frame.load (n := 64) execResetSaved
  have proof := execResetStores v.pc v.regs v.entry sp
  have plan := v.toExecKernelVisit.resetLeafPlan hb proof fun h =>
    (h.frame exec_stack.scratch).mono fun _ hp => ⟨hp.stack,hp.outside⟩
  apply plan.weaken
  intro l f out
  obtain ⟨z,call,mt⟩ := out.result
  have saved := call.saved exec_stack.scratch v.zero v.root
  refine ⟨out.toExecKernelVisit,execFxArgs call mt,?_,?_,?_,
    saved.frame (mt.mem.mono fun _ hp => execContextInput (i := i) (.inl hp)),
    v.frame.trans out.frame⟩
  · rw [mt.regs]
    exact (call.regs 5 (by decide) (by decide)).trans v.regs.bp
  · rw [mt.regs]
    exact (call.regs 3 (by decide) (by decide)).trans v.regs.bx
  · rw [mt.regs]
    exact (call.regs 15 (by decide) (by decide)).trans v.info

structure ExecFxReturned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  pc : (view f).pc = 0x20181a
  regs : StackRegs i 0x123fe40 (view f)
  info : (view f).regs[15] = 0x123fea8
  saved : Saved f.cpu.external i (memLoad m 0x123fea8 64) (memLoad m 0x123fe60 64)
  fx : Fx f.cpu.external (proc i)
  frame : Frame (ExecResetKeep i) m f.cpu.external

theorem ExecFxCall.returnPlan (v : ExecFxCall w e sig b i j a m t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) (Direct.HighCopy.cost 512) t d
      (ExecFxReturned w e sig b i j a m) := by
  have code := v.selected.ready.code
  have run := execFxTrack v.call (w := w) hb.1 code v.selected.ready.present
  have plan := v.toExecKernelVisit.resetTrackPlan cut hb run fun h => execFxFrame h
  apply plan.weaken
  intro l f out
  obtain ⟨z,copy,mt⟩ := out.result
  have regs : StackRegs i 0x123fe40 z := ⟨copy.sp,
    (copy.regs 5 (by decide) (by decide)).trans v.bp,
    (copy.regs 3 (by decide) (by decide)).trans v.bx⟩
  refine ⟨out.toExecKernelVisit,mt.pc.trans copy.pc,execActualRegs regs mt,?_,
    (execFxSaved copy v.saved).frame (mt.mem.mono fun _ hp => execContextInput (i := i) (.inl hp)),
    execFxActual (execFxCopied code copy) mt,v.frame.trans out.frame⟩
  rw [mt.regs]
  exact (copy.regs 15 (by decide) (by decide)).trans v.info

theorem ExecVectors.fxPlan (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTick i w e sig)
      ((5 + Direct.Fill.cost 176) + (11 + Direct.HighCopy.cost 512)) t d
      (ExecFxReturned w e sig b i j a d.cpu.external) :=
  (v.clearPlan cut hb).bind fun clear =>
    (clear.storePlan hb).bind fun call => call.returnPlan cut hb

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
