import Kernel.Proofs.FamilyExecCommitResetPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs proc proc_nat tf tf_nat)
open Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {j l t k n u : Nat} {ip p : Addr} {m : Ram}

theorem ExecStackState.header (v : ExecStackState w e sig b i j a n t d) :
    Frame ExecHeader a.cpu.external d.cpu.external := by
  obtain ⟨_,_,mapped,fr⟩ := v.origin
  exact mapped.header.trans (fr.mono fun _ hp => .inl (.inl hp))

theorem ExecStackState.root (v : ExecStackState w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) :
    memLoad d.cpu.external (proc i + 0x2d8) 64 = c6iMetalLayout.slotPml4 i := by
  change memLoad d.cpu.external (fieldAddr i 728) 64 = _
  refine (v.header.load ?_).trans cut.peers.active.root
  unfold Inside
  rw [field_nat i (by decide : 728 ≤ 912)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨i,by unfold Window; omega⟩)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem execTfRoot (i : Fin 16) :
    Inside (Direct.Fill.outside 0x123fe40 (tf i) 176) (proc i + 0x2d8) 8 := by
  have base := proc_nat i
  have atRoot : (proc i + 0x2d8).toNat = (proc i).toNat + 728 := addr_sum _ 728 (by omega)
  have pos := tf_nat i
  refine ⟨by omega,by omega,?_⟩
  intro q lo hi
  unfold Direct.Fill.outside Direct.Fill.away Window
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execTfInput (hp : Window (tf i).toNat 176 p) : Inputs p := by
  have := tf_nat i
  have := proc_nat i
  unfold Window at hp
  exact .inl (.inl ⟨by omega,by omega⟩)

structure ExecCleared (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  pc : (view f).pc = 0x2017ca
  regs : StackRegs i 0x123fe40 (view f)
  entry : (view f).regs[14] = memLoad m 0x123fea8 64
  info : (view f).regs[15] = 0x123fea8
  zero : Bytes f.cpu.external (tf i).toNat 176 (fun _ => 0)
  root : memLoad f.cpu.external (proc i + 0x2d8) 64 = c6iMetalLayout.slotPml4 i
  frame : Frame (ExecResetKeep i) m f.cpu.external

theorem ExecStackState.fillPlan (v : ExecStackState w e sig b i j a n u c)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecResetCall i (memLoad m 0x123fea8 64) (view c))
    (before : Frame (ExecResetKeep i) m c.cpu.external) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) (Direct.Fill.cost 176) u c
      (ExecCleared w e sig b i j a m) := by
  have plan := v.toExecKernelVisit.resetTrackPlan cut hb call.track fun h =>
    h.frame.mono fun _ hp => hp.fill
  apply plan.weaken
  intro l f visit
  obtain ⟨z,out,mt⟩ := visit.result
  have zero : Bytes z.ram (tf i).toNat 176 (fun _ => 0) := by
    simpa [Direct.Fill.value,call.byte] using out.filled
  have base := proc_nat i
  have pos := tf_nat i
  have root := (out.frame.load (n := 64) (execTfRoot i)).trans (v.root cut)
  have area : Inside Inputs (proc i + 0x2d8) 8 := by
    have atRoot : (proc i + 0x2d8).toNat = (proc i).toNat + 728 := addr_sum _ 728 (by omega)
    exact ⟨by omega,by omega,fun _ lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩
  have regs : StackRegs i 0x123fe40 z := ⟨out.sp,
    (out.regs 5 (by decide) (by decide)).trans call.bp,
    (out.regs 3 (by decide) (by decide)).trans call.bx⟩
  refine ⟨visit.toExecKernelVisit,mt.pc.trans out.pc,execActualRegs regs mt,?_,?_,
    zero.frame mt.mem (by omega) (fun _ hp => execTfInput hp),
    (mt.mem.load area).trans root,before.trans visit.frame⟩
  · rw [mt.regs]
    exact (out.regs 14 (by decide) (by decide)).trans call.userPc
  · rw [mt.regs]
    exact (out.regs 15 (by decide) (by decide)).trans call.info

theorem ExecVectors.clearPlan (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) (5 + Direct.Fill.cost 176) t d
      (ExecCleared w e sig b i j a d.cpu.external) := by
  have proof := execResetCall v.pc v.regs v.elfInfo
  have plan := v.toExecStackState.leafPlan hb proof fun h => by
    rw [h.2]
    exact execStackWrite _ (.inl rfl)
  refine plan.bind ?_
  rintro u c ⟨next,_,z,⟨call,ram⟩,mt⟩
  have fr : Frame (ExecResetKeep i) d.cpu.external z.ram := by
    rw [ram]
    exact execResetPush _ _ _
  exact next.fillPlan cut hb (call.actual mt)
    (fr.trans (mt.mem.mono fun _ hp => ExecResetKeep.input hp))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
