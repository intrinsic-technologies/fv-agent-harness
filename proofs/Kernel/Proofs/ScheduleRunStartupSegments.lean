import Kernel.Proofs.ScheduleRunStartupNull
import Kernel.Proofs.ScheduleRunStartupBase
import Kernel.Proofs.ScheduleRunStartupArgs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState}

structure SegmentBlock (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  keep : KeepsRegs [0,1,2] b.cpu.GPR c.cpu.GPR
  frame : Frame Inputs b.cpu.external c.cpu.external

theorem RegisterSetup.block (p : RegisterSetup w e b c) : SegmentBlock w e b c :=
  ⟨p.ready,p.kernel,p.kept,p.data.debugctl,p.keep,p.frame⟩

theorem Setup.block (p : Setup w e b c) : SegmentBlock w e b c :=
  ⟨p.ready,p.kernel,p.kept,p.debugctl,by rw [p.regs]; exact .refl _ _,
    p.stable.mono fun _ hp => Inputs.stable p.ready.world hp⟩

theorem SegmentBlock.trans (p : SegmentBlock w e a b) (q : SegmentBlock w e b c) :
    SegmentBlock w e a c :=
  ⟨q.ready,q.kernel,p.kept.trans q.kept,q.debugctl.trans p.debugctl,p.keep.trans q.keep,
    p.frame.trans q.frame⟩

theorem SegmentBlock.di (p : SegmentBlock w e b c) : c.cpu.GPR[7] = b.cpu.GPR[7] :=
  p.keep 7 (by decide) (by decide)

structure Selectors (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) :
    Prop extends SegmentBlock w e b c where
  pc : c.cpu.RIP = 0x207504
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : c.cpu.FS = mkNullSeg true
  gs : c.cpu.GS = mkNullSeg true

theorem start_selectors (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074fa) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 5 k b
      (fun _ c => Selectors w e b c) := by
  refine (start_zero (k := k) env h s ip).bind (m := 4) ?_
  rintro j a ⟨p,pc,ax⟩
  apply (start_nulls (k := j) (sig := sig) env p.ready p.kernel pc ax).weaken
  intro _ c q
  exact ⟨p.block.trans q.toSetup.block,q.pc,q.ordinary,q.fs,q.gs⟩

structure Bases (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) :
    Prop extends SegmentBlock w e b c where
  pc : c.cpu.RIP = 0x20751f
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok b.cpu.GPR[7]
  gs : Get_Segment_Base c.cpu.GS = .ok 0

theorem start_bases (env : EnvValid c6iMetalLayout e) (p : Selectors w e b a)
    (low : b.cpu.GPR[7].toNat < 2^47) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 9 k a
      (fun _ c => Bases w e b c) := by
  refine (start_fs_args (k := k) env p.ready p.kernel p.pc
    (by rw [p.di]; exact low)).bind (m := 5) ?_
  rintro j x ⟨args,pc,loc⟩
  have ord : UserAccess.OrdinaryData x.cpu := p.ordinary.transfer args.data.ds args.data.es args.data.fs args.data.gs
  have fs : x.cpu.FS = mkNullSeg true := args.data.fs.trans p.fs
  refine (start_base (k := j) env args.ready args.kernel loc ord fs).bind (m := 4) ?_
  intro l y wr
  have next : y.cpu.RIP = 0x207514 := by rw [wr.pc,pc]; rfl
  have gs : y.cpu.GS = mkNullSeg true := wr.gs.trans (args.data.gs.trans p.gs)
  have read : Get_Segment_Base y.cpu.FS = .ok b.cpu.GPR[7] := by
    have eq : y.cpu.FS = withBase x.cpu.FS a.cpu.GPR[7] := wr.fs
    rw [eq,fs,p.di]
    exact null_base _
  refine (start_gs_args (k := l) env wr.ready wr.kernel next).bind (m := 1) ?_
  rintro n z ⟨prep,atGs,src⟩
  have data : UserAccess.OrdinaryData z.cpu := wr.data.transfer prep.data.ds prep.data.es prep.data.fs prep.data.gs
  have fresh := prep.data.gs.trans gs
  apply (start_base (k := n) (sig := sig) env prep.ready prep.kernel src data fresh).weaken
  intro _ c done
  have pre := (p.toSegmentBlock.trans args.block).trans wr.toSetup.block
  refine ⟨(pre.trans prep.block).trans done.toSetup.block,?_,done.data,?_,?_⟩
  · rw [done.pc,atGs]; rfl
  · have eq : c.cpu.FS = z.cpu.FS := done.fs
    rw [eq,prep.data.fs]
    exact read
  · have eq : c.cpu.GS = withBase z.cpu.GS 0 := done.gs
    rw [eq,fresh]
    exact null_base _

structure SegmentReturn (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  pc : c.cpu.RIP = 0x201fba
  sp : c.cpu.GPR[4] = 0x123ff20
  keep : KeepsRegs [0,1,2,4] b.cpu.GPR c.cpu.GPR
  frame : Frame Inputs b.cpu.external c.cpu.external
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok b.cpu.GPR[7]
  gs : Get_Segment_Base c.cpu.GS = .ok 0

theorem segment_ret (env : EnvValid c6iMetalLayout e) (p : Bases w e b a)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201fba) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 1 k a
      (fun _ c => SegmentReturn w e b c) := by
  have pos := (p.keep 4 (by decide) (by decide)).trans sp
  have stack : Inside Inputs 0x123ff18 8 := by direct_bounds
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201fba := by
    rw [pos]
    exact (p.frame.load (n := 64) stack).trans word
  apply (start_ret_for (sig := sig) (k := k) StartDetail.kernel env p.ready p.kernel ip20751f p.pc
    (by decide) (pos.symm ▸ stack) read (by decide)).weaken
  intro _ c back
  refine ⟨back.ready,back.kernel,p.kept.trans back.kept,back.data.debugctl.trans p.debugctl,
    back.pc,back.sp.trans (by rw [pos]; rfl),?_,
    p.frame.trans (back.stable.mono fun _ hp => Inputs.stable p.ready.world hp),
    p.ordinary.transfer back.data.ds back.data.es back.data.fs back.data.gs,?_,?_⟩
  · refine KeepsRegs.trans (p.keep.mono ?_) (back.keep.mono ?_)
    · simp
    · simp
  · rw [back.data.fs]; exact p.fs
  · rw [back.data.gs]; exact p.gs

theorem start_segments (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074fa) (low : b.cpu.GPR[7].toNat < 2^47)
    (sp : b.cpu.GPR[4] = 0x123ff18) (word : memLoad b.cpu.external 0x123ff18 64 = 0x201fba) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 15 k b
      (fun _ c => SegmentReturn w e b c) := by
  refine (start_selectors (k := k) env h s ip).bind (m := 10) ?_
  intro j a p
  exact (start_bases (k := j) env p low).bind (m := 1) fun q => segment_ret env q sp word

end Kernel.Proofs.Direct.Schedule
