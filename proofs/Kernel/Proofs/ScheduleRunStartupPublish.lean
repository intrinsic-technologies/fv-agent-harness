import Kernel.Proofs.ScheduleRunStartupRoot
import Kernel.Proofs.ScheduleRunStartupSegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {v : Addr} {x y : View} {m : Ram}

def PublishBytes (p : Addr) : Prop :=
  Inputs p ∧ ¬ Window 0x123ff18 8 p ∧ ¬ Window 0x20d1f0 4 p

omit [Kernel.Proofs.NetworkConfig] in
theorem PublishBytes.held {p : Addr} (h : HeldBytes i p) : PublishBytes p := by
  refine ⟨h.input,?_,?_⟩
  · have := h.offStack
    unfold Window
    omega
  · unfold HeldBytes BootPT.area Window at h
    rw [procTF_nat] at h
    unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem publish_outer : Inside PublishBytes 0x123ff48 8 := by
  have rd : Inside Inputs 0x123ff48 8 := by direct_bounds
  refine ⟨rd.1,rd.2.1,fun p lo hi => ⟨rd.2.2 p lo hi,?_,?_⟩⟩
  all_goals
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem publish_owner : Inside PublishBytes 0x20d1f8 4 := by
  refine ⟨fpuOwner.1,fpuOwner.2.1,fun p lo hi => ⟨(fpuOwner.2.2 p lo hi).input,?_,?_⟩⟩
  all_goals
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega

structure PreparedSegments (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (v : Addr)
    (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept b c
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  pc : c.cpu.RIP = 0x201fba
  sp : c.cpu.GPR[4] = 0x123ff20
  saved : Locals i c.cpu.GPR
  frame : Frame PublishBytes b.cpu.external c.cpu.external
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok v
  gs : Get_Segment_Base c.cpu.GS = .ok 0

theorem Locals.afterSegments (h : Locals i a.cpu.GPR)
    (back : SegmentReturn w e a c) : Locals i c.cpu.GPR :=
  ⟨(back.keep 3 (by decide) (by decide)).trans h.tf,
    (back.keep 12 (by decide) (by decide)).trans h.off,
    (back.keep 14 (by decide) (by decide)).trans h.idx⟩

theorem start_segment_call (env : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x201fad) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (fs : memLoad b.cpu.external (fieldAddr i 736) 64 = v)
    (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 17 k b
      (fun _ c => PreparedSegments w e i v b c) := by
  have cert := Registry.PC.Checked.SlotModel.Schedule.segments_call (x := view b) pc sp saved fs
  refine (detailed_block (Registry.PC.followKernel (i := k) (kernelHandler env)
    h s cert (.refl _))).bind (m := 15) ?_
  rintro j a ⟨ha,sa,ka,da,y,call,mt⟩
  have pos : a.cpu.GPR[4] = 0x123ff18 := (congrArg (·[4]) mt.regs).trans call.sp
  have arg : a.cpu.GPR[7] = v := (congrArg (·[7]) mt.regs).trans call.src
  have rd : Inside Inputs 0x123ff18 8 := by direct_bounds
  have word := (mt.mem.load (n := 64) rd).trans call.word
  have regs : a.cpu.GPR = y.regs := mt.regs
  have locals : Locals i a.cpu.GPR := regs.symm ▸ call.saved
  apply (start_segments (sig := sig) (k := j) env ha sa (mt.pc.trans call.pc)
    (by rw [arg]; exact low) pos word).weaken
  intro _ c back
  refine ⟨back.ready,back.kernel,ka.trans back.kept,back.debugctl.trans da.debugctl,
    back.pc,back.sp,locals.afterSegments back,?_,back.ordinary,back.fs.trans (by rw [arg]),back.gs⟩
  exact (call.frame.mono fun _ hp => hp.2.1).trans
    ((mt.mem.trans back.frame).mono fun _ hp => hp.1)

structure Published (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (v : Addr)
    (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept b c
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  atRestore : AtRestore i c.cpu.external (view c)
  frame : Frame PublishBytes b.cpu.external c.cpu.external
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok v
  gs : Get_Segment_Base c.cpu.GS = .ok 0

omit [Kernel.Proofs.NetworkConfig] in
theorem AtRestore.matched (h : AtRestore i m x) (mt : Matches x y) :
    AtRestore i y.ram y := by
  have mem := mt.mem
  rw [h.ram] at mem
  have rd := currentSlot.mono fun _ hp => hp.input
  refine ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],mt.regs.symm ▸ h.saved,rfl,
    (mem.load (n := 32) rd).trans h.active,?_⟩
  exact (mem.load (n := 32) (fpuOwner.mono fun _ hp => hp.input)).trans h.owned

omit [Kernel.Proofs.NetworkConfig] in
theorem publish_frame (h : AtRestore i (setCurrent m i) x) (mt : Matches x y) :
    Frame PublishBytes m y.ram := by
  have mem := mt.mem
  rw [h.ram] at mem
  refine Frame.trans ?_ (mem.mono fun _ hp => hp.1)
  unfold setCurrent
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.2.2 ⟨lo,hi⟩

theorem start_publish (env : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x201fad) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (fs : memLoad b.cpu.external (fieldAddr i 736) 64 = v) (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 18 k b
      (fun _ c => Published w e i v b c) := by
  refine (start_segment_call (k := k) env h s pc sp saved fs low).bind (m := 1) ?_
  intro j a p
  have old : owner a.cpu.external = (slotNum i).setWidth 32 :=
    (p.frame.load (n := 32) publish_owner).trans owned
  have cert := Registry.PC.Checked.SlotModel.Schedule.write_current (x := view a) p.pc p.sp p.saved old
  apply (detailed_block (Registry.PC.followKernel (i := j) (kernelHandler env)
    p.ready p.kernel cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,kc,dc,y,q,mt⟩
  exact ⟨hc,sc,p.kept.trans kc,dc.debugctl.trans p.debugctl,q.matched mt,
    p.frame.trans (publish_frame q mt),p.ordinary.transfer dc.ds dc.es dc.fs dc.gs,
    by rw [dc.fs]; exact p.fs,by rw [dc.gs]; exact p.gs⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
