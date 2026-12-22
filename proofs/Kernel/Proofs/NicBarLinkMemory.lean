import Kernel.Proofs.NicBarLinkSetup
import Kernel.Proofs.NicBarDrainDispatch
import Kernel.Proofs.NanoTimeFrequency
import Kernel.Proofs.NicBarLinkClock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open EntryRestore.Nic.Link (Output)
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def protectedByte (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window 0x62a9dc 4 p ∧ ¬ Window 0x123fe78 24 p ∧
    ¬ Window 0x123ff58 8 p ∧ ¬ Window 0x123ffa4 4 p

structure Part (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  frame : Frame (protectedByte w) x.cpu.external y.cpu.external
  string : StringStep x y
  path : Span e sig (NicExec.Quiet w e sig) i x j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k n : Nat} {r : Regs} {pc : Addr} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedByte.tables (hw : valid w) {p : Addr} (atP : BootPT.area p) :
    protectedByte w p := by
  refine ⟨Inputs.stable hw (Inputs.tables atP),?_⟩
  unfold BootPT.area at atP
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedByte.counters (hw : valid w) {p : Addr} (atP : RunService.CounterBytes p) :
    protectedByte w p := by
  refine ⟨Inputs.stable hw (RunService.counter_input atP),?_⟩
  unfold RunService.CounterBytes Window at atP
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedByte.data (hw : valid w) {p : Addr} (atP : inData p) :
    protectedByte w p := by
  refine ⟨Inputs.stable hw (by grind [Inputs]),?_⟩
  unfold inData at atP
  unfold Window
  omega

theorem Part.trans (left : Part w e sig i x k z) (right : Part w e sig k z j y) :
    Part w e sig i x j y :=
  ⟨right.ready,left.frame.trans right.frame,left.string.trans right.string,
    left.path.trans right.path⟩

theorem Part.clock (call : LinkClock.Called w e sig pc i x j y) : Part w e sig i x j y :=
  ⟨call.ready,call.frame.mono (fun _ hp => ⟨hp.1,hp.2.2.1⟩),call.string,call.path⟩

theorem Part.frequency (part : Part w e sig i x j y) :
    NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external :=
  NanoTime.freq_frame (part.frame.mono fun _ => protectedByte.data part.ready.cpu.world)

theorem Part.rx (part : Part w e sig i x j y) (rx : RunService.BootRx e sig b i x) :
    RunService.BootRx e sig b j y :=
  rx.quiet part.path (part.frame.mono fun _ => protectedByte.counters part.ready.cpu.world)

omit [Kernel.Proofs.NetworkConfig] in
theorem resultFrame (w : InitialWorld) (m : Ram) : Frame (protectedByte w) m (resultRam m) :=
  Frame.afterWrite m 0x62a9dc 4#32 (.refl _) (by decide) fun _ hp lo hi => hp.2.1 ⟨lo,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem setupFrame (w : InitialWorld) (v : View) : Frame (protectedByte w) v.ram (setupRam v) := by
  have time : Frame (protectedByte w) v.ram (memStore v.ram 0x123ff58 v.regs[0]) :=
    Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.2.2.2.1 ⟨lo,hi⟩
  exact Frame.afterWrite _ 0x123ffa4 0#32 time (by decide) fun _ hp lo hi => hp.2.2.2.2 ⟨lo,hi⟩

theorem runPart (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (cert : Guard n (view x) (Output pc r m)) (mem : Frame (protectedByte w) x.cpu.external m) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) n i x
      (fun j y => Part w e sig i x j y ∧ y.cpu.RIP = pc ∧ y.cpu.GPR = r ∧
        Frame (Resume.StableByte w) m y.cpu.external) := by
  have plan := StringStep.guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).weaken
  rintro j y ⟨path,_,str,post,u,⟨rip,regs,ram⟩,mt,fr⟩
  rw [ram] at fr
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  have frame := mem.trans (fr.mono fun _ hp => hp.1)
  have tb := frame.mono (Q := BootPT.area) (fun _ => protectedByte.tables ready.cpu.world)
  exact ⟨⟨NicAdmin.ready_quiet ready post quiet tb,frame,str,quiet⟩,
    mt.pc.trans rip,mt.regs.trans regs,fr⟩

end Kernel.Proofs.Direct.NicBar.LinkPoll
