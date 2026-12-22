import Kernel.Proofs.AssemblySliceJoined
import Kernel.Proofs.EgressRunAddress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry
open SlotModel.EgressRun.Filter (Template)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {up : Bool} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem filterConsoleByte (hw : valid w) (hp : Direct.Window 0x62a9c0 22 p) : consoleKeep w p := by
  unfold Direct.Window at hp
  refine ⟨LoaderBoundary.nicRecordStable hw (by unfold Direct.Window; omega),?_,?_,?_⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    omega
  all_goals unfold Direct.Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem filterStartupByte (hp : Direct.Window 0x62a9c0 22 p) : SlotModel.Schedule.StartupBytes p := by
  unfold Direct.Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_,?_,?_⟩
  all_goals simp only [SlotModel.Schedule.offStack,Direct.Window]; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem filterRestoreByte (hp : Direct.Window 0x62a9c0 22 p) : launchBytes p := by
  unfold Direct.Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
  change (¬ Direct.Window 0x123ff50 176 p) ∧ ¬ Direct.Window 0x20d4dc 4 p
  unfold Direct.Window
  omega

theorem Installed.filterFrame (out : Installed w e sig b up i x j y) (hw : valid w) :
    Frame (Direct.Window 0x62a9c0 22) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,hand,_,_,_,_,_,_,_,_,_,_,ret,keep,_⟩ := out
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := ret.via
  have h := hand.console.consoleNic
  refine (h.mono ?_).trans ((keep.mono fun _ => filterConsoleByte hw).trans
    ((start.frame.mono fun _ => filterStartupByte).trans (entry.frame.mono fun _ => filterRestoreByte)))
  intro a hp
  unfold Direct.Window at hp ⊢
  omega

theorem Installed.filterTemplate (out : Installed w e sig b up i x j y) (hw : valid w)
    (src : Template x.cpu.external) : Template y.cpu.external :=
  src.frame (out.filterFrame hw)

theorem roleRingSpan (hand : LoaderBoundary.AtHandoff w e sig b i x j y) :
    Span e sig (RunService.Preserves e sig) i x j y := by
  apply hand.steps.map
  intro k u v o _ h
  have q := h.1.1.1
  exact q.2.1.preserves q.1.2.quiet.2.2 q.2.2

theorem scrubRingSpan (hb : Booted pin w e b)
    (src : LoaderBoundary.ScrubInput w e sig b i x up j y) :
    Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨_,_,h⟩ := src.install
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [← h.start]
    have cfg : (raiseSignal (sig i) (traceWith e sig b i)).nic.cfg.dma =
        c6iMetalLayout.nicDma := (DmaRun.config hb sig i).1
    rw [(raised_fields _ _).1] at cfg
    exact cfg
  refine (h.run.path.fold (fun k z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Span e sig (RunService.Preserves e sig) i x k z) ⟨dma,.zero _ _⟩ ?_).2
  intro l u v o prev edge step
  have safe := Console.Payload.AtScrub.controller step prev.1
  exact ⟨by rw [edge.timing.2.2.1]; exact prev.1,prev.2.snoc edge (safe.1.2.preserves safe.1.1 safe.2)⟩

theorem firstLaunchRingSpan (path : Span e sig (FirstStep w e sig) i x j y) :
    Span e sig (RunService.Preserves e sig) i x j y := by
  apply path.map
  rintro k u v o _ (s | r)
  · have cpu := RunService.QuietCpu.start s.1.1.toStartCheck
    exact cpu.cpu.preserves cpu.empty cpu.register
  · have cpu := return_dma r.1.1
    exact cpu.2.preserves cpu.1 (return_registers r.1.1)

theorem Installed.ringSpan (out : Installed w e sig b up i x j y) (hb : Booted pin w e b) :
    Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨_,_,_,_,hand,_,input,_,_,_,_,ret,_,_,path,_,_⟩ := out
  refine (roleRingSpan hand).trans ((scrubRingSpan hb input).trans
    (Span.trans ?_ (firstLaunchRingSpan path)))
  exact ret.protectedSteps.map fun _ _ _ _ _ h =>
    (Wipe.preserve h.1).1.preserves h.1.tracked.quiet.2.2 (Wipe.preserve h.1).2

end Kernel.Proofs.Direct.Assembly.Slice
