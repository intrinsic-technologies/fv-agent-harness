import Kernel.Proofs.RunServiceScheduled
import Kernel.Proofs.NicExecAdmin

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a b c d : PlatformState}
  {i j k l : Nat} {m n : Ram} {p : Addr} {o : StepObs}

structure Counters (m : Ram) : Prop where
  txHead : memLoad m 0x62a9e4 16 = 0
  txTail : memLoad m 0x62a9e6 16 = 0
  rxHead : memLoad m 0x62a9e8 16 = 0
  rxTail : memLoad m 0x62a9ea 16 = 0

theorem Fresh.counters (h : Fresh m) : Counters m :=
  ⟨h.read rfl (by decide) (by decide),h.read rfl (by decide) (by decide),
    h.read rfl (by decide) (by decide),h.read rfl (by decide) (by decide)⟩

theorem Counters.frame (h : Counters m) (fr : Frame (Window 0x62a9e4 8) m n) : Counters n := by
  have area : Inside (Window 0x62a9e4 8) 0x62a9e4 8 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (a := 0x62a9e4) (n := 16) (area.sub 0 2 (by decide))).trans h.txHead,
    (fr.load (a := 0x62a9e6) (n := 16) (area.sub 2 2 (by decide))).trans h.txTail,
    (fr.load (a := 0x62a9e8) (n := 16) (area.sub 4 2 (by decide))).trans h.rxHead,
    (fr.load (a := 0x62a9ea) (n := 16) (area.sub 6 2 (by decide))).trans h.rxTail⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedOfWorkspace (hw : valid w) (hp : Workspace p) : NicAdmin.Protected w p :=
  ⟨Inputs.stable hw (.inl hp),fun hit => Workspace.device hw hit hp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem counterProtected (hw : valid w) (hp : Window 0x62a9e4 8 p) :
    NicAdmin.Protected w p := by
  apply protectedOfWorkspace hw
  unfold Window at hp
  left
  omega

theorem barProtected (step : NicBar.Checked w e sig i b c o) :
    Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external := by
  rcases step with irq | ⟨_,_,_,ret⟩
  · cases irq with
    | enter _ trip =>
      have save := Nmi.enter_frame e (raiseSignal (sig i) b)
      rw [(raised_fields (sig i) b).2.2.2.2.1] at save
      exact (save.mono fun _ hp => hp.1.1).trans (trip.enter.frame.mono fun _ hp => hp.1.2)
    | @leave k x _ _ _ _ trip =>
      have ret : (Nmi.restoreCpu e sig k x b).external.ram = b.cpu.external :=
        (raised_fields (sig (k+1)) b).2.2.2.2.1
      have frame := trip.leave.frame
      rw [ret] at frame
      exact frame.mono fun _ hp => hp.1.2
  · exact ret.frame.mono fun _ hp => hp.2

theorem barThrough (path : Span e sig (NicBar.Checked w e sig) i b j c) :
    Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external :=
  path.fold (fun _ x => Frame (NicAdmin.Protected w) b.cpu.external x.cpu.external)
    (.refl _) (fun _ _ _ _ old _ step => old.trans (barProtected step))

theorem Start.counters (h : Start w e b) (pre : BeforeBar w e b d)
    (bar : Span e sig (NicBar.Checked w e sig) k d j c) : Counters c.cpu.external := by
  apply h.fresh.counters.frame
  refine Frame.trans (pre.frame.mono ?_) ((barThrough bar).mono fun _ hp =>
    counterProtected h.live.cpu.world hp)
  intro p hp
  refine ⟨(counterProtected h.live.cpu.world hp).1,?_⟩
  unfold Window at hp
  unfold OffSetup Window
  omega

theorem AdminStart.counters (out : AdminStart w e sig i b j c) (start : Counters b.cpu.external) :
    Counters c.cpu.external := by
  apply start.frame
  apply out.frame.mono
  intro p hp
  refine ⟨counterProtected out.ready.cpu.world hp,?_,?_⟩ <;> unfold Window at * <;> omega

theorem AdminHistory.callSilent (h : AdminHistory w e sig i b k a l d j c) :
    Span e sig NicAdmin.Silent l d j c :=
  (NicAdmin.ResetPhase.quiet_span (r := .released) h.configured.dev h.programmed.ready.dma
    (h.call.map fun _ _ _ _ _ q => q.1)).2.2.2

end Kernel.Proofs.Direct.NicExec
