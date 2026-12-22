import Kernel.Proofs.LoaderBoundaryLive
import Kernel.Proofs.NicBarPlan
import Kernel.Proofs.HighCertPresent
import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.RunEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {a b c d model : PlatformState} {o r : StepObs} {t : BusCpu} {eff : Effect}
  {x y : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Matches.ofStable (hw : valid w) (h : Direct.Matches x y)
    (hf : Frame (Resume.StableByte w) x.ram y.ram) : Matches x y :=
  ⟨h.pc,h.regs,h.flags,hf.mono fun _ => Inputs.stable hw⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Matches.toHigh (hw : valid w) (h : Matches x y)
    (hf : Frame (Resume.StableByte w) x.ram y.ram) : HighCert.Matches (fun _ => False) x y :=
  ⟨h.pc,h.regs,h.flags,hf.mono fun _ hp =>
    HighCert.Support.stable hw hp (fun _ hFalse => hFalse)⟩

structure Kept (b c : PlatformState) : Prop where
  root : c.cpu.CR3 = b.cpu.CR3
  tables : Frame BootPT.used b.cpu.external c.cpu.external
  modules : Frame RoleLoader.Area b.cpu.external c.cpu.external
  dma : FlowCert.DmaBacked b.cpu.external → FlowCert.DmaBacked c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.refl (b : PlatformState) : Kept b b := ⟨rfl,.refl _,.refl _,id⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.trans (f : Kept a b) (g : Kept b c) : Kept a c :=
  ⟨g.root.trans f.root,f.tables.trans g.tables,f.modules.trans g.modules,g.dma ∘ f.dma⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.raise (b : PlatformState) (signal : Option AsyncSignal) :
    Kept b (raiseSignal signal b) := by
  rcases signal with _ | (_ | _) <;> exact ⟨rfl,.refl _,.refl _,id⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Issued.kept (h : Issued e b t eff) (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Kept b c := by
  have f := h.frame
  refine ⟨congrArg (·.CR3) (h.fixed svc),
    (f.mono fun _ => Workspace.tables).trans ?_,
    (f.mono fun _ => Workspace.modules).trans ?_,?_⟩
  · exact (svc.region hw).mono fun _ hp => .inl (.inr (.inl hp.area))
  · exact svc.frame.mono fun _ hp => (Inputs.stable hw (.inr hp)).2
  · intro back p hp
    apply NicBar.servicePresent h.uniform.1 svc.exactStep
    rw [f p (Workspace.device hw (.inl hp))]
    exact back p hp

theorem Kept.resume (trip : Nmi.LiveRoundTrip w e sig i b d c o r) : Kept b c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sys⟩ := trip.trip.restore.resumes
  refine ⟨sys.2.1,(Live.resumeMatches trip).mem.mono fun _ hp => Direct.Inputs.tables hp.area,
    trip.trip.restore.frame.mono fun _ hp => Inputs.stable trip.boundary.world (.inr hp),?_⟩
  intro back p hp
  refine NicBar.presentAfterNmi trip ?_ (back p hp)
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega

theorem Ready.resume (h : Ready w e b) (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Ready w e c :=
  ⟨h.toReady.resume trip,h.present.frame (trip.trip.restore.frame.mono fun _ => Inputs.stable h.cpu.world)⟩

end Kernel.Proofs.Direct.LoaderBoundary
