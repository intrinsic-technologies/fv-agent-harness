import Kernel.Proofs.VisitDescriptorPipe2Seg
import Kernel.Proofs.VisitDescriptorFCerts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.FFresh
open Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh (TameEv TameW)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd EndAtW WideTick)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
open Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead (BodyCode)
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll UsedBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def PhysEv (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => (∃ P, (∀ p, Window 0x62a9c0 22 p → P p) ∧
    Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf P w e sig t x y o) ∨ TameEv w e sig b t x y o

theorem leafRelease {P : Addr → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {t : Nat} {x y : PlatformState} {o : StepObs}
    (s : Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf (fun p => P p ∨ Window 0x62a9c0 22 p) w e sig t x y o) :
    Registry.PC.Avoid.Step P w e sig t x y o :=
  have h := Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.original s
  ⟨h.1.mono fun _ hp => .inl hp,h.2⟩

def Pipe2Tick (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun t x y o => RunGuardCold.Fresh.Pipe2Tick U w e sig b t x y o ∧ PhysEv w e sig b t x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c d : PlatformState} {l l1 l2 t : Nat} {i : Fin 16} {U : Fin 4 → Prop} {o : StepObs}

theorem Pipe2Tick.wide (s : Pipe2Tick U w e sig b t h c o) : WideTick w e sig b t h c o :=
  s.1.wide

structure Pipe2Seg (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (h : PlatformState) (l2 : Nat) (c : PlatformState) : Prop where
  body : Span e sig (Pipe2Tick U w e sig b) l h l2 c
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept h c
  data : SlotModel.DataKept h c
  backing : Direct.HighCert.Backing h.cpu.external c.cpu.external
  tables : UserRun.TableFrame h c
  memory : UserRun.UserMemory h.cpu.external → UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l h → UserRun.Prior sig l2 c
  mx : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR

theorem Pipe2Seg.ofOrig (s : RunGuardCold.Fresh.Pipe2Seg U w e sig b l h l2 c)
    (body : Span e sig (Pipe2Tick U w e sig b) l h l2 c) : Pipe2Seg U w e sig b l h l2 c :=
  ⟨body,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,s.prior,s.mx⟩

theorem Pipe2Seg.ofLeaf
    (hist : Span e sig (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf (fun p => ReleaseP U p ∨ Window 0x62a9c0 22 p) w e sig) l h l2 c)
    (start : SlotModel.Ready w e h) (finish : SlotModel.Ready w e c)
    (kc : SlotModel.KernelState c) (kp : SlotModel.Kept h c) (dk : SlotModel.DataKept h c) :
    Pipe2Seg U w e sig b l h l2 c :=
  Pipe2Seg.ofOrig
    (RunGuardCold.Fresh.Pipe2Seg.ofRelease (hist.map fun _ _ _ _ _ s => leafRelease s)
      start finish kc kp dk)
    (hist.map fun _ _ _ _ _ s => ⟨.inr (leafRelease s),.inl ⟨_,fun _ hp => .inr hp,s⟩⟩)

theorem Pipe2Seg.follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert (VisitDescriptor.PF.ReleaseP U) n x Q) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim FsRecovery.Close.ReleaseP.input fun w => SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩)) (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Pipe2Tick U w e sig b)
    fun _ _ _ _ _ s => ⟨.inr (leafRelease s),.inl ⟨_,fun _ hp => .inr hp,s⟩⟩).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Seg.ofLeaf span rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem Pipe2Seg.followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Registry.PC.Avoid.OtherCert VisitDescriptor.PF.ReleaseAll n x Q) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Registry.PC.Avoid.followOther (sig := sig) (i := l)
    (Widen.input fun _ hp => hp.elim FsRecovery.Close.ReleaseP.input fun w => SlotModel.Workspace.input (.inl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩)) (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Pipe2Tick U w e sig b)
    fun _ _ _ _ _ s => ⟨.inr (RunGuardCold.Fresh.pipe2StepAll (leafRelease s)),.inl ⟨_,fun _ hp => .inr hp,s⟩⟩).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  have orig := RunGuardCold.Fresh.Pipe2Seg.ofRelease (U := U) (b := b)
    (span.map fun _ _ _ _ _ s => RunGuardCold.Fresh.pipe2StepAll (leafRelease s)) rd rd2 kc2 kp2 dk2
  exact ⟨Pipe2Seg.ofOrig orig
    (span.map fun _ _ _ _ _ s => ⟨.inr (RunGuardCold.Fresh.pipe2StepAll (leafRelease s)),.inl ⟨_,fun _ hp => .inr hp,s⟩⟩),
    y,hy,my⟩

theorem Pipe2Seg.widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (TameW w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Pipe2Tick U w e sig b) n l h (fun l2 c => Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) := by
  refine (plan.history.map (Q := Pipe2Tick U w e sig b) fun _ _ _ _ _ t => ⟨.inl t.1,.inr t.2⟩).weaken ?_
  rintro l2 c ⟨span,_,seg,r⟩
  exact ⟨Pipe2Seg.ofOrig (RunGuardCold.Fresh.Pipe2Seg.ofSeg seg)
    (span.map fun _ _ _ _ _ t => ⟨.inl t.1,.inr t.2⟩),r⟩

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.FFresh
