import Kernel.Proofs.ChildAllocCerts
import Kernel.Proofs.ChildAllocTrack

variable {callerSlot : Fin 16} [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Widen Leaf)
open SlotModel.VisitDescriptor
open SlotModel.FsRecovery.Close (ReleaseP)
open CopyGuard.Caller (SlotCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
fs_handler [] in
  Kernel.Proofs.Direct.ChildAlloc.Certs.frontA
  Kernel.Proofs.Direct.ChildAlloc.Certs.flagsBad
  Kernel.Proofs.Direct.ChildAlloc.Certs.scansA
  Kernel.Proofs.Direct.ChildAlloc.Certs.callA
  Kernel.Proofs.Direct.ChildAlloc.Certs.installsA

def Tick (U : Fin 16 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t a c o => Pipe2Physical.Pipe2Tick (boot U) w e sig b t a c o ∧
    ∀ p, U p → Frame (FullRow p) a.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h a c : PlatformState} {l t : Nat} {U : Fin 16 → Prop} {o : StepObs}

private theorem project
    (hit : Registry.PC.Avoid.OtherStep (Certs.ReleaseP U) w e sig t a c o) :
    Leaf (fun p => ReleaseP (boot U) p ∨ Window 0x62a9c0 22 p) w e sig t a c o := by
  have sub : ∀ p, PF.ReleaseP (boot U) p → Certs.ReleaseP U p := by
    rintro p ((r | f) | pas)
    · exact .inl (.inl (.inl r))
    · exact .inl (.inr f)
    · exact .inr pas
  refine ⟨⟨?_, hit.1.2⟩, hit.2⟩
  first
    | exact hit.1.1.mono sub
    | exact ⟨hit.1.1.kernel, hit.1.1.safe, hit.1.1.frame.mono sub, hit.1.1.mxcsr, hit.1.1.control⟩

theorem ofLeaf (hit : Registry.PC.Avoid.OtherStep (Certs.ReleaseP U) w e sig t a c o) :
    Tick U w e sig b t a c o := by
  have old := project hit
  refine ⟨⟨.inr (Pipe2Physical.leafRelease old), .inl ?_⟩, ?_⟩
  · first
      | exact ⟨_, fun _ hp => .inr hp, fun _ hp => .inl hp, old⟩
      | exact ⟨_, fun _ hp => .inr hp, old⟩
  · intro p hp
    exact hit.1.1.frame.mono fun q hq => .inl (.inl (.inr ⟨p,hp,hq⟩))

omit [Kernel.Proofs.NetworkConfig] in
private theorem protectedInput (q : Addr) (hq : Certs.ReleaseP U q) : Inputs q := by
  rcases Certs.kept hq with (j | f) | pas
  · exact Registry.PC.Journal.kept_input j
  · unfold Window at f
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  · exact pas.input

theorem follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : CopyGuard.OtherCert (Certs.ReleaseP U) n x Q) :
    SlotCost callerSlot e sig (Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg (boot U) w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := CopyGuard.Fs.follow (callerSlot := callerSlot) (sig := sig) (i := l)
    protectedInput (SlotModel.kernelHandler he) rd kc cert mt
  refine ((CopyGuard.Caller.PlanCost.history plan).map (Q := Tick U w e sig b)
    fun _ _ _ _ _ s => ofLeaf s).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Physical.Pipe2Seg.ofLeaf (span.map fun _ _ _ _ _ s => project s) rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : CopyGuard.OtherCert Certs.ReleaseAll n x Q) :
    SlotCost callerSlot e sig (Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg (boot U) w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) :=
  follow he rd kc mt (cert.mono fun _ hp => Certs.ReleaseAll.of hp)

theorem widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : SlotCost callerSlot e sig (Tame w e sig b) n l h
      (fun l2 c => RunGuardCold.Fresh.SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    SlotCost callerSlot e sig (Tick U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg (boot U) w e sig b l h l2 c ∧ R l2 c) := by
  refine ((CopyGuard.Caller.PlanCost.history plan).map (Q := Tick U w e sig b)
    fun _ _ _ _ _ hit =>
      ⟨⟨.inl hit.1.1,.inr hit.1.2⟩,fun _ _ => hit.2.mono (fun _ hp => FullRow.area hp)⟩).weaken ?_
  rintro l2 c ⟨span,_,seg,r⟩
  exact ⟨Pipe2Physical.Pipe2Seg.ofOrig (RunGuardCold.Fresh.Pipe2Seg.ofSeg seg)
    (span.map fun _ _ _ _ _ hit => ⟨.inl hit.1.1,.inr hit.1.2⟩),r⟩

end Kernel.Proofs.Direct.ChildAlloc
