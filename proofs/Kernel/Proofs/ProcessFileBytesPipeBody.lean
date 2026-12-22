import Kernel.Proofs.ProcessFileBytesClock
import Kernel.Proofs.ProcessOutsidePipeBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open SlotModel.VisitDescriptor
open ProcessOutside.Pipe (Keep nmi original stack)
open RunGuardCold.Fresh.VisitRead (BodyCode)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l : Nat} {i : Fin 16} {Q : View → Prop}

def Framed (P : Check) : Check := fun k a c o =>
  P k a c o ∧ ProcessOutside.InodeTick k a c o

theorem slotTick {k : Nat} {a c : PlatformState} {o : StepObs}
    (hw : valid w) (hit : BodyCode (i ≠ 0) Keep (SlotModel.UserCopy.Bulk.slotStores true i)
      w e sig k a c o) : ProcessOutside.InodeTick k a c o := by
  have sec := (CodeCheck.control hit).1
  refine ⟨sec.priv.1,ProcessOutside.Pipe.frame hw hit,?_⟩
  have miss : StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have outer := ProcessFiles.poolOutside hw hp
    exact SlotModel.HighCert.ExecValidation.slotOffPool i p v
      (sec.journal mem outer.2 outer.1.1) hp
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  exact fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec)
    (Direct.HighCopy.PoolBacked.off_nic hw))

abbrev Copy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  Framed (Pipe2Physical.TameW w e sig b)

theorem track (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackS w C Keep (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    Resume.PlanCost e sig (Copy w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackS.trapCodeS (e := e) (sig := sig) (cert (C := i ≠ 0) id)
  have plan := followCodeXK (I := fun _ _ => True) (i := l) code (SlotModel.Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p nmi) kc.cs
  have paired := Kernel.Proofs.OutsidePipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pairedWeakF
    b plan hm root hw slotStores_dma (slotStores_nic hw)
  refine (paired.history.map (Q := Copy w e sig b) fun _ _ _ _ _ hit =>
    ⟨⟨.inr (.inr hit.2.1),i,_,original hit.1,hit.2.1,slotStores_dma,slotStores_nic hw,hit.2.2⟩,
      slotTick (i := i) hw hit.1⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

theorem stackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCertX n (view h) Q) :
    Resume.PlanCost e sig (Copy w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) :=
  track (i := i) he hw ready kc hm root fun _ =>
    SlotModel.HighCert.ATrackS.ofStack cert stack

end Kernel.Proofs.Direct.ProcessFileBytes.Pipe

namespace Kernel.Proofs.Direct.ProcessFileBytes.Pipe
open ProcessOutside.Pipe (Release All leaf allOf)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Leaf)
open SlotModel.VisitDescriptor
open RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

abbrev Body (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) := Framed (Pipe2Physical.Pipe2Tick U w e sig b)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {l t : Nat} {U : Fin 4 → Prop} {o : StepObs}

theorem follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Avoid.OtherCert (Release U) n x Q) :
    Resume.PlanCost e sig (Body U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Avoid.followOther (sig := sig) (i := l) ProcessOutside.Pipe.input (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Body U w e sig b) fun _ _ _ _ _ s =>
    ⟨⟨.inr (Pipe2Physical.leafRelease (leaf s)),.inl ⟨_,fun _ hp => .inr hp,fun _ hp => .inl hp,leaf s⟩⟩,
      s.1.1.kernel.priv.1,s.1.1.frame.mono (fun _ hp => .inr hp),
      (SlotModel.ClockRow.checkedOutside s.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside rd.world hp⟩).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Physical.Pipe2Seg.ofLeaf (span.map fun _ _ _ _ _ s => leaf s) rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Avoid.OtherCert All n x Q) :
    Resume.PlanCost e sig (Body U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) :=
  follow he rd kc mt (cert.mono fun _ hp => allOf hp)

theorem widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (Copy w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Body U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) := by
  refine (plan.history.map (Q := Body U w e sig b) fun _ _ _ _ _ s =>
    ⟨⟨.inl s.1.1,.inr s.1.2⟩,s.2⟩).weaken ?_
  rintro l2 c ⟨span,_,seg,r⟩
  exact ⟨Pipe2Physical.Pipe2Seg.ofOrig (RunGuardCold.Fresh.Pipe2Seg.ofSeg seg)
    (span.map fun _ _ _ _ _ s => ⟨.inl s.1.1,.inr s.1.2⟩),r⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Pipe

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

copy_replay Kernel.Proofs.FileBytesPipe [
  Kernel.Proofs.Direct.ProcessOutside.Pipe.Body =>
    Kernel.Proofs.Direct.ProcessFileBytes.Pipe.Body,
  Kernel.Proofs.Direct.ProcessOutside.Pipe.Copy =>
    Kernel.Proofs.Direct.ProcessFileBytes.Pipe.Copy,
  Kernel.Proofs.Direct.ProcessOutside.Pipe.follow =>
    Kernel.Proofs.Direct.ProcessFileBytes.Pipe.follow,
  Kernel.Proofs.Direct.ProcessOutside.Pipe.followAll =>
    Kernel.Proofs.Direct.ProcessFileBytes.Pipe.followAll,
  Kernel.Proofs.Direct.ProcessOutside.Pipe.widen =>
    Kernel.Proofs.Direct.ProcessFileBytes.Pipe.widen,
  Kernel.Proofs.Direct.ProcessOutside.Pipe.track =>
    Kernel.Proofs.Direct.ProcessFileBytes.Pipe.track,
  Kernel.Proofs.Direct.ProcessOutside.Pipe.stackSeg =>
    Kernel.Proofs.Direct.ProcessFileBytes.Pipe.stackSeg
] in Kernel.Proofs.OutsidePipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pipe2Body
