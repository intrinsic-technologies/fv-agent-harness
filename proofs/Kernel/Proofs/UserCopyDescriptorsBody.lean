import Kernel.Proofs.UserCopyFsRule
import Kernel.Proofs.VisitDescriptorPipe2PhysicalPlan

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

open Lean Elab Command Kernel.Proofs.Direct.CopyGuard.Caller in
run_cmd liftTermElabM do
  let sub : Kernel.Proofs.CopyReplay.Substitution := ⟨`Kernel.Proofs.CopyPipe,slotRules⟩
  discard <| (visit sub ``Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pairedWeakF).run {}

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
open Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead (BodyCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l m : Nat} {i : Fin 16} {Q : View → Prop}
  {J : Addr → UInt8 → Prop} {R : Resume.Post}

theorem pipe2TrackSegU (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (track : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackUS (CopyGuard.Entry i) w C FsRun.FamilyFiles.VisitStatPath.PhysKeepF (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (TameW w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackUS.trapCodeS (e := e) (sig := sig) (track (C := i ≠ 0) id)
  have planb := followCodeUK (I := fun _ _ => True) (i := l) code (Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun q hp => by
      rcases hp with hp | hp
      · exact PhysKeep.nmi hp
      · have r : 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9c0 + 22 := hp
        rw [InterruptFrame.inside]
        omega) kc.cs (CopyGuard.Caller.trap (Trap.handler he))
  have paired := Kernel.Proofs.CopyPipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pairedWeakF b planb hm root hw slotStores_dma (slotStores_nic hw)
  refine ((CopyGuard.Caller.PlanCost.history paired).map (Q := TameW w e sig b) fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.2.1),i,_,hit.1,hit.2.1,slotStores_dma,slotStores_nic hw,hit.2.2⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical

copy_other_replay Kernel.Proofs.CopyTrack [] in
  Kernel.Proofs.Registry.PC.DescFJournal.Cert
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Count.run
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Count.exhausted
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.pipe_found
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.no_pipe
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.seek_file
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.restore
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.WordCompare.Alloc.Inline.Pipe2.scanFirst
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.WordCompare.Alloc.Inline.Pipe2.scanSecond

fs_handler [
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.callerOutS,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pipe2TrackSeg =>
    Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pipe2TrackSegU
] in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pipe2Body
