import Kernel.Proofs.ProcessSetupMkdirCopyProof
import Kernel.Proofs.ProcessSetupMkdirFacts
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.VisitClockCallEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.FsRun.Paths (MkdirCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j k l n : Nat} {ip : Addr} {x : View}

theorem issueSlot (ent : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (issued : IssuedCall w e sig b j 1 n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a) :
    Frame (Kernel.Spec.Layout.c6iMetalLayout.slotRange 1).contains (traceWith e sig b j).cpu.external a.cpu.external := by
  have hw := ent.here.boot.1
  refine pre.fold (fun _ d => Frame (Kernel.Spec.Layout.c6iMetalLayout.slotRange 1).contains
    (traceWith e sig b j).cpu.external d.cpu.external) ?_ ?_
  · rw [issued.call.result]
    exact SlotModel.SysTransition.callSlot hw ent.src.user.cpu.conditions.precise e (sig j) n ip 1
  · intro _ _ _ _ prev _ step
    rcases step.dispatch with db | op
    · exact prev.trans (SlotModel.ProcessRun.debug_slots db 1)
    · exact prev.trans ((SlotModel.ClockRow.checkedOutside op).mono (SlotModel.NanoTime.slot_outside hw 1))

theorem kernelSlot (hw : valid w) (path : Span e sig (SlotModel.KernelChecked w e sig) l h k a) :
    Frame (Kernel.Spec.Layout.c6iMetalLayout.slotRange 1).contains h.cpu.external a.cpu.external :=
  path.fold (fun _ d => Frame (Kernel.Spec.Layout.c6iMetalLayout.slotRange 1).contains h.cpu.external d.cpu.external)
    (.refl _) fun _ _ _ _ fr _ step =>
      fr.trans ((SlotModel.ClockRow.checkedOutside step).mono (SlotModel.NanoTime.slot_outside hw 1))

theorem resolverInputs (ent : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (issued : IssuedCall w e sig b j 1 n ip)
    (arg : (traceWith e sig b j).cpu.GPR[7] = 0x10002c0d0)
    (bytes : Source (traceWith e sig b j).cpu.external)
    (ready : SetupReady (traceWith e sig b j))
    (arrival : ProcessFiles.Arrived w e sig b j 1 ip 12 l h)
    (call : MkdirCall 1 (view h).regs (view h).ram x) (mt : Matches x (view a))
    (steps : Span e sig (SlotModel.KernelChecked w e sig) l h k a) :
    (view a).regs[6] = 0x10002c0d0 ∧ Source (view a).ram ∧ Facts (view a).ram := by
  obtain ⟨u,d,pre,src,hist,_,_,_,_,_,v,y,fresh,hd,same⟩ := arrival
  have hw := src.selected.ready.world
  have first := RunGuardCold.Fresh.toEntry fresh hd same
  have endFrame := call.scratch mt
  refine ⟨?_,?_,?_⟩
  · rw [mt.regs,call.user,same.regs]
    exact (hd.args 0).2.1.trans (((fresh.user _ src.origin.regs).2.1).trans arg)
  · have pages : Frame (SlotInit.pages 1) (traceWith e sig b j).cpu.external (view a).ram := by
      intro p hp
      have table := UserState.pages_area 1 p hp
      have inp := Inputs.tables table
      have outer : SlotModel.SysTransition.OutsideCall 1 p :=
        SlotModel.ClockRow.protected_outsideCall (.inl table)
      have keep : ¬ SlotModel.FsRun.FamilyFiles.Scratch p := by
        unfold BootPT.area at table
        unfold SlotModel.FsRun.FamilyFiles.Scratch Window
        omega
      exact (endFrame p ⟨inp,keep⟩).trans ((first p ⟨inp,outer⟩).trans (src.frame p inp))
    have mid := hist.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
    exact bytes.frame (ent.src.user.cpu.ready.slot.image.slots 1) pages
      ((issueSlot ent issued pre).trans (kernelSlot hw (mid.trans steps)))
  · apply (factsAtIssue ready ent.src.resources.tables).frame
    intro p hp
    exact (endFrame p ⟨hp.input,hp.scratch⟩).trans
      ((first p ⟨hp.input,hp.outside⟩).trans (src.frame p hp.input))

end Kernel.Proofs.Direct.ProcessSetup
