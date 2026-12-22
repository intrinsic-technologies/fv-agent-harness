import Kernel.Proofs.ProcessFileBytesQueries
import Kernel.Proofs.ProcessOutsideDents
import Kernel.Proofs.ProcessOutsideDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (DentsVisit dentsBodyF)
open ProcessOutside (InodeTick)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 850000

theorem dentsFrame {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k : Nat} {o : StepObs} (hw : valid w)
    (hit : DentsVisit w e sig b k a c o) : InodeTick k a c o := by
  rcases hit.1 with ordinary | offset | ⟨i,output⟩
  · have step := ordinary.1.1.kernel
    exact ⟨step.priv.1,ordinary.1.1.frame.mono (fun _ hp => .inl (.inr hp)),
      (SlotModel.ClockRow.checkedOutside step).mono (fun _ hp => ProcessFiles.poolOutside hw hp)⟩
  · have step := offset.1.1.kernel
    exact ⟨step.priv.1,offset.1.1.frame.mono (fun _ hp => .inl (.inr (.inl hp))),
      (SlotModel.ClockRow.checkedOutside step).mono (fun _ hp => ProcessFiles.poolOutside hw hp)⟩
  have copy := output.1.1
  exact ⟨copy.1.1.1.priv.1,output.2,
    slotPool (D := fun _ => False) (i := i) (e := e) (sig := sig) (k := k) (o := o) hw
       ⟨copy.1.1.1,copy.1.1.2.1.1.1⟩⟩

theorem dentsRow (resume : ResumeAnswer) : NonWriteRow (fun r => r = 11) := by
  intro w e sig b j i n ip t ent call num cov adj
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · have checked : ProcessFiles.CheckedNumber (ProcessView.nr (traceWith e sig b) j) := by
      rw [num]
      unfold ProcessFiles.CheckedNumber
      decide
    exact filePlan resume ent cov adj (ProcessOutside.denyWithPeers ent call checked cap)
  apply quietHandler (num := 11) resume ent call num (by decide) cov adj
  rintro l h ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩
  have allowed := SlotModel.FsRun.FamilyFiles.allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,pos,run⟩ := dentsBodyF ent.src call pre src hist fresh hd mt allowed rd kc hm
  refine ⟨cost,pos,(run.map (Q := InodeTick) (fun _ _ _ _ _ hit =>
    dentsFrame rd.world hit)).weaken ?_⟩
  rintro r d ⟨en,nb,_⟩
  have rp := RunGuardCold.Fresh.finishAt ent.src call pre src hist rd kp dk fresh hd mt en
  exact ⟨ProcessOutside.Dents.wide ent.src call rp,nb⟩

end Kernel.Proofs.Direct.ProcessFileBytes
