import Kernel.Proofs.ProcessFilePoolDentsCopy

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.FilePoolDents [
  Kernel.Proofs.Direct.ProcessOutside.Dents.Physical =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.Keep,
  Kernel.Proofs.Direct.ProcessOutside.Dents.stack =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.offStack,
  Kernel.Proofs.Direct.ProcessOutside.Dents.low =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.low,
  Kernel.Proofs.Direct.ProcessOutside.Dents.buffer =>
    Kernel.Proofs.Direct.ProcessFilePool.Dents.buffer,
  Kernel.Proofs.Direct.ProcessOutside.Dents.high =>
    Kernel.Proofs.Direct.ProcessFilePool.Dents.high,
  Kernel.Proofs.Direct.ProcessOutside.Dents.Output =>
    Kernel.Proofs.Direct.ProcessFilePool.Dents.Output,
  Kernel.Proofs.Direct.ProcessOutside.Dents.vOutPlanS =>
    Kernel.Proofs.Direct.ProcessFilePool.Dents.vOutPlanS
] in Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsBodyF

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.FilePoolDents.Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  (DentsVisit dentsBodyF)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 850000

theorem dentsFrame {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k : Nat} {o : StepObs}
    (hit : DentsVisit w e sig b k a c o) : Stat.Step k a c o := by
  rcases hit.1 with ordinary | offset | ⟨_,output⟩
  · exact ⟨ordinary.1.1.kernel.priv.1,Image.joinMetadata
      (ordinary.1.1.frame.mono fun _ hp => .inl (.inl (.inr hp)))
      (ordinary.1.1.frame.mono fun _ hp => .inl (.inr hp))⟩
  · exact ⟨offset.1.1.kernel.priv.1,
      offset.1.1.frame.mono fun _ hp => .inl (.inr (tableBytes hp))⟩
  exact output.2

theorem dentsRow (schedule : AnswerSchedule) : Row (fun r => r = 11) := by
  apply checkedRow (number := fun n => n = 11) schedule ProcessOutside.denyPlan
    (fun n eq => by subst n; unfold ProcessFiles.CheckedNumber; decide)
  unfold AllowedRow
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ cap fd ob inode held
  obtain ⟨l,jl,hl,before,k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    entered (num := 11) ent call nr (by decide) part
  have allowed := SlotModel.FsRun.FamilyFiles.allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,pos,run⟩ := dentsBodyF ent.src call pre src hist fresh hd mt allowed rd kc hm
  obtain ⟨r,c,lo,hi,body,atC,en,nb,_⟩ :=
    ProcessSwitch.byUser run (fun hit => (dentsFrame hit).1) rfl (cov.mono hl) hl part.user
  subst c
  have middle : Keeps (traceWith e sig b) l r := by
    obtain ⟨_,_,ticks⟩ := body.traced rfl (cov.mono hl)
    exact keepsOfFrames fun q low high => (dentsFrame (ticks q low high)).2
  have rp := RunGuardCold.Fresh.finishAt ent.src call pre src hist rd kp dk fresh hd mt en
  have after : Keeps (traceWith e sig b) r t :=
    nonblocking schedule ent call (ProcessOutside.Dents.wide ent.src call rp) nb (by omega) hi cov part
  exact before.trans (Keeps.trans middle after (by omega)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
