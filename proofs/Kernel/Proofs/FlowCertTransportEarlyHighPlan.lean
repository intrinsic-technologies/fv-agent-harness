import Kernel.Proofs.FlowCertTransportEarlyHighStep
import Kernel.Proofs.FlowCertTransportEarlyColdSafe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.High
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry
open Kernel.Proofs.Registry.PC.High (Origin Controlled PublicTrack)
open Kernel.Proofs.Registry.PC.High.Guard (RecordedStep)
open LoaderBoundary (KeepsDirection)
open LoaderBoundary.Direction (Marked Preserves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {D : Addr → Prop} {J L : Addr → UInt8 → Prop}
  {op : Form} {pc : Addr} {x : View} {Q R : View → Prop} {n k : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {a b c : PlatformState}
  {o : StepObs}

theorem followRecorded (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (SafeKept (RecordedStep J w e sig)) n i b
      (fun _ c => LoaderBoundary.Joined w e b Q c) := by
  have start : Cursor J w e b Q n i b :=
    ⟨h.toHigh,.refl _,x,proof,mt.toHigh h.cpu.world fr,fr⟩
  refine .segment (Inv := Cursor J w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normalRecorded safe)
    (pausesRecorded he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,f,y,fin,my,hy⟩
  cases fin with
  | done result => exact ⟨h.afterHigh f post,f,y,result,.ofStable h.cpu.world my.direct hy,hy⟩

theorem followChecked (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (SafeKept (Controlled J w e sig)) n i b
      (fun _ c => LoaderBoundary.Joined w e b Q c) :=
  (followRecorded (sig := sig) (i := i) he h proof mt fr safe).map fun _ _ _ _ _ step => step.relabel step.logged.1.1

theorem followFramed {P : Addr → Prop}
    (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) (keep : ∀ p, P p → ¬ Workspace p ∧ ∀ v, ¬ J p v)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.PlanCost e sig (SafeKept (Controlled J w e sig)) n i b
      (fun _ c => LoaderBoundary.Joined w e b
        (fun y => KeepsDirection x Q y ∧ Frame P x.ram y.ram) c) := by
  have plan := followRecorded (sig := sig) (i := i) he h proof.direction mt fr safe
  apply (plan.history.map (Q := SafeKept (Controlled J w e sig)) (fun _ _ _ _ _ step => step.relabel step.logged.1.1)).weaken
  rintro _ c ⟨span,_,linked,area,y,result,my,hy⟩
  have real := span.fold (fun _ z => Frame P b.cpu.external z.cpu.external) (.refl _)
    fun _ _ _ _ prev _ step => prev.trans (step.logged.1.2.frameOutside keep stable)
  refine ⟨linked,area,y,⟨result,?_⟩,my,hy⟩
  intro p hp
  exact (hy p (stable p hp)).symm.trans ((real p hp).trans (fr p (stable p hp)))

theorem followControlled (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (SafeKept (Controlled J w e sig)) n i b
      (fun _ c => LoaderBoundary.Joined w e b (KeepsDirection x Q) c) :=
  followChecked he h proof.direction mt fr safe

theorem arrive (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (strings : EntryRestore.Handoff.StringReady b)
    (proof : Guard w (fun _ => False) LoaderBoundary.RoleWrites n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (SafeKept (LoaderBoundary.ColdEvidence.controlled w e sig)) n i b
      (fun _ c => LoaderBoundary.Arrival w e b Q c) :=
  Cold.finishSafe strings mt (followControlled he h proof mt fr (LoaderBoundary.RoleWrites.safe h.cpu.world))

end Kernel.Proofs.Direct.NetRun.Early.High
