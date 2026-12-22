import Kernel.Proofs.UserCopyNetTxCode
import Kernel.Proofs.UserCopyNetCost
import Kernel.Proofs.VisitTxSendProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
open Direct.SlotModel.NetRun.Send
open Direct.SlotModel.NetRun.Send.Checked (policy)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b u v : PlatformState} {o : StepObs} {k h p n : Nat}
  {live : List Ena.RxCompletion} {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem awayStamp {pc : Addr} {op : Form} (s : StackOnly.CopyRoute.Stamp False pc op) :
    CopyGuard.Away pc := by
  refine ⟨s.copy,?_,?_,?_⟩ <;> intro eq <;> subst pc <;> exact s.extra rfl

def CursorCopy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h p : Nat) (live : List Ena.RxCompletion)
    (start : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n k u => HighCert.Ready w e u ∧ KernelState u ∧ Kept start u ∧ DataKept start u ∧
    RunService.Active e sig b h live k u ∧
    ∃ x, Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.Route w p n x Q ∧ Direct.HighCert.Matches DmaRun.InputByte x (view u) ∧
      Frame (Resume.StableByte w) x.ram u.cpu.external

theorem normalCopy :
    Resume.Normal e sig (CopyGuard.WithSite e sig 0 (Step p w e sig)) (Resume.Eligible sig)
      (CursorCopy w e sig b h p live u Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i a ⟨ready,state,prior,data,active,x,proof,mt,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site pub ip guard other safe cont =>
    have raised := ready.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) a) :=
      fun pending => blocked ⟨pending,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,_,kept,carry⟩ :=
      HighCert.ordinary ready state.segments clear site ip mt guard
    obtain ⟨after,rel,frame⟩ := step.result policy active fr
    have edge := (HighCert.KernelTrace.issue step).edge
    have atSite : a.cpu.RIP = pc := mt.pc.trans ip
    have ctrl : RunControl a := ⟨fun _ => atSite.symm ▸ site.bytes.1,ready.masked⟩
    have away : CopyGuard.Away a.cpu.RIP := atSite.symm ▸ awayStamp other
    refine ⟨n,c,o,rfl,edge,⟨
      ⟨⟨.issue step (protects ready.world p) pub,?_,fun hit => other.copy (atSite.symm.trans hit)⟩,
        ctrl,fun hit => other.close (atSite.symm.trans hit),step.mxcsrOf other.mx,?_,?_⟩,away.2.1,away.site⟩,
      ⟨post,step.kernel state,prior.trans kept,data.trans step.data,after,_,
        cont (reading e sig op i a),rel,frame⟩,carry⟩
    · obtain ⟨_,issued,svc⟩ := step.bus
      have eq := issued.ram
      rw [(raised_fields (sig i) a).2.2.2.2.1] at eq
      have hf := svc.frame
      rw [eq] at hf
      exact (SysTransition.journalFrame _ (safe (reading e sig op i a))).trans
        (hf.mono fun _ hp => (Inputs.stable ready.world hp.1).2)
    · refine before (HighCert.KernelTrace.issue step).trace ?_
      obtain ⟨_,issued,_⟩ := step.bus
      rw [issued.log]
      exact safe (reading e sig op i a)
    · obtain ⟨_,issued,svc⟩ := step.bus
      have eq := issued.ram
      rw [(raised_fields (sig i) a).2.2.2.2.1] at eq
      have hf := svc.frame
      rw [eq] at hf
      refine .issue step.ready.toReady step.clear ?_ ?_
      · exact ((SysTransition.journalFrame _ (safe (reading e sig op i a))).trans
          (hf.mono fun _ hp => (Inputs.stable ready.world hp.1).2)).mono fun _ row =>
            rowUntouched row
      intro q v mem row
      rw [issued.log] at mem
      exact safe (reading e sig op i a) q v mem (rowUntouched row)

theorem pausesCopy (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (CopyGuard.WithSite e sig 0 (Step p w e sig)) (Resume.Eligible sig)
      (CursorCopy w e sig b h p live u Q) (fun n => n = 0) := by
  rintro n i a ⟨ready,state,prior,data,active,x,proof,mt,fr⟩ more go
  have here : inText a.cpu.RIP ∧ CopyGuard.Away a.cpu.RIP ∧
      a.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ ip _ other _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans ip
      rw [atSite]
      exact ⟨site.bytes.1,awayStamp other,other.close⟩
  obtain ⟨d,c,o,r,t⟩ := handler ready.toReady state.segments here.1 go
  obtain ⟨post,kept,after,res⟩ := HighCert.KernelCode.resume t ready (policy (p := p)) active
  refine ⟨_,c,t.trip.detour ?_ ?_,⟨post,t.kernel state,prior.trans kept,data.trans t.data,after,
    x,proof,mt.trans res,fr.trans t.trip.restore.frame⟩,t.consumes⟩
  · exact ⟨pauseStep ready.world ⟨.enter ready t.start (HighCert.phase t),.enter t⟩
      here.2.1.1 ⟨fun _ => here.1,ready.masked⟩ here.2.2,here.2.1.2.1,here.2.1.site⟩
  · have away : CopyGuard.Away d.cpu.RIP := by
      rw [t.trip.delivery.rip]
      unfold CopyGuard.Away
      decide
    refine ⟨pauseStep ready.world ⟨.leave ready t.start (HighCert.phase t),.leave t⟩
      away.1 (NanoTime.Sys.pauseLeaveControl t) ?_,away.2.1,away.site⟩
    unfold Registry.PC.skip
    rw [t.trip.delivery.rip]
    decide

theorem followCopy (proof : Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.Route w p n (view u) Q) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e u) (state : KernelState u)
    (active : RunService.Active e sig b h live k u) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (Step p w e sig)) n k u (fun j v =>
      RunService.Active e sig b h live j v ∧ HighCert.KernelResult DmaRun.InputByte w e u Q v) := by
  have start : CursorCopy w e sig b h p live u Q n k u :=
    ⟨ready,state,.refl _,.refl _,active,_,proof,.refl _,.refl _⟩
  refine .segment (Inv := CursorCopy w e sig b h p live u Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start normalCopy (pausesCopy handler)
    id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,after,y,fin,rel,frame⟩
  cases fin with
  | done result => exact ⟨after,post,sc,kept,data,y,result,rel,frame⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
