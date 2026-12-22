import Kernel.Proofs.VisitTxSendDescriptor
import Kernel.Proofs.VisitTxSendSafety
import Kernel.Proofs.HighCopyIngressNetRxAnswerTick
import Kernel.Proofs.NanoTimeAssemblyTicks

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

structure Step (p : Nat) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (u v : PlatformState) (o : StepObs) : Prop
    extends NetRun.Send.Checked.Step p w e sig k u v o where
  control : RunControl u
  skip : Registry.PC.skip u
  mx : v.cpu.MXCSR = u.cpu.MXCSR
  log : RunMac.BeforeStore e (raiseSignal (sig k) u)
  rows : SysTransition.NoRowChange u v

theorem Step.answer (s : Step p w e sig k u v o) : RxAnswerTick sig k u v o := by
  have fr : Frame Registry.PC.Journal.kept u.cpu.external v.cpu.external := by
    apply s.frame.mono
    intro q hp
    refine ⟨Registry.PC.Journal.kept_input hp,?_⟩
    unfold Window
    rcases hp with role|file
    · have := Registry.role_below role
      omega
    · have := Registry.file_bounds file
      omega
  exact ⟨⟨.inl (fr.mono fun _ hp => .inl hp),s.skip,fr.mono fun _ hp => .inr hp⟩,
    s.secure.kernel.descriptors,s.mx,fun _ => s.secure.prior⟩

def Cursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h p : Nat) (live : List Ena.RxCompletion)
    (start : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n k u => HighCert.Ready w e u ∧ KernelState u ∧ Kept start u ∧ DataKept start u ∧
    RunService.Active e sig b h live k u ∧
    ∃ x, Route w p n x Q ∧ Direct.HighCert.Matches DmaRun.InputByte x (view u) ∧
      Frame (Resume.StableByte w) x.ram u.cpu.external

theorem normal :
    Resume.Normal e sig (Step p w e sig) (Resume.Eligible sig)
      (Cursor w e sig b h p live u Q) (fun n m => n = m+1) (fun n => n = 0) := by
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
    refine ⟨n,c,o,rfl,edge,
      ⟨⟨.issue step (protects ready.world p) pub,?_,fun hit => other.copy (atSite.symm.trans hit)⟩,
        ctrl,fun hit => other.close (atSite.symm.trans hit),step.mxcsrOf other.mx,?_,?_⟩,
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

theorem pauseStep (hw : valid w) (irq : HighCert.KernelPauseStep w e sig k u v o)
    (other : u.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc)
    (ctrl : RunControl u) (skip : Registry.PC.skip u) : Step p w e sig k u v o :=
  ⟨NetRun.Send.Checked.pauseStep hw irq other,ctrl,skip,irq.slot.mxcsr,
    NicAdmin.Mac.pause irq.slot,.pause hw irq.slot⟩

theorem pauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (Step p w e sig) (Resume.Eligible sig)
      (Cursor w e sig b h p live u Q) (fun n => n = 0) := by
  rintro n i a ⟨ready,state,prior,data,active,x,proof,mt,fr⟩ more go
  have here : inText a.cpu.RIP ∧ a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc ∧
      a.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ ip _ other _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans ip
      rw [atSite]
      exact ⟨site.bytes.1,other.copy,other.close⟩
  obtain ⟨d,c,o,r,t⟩ := handler ready.toReady state.segments here.1 go
  obtain ⟨post,kept,after,res⟩ := HighCert.KernelCode.resume t ready (policy (p := p)) active
  refine ⟨_,c,t.trip.detour ?_ ?_,⟨post,t.kernel state,prior.trans kept,data.trans t.data,after,
    x,proof,mt.trans res,fr.trans t.trip.restore.frame⟩,t.consumes⟩
  · exact pauseStep ready.world ⟨.enter ready t.start (HighCert.phase t),.enter t⟩
      here.2.1 ⟨fun _ => here.1,ready.masked⟩ here.2.2
  · refine pauseStep ready.world ⟨.leave ready t.start (HighCert.phase t),.leave t⟩
      ?_ (NanoTime.Sys.pauseLeaveControl t) ?_
    · rw [t.trip.delivery.rip]
      decide
    · unfold Registry.PC.skip
      rw [t.trip.delivery.rip]
      decide

theorem follow (proof : Route w p n (view u) Q) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e u) (state : KernelState u)
    (active : RunService.Active e sig b h live k u) :
    Resume.PlanCost e sig (Step p w e sig) n k u (fun j v =>
      RunService.Active e sig b h live j v ∧ HighCert.KernelResult DmaRun.InputByte w e u Q v) := by
  have start : Cursor w e sig b h p live u Q n k u :=
    ⟨ready,state,.refl _,.refl _,active,_,proof,.refl _,.refl _⟩
  refine .segment (Inv := Cursor w e sig b h p live u Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start normal (pauses handler)
    id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,after,y,fin,rel,frame⟩
  cases fin with
  | done result => exact ⟨after,post,sc,kept,data,y,result,rel,frame⟩

theorem paidPlan (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e u) (state : KernelState u)
    (active : RunService.Active e sig b h live k u)
    (pc : u.cpu.RIP = 0x209534) (call : Caller x (view u)) (nonzero : regRax u.cpu ≠ 0)
    (tail : Tail p u.cpu.external) :
    Resume.PlanCost e sig (Step p w e sig) 18 k u (PreBell w e sig b h p live x k u) := by
  have test : Route w p 2 (view u)
      (fun z => z.pc = 0x20953d ∧ Caller x z ∧ z.ram = (view u).ram) :=
    .ofDirect (granted call pc nonzero)
  have prep : Route w p 18 (view u) (Prepared p x) := by
    refine test.bind (k := 16) ?_
    rintro y ⟨ip,caller,mem⟩
    exact prepare ip caller (by rw [mem]; exact tail)
  apply (follow prep handler ready state active).history.weaken
  rintro j v ⟨path,len,after,high,kernel,kept,data,z,out,mt,_⟩
  have trace := path.map (Q := HighCert.Trace DmaRun.InputByte (Log p) w e sig)
    (fun _ _ _ _ _ step => step.secure.kernel.trace)
  have frame := path.fold (fun _ r => Frame Untouched u.cpu.external r.cpu.external)
    (.refl _) (fun _ _ _ _ old _ step => old.trans step.frame)
  exact ⟨high,kernel,kept,data,after,(active.copy trace (log_rx p) (log_ctrl p)).2,out.matched mt,frame,
    path.map (fun _ _ _ _ _ step => step.secure),by omega,active⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
