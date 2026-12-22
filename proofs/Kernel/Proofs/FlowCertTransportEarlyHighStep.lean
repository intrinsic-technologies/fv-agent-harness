import Kernel.Proofs.FlowCertTransportEarlyHighGuard
import Kernel.Proofs.FlowCertTransportEarlySafe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.High
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry
open Kernel.Proofs.Registry.PC.High (Origin Controlled PublicTrack)
open Kernel.Proofs.Registry.PC.High.Guard (RecordedStep)
open LoaderBoundary (KeepsDirection)
open SlotModel.SysTransition (RxSafe entry_rxSafe)
open LoaderBoundary.Direction (Marked Preserves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {D : Addr → Prop} {J L : Addr → UInt8 → Prop}
  {op : Form} {pc : Addr} {x : View} {Q R : View → Prop} {n k : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {a b c : PlatformState}
  {o : StepObs}

def Cursor (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (b : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ a => HighCert.Ready w e a ∧ Frame RoleLoader.Area b.cpu.external a.cpu.external ∧
    ∃ x, Guard w (fun _ => False) J n x Q ∧ HighCert.Matches (fun _ => False) x (view a) ∧
      Frame (Resume.StableByte w) x.ram a.cpu.external

theorem budgetFrame (step : HighCert.Witness D J w e sig i b c o x pc op)
    (safe : ∀ sample, Early.Journal (op.eval x sample).write.journal) :
    Frame BudgetBytes b.cpu.external c.cpu.external := by
  obtain ⟨_,issued,svc⟩ := step.bus
  have fr := svc.frame
  rw [issued.ram,(raised_fields (sig i) b).2.2.2.2.1] at fr
  exact (SlotModel.SysTransition.journalFrame _ (safe (reading e sig op i b)).2).trans
    (fr.mono fun _ hp => (Inputs.stable step.ready.cpu.world (BudgetBytes.input hp)).2)

theorem normalRecorded (safe : HighCert.Protects w J) :
    Resume.Normal e sig (SafeKept (RecordedStep J w e sig)) (Resume.Eligible sig)
      (Cursor J w e b Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,mods,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site rx pub _ ip guard log cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ := HighCert.ordinary h clear site.original ip hx guard
    obtain ⟨mods',rel,frame⟩ := step.result (LoaderBoundary.highPolicy (b := b)) mods fr
    have trace : HighCert.Trace (fun _ => False) J w e sig k a c o := .issue step
    have no : PC.skip a := fun eq => site.skip ((hx.pc.trans ip).symm.trans eq)
    have seen : PC.Tracked J w e sig k a c o := ⟨⟨.inr trace,step.live safe pub⟩,.inr trace⟩
    have other : RxSafe a := entry_rxSafe hx (ip.symm ▸ rx)
    have checked : RecordedStep J w e sig k a c o :=
      ⟨⟨⟨⟨⟨seen,Gdt.high trace⟩,no⟩,PC.High.Guard.beforeStore step (fun s => (log s).1)⟩,
        trace.control⟩,trace⟩
    exact ⟨n,c,o,rfl,trace.edge,⟨⟨checked,no⟩,other,budgetFrame step log⟩,
      ⟨post,mods',_,cont (reading e sig op k a),rel,frame⟩,carry⟩

theorem pausesRecorded (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (SafeKept (RecordedStep J w e sig)) (Resume.Eligible sig)
      (Cursor J w e b Q) (fun n => n = 0) := by
  rintro n k a ⟨h,mods,x,proof,hx,fr⟩ more go
  have no : PC.skip a := fun eq => proof.original.next more (hx.pc.symm.trans eq)
  have ip : inText a.cpu.RIP ∧ RxSafe a := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site rx _ _ hpc _ _ _ =>
      have here : a.cpu.RIP = pc := hx.pc.trans hpc
      exact ⟨here.symm ▸ site.original.bytes.1,entry_rxSafe hx (hpc.symm ▸ rx)⟩
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip.1
    h.precise h.dma h.bar go
  have en : HighCert.Trace (fun _ => False) J w e sig k a d o := .enter h trip
  have lv : HighCert.Trace (fun _ => False) J w e sig (k+1) d c r := .leave h trip
  have first : PC.Tracked J w e sig k a d o := ⟨⟨.inr en,.enter trip⟩,.inr en⟩
  have last : PC.Tracked J w e sig (k+1) d c r := ⟨⟨.inr lv,.leave trip⟩,.inr lv⟩
  have ret : PC.skip d := by
    unfold PC.skip
    rw [trip.trip.delivery.rip]
    decide
  have f := trip.trip.restore.frame
  have resume := LoaderBoundary.Matches.ofStable h.cpu.world (Live.resumeMatches trip) f
  have stay := f.mono (Q := RoleLoader.Area) fun _ hp =>
    LoaderBoundary.Inputs.stable h.cpu.world (.inr hp)
  exact ⟨_,c,SafeKept.detour h.toReady trip no ip.2
      ⟨⟨⟨⟨⟨first,Gdt.enter trip⟩,no⟩,.enter trip⟩,en.control⟩,en⟩
      ⟨⟨⟨⟨⟨last,Gdt.leave trip⟩,ret⟩,.leave trip⟩,lv.control⟩,lv⟩,
    ⟨h.resume trip,mods.trans stay,x,proof,hx.trans (resume.toHigh h.cpu.world f),fr.trans f⟩,
    trip.consumes⟩

end Kernel.Proofs.Direct.NetRun.Early.High
