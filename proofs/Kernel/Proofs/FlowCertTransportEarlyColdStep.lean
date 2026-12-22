import Kernel.Proofs.FlowCertTransportEarlyColdLog
import Kernel.Proofs.FlowCertTransportEarlySample
import Kernel.Proofs.LoaderBoundaryColdTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open LoaderBoundary
open LoaderBoundary.Direction (Marked)
open EntryRestore.Handoff (StringReady)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {x : View} {i j k n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n _ c => LoaderBoundary.Ready w e c ∧ LoaderBoundary.Kept b c ∧ ∃ x, Log (Early.Site LoaderBoundary.Site) n x Q ∧
    LoaderBoundary.Matches x (view c) ∧ Frame (Resume.StableByte w) x.ram c.cpu.external

theorem normal :
    Resume.Normal e sig (Early.Kept (ColdEvidence.controlled w e sig)) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,kept,x,proof,mt,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.original.stable mt guard
    obtain ⟨c,o,edge,checked,post,res,carry,t,issue,svc⟩ :=
      LoaderBoundary.ordinary (op := op) h clear (atSite.symm ▸ site.original) guard'
    have keep := (LoaderBoundary.Kept.raise a _).trans (issue.kept h.cpu.world svc)
    rw [eq] at issue res
    have ram := issue.ram
    rw [(raised_fields (sig k) a).2.2.2.2.1] at ram
    have tail := svc.frame
    rw [ram] at tail
    have step : PC.Tracked RoleWrites w e sig k a c o :=
      ⟨⟨.inl checked,checked.tracked⟩,.inl (.inl ⟨t,_,issue⟩)⟩
    have skip : PC.skip a := fun bad => site.skip (atSite.symm.trans bad)
    have other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc :=
      fun bad => site.rx (atSite.symm.trans bad)
    have logged : ColdEvidence.controlled w e sig k a c o :=
      ⟨⟨⟨⟨step,Gdt.low h.cpu.world issue svc⟩,skip⟩,
        issue.beforeStore (safe (reading e sig op k a)).1⟩,
        fun _ => atSite.symm ▸ site.original.bytes.1,h.cpu.masked⟩
    have budget : Frame BudgetBytes a.cpu.external c.cpu.external :=
      (SlotModel.SysTransition.journalFrame _ (safe (reading e sig op k a)).2).trans
        (tail.mono fun _ hp => (Direct.Inputs.stable h.cpu.world (BudgetBytes.input hp)).2)
    refine ⟨n,c,o,rfl,edge,⟨⟨logged,skip⟩,other,budget⟩,
      ⟨post,kept.trans keep,_,cont (reading e sig op k a),(mt.apply _).trans res,?_⟩,carry⟩
    exact (Write.pair (z := (op.eval x (reading e sig op k a)).write) fr).trans
      (tail.mono fun _ hp => hp.2)

theorem pauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Early.Kept (ColdEvidence.controlled w e sig))
      (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,kept,x,proof,mt,fr⟩ more go
  have ip : inText a.cpu.RIP ∧ OutsideEntry a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have hit : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨hit.symm ▸ site.original.bytes.1,fun bad => site.skip (hit.symm.trans bad),
        fun bad => site.rx (hit.symm.trans bad)⟩
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip.1
    h.precise h.dma h.bar go
  have same := LoaderBoundary.Matches.ofStable h.cpu.world (Live.resumeMatches trip) trip.trip.restore.frame
  have en : LoaderBoundary.Checked w e sig k a d o := .enter h trip
  have lv : LoaderBoundary.Checked w e sig (k+1) d c r := .leave h trip
  have left : PC.Tracked RoleWrites w e sig k a d o :=
    ⟨⟨.inl en,en.tracked⟩,.inl (.inr (.enter h.toReady trip))⟩
  have right : PC.Tracked RoleWrites w e sig (k+1) d c r :=
    ⟨⟨.inl lv,lv.tracked⟩,.inl (.inr (.leave h.toReady trip))⟩
  have no : PC.skip d := by
    unfold PC.skip
    rw [trip.trip.delivery.rip]
    decide
  have handler : RunControl d := by
    refine ⟨fun _ => ?_,trip.paused.masked⟩
    rw [trip.trip.delivery.rip]
    unfold inText
    decide
  exact ⟨_,c,Early.Kept.detour h.toReady trip ip.2
      ⟨⟨⟨⟨left,Gdt.enter trip⟩,ip.2.1⟩,.enter trip⟩,fun _ => ip.1,h.cpu.masked⟩
      ⟨⟨⟨⟨right,Gdt.leave trip⟩,no⟩,.leave trip⟩,handler⟩,
    ⟨h.resume trip,kept.trans (.resume trip),x,proof,mt.trans same,fr.trans trip.trip.restore.frame⟩,
    trip.consumes⟩

end Kernel.Proofs.Direct.NetRun.Early.Cold
