import Kernel.Proofs.LoaderBoundaryFramed
import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.LoaderBoundaryLogRules
import Kernel.Proofs.RegistryGdtTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {x : View} {i j n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

def ColdStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k u v o => LoaderStep w e sig k u v o ∧ RunMac.BeforeStore e (raiseSignal (sig k) u)

theorem ColdStep.quiet {o : StepObs} (s : ColdStep w e sig i b c o) :
    RunMac.BeforeStore e (raiseSignal (sig i) b) ∧ o.mmioWrites = [] :=
  ⟨s.2,s.1.1.1.1.2.quiet.2.2⟩

def ColdEvidence (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k u v o => PC.framed (PC.Tracked RoleWrites w e sig) k u v o ∧
    RunMac.BeforeStore e (raiseSignal (sig k) u)

abbrev ControlledCold (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ColdStep w e sig k a c o ∧ RunControl a

theorem ColdEvidence.step (hw : valid w) {o : StepObs} (s : ColdEvidence w e sig i b c o) :
    ColdStep w e sig i b c o :=
  ⟨⟨⟨pcDma hw s.1.1.1,s.1.1.2⟩,s.1.2⟩,s.2⟩

theorem arriveCold (strings : StringReady b) (mt : Matches x (view b))
    (es : c.cpu.ES = b.cpu.ES) (after : Joined w e b (KeepsDirection x Q) c) :
    Arrival w e b Q c := by
  obtain ⟨linked,area,y,⟨post,df⟩,matchY,fr⟩ := after
  have same : dfBit c.cpu.RFLAGS = dfBit b.cpu.RFLAGS :=
    (congrArg dfBit matchY.flags).trans (df.trans (congrArg dfBit mt.flags).symm)
  exact ⟨⟨linked,area,y,post,matchY,fr⟩,strings.transfer es same⟩

namespace Direction
abbrev LowGuard := LogCert (PC.Site (Marked LoaderBoundary.Site))

omit [Kernel.Proofs.NetworkConfig] in
theorem LowGuard.ofDirect (h : Guard n x Q) : LowGuard n x Q := by
  induction h with
  | done result => exact .done result
  | issue site ip g safe _ ih =>
    exact .issue (Checked.LoaderBoundary.Site.ofDirect site) ip g safe ih

omit [Kernel.Proofs.NetworkConfig] in
theorem LowGuard.keep (h : LowGuard n x Q) :
    LogCert (PC.Site LoaderBoundary.Site) n x (KeepsDirection x Q) := by
  induction h with
  | done result => exact .done ⟨result,rfl⟩
  | issue site ip g safe _ ih =>
    refine .issue ⟨site.original.1,site.skip⟩ ip g safe ?_
    intro s
    exact (ih s).weaken fun _ out => ⟨out.1,out.2.trans (site.original.2 _ s)⟩
end Direction

def ColdCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ Kept b c ∧ ∃ x, LogCert (PC.Site Site) n x Q ∧
    Matches x (view c) ∧ Frame (Resume.StableByte w) x.ram c.cpu.external

theorem coldNormal :
    Resume.Normal e sig (ColdEvidence w e sig) (Resume.Eligible sig) (ColdCursor w e b Q)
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
      ordinary (op := op) h clear (atSite.symm ▸ site.original) guard'
    have keep := (Kept.raise a _).trans (issue.kept h.cpu.world svc)
    rw [eq] at issue res
    have ram := issue.ram
    rw [(raised_fields (sig k) a).2.2.2.2.1] at ram
    have tail := svc.frame
    rw [ram] at tail
    have step : PC.Tracked RoleWrites w e sig k a c o :=
      ⟨⟨.inl checked,checked.tracked⟩,.inl (.inl ⟨t,_,issue⟩)⟩
    refine ⟨n,c,o,rfl,edge,⟨⟨⟨step,Gdt.low h.cpu.world issue svc⟩,
      fun bad => site.skip (atSite.symm.trans bad)⟩,issue.beforeStore (safe (reading e sig op k a))⟩,
      ⟨post,kept.trans keep,_,cont (reading e sig op k a),(mt.apply _).trans res,?_⟩,carry⟩
    exact (Write.pair (z := (op.eval x (reading e sig op k a)).write) fr).trans
      (tail.mono fun _ hp => hp.2)

theorem coldNormalControlled :
    Resume.Normal e sig (fun k a c o => ColdEvidence w e sig k a c o ∧ RunControl a)
      (Resume.Eligible sig) (ColdCursor w e b Q) (fun n m => n = m+1) (fun n => n = 0) := by
  intro n k a start more blocked
  obtain ⟨m,c,o,down,edge,step,post,carry⟩ := coldNormal start more blocked
  obtain ⟨h,_,x,proof,mt,_⟩ := start
  refine ⟨m,c,o,down,edge,⟨step,fun _ => ?_,h.cpu.masked⟩,post,carry⟩
  cases proof with
  | done => exact (more rfl).elim
  | @issue _ _ _ pc _ site ip _ _ _ =>
    have hit : a.cpu.RIP = pc := mt.pc.trans ip
    exact hit.symm ▸ site.original.bytes.1

theorem coldPausesControlled (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (fun k a c o => ColdEvidence w e sig k a c o ∧ RunControl a)
      (Resume.Eligible sig) (ColdCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,kept,x,proof,mt,fr⟩ more go
  have ip : inText a.cpu.RIP ∧ PC.skip a := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have hit : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨hit.symm ▸ site.original.bytes.1,fun bad => site.skip (hit.symm.trans bad)⟩
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip.1
    h.precise h.dma h.bar go
  have same := Matches.ofStable h.cpu.world (Live.resumeMatches trip) trip.trip.restore.frame
  have en : Checked w e sig k a d o := .enter h trip
  have lv : Checked w e sig (k+1) d c r := .leave h trip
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
  exact ⟨_,c,trip.trip.detour
      ⟨⟨⟨⟨left,Gdt.enter trip⟩,ip.2⟩,.enter trip⟩,fun _ => ip.1,h.cpu.masked⟩
      ⟨⟨⟨⟨right,Gdt.leave trip⟩,no⟩,.leave trip⟩,handler⟩,
    ⟨h.resume trip,kept.trans (.resume trip),x,proof,mt.trans same,fr.trans trip.trip.restore.frame⟩,
    trip.consumes⟩

end Kernel.Proofs.Direct.LoaderBoundary
