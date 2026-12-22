import Kernel.Proofs.FamilyExecSlotUnmap
import Kernel.Proofs.FamilyVmPhysMapPlan
import Kernel.Proofs.UserCopyNoEntryVmSteps
import Kernel.Proofs.UserCopyPlainReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open SlotModel
set_option autoImplicit false

def awayTest : Caller.Test := fun _ _ _ a => Away a.cpu.RIP

abbrev AwayPlan := Caller.PlanCost awayTest
abbrev AwayPlan.bind := @Caller.PlanCost.bind awayTest
abbrev AwayPlan.map := @Caller.PlanCost.map awayTest
abbrev AwayPlan.weaken := @Caller.PlanCost.weaken awayTest
abbrev AwayPlan.history := @Caller.PlanCost.history awayTest
abbrev AwayPlan.costCarry := @Caller.costCarry awayTest

theorem followAway {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
    {b : PlatformState} {n : Nat} {x : View} {Q : View → Prop} {P : Addr → Prop}
    (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : OtherCert P n x Q) (mt : Matches x (view b)) :
    AwayPlan e sig (Registry.PC.Avoid.OtherStep P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) :=
  (followOther inp handler h seg proof mt).map fun _ _ _ _ _ s => ⟨s.original,s.2⟩

end Kernel.Proofs.Direct.CopyGuard

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.UserMap (ReloadEvent ReloadChecked ReloadWrite reload_issue reload_installed
  reload_write)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes PassiveEffects PassiveSite
  VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {model a b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {n m : Nat}
  {P Q : View → Prop} {ret : Addr}

structure PRunAway (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    CopyGuard.AwayPlan e sig (PLog w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

structure PRRunAway (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    CopyGuard.AwayPlan e sig (PLogR w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

theorem preloadOnceAway (handler : KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    CopyGuard.AwayPlan e sig (PLogR w e sig) 1 i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        Matches {x with pc := 0x2074ef} (view c)) := by
  have ip : b.cpu.RIP = 0x2074ec := mt.pc.trans pc
  have text : inText b.cpu.RIP := ip.symm ▸ Kernel.Proofs.Direct.Schedule.encoded_cr3.1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ KernelState a ∧ Kept b a ∧ DataKept b a ∧
      Matches (view b) (view a))
    ⟨ready,state,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,sa,kept,data,ma⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    let z := raiseSignal (sig k) a
    have hz : SlotModel.Ready w e z := ha.raise _
    have matchZ : Matches x (view z) := by
      unfold z
      rw [view_raise]
      exact mt.trans ma
    have ipZ : z.cpu.RIP = 0x2074ec := matchZ.pc.trans pc
    have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) matchZ.regs).trans arg
    have rootZ := (SlotModel.Kept.raise a (sig k)).root.trans (kept.root.trans root)
    have issue := reload_issue hz clear ipZ argZ rootZ
    have replay : BootPair.ModelReplay w e sig k a :=
      BootPair.ModelReplay.switchRoot (i := some s) hz.world
        ⟨hz.cpuInput clear,ipZ,hz.vmx,argZ,reload_installed hz rootZ⟩
    obtain ⟨c,o,edge,tracked,_,res,carry,svc⟩ :=
      SlotModel.retire (sig := sig) (i := k) ha.toBoundary issue hz.core.rpl hz.core.priv
    have hc := issue.ready hz svc
    have eq := issue.fixed svc
    have keep := (SlotModel.Kept.raise a (sig k)).trans
      (SlotModel.Kept.ofFixed eq (issue.tables hz.world svc))
    have dc := (SlotModel.DataKept.raise a (sig k)).trans (SlotModel.DataKept.fixed eq)
    have check : ReloadChecked w e sig k a c o :=
      ⟨tracked,⟨ha.core.priv,hc.core.priv⟩,keep.root,.realizes issue.uniform.1 issue.raw,replay⟩
    have matchA := mt.trans ma
    have pcA : a.cpu.RIP = 0x2074ec := matchA.pc.trans pc
    have argA : a.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) matchA.regs).trans arg
    have wr := reload_write ha pcA argA (kept.root.trans root) clear edge check
    refine ⟨c,o,edge,⟨.inr ⟨wr,edge⟩,by change CopyGuard.Away a.cpu.RIP; rw [pcA]; unfold CopyGuard.Away; decide⟩,
      ⟨hc,(sa.raise _).fixed eq,kept.trans keep,
      data.trans dc,res.pc,res.regs.trans matchZ.regs,res.flags.trans matchZ.flags,?_⟩,carry⟩
    exact (mt.mem.trans ma.mem).trans res.mem
  · rintro k a _ _ ⟨ha,sa,kept,data,ma⟩ go
    have same : a.cpu.RIP = b.cpu.RIP := ma.pc
    have ipA : inText a.cpu.RIP := same.symm ▸ text
    have no : Registry.PC.skip a := reloadSkip (same.trans ip)
    have other : CopyGuard.Away a.cpu.RIP := by
      unfold CopyGuard.Away
      rw [same,ip]
      decide
    obtain ⟨d,c,o,r,p⟩ := handler ha sa.segments ipA go
    obtain ⟨keep,res⟩ := Kept.resume ha p.ready p.trip p.mx
    have leave : Registry.PC.skip d ∧ CopyGuard.Away d.cpu.RIP := by
      unfold Registry.PC.skip CopyGuard.Away
      rw [p.trip.delivery.rip]
      decide
    have inp : ∀ q, Widen Registry.PC.Journal.kept q → Inputs q :=
      NetRun.DenialVisit.Widen.input fun _ => Registry.PC.Journal.kept_input
    have det := p.trip.detour (P := fun k a c o => PLogR w e sig k a c o ∧ CopyGuard.Away a.cpu.RIP)
      ⟨.inl ⟨⟨Registry.PC.Avoid.pause inp (.enter p) ⟨fun _ => ipA,ha.masked⟩,no⟩,other.1⟩,other⟩
      ⟨.inl ⟨⟨Registry.PC.Avoid.pause inp (.leave p) (Registry.PC.Journal.entered p),leave.1⟩,
        leave.2.1⟩,leave.2⟩
    exact ⟨_,c,det,
      ⟨p.ready,p.kernel sa,kept.trans keep,data.trans p.data,ma.trans res⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
copy_plain_replay Kernel.Proofs.ExecAway [
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.CopyGuard.AwayPlan,
  Kernel.Proofs.Direct.Resume.PlanCost.bind =>
    Kernel.Proofs.Direct.CopyGuard.AwayPlan.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.map =>
    Kernel.Proofs.Direct.CopyGuard.AwayPlan.map,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.CopyGuard.AwayPlan.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.history =>
    Kernel.Proofs.Direct.CopyGuard.AwayPlan.history,
  Kernel.Proofs.Registry.PC.Avoid.followOther =>
    Kernel.Proofs.Direct.CopyGuard.followAway,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry =>
    Kernel.Proofs.Direct.CopyGuard.AwayPlan.costCarry,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRun =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRunAway,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRun.mk =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRunAway.mk,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRun.run =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRunAway.run,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRun =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRunAway,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRun.mk =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRunAway.mk,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRun.run =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRunAway.run,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.preloadOnce =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.preloadOnceAway,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.follow =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.followAway,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys =>
    Kernel.Proofs.CopyVM.Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.unmapPlanS
  Kernel.Proofs.Direct.SlotModel.Selected.mapCheckedPhysS
