import Kernel.Proofs.VisitFstatLocal
import Kernel.Proofs.VisitReadFreshEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalTick PhysicalEntry VisitInvariant OrdinaryCall
  DebugProtection AtCut)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i v : Fin 16} {j l m n nr cost : Nat} {ip : Addr}
  {T : Check} {V R : Resume.Post}

theorem ordinaryCpu (hw : valid w) {k : Nat} {a c : PlatformState} {o : StepObs}
    (hit : OrdinaryCall w e sig k a c o) : RunService.GuardedCpu w e sig k a c o := by
  rcases hit with pre | leaf
  · exact (SlotModel.SysTransition.Driver.Framed.Prefix.passive (b := a) hw pre).1
  · exact (Direct.NetRun.DenialVisit.RowLeaf.checked (b := a) hw leaf).2

theorem bodyCpu (hw : valid w) {k : Nat} {a c : PlatformState} {o : StepObs}
    (hit : BodyTickS w e sig i b k a c o) : RunService.GuardedCpu w e sig k a c o := by
  rcases hit with leaf | ⟨_,park⟩
  · exact (Direct.NetRun.DenialVisit.RowLeaf.checked (b := a) hw leaf).2
  · exact park.1.2.2.2.2.1

theorem ordinaryCallPlanKeep (entry : PhysicalEntry VisitInvariant w e sig b j v)
    (db : DebugProtection w e sig b)
    (path : Resume.PlanCost e sig T n (j+1) (traceWith e sig b (j+1)) V)
    (proj : ∀ {k a c o}, T k a c o → OrdinaryCall w e sig k a c o) :
    Resume.PlanCost e sig (fun k a c o => PhysicalTick VisitInvariant w e sig b k a c o ∧
      T k a c o) n (j+1) (traceWith e sig b (j+1)) V := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk
    entry.here.covered entry.src.registered
  refine Direct.NetRun.DenialVisit.passivePlanKeep hb entry.here.covered dev reg entry.balance
    entry.calibrated entry.current.1 path ?_ ?_
  · intro k a c o hit
    rcases proj hit with pre | leaf
    · have p := SlotModel.SysTransition.Driver.Framed.Prefix.passive (b := b) hb.1 pre
      exact ⟨p.2.1,p.1⟩
    · exact Direct.NetRun.DenialVisit.RowLeaf.checked hb.1 leaf
  intro k _ _ edge hit
  rcases proj hit with pre | leaf
  · exact Direct.NetRun.DenialVisit.prefixVisitEffects hb db edge pre
  · exact Direct.NetRun.DenialVisit.RowLeaf.visitEffects hb edge leaf

theorem entryPlanKeep (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (route : ∀ {x : View}, SysTransition.Origin (traceWith e sig b) j i ip x →
      SysTransition.Driver.Framed.Safe.Proof cost x (fun u => ∃ y, SysTransition.Fresh i x y ∧
        SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae u)) :
    ∃ c0, Resume.PlanCost e sig (fun k a c o => PhysicalTick VisitInvariant w e sig b k a c o ∧
      OrdinaryCall w e sig k a c o) (c0+cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c =>
        (i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l
          (regRax (traceWith e sig b j).cpu).toNat) ∧ restricted w c.cpu.external ∧
        ∃ k a, Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        SysTransition.AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step RunGuardCold.Fresh.HistKept w e sig) k a l c ∧
        k + cost ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
        SlotModel.DataKept a c ∧
        ∃ x y, SysTransition.Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have hb := entry.here.boot
  refine ⟨c0,ordinaryCallPlanKeep (T := OrdinaryCall w e sig) entry (debugOf hb) ?_ fun s => s⟩
  refine (first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (.inl hit)).bind ?_
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := SysTransition.PidStep w e sig)
    fun _ _ _ _ _ hit => Or.inl hit.1.1
  have path := Registry.PC.Avoid.followOther (sig := sig) (i := k)
    (Direct.NetRun.DenialVisit.Widen.input SysTransition.History.protectedInput)
    (SlotModel.kernelHandler call.env) ent.selected.ready ent.selected.kernel
    (SlotModel.FsRun.FamilyFiles.fileLeaf (route ent.origin)) (.refl _)
  refine (path.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inr (Kernel.Proofs.Direct.NetRun.DenialVisit.RowLeaf.fixed (P := RunGuardCold.Fresh.HistKept) hit)).weaken ?_
  rintro l c ⟨wide,lo,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
  have hist := wide.map (Q := Registry.PC.Avoid.Step RunGuardCold.Fresh.HistKept w e sig)
    fun _ _ _ _ _ hit => Direct.NetRun.DenialVisit.Leaf.original hit
  have trace := (pre.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
    (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s))
  have hm := trace.fold (fun _ z => restricted w z.cpu.external) entry.here.restricted
    fun _ _ _ _ prev _ hit => prev.frame
      ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  exact ⟨RunGuardCold.Fresh.VisitRead.dispatchRequest ent hist,hm,k,a,pre,ent,hist,lo,rd,kc,
    kp,dk,x,y,fresh,hd,mt⟩

theorem bodyPhysSKeep (cut : AtCut VisitInvariant w e sig b j l h)
    (seen : (traceWith e sig b j).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b l h) (reg : RunService.Registration e sig b l h)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l nr)
    (path : Resume.PlanCost e sig T m l h R)
    (proj : ∀ {k x y o}, T k x y o → BodyTickS w e sig i b k x y o) :
    Resume.PlanCost e sig (fun k x y o => PhysicalTick VisitInvariant w e sig b k x y o ∧
      T k x y o) m l h R := by
  have atH := cut.actual
  subst h
  have hb := cut.boot
  have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
  refine Direct.NetRun.DenialVisit.passivePlanKeep hb cut.covered dev reg cut.balance cal cut.held
    path ?_ ?_
  · intro k x y o hit
    rcases proj hit with leaf | ⟨_,park⟩
    · exact Direct.NetRun.DenialVisit.RowLeaf.checked hb.1 leaf
    · exact ⟨park.strong,park.1.2.2.2.2.1⟩
  intro k cov span edge hit
  rcases proj hit with leaf | ⟨⟨out,slot⟩,park⟩
  · exact Direct.NetRun.DenialVisit.RowLeaf.visitEffects hb edge leaf
  · refine outEffects hb edge out park ?_
    by_cases zero : i = 0
    · exact zeroAccess hb.1 cut.covered (req zero) (fun s => (proj s).base) span
    · exact SysTransition.edgeAccess out.1.1.1.priv.1
        (HighCert.SlotEdgeK.protected hb rfl edge (slot zero) zero)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
