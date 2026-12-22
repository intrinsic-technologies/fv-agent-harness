import Kernel.Proofs.ProcessSwitchServiceNetRxEvent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.NetRun (Ledger)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalEntry)
open Direct.NetRun.DeferredTx (Retained)
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {ip p : Addr}

theorem rxAnswerBytes (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (miss : ¬ ProcessView.Buffer (traceWith e sig b j) 0
      (regRdi (traceWith e sig b j).cpu).toNat (regRsi (traceWith e sig b j).cpu).toNat p) :
    ∃ cost, Resume.PlanCost e sig (fun _ u v _ => peek v.cpu.external p = peek u.cpu.external p)
      cost (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j 0) := by
  obtain ⟨cost,pos,path⟩ := rxEventBytes ent call svc nr cut reg miss
  let H : Resume.Post := fun t u => RxCallState w e sig b j t u ∧ Ledger w e sig b t ∧
    Retained w (traceWith e sig b) (obsWith e sig b) t ∧ restricted w u.cpu.external
  have init : H (j+1) (traceWith e sig b (j+1)) :=
    ⟨RxCallState.start ent call svc nr,ent.balance,ent.current.1,ent.here.restricted⟩
  have checked := path.onTrace (Q := RxKeepByte p (RxRestTick w e sig b j))
    (H := H) rfl call.covered init (by
      rintro t u v obs edge ⟨⟨s,permit⟩,keep⟩ atT cv ⟨state,balance,held,hm⟩
      obtain ⟨guard,st,bal,retained⟩ :=
        RxSentTick.advance ent.here.boot edge s atT cv state balance held
      obtain ⟨rest,next⟩ := guard.rest ent.here.boot.1 hm permit
      exact ⟨⟨⟨guard,rest⟩,keep⟩,st,bal,retained,next⟩)
  refine ⟨cost,(checked.history.map
    (Q := fun _ u v _ => peek v.cpu.external p = peek u.cpu.external p)
    fun _ _ _ _ _ h => h.2).weaken ?_⟩
  rintro l y ⟨span,bound,out,_,_,state,balance,held,_⟩
  obtain ⟨dev,registered⟩ := out.device ent.here.boot
  have done : RxRestExit w e sig b j ip l y :=
    ⟨out,out.transfer ent svc,state,balance,held,dev,registered⟩
  have rest := span.map (Q := RxRestTick w e sig b j) fun _ _ _ _ _ s => s.1
  exact done.ready ent call rest (rest.map fun _ _ _ _ _ s =>
    RxRestTick.answer ent.here.boot.1 s) (by omega)

end Kernel.Proofs.Direct.SlotModel.NetRow
