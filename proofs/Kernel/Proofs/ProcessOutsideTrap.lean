import Kernel.Proofs.ProcessOutsideTrapPick
import Kernel.Proofs.UserFaultWaitingFacts
import Kernel.Proofs.UserFaultCommons

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open Assembly.Slice (CheckedTick)
open ScheduleProof (throughPlan scanUpdate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

theorem trapRow (release : ProcRelease) (cleanup : Exec.Cleanup) : TrapRow := by
  intro w e sig b k i t ent land _ lt
  have p := ent.here
  obtain ⟨v,hv,plan⟩ := Fault.ingress ent land
  rcases throughPlan plan (fun _ h => h.2) p.atIndex p.covered (show k+1 ≤ t from lt) with
    early | ⟨l,d,bound,hiL,first,path,_,exit,files,tables⟩
  · exact .inl early
  have pre := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ h => h.1
  rcases Fault.pick release cleanup p ent.src exit tables pre bound files hiL with
    early | ⟨amount,j,z,hiJ,toPick,pick,hist⟩
  · exact .inl (first.trans early)
  have before := first.trans toPick
  obtain ⟨m,round⟩ := pick.roundTrace p
  rcases throughPlan round (fun _ s => scanUpdate (u := none) p.boot.1 (.inl s))
      pick.actual pick.covered (Nat.le_of_lt hiJ) with
    early | ⟨r,a,_,hiR,untilR,_,_,scan,rd⟩
  · exact .inl (before.trans early)
  have seen := before.trans untilR
  obtain ⟨tail,last⟩ := scan.decisionTrace p
  rcases throughPlan last (fun _ s => scanUpdate (u := none) p.boot.1 (.inl s))
      scan.actual scan.covered (Nat.le_of_lt hiR) with
    early | ⟨q,f,_,hiQ,untilQ,_,atF,out,ex⟩
  · exact .inl (seen.trans early)
  obtain ⟨j₁,c₁,l',d',j',c',r',a',n,u,st,cov,landing,dispatch,kept,span,used,ticks,
    scanned,popped,oth⟩ := hist
  have history : FaultHistory w e sig b k (traceWith e sig b (k+1)) i q f :=
    ⟨j₁,c₁,l',d',j',c',r',a',n,u,j,z,r,a,landing,dispatch,kept,span,used,ticks,
      scanned,popped,rd,ex,fun roles => richRolesTail st cov span ticks scanned popped rd ex
        (TrapFiles.roles (d := d') ⟨j₁,c₁,landing,dispatch⟩ p roles),oth⟩
  have common := out.commons history p ent.src ent.tr ent.log rfl
  have wait := out.waiting p ent.src ent.tr ent.log rfl common
  have lo := out.length
  exact .inr ⟨q,f,by omega,(Nat.le_of_lt hiQ),atF,seen.trans untilQ,.fault wait out⟩

end Kernel.Proofs.Direct.ProcessOutside
