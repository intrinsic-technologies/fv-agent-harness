import Kernel.Proofs.ProcessFilePoolFaultPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open Assembly.Slice (CheckedTick)
open ProcessOutside.ScheduleProof (SchedulerOf)
open ProcessOutside.Release.Live (ExitRelease Put)
open ProcessOutside.Exec (Cleanup)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

theorem faultRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (release : ExitRelease) (put : Put) (cleanup : Cleanup) : FaultRow := by
  intro w e sig b k i t ent land cov part fd o inode held
  have peer : i ≠ 1 := by
    intro eq
    subst i
    obtain ⟨u,lo,hi,dead⟩ := ProcessSwitch.faultDead ⟨ent,land⟩ part.order part.user
    exact dead (part.live u (Nat.le_of_lt lo) hi)
  have p := ent.here
  obtain ⟨v,hv,plan⟩ := Fault.ingress ent land
  obtain ⟨l,d,bound,hiL,path,_,exit,files,tables⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.2.1) p.atIndex p.covered part.order part.user
  have pre := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ h => h.1
  obtain ⟨amount,j,z,lj,hiJ,mid,pick,hist⟩ :=
    Fault.pick release put cleanup peer p ent.src exit tables pre bound files hiL part.user
  obtain ⟨m,round⟩ := pick.roundTrace p
  obtain ⟨r,a,jr,hiR,p1,_,scan,rd⟩ :=
    ProcessSwitch.byUser round (fun hit => hit.control.1.1.1.1.priv.1) pick.actual
      pick.covered hiJ part.user
  obtain ⟨tail,last⟩ := scan.decisionTrace p
  obtain ⟨q,f,rq,hiQ,p2,atF,out,ex⟩ :=
    ProcessSwitch.byUser last (fun hit => hit.control.1.1.1.1.priv.1) scan.actual
      scan.covered hiR part.user
  obtain ⟨j₁,c₁,l',d',j',c',r',a',n,u,st,covD,landing,dispatch,kept,span,used,ticks,
    scanned,popped,oth⟩ := hist
  have history : FaultHistory w e sig b k (traceWith e sig b (k+1)) i q f :=
    ⟨j₁,c₁,l',d',j',c',r',a',n,u,j,z,r,a,landing,dispatch,kept,span,used,ticks,
      scanned,popped,rd,ex,fun roles => richRolesTail st covD span ticks scanned popped rd ex
        (TrapFiles.roles (d := d') ⟨j₁,c₁,landing,dispatch⟩ p roles),oth⟩
  have common := out.commons history p ent.src ent.tr ent.log rfl
  have wait := out.waiting p ent.src ent.tr ent.log rfl common
  have lo := out.length
  have keep : Keeps (traceWith e sig b) j q := by
    obtain ⟨_,_,ticks⟩ := (p1.trans p2).traced pick.actual pick.covered
    apply keepsOfFrames
    intro u low high
    have hit : ParkScanTick w e sig none u (traceWith e sig b u)
        (traceWith e sig b (u+1)) (obsWith e sig b u) := .inl (ticks u low high)
    exact (hit.frame p.boot.1).mono fun _ h => .inr (ProcessFiles.FileKeep.bounds h)
  have after : Keeps (traceWith e sig b) q t :=
    fromScheduled occ schedule ent (.fault wait out) atF cov (by omega) hiQ
      (fun x low high => part.quiet x (by omega) high) part.user
      (fun x low high => part.live x (by omega) high)
  have right : WhileLive (traceWith e sig b) j t := fun _ => Keeps.trans keep after (by omega)
  have survived := Surviving.trans lj hiJ mid right.surviving
  have fromL : Keeps (traceWith e sig b) l t :=
    survived.finish hiL (occ p.boot cov part.user) (fun x low high => part.live x (by omega) high)
  have before : Keeps (traceWith e sig b) (k+1) l := by
    obtain ⟨_,_,ticks⟩ := path.traced p.atIndex p.covered
    exact keepsOfFrames fun x low high => (ticks x low high).2.2
  exact Keeps.trans before fromL (by omega) held

end Kernel.Proofs.Direct.ProcessFilePool
