import Kernel.Proofs.ProcessOutsideRows

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Assembly Assembly.Slice NetRun.DenialVisit ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j k l t m : Nat} {i : Fin 16} {s : TraceStates}

theorem Between.refl (s : TraceStates) (k : Nat) : Between s k k :=
  ⟨fun _ _ _ _ _ => rfl,id⟩

theorem Between.trans (h : Between s j k) (g : Between s k l) : Between s j l :=
  Update.trans h g

theorem metadata {a c : Ram} (fr : Frame FsRun.Metadata a c) : Update a c :=
  .of_agree (MetaAgree.of_agreeOn (reads := ramfsInvSupport)
    (FsRun.metadata_agreement fr) (by simp [ramfsInvSupport]))

theorem records {a c : Ram} (fr : Frame FsRun.Records a c) : Update a c :=
  metadata (fr.mono fun _ hp => FsRun.TableBytes.records (.inl hp))

variable [Kernel.Proofs.NetworkConfig]

theorem Cut.finish (h : Cut w e sig b j i t) (sched : Scheduler)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (cov : CoveredPrefix e sig b t)
    (away : ∀ r, j < r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3) :
    Between (traceWith e sig b) (j+1) t := by
  rcases h with done | ⟨l,x,lo,hi,actual,head,stop⟩
  · exact done
  exact head.trans (sched entry stop actual cov lo hi
    (fun r hr => away r (Nat.lt_of_lt_of_le lo hr)))

theorem visit (rows : Row (fun _ => True)) (trap : TrapRow) (sched : Scheduler)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (lt : j < t) (user : (traceWith e sig b j).cpu.CPL = 3)
    (away : ∀ r, j < r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3) :
    Between (traceWith e sig b) j t := by
  have pre := cov.mono (Nat.le_of_lt lt)
  rcases (ProcessBoundary.family.work.physical.user boot pre user).hit with
    ⟨p,v,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b j (traceWith e sig b j) v :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov j lt gap).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    have enter : Between (traceWith e sig b) j (j+1) := records (userRecords log)
    rcases Nat.eq_or_lt_of_le (show j + 1 ≤ t from lt) with eq | more
    · rw [← eq]
      exact enter
    apply enter.trans
    rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · exact (away _ (Nat.lt_succ_self j) more cpu.ready.slot.user.cpl).elim
    · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
      have ent := ProcessBoundary.family.entry mid src log
      exact (trap ent fault cov lt).finish sched ent cov away
    · have call := src.user.issuedAt p tr issue
      have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
      have ent := ProcessBoundary.family.entry mid src log
      exact (rows ent call trivial cov lt).finish sched ent cov away
    obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual p.atIndex p.covered
    subst z r
    have eq : t = j + 2 := by
      have atUser := (irq.atUser src.user.cpu).ready.slot.user.cpl
      have bound : t ≤ j + 2 := Nat.le_of_not_lt (fun h => away (j+2) (by omega) h atUser)
      omega
    rw [eq]
    exact records (userRecords (UserRun.UserEdge.leave (b := b) irq))
  exact absurd (priv.symm.trans user) (by decide)

theorem through (rows : Row (fun _ => True)) (trap : TrapRow) (sched : Scheduler)
    (boot : Booted pin w e b) (user : (traceWith e sig b k).cpu.CPL = 3)
    (cov : CoveredPrefix e sig b (k+m)) :
    Between (traceWith e sig b) k (k+m) := by
  let s := traceWith e sig b
  suffices Between s k (k+m) ∧ ∃ j, j ≤ k+m ∧ (s j).cpu.CPL = 3 ∧ Between s k j ∧
      ∀ r, j < r → r ≤ k+m → (s r).cpu.CPL ≠ 3 from this.1
  induction m with
  | zero => exact ⟨.refl _ _,k,Nat.le_refl _,user,.refl _ _,fun _ _ _ => by omega⟩
  | succ m ih =>
    obtain ⟨_,j,le,atJ,keep,away⟩ := ih (cov.mono (by omega))
    have change := visit rows trap sched boot cov (by omega : j < k + (m+1)) atJ
      (fun r lo hi => away r lo (by omega))
    have done := keep.trans change
    refine ⟨done,?_⟩
    by_cases hit : (s (k+(m+1))).cpu.CPL = 3
    · exact ⟨_,Nat.le_refl _,hit,done,fun _ _ _ => by omega⟩
    refine ⟨j,by omega,atJ,keep,?_⟩
    intro r lo hi
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact hit
    exact away r lo (by omega)

theorem ofRows (rows : Row (fun _ => True)) (trap : TrapRow) (sched : Scheduler) :
    OutsideUpdates := by
  intro w e sig b t boot cov k m first le
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have init := sim.state (cov.mono (show k ≤ t by omega))
  rw [init,sim.state (cov.mono le)]
  exact through rows trap sched boot (by rw [← init]; exact first.1) (sim.covered.mp (cov.mono le))

end Kernel.Proofs.Direct.ProcessOutside
