import Kernel.Proofs.TrapLandingHistory
import Kernel.Proofs.TrapLandingIngress
import Kernel.Proofs.UserRunIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
variable {rx : Rx} {sig : SignalSchedule} {k : Nat} {o : StepObs} {i : Fin 16}
variable {b c d x y : PlatformState} {t u : BusCpu}

def Physical (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x d o => Preserving w e sig k x d o ∨
    ∃ i, UserRun.SysDebug i x ∧ UserRun.DebugEntry w e sig k i x ∧
      Service.Precise w x ∧
      complete e (raiseSignal (sig k) x) (UserFault.debugResult e (raiseSignal (sig k) x)) = (d,o)

theorem Physical.passage (h : Physical w e sig k x d o) : Passage e sig k x d o := by
  rcases h with step | ⟨_,db,entry,pre,eq⟩
  · exact step.passage
  have keep := delivery entry db pre
  dsimp only at keep
  rw [eq] at keep
  exact keep

theorem Physical.run (h : Physical w e sig k x d o) : RunEdge w e sig k x d o := by
  rcases h with step | ⟨_,_,entry,_,eq⟩
  · exact step.step.run
  have edge := entry.edge
  dsimp only at edge
  rw [eq] at edge
  exact edge

theorem Physical.modelReplay (h : Physical w e sig k x d o) : BootPair.ModelReplay w e sig k x :=
  h.elim (fun s => s.step.modelReplay) fun ⟨_,_,entry,_,_⟩ => entry.replay

theorem Physical.priv (h : Physical w e sig k x d o) : x.cpu.CPL = 0 ∧ d.cpu.CPL = 0 :=
  ⟨h.elim (fun s => s.step.priv.1) (fun ⟨_,db,_⟩ => db.cpl),h.passage.priv⟩

theorem priorityStep (db : UserRun.SysDebug i c) (entry : UserRun.DebugEntry w e sig k i c)
    (pre : Service.Precise w c) :
    let a := raiseSignal (sig k) c
    let d := (complete e a (UserFault.debugResult e a)).1
    Resume.PlanCost e sig (Physical w e sig) 1 k c (fun j z => j = k+1 ∧ z = d) := by
  refine Live.single (I := fun j x => j = k ∧ x = c) (G := fun _ _ => False)
    ⟨rfl,rfl⟩ ?_ (fun _ _ _ impossible => impossible.elim)
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact ⟨_,_,entry.retirement.step.retire,.inr ⟨i,db,entry,pre,rfl⟩,⟨rfl,rfl⟩,fun h => h⟩

theorem fullPlan (he : EnvValid c6iMetalLayout e) (db : UserRun.SysDebug i c)
    (entry : UserRun.DebugEntry w e sig k i c) (clean : CallClean c)
    (off : UserInstr.BusLockOff c.cpu) (old : UserRun.Conditions w sig k c) :
    let a := raiseSignal (sig k) c
    let d := (complete e a (UserFault.debugResult e a)).1
    Resume.PlanCost e sig (Physical w e sig) 13 k c (Reentry w e sig i k c d) := by
  apply (priorityStep db entry old.precise).bind (m := 12)
  rintro _ _ ⟨rfl,rfl⟩
  exact (reentryPlan he db entry clean off old).map fun _ _ _ _ _ h => .inl h

omit [Kernel.Proofs.NetworkConfig] in
theorem deliveryFrame (e : PlatformEnv) (s : Option AsyncSignal) (x : PlatformState) :
    Frame Excluded x.cpu.external (UserFault.debugResult e (raiseSignal s x)).external.ram := by
  unfold UserFault.debugResult
  rw [UserFault.kernel_external,← (raised_fields s x).2.2.2.2.1]
  apply (UserFault.Payload.frame _ (input e (raiseSignal s x)).external).mono
  intro p hp
  change ¬ ((0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000))
  rcases UserRun.excluded_cases hp with dma | nmi
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at dma
    omega
  · change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 at nmi
    omega

theorem deliveryTwin (entry : UserRun.DebugEntry w e sig k i x)
    (ctx : RunIngress.Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Twin x y (UserFault.debugResult e (raiseSignal (sig k) x)) u := by
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  have pair := ctx.pair
  have pre : UserRun.IngressInput i (raiseSignal (sig k) x) (raiseSignal (sig k) y) := by
    refine ⟨same.raise _,(l.2.1.trans pair.clockL).trans (r.2.1.trans pair.clockR).symm,
      (l.2.2.1.trans pair.indexL).trans (r.2.2.1.trans pair.indexR).symm,?_⟩
    rw [l.2.2.2.2.1,r.2.2.2.2.1]
    exact UserRun.visible (fun _ => UserRun.excluded_hidden i) pair.extra.backing
      (fun p hp => (pair.ram.1 p hp).symm)
  obtain ⟨v,step,rel⟩ := entry.retirement.compare pre.view
  have eq := RunSecurity.bus_unique (pre.next step rx) right
  subst v
  rw [l.2.2.2.2.1,r.2.2.2.2.1] at rel
  refine ⟨rel.cpu,rel.uart,rel.stores,?_⟩
  intro p
  by_cases hp : Excluded p
  · rcases UserRun.excluded_cases hp with dma | nmi
    · exact .inr ⟨entry.retirement.writes.nic p (.inl dma),
        rel.frame p (UserRun.nic_away (w := w) ctx.left.initial.1 (.inl dma))⟩
    exact rel.ist p nmi
  exact .inl (rel.bytes p (pair.ram.1 p hp))

theorem Physical.effects (h : Physical w e sig k x d o)
    (ctx : RunIngress.Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  rcases h with p | ⟨_,db,entry,_,_⟩
  · exact p.step.effects ctx normal pre left right
  have eq := RunSecurity.bus_unique left entry.retirement.step
  subst t
  have same : CpuEq x y := normal.elim And.left And.left
  exact ctx.twinAfter same left right (deliveryTwin entry ctx same right)
    (pre.frame (deliveryFrame e (sig k) x)) (.inl (db.raise (sig k)).free)

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
