import Kernel.Proofs.AssemblyVisitStart
import Kernel.Proofs.PrepMsrKillStores

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunIngress.RxCopy (RingFrom RingTick)
open SlotModel.EgressRun.Filter (Template)
open SlotModel.Kill (Family)
open SlotModel.NanoTime.Sys (clockBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {v : Fin 16} {P : Addr → Prop}

open ProcessRun (ProcStore RoleStep live_before field_load free_not_live)
open SlotModel.Kill (stateWord fieldEq parentWord)

def FreeChange (x y : PlatformState) : Prop :=
  ∃ v, (ProcStore x y v 688 0#64 ∧ stateWord x.cpu.external v ≠ 1) ∨
    (ProcStore x y v 696 0#32 ∧ stateWord x.cpu.external v = 0)

theorem FreeChange.family (store : FreeChange x y)
    (pid : Frame (Window 0x20d1f4 4) x.cpu.external y.cpu.external)
    (f : Family x.cpu.external) : Family y.cpu.external := by
  obtain ⟨i,⟨w,_⟩ | ⟨w,_⟩⟩ := store
  · apply f.store w (by decide) pid
    intro used
    exact (used ((field_load y i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (RoleStep.release w).2))).elim
  · apply f.store w (by decide) pid
    intro used
    have st : stateWord y.cpu.external i = stateWord x.cpu.external i :=
      fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide)
    have pp : parentWord y.cpu.external i = 0 :=
      (field_load y i (off := 696) (by decide)).trans
        (congrArg UInt32.toBitVec (ProcStore.dword (d := 0) w (by decide) (by decide)))
    exact ⟨fun zero => used (st.trans zero),
      fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide),
      .inl pp,.inl st⟩

theorem FreeChange.before (store : FreeChange x y) (parked : NoRunnable y) : NoRunnable x := by
  intro v run
  obtain ⟨i,⟨w,dead⟩ | ⟨w,_⟩⟩ := store
  · by_cases eq : i = v
    · subst i
      exact dead run
    exact parked v ((fieldEq (w.apart (by decide) (by decide) (by decide)
      (.inl eq) (t := 688)) (by decide)).trans run)
  · exact parked v ((fieldEq (w.apart (by decide) (by decide) (by decide)
      (.inr (.inr (by decide))) (j := v) (t := 688)) (by decide)).trans run)

variable [Kernel.Proofs.NetworkConfig]

theorem FreeChange.pid {s : TraceStates} (store : FreeChange (s k) (s (k+1)))
    (roles : RoleStep (s k) (s (k+1)))
    (keep : Frame (Window 0x20d1f4 4) (s k).cpu.external (s (k+1)).cpu.external)
    (old : PidRun s k) : PidRun s (k+1) := by
  have parents : ProcessParent.Step s k := by
    apply ProcessParent.Step.of_fields
    · apply ChildBirth.Step.of_kept
      obtain ⟨v,⟨w,_⟩ | ⟨w,_⟩⟩ := store
      · exact .release w
      · exact .parent w
    intro q prior _
    obtain ⟨v,⟨w,_⟩ | ⟨w,empty⟩⟩ := store
    · exact w.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))
    have ne : v ≠ q := by
      intro same
      subst q
      have vacant : ProcessRun.field (s k) v ProcessRun.lm.procStateOff = 0 :=
        UInt32.toBitVec_inj.mp ((field_load (s k) v (off := 688) (by decide)).symm.trans empty)
      exact free_not_live vacant prior
    exact w.apart (by decide) (by decide) (by decide) (.inl ne)
  refine old.kept roles keep ?_ parents
  intro v now
  obtain ⟨i,⟨w,_⟩ | ⟨w,_⟩⟩ := store
  · by_cases eq : i = v
    · subst v
      exact (free_not_live (RoleStep.release w).2 now).elim
    exact (w.other (by decide) eq now).1
  · exact live_before (w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) now

theorem VisitInvariant.afterRoles (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : RunService.GuardedCpu w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (rest : NicAdmin.Mac.RestTick w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (priv : (traceWith e sig b (k+1)).cpu.CPL = 0)
    (family : Family (traceWith e sig b k).cpu.external → Family (traceWith e sig b (k+1)).cpu.external)
    (idle : NoRunnable (traceWith e sig b (k+1)) → NoRunnable (traceWith e sig b k) ∨
      ServiceOrigin w e sig b k (traceWith e sig b k))
    (clock : Frame clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have mid : ¬ VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := by
    rintro (user | ⟨i,eq,user⟩)
    · rw [priv] at user
      contradiction
    · have same := Nat.succ.inj eq
      subst i
      rw [cpu.priv] at user
      contradiction
  refine ⟨h.calibrated.frame (Nat.le_succ _) clock,family h.family,?_,
    fun hit => (mid hit).elim,?_⟩
  · intro parked
    obtain ⟨i,z,dev,reg,cv,path⟩ := (idle parked).elim h.idle id
    exact ⟨i,z,dev,reg,cv,path.snoc edge cpu⟩
  intro up
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  obtain ⟨ring,mac,_⟩ :=
    h.posted (fun off => up (cpu.offline edge dma off))
  refine ⟨ring.next (o := _) ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩,?_,?_⟩
  · rcases rest with ⟨s,_⟩ | s
    · exact (mac.step hb.1 s.cpu s.protect s.skip.bytes).2
    · exact (mac.step hb.1 s.cpu s.protect s.untouched).2
  · exact fun hit => (mid hit).elim

theorem VisitInvariant.freeSlot (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : RunService.GuardedCpu w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (rest : NicAdmin.Mac.RestTick w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (priv : (traceWith e sig b (k+1)).cpu.CPL = 0)
    (effect : FreeChange (traceWith e sig b k) (traceWith e sig b (k+1)))
    (pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (clock : Frame clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) :=
  VisitInvariant.afterRoles hb edge cpu rest priv (effect.family pid)
    (fun parked => .inl (effect.before parked)) clock h

theorem VisitInvariant.waitRelease (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : RunService.GuardedCpu w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (rest : NicAdmin.Mac.RestTick w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (priv : (traceWith e sig b (k+1)).cpu.CPL = 0)
    (store : (stateWord (traceWith e sig b k).cpu.external v = 3 ∧
        ProcStore (traceWith e sig b k) (traceWith e sig b (k+1)) v 688 0#64) ∨
      (stateWord (traceWith e sig b k).cpu.external v = 0 ∧
        ProcStore (traceWith e sig b k) (traceWith e sig b (k+1)) v 696 0#32))
    (roles : RoleStep (traceWith e sig b k) (traceWith e sig b (k+1)))
    (pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (clock : Frame clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    (PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)) ∧
      VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have update : FreeChange (traceWith e sig b k) (traceWith e sig b (k+1)) := by
    refine ⟨v,?_⟩
    rcases store with ⟨old,clear⟩ | ⟨vacant,parent⟩
    · exact .inl ⟨clear,by rw [old]; decide⟩
    · exact .inr ⟨parent,vacant⟩
  exact ⟨update.pid roles pid,VisitInvariant.freeSlot hb edge cpu rest priv update pid clock h⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
