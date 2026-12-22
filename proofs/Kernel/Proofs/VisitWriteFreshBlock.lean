import Kernel.Proofs.VisitWriteFreshStore
import Kernel.Proofs.AssemblyPhysicalHeads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.Kill (Family fieldEq)
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (stateCell raxCell state_field rax_field procWord BlockedAt)
open Assembly.Slice (ParkStop RetryNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l t : Nat} {i : Fin 16} {o : StepObs}

theorem BlockTick.family (s : BlockTick w e sig k a c o)
    (f : Family a.cpu.external) : Family c.cpu.external := by
  have pid : Frame (Window 0x20d1f4 4) a.cpu.external c.cpu.external :=
    s.words.mono fun _ hp => .inl hp
  rcases s.change with fr | ⟨v,one,store⟩
  · exact f.frame fr pid
  apply f.store store (by decide) pid
  intro _
  have two : stateWord c.cpu.external v = 2 :=
    (ProcessRun.field_load c v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (ProcessRun.ProcStore.dword (d := 2) store (by decide) (by decide)))
  exact ⟨by rw [show SlotModel.Kill.stateWord a.cpu.external v = 1 from one]; decide,
    fieldEq (store.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))) (by decide),
    .inr (fieldEq (store.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide))))
      (by decide)),.inr (.inr (.inl two))⟩

theorem BlockTick.pid {states : TraceStates}
    (s : BlockTick w e sig k (states k) (states (k+1)) o)
    (prev : PidRun states k) : PidRun states (k+1) := by
  have pid : Frame (Window 0x20d1f4 4) (states k).cpu.external (states (k+1)).cpu.external :=
    s.words.mono fun _ hp => .inl hp
  rcases s.change with fr | ⟨v,one,store⟩
  · exact prev.frame fr pid
  have used : SlotModel.Kill.stateWord (states k).cpu.external v ≠ 0 :=
    fun zero => (by decide : (1 : BitVec 32) ≠ 0) (one.symm.trans zero)
  refine prev.kept s.raw.role pid ?_ (.of_fields (.of_kept (.state store used)) fun q _ _ =>
    store.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide))))
  intro u live
  by_cases eq : v = u
  · subst u
    exact .inl (UInt32.toBitVec_inj.mp
      ((ProcessRun.field_load (states k) v (off := 688) (by decide)).symm.trans one))
  exact (store.other (by decide) eq live).1

theorem BlockTick.update (hb : Booted pin w e b)
    (origin : ServiceOrigin w e sig b k (traceWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : BlockTick w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    GuardedUpdate VisitInvariant w e sig b k := by
  have cpu := s.raw.guarded hb.1
  have clock : Frame SlotModel.NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := s.words.mono fun _ hp => .inr (.inl hp)
  have access : PassiveAccess e sig b k :=
    .inr (.inr ⟨kernel_gap cpu.priv,fun _ => (kernel_guard hb rfl edge s.raw.kernel).1⟩)
  exact ⟨PassiveSite.kernel hb edge s.raw.kernel s.other access
    (s.words.mono fun _ hp => .inr (.inr (hp.imp_right fun h => .inl h))) s.rows.actual,
    fun time => time.frame (Nat.le_succ _) clock,s.pid,
    VisitInvariant.afterRoles hb edge cpu (s.raw.strong b).1.2 s.raw.kernel.priv.2
      s.family (fun _ => .inr origin) clock⟩

theorem parkTransfer (p : Blocked.Ready w e sig b i j l c)
    (tr : Transfer (traceWith e sig b) j l)
    (path : Span e sig (Blocked.Tick w e sig) l c t d)
    (blocked : BlockedAt i c d) (priv : d.cpu.CPL = 0) :
    Transfer (traceWith e sig b) j t := by
  have le := SlotModel.FaultDispatch.RolesCut.span_le path
  have atD := (path.traced p.actual p.covered).2.1
  intro v start live
  have old := tr v start fun r lo hi => live r lo (Nat.le_trans hi le)
  rw [p.actual] at old
  have wait := old.2 (fun active => by
    have h := active.1
    have kernel : c.cpu.CPL = 0 := p.selected.ready.core.priv
    rw [kernel] at h
    contradiction)
  have ne : v ≠ i := by
    intro eq
    subst v
    have ax : procWord i c.cpu.external 14 = SlotModel.SysTransition.denied := wait.2.1
    rw [p.retry.ax] at ax
    have el := p.retry.eligible
    rw [ax] at el
    revert el
    unfold RetryNumber
    decide
  have peer := ParkWake.other (Blocked.blockOutside blocked.stored) ne
  rw [atD]
  refine ⟨fun active => ?_,fun _ => ⟨peer.state.trans wait.1,wait.2.peer peer⟩⟩
  have h := active.1
  rw [priv] at h
  contradiction

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
