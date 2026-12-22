import Kernel.Proofs.ScheduleRunParkInstallPhysical
import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.PrepMsrKillStores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

open NetRun.DenialVisit (VisitInvariant VisitUserCut)
open ProcessRun (RoleBytes ProcStore)
open SlotModel.Kill (Family fieldEq)
open SlotModel.SysTransition (raxCell journalFrame)
open SlotModel.Schedule (stateWord retry_rax_free)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {v : Fin 16}

theorem parkJournalRoles {p : Addr} {n : Nat} {value : BitVec n}
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : MacLog.Replays e (raiseSignal (sig k) (traceWith e sig b k)))
    (log : storesAt e (raiseSignal (sig k) (traceWith e sig b k)) =
      (Write.store p value).journal) :
    Frame RoleBytes (memStore (traceWith e sig b k).cpu.external p value)
      (traceWith e sig b (k+1)).cpu.external := by
  obtain ⟨m,ret,history⟩ := cpu
  rw [log,(raised_fields (sig k) (traceWith e sig b k)).2.2.2.2.1] at history
  have put := MacLog.Journal.store (traceWith e sig b k).cpu.external p value
  have cfg := DmaRun.config hb sig k
  exact ProcessRun.role_after_service hb.1 edge
    (ret.trans (congrArg some (Eq.trans history (Eq.symm put)))) cfg.1 cfg.2

theorem ParkWakeTick.roleStore
    (s : ParkWakeTick v w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    Frame RoleBytes (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external ∨
      (stateWord (traceWith e sig b k).cpu.external v = 2 ∧
        ProcStore (traceWith e sig b k) (traceWith e sig b (k+1)) v 688 1#32) := by
  rcases s.source with pause | ⟨wait,d,op,log⟩
  · exact .inl (pause.stable.mono fun _ hp =>
      Inputs.stable hb.1 (Registry.PC.Journal.kept_input (.inl hp)))
  rcases op with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · have fr := parkJournalRoles hb edge s.step.1.replays log
    left
    refine Frame.trans ?_ fr
    exact journalFrame (z := .store (raxCell v) (traceWith e sig b k).cpu.GPR[0]) _
      (fun p r h hp => (retry_rax_free v (traceWith e sig b k).cpu.GPR[0]).2 p r h (.inl hp))
  exact .inr ⟨wait,parkJournalRoles hb edge s.step.1.replays log⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem parkPublishedFamily (f : Family x.cpu.external)
    (wait : stateWord x.cpu.external v = 2)
    (store : ProcStore x y v 688 1#32)
    (pid : Frame (Window 0x20d1f4 4) x.cpu.external y.cpu.external) :
    Family y.cpu.external ∧ stateWord y.cpu.external v = 1 := by
  have run : stateWord y.cpu.external v = 1 :=
    (ProcessRun.field_load y v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (ProcStore.dword (d := 1) store (by decide) (by decide)))
  refine ⟨f.store store (by decide) pid ?_,run⟩
  intro _
  exact ⟨fun zero => (by decide : (2 : BitVec 32) ≠ 0) (wait.symm.trans zero),
    fieldEq (store.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))) (by decide),
    .inr (fieldEq (store.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide))))
      (by decide)),.inr (.inl run)⟩

theorem ParkWakeTick.visit
    (s : ParkWakeTick v w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨strong,cpu⟩ := s.checks (b := b) hb.1
  have priv := s.step.1.priv.2
  have pid : Frame (Window 0x20d1f4 4)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external := by
    apply s.outside.mono
    intro p hp
    unfold Window at hp
    exact ParkWake.low v (by omega) (by omega)
  rcases s.roleStore hb edge with roles | ⟨wait,store⟩
  · exact VisitInvariant.ordinary hb edge cpu strong.1.2 priv roles pid s.clock h
  obtain ⟨family,run⟩ := parkPublishedFamily h.family wait store pid
  have mid : ¬ VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := by
    rintro (user | ⟨i,eq,user⟩)
    · rw [priv] at user
      contradiction
    · have same := Nat.succ.inj eq
      subst i
      rw [cpu.priv] at user
      contradiction
  refine ⟨h.calibrated.frame (Nat.le_succ _) s.clock,family,fun idle => (idle v run).elim,
    fun hit => (mid hit).elim,?_⟩
  intro up
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  obtain ⟨ring,mac,_⟩ := h.posted (fun off => up (cpu.offline edge dma off))
  have safe := s.step.2.2.1
  exact ⟨ring.next (o := _) ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩,
    (mac.step hb.1 safe.cpu safe.protect safe.skip.bytes).2,fun hit => (mid hit).elim⟩

theorem parkVisitCarry : ParkCarry VisitInvariant := by
  refine ⟨fun h => h.calibrated,?_⟩
  intro w e sig b k v hb _ edge step
  rcases step with ⟨dest,s⟩ | s
  · obtain ⟨strong,cpu⟩ := parkScanChecks (b := b) hb.1 s.root
    have fr := s.frame hb.1
    exact VisitInvariant.ordinary hb edge cpu strong.1.2 s.root.1.1.1.priv.2
      (s.root.1.2.1.mono fun _ hp => .inl hp)
      (fr.mono fun _ hp => ScanLog.counter hp) (fr.mono fun _ hp => ScanLog.clock hp)
  exact s.visit hb edge

theorem parkVisitInstallCarry : ParkInstallCarry VisitInvariant := by
  refine ⟨fun h => h.calibrated,?_⟩
  intro w e sig b k v hb _ edge step
  obtain ⟨strong,cpu⟩ := ParkInstallTick.checks (b := b) step hb.1 hb.2.1 edge
  exact VisitInvariant.ordinary hb edge cpu strong.1.2 step.1.1.1.check.priv.2
    step.1.1.2.roles (step.2.accounts.mono fun _ hp => .inl hp)
    (step.2.accounts.mono fun _ hp => .inr (.inl hp))

end Kernel.Proofs.Direct.RunGuardCold
