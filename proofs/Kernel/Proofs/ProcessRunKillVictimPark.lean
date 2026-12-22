import Kernel.Proofs.ProcessRunKillVictimConditions
import Kernel.Proofs.RunGuardPhysicalReapSaved
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.ProcessRunKillVictimPeers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall SavedFrame)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits PhysicalTick VisitInvariant)
open Kernel.Proofs.Direct.RunGuardCold (ReapMemory ReapTables ReapStable)
open Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

omit [Kernel.Proofs.NetworkConfig] in
theorem reapStable_call (i : Fin 16) {p : Addr} (hp : ReapStable p) : OutsideCall i p ∧ Inputs p := by
  have r := hp.range
  have tf := procTF_nat i
  have ii := i.isLt
  rcases hp with f | ⟨t,win⟩ | ⟨t,fd⟩
  · refine ⟨?_,ReapTables.filterInput f⟩
    unfold Window at f
    unfold OutsideCall OutsideTF Window
    omega
  · refine ⟨?_,.inl (Direct.ProcessRun.role_workspace ⟨t,win⟩)⟩
    have tt := t.isLt
    unfold Window at win
    unfold OutsideCall OutsideTF Window
    omega
  · refine ⟨?_,ReapTables.fdInput fd⟩
    have tt := t.isLt
    unfold SlotModel.ProcessRun.fdBytes Window at fd
    unfold OutsideCall OutsideTF Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem driver_low (i : Fin 16) {p : Addr} (hp : RunService.DriverWord p) : CallLow i p := by
  have rg := hp.range
  have tf := procTF_nat i
  refine ⟨?_,hp.input,by omega⟩
  unfold OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem filter_low (i : Fin 16) {p : Addr} (hp : Window 0x62a9c0 22 p) : CallLow i p := by
  have tf := procTF_nat i
  refine ⟨?_,ReapTables.filterInput hp,by unfold Window at hp; omega⟩
  unfold Window at hp
  unfold OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem fds_low {i v : Fin 16} {p : Addr} (hp : SlotModel.ProcessRun.fdBytes v p) :
    CallLow i p := by
  have tf := procTF_nat i
  have ii := i.isLt
  have vv := v.isLt
  refine ⟨?_,ReapTables.fdInput hp,by unfold SlotModel.ProcessRun.fdBytes Window at hp; omega⟩
  unfold SlotModel.ProcessRun.fdBytes Window at hp
  unfold OutsideCall OutsideTF Window
  omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n q : Nat}
  {b d z u f : PlatformState} {i v : Fin 16} {ip : Addr} {t : Nat}

theorem victimSaved (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external) (s : Fin 16) :
    Frame (SavedFrame s) d.cpu.external u.cpu.external := by
  obtain ⟨_,_,_,atc,orph⟩ := out.splitAt
  obtain ⟨_,rel,mt⟩ := atc.release
  have ha := Kill.stack
  refine Frame.trans ((rel.frame ha).mono ?_) (Frame.trans
    (mt.mem.mono fun _ hp => SavedFrame.input hp) (Frame.trans ((orph.clean.table ha).mono ?_)
      (Frame.trans ((ProcessRun.Orphan.result_fixed _ v 9).mono ?_)
        (mem.mono fun _ hp => SavedFrame.input hp))))
  · intro r hp
    have := ha.lo
    unfold SavedFrame Window at hp
    rw [procTF_nat] at hp
    unfold ProcessRun.releaseFixed FsRecovery.Close.OutsideTable Window
    exact ⟨by omega,by omega,by omega,by omega⟩
  · intro r hp
    unfold SavedFrame Window at hp
    rw [procTF_nat] at hp
    unfold Window
    rw [UserMap.count_nat]
    omega
  intro r hp
  unfold SavedFrame Window at hp
  rw [procTF_nat] at hp
  unfold ProcessRun.Orphan.fixed Window
  exact ⟨fun _ => by omega,by omega⟩

theorem victimReapMemory (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external) :
    ReapMemory d.cpu.external u.cpu.external := by
  obtain ⟨_,_,_,atc,orph⟩ := out.splitAt
  obtain ⟨_,rel,mt⟩ := atc.release
  obtain ⟨filter,dead⟩ := (ReapTables.cleaned Kill.stack orph.clean
    ((ReapTables.released Kill.stack rel).keep (mt.mem.mono fun _ hp => ReapTables.filterInput hp)
      (fun _ => mt.mem.mono fun _ hp => ReapTables.fdInput hp))).finished out.roles mem
  exact ⟨filter,dead⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailReapMemory (tail : Frame (fun p => OutsideCall i p ∧ Inputs p) u.cpu.external f.cpu.external) :
    ReapMemory u.cpu.external f.cpu.external :=
  ReapMemory.ofFrame (tail.mono fun _ hp => reapStable_call i hp)

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem parkLocal (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (span : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l d) :
    Kernel.Proofs.Direct.RunGuardCold.ParkLocal (traceWith e sig b) l d := by
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (Kill.role_words h.roles i).1.trans ((Direct.ProcessRun.field_load _ i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec h.issued.start.origin.runnable))
  exact entry.answerLocal span h.selected.ready.core.priv run h.roles
    (fun v ne => h.frame.mono fun _ hp => let o := held_outside ne hp; ⟨⟨⟨o.1,o.2.1⟩,o.2.2⟩,hp.input⟩)
    (fun _ _ => h.frameLow fun _ hp => fds_low hp)
    (h.frameLow fun _ hp => driver_low i hp) (h.frameLow fun _ hp => filter_low i hp)

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
