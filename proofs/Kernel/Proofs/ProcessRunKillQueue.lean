import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.ProcessRunKillPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall)
open Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

theorem killQueue (db : ∀ {w e sig b}, Booted pin w e b → DebugProtection w e sig b) :
    QueueRow (fun r i s k => r = 26 ∧ ((∃ v cost, Rejected s k v cost) ∨ ScanCall s k i))
      Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip entry call ok src
  have ent := entry.backedVisit.forgetBacking
  obtain ⟨nr0,kind⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  obtain ⟨m,pos,path⟩ := killTyped call nr kind
  have phys := ordinaryCallPlan ent (db ent.here.boot) path.history fun s => s
  refine ⟨m,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,typed,_,r,visit⟩
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨sys,registered⟩ := visit.commons ent.here.boot ent.src.user chk ent.src.registered
  have pick : KillPick w e sig b j n i ip r 1 l d :=
    ⟨ent.here,ent.src,visit.history,by have := visit.length; omega,visit,sys,registered,
      visit.peers ent.src.peers⟩
  have priv : d.cpu.CPL = 0 := visit.result.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (field_load d i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec visit.runnable)
  have roles := visit.frame.mono fun _ hq => role_call i hq
  have fds : ∀ v, v ≠ i → Frame (SlotModel.ProcessRun.fdBytes v)
      (traceWith e sig b j).cpu.external d.cpu.external := by
    intro v ne
    apply visit.frame.mono
    intro p hp
    have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
    have := i.isLt
    have := v.isLt
    unfold SlotModel.ProcessRun.fdBytes Window at hp
    refine ⟨?_,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
    unfold outsideKill OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  have driver : Frame RunService.DriverWord (traceWith e sig b j).cpu.external d.cpu.external := by
    intro p hp
    refine visit.frame p ⟨?_,hp.input⟩
    have rg := hp.range
    unfold outsideKill OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have filter : Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external := by
    apply visit.frame.mono
    intro q hq
    unfold Window at hq
    refine ⟨?_,SlotModel.Workspace.input (.inl (by omega))⟩
    unfold outsideKill OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have hw : valid w := ent.here.boot.1
  have tx : Frame EgressRun.TxIndices (traceWith e sig b j).cpu.external d.cpu.external := by
    apply visit.frame.mono
    intro q hq
    unfold EgressRun.TxIndices Window at hq
    refine ⟨?_,SlotModel.Workspace.input (.inl (by omega))⟩
    unfold outsideKill OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have quiet : Span e sig (RunService.QuietCpu e sig) (j+1) (traceWith e sig b (j+1)) l d :=
    typed.map fun _ _ _ _ _ s => by
      rcases s with pre | leaf
      · exact (SysTransition.Driver.Framed.Prefix.passive (b := b) hw pre).1.toQuietCpu
      · exact (NetRun.DenialVisit.RowLeaf.checked (b := b) hw leaf).2.toQuietCpu
  have cut : QueueCut e sig b l d := by
    refine (src.entry entry).quiet ent.here.boot quiet (fun s => s) ?_ ?_
    · intro p hp
      refine (driver p hp).trans (entry.log.frame p (.inl ?_)).symm
      have := hp.range
      change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
      omega
    · intro p hp
      refine (tx p hp).trans (entry.log.frame p (.inl ?_)).symm
      change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
      unfold EgressRun.TxIndices Window at hp
      omega
  exact ⟨⟨_,pick.answer (by decide)⟩,
    transferHeld ent.src (by rw [nr]; decide) (ent.cut span).actual priv roles
      (fun v ne => visit.held v ne),
    entry.answerLocal span priv run roles (fun v ne => visit.held v ne) fds driver filter,cut⟩

end Kernel.Proofs.Direct.SlotModel.ProcessKill
