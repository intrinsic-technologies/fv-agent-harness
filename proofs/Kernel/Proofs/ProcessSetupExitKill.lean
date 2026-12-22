import Kernel.Proofs.ProcessSetupExitCleanup
import Kernel.Proofs.AssemblyLocalKill
import Kernel.Proofs.ProcessRunKillVictimExit
import Kernel.Proofs.ProcessRunKillPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup.Exit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.ProcessKill
open SlotModel.Schedule (HeldBytes stateWord)
open ProcessRun (field_load field lm)
open NetRun.DenialVisit (ordinaryCallPlan debugProtection)
open ProcessSwitch (handlerEntry byUser)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.structureInstances false

theorem noVictim {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k j l t : Nat} (h : ServiceAt w e sig b k j l) :
    ¬ VictimCallAt (traceWith e sig b) j 0 t := by
  intro hit
  have ht := hit.2.2.1.1
  let v : Fin 16 := ⟨t,ht⟩
  have used : stateWord (traceWith e sig b j).cpu.external v ≠ 0 := by
    have nonzero := hit.2.2.1.2.1.1
    rw [state_word _ ht] at nonzero
    exact nonzero
  have small : v.val < 3 := by
    apply Nat.lt_of_not_ge
    intro large
    exact used ((state h v).trans (ite_eq_right (Nat.not_lt_of_ge large)))
  have live : Transport.live lm (traceWith e sig b j) v :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := traceWith e sig b j) (.refl _) v).mpr
      (.inl ((state h v).trans (ite_eq_left small)))
  have pp : field (traceWith e sig b j) v 696 = field (traceWith e sig b j) 0 lm.procPidOff := by
    have parent := hit.2.2.2.1
    rw [parent_word _ ht] at parent
    exact UInt32.toBitVec_inj.mp ((field_load (traceWith e sig b j) v (off := 696) (by decide)).symm.trans
      (parent.trans (field_load (traceWith e sig b j) 0 (off := 692) (by decide))))
  exact Nat.not_lt_of_ge (h.entry.src.user.system.roles.own_child (i := 0) (j := v)
    (.inl h.entry.src.user.runnable) live pp) small

theorem kill : ServiceCase (fun nr => nr = 26) := by
  intro w e sig b k j l n ip h call num
  have ent := handlerEntry h.entry
  have nr : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq (by simpa using num)
  have kind := (localKillCases (traceWith e sig b) j 0).resolve_right
    (fun ⟨_,victim⟩ => noVictim h victim)
  obtain ⟨_,_,path⟩ := killTyped call nr kind
  have phys := ordinaryCallPlan ent (debugProtection h.boot) path fun s => s
  obtain ⟨t,d,lo,hi,_,_,r,visit⟩ :=
    byUser phys (fun tick => tick.priv) rfl ent.here.covered h.lt h.user.1
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨sys,registered⟩ := visit.commons h.boot ent.src.user chk ent.src.registered
  have pick : KillPick w e sig b j n 0 ip r 1 t d :=
    ⟨ent.here,ent.src,visit.history,by have := visit.length; omega,visit,sys,registered,
      visit.peers ent.src.peers⟩
  have kept : Frame Retained (traceWith e sig b j).cpu.external d.cpu.external :=
    visit.records.mono fun _ hp => ⟨hp.table.records,hp.table.call 0⟩
  exact ⟨t,d,by omega,hi,initial kept h.initial,
    (visit.held 1 (by decide)).mono fun _ hp => HeldBytes.ofParked hp,
    .inl ⟨r,pick.answer (by decide)⟩⟩

end Kernel.Proofs.Direct.ProcessSetup.Exit
