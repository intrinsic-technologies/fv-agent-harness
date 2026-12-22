import Kernel.Proofs.ProcessSetupExitRelease
import Kernel.Proofs.ProcessSwitchExitPeer
import Kernel.Proofs.NicAdminCleanupTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup.Exit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FaultDispatch (ExitStack SurvivorBytes)
open SlotModel.ProcessRun (OrphanEntry exit_room drop_frame outsideDrop close_frame closeRam)
open SlotModel.FsRecovery.Close (Room)
open SlotModel.Schedule (ParkedBytes stateWord)
open RunGuardCold.CleanupTables (tableBytes_offExit tableBytes_orphan)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Fin 16} {p a ret : Addr} {m : Ram} {k j l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Retained.table (hp : Retained p) : FsRun.TableBytes p :=
  .inl (.inr ⟨hp.1,by have := hp.2.1; omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem Retained.input (hp : Retained p) : Inputs p := hp.table.records.input

omit [Kernel.Proofs.NetworkConfig] in
theorem close {u v : View} (linked : LinkedInodes u.ram) (ha : ExitStack a)
    (rel : SlotModel.ProcessRun.Released u i a ret v) : Frame Retained u.ram v.ram := by
  obtain ⟨z,files,small,dir⟩ := rel.trace
  have room := exit_room ha
  have st := Room.next (n := 72) room
  have := ha.lo
  have := ha.word
  have entered : Frame Retained u.ram (closeRam u a) := by
    apply (close_frame ha u).mono
    intro q hp
    have := hp.2.1
    unfold Window
    omega
  have swept := entered.trans (result (linked.frame entered) files.effect st)
  have dropped : Frame Retained z.ram (SlotModel.ProcessRun.dropCwd z.ram i a) := by
    apply (drop_frame room small).mono
    intro q hp
    have lo := hp.1
    have hi := hp.2.1
    exact ⟨by unfold Window; omega,hp.2.2 _ small,by unfold Window; omega⟩
  have pre := swept.trans dropped
  exact pre.trans (release (linked.frame pre) dir.effect small (st.inode (by decide)))

theorem orphan {code : BitVec 32} (h : LinkedInodes x.cpu.external) (ha : ExitStack a)
    (out : OrphanEntry w e i a ret x y)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result y.cpu.external i code) m) :
    Frame Retained x.cpu.external m := by
  obtain ⟨c,entry,clean⟩ := out.cleanup
  obtain ⟨v,rel,mt⟩ := entry.release
  have released : Frame Retained x.cpu.external v.ram :=
    close (u := view x) (v := v) (i := i) (ret := ret) h ha rel
  have matched : Frame Retained v.ram c.cpu.external :=
    mt.mem.mono fun _ hp => hp.input
  have unmap : Frame Retained c.cpu.external y.cpu.external :=
    clean.effect.frame.mono fun _ hp => tableBytes_offExit ha hp.table
  have scan : Frame Retained y.cpu.external (SlotModel.ProcessRun.Orphan.result y.cpu.external i code) :=
    (SlotModel.ProcessRun.Orphan.result_fixed y.cpu.external i code).mono
      fun _ hp => tableBytes_orphan hp.table
  exact (((released.trans matched).trans unmap).trans scan).trans
    (mem.mono fun _ hp => hp.input)

theorem start (h : ServiceAt w e sig b k j l) :
    LinkedInodes (traceWith e sig b j).cpu.external :=
  linked h.initial h.entry.src.resources.tables.dir h.entry.src.resources.tables.boot.key

theorem state (h : ServiceAt w e sig b k j l) (v : Fin 16) :
    stateWord (traceWith e sig b j).cpu.external v =
      if v.val < 3 then 1 else 0 := by
  have fr : Frame (ParkedBytes v) (traceWith e sig b k).cpu.external
      (traceWith e sig b j).cpu.external := h.records.mono fun _ hp => by
    have := hp.bounds
    exact ⟨by omega,by omega⟩
  have now := h.topology.2.2.1 v
  refine (fr.load (n := 32) (ParkedBytes.state v)).trans ?_
  change memLoad _ (ProcessRun.fieldAddr v 688) 32 = _
  rw [ProcessRun.field_load _ v (off := 688) (by decide)]
  split
  next lt => rw [ite_eq_left lt] at now; exact congrArg UInt32.toBitVec now.2
  next ge => rw [ite_eq_right ge] at now; exact congrArg UInt32.toBitVec now

theorem ready (h : ServiceAt w e sig b k j l) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 := state h 1

theorem live (h : ServiceAt w e sig b k j l) :
    Transport.live ProcessRun.lm (traceWith e sig b j) 1 :=
  (SlotModel.ProcessRun.Orphan.frame_live (c := traceWith e sig b j) (.refl _) 1).mpr
    (.inl (ready h))

omit [Kernel.Proofs.NetworkConfig] in
theorem parked (hp : ParkedBytes i p) : SurvivorBytes i p :=
  ProcessSwitch.IssueBytes.survivor (.inr hp)

end Kernel.Proofs.Direct.ProcessSetup.Exit
