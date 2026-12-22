import Kernel.Proofs.RunGuardPhysicalTeardownPhase
import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.DmaRunAdminOpen
import Kernel.Proofs.EgressRunAdminHeld
import Kernel.Proofs.EgressRunTxProgrammed
import Kernel.Proofs.NetRunDestroy
import Kernel.Proofs.EgressRunRegisters

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open scoped Service
open NetRun.Destroy (Pending)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {n : Nat}
  {cmd : DestroyCommand} {A : Prop}

theorem Phase.capture (old : Phase A d p n) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg m)
    (head : Pending cmd d) (bytes : NetRun.Destroy.Bytes cmd m)
    {s : Kernel.Proofs.Checked.Ena.Step cfg m} (dev : s.nic = d)
    (fr : Frame DmaRun.InputByte m s.ram) (config : Frame NicBar.ConfigBytes m s.ram)
    (program : TxProgrammed d) (openAQ : d.ctrl.wedged = false) :
    Phase True (adminPart s i).nic p n := by
  subst d
  have request := head.owed dma (bytes.frame fr)
  refine old.prepare (admin_held s i dma ?_) ?_
  · intro t live
    exact DmaRun.TeardownAt.ofOwed s dma (regs.keep config) head.head
      (Option.some.inj (live.symm.trans head.tail)) request program.stopped
  intro live _
  cases cmd with
  | cq =>
    have bad : s.nic.ctrl.txSqDestroyed = true := head.sq
    rw [live.enabled] at bad
    contradiction
  | sq =>
    have wait : DmaRun.Waiting cfg s.nic s.ram := by
      intro t tail
      exact ⟨.sq,head.head,Option.some.inj (tail.symm.trans head.tail),request⟩
    have post := DmaRun.sq_status (s := s) dma (fun _ => regs.keep config) wait
      (.inl ⟨head.head,head.tail⟩) i (fun _ => openAQ)
    exact post.imp_right fun h => ⟨h.1.trans live.enabled,fun _ => h.2⟩

theorem Phase.bell (old : Phase A d p n) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg m)
    (rd : d.ctrl.readRequest = none) (empty : d.ctrl.adminTail = none)
    (events : barEvents cfg m = [DmaRun.bell cmd])
    (pending : Pending cmd (DmaRun.post d cmd)) (bytes : NetRun.Destroy.Bytes cmd m)
    (program : TxProgrammed d) (openAQ : ReadyToFetch d p → d.ctrl.wedged = false) :
    Phase True (prepared cfg d m i).nic p n := by
  let a := captured cfg d m
  cases condition : d.ctrl.wedged
  case true =>
    have same : a.nic = d := by
      unfold a captured
      rw [events]
      exact DmaRun.admin_wedged (beginStep cfg d m) cmd condition
    have read : a.nic.ctrl.readRequest = none := by rw [same]; exact rd
    have noPost : adminPart a i = a := by simp only [adminPart,same,empty]
    have idle : Phase True d p n := by
      rcases old with ⟨ready,_,_⟩ | done
      · exact absurd (openAQ ready) (by simp [condition])
      · exact .inr done
    apply idle.view
    exact (prepared_view i read).trans (congrArg txView
      ((congrArg (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic) noPost).trans same))
  have capturedDev : a.nic = DmaRun.post d cmd := by
    unfold a captured
    rw [events]
    exact DmaRun.admin_handle (beginStep cfg d m) cmd pending.idle empty condition
  have read : a.nic.ctrl.readRequest = none := by rw [capturedDev]; exact rd
  have same : Phase A (DmaRun.post d cmd) p n := by
    refine old.prepare ⟨rfl,rfl,fun _ eq => ⟨eq,rfl⟩⟩ ?_
    intro ready why
    refine .inr ⟨ready.enabled,?_⟩
    intro active
    rcases why active with ⟨_,bad⟩ | bad
    · rw [empty] at bad
      contradiction
    · exact .inr bad
  have config : Frame NicBar.ConfigBytes m a.ram := by
    apply capture_config
    rw [events]
    intro ev mem
    rw [List.mem_singleton.mp mem]
    cases cmd <;> decide
  have inputs : Frame DmaRun.InputByte m a.ram := (DmaRun.capture_inputs cfg d m).2
  have post : TxProgrammed (DmaRun.post d cmd) :=
    ⟨program.queue,program.latch,program.stopped⟩
  exact (same.capture i dma regs pending bytes capturedDev inputs config post condition).view
    (prepared_view i read)

theorem Phase.poll (old : Phase True d p n) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg m)
    (rd : d.ctrl.readRequest = none) (events : barEvents cfg m = [])
    (wait : DmaRun.Waiting cfg d m) (program : TxProgrammed d) (openAQ : DmaRun.AdminOpen d) :
    Phase True (prepared cfg d m i).nic p n := by
  have cap : captured cfg d m = beginStep cfg d m := by rw [captured,events]; rfl
  have same := prepared_view (cfg := cfg) (d := d) (m := m) i (by rw [cap]; exact rd)
  rw [cap] at same
  apply Phase.view _ same
  refine old.prepare (admin_held (beginStep cfg d m) i dma ?_) ?_
  · intro t live
    obtain ⟨cmd,head,door,owed⟩ := wait t live
    exact DmaRun.TeardownAt.ofOwed (beginStep cfg d m) dma regs head door owed program.stopped
  intro live why
  exact (DmaRun.sq_status (s := beginStep cfg d m) dma (fun _ => regs) wait
    (why trivial) i openAQ).imp_right
    fun h => ⟨h.1.trans live.enabled,fun _ => h.2⟩

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
