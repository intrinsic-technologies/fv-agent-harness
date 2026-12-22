import Kernel.Proofs.ProcessRunKillVictimTicks
import Kernel.Proofs.PrepMsrKillRelease
import Kernel.Proofs.UserFaultResources

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep Origin OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem victimAddr_entry {t : Nat} (ht : t < 16) : victimAddr t = entryAddr ⟨t,ht⟩ := by
  change BitVec.ofNat 64 (912 * t) + BitVec.ofNat 64 0x20d210 =
    BitVec.ofNat 64 (0x20d210 + 912 * t)
  rw [BitVec.add_comm, BitVec.ofNat_add]

theorem state_word (m : Ram) {t : Nat} (ht : t < 16) : stateAt m t = Kill.stateWord m ⟨t,ht⟩ := by
  unfold stateAt
  rw [show scanRow t + 0x20d4c0 = fieldAddr ⟨t,ht⟩ 688 from row_field ht 0 (by omega)]

theorem parent_word (m : Ram) {t : Nat} (ht : t < 16) : parentAt m t = Kill.parentWord m ⟨t,ht⟩ := by
  unfold parentAt
  rw [show scanRow t + 0x20d4c8 = fieldAddr ⟨t,ht⟩ 696 from row_field ht 8 (by omega)]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

namespace AtVictim
variable [Kernel.Proofs.NetworkConfig]
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem records :
    Frame (fun q => FsRun.Records q ∧ OutsideCall i q)
      (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro q hq
  have r := hq.1
  unfold FsRun.Records at r
  refine ⟨⟨⟨hq.2,fun win => ?_⟩,fun win => ?_⟩,hq.1.input⟩
  · unfold Window at win
    omega
  · unfold Window at win
    omega

theorem resources (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i) :
    Assembly.Slice.UserResources w d := by
  have fr := h.records
  have u := src.resources
  have start := BootLayout.resourceIssued u.io u.dma h.issued
  apply u.keep (u.tables.of_present (fr.mono fun _ hq => ⟨hq.records,hq.call i⟩)
    h.selected.ready.present) (BootLayout.resourcePidSpan hb.1 start.1 start.2 h.history)
  exact fr.mono fun _ hq => ⟨hq.records,hq.call i⟩

theorem roles : Frame RoleBytes (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro q hq
  obtain ⟨k,win⟩ := hq
  have tf := Direct.Schedule.procTF_nat i
  have ii := i.isLt
  have kk := k.isLt
  unfold Window at win
  refine ⟨⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  all_goals (try unfold Direct.Schedule.OutsideTF)
  all_goals (try unfold Window)
  all_goals omega

theorem counter : Frame (Window 0x20d1f4 4) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro q hq
  have tf := Direct.Schedule.procTF_nat i
  unfold Window at hq
  refine ⟨⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩,SlotModel.Workspace.input (.inl (by omega))⟩
  all_goals (try unfold Direct.Schedule.OutsideTF)
  all_goals (try unfold Window)
  all_goals omega

theorem family (fam : Kill.Family (traceWith e sig b j).cpu.external) :
    Kill.Family d.cpu.external :=
  fam.frame h.roles h.counter

theorem killVictim (fam : Kill.Family (traceWith e sig b j).cpu.external)
    (vc : VictimCallAt (traceWith e sig b) j i t) :
    Kill.Victim i ⟨t,vc.2.2.1.1⟩ d.cpu.external := by
  have ht : t < 16 := vc.2.2.1.1
  obtain ⟨st,_,pp⟩ := Kill.role_words h.roles ⟨t,ht⟩
  have pi := (Kill.role_words h.roles i).2.1
  have used : stateAt (traceWith e sig b j).cpu.external t ≠ 0 := vc.2.2.1.2.1.1
  have par : parentAt (traceWith e sig b j).cpu.external t =
      callerPid (traceWith e sig b j).cpu.external (entryAddr i) := vc.2.2.2.1
  have alive : stateAt (traceWith e sig b j).cpu.external t ≠ 3 := vc.2.2.2.2.2
  rw [state_word _ ht] at used alive
  rw [parent_word _ ht] at par
  have hit : Kill.MatchChild i ⟨t,ht⟩ d.cpu.external :=
    ⟨by rw [st]; exact used,by rw [pp,pi]; exact par,by rw [st]; exact alive⟩
  exact (h.family fam).victim h.issued.start.origin h.roles hit

theorem victimResources (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    {v : Fin 16} (kv : Kill.Victim i v d.cpu.external) :
    FaultDispatch.Resources v d.cpu.external := by
  have u := h.resources hb src
  have read := field_load d v (off := 688) (by decide)
  have live : Transport.live lm d v :=
    kv.live.imp (fun r => UInt32.toBitVec_inj.mp (read.symm.trans r))
      (fun r => UInt32.toBitVec_inj.mp (read.symm.trans r))
  exact ⟨u.io.data,⟨u.root,u.io.data.slot⟩,u.cwd v live,u.tables.files,
    u.tables.balanced,u.tables.ends,u.tables.boot.fs⟩

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
