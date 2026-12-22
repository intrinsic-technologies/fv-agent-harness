import Kernel.Proofs.ProcessRunExitEntry
import Kernel.Proofs.ProcessRunExecResources

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr field fieldAddr lm)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep OutsideCall GuardBytes)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (Resources CleanupStep cleanupCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

def outsideExit (i : Fin 16) (p : Addr) : Prop :=
  (OutsideCall i p ∧ ¬ Window 0x123ff08 16 p) ∧ Inputs p

omit [Kernel.Proofs.NetworkConfig] in
theorem stackInside : Inside Inputs 0x123ff08 8 :=
  ⟨by decide,by decide,fun _ lo hi => SlotModel.Workspace.input (.inr (.inl
    ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩))⟩

structure AtExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (d : PlatformState) : Prop where
  issued : IssuedCall w e sig b j i n ip
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = d
  history : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d
  length : j + 189 ≤ l
  selected : SlotModel.Selected w e i d
  conditions : UserRun.Conditions w sig l d
  pc : d.cpu.RIP = 0x200f70
  sp : d.cpu.GPR[4] = 0x123ff08
  arg : d.cpu.GPR[7] = entryAddr i
  ret : memLoad d.cpu.external 0x123ff08 64 = 0x201d6f
  frame : Frame (outsideExit i) (traceWith e sig b j).cpu.external d.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr}

namespace AtExit
variable (h : AtExit w e sig b j n i ip l d)
include h

theorem records :
    Frame (fun q => FsRun.Records q ∧ OutsideCall i q)
      (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro q hq
  refine ⟨⟨hq.2,fun win => ?_⟩,hq.1.input⟩
  have r := hq.1
  unfold FsRun.Records at r
  unfold Window at win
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

theorem stateWord :
    memLoad d.cpu.external (fieldAddr i 688) 32 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr i 688) 32 := by
  have area := Direct.ProcessRun.field_workspace i (off := 688) (n := 4) (by omega)
  apply h.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro q lo hi
  have pt := Direct.Schedule.procTF_nat i
  have iu := i.isLt
  rw [Direct.ProcessRun.field_nat i (by omega : 688 ≤ 912)] at lo hi
  refine ⟨⟨?_,?_⟩,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  · unfold OutsideCall Direct.Schedule.OutsideTF Window
    omega
  · unfold Window
    omega

theorem rootWord :
    memLoad d.cpu.external (fieldAddr i 728) 64 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr i 728) 64 := by
  have area := Direct.ProcessRun.field_workspace i (off := 728) (n := 8) (by omega)
  apply h.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro q lo hi
  have pt := Direct.Schedule.procTF_nat i
  have iu := i.isLt
  rw [Direct.ProcessRun.field_nat i (by omega : 728 ≤ 912)] at lo hi
  refine ⟨⟨?_,?_⟩,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  · unfold OutsideCall Direct.Schedule.OutsideTF Window
    omega
  · unfold Window
    omega

theorem runnable (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i) :
    field d i lm.procStateOff = 1 := by
  have st := h.stateWord
  exact UInt32.toBitVec_inj.mp ((Direct.ProcessRun.field_load d i (off := 688) (by decide)).symm.trans
    (st.trans ((Direct.ProcessRun.field_load _ i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec src.user.runnable))))

theorem current : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 := by
  refine (SysTransition.same_current (h.frame.mono fun p hp => ⟨⟨hp.outside i,fun win => ?_⟩,
    hp.input⟩)).trans h.issued.start.origin.current
  apply (SlotModel.ProcessRun.guard_outside_exec hp i).2
  unfold Window at win ⊢
  omega

theorem root (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i) :
    memLoad d.cpu.external (UserMap.cr3Addr i) 64 = c6iMetalLayout.slotPml4 i := by
  have addr : UserMap.cr3Addr i = fieldAddr i 728 := by
    apply BitVec.eq_of_toNat_eq
    rw [UserMap.cr3_nat,Direct.ProcessRun.field_nat i (by omega)]
  rw [addr]
  exact h.rootWord.trans src.peers.active.root

theorem faultResources (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i) :
    Resources i d.cpu.external := by
  have u := h.resources hb src
  exact ⟨u.io.data,⟨u.root,u.io.data.slot⟩,u.directory i (h.runnable src),u.tables.files,
    u.tables.balanced,u.tables.ends,u.tables.boot.fs⟩

end AtExit
end Kernel.Proofs.Direct.SlotModel.ProcessExit
