import Kernel.Proofs.ScheduleRunSwitchCall
import Kernel.Proofs.ScheduleRunCurrent
import Kernel.Proofs.ScheduleRunFinish
import Kernel.Proofs.ScheduleRunSave
import Kernel.Proofs.ScheduleRunExitSwitch
import Kernel.Proofs.FxStateFrames
import Kernel.Proofs.SysTransitionTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_load field lm role_inside RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Parked (i : Fin 16) (processId : BitVec 32) (result : Addr) (m : Ram) : Prop where
  run : memLoad m (fieldAddr i 688) 32 = 1
  pid : memLoad m (fieldAddr i 692) 32 = processId
  rax : memLoad m (procTF i + 112) 64 = result
  mode : memLoad m (modeAddr i) 32 = 0

def ParkedBytes (i : Fin 16) (p : Addr) : Prop :=
  Window (0x20d210 + 912*i.val + 624) 8 p ∨
  Window (0x20d210 + 912*i.val + 688) 8 p ∨
  Window (0x20d210 + 912*i.val + 716) 4 p

variable {i j : Fin 16} {pid : BitVec 32} {result ret : Addr} {m n : Ram}
  {x y : View} {b c : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedBytes.bounds {p : Addr} (h : ParkedBytes i p) :
    0x20d210 + 912*i.val + 624 ≤ p.toNat ∧ p.toNat < 0x20d210 + 912*i.val + 720 := by
  unfold ParkedBytes Window at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedBytes.input {p : Addr} (h : ParkedBytes i p) : Inputs p := by
  have := h.bounds
  exact Workspace.input (.inl ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedBytes.state (i : Fin 16) : Inside (ParkedBytes i) (fieldAddr i 688) 4 := by
  unfold Inside
  rw [field_nat i (off := 688) (by decide)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨lo,by omega⟩)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedBytes.processId (i : Fin 16) : Inside (ParkedBytes i) (fieldAddr i 692) 4 := by
  unfold Inside
  rw [field_nat i (off := 692) (by decide)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedBytes.rax (i : Fin 16) : Inside (ParkedBytes i) (procTF i + 112) 8 := by
  have base := procTF_nat i
  have off : (procTF i + 112).toNat = (procTF i).toNat + 112 :=
    addr_sum (procTF i) 112 (by omega)
  unfold Inside
  rw [off]
  exact ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedBytes.mode (i : Fin 16) : Inside (ParkedBytes i) (modeAddr i) 4 := by
  unfold Inside
  rw [mode_nat]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inr ⟨by omega,by omega⟩)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Parked.frame (h : Parked i pid result m) (f : Frame (ParkedBytes i) m n) :
    Parked i pid result n :=
  ⟨(f.load (n := 32) (ParkedBytes.state i)).trans h.run,(f.load (n := 32) (ParkedBytes.processId i)).trans h.pid,
   (f.load (n := 64) (ParkedBytes.rax i)).trans h.rax,(f.load (n := 32) (ParkedBytes.mode i)).trans h.mode⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Parked.transfer (h : Parked i pid result m) (f : Frame Inputs m n) :
    Parked i pid result n := h.frame (f.mono fun _ hp => hp.input)

theorem Parked.of_answer {s : TraceStates} {k : Nat} {ip : Addr}
    (o : SysTransition.Origin s k i ip x) (a : SysTransition.AnswerAt s k i x result y)
    (mode : memLoad y.ram (modeAddr i) 32 = 0) :
    Parked i (field (s k) i lm.procPidOff).toBitVec result y.ram := by
  have f := a.guards.mono (Q := RoleBytes) fun _ hp => .inr hp
  refine ⟨?_,?_,a.words.result.read,mode⟩
  · exact (f.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (s k) i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))
  exact (f.load (n := 32) (role_inside i (off := 692) (by decide) (by decide))).trans
    (field_load (s k) i (off := 692) (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem Parked.call {target arg : Addr} (h : Parked i pid result m)
    (f : AtCall j m target ret arg y) : Parked i pid result y.ram := by
  refine h.frame (f.frame.mono ?_)
  intro p hp
  have := hp.bounds
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Parked.restored (h : Parked i pid result x.ram) (f : Restored j ret x y) :
    Parked i pid result y.ram := by
  refine ⟨(f.roles.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans h.run,
    (f.roles.load (n := 32) (role_inside i (off := 692) (by decide) (by decide))).trans h.pid,
    (f.preserved_rax i).trans h.rax,?_⟩
  by_cases same : i = j
  · subst j
    exact f.reset
  refine (f.frame.load ?_).trans h.mode
  unfold Inside OutsideRestore OutsideTF Window stackTF
  rw [mode_nat,mode_nat]
  simp only [BitVec.reduceToNat]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

variable {w : InitialWorld} {e : PlatformEnv} {rootSlot : Option (Fin 16)}

end Kernel.Proofs.Direct.SlotModel.Schedule
