import Kernel.Proofs.ScheduleRunPeerChange

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (CanResume FastSelection procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l : Nat}
  {b c : PlatformState} {u v t : Fin 16} {addr ret : Addr}
  (out : PeerChanged w e sig u v ret addr l b c)

include out

theorem PeerChanged.held (t : Fin 16) : Frame (HeldBytes t) b.cpu.external c.cpu.external :=
  (out.preserved t).held

theorem PeerChanged.parked {pid : BitVec 32} {ans : Addr}
    (pending : Parked t pid ans b.cpu.external) : Parked t pid ans c.cpu.external :=
  pending.held (out.held t)

theorem PeerChanged.state (t : Fin 16) : stateWord c.cpu.external t = stateWord b.cpu.external t :=
  (out.held t).load (n := 32) ((ParkedBytes.state t).mono fun _ hp => HeldBytes.ofParked hp)

theorem PeerChanged.mode (t : Fin 16) :
    memLoad c.cpu.external (modeAddr t) 32 = memLoad b.cpu.external (modeAddr t) 32 :=
  (out.held t).load (n := 32) ((ParkedBytes.mode t).mono fun _ hp => HeldBytes.ofParked hp)

theorem PeerChanged.word (t : Fin 16) (j : Nat) (lt : j < 22) :
    procWord t c.cpu.external j = procWord t b.cpu.external j := by
  have region : Inside (Window (procTF t).toNat 176) (procTF t) 176 :=
    ⟨(Direct.Schedule.procTF_inside t).1,(Direct.Schedule.procTF_inside t).2.1,
      fun _ lo hi => ⟨lo,hi⟩⟩
  exact (held_words (out.held t)).load (n := 64) (region.sub (8*j) 8 (by omega))

theorem PeerChanged.fast (jump : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (mode : memLoad b.cpu.external (modeAddr v) 32 = 0) : FastSelection v ret (view c) :=
  ⟨out.atRestore.pc,out.atRestore.saved.off,out.atRestore.saved.tf,out.atRestore.sp,
    out.outer,jump,(out.mode v).trans mode⟩

theorem PeerChanged.controlWord (t : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad c.cpu.external (fieldAddr t off) 64 = memLoad b.cpu.external (fieldAddr t off) 64 := by
  have area := InstallBytes.field t (off := off) (len := 8) (by omega)
  apply out.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo hi
  have h := area.2.2 p lo hi
  rw [ProcessRun.field_nat t (by omega : off ≤ 912)] at lo hi
  refine ⟨h.1.1,?_,h.1.2.2,h.2,?_⟩
  · unfold Window
    omega
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  by_cases eq : t.val = u.val <;> omega

end Kernel.Proofs.Direct.SlotModel.Schedule
