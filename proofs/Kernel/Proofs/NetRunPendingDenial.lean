import Kernel.Proofs.NetRunSaved
import Kernel.Proofs.ScheduleRunHeld
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.FlowCertAssemblyPeerFrame
import Kernel.Proofs.FlowCertAssemblyPeerState
import Kernel.Proofs.NetRunRefusal
import Kernel.Proofs.ScheduleRunParkFrame
import Kernel.Proofs.ScheduleRunWaitingFrame

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Denial
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes modeAddr mode_nat stateWord OutsideScan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {v i : Fin 16} {m n r : Ram}

def Pending (v : Fin 16) (m : Ram) : Prop :=
  Saved v m ∧ memLoad m (modeAddr v) 32 = 0

theorem rax_nat (v : Fin 16) : (procTF v + 112).toNat = 0x20d410 + 912*v.val + 112 := by
  change (BitVec.ofNat 64 (0x20d210 + 912*v.val) + BitVec.ofNat 64 512 +
    BitVec.ofNat 64 112).toNat = _
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem rax_held (v : Fin 16) : Inside (HeldBytes v) (procTF v + 112) 8 := by
  have hv := v.isLt
  unfold Inside
  rw [rax_nat]
  refine ⟨by omega,by omega,fun p lo hi => .inr ?_⟩
  unfold Window
  rw [procTF_nat]
  omega

theorem mode_held (v : Fin 16) : Inside (HeldBytes v) (modeAddr v) 4 := by
  have hv := v.isLt
  unfold Inside
  rw [mode_nat]
  refine ⟨by omega,by omega,fun p lo hi => .inr ?_⟩
  unfold Window
  rw [procTF_nat]
  omega

theorem Pending.held (fr : Frame (HeldBytes v) m n) (h : Pending v m) : Pending v n :=
  ⟨(fr.load (n := 64) (rax_held v)).trans h.1,(fr.load (n := 32) (mode_held v)).trans h.2⟩

theorem Pending.peer (f : Assembly.Slice.PeerFrame v m n) (h : Pending v m) : Pending v n :=
  h.held f.held

def PendingKept (i : Fin 16) (m n : Ram) : Prop :=
  ∀ v : Fin 16, v ≠ i → stateWord m v = 1 → Pending v m → Pending v n

def PendingAll (m n : Ram) : Prop :=
  ∀ v : Fin 16, stateWord m v = 1 → Pending v m → Pending v n

theorem PendingKept.ofPeer (fr : ∀ v, v ≠ i → Assembly.Slice.PeerFrame v m n) :
    PendingKept i m n :=
  fun v ne _ h => h.peer (fr v ne)

theorem PendingAll.kept (h : PendingAll m n) : PendingKept i m n :=
  fun v _ run p => h v run p

theorem PendingAll.ofFrame {P : Addr → Prop} (sub : ∀ v p, HeldBytes v p → P p)
    (fr : Frame P m n) : PendingAll m n :=
  fun v _ h => h.held (fr.mono (sub v))

theorem held_outside (v : Fin 16) {p : Addr} {lo len : Nat} (hp : HeldBytes v p)
    (above : 0x20d410 + 912*16 ≤ lo) (below : lo + len ≤ 0x1a00000) : ¬ Window lo len p := by
  have hv := v.isLt
  intro hit
  unfold Window at hit
  rcases hp with boot | tf
  · unfold BootPT.area at boot
    omega
  · unfold Window at tf
    rw [procTF_nat] at tf
    omega

theorem PendingAll.scan (fr : Frame OutsideScan m n) : PendingAll m n :=
  PendingAll.ofFrame (fun v _ hp => ⟨hp.input,held_outside v hp (by decide) (by decide)⟩) fr

theorem PendingAll.park (fr : Frame RunGuardCold.ParkOutside m n) : PendingAll m n :=
  PendingAll.ofFrame (fun v _ hp => ⟨hp.input,held_outside v hp (by decide) (by decide)⟩) fr

variable [Kernel.Proofs.NetworkConfig]

theorem queued_pending {w : InitialWorld} {e : PlatformEnv} {s : TraceStates} {j : Nat}
    {d : PlatformState} (q : SysTransition.Queued w e s j i SysTransition.denied d)
    (peers : Assembly.Slice.PeerState i d) : Pending i d.cpu.external :=
  ⟨Kernel.Proofs.Direct.NetRun.saved_refusal q,peers.mode⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Denial
