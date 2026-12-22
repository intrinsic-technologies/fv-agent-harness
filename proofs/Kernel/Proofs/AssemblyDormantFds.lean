import Kernel.Proofs.AssemblyPidInitial
import Kernel.Proofs.PrepMsrKillFamily
import Kernel.Proofs.FsRecoveryFork
import Kernel.Proofs.ProcessRunTail
import Kernel.Proofs.UserRunInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {v : Fin 16} {P : Addr → Prop}

open SlotModel.ProcessRun (fdBytes same_entry)
open SlotModel.Kill (stateWord)
open Kernel.Spec.Guarantees.Transport (fdAddr)

def DormantFds (m : Ram) : Prop :=
  ∀ i, stateWord m i = 0 ∨ stateWord m i = 3 →
    ∀ d, (ramReadU16 m (fdAddr FsRun.lm i d)).toNat = 0

theorem DormantFds.first (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    DormantFds (traceWith e sig b k).cpu.external := by
  have src := installedAtFirst hb (RunGuardCold.adminPath hb sig) first
  have top := src.2.1.2.first.topology
  obtain ⟨⟨_,_,_,install⟩,_⟩ := src
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,scheduled,_,entry⟩ := launch.via
  have roles := scheduled.service.files.roles.frame
    (entry.frame.mono fun _ hp => PidRun.launchBytes (.inr hp))
  intro i dead d
  rw [(FsRun.boot_fd top i d).1]
  apply Classical.byContradiction
  intro nz
  have endpoints := FsRun.endpoint_cases (i := i) (fd := d) rfl nz
  have small : i.val < 3 := by omega
  have run : stateWord (traceWith e sig b k).cpu.external i = 1 :=
    (ProcessRun.field_load _ i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (roles.table.role i small).1)
  rw [run] at dead
  exact (by decide : ¬ ((1 : BitVec 32) = 0 ∨ (1 : BitVec 32) = 3)) dead

omit [Kernel.Proofs.NetworkConfig] in
theorem DormantFds.frame {m r : Ram} (h : DormantFds m)
    (roles : Frame ProcessRun.RoleBytes m r) (fds : ∀ i, Frame (fdBytes i) m r) :
    DormantFds r := by
  intro i dead d
  rw [(SlotModel.Kill.role_words roles i).1] at dead
  rw [← FsRecovery.entry_number,same_entry (fds i) d,FsRecovery.entry_number]
  exact h i dead d

theorem DormantFds.user (h : DormantFds x.cpu.external) {o : StepObs}
    (log : UserRun.UserEdge w e sig b v k x y o) : DormantFds y.cpu.external := by
  apply h.frame
  · apply log.frame.mono
    rintro p ⟨i,hp⟩
    left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold Window at hp
    omega
  intro i
  apply log.frame.mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold fdBytes Window at hp
  omega

end Kernel.Proofs.Direct.NetRun.DenialVisit
