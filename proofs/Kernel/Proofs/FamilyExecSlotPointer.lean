import Kernel.Proofs.FamilyExecPrePtrPlan
import Kernel.Proofs.NicAdminMacCopySRead
import Kernel.Proofs.NicAdminMacFollowSlot
import Kernel.Proofs.SlotPhysPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (PtrCall ptr_keep_low)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

abbrev ExecPtrTickS (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  WithRx (NanoTime.Sys.WithControl
    (KernelCode.Checked D (fun a v => Workspace a ∨ J a v) w e sig
      (TameCheckS C PhysKeep D (fun a v => Workspace a ∨ J a v) w e sig)))

theorem ExecPtrTickS.old {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {k : Nat} {a c : PlatformState} {o : StepObs} (h : ExecPtrTickS C D J w e sig k a c o) :
    WithRx (NanoTime.Sys.WithControl
      (KernelCode.Checked D (fun a v => Workspace a ∨ J a v) w e sig
        (TameCheck C PhysKeep w e sig))) k a c o :=
  ⟨⟨⟨h.1.1.1,h.1.1.2.1⟩,h.1.2⟩,h.2⟩

theorem execPtrPlanS (hw : valid w) {i : Fin 16} {va ret : Addr} {x : View}
    (h : PtrCall i va ret x) :
    ∃ n, ∀ {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {I : Resume.Post}
      {j : Nat} {b : PlatformState}, (C → i ≠ 0) →
      Protects w (fun a v => Workspace a ∨ J a v) → KernelHandler w e sig → Ready w e b →
      KernelState b → Direct.HighCert.Matches D x (view b) →
      Frame (Resume.StableByte w) x.ram b.cpu.external →
      Policy e sig (Trace D (fun a v => Workspace a ∨ J a v) w e sig) D I → I j b →
      Resume.PlanCost e sig (ExecPtrTickS C D J w e sig)
        n j b (fun t c => I t c ∧
          KernelResult D w e b (Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x) c) := by
  obtain ⟨n,run⟩ := StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInX hw x.ram i va 8
  refine ⟨n,fun {C D J I j b} slot safe handler ready state same fr policy inv => ?_⟩
  have low := h.low'
  have e0 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have dstu : Direct.UserCopy.Bulk.user (!false) x = 0x123fec0 := by
    simp [Direct.UserCopy.Bulk.user,h.dst]
  have cert := run (C := C) (K := PhysKeep) (D := D) (J := fun a v => Workspace a ∨ J a v)
    (q := 0x123fec0) h.request
    (fun _ _ => by rw [dstu]; exact low.buffers D false)
    (fun _ _ => low.journal (fun e => absurd e (by decide)))
    slot
    (fun _ k hk hp => by
      have hk' : k < 8 := by simpa using hk
      have sum := addr_sum (0x123fec0 : Addr) k (by omega)
      have high := (UserState.slot_high (s := 0) hp).1
      unfold bump at high
      omega)
    (fun _ hp hs => StackCopy.PhysKeep.stack_off hs hp)
    (fun _ hp => by have := ptr_keep_low hp; omega)
    (fun k hk hp => by
      have hk' : k < 8 := by simpa using hk
      have := addr_sum (0x123fec0 : Addr) k (by omega)
      unfold bump at hp
      exact StackCopy.PhysKeep.stack_off (by unfold StackCopy.KStack; omega) hp)
    (fun _ _ => low.offKey hw)
  exact ATrackS.follow cert safe handler ready state same fr policy inv physKeep_pause

end Kernel.Proofs.Direct.SlotModel.HighCert
