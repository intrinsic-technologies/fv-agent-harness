import Kernel.Proofs.UserCopyCallerBuffers
import Kernel.Proofs.UserCopyTrackBulk
import Kernel.Proofs.UserCopyTrackStr
import Kernel.Proofs.UserCopyResolve
import Kernel.Proofs.FamilyExecSlotPointer
import Kernel.Proofs.FamilyExecSlotStr

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (PtrCall ptr_keep_low)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem execPtrPlanU (hw : valid w) {i : Fin 16} {va ret : Addr} {x : View}
    (h : PtrCall i va ret x) :
    ∃ n, ∀ {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {I : Resume.Post}
      {j : Nat} {b : PlatformState}, (C → i ≠ 0) →
      Protects w (fun a v => Workspace a ∨ J a v) → KernelHandler w e sig → Ready w e b →
      KernelState b → Direct.HighCert.Matches D x (view b) →
      Frame (Resume.StableByte w) x.ram b.cpu.external →
      Policy e sig (Trace D (fun a v => Workspace a ∨ J a v) w e sig) D I → I j b →
      CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (ExecPtrTickS C D J w e sig)
        n j b (fun t c => I t c ∧
          KernelResult D w e b (Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x) c) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyInUS (P := CopyGuard.Entry i) hw x.ram i va 8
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
    (CopyGuard.Entry.execPointer h.request low h.dst)
  exact ATrackUS.follow cert safe handler ready state same fr policy inv physKeep_pause
    (CopyGuard.Caller.kernel handler)

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

theorem strPlanU {x : View} {ret L : Addr} (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (seg : KernelState b)
    (same : HighCert.Matches (fun _ => False) x (view b))
    (stable : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (c : UserCopy.Str.Caller i 0x123fe60 ret x) (slot : i ≠ 0)
    (dst : x.regs[6] = L + 0x210b20) (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (FsRun.Resolve.CopyTickS w e sig) n k b
      (fun _ => HighCert.KernelResult (fun _ => False) w e b
        (Direct.UserCopy.Str.Post i 0x123fe60 ret x)) := by
  obtain ⟨n,pos,cert⟩ := StackCopy.UserCopy.Str.copyUS (P := CopyGuard.Entry i) (w := w) (C := True)
    (K := StackCopy.PhysKeep) (D := fun _ => False) (J := fun _ _ => False) c (fun _ => slot)
    (fun _ h hs => StackCopy.PhysKeep.stack_off hs h) (str_away dst room len)
    (CopyGuard.Entry.execString c dst room len)
  exact ⟨n,pos,FsRun.Resolve.copyFollowU (k := k) handler ready seg same stable cert⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
