import Kernel.Proofs.PrepQuietReadPhysical
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Layout
open Kernel.Proofs.Direct.FsRun (Records)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes)

def untouched (s a : Addr) : Prop :=
  stable s a ∧ a.toNat < 2^32 ∧ (a.toNat < 0x211d60 ∨ 0x222ae0 ≤ a.toNat)

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {i : Fin 16} {s ret : Addr} {x y : View}

theorem Post.untouched (r : Post i s ret x y) : Frame (untouched s) x.ram y.ram := by
  have out (q : Addr) (hp : SysRead.untouched s q) : outside s i q :=
    ⟨hp.1,fun hit => (Nat.not_le_of_lt hp.2.1) (Direct.UserCopy.Bulk.slot_high hit)⟩
  cases r.effect with
  | stopped h => exact h.frame.mono fun _ hp => hp.1
  | @regular j _ _ _ h =>
    refine h.frame.mono ?_
    intro q hp
    have a := Direct.FsRecovery.reference_nat j.isLt
    have field : (openFileAddr .pinned j.val+16).toNat =
        (openFileAddr .pinned j.val).toNat+16 := addr_sum _ 16 (by omega)
    refine ⟨out q hp,?_⟩
    have := hp.2.2
    unfold Window
    omega
  | @pipe j p _ _ _ _ h =>
    refine h.frame.mono ?_
    intro q hp
    refine ⟨out q hp,?_⟩
    have := hp.2.2
    unfold Window
    rw [PrepCopy.Pipe.head_nat]
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem Scheduled.untouched (h : Scheduled w e i s ret b c) :
    Frame (fun a => Inputs a ∧ untouched s a) b.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,y,r,rel,_⟩ := h.result
  exact (r.untouched.mono fun _ p => p.2).trans
    (rel.mem.mono fun _ p => Direct.HighCert.Support.inputs _ p.1)

end Kernel.Proofs.Direct.SlotModel.SysRead
