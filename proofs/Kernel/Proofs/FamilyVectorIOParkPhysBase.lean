import Kernel.Proofs.FamilyVectorIOParkTyped
import Kernel.Proofs.SysTransitionReadParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.readKeep : ReadKeep PhysKeep := .phys
end Kernel.Proofs.Direct.SlotModel.SysTransition

keep_read SlotModel.VectorIO.SegCheck

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.copyAvoids
    {i : Fin 16} {t : Addr} {x : View} (env : Env i t x) (small : x.regs[1].toNat ≤ 16) :
    ∀ k, k < (x.regs[1] <<< 4).toNat → ¬ SysTransition.PhysKeep (t+64 + bump k) := by
  intro k hk keep
  have len := shiftLen small
  have := env.lo
  have := env.hi
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bk : (t+64 + bump k).toNat = t.toNat+64+k := by
    rw [show bump k = BitVec.ofNat 64 k from rfl,addr_sum _ _ (by omega),b64]
  have b := keep.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublic
    {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackTP w C SysTransition.PhysKeep (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram false i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceP
  refine run (copyRequest h env a) ?_ ?_ priv pp SysTransition.phys_kstack ?_
    (SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.copyAvoids env small)
    (fun _ _ => low.offKey hw)
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublic
    {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Writev.Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, Writev.AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackTP w C SysTransition.PhysKeep (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram false i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := Writev.copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceP
  refine run (Writev.copyRequest h env a) ?_ ?_ priv pp SysTransition.phys_kstack ?_
    (SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.copyAvoids env small)
    (fun _ _ => low.offKey hw)
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
