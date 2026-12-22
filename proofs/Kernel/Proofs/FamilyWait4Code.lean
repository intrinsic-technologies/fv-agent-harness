import Kernel.Proofs.FamilyWait4Free

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n m : Nat}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Kc Kc' : Check} {x : View}
  {Q R : View → Prop} {b c : PlatformState} {o : StepObs}

theorem TrapCode.bind (h : TrapCode D J w e sig Kc n x Q)
    (next : ∀ y, Q y → TrapCode D J w e sig Kc m y R) : TrapCode D J w e sig Kc (n+m) x R := by
  induction h with
  | done q => rw [Nat.zero_add]; exact next _ q
  | step o pub skip kc ip g _ ih =>
    rw [Nat.succ_add]
    exact .step o pub skip kc ip g fun s log => ih s log next

theorem TrapCode.weaken (h : TrapCode D J w e sig Kc n x Q) (f : ∀ y, Q y → R y) :
    TrapCode D J w e sig Kc n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem TrapCode.mono (h : TrapCode D J w e sig Kc n x Q)
    (f : ∀ {k a c o}, Kc k a c o → Kc' k a c o) : TrapCode D J w e sig Kc' n x Q := by
  induction h with
  | done q => exact .done q
  | step o pub skip kc ip g _ ih => exact .step o pub skip (fun st => f (kc st)) ip g ih

def WaitKc (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => TameKcR C ParkKeep e sig k a c o ∨ FreeKc C e sig k a c o

omit [Kernel.Proofs.NetworkConfig] in
theorem roleJournal (i : Fin 16) {off nb : Nat} (v : BitVec nb) (lo : 688 ≤ off)
    (hi : off + nb/8 ≤ 716) :
    Direct.HighCert.Journal J (Write.store (Direct.ProcessRun.fieldAddr i off) v) := by
  intro p u mem nw
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ p v u).mp mem
  have := i.isLt
  have e : (Direct.ProcessRun.fieldAddr i off + BitVec.ofNat 64 j).toNat =
      0x20d210 + 912 * i.val + off + j := by
    rw [BitVec.toNat_add,Direct.ProcessRun.field_nat i (by omega),BitVec.toNat_ofNat]
    omega
  exact (nw (Direct.ProcessRun.role_workspace ⟨i,by unfold Window; rw [e]; omega⟩)).elim

end Kernel.Proofs.Direct.SlotModel.SysTransition
