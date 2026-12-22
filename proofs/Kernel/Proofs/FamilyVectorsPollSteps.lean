import Kernel.Proofs.FamilyVectorsPollPark
import Kernel.Proofs.FamilyVectorsPollScanSeg
import Kernel.Proofs.FamilyVectorsPollClock
import Kernel.Proofs.FamilyVectorsPollExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord ParkKeep WideKeep widen_kfree widen_klow)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem waitTarget_cases (i : Fin 16) (x : View) (r : Addr) (m : Ram) (tick : Addr) :
    waitTarget i x r m tick = 0x20888f ∨ waitTarget i x r m tick = 0x208883 := by
  unfold waitTarget
  by_cases h1 : (timeout x).setWidth 32 = 0
  · rw [ite_eq_left h1]; exact .inl rfl
  rw [ite_eq_right h1]
  by_cases h2 : r = 0
  · rw [ite_eq_left h2]
    by_cases h3 : (deadline i m).toNat ≤ (sampleTime x.ram tick).toNat
    · rw [ite_eq_left h3]; exact .inl rfl
    · rw [ite_eq_right h3]; exact .inr rfl
  · rw [ite_eq_right h2]; exact .inl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem journal_slotStores {m : Ram} {va q : Addr} {len : Nat} {p : Addr} {v : UInt8}
    (h : Direct.UserCopy.Bulk.journal true m i va q len p v) :
    UserCopy.Bulk.slotStores true i p v := by
  obtain ⟨_,_,mapped,_⟩ := h
  exact ⟨rfl,Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩

abbrev FrontEnd (i : Fin 16) (t ret : Addr) (xm z : View) : Prop :=
  AtScan i t ret xm z ∨ ReadFault t ret xm z

abbrev ScanEnd (i : Fin 16) (t ret : Addr) (xm z : View) : Prop :=
  (∃ r, z.pc = 0x20886a ∧ Scanned i t ret r xm z) ∨ PollExit i t ret xm z

abbrev WaitEnd (i : Fin 16) (t ret : Addr) (xm z : View) : Prop :=
  (∃ r y0, Waited i t ret r xm y0 z) ∨ PollExit i t ret xm z

omit [Kernel.Proofs.NetworkConfig] in
theorem exit_fault (f : ReadFault t ret xm z) : PollExit i t ret xm z := by
  unfold PollExit
  exact ⟨_,f.toReturned,f.frame.mono fun _ h => h.1.1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem exit_block {y0 : View} (sc : Scanned i t ret r xm y0)
    (q : Returned t ret KernelObjects.Dispatch.kBlock xm z ∧ z.ram = y0.ram) : PollExit i t ret xm z := by
  unfold PollExit
  exact ⟨_,q.1,by rw [q.2]; exact sc.frame.mono fun _ h => h.1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem exit_write {y0 : View} (q : Written i t ret r xm y0 z) : PollExit i t ret xm z := by
  unfold PollExit
  exact ⟨_,q.toReturned,q.frame⟩

abbrev Stage (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (R : View → Prop) :
    Resume.Post := fun _ c =>
  ∃ d, SysTransition.Through w e a d ∧
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR d.cpu.MXCSR) ∧
    HighCert.TrapResult (fun _ => False) w e d
      (fun y => ∃ z, R z ∧ Direct.HighCert.Shadow w z y) c ∧
    restricted w c.cpu.external ∧ Direct.SysTransition.kernelCode c.cpu.CS ∧
    (FxState.ValidMXCSR d.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
