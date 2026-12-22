import Kernel.Proofs.Words
import Kernel.Proofs.Direct
import X86Proofs.Step.Paging

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def statusPort : Addr := Uart.page.base + 5

theorem bus_byte (b : Uart.Bus) (a : Addr) (h : a ≠ statusPort) :
    PhysicalMemory.read b a = peek b.ram a := by
  change (if a == statusPort then _ else _) = _
  rw [ite_eq_right (by simp [h])]
  rfl

theorem bus_status (b : Uart.Bus) (h : (peek b.ram statusPort).isSome) :
    PhysicalMemory.read b statusPort = some b.status := by
  change (if statusPort == statusPort then (peek b.ram statusPort).map _ else _) = _
  rw [ite_eq_left (by simp)]
  cases ht : peek b.ram statusPort with
  | none => rw [ht] at h; contradiction
  | some v => rfl

theorem bus_put (b : Uart.Bus) (a : Addr) (v : UInt8) :
    let c := PhysicalMemory.write b a v
    c.ram = PhysicalMemory.write b.ram a v ∧ c.status = b.status ∧
    c.storesRev = (a,v)::b.storesRev ∧
    (¬ Uart.page.contains a → c.writesRev = b.writesRev) := by
  simp only [PhysicalMemory.write]
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨rfl,rfl,rfl,fun hn => False.elim (hn h)⟩
  · exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem reconstruct (x : Addr) : assembleBytes 64 8 (octet x) = x := by
  have h (a : UInt8) : BitVec.ofNat 64 a.toNat = a.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp
  change (List.range 8).foldl (fun r i =>
    r ||| (BitVec.ofNat 64 (octet x i).toNat <<< (8*i))) (0 : Addr) = x
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons,List.foldl_nil,h,octet]
  bv_kernel

theorem no_ept (s : BusCpu) : Is_EPT_Enabled.run s = (.ok false,s) := by
  change (Except.ok (strictAnd (s.VMX_Operation_Mode == .VMX_Non_Root) false), s) = _
  cases s.VMX_Operation_Mode <;> rfl

theorem ptw [inst : Bindings] (s : BusCpu) (hs : Prelude.SMRRUnblocked inst s)
    (la pa : Addr) (pat : BitVec 3) (level : Paging_Level_Type) {x : Addr}
    (addr : pa.toNat + 8 ≤ statusPort.toNat)
    (val : WordAt s.external.ram pa x) :
    (Physical_Mem_Read_PTW la pa 64 pat level).run s = (.ok x,s) := by
  have read : ∀ i, i < 8 → PhysicalMemory.read s.external
      (pa + BitVec.ofNat 64 i) = some (octet x i) := by
    intro i hi
    rw [bus_byte _ _ (by
      have := statusPort.isLt
      rw [Ne,addr_eq,addr_sum _ _ (by omega)]
      omega)]
    exact val i hi
  have hx : (Physical_Mem_Read_PTW.Binding.call la pa 64 pat level :
      X86.Runtime.SpecM X86.Exception BusCpu (BitVec 64)).run s = (.ok x,s) := by
    refine (specM_bind_run _ _ (no_ept s)).trans ?_
    have e := readBytes_run (exception := X86.Exception) 8
      (fun i => pa + BitVec.ofNat 64 i) (octet x) s hs read
    change (Bindings.PhysicalAccess.readBytes (exception := X86.Exception) 64
      (fun i => pa + BitVec.ofNat 64 i)).run s =
      (.ok (assembleBytes 64 8 (octet x)),s) at e
    rw [reconstruct] at e
    exact e
  unfold Physical_Mem_Read_PTW
  simp only [x86_runtime, show (0 : Int) ≤ 64 by decide, decide_true]
  simp only [bind,pure,ExceptT.bind,ExceptT.pure,ExceptT.run,ExceptT.mk,
    ExceptT.bindCont,StateT.bind,StateT.pure,tryCatch,tryCatchThe,
    MonadExceptOf.tryCatch,ExceptT.tryCatch]
  change Physical_Mem_Read_PTW.Binding.call la pa 64 pat level s = _ at hx
  rw [hx]
  rfl

end Kernel.Proofs.Direct
