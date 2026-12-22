import Kernel.Proofs.Memory
import X86Proofs.Step.Paging

namespace Kernel.Proofs.Direct.Walk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ : Type} [PhysicalMemory σ] [inst : Bindings]
variable {s : X86.State σ} {l : Address_Translation} {access : Memory_Access_Type}

omit inst in
theorem supported {cr : Addr} (h : cr = 0x80010033#64) : Prelude.SupportedIntegerCR0 cr := by
  rw [h]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl⟩⟩

theorem single (hc : s.CR0 = 0x80010033#64) (hn : 0 < l.num_bytes)
    (hfit : (l.linear_address.toNat : Int) % 4096 + l.num_bytes ≤ 4096)
    {tr : Translation} (h : (Translate l access).run s = (.ok tr,s)) :
    (Translate_Linear_To_Physical.interpreted l access).run s =
      (.ok (singleTranslation l tr),s) := by
  have hsplit := isLinearAccessSplitAcross4KBPages_run_of_fits s l.linear_address l.num_bytes
    (supported hc) hn hfit
  have pg : (X86.CR0.PG (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 31 1),s) = _
    rw [hc]; rfl
  have pe : (X86.CR0.PE (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 0 1),s) = _
    rw [hc]; rfl
  change (Translate_Linear_To_Physical l access).run s = _
  unfold Translate_Linear_To_Physical
  spec_bind_with pg
  spec_bind_with pe
  spec_bind_rfl!
  spec_bind_with hsplit
  spec_bind_with h
  rfl

theorem cross (hc : s.CR0 = 0x80010033#64) (hn : 0 < l.num_bytes)
    (hcross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes)
    {ta tb : Translation}
    (ha : (Translate (firstPageAccess l) access).run s = (.ok ta,s))
    (hb : (Translate (secondPageAccess l) access).run s = (.ok tb,s)) :
    (Translate_Linear_To_Physical.interpreted l access).run s =
      (.ok (splitTranslation l ta tb),s) := by
  have hsplit := isLinearAccessSplitAcross4KBPages_run_of_crosses s l.linear_address l.num_bytes
    (supported hc) hn hcross
  have pg : (X86.CR0.PG (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 31 1),s) = _
    rw [hc]; rfl
  have pe : (X86.CR0.PE (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 0 1),s) = _
    rw [hc]; rfl
  change (Translate_Linear_To_Physical l access).run s = _
  unfold Translate_Linear_To_Physical
  spec_bind_with pg
  spec_bind_with pe
  spec_bind_rfl!
  spec_bind_with hsplit
  spec_bind_with ha
  spec_bind_with hb
  rfl

theorem fetch (s : X86.State σ) (hs : Prelude.SMRRUnblocked inst s)
    (l : Address_Translation) {b : UInt8}
    (h : PhysicalMemory.read s.external l.translation1.physical_address = some b) :
    (Physical_Mem_Fetch l).run s = (.ok b.toBitVec,s) := by
  unfold Physical_Mem_Fetch X86.__Physical_Mem_Fetch
  apply specM_liftNoSourceException_run
  change (do
    let v ← Bindings.PhysicalAccess.readPhysicalByte l.translation1.physical_address
    pure v.toBitVec).run s = _
  spec_bind_with (readPhysicalByte_run s hs _ b h)
  rfl

end Kernel.Proofs.Direct.Walk
