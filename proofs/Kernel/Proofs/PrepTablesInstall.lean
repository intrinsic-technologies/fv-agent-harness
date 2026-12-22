import Kernel.Proofs.PrepRam
import Kernel.Proofs.PrepNmiBase

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable [inst : Bindings] {s : X86.State Ram}

theorem operand_read (h : PrepRam.Core inst s) {a : Addr} {n : Nat} {v : BitVec n}
    (val : BusMemory.ValueAt s.external a v) (sz : n = 16 ∨ n = 64)
    (lo : 0x100000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 2^30) :
    (Logical_Mem_Read (nullDataSegment s.DS) a n .Memory_Read .Normal_Alignment false).run s =
      (.ok v,dataAccess s "load") := by
  have seg : SegAccess (nullDataSegment s.DS) a a :=
    SegAccess.nullData s.DS (h.seg false).1 (h.seg false).2 a
  refine (logicalMemRead_run_seg s h _ _ _ seg n (by omega) _ (.inl rfl) hi
    ⟨⟨by omega,.inr lo⟩,val.present⟩).trans ?_
  exact congrArg (fun x => (Except.ok x,dataAccess s "load")) (val.ram (by omega))

theorem canonical (width : inst.processor.config.Max_Linear_Address = 48)
    (a : Addr) (low : a.toNat < 2^32) : Is_Canonical_Wrt_Max_Size a = .ok true := by
  have w : Config.Value.Max_Linear_Address.value = 48 := width
  unfold Is_Canonical_Wrt_Max_Size Config.Read.Max_Linear_Address
  rw [w]
  exact isCanonicalWrtPosition48_run_of_low32 a low

theorem install_gdt (width : inst.processor.config.Max_Linear_Address = 48)
    (md : In64BitMode s) :
    (Instructions.Operations.LGDT false 64 63 0x1200000).run s =
      (.ok (),{s with GDTR := {base := 0x1200000, limit := 63}}) := by
  unfold Instructions.Operations.LGDT
  spec_bind_rfl
  spec_bind_with md
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (canonical width 0x1200000 (by decide)) s)
  spec_bind_rfl
  spec_bind_rfl!
  let t := {s with GDTR := {s.GDTR with limit := 63}}
  have md' : In64BitMode t := md.of_cs_lma_eq rfl rfl
  refine Eq.trans (specM_bind_run _ _ (value := (0x1200000 : Addr)) (t := t) ?_) ?_
  · spec_bind_with md'
    rfl
  · rfl

theorem install_idt (width : inst.processor.config.Max_Linear_Address = 48)
    (md : In64BitMode s) :
    (Instructions.Operations.LIDT 64 511 0x1201000 false).run s =
      (.ok (),{s with IDTR := PrepNmi.idtr false}) := by
  unfold Instructions.Operations.LIDT
  spec_bind_rfl
  spec_bind_with md
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (canonical width 0x1201000 (by decide)) s)
  spec_bind_rfl
  spec_bind_rfl!
  let t := {s with IDTR := {s.IDTR with limit := 511}}
  have md' : In64BitMode t := md.of_cs_lma_eq rfl rfl
  refine Eq.trans (specM_bind_run _ _ (value := (0x1201000 : Addr)) (t := t) ?_) ?_
  · spec_bind_with md'
    rfl
  · rfl

end Kernel.Proofs.Direct.PrepTables
