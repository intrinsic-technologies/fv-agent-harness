import Kernel.Proofs.PrepTablesMemory
import Kernel.Proofs.PrepRam

namespace Kernel.Proofs.Direct.PrepTables
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def stored (s : X86.State Ram) : X86.State Ram :=
  {s with
    oracle := oracleSkip s.oracle 336
    traceEventsRev := ("isa.memory", "store") :: s.traceEventsRev
    external := markBusy s.external}

variable [inst : Bindings] {s : X86.State Ram}

private abbrev RamOp (α : Type) := X86.Runtime.SpecM X86.Exception (X86.State Ram) α

private theorem check_task (hc : PrepRam.Core inst s) (a : Addr) (size : Int)
    (can : (Is_Canonical_Wrt_Paging_Mode a size false).run s = (.ok true,s)) :
    (do if (← In_64Bit_Mode) then pure (not (← Is_Canonical_Wrt_Paging_Mode a size false))
        else pure false : RamOp Bool).run s = (.ok false,s) := by
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
    hc.machine.lma
  spec_run [In_64Bit_Mode => mode, Is_Canonical_Wrt_Paging_Mode => can]

theorem high_address (hc : PrepRam.Core inst s) (h : PrepNmi.Tables true s) :
    (Calculate_And_Check_Descriptor_Linear_Address 0x30 true false).run s = (.ok 0x1200038,s) := by
  obtain ⟨valid,hv⟩ := Option.isSome_iff_exists.mp h.ldtr
  have read : (X86.Runtime.readInitialized s.LDTR.descriptor_valid : RamOp Bool).run s =
      (.ok valid,s) := by rw [hv]; rfl
  have can := (isCanonicalWrtPagingMode_zero_run s 0x1200038 false).trans
    (hc.machine.canonical_low _ 1 (by decide) (by decide) false)
  have global : Is_Local_Segment_Selector 0x30 = .ok false := rfl
  unfold Calculate_And_Check_Descriptor_Linear_Address
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with read
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure s.GDTR.base : RamOp Addr).run s = (.ok 0x1200000,s)
    from by rw [h.gdtr]; rfl)
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure (X86.Runtime.Unsigned s.GDTR.limit) : RamOp Int).run s =
    (.ok 63,s) from by rw [h.gdtr]; rfl)
  spec_bind_rfl
  spec_bind_with (check_task hc _ 0 can)
  rfl

theorem linear_write (hc : PrepRam.Core inst s) (task : Available s.external) :
    (Linear_Mem_Write 0x1200030 64 (encodeBusyTssDescLo 0x1202000) true).run s =
      (.ok (),stored s) := by
  let a : Addr := 0x1200030
  let t : X86.State Ram := {s with oracle := oracleSkip s.oracle 336}
  have ht : PrepRam.Core inst t := hc.transfer_eq rfl rfl
  let l : Address_Translation :=
    { (linearAddressFromOracle s.oracle s.DS s.CPL a).1 with
      is_implicit_supervisor_mode_access := true }
  obtain ⟨p,htr,hid⟩ := ht.low_access l .Memory_Write 8 rfl (by decide) rfl rfl
    (show 0x100000 ≤ a.toNat by decide) (show a.toNat + 8 ≤ 2^30 by decide)
  have hphys := physicalMemWrite_run 64 (by decide) hid (encodeBusyTssDescLo 0x1202000) t
    (ht.machine.env.smrr t) (by
      intro i hi
      change (peek s.external (0x1200030 + BitVec.ofNat 64 i)).isSome
      rw [task.low i hi]
      rfl)
  have can : (Is_Canonical_Wrt_Paging_Mode a 64 false).run s = (.ok true,s) :=
    hc.machine.canonical_low a 8 (by decide) (by decide) false
  unfold Linear_Mem_Write
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (check_task hc a 64 can)
  spec_run [Create_Linear_Address => createLinearAddress64_run s a hc.machine.lma,
    Check_LASS_Violation => ht.machine.lass l,
    Check_Data_Write_Breakpoint => checkDataWriteBreakpoint_run t _ _ ⟨ht.debug⟩,
    Translate_Linear_To_Physical.interpreted => htr,
    Physical_Mem_Write => hphys]

end Kernel.Proofs.Direct.PrepTables
