import Kernel.Proofs.PrepMsrUserInstrBitmap
import Kernel.Proofs.UserStateAccess
import Kernel.Proofs.RunNmiDescriptors
import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct.UserInstr.PortBitmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec DescriptorRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def offset (port : BitVec 32) : Addr :=
  0x68#64 + BitVec.ofNat 64 (port.extractLsb' 3 13).toNat

theorem bounds (p : BitVec 32) : 0x68 ≤ (offset p).toNat ∧ (offset p).toNat ≤ 0x2067 := by
  have count : (p.extractLsb' 3 13).toNat < 8192 := (p.extractLsb' 3 13).isLt
  unfold offset
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

variable {s : BusCpu} {i : Fin 16} {a : Addr} {v : BitVec 16}

private theorem bytes (io : PortBitmap s.external.ram) (port : BitVec 32) :
    BusMemory.ValueAt s.external.ram (0x1202000#64 + offset port) 0xffff#16 := by
  have h := bounds port
  have eq : (0x1202000#64 + offset port).toNat = 0x1202000 + (offset port).toNat := by
    rw [BitVec.toNat_add,show (0x1202000#64).toNat = 0x1202000 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  intro j hj
  have val : storedByte 0xffff#16 j = 0xff := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl
  rw [val]
  apply io.permission <;> rw [addr_sum _ _ (by omega)] <;> omega

variable [inst : Bindings]

private theorem translated (hw : UserState.Hardware inst i s)
    (word : BusMemory.ValueAt s.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 2 ≤ 2^30) (l : Address_Translation)
    (num : l.num_bytes = 2) (addr : l.linear_address = a)
    (implicitMode : l.is_implicit_supervisor_mode_access = true)
    (shadow : l.is_shadow_stack_access = false) (cp : l.translation_cpl = s.CPL) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l .Memory_Read).run s = (.ok p,s) ∧
      (Physical_Mem_Read p 16).run s =
        (.ok v,{ s with traceEventsRev := ("isa.memory","load") :: s.traceEventsRev }) := by
  subst a
  obtain ⟨p,tr,hid⟩ := hw.access l .Memory_Read 2 num (by decide) implicitMode shadow cp low.1 low.2
  have phys := physicalMemRead_run 16 (by decide) hid s (hw.machine.env.smrr s)
    (by intro j hj; rw [bus_present]; exact word.present j hj)
  rw [word.load (by decide) low.2] at phys
  exact ⟨p,tr,phys⟩

private theorem linear (hc : RunNmi.Access inst s) (l : Address_Translation) (off : Addr)
    (addr : 0x1202000#64 + off = a) (hi : a.toNat + 2 ≤ 2^30) :
    (Translate_Logical_To_Linear { l with segment := ktr, offset := off, num_bytes := 2 }
        .Normal_Alignment s.CS false).run s =
      (.ok { l with
          segment := ktr, offset := off, num_bytes := 2,
          linear_address := a, is_implicit_supervisor_mode_access := true },s) := by
  subst a
  have mode := hc.flat.is64Bit s hc.machine.lma
  have can : (Is_Canonical_Wrt_Paging_Mode (0x1202000#64 + off) 16 false).run s =
      (.ok true,s) := hc.machine.canonical_low _ 2 (by decide) (by omega) false
  have system : Is_System_Segment ktr = .ok true := rfl
  have nonnull : Is_Null_Segment_Selector ktr.selector = .ok false := rfl
  have code : (X86.Runtime.readInitialized ktr.is_code : Walk.Action Bool).run s =
      (.ok false,s) := rfl
  unfold Translate_Logical_To_Linear
  spec_run [Compute_Linear_Address => RunNmi.tr_address hc off,
    Is_System_Segment => system, Is_Null_Segment_Selector => nonnull,
    X86.Runtime.readInitialized => code,
    Is_Alignment_Checking_Enabled => hc.machine.align,
    Is_64Bit_Code_Segment => mode,
    Is_Canonical_Wrt_Paging_Mode => can, Check_LASS_Violation => hc.machine.lass _]

private theorem read16 (hw : UserState.Hardware inst i s) (off : Addr)
    (addr : 0x1202000#64 + off = a) (word : BusMemory.ValueAt s.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 2 ≤ 2^30) :
    (Logical_Mem_Read s.TR off 16 .Memory_Read .Normal_Alignment false).run s =
      (.ok v,dataAccess s "load") := by
  rw [hw.tables.tr]
  let t : BusCpu := { s with oracle := oracleSkip s.oracle 464 }
  have ht : UserState.Hardware inst i t := hw.transfer rfl (Frame.refl _)
  have hc : RunNmi.Access inst t :=
    ⟨ht.machine,ht.flat,by rw [ht.cpl]; decide,ht.debug,ht.focus.boot,
     .inr ⟨i,ht.root,ht.focus.supervisor⟩⟩
  let l := (logicalAddressFromOracle s.oracle ktr s.CPL off).1
  have lin := linear hc l off addr low.2
  obtain ⟨p,tr,phys⟩ := translated ht word low
    { l with num_bytes := 2, linear_address := a, is_implicit_supervisor_mode_access := true }
    rfl rfl rfl rfl rfl
  have mode := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
  unfold Logical_Mem_Read
  rw [accelerated_eq_self]
  unfold Logical_Mem_Read.source
  simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
  spec_bind_with (checkReadPermission_run_of_mode s ktr mode)
  spec_bind_with (createLogicalAddress_run s ktr off 16 (by decide))
  spec_bind_with (get_run t)
  spec_bind_with lin
  spec_bind_rfl
  spec_bind_with (checkDataReadBreakpoint_run t _ _ ⟨ht.debug⟩)
  spec_bind_with tr
  exact phys

theorem readBase (io : PortBitmap s.external.ram) (hw : UserState.Hardware inst i s) :
    (Logical_Mem_Read s.TR 0x66 16 .Memory_Read .Normal_Alignment false).run s =
      (.ok 0x68#16,dataAccess s "load") := by
  refine read16 hw _ (a := 0x1202066) rfl ?_ (by decide)
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact io.lo
  · exact io.hi

theorem readWord (io : PortBitmap s.external.ram) (hw : UserState.Hardware inst i s)
    (port : BitVec 32) :
    (Logical_Mem_Read s.TR (offset port) 16 .Memory_Read .Normal_Alignment false).run s =
      (.ok 0xffff#16,dataAccess s "load") := by
  refine read16 hw _ rfl (bytes (s := s) io port) ?_
  have h := bounds port
  rw [BitVec.toNat_add,show (0x1202000#64).toNat = 0x1202000 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  omega

end Kernel.Proofs.Direct.UserInstr.PortBitmap
