import Kernel.Proofs.PrepMsrUserInstrTss
import Kernel.Proofs.UserAccessLinear

namespace Kernel.Proofs.Direct.UserInstr.PortBitmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec DescriptorRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

private theorem bitmapBits (n : Int) (hn : n = 1 ∨ n = 2 ∨ n = 4) (lo : BitVec 3) :
    Runtime.BitSlice.validLow 0xffff#16 (Runtime.Unsigned lo) n = true ∧
    Std.Bits.Is_Zero (size := n) (Runtime.BitSlice.get 0xffff#16 (Runtime.Unsigned lo) n) =
      .ok false := by
  have range : ∀ k : BitVec 3,
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by decide
  rcases range lo with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hn with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

variable [inst : Bindings] {i : Fin 16} {s : BusCpu}

theorem limit (hw : UserState.Hardware inst i s) (port : BitVec 32) :
    Is_Segment_Limit_Violation s.TR (offset port) 2 = .ok false := by
  have config : ∃ b, X86.Config.Read.Feature_4G_Limit_Treated_As_Flat_Segment
      (exception := Empty) = .ok b := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := config
  have h := bounds port
  have inside : ¬ Runtime.Unsigned (offset port + 2#64 - 1#64) > 0x2068 := by
    rw [show offset port + 2#64 = offset port + 1#64 + 1#64 from
      (BitVec.add_assoc _ 1#64 1#64).symm,BitVec.add_sub_cancel,unsigned_eq,
      BitVec.toNat_add,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hw.tables.tr]
  unfold Is_Segment_Limit_Violation
  rw [hb]
  cases b <;>
    change (if decide (Runtime.Unsigned (offset port + 2#64 - 1#64) > 0x2068)
      then Except.ok true else Except.ok false) = _ <;>
    rw [decide_eq_false inside] <;> rfl

theorem denied (io : PortBitmap s.external.ram) (hw : UserState.Hardware inst i s)
    (iopl : s.RFLAGS.extractLsb' 12 2 = 0) (port : BitVec 32) (n : Int)
    (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    (Check_IO_Permissions port n).run s =
      (.error UserAccess.gp,dataAccess (dataAccess s "load") "load") := by
  let t := dataAccess s "load"
  let u := dataAccess t "load"
  have next : UserState.Hardware inst i t := hw.transfer rfl (Frame.refl _)
  have paging := (Walk.supported hw.machine.cr0).toProtectedModePaging
  have cm := currentMode_run s paging hw.machine.lma
  have pe : (X86.CR0.PE : Walk.Action Runtime.Bit).run s = (.ok 1,s) := by
    rw [cr0PE_run,show s.CR0.extractLsb' 0 1 = 1 from paging.pe]
  have priv : RFLAGS.IOPL.run s = (.ok 0,s) := by
    rw [← iopl]
    rfl
  have task : Is_16Bit_Task s.TR = .ok false := by rw [hw.tables.tr]; rfl
  have base := io.readBase hw
  have word := readWord (s := t) io next port
  have bound := limit next port
  let lo := Runtime.Unsigned (Runtime.sliceInclusive port 2 0)
  obtain ⟨valid, zero⟩ := bitmapBits n hn (Runtime.sliceInclusive port 2 0)
  have sl : (Runtime.requireSliceLow 0xffff#16 lo n : Walk.Action _).run u =
      (.ok (Runtime.BitSlice.get 0xffff#16 lo n),u) := by
    unfold Runtime.requireSliceLow
    rw [assert_of_true valid,pure_bind]
    rfl
  unfold Check_IO_Permissions
  spec_run [Current_Mode => cm, X86.CR0.PE => pe, X86.RFLAGS.IOPL => priv]
  simp only [hw.cpl, Runtime.Unsigned, BitVec.reduceBEq,
    HAnd.hAnd, AndOp.and, strictAnd, HOr.hOr, OrOp.or, strictOr, Bool.true_and]
  spec_run_until [Is_16Bit_Task => liftM_run_of_ok task s]
  spec_bind_with base
  spec_run [Is_Segment_Limit_Violation => liftM_run_of_ok bound t, Logical_Mem_Read => word,
    Runtime.requireSliceLow => sl, Std.Bits.Is_Zero => zero]

end Kernel.Proofs.Direct.UserInstr.PortBitmap
