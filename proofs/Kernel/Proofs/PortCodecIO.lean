import Kernel.Spec.GrubBoot.Pci
import X86Proofs.Step.Address

namespace Kernel.Proofs.Direct.PortCodec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Control (s : X86.State Ram) : Prop where
  paging : Prelude.CR0.ProtectedModePaging s.CR0
  long : s.IA32_EFER.LMA = 1
  cpl : s.CPL = 0
  cr4 : s.CR4 = 0x620
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation

variable {s : X86.State Ram}

private theorem permissions [Bindings] (ctl : Control s) (port : BitVec 32) (n : Int) :
    (Check_IO_Permissions port n).run s = (.ok (),s) := by
  have pe : (CR0.PE : Runtime.SpecM X86.Exception (X86.State Ram) Runtime.Bit).run s =
      (.ok 1,s) := by rw [cr0PE_run, show s.CR0.extractLsb' 0 1 = 1 from ctl.paging.pe]
  have iopl : RFLAGS.IOPL.run s = (.ok (s.RFLAGS.extractLsb' 12 2),s) := rfl
  have ok : decide (s.CPL > Runtime.Unsigned (s.RFLAGS.extractLsb' 12 2)) = false := by
    rw [ctl.cpl, decide_eq_false_iff_not]
    unfold Runtime.Unsigned
    omega
  unfold Check_IO_Permissions
  spec_bind_with (currentMode_run s ctl.paging ctl.long)
  spec_bind_with pe
  spec_bind_with (get_run s)
  spec_bind_with iopl
  rw [ok]
  rfl

private theorem breakpoint (ctl : Control s) (port : BitVec 32) (n : Int) :
    (Check_IO_Breakpoint port n).run s = (.ok (),s) := by
  have de : CR4.DE.run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 3 1),s) = _
    rw [ctl.cr4]
    rfl
  unfold Check_IO_Breakpoint
  spec_bind_rfl
  spec_bind_with de
  rfl

private theorem access [Bindings] (ctl : Control s) (port : BitVec 32) (width : Int)
    (hw : width = 16 ∨ width = 32) :
    (Check_Port_Access port width).run s = (.ok (),s) := by
  have outside : (get : Runtime.SpecM X86.Exception (X86.State Ram) (X86.State Ram)).run s =
      (.ok {s with VMX_Operation_Mode := .Outside_VMX_Operation},s) := by
    rw [← ctl.vmx]
    rfl
  rcases hw with rfl | rfl
  all_goals
    unfold Check_Port_Access
    spec_bind_rfl
    spec_bind_rfl
    spec_bind_with (permissions ctl port _)
    spec_bind_with outside
    spec_bind_rfl
  · exact breakpoint ctl port 2
  · exact breakpoint ctl port 4

variable (e : PlatformEnv) (hw : Hardware) (p : Pci) (k : Nat)

private theorem writeIO (s : X86.State Ram) (port : UInt16) (width : Int)
    (value : BitVec width.toNat) (size : width = 16 ∨ width = 32) :
    letI : Bindings := bindings e hw p k
    (IO_Write (port.toBitVec.setWidth 32) width value).run s =
      (.ok (),{s with traceEventsRev := ("platform.io_write",encodePortPayload port
        ((width.toNat + 7) / 8) (UInt32.ofNat value.toNat)) :: s.traceEventsRev}) := by
  letI : Bindings := bindings e hw p k
  have eq : UInt16.ofNat (port.toBitVec.setWidth 32).toNat = port := by
    rw [BitVec.toNat_setWidth_of_le (by decide), UInt16.toNat_toBitVec, UInt16.ofNat_toNat]
  rcases size with rfl | rfl
  all_goals
    change (Except.ok (),{s with traceEventsRev := ("platform.io_write",
      encodePortPayload (UInt16.ofNat (port.toBitVec.setWidth 32).toNat) _
        (UInt32.ofNat value.toNat)) :: s.traceEventsRev}) = _
    rw [eq]

private theorem readIO (s : X86.State Ram) (port : UInt16) :
    letI : Bindings := bindings e hw p k
    (IO_Read (port.toBitVec.setWidth 32) 32).run s =
      (.ok (p.read hw).toBitVec,{s with traceEventsRev := ("platform.io_read",
        encodePortPayload port 4 (p.read hw)) :: s.traceEventsRev}) := by
  have ep : (port.toBitVec.setWidth 32).toNat.toUInt16 = port := by
    rw [BitVec.toNat_setWidth_of_le (by decide), UInt16.toNat_toBitVec,
      Nat.toUInt16_eq, UInt16.ofNat_toNat]
  have ev : BitVec.ofNat 32 (p.read hw).toNat = (p.read hw).toBitVec := by
    rw [← UInt32.toBitVec_ofNat', UInt32.ofNat_toNat]
  change (Except.ok (BitVec.ofNat 32 (p.read hw).toNat),{s with traceEventsRev :=
    ("platform.io_read",encodePortPayload (port.toBitVec.setWidth 32).toNat.toUInt16 4
      (BitVec.ofNat 32 (p.read hw).toNat).toNat.toUInt32) :: s.traceEventsRev}) = _
  rw [ep, ev, UInt32.toNat_toBitVec, Nat.toUInt32_eq, UInt32.ofNat_toNat]

theorem outOp (ctl : Control s) (md : In64BitMode s) (port : UInt16)
    (width : Int) (size : width = 16 ∨ width = 32) (value : BitVec width.toNat)
    (ax : s.GPR[0].setWidth width.toNat = value) :
    letI : Bindings := bindings e hw p k
    (Instructions.Operations.OUT (port.toBitVec.setWidth 32) width).run s =
      (.ok (),{s with traceEventsRev := ("platform.io_write",encodePortPayload port
        ((width.toNat + 7) / 8) (UInt32.ofNat value.toNat)) :: s.traceEventsRev}) := by
  letI : Bindings := bindings e hw p k
  have reg : (Read_GPR 0 width).run s = (.ok value,s) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) md, ← ax]
    rfl
  rcases size with rfl | rfl
  all_goals
    unfold Instructions.Operations.OUT
    spec_bind_rfl
    spec_bind_with (access ctl _ _ (by decide))
    spec_bind_with reg
    exact writeIO e hw p k s port _ value (by decide)

theorem inOp (ctl : Control s) (md : In64BitMode s) (port : UInt16) :
    letI : Bindings := bindings e hw p k
    (Instructions.Operations.IN (port.toBitVec.setWidth 32) 32).run s =
      (.ok (),{s with
        GPR := Vector.set s.GPR 0 ((p.read hw).toBitVec.setWidth 64)
        traceEventsRev := ("platform.io_read",encodePortPayload port 4 (p.read hw)) ::
          s.traceEventsRev}) := by
  letI : Bindings := bindings e hw p k
  unfold Instructions.Operations.IN
  spec_bind_rfl
  spec_bind_with (access ctl _ 32 (.inr rfl))
  spec_bind_with (readIO e hw p k s port)
  let t := {s with traceEventsRev :=
    ("platform.io_read",encodePortPayload port 4 (p.read hw)) :: s.traceEventsRev}
  have tm : In64BitMode t := md.of_cs_lma_eq rfl rfl
  refine (writeGPR_run t 0 32 (.inr (.inr (.inl rfl))) (p.read hw).toBitVec tm).trans ?_
  change (Except.ok (),{s with
    GPR := Vector.set s.GPR 0 (mergeGPR 32 (p.read hw).toBitVec s.GPR[0])
    traceEventsRev := ("platform.io_read",encodePortPayload port 4 (p.read hw)) ::
      s.traceEventsRev}) = _
  rw [mergeGPR_32]

end Kernel.Proofs.Direct.PortCodec
