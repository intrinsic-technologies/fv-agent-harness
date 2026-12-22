import Kernel.Proofs.NmiFlags
import Kernel.Proofs.InterruptControl

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptFrame

variable {s : BusCpu} {b : X86.State Ram}

def returnLoads (s : BusCpu) := afterLinear (afterReads (afterLinear s) 2)

def returnRegisters (s : BusCpu) (rip sp : Addr) : BusCpu :=
  let t := {s with RIP := rip, Branch_Taken := true}
  let u := {t with SS := kss}
  {u with GPR := Vector.set u.GPR (gprIndex 4) sp}

def returnBody (b : X86.State Ram) (s : BusCpu) : BusCpu :=
  returnRegisters (returnLoads s) b.RIP (regRsp b)

theorem readPriv (p : s.CPL = 0) :
    (get : Walk.Action BusCpu).run s = (.ok {s with CPL := 0},s) := by
  rw [← p]; rfl

theorem setRsp (s : BusCpu) (sp : Addr) :
    (RSP_write sp).run s = (.ok (),{s with GPR := Vector.set s.GPR (gprIndex 4) sp}) := rfl

private theorem finish (s : BusCpu) (ip sp : Addr) :
    (do
      modify ({ · with SS := kss })
      RSP_write sp
      if decide ((0 : Int) > 0) then
        Invalidate_Inaccessible_Data_Segments (Segment_Selector.RPL 8) : Walk.Action Unit).run
      {s with RIP := ip, Branch_Taken := true} = (.ok (),returnRegisters s ip sp) := by
  spec_bind_rfl
  spec_bind_with (setRsp _ sp)
  rfl

variable [inst : Bindings]

theorem readTail (hc : EntryCore inst s) (saved : Saved b s.external.ram)
    (h : InterruptBuffer.Ordered inst) (old : b.SS = kss) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS 0x1208ff0 kcs b.RIP).run s =
      (.ok (regRsp b,(0x10 : BitVec 16),(0x1209000 : Addr)),afterReads s 2) := by
  have r := InterruptBuffer.tail saved hc h
  rw [old] at r; exact r

theorem iret_body (hc : EntryCore inst s) (tab : Tables s) (ss : s.SS = kss)
    (saved : Saved b s.external.ram) (h : InterruptBuffer.Ordered inst)
    (old : b.SS = kss) (ip : inText b.RIP) :
    (Iret_Protected_Or_IA32e_Mode 64 8 b.RIP s.RFLAGS 0x1208ff0).run s =
      (.ok (),returnBody b s) := by
  let u := afterLinear s
  let v := afterReads u 2
  let z := returnLoads s
  have hu : EntryCore inst u := core_afterLinear hc
  have hv : EntryCore inst v := InterruptFrame.after_load (InterruptFrame.after_load hu)
  have hz : EntryCore inst z := core_afterLinear hv
  have tv : Tables v := tab.afterLinear.after_reads 2
  have m := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat) hc.machine.lma
  unfold Iret_Protected_Or_IA32e_Mode
  spec_bind_with m
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (InterruptControl.checkCS hc)
  spec_bind_with (get_run s)
  spec_bind_with (tab.cs hc)
  spec_bind_with (liftM_run_of_ok (show Is_Code_Segment kcs = .ok true from rfl) u)
  spec_bind_with (liftM_run_of_ok (show Is_Valid_Code_Segment kcs 0 = .ok true from rfl) u)
  spec_bind_with (show (Segment_Descriptor.L.partial kcs.descriptor : Walk.Action (BitVec 1)).run u =
    (.ok 1,u) from rfl)
  spec_bind_with (show (Segment_Descriptor.D.partial kcs.descriptor : Walk.Action (BitVec 1)).run u =
    (.ok 0,u) from rfl)
  spec_bind_with (show (Segment_Descriptor.P.partial kcs.descriptor : Walk.Action (BitVec 1)).run u =
    (.ok 1,u) from rfl)
  spec_bind_with (kcs_mode u hu.machine.lma)
  spec_bind_with (fred hu)
  spec_bind_with (readPriv hu.priv)
  spec_bind_with (readPriv hu.priv)
  spec_bind_with (shadow hu)
  spec_bind_rfl
  spec_bind_with (shadow hu)
  spec_bind_rfl
  spec_bind_with (get_run u)
  spec_bind_with (readTail hu saved h old)
  spec_bind_with (zeroExtend_full_run v (regRsp b))
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0x10 = .ok false from rfl) v)
  spec_bind_with (InterruptControl.stackSegment hv tv ss s.RFLAGS)
  spec_bind_with (InterruptControl.target hz ip)
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Walk.Action (BitVec 1)).run z =
    (.ok 1,z) from rfl)
  spec_bind_with (readPriv hz.priv)
  spec_bind_with (iopl z)
  spec_bind_with (setCF z)
  spec_bind_with (setPF z)
  spec_bind_with (setAF z)
  spec_bind_with (setZF z)
  spec_bind_with (setSF z)
  spec_bind_with (setTF z)
  spec_bind_with (setDF z)
  spec_bind_with (setOF z)
  spec_bind_with (setNT z)
  spec_bind_with (setRF z)
  spec_bind_with (setAC z)
  spec_bind_with (setID z)
  rw [ite_eq_left (allowed z.RFLAGS)]
  spec_bind_with (setIF z)
  spec_bind_with (setIOPL z)
  spec_bind_with (setVIF z)
  spec_bind_with (setVIP z)
  spec_bind_with (InterruptControl.branch hz b.RIP)
  exact finish z b.RIP (regRsp b)

end Kernel.Proofs.Direct.Nmi
