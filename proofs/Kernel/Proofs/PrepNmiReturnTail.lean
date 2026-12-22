import Kernel.Proofs.PrepNmiFlags
import Kernel.Proofs.PrepNmiControl
import Kernel.Proofs.PrepNmiBuffer

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Kernel.Spec.Guarantees.Definitions
open DescriptorRead (kss)

variable {s : Cpu} {early : Bool} {b : X86.State Ram}

def returnLoads (s : Cpu) := afterLinear (afterReads (afterLinear s) 2)

def returnRegisters (s : Cpu) (rip sp : Addr) : Cpu :=
  let t := {s with RIP := rip, Branch_Taken := true}
  let u := {t with SS := kss}
  {u with GPR := Vector.set u.GPR (gprIndex 4) sp}

def returnBody (b : X86.State Ram) (s : Cpu) : Cpu :=
  returnRegisters (withFlags (returnLoads s) (expectedNmiSavedRflags b)) b.RIP (regRsp b)

theorem readPriv (p : s.CPL = 0) :
    (get : Action Cpu).run s = (.ok {s with CPL := 0},s) := by
  rw [← p]; rfl

theorem setRsp (s : Cpu) (sp : Addr) :
    (RSP_write sp).run s = (.ok (),{s with GPR := Vector.set s.GPR (gprIndex 4) sp}) := rfl

private theorem finish (s : Cpu) (ip sp : Addr) :
    (do
      modify ({ · with SS := kss })
      RSP_write sp
      if decide ((0 : Int) > 0) then
        Invalidate_Inaccessible_Data_Segments (Segment_Selector.RPL 8) : Action Unit).run
      {s with RIP := ip, Branch_Taken := true} = (.ok (),returnRegisters s ip sp) := by
  spec_bind_rfl
  spec_bind_with (setRsp _ sp)
  rfl

variable [inst : Bindings]

theorem readTail (hc : PrepRam.Core inst s) (saved : Saved early b s.external)
    (h : Buffer.Ordered inst) (old : b.SS = kss) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS (slot early 24) kcs b.RIP).run s =
      (.ok (regRsp b,(0x10 : BitVec 16),((slot early 40) : Addr)),afterReads s 2) := by
  have r := Buffer.tail saved (stackReady hc early) h
  rw [old] at r; exact r

theorem iret_body (hc : PrepRam.Core inst s) (tab : Tables early s) (ss : s.SS = kss)
    (saved : Saved early b s.external) (h : Buffer.Ordered inst)
    (old : b.SS = kss) (ip : inText b.RIP) (same : clean (expectedNmiSavedRflags b) = s.RFLAGS) :
    (Iret_Protected_Or_IA32e_Mode 64 8 b.RIP (expectedNmiSavedRflags b) (slot early 24)).run s =
      (.ok (),returnBody b s) := by
  let u := afterLinear s
  let v := afterReads u 2
  let z := returnLoads s
  have hu : PrepRam.Core inst u := core_afterLinear hc
  have hv : PrepRam.Core inst v := core_afterReads hu 2
  have hz : PrepRam.Core inst z := core_afterLinear hv
  let restored := withFlags z (expectedNmiSavedRflags b)
  have hr : PrepRam.Core inst restored := hz.flagsRepeat _ z.Repeat_String_Operation
  have tv : Tables early v := tab.afterLinear.after_reads 2
  have m := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat) hc.machine.lma
  unfold Iret_Protected_Or_IA32e_Mode
  spec_bind_with m
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (checkCS hc)
  spec_bind_with (get_run s)
  spec_bind_with (tab.cs hc)
  spec_bind_with (liftM_run_of_ok (show Is_Code_Segment kcs = .ok true from rfl) u)
  spec_bind_with (liftM_run_of_ok (show Is_Valid_Code_Segment kcs 0 = .ok true from rfl) u)
  spec_bind_with (show (Segment_Descriptor.L.partial kcs.descriptor : Action (BitVec 1)).run u =
    (.ok 1,u) from rfl)
  spec_bind_with (show (Segment_Descriptor.D.partial kcs.descriptor : Action (BitVec 1)).run u =
    (.ok 0,u) from rfl)
  spec_bind_with (show (Segment_Descriptor.P.partial kcs.descriptor : Action (BitVec 1)).run u =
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
  spec_bind_with (stackSegment hv tv ss (expectedNmiSavedRflags b))
  spec_bind_with (target hz ip)
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Action (BitVec 1)).run z =
    (.ok 1,z) from rfl)
  spec_bind_with (readPriv hz.priv)
  spec_bind_with (iopl z)
  spec_bind_with (savedCF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedPF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedAF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedZF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedSF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedTF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedDF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedOF z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedNT z (expectedNmiSavedRflags b) same)
  spec_bind_with (savedRF z (expectedNmiSavedRflags b) same)
  spec_bind_with (setAC restored)
  spec_bind_with (setID restored)
  rw [ite_eq_left (allowed z.RFLAGS)]
  spec_bind_with (setIF restored)
  spec_bind_with (setIOPL restored)
  spec_bind_with (setVIF restored)
  spec_bind_with (setVIP restored)
  spec_bind_with (branch hr b.RIP)
  exact finish restored b.RIP (regRsp b)

end Kernel.Proofs.Direct.PrepNmi
