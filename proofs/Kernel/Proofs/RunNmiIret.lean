import Kernel.Proofs.RunNmiInvalidate

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees DescriptorRead InterruptFrame
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000

def registers (s : BusCpu) (cs ss : Segment) (ip sp flags : Addr) : BusCpu :=
  {s with
    RFLAGS := iretFlags s.RFLAGS flags
    RIP := ip
    CS := cs
    CPL := Runtime.Unsigned (Segment_Selector.RPL cs.selector)
    Branch_Taken := true
    SS := ss
    GPR := Vector.set s.GPR (gprIndex 4) sp}

def returnUser (s : BusCpu) (ip sp flags : Addr) : BusCpu :=
  invalidate (registers (Nmi.returnLoads s) ucs uss ip sp flags)

def returnKernel (s : BusCpu) (ip sp flags : Addr) : BusCpu :=
  registers (Nmi.returnLoads s) kcs kss ip sp flags

variable {s : BusCpu} {a sp ip flags fin : Addr} [inst : Bindings]

theorem access_reads (hc : Access inst s) (n : Nat) : Access inst (afterReads s n) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have step (x : BusCpu) (h : Access inst x) : Access inst (dataAccess x "load") :=
      h.same rfl rfl
    exact step _ ih

omit inst in
private theorem postPriv (h : s.CPL = 0) : (Nmi.returnLoads s).CPL = 0 := by
  have l (t : BusCpu) (p : t.CPL = 0) : (afterLinear t).CPL = 0 := p
  have d (t : BusCpu) (p : t.CPL = 0) : (dataAccess t "load").CPL = 0 := p
  exact l _ (d _ (d _ (l s h)))

omit inst in
private theorem postSegments (h : Segments s) : Segments (Nmi.returnLoads s) := by
  have l (t : BusCpu) (x : Segments t) : Segments (afterLinear t) :=
    ⟨x.ds,x.es,x.fs,x.gs,x.fsBase,x.gsBase⟩
  have d (t : BusCpu) (x : Segments t) : Segments (dataAccess t "load") :=
    ⟨x.ds,x.es,x.fs,x.gs,x.fsBase,x.gsBase⟩
  exact l _ (d _ (d _ (l s h)))

private theorem farIret (hz : Access inst s) (flags : Addr) (cs : Segment) (ip : Addr) :
    (Branch_Far cs ip).run {s with RFLAGS := iretFlags s.RFLAGS flags} =
      (.ok (),{s with
        RFLAGS := iretFlags s.RFLAGS flags
        CS := cs
        RIP := ip
        Branch_Taken := true
        CPL := Runtime.Unsigned (Segment_Selector.RPL cs.selector)}) :=
  branch {s with RFLAGS := iretFlags s.RFLAGS flags} cs ip
    (Walk.supported hz.machine.cr0).toProtectedModePaging hz.machine.lma

omit inst in
private theorem finish_user (z : BusCpu) (ip sp flags : Addr)
    (data : Segments z) (lma : z.IA32_EFER.LMA = 1) :
    (do
      modify ({ · with SS := uss })
      RSP_write sp
      if decide ((3 : Int) > 0) then
        Invalidate_Inaccessible_Data_Segments (Segment_Selector.RPL 0x2b) : Walk.Action Unit).run
      {z with
        RFLAGS := iretFlags z.RFLAGS flags
        CS := ucs
        RIP := ip
        Branch_Taken := true
        CPL := 3} = (.ok (),invalidate (registers z ucs uss ip sp flags)) := by
  let t := registers z ucs uss ip sp flags
  have segs : Segments t := ⟨data.ds,data.es,data.fs,data.gs,data.fsBase,data.gsBase⟩
  spec_bind_rfl
  spec_bind_with (Nmi.setRsp _ sp)
  exact invalidate_run segs ucs_flat lma

omit inst in
private theorem finish_kernel (z : BusCpu) (ip sp flags : Addr) (ss : Segment) :
    (do
      modify ({ · with SS := ss })
      RSP_write sp
      if decide ((0 : Int) > 0) then
        Invalidate_Inaccessible_Data_Segments (Segment_Selector.RPL 8) : Walk.Action Unit).run
      {z with
        RFLAGS := iretFlags z.RFLAGS flags
        CS := kcs
        RIP := ip
        Branch_Taken := true
        CPL := 0} = (.ok (),registers z kcs ss ip sp flags) := by
  spec_bind_rfl
  spec_bind_with (Nmi.setRsp _ sp)
  rfl

theorem iretUser (hc : Access inst s) (priv : s.CPL = 0) (tab : Tables s)
    (cs : DescriptorRead.loaded s.CS 0x2b 0x00affb000000ffff = ucs)
    (stack : s.SS.is_stack = some true)
    (ss : DescriptorRead.loaded s.SS 0x23 0x00cff3000000ffff = uss)
    (data : Segments s)
    (can : Canonical s.CR4 ip)
    (tail : (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS a ucs ip).run
      (afterLinear s) = (.ok (sp,(0x23 : BitVec 16),fin),afterReads (afterLinear s) 2)) :
    (Iret_Protected_Or_IA32e_Mode 64 0x2b ip flags a).run s =
      (.ok (),returnUser s ip sp flags) := by
  let u := afterLinear s
  let v := afterReads u 2
  let z := Nmi.returnLoads s
  have hu : Access inst u := access_afterLinear hc
  have hv : Access inst v := access_reads hu 2
  have hz : Access inst z := access_afterLinear hv
  have tv : Tables v := tab.afterLinear.after_reads 2
  have m := in64BitMode_of_flatCode64 hc.flat hc.machine.lma
  have p := Nmi.readPriv (s := u) priv
  have targetOk := target (s := z) (ip := ip) ucs
    ((pinned hz.machine).mpr ((pinned hc.machine).mp can))
  have far := farIret hz flags ucs ip
  unfold Iret_Protected_Or_IA32e_Mode
  spec_bind_with m
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (checkCS priv 0x2b rfl)
  spec_bind_with (get_run s)
  spec_bind_with (userCS hc tab cs)
  spec_bind_with (liftM_run_of_ok (show Is_Code_Segment ucs = .ok true from rfl) u)
  spec_bind_with (liftM_run_of_ok (show Is_Valid_Code_Segment ucs 3 = .ok true from rfl) u)
  spec_bind_with (show (Segment_Descriptor.L.partial ucs.descriptor : Walk.Action (BitVec 1)).run u =
    (.ok 1,u) from rfl)
  spec_bind_with (show (Segment_Descriptor.D.partial ucs.descriptor : Walk.Action (BitVec 1)).run u =
    (.ok 0,u) from rfl)
  spec_bind_with (show (Segment_Descriptor.P.partial ucs.descriptor : Walk.Action (BitVec 1)).run u =
    (.ok 1,u) from rfl)
  spec_bind_with (ucs_mode u hu.machine.lma)
  spec_bind_with (fred hu)
  spec_bind_with p
  spec_bind_with p
  spec_bind_with (shadow hu 0 (by decide))
  spec_bind_rfl
  spec_bind_with (shadow hu 3 (by decide))
  spec_bind_rfl
  spec_bind_with (get_run u)
  spec_bind_with tail
  spec_bind_with (zeroExtend_full_run v sp)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0x23 = .ok false from rfl) v)
  spec_bind_with (userSS hv tv stack ss flags)
  spec_bind_with targetOk
  spec_bind_with (show (Segment_Descriptor.A.partial ucs.descriptor : Walk.Action (BitVec 1)).run z =
    (.ok 1,z) from rfl)
  spec_bind_with (Nmi.readPriv (s := z) (postPriv priv))
  spec_bind_with (Nmi.iopl z)
  iterate 12 spec_bind_rfl
  rw [ite_eq_left (Nmi.allowed z.RFLAGS)]
  iterate 4 spec_bind_rfl
  spec_bind_with far
  have segs : Segments z := postSegments data
  exact finish_user z ip sp flags segs hz.machine.lma

theorem iretKernel (hc : Access inst s) (priv : s.CPL = 0) (tab : Tables s)
    (cs : DescriptorRead.loaded s.CS 8 0x00af9b000000ffff = kcs)
    (stack : s.SS.is_stack = some true)
    (ss : DescriptorRead.loaded s.SS 0x10 0x00cf93000000ffff = kss)
    (can : Canonical s.CR4 ip)
    (tail : (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS a kcs ip).run
      (afterLinear s) = (.ok (sp,(0x10 : BitVec 16),fin),afterReads (afterLinear s) 2)) :
    (Iret_Protected_Or_IA32e_Mode 64 8 ip flags a).run s =
      (.ok (),returnKernel s ip sp flags) := by
  let u := afterLinear s
  let v := afterReads u 2
  let z := Nmi.returnLoads s
  have hu : Access inst u := access_afterLinear hc
  have hv : Access inst v := access_reads hu 2
  have hz : Access inst z := access_afterLinear hv
  have tv : Tables v := tab.afterLinear.after_reads 2
  have m := in64BitMode_of_flatCode64 hc.flat hc.machine.lma
  have p := Nmi.readPriv (s := u) priv
  have targetOk := target (s := z) (ip := ip) kcs
    ((pinned hz.machine).mpr ((pinned hc.machine).mp can))
  have far := farIret hz flags kcs ip
  unfold Iret_Protected_Or_IA32e_Mode
  spec_bind_with m
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (checkCS priv 8 rfl)
  spec_bind_with (get_run s)
  spec_bind_with (kernelCS hc tab cs)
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
  spec_bind_with p
  spec_bind_with p
  spec_bind_with (shadow hu 0 (by decide))
  spec_bind_rfl
  spec_bind_with (shadow hu 0 (by decide))
  spec_bind_rfl
  spec_bind_with (get_run u)
  spec_bind_with tail
  spec_bind_with (zeroExtend_full_run v sp)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0x10 = .ok false from rfl) v)
  spec_bind_with (kernelSS hv tv stack ss flags)
  spec_bind_with targetOk
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Walk.Action (BitVec 1)).run z =
    (.ok 1,z) from rfl)
  spec_bind_with (Nmi.readPriv (s := z) (postPriv priv))
  spec_bind_with (Nmi.iopl z)
  iterate 12 spec_bind_rfl
  rw [ite_eq_left (Nmi.allowed z.RFLAGS)]
  iterate 4 spec_bind_rfl
  spec_bind_with far
  exact finish_kernel z ip sp flags kss

theorem iretNull (hc : Access inst s) (priv : s.CPL = 0) (tab : Tables s)
    (cs : DescriptorRead.loaded s.CS 8 0x00af9b000000ffff = kcs)
    (stack : s.SS.is_stack = some true)
    (can : Canonical s.CR4 ip)
    (tail : (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS a kcs ip).run
      (afterLinear s) = (.ok (sp,(0 : BitVec 16),fin),afterReads (afterLinear s) 2)) :
    (Iret_Protected_Or_IA32e_Mode 64 8 ip flags a).run s =
      (.ok (),registers (afterReads (afterLinear s) 2) kcs (nullStack s.SS) ip sp flags) := by
  let u := afterLinear s
  let v := afterReads u 2
  let z := v
  have hu : Access inst u := access_afterLinear hc
  have hv : Access inst v := access_reads hu 2
  have hz : Access inst z := hv
  have m := in64BitMode_of_flatCode64 hc.flat hc.machine.lma
  have p := Nmi.readPriv (s := u) priv
  have targetOk := target (s := z) (ip := ip) kcs
    ((pinned hz.machine).mpr ((pinned hc.machine).mp can))
  have far := farIret hz flags kcs ip
  unfold Iret_Protected_Or_IA32e_Mode
  spec_bind_with m
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (checkCS priv 8 rfl)
  spec_bind_with (get_run s)
  spec_bind_with (kernelCS hc tab cs)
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
  spec_bind_with p
  spec_bind_with p
  spec_bind_with (shadow hu 0 (by decide))
  spec_bind_rfl
  spec_bind_with (shadow hu 0 (by decide))
  spec_bind_rfl
  spec_bind_with (get_run u)
  spec_bind_with tail
  spec_bind_with (zeroExtend_full_run v sp)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0 = .ok true from rfl) v)
  spec_bind_with (nullSS hv stack flags)
  spec_bind_with targetOk
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Walk.Action (BitVec 1)).run z =
    (.ok 1,z) from rfl)
  spec_bind_with (Nmi.readPriv (s := z) priv)
  spec_bind_with (Nmi.iopl z)
  iterate 12 spec_bind_rfl
  rw [ite_eq_left (Nmi.allowed z.RFLAGS)]
  iterate 4 spec_bind_rfl
  spec_bind_with far
  exact finish_kernel z ip sp flags (nullStack s.SS)

end Kernel.Proofs.Direct.RunNmi
