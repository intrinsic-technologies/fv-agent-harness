import Kernel.Proofs.RunNmiControl
import Kernel.Proofs.RunNmiGate
import Kernel.Proofs.RunNmiPush
import Kernel.Proofs.RunNmiCanonical

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptPush
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {s : BusCpu}

structure VectorInput (s : BusCpu) : Prop where
  tables : Tables s
  backed : InterruptFrame.Backed s.external.ram
  cs : DescriptorRead.loaded s.CS 8 0x00af9b000000ffff = kcs
  stack : s.SS.is_stack = some true
  ss : ∃ n, Is_Null_Segment_Selector s.SS.selector = .ok n ∧
    s.SS.descriptor_valid = some (!n)
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  active : s.Thread_Status = .THREAD_ACTIVE
  single : s.Debug_Single_Step_Trap_Detected = false
  task : s.Debug_Task_Switch_Trap_Detected = false
  commit : s.Committed_To_Task_Switch = false

def vectorEnd (s : BusCpu) : BusCpu :=
  {Nmi.vectorEnd s with CS := kcs, CPL := 0, SS := tempSS s.CPL s.SS, RFLAGS := clearFlags s.RFLAGS}

private theorem no_commit (v : VectorInput s) :
    (modify ({· with Committed_To_Task_Switch := false}) : Walk.Action Unit).run s =
      (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with Committed_To_Task_Switch := false}) = _
  rw [← v.commit]

private theorem splitRun {c : Bool} {yes no : Walk.Action Unit} {t : BusCpu}
    (left : c = true → yes.run s = (.ok (),t))
    (right : c = false → no.run s = (.ok (),t)) :
    (if c then yes else no).run s = (.ok (),t) := by
  cases c
  · exact right rfl
  · exact left rfl

def branched (s : BusCpu) : BusCpu :=
  {Nmi.afterSave s with
    RFLAGS := clearFlags s.RFLAGS
    RIP := 0x207290
    CS := kcs
    CPL := 0
    Branch_Taken := true}

variable [inst : Bindings]

theorem no_error (hc : Access inst s) :
    (Should_Push_Error_Code .Non_Maskable_Interrupt 2).run s = (.ok false,s) := by
  unfold Should_Push_Error_Code
  spec_run [Current_Mode => mode hc]

theorem stack_finish (hc : Access inst s) (v : VectorInput s) :
    (Update_Stack_Pointer (tempSS s.CPL s.SS) 0x1208fd8).run (branched s) =
      (.ok (),vectorEnd s) := by
  have flat : In64BitMode {(branched s) with SS := tempSS s.CPL s.SS} :=
    in64BitMode_of_flatCode64 kcs_flat hc.machine.lma
  exact assign_stack (s := branched s) (tempStack s.CPL v.stack) flat _

theorem after_load (hc : Access inst s) : Access inst (dataAccess s "load") :=
  hc.same rfl rfl

theorem after_code (hc : Access inst s) (x : Selector_Error_Code) :
    Access inst {s with Default_Error_Code := x} := hc.same rfl rfl

theorem access_stack (hc : Access inst s) : Access inst (Nmi.toStack s) := by
  rw [Nmi.toStack_eq]
  exact after_code (after_load (access_afterLinear (access_afterLinear (access_afterLinear hc)))) _

theorem access_five (hc : Access inst s) (b : X86.State Ram) : Access inst (five b s) :=
  hc.transfer (five_fixed b s) (five_pages b s)

theorem access_saved (hc : Access inst s) : Access inst (Nmi.afterSave s) := by
  rw [Nmi.afterSave_eq]
  exact after_code (access_five (access_stack hc) (Nmi.image s)) 0

omit inst in
private theorem gate_cpl (s : BusCpu) :
    (Nmi.gateReads s).CPL = s.CPL := by
  have h (x : BusCpu) : (afterLinear x).CPL = x.CPL := rfl
  have g (x : BusCpu) : (dataAccess x "load").CPL = x.CPL := rfl
  unfold Nmi.gateReads
  rw [g,h,h,h]

omit inst in
private theorem gate_ss (s : BusCpu) :
    (Nmi.gateReads s).SS = s.SS := by
  have g (x : BusCpu) : (dataAccess x "load").SS = x.SS := rfl
  unfold Nmi.gateReads
  rw [g,Nmi.linear_ss,Nmi.linear_ss,Nmi.linear_ss]

omit inst in
private theorem get_dpl (s : BusCpu) :
    (get : Walk.Action BusCpu).run (Nmi.gateReads s) =
      (.ok {(Nmi.gateReads s) with CPL := s.CPL},Nmi.gateReads s) := by
  have same (x : BusCpu) (cpl : Int) (eq : x.CPL = cpl) :
      (get : Walk.Action BusCpu).run x = (.ok {x with CPL := cpl},x) := by rw [← eq]; rfl
  exact same _ _ (gate_cpl s)

omit inst in
private theorem clearTF (s : BusCpu) (f : Addr) :
    (RFLAGS.setTF 0).run {s with RFLAGS := f} =
      (.ok (),{s with RFLAGS := RFLAGS_Type.setTF f 0}) := rfl

omit inst in
private theorem clearIF (s : BusCpu) (f : Addr) :
    (RFLAGS.setIF 0).run {s with RFLAGS := RFLAGS_Type.setTF f 0} =
      (.ok (),{s with RFLAGS := RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0}) := rfl

omit inst in
private theorem clearVM (s : BusCpu) (f : Addr) :
    (RFLAGS.setVM 0).run {s with RFLAGS := RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0} =
      (.ok (),{s with RFLAGS := RFLAGS_Type.setVM (RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0) 0}) := rfl

omit inst in
private theorem clearRF (s : BusCpu) (f : Addr) :
    (RFLAGS.setRF 0).run {s with RFLAGS := RFLAGS_Type.setVM (RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0) 0} =
      (.ok (),{s with RFLAGS := RFLAGS_Type.setRF (RFLAGS_Type.setVM (RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0) 0) 0}) := rfl

omit inst in
private theorem clearNT (s : BusCpu) (f : Addr) :
    (RFLAGS.setNT 0).run {s with RFLAGS := RFLAGS_Type.setRF (RFLAGS_Type.setVM (RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0) 0) 0} =
      (.ok (),{s with RFLAGS := RFLAGS_Type.setNT (RFLAGS_Type.setRF (RFLAGS_Type.setVM (RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0) 0) 0) 0}) := rfl

private theorem gate2Size (h : Access inst s) :
    (Get_System_Segment_Size InterruptGate.gate).run s = (.ok (64 : Int),s) :=
  gateSize h 2

private theorem firstStore {ss : Segment} {b : X86.State Ram} (sp : Pushes ss b s) :
    (Push_Stack ss (Runtime.assignSlice (0x1209000 : Addr) 0 4 (0 : BitVec 4))
      kcs 64 64 (BitVec.zeroExtend 64 b.SS.selector) false).run s =
      (.ok (0x1208ff8 : Addr),afterSS b s) := by
  rw [show Runtime.assignSlice (0x1209000 : Addr) 0 4 (0 : BitVec 4) = 0x1209000 from rfl]
  exact sp.savedSS

set_option maxHeartbeats 700000 in
theorem vector_run (hc : Access inst s) (v : VectorInput s) (err : BitVec 32) :
    (Handle_Vectored_Event .Non_Maskable_Interrupt 2 err s.RIP).run s =
      (.ok (),vectorEnd s) := by
  let a := afterLinear s
  let b := afterLinear (afterLinear a)
  let d := Nmi.gateReads s
  let z := Nmi.afterSave s
  have ta := v.tables.afterLinear
  have tb := ta.afterLinear.afterLinear
  have ha : Access inst a := access_afterLinear hc
  have hb : Access inst b := access_afterLinear (access_afterLinear ha)
  have hd : Access inst d := after_load hb
  have ht := access_stack hc
  have hz : Access inst z := access_saved hc
  have nul : Null_Segment d.SS = .ok (nullStack s.SS) := by
    rw [show d.SS = s.SS from gate_ss s]
    rfl
  have bss : b.SS = s.SS := by
    unfold b a
    rw [Nmi.linear_ss,Nmi.linear_ss,Nmi.linear_ss]
  have finish := stack_finish hc v
  have dg : Clear_Debug_Single_Step_Traps.run z = (.ok (),z) := Nmi.debug z v.single v.task
  have dpl (t : BusCpu) : (Segment_Descriptor.DPL.partial kcs.descriptor :
      Walk.Action (BitVec 2)).run t = (.ok 0,t) := rfl
  have pg := (Walk.supported hc.machine.cr0).toProtectedModePaging
  have mid := currentMode_run {z with RFLAGS := RFLAGS_Type.setTF z.RFLAGS 0} pg hc.machine.lma
  have far := branch {z with RFLAGS := clearFlags s.RFLAGS} kcs 0x207290 pg hc.machine.lma
  have lo : (Load_Interrupt_Or_Trap_Gate_Descriptor .Non_Maskable_Interrupt 2 2).run s =
      (.ok InterruptGate.gate,a) := gateLow hc v.tables 2 .Non_Maskable_Interrupt v.tables.installed.gate.1
  have dest : (Get_Target_From_Gate InterruptGate.gate .Non_Maskable_Interrupt 2).run a =
      (.ok (kcs,(0x207290 : Addr)),b) :=
    gateTarget ha ta 2 .Non_Maskable_Interrupt ta.installed.gate.2 v.cs
  have ist : (Segment_Descriptor.IST.partial InterruptGate.gate.descriptor :
      Walk.Action (BitVec 3)).run b = (.ok 2,b) := rfl
  obtain ⟨n,nn,valid⟩ := v.ss
  have val : (Runtime.readInitialized b.SS.descriptor_valid : Walk.Action Bool).run b =
      (.ok (!n),b) := by
    rw [show b.SS.descriptor_valid = some (!n) from valid]
    rfl
  unfold Handle_Vectored_Event
  spec_bind_rfl
  spec_bind_with (Nmi.noVMX v.vmx)
  spec_bind_with (fred hc)
  spec_bind_with (Nmi.runActive v.active)
  spec_bind_with (Nmi.save_flags s)
  spec_bind_with (no_error hc)
  spec_bind_with (no_commit v)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Unsigned_Saturate 2 16 = .ok 2 from rfl) s)
  spec_bind_with lo
  spec_bind_with (liftM_run_of_ok (show Get_Segment_Type InterruptGate.gate =
    .ok .System_Interrupt_Gate from rfl) a)
  spec_bind_with (mode ha)
  spec_bind_with (control ha)
  spec_bind_rfl
  spec_bind_with (show (Segment_Descriptor.P.partial InterruptGate.gate.descriptor :
    Walk.Action (BitVec 1)).run a = (.ok 1,a) from rfl)
  spec_bind_with dest
  spec_bind_with (show (Segment_Descriptor.P.partial kcs.descriptor : Walk.Action (BitVec 1)).run b =
    (.ok 1,b) from rfl)
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Walk.Action (BitVec 1)).run b =
    (.ok 1,b) from rfl)
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok nn b)
  spec_bind_with (get_run b)
  spec_bind_with val
  refine skipGuard (s := b) (x := ()) (t := vectorEnd s) ?_ ?_
  · change (!n and !(!n)) = false
    cases n <;> rfl
  spec_bind_with (liftM_run_of_ok (show Is_Non_Conforming_Code_Segment kcs = .ok true from rfl) b)
  spec_bind_with (dpl b)
  spec_bind_with (get_run b)
  spec_bind_with (get_run b)
  spec_bind_with (get_run b)
  spec_bind_with (Nmi.rstack b)
  spec_bind_with (liftM_run_of_ok (show Bit true = .ok 1 from rfl) b)
  spec_bind_with (control hb)
  spec_bind_with ist
  spec_bind_with ist
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok (limit tb) b)
  spec_bind_with (get_run b)
  spec_bind_with (ist2 tb hb)
  spec_bind_with (dpl d)
  spec_bind_with (get_dpl s)
  apply splitRun (s := d) (t := vectorEnd s)
  case' left =>
    intro test
    let installed := {nullStack s.SS with
      selector := Segment_Selector.setRPL (nullStack s.SS).selector 0}
    have higher : tempSS s.CPL s.SS = installed := by
      unfold tempSS
      rw [ite_eq_left (show decide (0 < s.CPL) = true from test)]
      simp only [installed,nullStack,show Segment_Selector.setRPL 0 0 = 0 by decide]
    have sp := pushes ht v.backed (ss := {nullStack s.SS with
      selector := Segment_Selector.setRPL (nullStack s.SS).selector 0}) v.stack (Nmi.image s)
    spec_bind_with (get_run d)
    spec_bind_with (liftM_run_of_ok nul d)
    spec_bind_with (dpl d)
  case' right =>
    intro test
    have higher : tempSS s.CPL s.SS = b.SS := by
      unfold tempSS
      rw [ite_eq_right (Bool.eq_false_iff.mp (show decide (0 < s.CPL) = false from test))]
      exact bss.symm
    have stack : b.SS.is_stack = some true := by rw [bss]; exact v.stack
    have sp := pushes ht v.backed stack (Nmi.image s)
  all_goals
    rw [higher] at finish
    spec_bind_with (control hd)
    spec_bind_with (gate2Size hd)
    spec_bind_with (liftM_run_of_ok (show Bit true = .ok 1 from rfl) d)
    spec_bind_with (Nmi.toStack_run s)
    spec_bind_with (mode ht)
    spec_bind_with (get_run (Nmi.toStack s))
    spec_bind_with (Nmi.extended (Nmi.toStack s) s.SS.selector)
    have first := firstStore sp
    spec_bind_with first
    spec_bind_with (Nmi.rstack (afterSS (Nmi.image s) (Nmi.toStack s)))
    spec_bind_with sp.rsp
    spec_bind_with sp.flags
    spec_bind_with (get_run (afterFlags (Nmi.image s) (Nmi.toStack s)))
    spec_bind_with (Nmi.extended (afterFlags (Nmi.image s) (Nmi.toStack s)) s.CS.selector)
    spec_bind_with sp.cs
    spec_bind_with sp.rip
    spec_bind_rfl
    spec_bind_with (Nmi.reset_code s)
    spec_bind_with (check hz.machine kcs_flat (canonical_text z.CR4
      (show inText 0x207290 from ⟨by decide,by decide⟩)))
    spec_bind_with (mode hz)
    spec_bind_with (control hz)
    spec_bind_with (shadow hz z.CPL hz.cpl)
    spec_bind_with (control hz)
    refine skipGuard (s := z) (x := ()) (t := vectorEnd s) ?_ ?_
    · change (false and (z.CPL == 3)) = false
      cases (z.CPL == 3) <;> rfl
    spec_bind_with (dpl z)
    spec_bind_with (shadow hz 0 (by decide))
    spec_bind_with (dpl z)
    spec_bind_with (endbranch hz 0 (by decide))
    spec_bind_with dg
    spec_bind_with (clearTF z z.RFLAGS)
    spec_bind_with mid
    spec_bind_with (clearIF z z.RFLAGS)
    spec_bind_with (clearVM z z.RFLAGS)
    spec_bind_with (clearRF z z.RFLAGS)
    spec_bind_with (clearNT z z.RFLAGS)
    spec_bind_with (liftM_run_of_ok (show Is_Conforming_Code_Segment kcs = .ok false from rfl)
      {z with RFLAGS := clearFlags s.RFLAGS})
    spec_bind_with far
    exact finish

end Kernel.Proofs.Direct.RunNmi
