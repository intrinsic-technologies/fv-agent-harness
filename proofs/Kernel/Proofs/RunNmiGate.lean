import Kernel.Proofs.RunNmiDescriptors
import Kernel.Proofs.InterruptGate

noncomputable section

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees DescriptorRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def ist (v : Fin 32) : Nat := if v.val == 1 then 1 else if v.val == 2 then 2 else 0
def gateWords (v : Fin 32) := encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) 8 (ist v)
def gateAddr (v : Fin 32) := 0x1201000#64 + BitVec.ofNat 64 (16 * v.val)
def selector (v : Fin 32) : Segment_Selector := BitVec.ofNat 16 v.val

def gate (v : Fin 32) : Segment :=
  { selector := selector v
    descriptor := Runtime.InitializedBits.ofValue (gateWords v).1
    descriptor_high := Runtime.InitializedBits.ofValue 0
    descriptor_valid := some true
    is_stack := none, is_code := none, is_64bit_mode_data_segment := none }

theorem gateType (v : Fin 32) : Get_Segment_Type (gate v) = .ok .System_Interrupt_Gate := by
  have all : ∀ i, (Get_Segment_Type (gate i)).toOption = some .System_Interrupt_Gate := by
    decide +kernel
  have h := all v
  cases eq : Get_Segment_Type (gate v) <;> rw [eq] at h
  · contradiction
  · exact congrArg Except.ok (Option.some.inj h)

theorem gateFields : ∀ v : Fin 32,
    Segment_Descriptor.S (gateWords v).1 = 0 ∧
    Segment_Descriptor.«Type» (gateWords v).1 = 14 ∧
    Segment_Descriptor.Selector (gateWords v).1 = 8 ∧
    Segment_Descriptor.P (gateWords v).1 = 1 ∧
    Segment_Descriptor.DPL (gateWords v).1 = 0 ∧
    Segment_Descriptor.IST (gateWords v).1 = BitVec.ofNat 3 (ist v) ∧
    (gateWords v).2 = 0 ∧
    Runtime.assignSlice (BitVec.zeroExtend 64 (Segment_Descriptor.Offset (gateWords v).1))
      32 32 (Descriptor_High.Base_High 0) = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v := by decide +kernel

theorem gatePresent (s : BusCpu) (v : Fin 32) :
    (Segment_Descriptor.P.partial (gate v).descriptor : Walk.Action (BitVec 1)).run s =
      (.ok 1,s) := by
  rw [← (gateFields v).2.2.2.1]
  simp only [gate, Segment_Descriptor.P.partial, readSlice_ofValue]
  rfl

theorem gateIst (s : BusCpu) (v : Fin 32) :
    (Segment_Descriptor.IST.partial (gate v).descriptor : Walk.Action (BitVec 3)).run s =
      (.ok (BitVec.ofNat 3 (ist v)),s) := by
  rw [← (gateFields v).2.2.2.2.2.1]
  simp only [gate, Segment_Descriptor.IST.partial, readSlice_ofValue]
  rfl

theorem gateDpl (s : BusCpu) (v : Fin 32) :
    (Segment_Descriptor.DPL.partial (gate v).descriptor : Walk.Action (BitVec 2)).run s =
      (.ok 0,s) := by
  rw [← (gateFields v).2.2.2.2.1]
  simp only [gate, Segment_Descriptor.DPL.partial, readSlice_ofValue]
  rfl

theorem gateBounds : ∀ v : Fin 32,
    0x100000 ≤ (gateAddr v).toNat ∧ (gateAddr v).toNat + 8 ≤ 2^30 ∧
    0x100000 ≤ (gateAddr v + 8).toNat ∧ (gateAddr v + 8).toNat + 8 ≤ 2^30 ∧
    ¬ (Runtime.Unsigned (selector v) * 16 + 16 - 1 > Runtime.Unsigned (511#16)) ∧
    ¬ (Runtime.Unsigned (selector v) * 16 + 15 > Runtime.Unsigned (511#16)) ∧
    0x1201000#64 + BitVec.ofInt 64 (Runtime.Unsigned (selector v) * 16) = gateAddr v := by
  decide +kernel

theorem gateAdd (v : Fin 32) :
    Std.Bits.Add_int (n := 64) 0x1201000 (Runtime.Unsigned (selector v) * 16) =
      .ok (gateAddr v) := by
  rw [stdAddInt_eq_ok _ _ (by decide)]
  exact congrArg Except.ok (gateBounds v).2.2.2.2.2.2

theorem vectorCheck (s : BusCpu) (v : Fin 32) :
    (Runtime.assert (Runtime.inRange v.val 0 255) : Walk.Action Unit).run s =
      (.ok (),s) := by
  have range : Runtime.inRange v.val 0 255 = true := by
    simp only [Runtime.inRange,Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [assert_of_true range]
  rfl

variable {s : BusCpu}

theorem skipGuard {α : Type} {c : Bool} {fail pass : Walk.Action α}
    {x : α} {t : BusCpu} (h : c = false) (rest : pass.run s = (.ok x,t)) :
    (if c then fail else pass).run s = (.ok x,t) := by
  rw [h]
  exact rest

private theorem idtr (h : Tables s) :
    (get : Walk.Action BusCpu).run s =
      (.ok {s with IDTR := {base := 0x1201000, limit := 511}},s) := by
  rw [← h.idtr]
  rfl

variable [inst : Bindings]

theorem mode (hc : Access inst s) :
    Current_Mode.run s = (.ok .IA32e_Mode,s) :=
  currentMode_run s (Walk.supported hc.machine.cr0).toProtectedModePaging hc.machine.lma

theorem control (hc : Access inst s) :
    (get : Walk.Action BusCpu).run s =
      (.ok {s with IA32_EFER := {s.IA32_EFER with LMA := 1}},s) := by
  rw [← hc.machine.lma]
  rfl

theorem gateLow (hc : Access inst s) (h : Tables s) (v : Fin 32) (ev : Vectored_Event_Type)
    (word : WordAt s.external.ram (gateAddr v) (gateWords v).1) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor ev v.val (selector v)).run s =
      (.ok (gate v),afterLinear s) := by
  obtain ⟨lo,hi,_,_,limit,_,_⟩ := gateBounds v
  have can := (isCanonicalWrtPagingMode_zero_run s (gateAddr v) false).trans
    (hc.machine.canonical_low _ 1 (by decide) (by omega) false)
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor
  spec_bind_with (vectorCheck s v)
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 16 : Walk.Action Int).run s = (.ok 16,s) from rfl)
  spec_bind_with (idtr h)
  spec_bind_with (liftM_run_of_ok (gateAdd v) s)
  spec_bind_with (zeroExtend_full_run s _)
  spec_bind_with (idtr h)
  apply skipGuard
  · exact decide_eq_false limit
  spec_bind_with (canonical_check hc _ 0 can)
  spec_bind_with (mode hc)
  spec_bind_with (linear hc word ⟨lo,hi⟩)
  rfl

theorem gateHigh (hc : Access inst s) (h : Tables s) (v : Fin 32) (ev : Vectored_Event_Type)
    (word : WordAt s.external.ram (gateAddr v + 8) (gateWords v).2) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor_High (selector v) ev v.val true).run s =
      (.ok (0 : Addr),afterLinear s) := by
  obtain ⟨_,_,lo,hi,_,limit,_⟩ := gateBounds v
  have can := (isCanonicalWrtPagingMode_zero_run s (gateAddr v + 8) false).trans
    (hc.machine.canonical_low _ 1 (by decide) (by omega) false)
  rw [(gateFields v).2.2.2.2.2.2.1] at word
  have add : Std.Bits.Add_int (n := 64) (gateAddr v) 8 = .ok (gateAddr v + 8#64) := by
    rw [stdAddInt_eq_ok _ _ (by decide)]
    rfl
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor_High
  spec_bind_with (vectorCheck s v)
  spec_bind_with (mode hc)
  spec_bind_with (show (pure (Runtime.Unsigned (selector v) * 16) : Walk.Action Int).run s =
    (.ok (Runtime.Unsigned (selector v) * 16),s) from rfl)
  spec_bind_with (idtr h)
  spec_bind_with (liftM_run_of_ok (gateAdd v) s)
  spec_bind_with (liftM_run_of_ok add s)
  spec_bind_with (zeroExtend_full_run s _)
  spec_bind_with (idtr h)
  apply skipGuard
  · exact decide_eq_false limit
  spec_bind_with (canonical_check hc _ 0 can)
  exact linear hc word ⟨lo,hi⟩

theorem gateSize (hc : Access inst s) (v : Fin 32) :
    (Get_System_Segment_Size (gate v)).run s = (.ok (64 : Int),s) := by
  have sys : (Segment_Descriptor.S.partial (gate v).descriptor : Walk.Action (BitVec 1)).run s =
      (.ok 0,s) := by
    rw [← (gateFields v).1]
    simp only [gate, Segment_Descriptor.S.partial, readSlice_ofValue]
    rfl
  have ty : (Segment_Descriptor.«Type».partial (gate v).descriptor : Walk.Action (BitVec 4)).run s =
      (.ok 14,s) := by
    rw [← (gateFields v).2.1]
    simp only [gate, Segment_Descriptor.«Type».partial, readSlice_ofValue]
    rfl
  unfold Get_System_Segment_Size
  spec_bind_with sys
  spec_bind_rfl
  spec_bind_with ty
  spec_bind_with (control hc)
  rfl

theorem gateTarget (hc : Access inst s) (h : Tables s) (v : Fin 32) (ev : Vectored_Event_Type)
    (word : WordAt s.external.ram (gateAddr v + 8) (gateWords v).2)
    (cs : DescriptorRead.loaded s.CS 8 0x00af9b000000ffff = kcs) :
    (Get_Target_From_Gate (gate v) ev v.val).run s =
      (.ok (kcs,Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v),afterLinear (afterLinear s)) := by
  have ht := access_afterLinear hc
  have hu := access_afterLinear ht
  have dpl : (Segment_Descriptor.DPL.partial kcs.descriptor : Walk.Action (BitVec 2)).run
      (afterLinear (afterLinear s)) = (.ok 0,afterLinear (afterLinear s)) := rfl
  have sel : (Segment_Descriptor.Selector.partial (gate v).descriptor :
      Walk.Action (BitVec 16)).run s = (.ok 8,s) := by
    rw [← (gateFields v).2.2.1]
    simp only [gate, Segment_Descriptor.Selector.partial, readSlice_ofValue]
    rfl
  have desc : (Load_Segment_Descriptor 8 (afterLinear s).CS false).run (afterLinear s) =
      (.ok kcs,afterLinear (afterLinear s)) := by
    rw [← cs]
    exact load h.afterLinear ht 8 _ rfl rfl (by decide) h.installed.cs
  let off := Segment_Descriptor.Offset (gateWords v).1
  have ext : (Std.Bits.Zero_Extend (source_size := 32) off 64 :
      Walk.Action Addr).run s = (.ok (BitVec.zeroExtend 64 off),s) := by
    rw [stdZeroExtend_eq_pure (n := 32) off (by decide)]
    rfl
  have ok : ¬ Runtime.Unsigned (0#2) > (afterLinear (afterLinear s)).CPL :=
    Int.not_lt.mpr hu.cpl.1
  unfold Get_Target_From_Gate
  spec_bind_with (vectorCheck s v)
  spec_bind_with sel
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (gateType v) s)
  spec_bind_rfl
  spec_bind_with (control hc)
  spec_bind_with (gatePresent s v)
  spec_bind_with (show (Segment_Descriptor.Offset.partial (gate v).descriptor :
    Walk.Action (BitVec 32)).run s = (.ok off,s) by
      simp only [gate, Segment_Descriptor.Offset.partial, readSlice_ofValue]
      rfl)
  spec_bind_with ext
  spec_bind_with (control hc)
  spec_bind_with (gateHigh hc h v ev word)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Is_Zero (size := 5) 0 =
    .ok true from rfl) (afterLinear s))
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 8 =
    .ok false from rfl) (afterLinear s))
  spec_bind_with (get_run (afterLinear s))
  spec_bind_with desc
  spec_bind_with (liftM_run_of_ok (show Is_Code_Segment kcs =
    .ok true from rfl) (afterLinear (afterLinear s)))
  spec_bind_with dpl
  spec_bind_with (control hu)
  apply skipGuard
  · change (!true or decide (Runtime.Unsigned (0#2) > (afterLinear (afterLinear s)).CPL)) = false
    rw [decide_eq_false ok]
    rfl
  spec_bind_with (control hu)
  spec_bind_with (kcs_mode _ hu.machine.lma)
  spec_bind_with dpl
  spec_bind_with (gateSize hu v)
  exact congrArg (fun ip : Addr => (Except.ok (ε := Runtime.Error X86.Exception) (kcs,ip),afterLinear (afterLinear s)))
    (gateFields v).2.2.2.2.2.2.2

end Kernel.Proofs.Direct.RunNmi
