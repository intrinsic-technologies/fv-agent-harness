import Kernel.Proofs.PrepTablesUserInstrHandle
import Kernel.Proofs.RunNmiIretLoad
import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

variable {sel : Segment_Selector} {s : BusCpu}

def UserSelector (sel : Segment_Selector) : Prop :=
  sel = 0x28 ∨ sel = 0x29 ∨ sel = 0x2a ∨ sel = 0x2b

def codeAt (sel : Segment_Selector) : Segment := {RunNmi.ucs with selector := sel}

theorem userSelector (ok : Selector.Allowed sel) (val : Selector.value sel = 0x00affb000000ffff) :
    UserSelector sel := by
  have within := ok.2
  rw [Selector.offset] at within
  have five : ∀ k : Fin 8, PrepTables.gdtTable.word k.val = 0x00affb000000ffff → k.val = 5 :=
    by decide
  have idx : (Segment_Selector.Index sel).toNat = 5 := five ⟨(Segment_Selector.Index sel).toNat,by omega⟩ val
  have ti : (Segment_Selector.TI sel).toNat = 0 := by
    have h := ok.1
    rw [Selector.isLocal,Except.ok.injEq,beq_eq_false_iff_ne] at h
    exact (show ∀ t : BitVec 1, t ≠ 1 → t.toNat = 0 from by decide) _ h
  have small : sel.toNat < 65536 := sel.isLt
  change (sel.extractLsb' 3 13).toNat = 5 at idx
  change (sel.extractLsb' 2 1).toNat = 0 at ti
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.reducePow]
    at idx ti
  have choices : sel.toNat = 40 ∨ sel.toNat = 41 ∨ sel.toNat = 42 ∨ sel.toNat = 43 := by omega
  rcases choices with a|a|a|a
  · exact .inl (BitVec.eq_of_toNat_eq a)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq a))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq a)))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq a)))

theorem UserSelector.fix (h : UserSelector sel) :
    {codeAt sel with selector := Segment_Selector.setRPL sel 3} = RunNmi.ucs := by
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem UserSelector.same (h : UserSelector sel)
    (rpl : Runtime.Unsigned (Segment_Selector.RPL sel) = 3) : sel = 0x2b := by
  rcases h with rfl|rfl|rfl|rfl
  · exact False.elim ((by decide : ¬ Runtime.Unsigned (Segment_Selector.RPL 0x28) = 3) rpl)
  · exact False.elim ((by decide : ¬ Runtime.Unsigned (Segment_Selector.RPL 0x29) = 3) rpl)
  · exact False.elim ((by decide : ¬ Runtime.Unsigned (Segment_Selector.RPL 0x2a) = 3) rpl)
  · rfl

theorem codeAt_loaded (h : Ready s) (sel : Segment_Selector) :
    DescriptorRead.loaded s.CS sel 0x00affb000000ffff = codeAt sel := by
  unfold DescriptorRead.loaded
  rw [h.csStack,h.code.code,h.code.data]
  rfl

theorem typeByDescriptor {cs t : Segment} (e : cs.descriptor = t.descriptor) :
    Get_Segment_Type cs = Get_Segment_Type t := by
  simp only [Get_Segment_Type,Is_Conforming_Code_Segment,Is_Non_Conforming_Code_Segment,
    Is_Code_Segment,Is_Data_Segment,e]

theorem validByDescriptor {cs t : Segment} (e : cs.descriptor = t.descriptor) :
    Is_Valid_Code_Segment cs 3 = Is_Valid_Code_Segment t 3 := by
  simp only [Is_Valid_Code_Segment,Is_Conforming_Code_Segment,Is_Non_Conforming_Code_Segment,
    Is_Code_Segment,e]

inductive FarClass : Segment → Prop
  | empty (cs : Segment) (kind : Get_Segment_Type cs = .ok .System_Reserved_Zero)
      (valid : Is_Valid_Code_Segment cs 3 = .ok false) : FarClass cs
  | data (cs : Segment) (kind : Get_Segment_Type cs = .ok .Data_Segment)
      (valid : Is_Valid_Code_Segment cs 3 = .ok false) : FarClass cs
  | kernel (cs : Segment) (sel : Segment_Selector) :
      FarClass (DescriptorRead.loaded cs sel 0x00af9b000000ffff)
  | busy (cs : Segment) (sel : Segment_Selector) :
      FarClass (DescriptorRead.loaded cs sel 0x01008b2020002068)
  | user (sel : Segment_Selector) (ok : UserSelector sel) : FarClass (codeAt sel)

private theorem fromOption {α : Type} {e : Except (Runtime.Error Empty) α} {v : α}
    (h : e.toOption = some v) : e = .ok v := by
  cases e
  · contradiction
  · exact congrArg Except.ok (Option.some.inj h)

private def nonCode (i : Fin 4) : Segment :=
  mkBootSeg 0 (([0x00cf93000000ffff,0x00cf13000000ffff,0x00cff3000000ffff,0] : List Addr).getD i.val 0) 0
    true false true false

private theorem nonCodeChecks : ∀ i : Fin 4,
    (Get_Segment_Type (nonCode i)).toOption =
      some (if i.val = 3 then .System_Reserved_Zero else .Data_Segment) ∧
    (Is_Valid_Code_Segment (nonCode i) 3).toOption = some false := by
  decide +kernel

theorem nonCodeClass (i : Fin 4) {cs : Segment}
    (desc : cs.descriptor = (nonCode i).descriptor) : FarClass cs := by
  have kind := (typeByDescriptor desc).trans (fromOption (nonCodeChecks i).1)
  have valid := (validByDescriptor desc).trans (fromOption (nonCodeChecks i).2)
  split at kind
  · exact .empty _ kind valid
  · exact .data _ kind valid

theorem classify (h : Ready s) (nn : Is_Null_Segment_Selector sel = .ok false)
    (ok : Selector.Allowed sel) :
    FarClass (DescriptorRead.loaded s.CS sel (Selector.value sel)) := by
  rcases Selector.values nn ok with val|val|val|val|val|val|val <;> rw [val]
  · exact .kernel _ _
  · exact nonCodeClass 0 rfl
  · exact nonCodeClass 1 rfl
  · exact nonCodeClass 2 rfl
  · rw [codeAt_loaded h]
    exact .user sel (userSelector ok val)
  · exact .busy _ _
  · exact nonCodeClass 3 rfl

theorem lookupCode [inst : Bindings] (i : Fin 16) (h : Ready s) (sel : Segment_Selector) :
    (∀ z, Selector.Source inst i z →
      (Load_Segment_Descriptor sel s.CS false).run z = (.error (Selector.gp sel),z)) ∨
    (∃ cs read, FarClass cs ∧ ∀ z, Selector.Source inst i z →
      (Load_Segment_Descriptor sel s.CS false).run z = (.ok cs,Selector.shift read z)) := by
  rcases Selector.descriptor_cases (inst := inst) i sel s.CS with
    ⟨_,nul⟩ | ⟨_,_,bad⟩ | ⟨nn,ok,load⟩
  · exact .inr ⟨nullDataSegment s.CS,false,nonCodeClass 3 rfl,nul⟩
  · exact .inl bad
  · exact .inr ⟨_,true,classify h nn ok,load⟩

end Kernel.Proofs.Direct.UserInstr.Branch
