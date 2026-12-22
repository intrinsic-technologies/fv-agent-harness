import Kernel.Proofs.PrepTablesUserInstrChange
import Kernel.Proofs.PrepTablesUserInstrDescriptor

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

namespace Selector

def operand (s : BusCpu) (k : Nat) (mem : Bool) : BusCpu :=
  if mem then dataAccess (afterFetches s k) "load" else afterFetches s k

def effects (s : BusCpu) (k : Nat) (mem read : Bool) : MemEffect :=
  ⟨(shift read (operand s k mem)).oracle,
    (if read then ["load"] else []) ++ (if mem then ["load"] else []),[]⟩

def beforeWrite (s : BusCpu) (k : Nat) (mem : Bool) (next : Addr) : BusCpu :=
  {operand s k mem with Next_IP := next}

variable {s z : BusCpu} {i : Fin 16}

theorem before_variant (v : Prefix.Variant i s z) (k : Nat) (mem : Bool) (next : Addr) :
    Prefix.Variant i (beforeWrite s k mem next) (beforeWrite z k mem next) := by
  obtain ⟨st,m,es,eq,rfl⟩ := v
  cases mem <;> exact ⟨st,m,es,eq,rfl⟩

theorem confined (i : Fin 16) (s : BusCpu) (k : Nat) (mem read : Bool) :
    UserAccess.Confined i (effects s k mem read).stores := by
  intro x h
  cases h

theorem effects_apply (v : Prefix.Variant i s z) (k : Nat) (mem read : Bool) :
    (effects s k mem read).apply z = shift read (operand z k mem) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  cases mem <;> cases read <;> rfl

theorem effects_next (v : Prefix.Variant i s z) (k : Nat) (mem read : Bool) (next : Addr) :
    (Regs.linear s next s.RFLAGS).apply ((effects s k mem read).apply z) =
      shift read (beforeWrite z k mem next) := by
  have regs : Regs.linear s next s.RFLAGS =
      Regs.linear (shift read (operand z k mem)) next (shift read (operand z k mem)).RFLAGS := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    cases read <;> cases mem <;>
      simp only [Regs.linear,shift,operand,Bool.false_eq_true,↓reduceIte,DescriptorRead.afterLinear,
        dataAccess,afterFetches,perturb,swap]
  have next_only (t : BusCpu) :
      (Regs.linear t next t.RFLAGS).apply t = {t with Next_IP := next} := rfl
  rw [effects_apply v,regs,next_only]
  cases read <;> rfl

theorem before_segments (tags : Segments s) (k : Nat) (mem : Bool) (next : Addr) :
    Segments (beforeWrite s k mem next) := by
  cases mem <;> exact tags.transfer rfl rfl rfl rfl

variable [inst : Bindings]

private theorem source_after (h : Source inst i s) (k : Nat) :
    Source inst i (afterFetches s k) := h.transfer rfl rfl

private theorem source_read (h : Source inst i s) :
    Source inst i (dataAccess s "load") := h.transfer rfl rfl

private theorem source_next (h : Source inst i s) (next : Addr) :
    Source inst i {s with Next_IP := next} := h.transfer rfl rfl

theorem before_source (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (k : Nat) (mem : Bool) (next : Addr) : Source inst i (beforeWrite s k mem next) := by
  have src : Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  apply source_next
  cases mem
  · exact source_after src k
  · exact source_read (source_after src k)

end Selector

open Selector
variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {esc keep : Bool} {c : Instruction_Context}
  {ip next : Addr} {x : BitVec 8} {n j : Nat} {reg : BitVec 3}

theorem Opcode.assignSegment (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (valid : Is_Valid_Segment_Index reg true = .ok true)
    (sel : Segment_Selector) (k : Nat) (mem : Bool) (canon : Canonical next)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((Write_Segment reg sel).run (beforeWrite z k mem next))) :
    FullReplay i s := by
  have ss : (beforeWrite s k mem next).SS.is_stack = some true := by
    cases mem <;> exact d.ready.fields.stack
  have dst := Selector.write (before_source d gap k mem next)
    (before_segments d.ready.segments k mem next) ss valid sel
  let u := Regs.linear s next s.RFLAGS
  rcases dst with ⟨b,code,bad⟩|⟨b,change,good⟩
  · refine op.memoryException d u (.refl _) (effects s k mem b) (confined i _ _ _ _)
      ⟨GP_Exception,0,code⟩ (show UserFault.Hardware GP_Exception by unfold UserFault.Hardware; decide)
      (show GP_Exception ≠ 1 by decide) ?_
    intro z v
    rw [run z v,bad _ (before_variant v k mem next)]
    exact congrArg (fun t => some (Except.error (fault code),t)) (effects_next v k mem b next).symm
  · refine op.segment d u (.refl _) (effects s k mem b) (confined i _ _ _ _)
      (.straight rfl canon) change true ?_
    intro z v
    rw [run z v,good _ (before_variant v k mem next)]
    exact congrArg (fun t => some (Except.ok (),change.apply t)) (effects_next v k mem b next).symm

end Kernel.Proofs.Direct.UserInstr
