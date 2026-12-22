import Kernel.Proofs.UserRunMath
import Kernel.Proofs.UserAccessChain
import Kernel.Proofs.UserInstrAddress

namespace Kernel.Proofs.Direct.UserInstr.Multiply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {byte : BitVec 8}

def loaded (kind : Kind) (size : Int) (dst : BitVec 5) (y : BitVec size.toNat)
    (seg : Segment) (off a : Addr) : Prefix.SM Unit := do
  let x ← Logical_Mem_Read seg off size .Memory_Read .Normal_Alignment false
  modify ({ · with Next_IP := a })
  finish kind size dst x y

private theorem read (h : UserAccess.AccessState inst i s)
    {seg : Segment} {off addr : Addr} (hs : UserAccess.SegmentOK seg off addr)
    (size : Int) (width : size = 16 ∨ size = 32 ∨ size = 64) :
    (∃ err, UserAccess.DataFault err ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off size .Memory_Read .Normal_Alignment false).run z =
        (.error err,afterFetches z 1)) ∨
    (∃ x : BitVec size.toNat, ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off size .Memory_Read .Normal_Alignment false).run z =
        (.ok x,dataAccess z "load")) := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, size = k := ⟨size.toNat,by omega⟩
  have hw : UserAccess.Width k := by unfold UserAccess.Width; omega
  exact UserAccess.read h.hardware h.holes h.backed hs hw .Normal_Alignment
    .Memory_Read (.inl rfl) false (by simp) (by simp)

theorem register (op : Opcode i s esc c ip byte n j keep) (d : DecoderState inst i s)
    (kind : Kind) (dst : BitVec 5) (x y : BitVec c.operand_size.toNat)
    (a : Addr) (can : Canonical a) (k : Nat)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((finish kind c.operand_size dst x y).run
        {afterFetches z k with Next_IP := a})) : PathReplay i s := by
  refine completed op d kind dst x y a can (afterFetches s k).oracle [] ?_
  intro z v
  rw [run z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem memory (op : Opcode i s esc c ip byte n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (kind : Kind) (dst : BitVec 5) (y : BitVec c.operand_size.toNat)
    (seg : Segment) (which : seg = effSegment c s.DS ∨ seg = effSegment c s.SS)
    (off a : Addr) (can : Canonical a) (k : Nat)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((loaded kind c.operand_size dst y seg off a).run (afterFetches z k))) :
    PathReplay i s := by
  obtain ⟨_,hs⟩ := extra.segment d op.legacy which off
  have access : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  rcases read (access.after k) hs _ op.legacy.operand with ⟨err,f,bad⟩ | ⟨x,good⟩
  · let u := Regs.linear s s.Next_IP s.RFLAGS
    let e := MemEffect.mk (afterFetches (afterFetches s k) 1).oracle [] []
    have hc : UserAccess.Confined i e.stores := by
      intro _ hit
      contradiction
    refine (op.memoryFault d u (.refl _) e hc f ?_).path
    intro z v
    rw [run z v]
    apply congrArg some
    unfold loaded
    refine (specM_bind_run_error _ _ (bad _ (UserAccess.variantAfter v k))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine completed op d kind dst x y a can (dataAccess (afterFetches s k) "load").oracle
      ["load"] ?_
    intro z v
    rw [run z v]
    apply congrArg some
    unfold loaded
    spec_bind_with (good _ (UserAccess.variantAfter v k))
    spec_bind_rfl
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.Multiply
