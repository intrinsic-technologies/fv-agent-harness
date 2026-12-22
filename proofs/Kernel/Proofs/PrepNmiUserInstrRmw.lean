import Kernel.Proofs.PrepNmiUserInstrAccess
import Kernel.Proofs.PrepNmiUserInstrAdjust

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {n j k w : Nat} {keep : Bool} {x : BitVec 8} {seg : Segment} {ea a : Addr}

def updated (s : BusCpu) (k : Nat) (endIP : Addr) (f : StatusFlags) : BusCpu :=
  setFlags (withNextIP (dataAccess (afterFetches s k) "load") endIP) f

def writeEffect (s : BusCpu) (k : Nat) (ops : Stores) : MemEffect :=
  ⟨oracleSkip (oracleSkip (afterFetches s k).oracle 464) 464,["store","load"],ops⟩

theorem updatedFixed (s : BusCpu) (k : Nat) (endIP : Addr) (f : StatusFlags) :
    fixedPart (updated s k endIP f) = fixedPart s := by
  simp only [fixedPart,updated,setFlags,withNextIP,dataAccess,afterFetches,beforeFetch,
    resetStepFields,clearStatusFlags_store]

theorem updatedVariant (v : Prefix.Variant i s z) (k : Nat) (endIP : Addr) (f : StatusFlags) :
    Prefix.Variant i (updated s k endIP f) (updated z k endIP f) := by
  obtain ⟨st,m,es,ha,rfl⟩ := v
  exact ⟨st,m,es,ha,rfl⟩

theorem updatedFail (v : Prefix.Variant i s z) (k : Nat) (endIP : Addr) (f : StatusFlags) :
    afterFetches (updated z k endIP f) 1 =
      (Regs.linear s endIP (f.store s.RFLAGS)).apply
        (((Before.loaded s k endIP).fault 464).apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  simp only [updated,afterFetches,setFlags,withNextIP,dataAccess,Before.loaded,Before.fault,
    Regs.linear,Regs.apply,MemEffect.apply,UserAccess.storeBytes,List.foldl_nil,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  rfl

theorem updatedStore (v : Prefix.Variant i s z) (k : Nat) (endIP : Addr) (f : StatusFlags)
    (ops : Stores) : afterStore (updated z k endIP f) ops =
      (Regs.linear s endIP (f.store s.RFLAGS)).apply ((writeEffect s k ops).apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  simp only [afterStore,updated,setFlags,withNextIP,dataAccess,writeEffect,Regs.linear,Regs.apply,
    MemEffect.apply,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  rfl

variable [inst : Bindings]

def rmwWrite (w : Int) (seg : Segment) (ea : Addr) (val : BitVec w.toNat) (lock : Bool) :
    Prefix.SM Unit :=
  Logical_Mem_Write (size := w) seg ea val .Normal_Alignment lock false .Memory_Type_Unknown false

def rmwEnd (w : Int) (seg : Segment) (ea : Addr) (src : BitVec w.toNat) (dec lock : Bool) :
    Prefix.SM Unit := do
  let val ← if dec then X86.Instructions.Operations.DEC w src
    else X86.Instructions.Operations.INC w src
  rmwWrite w seg ea val lock

theorem rmwEnd_run (t : BusCpu) (seg : Segment) (ea : Addr) (src : BitVec w)
    (width : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (dec lock : Bool) :
    (rmwEnd w seg ea src dec lock).run t =
      let out := adjust dec t.RFLAGS src
      (rmwWrite w seg ea out.1 lock).run (setFlags t out.2) := by
  cases dec
  · exact specM_bind_run _ (fun val => rmwWrite w seg ea val lock) (inc_operation t w width src)
  · exact specM_bind_run _ (fun val => rmwWrite w seg ea val lock) (dec_operation t w width src)

theorem writeReplay (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (hs : SegmentOK seg ea a) (width : Width w) (val : BitVec w) (f : StatusFlags)
    (lock : Bool) (endIP : Addr) (canon : Canonical endIP)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((rmwWrite w seg ea val lock).run (updated z k endIP f))) : PathReplay i s := by
  have acc : AccessState inst i (updated s k endIP f) :=
    (show AccessState inst i s from ⟨d.hardware,d.memory.holes,d.memory.slots i⟩).transfer
      (updatedFixed _ _ _ _) rfl
  apply FullReplay.path
  rcases UserAccess.write acc.hardware acc.holes acc.backed hs width val
    .Normal_Alignment lock false .Memory_Type_Unknown false with
    ⟨e,err,fail⟩ | ⟨ops,conf,ok⟩
  · refine op.memoryFault d (Regs.linear s endIP (f.store s.RFLAGS)) (.status _ f)
      ((Before.loaded s k endIP).fault 464) (fun _ h => by cases h) err ?_
    intro z v
    have eq := fail _ (updatedVariant v k endIP f)
    rw [updatedFail v] at eq
    exact (run z v).trans (congrArg some eq)
  · refine op.memory d (Regs.linear s endIP (f.store s.RFLAGS)) (.status _ f)
      (writeEffect s k ops) conf (.straight rfl canon) ?_
    intro z v
    have eq := ok _ (updatedVariant v k endIP f)
    rw [updatedStore v] at eq
    exact (run z v).trans (congrArg some eq)

end Kernel.Proofs.Direct.UserInstr.Branch
