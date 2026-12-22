import Kernel.Proofs.PrepNmiUserInstrPush
import Kernel.Proofs.UserInstrMemory

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure Before where
  endIP : Addr
  oracle : Runtime.Oracle
  events : List String

namespace Before

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {x : BitVec 8} {n j : Nat} {keep : Bool}

def start (b : Before) (s : BusCpu) : BusCpu :=
  withNextIP ((⟨b.oracle,b.events,[]⟩ : MemEffect).apply s) b.endIP

def fault (b : Before) (bits : Nat) : MemEffect :=
  ⟨oracleSkip b.oracle bits,b.events,[]⟩

def pushed (b : Before) (ops : Stores) : MemEffect :=
  ⟨oracleSkip b.oracle 336,"store" :: b.events,ops⟩

def popped (b : Before) : MemEffect :=
  ⟨oracleSkip b.oracle 464,"load" :: b.events,[]⟩

def success (b : Before) (s : BusCpu) (dest sp : Addr) : Regs :=
  ⟨s.RFLAGS,b.endIP,dest,true,((Operand.reg 4 : Operand 64).write s sp).GPR⟩

def stay (b : Before) (s : BusCpu) := Regs.linear s b.endIP s.RFLAGS

def fetched (s : BusCpu) (k : Nat) (endIP : Addr) : Before :=
  ⟨endIP,(afterFetches s k).oracle,[]⟩

def loaded (s : BusCpu) (k : Nat) (endIP : Addr) : Before :=
  ⟨endIP,(dataAccess (afterFetches s k) "load").oracle,["load"]⟩

theorem fetch_start (v : Prefix.Variant i s z) (k : Nat) (endIP : Addr) :
    withNextIP (afterFetches z k) endIP = (fetched s k endIP).start z := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem load_start (v : Prefix.Variant i s z) (k : Nat) (endIP : Addr) :
    withNextIP (dataAccess (afterFetches z k) "load") endIP = (loaded s k endIP).start z := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem variant (b : Before) (v : Prefix.Variant i s z) :
    Prefix.Variant i (b.start s) (b.start z) := by
  refine variantMap v b.start rfl ?_
  intro st m es
  unfold start withNextIP MemEffect.apply perturb swap
  simp only [List.append_assoc,UserAccess.storeBytes,List.foldl_nil]

theorem missed (b : Before) (v : Prefix.Variant i s z) (bits : Nat) :
    skipBits (b.start z) bits = (b.stay s).apply ((b.fault bits).apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem readFault (b : Before) (v : Prefix.Variant i s z) :
    dataAccess (b.start z) "load" = (b.stay s).apply (b.popped.apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem packMove (b : Before) (s t : BusCpu) (dest sp : Addr) :
    moved ((b.stay s).apply t) dest sp = (b.success s dest sp).apply t := by
  simp only [moved,success,Operand.write_reg64]
  rfl

theorem stackCpu (b : Before) (v : Prefix.Variant i s z) (ops : Stores) :
    afterPush (b.start z) ops = (b.stay s).apply ((b.pushed ops).apply z) := by
  have base : (b.start z).external = z.external := rfl
  unfold afterPush
  rw [base]
  obtain ⟨_,_,_,_,rfl⟩ := v
  simp only [stackAccess,start,withNextIP,Regs.apply,stay,Regs.linear,MemEffect.apply,pushed,
    List.map_cons,List.cons_append]
  rfl

theorem called (b : Before) (v : Prefix.Variant i s z) (ops : Stores) (dest sp : Addr) :
    moved (afterPush (b.start z) ops) dest sp =
      (b.success s dest sp).apply ((b.pushed ops).apply z) := by
  rw [b.stackCpu v,b.packMove]

theorem returned (b : Before) (v : Prefix.Variant i s z) (dest sp : Addr) :
    moved (dataAccess (b.start z) "load") dest sp =
      (b.success s dest sp).apply (b.popped.apply z) := by
  rw [b.readFault v,b.packMove]

variable [inst : Bindings]

theorem access (b : Before) (d : DecoderState inst i s) : AccessState inst i (b.start s) :=
  (show AccessState inst i s from ⟨d.hardware,d.memory.holes,d.memory.slots i⟩).transfer rfl rfl

def aim (b : Before) (src : Addr) (rel : Bool) : Addr :=
  if rel then BitVec.add b.endIP src else src

def call (c : Instruction_Context) (src : Addr) (rel : Bool) : Prefix.SM Unit :=
  if rel then X86.Instructions.Operations.CALL_NEAR 64 c src true false false
  else X86.Instructions.Operations.CALL_NEAR 64 c src false true c.no_track_prefix

theorem call_run (b : Before) (d : DecoderState inst i s) (v : Prefix.Variant i s z)
    {r : Result Unit} {u : BusCpu} (src : Addr) (rel : Bool) (c : Instruction_Context)
    (h : Called (b.start z) (b.aim src rel) r u) :
    (call c src rel).run (b.start z) = (r,u) := by
  have hw := variantHardware (b.access d).hardware (b.variant v)
  cases rel
  · exact h.indirect hw.machine hw.cpl c c.no_track_prefix
  · exact Called.relative (off := src) h hw.machine hw.cpl
      (in64BitMode_of_flatCode64 hw.flat hw.machine.lma) c

theorem replayCall (b : Before) (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (src : Addr) (rel : Bool)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((call c src rel).run (b.start z))) : PathReplay i s := by
  apply FullReplay.path
  rcases callVariants (b.access d) d.ready.fields.stack extra.cs (b.aim src rel) with
    ⟨e,bits,err,issued⟩ | ⟨canon,ops,conf,issued⟩
  · refine op.memoryFault d (b.stay s) (.refl _) (b.fault bits) (fun _ h => by cases h) err ?_
    intro z v
    have done := b.call_run d v src rel c (issued _ (b.variant v))
    rw [b.missed v] at done
    exact (run z v).trans (congrArg some done)
  · refine op.memory d (b.success s (b.aim src rel) (stackPtr (b.start s) - 8))
      (.refl _) (b.pushed ops) conf (.taken rfl canon) ?_
    intro z v
    have done := b.call_run d v src rel c (issued _ (b.variant v))
    rw [b.called v] at done
    exact (run z v).trans (congrArg some done)

theorem replayRet (b : Before) (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (imm : BitVec 16)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.Operations.RET_NEAR 64 64 imm).run (b.start z))) :
    PathReplay i s := by
  have code : s.SS.is_code.isSome := by rw [extra.stackCode]; rfl
  have data : s.SS.is_64bit_mode_data_segment.isSome := by rw [extra.flatStack]; rfl
  have hw (z) (v : Prefix.Variant i s z) := variantHardware (b.access d).hardware (b.variant v)
  apply FullReplay.path
  rcases retVariants (b.access d) d.ready.fields.stack code data imm with
    ⟨e,err,issued⟩ | issued | ⟨dest,canon,issued⟩
  · refine op.memoryFault d (b.stay s) (.refl _) (b.fault 464) (fun _ h => by cases h) err ?_
    intro z v
    have done := (issued _ (b.variant v)).run (hw z v).machine (hw z v).cpl
    have same : afterFetches (b.start z) 1 = (b.stay s).apply ((b.fault 464).apply z) :=
      b.missed v 464
    rw [same] at done
    exact (run z v).trans (congrArg some done)
  · refine op.memoryFault d (b.stay s) (.refl _) b.popped (fun _ h => by cases h) gpFault ?_
    intro z v
    have done := (issued _ (b.variant v)).run (hw z v).machine (hw z v).cpl
    rw [b.readFault v] at done
    exact (run z v).trans (congrArg some done)
  · refine op.memory d (b.success s dest (stackPtr (b.start s) + 8 + imm.setWidth 64))
      (.refl _) b.popped (fun _ h => by cases h) (.taken rfl canon) ?_
    intro z v
    have done := (issued _ (b.variant v)).run (hw z v).machine (hw z v).cpl
    rw [b.returned v] at done
    exact (run z v).trans (congrArg some done)

end Before
end Kernel.Proofs.Direct.UserInstr.Branch
