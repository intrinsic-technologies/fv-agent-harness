import Kernel.Proofs.PrepNmiUserInstrRmw

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {n j k w : Nat} {keep : Bool} {x mr : BitVec 8} {seg : Segment} {ea a : Addr}

def adjustBody (w : Int) (dec lock : Bool) : MemBody := fun seg ea endIP => do
  let src ← Logical_Mem_Read seg ea w .Memory_Read_Modify_Write .Normal_Alignment lock
  modify ({ · with Next_IP := endIP })
  rmwEnd w seg ea src dec lock

def adjustMem (c : Instruction_Context) (ptr : Addr) (mr : BitVec 8) (w : Int)
    (dec lock : Bool) : Prefix.SM Unit := do
  let (off,seg,endIP,rip,_) ← Effective_Address c.address_size c
    (mr.extractLsb' 6 2) (mr.extractLsb' 0 3) 1 ptr
  let ea ← Handle_RIP_Relative_Address c.address_size rip off endIP
  adjustBody w dec lock seg ea endIP

omit inst in
theorem originalFlags (v : Prefix.Variant i s z) : z.RFLAGS = s.RFLAGS := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem adjustBody_run (v : Prefix.Variant i s z)
    (width : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (src : BitVec w)
    (dec lock : Bool) (endIP : Addr)
    (load : (Logical_Mem_Read seg ea w .Memory_Read_Modify_Write .Normal_Alignment lock).run
      (afterFetches z k) = (.ok src,dataAccess (afterFetches z k) "load")) :
    (adjustBody w dec lock seg ea endIP).run (afterFetches z k) =
      let out := adjust dec s.RFLAGS src
      (rmwWrite w seg ea out.1 lock).run (updated z k endIP out.2) := by
  let t := dataAccess (afterFetches z k) "load"
  have h : (withNextIP t endIP).RFLAGS = s.RFLAGS := originalFlags (z := z) v
  unfold adjustBody
  refine (specM_bind_run _ _ load).trans ?_
  refine (nextStep t endIP (rmwEnd w seg ea src dec lock)).trans ?_
  have step := rmwEnd_run (withNextIP t endIP) seg ea src width dec lock
  rw [h] at step
  exact step

theorem adjustOperand (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (hs : SegmentOK seg ea a)
    (dec lock : Bool) (width : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (endIP : Addr) (canon : Canonical endIP)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((adjustBody w dec lock seg ea endIP).run (afterFetches z k))) :
    PathReplay i s := by
  have valid : Width w := by unfold Width; omega
  have acc := (show AccessState inst i s from
    ⟨d.hardware,d.memory.holes,d.memory.slots i⟩).after k
  rcases UserAccess.read acc.hardware acc.holes acc.backed hs valid .Normal_Alignment
      .Memory_Read_Modify_Write (.inr rfl) lock (fun _ => rfl) (fun _ => extra.off) with
    ⟨e,err,fail⟩ | ⟨src,load⟩
  · apply FullReplay.path
    refine op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _)
      ((Before.fetched s k s.Next_IP).fault 464) (fun _ h => by cases h) err ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    unfold adjustBody
    exact (specM_bind_run_error _ _ (fail _ (variantAfter v k))).trans
      (congrArg (Prod.mk _) (loadFailure v k))
  · let out := adjust dec s.RFLAGS src
    refine writeReplay (k := k) op d hs valid out.1 out.2 lock endIP canon ?_
    intro z v
    exact (run z v).trans (congrArg some
      (adjustBody_run v width src dec lock endIP (load _ (variantAfter v k))))

theorem adjustMemory (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (modNe : mr.extractLsb' 6 2 ≠ 3) (dec : Bool)
    (width : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((adjustMem c (BitVec.add ip 2#64) mr w dec c.lock_prefix_present).run
        (afterFetches z k))) : PathReplay i s := by
  obtain ⟨r,l,fault,ok,addressRun⟩ := d.address op.legacy k (BitVec.add ip 2#64) _
    (mr.extractLsb' 0 3) 1 modNe
  cases r with
  | error e =>
    refine fetchFault (k := l) op d (fault e rfl) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    unfold adjustMem
    exact specM_bind_run_error _ _ (addressRun z v)
  | ok addr =>
    obtain ⟨off,seg,endIP,rip,rsp⟩ := addr
    obtain ⟨which,adv⟩ := ok _ _ _ _ _ rfl
    obtain ⟨ea,add⟩ := effective op.legacy rip off endIP
    obtain ⟨_,hs⟩ := extra.segment d op.legacy which ea
    refine adjustOperand (k := l) op d extra hs dec c.lock_prefix_present width endIP
      (following (op.low d) adv) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    unfold adjustMem
    refine (specM_bind_run _ _ (addressRun z v)).trans ?_
    exact specM_bind_run _ _ (liftM_run_of_ok add (afterFetches z l))

end Kernel.Proofs.Direct.UserInstr.Branch
