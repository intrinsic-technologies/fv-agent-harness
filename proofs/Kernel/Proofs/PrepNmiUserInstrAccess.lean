import Kernel.Proofs.PrepNmiUserInstrDirect
import Kernel.Proofs.UserInstrAddress

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j k : Nat} {keep : Bool} {mr : BitVec 8}

theorem effective (legacy : Prefix.Legacy s c) (rip : Bool) (off next : Addr) :
    ∃ a, Handle_RIP_Relative_Address c.address_size rip off next = .ok a := by
  rcases legacy.address with size | size
  · rw [size]; exact ⟨_,handleRIPRelativeAddress32_run rip off next⟩
  · rw [size]; exact ⟨_,handleRIPRelativeAddress64_run rip off next⟩

theorem following (low : ip.toNat < 2^46) {endIP : Addr}
    (advance : ∃ l : Nat, l ≤ 5 ∧ endIP = BitVec.add ip 2#64 + BitVec.ofNat 64 l) :
    Canonical endIP := by
  obtain ⟨l,le,rfl⟩ := advance
  change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 l)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Canonical.next low (by omega)

abbrev MemBody := Segment → Addr → Addr → Prefix.SM Unit

variable [inst : Bindings]

def addressed (c : Instruction_Context) (ptr : Addr) (mr : BitVec 8)
    (body : MemBody) : Prefix.SM Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c
    (mr.extractLsb' 6 2) (mr.extractLsb' 0 3) 1 ptr
  let ea ← Handle_RIP_Relative_Address c.address_size rip off next
  if c.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  body seg ea next

theorem addressReplay (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (modNe : mr.extractLsb' 6 2 ≠ 3) (body : MemBody)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((addressed c (BitVec.add ip 2#64) mr body).run (afterFetches z k)))
    (cont : ∀ (l : Nat) (seg : Segment) (ea endIP : Addr),
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) → Canonical endIP →
      (∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
        some ((body seg ea endIP).run (afterFetches z l))) → PathReplay i s) :
    PathReplay i s := by
  obtain ⟨r,l,fault,ok,addressRun⟩ := d.address op.legacy k (BitVec.add ip 2#64) _
    (mr.extractLsb' 0 3) 1 modNe
  cases r with
  | error e =>
    refine fetchFault (k := l) op d (fault e rfl) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    unfold addressed
    exact specM_bind_run_error _ _ (addressRun z v)
  | ok addr =>
    obtain ⟨off,seg,endIP,rip,rsp⟩ := addr
    obtain ⟨which,adv⟩ := ok _ _ _ _ _ rfl
    obtain ⟨ea,add⟩ := effective op.legacy rip off endIP
    cases lock : c.lock_prefix_present with
    | true =>
      refine locked (k := l) op d ?_
      intro z v
      refine (run z v).trans (congrArg some ?_)
      unfold addressed
      refine (specM_bind_run _ _ (addressRun z v)).trans ?_
      spec_bind_with (liftM_run_of_ok add (afterFetches z l))
      rw [lock]
      rfl
    | false =>
      refine cont l seg ea endIP which (following (op.low d) adv) ?_
      intro z v
      refine (run z v).trans (congrArg some ?_)
      unfold addressed
      refine (specM_bind_run _ _ (addressRun z v)).trans ?_
      spec_bind_with (liftM_run_of_ok add (afterFetches z l))
      rw [lock]
      rfl

omit inst in
theorem loadFailure (v : Prefix.Variant i s z) (k : Nat) :
    afterFetches (afterFetches z k) 1 =
      (Regs.linear s s.Next_IP s.RFLAGS).apply
        ((Before.fetched s k s.Next_IP).fault 464 |>.apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

def operandBody (size : Int) (run : BitVec size.toNat → Prefix.SM Unit) : MemBody :=
    fun seg ea endIP => do
  let x ← Logical_Mem_Read seg ea size .Memory_Read .Normal_Alignment false
  modify ({ · with Next_IP := endIP })
  run x

def readAt (size : Nat) (body : (BitVec size) → MemBody) : MemBody := fun seg ea endIP => do
  let x ← Logical_Mem_Read seg ea size .Memory_Read .Normal_Alignment false
  body x seg ea endIP

theorem readReplay (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (modNe : mr.extractLsb' 6 2 ≠ 3)
    {size : Nat} (width : Width size) (body : BitVec size → MemBody)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((addressed c (BitVec.add ip 2#64) mr (readAt size body)).run (afterFetches z k)))
    (cont : ∀ (l : Nat) (x : BitVec size) (seg : Segment) (ea endIP : Addr),
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) → Canonical endIP →
      (∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
        some ((body x seg ea endIP).run (dataAccess (afterFetches z l) "load"))) →
      PathReplay i s) : PathReplay i s := by
  refine addressReplay op d modNe (readAt size body) run ?_
  intro l seg ea endIP which canon got
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which ea
  have acc := (show AccessState inst i s from
    ⟨d.hardware,d.memory.holes,d.memory.slots i⟩).after l
  rcases UserAccess.read acc.hardware acc.holes acc.backed hs width .Normal_Alignment
      .Memory_Read (.inl rfl) false (by simp) (by simp) with
    ⟨e,err,fail⟩ | ⟨x,load⟩
  · apply FullReplay.path
    refine op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _)
      ((Before.fetched s l s.Next_IP).fault 464) (fun _ h => by cases h) err ?_
    intro z v
    refine (got z v).trans (congrArg some ?_)
    unfold readAt
    exact (specM_bind_run_error _ _ (fail _ (variantAfter v l))).trans
      (congrArg (Prod.mk _) (loadFailure v l))
  · refine cont l x seg ea endIP which canon ?_
    intro z v
    refine (got z v).trans (congrArg some ?_)
    unfold readAt
    exact specM_bind_run _ _ (load _ (variantAfter v l))

end Kernel.Proofs.Direct.UserInstr.Branch
