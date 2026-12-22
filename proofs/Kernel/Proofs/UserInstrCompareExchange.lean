import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrCompareExchangeCore

namespace Kernel.Proofs.Direct.UserInstr.Exchange
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess BitForm
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}
  {op : Opcode i s true c ip byte n j keep}

theorem Accepts.cmpxchgReg8 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.CMPXCHG_GPR8_GPR8 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.CMPXCHG_GPR8_GPR8
  refine Accepts.reg8 d _ _ _ ?_
  intro x l
  refine Accepts.reg8 d _ _ _ ?_
  intro y m
  refine Accepts.guard d _ _ ?_
  by_cases h : acc s 8 = x
  · exact regFinish d m _ can (cmpxchgEq (.inl rfl) x y false h) (by exact .byte _ _ _)
  · exact regFinish d m _ can (cmpxchgNe (.inl rfl) x y false h) (by exact .done)

theorem Accepts.cmpxchgReg (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.CMPXCHG_GPRv_GPRv (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.CMPXCHG_GPRv_GPRv
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.gpr d _ _ ?_
  intro y m
  refine Accepts.guard d _ _ ?_
  by_cases h : acc s c.operand_size = x
  · exact regFinish d m _ can (cmpxchgEq size x y false h) (by exact .wide _ size _)
  · exact regFinish d m _ can (cmpxchgNe size x y false h) (by exact .done)

theorem Accepts.xaddReg8 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.XADD_GPR8_GPR8 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.XADD_GPR8_GPR8
  refine Accepts.reg8 d _ _ _ ?_
  intro x l
  refine Accepts.reg8 d _ _ _ ?_
  intro y m
  refine Accepts.guard d _ _ ?_
  exact regFinish d m _ can (xaddFlagged (.inl rfl) x y)
    (by exact .seq _ _ (.byte _ _ _) (.byte _ _ _))

theorem Accepts.xaddReg (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.XADD_GPRv_GPRv (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.XADD_GPRv_GPRv
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.gpr d _ _ ?_
  intro y m
  refine Accepts.guard d _ _ ?_
  exact regFinish d m _ can (xaddFlagged size x y)
    (by exact .seq _ _ (.wide _ size _) (.wide _ size _))

theorem Accepts.address (d : DecoderState inst i s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3)
    (cont : Prefix.AddressResult → Prefix.SM Unit)
    (rest : ∀ off seg next rip rsp l,
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) →
      Prefix.Advanced (BitVec.add ip 2#64) next →
      Accepts op l (cont (off,seg,next,rip,rsp))) :
    Accepts op k (Effective_Address c.address_size c mod rm 1 (BitVec.add ip 2#64) >>= cont) := by
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  cases r with
  | error e =>
    intro form
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    exact Accepts.afterRead _ _ run (rest off seg next rip rsp l which adv)

theorem Accepts.cmpxchgMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.CMPXCHG_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.CMPXCHG_MEMb_GPR8
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  by_cases h : acc s 8 = x
  · exact memFinish d m next can (cmpxchgEq (.inl rfl) x y true h) hs (.inl rfl) y false
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)
  · exact memFinish d m next can (cmpxchgNe (.inl rfl) x y true h) hs (.inl rfl) x false
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)

theorem Accepts.cmpxchgLockMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.CMPXCHG_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.CMPXCHG_LOCK_MEMb_GPR8
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  by_cases h : acc s 8 = x
  · exact memFinish d m next can (cmpxchgEq (.inl rfl) x y true h) hs (.inl rfl) y true
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)
  · exact memFinish d m next can (cmpxchgNe (.inl rfl) x y true h) hs (.inl rfl) x true
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)

theorem Accepts.cmpxchgMem (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.CMPXCHG_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.CMPXCHG_MEMv_GPRv
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs size false _ ?_
  intro x
  by_cases h : acc s c.operand_size = x
  · exact memFinish d m next can (cmpxchgEq size x y true h) hs size y false
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)
  · exact memFinish d m next can (cmpxchgNe size x y true h) hs size x false
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)

theorem Accepts.cmpxchgLockMem (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.CMPXCHG_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.CMPXCHG_LOCK_MEMv_GPRv
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs size true _ ?_
  intro x
  by_cases h : acc s c.operand_size = x
  · exact memFinish d m next can (cmpxchgEq size x y true h) hs size y true
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)
  · exact memFinish d m next can (cmpxchgNe size x y true h) hs size x true
      (by intro t; exact (specM_bind_pure_unit_run _ t).symm) (by exact .done)

theorem Accepts.xaddMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XADD_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.XADD_MEMb_GPR8
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (xaddFlagged (.inl rfl) x y) hs (.inl rfl) _ false
    (by intro t; rfl) (by exact .byte _ _ _)

theorem Accepts.xaddLockMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XADD_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.XADD_LOCK_MEMb_GPR8
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (xaddFlagged (.inl rfl) x y) hs (.inl rfl) _ true
    (by intro t; rfl) (by exact .byte _ _ _)

theorem Accepts.xaddMem (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XADD_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.XADD_MEMv_GPRv
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (xaddFlagged size x y) hs size _ false
    (by intro t; rfl) (by exact .wide _ size _)

theorem Accepts.xaddLockMem (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XADD_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.XADD_LOCK_MEMv_GPRv
  refine Accepts.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Accepts.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (xaddFlagged size x y) hs size _ true
    (by intro t; rfl) (by exact .wide _ size _)

def formB0 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.CMPXCHG_GPR8_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.CMPXCHG_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.CMPXCHG_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decodeB0 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_B0 ip c).run s = (formB0 ip c b).run t := by
  unfold formB0
  split
  · rename_i md
    exact decodeLegacy1OpcodeB0_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeB0_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy1OpcodeB0_run_of_memory_lock s t ip c b md lock m f read

theorem caseB0 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (formB0 ip c b)) : PathReplay i s := by
  unfold formB0 at form
  split at form
  · exact Accepts.cmpxchgReg8 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Accepts.cmpxchgMem8 d extra _ _ _ hm form
    · rw [lock] at form
      exact Accepts.cmpxchgLockMem8 d extra _ _ _ hm form

theorem opB0 (op : Opcode i s true c ip 0xB0 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_B0 ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeB0 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_B0 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_B0
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (formB0 ip c) (decodeB0 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact caseB0 (op := op) d extra b form

def formB1 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.CMPXCHG_GPRv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.CMPXCHG_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.CMPXCHG_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decodeB1 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_B1 ip c).run s = (formB1 ip c b).run t := by
  unfold formB1
  split
  · rename_i md
    exact decodeLegacy1OpcodeB1_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeB1_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy1OpcodeB1_run_of_memory_lock s t ip c b md lock m f read

theorem caseB1 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (formB1 ip c b)) : PathReplay i s := by
  unfold formB1 at form
  split at form
  · exact Accepts.cmpxchgReg d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Accepts.cmpxchgMem d extra _ _ _ hm form
    · rw [lock] at form
      exact Accepts.cmpxchgLockMem d extra _ _ _ hm form

theorem opB1 (op : Opcode i s true c ip 0xB1 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_B1 ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeB1 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_B1 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_B1
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (formB1 ip c) (decodeB1 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact caseB1 (op := op) d extra b form

def formC0 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.XADD_GPR8_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.XADD_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.XADD_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decodeC0 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_C0 ip c).run s = (formC0 ip c b).run t := by
  unfold formC0
  split
  · rename_i md
    exact decodeLegacy1OpcodeC0_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeC0_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy1OpcodeC0_run_of_memory_lock s t ip c b md lock m f read

theorem caseC0 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (formC0 ip c b)) : PathReplay i s := by
  unfold formC0 at form
  split at form
  · exact Accepts.xaddReg8 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Accepts.xaddMem8 d extra _ _ _ hm form
    · rw [lock] at form
      exact Accepts.xaddLockMem8 d extra _ _ _ hm form

theorem opC0 (op : Opcode i s true c ip 0xC0 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_C0 ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeC0 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_C0 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_C0
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (formC0 ip c) (decodeC0 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact caseC0 (op := op) d extra b form

def formC1 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.XADD_GPRv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.XADD_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.XADD_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decodeC1 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_C1 ip c).run s = (formC1 ip c b).run t := by
  unfold formC1
  split
  · rename_i md
    exact decodeLegacy1OpcodeC1_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeC1_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy1OpcodeC1_run_of_memory_lock s t ip c b md lock m f read

theorem caseC1 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (formC1 ip c b)) : PathReplay i s := by
  unfold formC1 at form
  split at form
  · exact Accepts.xaddReg d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Accepts.xaddMem d extra _ _ _ hm form
    · rw [lock] at form
      exact Accepts.xaddLockMem d extra _ _ _ hm form

theorem opC1 (op : Opcode i s true c ip 0xC1 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_C1 ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeC1 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_C1 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_C1
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (formC1 ip c) (decodeC1 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact caseC1 (op := op) d extra b form

end Kernel.Proofs.Direct.UserInstr.Exchange

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.compareExchange [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xb0,0xb1,0xc0,0xc1]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact Exchange.opB0 op d extra
  · exact Exchange.opB1 op d extra
  · exact Exchange.opC0 op d extra
  · exact Exchange.opC1 op d extra

end Kernel.Proofs.Direct.UserInstr
