import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrAluDestCore
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.Decode.Legacy0Opcode00
import X86Proofs.Step.Decode.Legacy0Opcode01
import X86Proofs.Step.Decode.Legacy0Opcode08
import X86Proofs.Step.Decode.Legacy0Opcode09
import X86Proofs.Step.Decode.Legacy0Opcode10
import X86Proofs.Step.Decode.Legacy0Opcode11
import X86Proofs.Step.Decode.Legacy0Opcode18
import X86Proofs.Step.Decode.Legacy0Opcode19
import X86Proofs.Step.Decode.Legacy0Opcode20
import X86Proofs.Step.Decode.Legacy0Opcode21
import X86Proofs.Step.Decode.Legacy0Opcode28
import X86Proofs.Step.Decode.Legacy0Opcode29
import X86Proofs.Step.Decode.Legacy0Opcode30
import X86Proofs.Step.Decode.Legacy0Opcode31

namespace Kernel.Proofs.Direct.UserInstr.AluDest
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess BitForm
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {opc : BitVec 8}
  {op : Opcode i s false c ip opc n j keep}

theorem Acc.reg00 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.ADD_GPR8_GPR8_00 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.ADD_GPR8_GPR8_00
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesAdd (.inl rfl) x y) (by intro _; exact .byte _ _ _)

theorem Acc.mem00 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADD_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.ADD_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (computesAdd (.inl rfl) x y) hs (.inl rfl) false

theorem Acc.lock00 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADD_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.ADD_LOCK_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (computesAdd (.inl rfl) x y) hs (.inl rfl) true

def form00 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.ADD_GPR8_GPR8_00 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.ADD_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.ADD_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode00 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_00 ip c).run s = (form00 ip c b).run t := by
  unfold form00
  split
  · rename_i md
    exact decodeLegacy0Opcode00_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode00_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode00_run_of_memory_lock s t ip c b md lock m f read

theorem case00 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form00 ip c b)) : PathReplay i s := by
  unfold form00 at form
  split at form
  · exact Acc.reg00 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem00 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock00 d extra _ _ _ hm form

theorem op00 (op : Opcode i s false c ip 0x00 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_00 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode00 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_00 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_00
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form00 ip c) (decode00 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case00 (op := op) d extra b form

theorem Acc.reg01 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.ADD_GPRv_GPRv_01 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.ADD_GPRv_GPRv_01
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.gpr d _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesAdd size x y) (by intro _; exact .wide _ size _)

theorem Acc.mem01 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADD_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.ADD_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (computesAdd size x y) hs size false

theorem Acc.lock01 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADD_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.ADD_LOCK_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (computesAdd size x y) hs size true

def form01 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.ADD_GPRv_GPRv_01 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.ADD_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.ADD_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode01 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_01 ip c).run s = (form01 ip c b).run t := by
  unfold form01
  split
  · rename_i md
    exact decodeLegacy0Opcode01_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode01_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode01_run_of_memory_lock s t ip c b md lock m f read

theorem case01 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form01 ip c b)) : PathReplay i s := by
  unfold form01 at form
  split at form
  · exact Acc.reg01 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem01 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock01 d extra _ _ _ hm form

theorem op01 (op : Opcode i s false c ip 0x01 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_01 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode01 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_01 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_01
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form01 ip c) (decode01 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case01 (op := op) d extra b form

theorem Acc.reg08 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.OR_GPR8_GPR8_08 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.OR_GPR8_GPR8_08
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesOr (.inl rfl) x y) (by intro _; exact .byte _ _ _)

theorem Acc.mem08 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.OR_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.OR_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (computesOr (.inl rfl) x y) hs (.inl rfl) false

theorem Acc.lock08 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.OR_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.OR_LOCK_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (computesOr (.inl rfl) x y) hs (.inl rfl) true

def form08 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.OR_GPR8_GPR8_08 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.OR_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.OR_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode08 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_08 ip c).run s = (form08 ip c b).run t := by
  unfold form08
  split
  · rename_i md
    exact decodeLegacy0Opcode08_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode08_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode08_run_of_memory_lock s t ip c b md lock m f read

theorem case08 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form08 ip c b)) : PathReplay i s := by
  unfold form08 at form
  split at form
  · exact Acc.reg08 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem08 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock08 d extra _ _ _ hm form

theorem op08 (op : Opcode i s false c ip 0x08 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_08 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode08 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_08 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_08
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form08 ip c) (decode08 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case08 (op := op) d extra b form

theorem Acc.reg09 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.OR_GPRv_GPRv_09 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.OR_GPRv_GPRv_09
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.gpr d _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesOr size x y) (by intro _; exact .wide _ size _)

theorem Acc.mem09 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.OR_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.OR_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (computesOr size x y) hs size false

theorem Acc.lock09 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.OR_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.OR_LOCK_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (computesOr size x y) hs size true

def form09 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.OR_GPRv_GPRv_09 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.OR_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.OR_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode09 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_09 ip c).run s = (form09 ip c b).run t := by
  unfold form09
  split
  · rename_i md
    exact decodeLegacy0Opcode09_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode09_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode09_run_of_memory_lock s t ip c b md lock m f read

theorem case09 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form09 ip c b)) : PathReplay i s := by
  unfold form09 at form
  split at form
  · exact Acc.reg09 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem09 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock09 d extra _ _ _ hm form

theorem op09 (op : Opcode i s false c ip 0x09 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_09 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode09 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_09 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_09
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form09 ip c) (decode09 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case09 (op := op) d extra b form

theorem Acc.reg10 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.ADC_GPR8_GPR8_10 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.ADC_GPR8_GPR8_10
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesAdc (.inl rfl) x y) (by intro _; exact .byte _ _ _)

theorem Acc.mem10 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADC_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.ADC_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (computesAdc (.inl rfl) x y) hs (.inl rfl) false

theorem Acc.lock10 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADC_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.ADC_LOCK_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (computesAdc (.inl rfl) x y) hs (.inl rfl) true

def form10 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.ADC_GPR8_GPR8_10 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.ADC_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.ADC_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode10 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_10 ip c).run s = (form10 ip c b).run t := by
  unfold form10
  split
  · rename_i md
    exact decodeLegacy0Opcode10_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode10_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode10_run_of_memory_lock s t ip c b md lock m f read

theorem case10 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form10 ip c b)) : PathReplay i s := by
  unfold form10 at form
  split at form
  · exact Acc.reg10 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem10 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock10 d extra _ _ _ hm form

theorem op10 (op : Opcode i s false c ip 0x10 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_10 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode10 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_10 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_10
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form10 ip c) (decode10 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case10 (op := op) d extra b form

theorem Acc.reg11 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.ADC_GPRv_GPRv_11 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.ADC_GPRv_GPRv_11
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.gpr d _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesAdc size x y) (by intro _; exact .wide _ size _)

theorem Acc.mem11 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADC_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.ADC_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (computesAdc size x y) hs size false

theorem Acc.lock11 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.ADC_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.ADC_LOCK_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (computesAdc size x y) hs size true

def form11 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.ADC_GPRv_GPRv_11 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.ADC_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.ADC_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode11 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_11 ip c).run s = (form11 ip c b).run t := by
  unfold form11
  split
  · rename_i md
    exact decodeLegacy0Opcode11_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode11_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode11_run_of_memory_lock s t ip c b md lock m f read

theorem case11 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form11 ip c b)) : PathReplay i s := by
  unfold form11 at form
  split at form
  · exact Acc.reg11 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem11 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock11 d extra _ _ _ hm form

theorem op11 (op : Opcode i s false c ip 0x11 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_11 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode11 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_11 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_11
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form11 ip c) (decode11 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case11 (op := op) d extra b form

theorem Acc.reg18 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.SBB_GPR8_GPR8_18 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.SBB_GPR8_GPR8_18
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesSbb (.inl rfl) x y) (by intro _; exact .byte _ _ _)

theorem Acc.mem18 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SBB_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.SBB_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (computesSbb (.inl rfl) x y) hs (.inl rfl) false

theorem Acc.lock18 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SBB_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.SBB_LOCK_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (computesSbb (.inl rfl) x y) hs (.inl rfl) true

def form18 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.SBB_GPR8_GPR8_18 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.SBB_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.SBB_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode18 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_18 ip c).run s = (form18 ip c b).run t := by
  unfold form18
  split
  · rename_i md
    exact decodeLegacy0Opcode18_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode18_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode18_run_of_memory_lock s t ip c b md lock m f read

theorem case18 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form18 ip c b)) : PathReplay i s := by
  unfold form18 at form
  split at form
  · exact Acc.reg18 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem18 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock18 d extra _ _ _ hm form

theorem op18 (op : Opcode i s false c ip 0x18 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_18 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode18 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_18 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_18
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form18 ip c) (decode18 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case18 (op := op) d extra b form

theorem Acc.reg19 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.SBB_GPRv_GPRv_19 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.SBB_GPRv_GPRv_19
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.gpr d _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesSbb size x y) (by intro _; exact .wide _ size _)

theorem Acc.mem19 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SBB_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.SBB_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (computesSbb size x y) hs size false

theorem Acc.lock19 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SBB_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.SBB_LOCK_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (computesSbb size x y) hs size true

def form19 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.SBB_GPRv_GPRv_19 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.SBB_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.SBB_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode19 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_19 ip c).run s = (form19 ip c b).run t := by
  unfold form19
  split
  · rename_i md
    exact decodeLegacy0Opcode19_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode19_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode19_run_of_memory_lock s t ip c b md lock m f read

theorem case19 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form19 ip c b)) : PathReplay i s := by
  unfold form19 at form
  split at form
  · exact Acc.reg19 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem19 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock19 d extra _ _ _ hm form

theorem op19 (op : Opcode i s false c ip 0x19 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_19 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode19 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_19 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_19
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form19 ip c) (decode19 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case19 (op := op) d extra b form

theorem Acc.reg20 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.AND_GPR8_GPR8_20 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.AND_GPR8_GPR8_20
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesAnd (.inl rfl) x y) (by intro _; exact .byte _ _ _)

theorem Acc.mem20 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.AND_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.AND_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (computesAnd (.inl rfl) x y) hs (.inl rfl) false

theorem Acc.lock20 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.AND_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.AND_LOCK_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (computesAnd (.inl rfl) x y) hs (.inl rfl) true

def form20 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.AND_GPR8_GPR8_20 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.AND_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.AND_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode20 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_20 ip c).run s = (form20 ip c b).run t := by
  unfold form20
  split
  · rename_i md
    exact decodeLegacy0Opcode20_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode20_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode20_run_of_memory_lock s t ip c b md lock m f read

theorem case20 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form20 ip c b)) : PathReplay i s := by
  unfold form20 at form
  split at form
  · exact Acc.reg20 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem20 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock20 d extra _ _ _ hm form

theorem op20 (op : Opcode i s false c ip 0x20 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_20 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode20 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_20 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_20
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form20 ip c) (decode20 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case20 (op := op) d extra b form

theorem Acc.reg21 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.AND_GPRv_GPRv_21 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.AND_GPRv_GPRv_21
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.gpr d _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesAnd size x y) (by intro _; exact .wide _ size _)

theorem Acc.mem21 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.AND_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.AND_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (computesAnd size x y) hs size false

theorem Acc.lock21 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.AND_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.AND_LOCK_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (computesAnd size x y) hs size true

def form21 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.AND_GPRv_GPRv_21 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.AND_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.AND_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode21 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_21 ip c).run s = (form21 ip c b).run t := by
  unfold form21
  split
  · rename_i md
    exact decodeLegacy0Opcode21_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode21_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode21_run_of_memory_lock s t ip c b md lock m f read

theorem case21 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form21 ip c b)) : PathReplay i s := by
  unfold form21 at form
  split at form
  · exact Acc.reg21 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem21 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock21 d extra _ _ _ hm form

theorem op21 (op : Opcode i s false c ip 0x21 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_21 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode21 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_21 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_21
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form21 ip c) (decode21 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case21 (op := op) d extra b form

theorem Acc.reg28 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.SUB_GPR8_GPR8_28 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.SUB_GPR8_GPR8_28
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesSub (.inl rfl) x y) (by intro _; exact .byte _ _ _)

theorem Acc.mem28 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SUB_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.SUB_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (computesSub (.inl rfl) x y) hs (.inl rfl) false

theorem Acc.lock28 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SUB_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.SUB_LOCK_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (computesSub (.inl rfl) x y) hs (.inl rfl) true

def form28 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.SUB_GPR8_GPR8_28 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.SUB_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.SUB_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode28 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_28 ip c).run s = (form28 ip c b).run t := by
  unfold form28
  split
  · rename_i md
    exact decodeLegacy0Opcode28_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode28_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode28_run_of_memory_lock s t ip c b md lock m f read

theorem case28 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form28 ip c b)) : PathReplay i s := by
  unfold form28 at form
  split at form
  · exact Acc.reg28 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem28 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock28 d extra _ _ _ hm form

theorem op28 (op : Opcode i s false c ip 0x28 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_28 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode28 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_28 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_28
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form28 ip c) (decode28 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case28 (op := op) d extra b form

theorem Acc.reg29 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.SUB_GPRv_GPRv_29 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.SUB_GPRv_GPRv_29
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.gpr d _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesSub size x y) (by intro _; exact .wide _ size _)

theorem Acc.mem29 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SUB_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.SUB_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (computesSub size x y) hs size false

theorem Acc.lock29 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.SUB_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.SUB_LOCK_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (computesSub size x y) hs size true

def form29 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.SUB_GPRv_GPRv_29 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.SUB_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.SUB_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode29 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_29 ip c).run s = (form29 ip c b).run t := by
  unfold form29
  split
  · rename_i md
    exact decodeLegacy0Opcode29_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode29_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode29_run_of_memory_lock s t ip c b md lock m f read

theorem case29 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form29 ip c b)) : PathReplay i s := by
  unfold form29 at form
  split at form
  · exact Acc.reg29 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem29 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock29 d extra _ _ _ hm form

theorem op29 (op : Opcode i s false c ip 0x29 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_29 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode29 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_29 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_29
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form29 ip c) (decode29 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case29 (op := op) d extra b form

theorem Acc.reg30 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.XOR_GPR8_GPR8_30 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Instructions.XOR_GPR8_GPR8_30
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesXor (.inl rfl) x y) (by intro _; exact .byte _ _ _)

theorem Acc.mem30 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.XOR_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.XOR_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d m next can (computesXor (.inl rfl) x y) hs (.inl rfl) false

theorem Acc.lock30 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.XOR_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c mod reg rm) := by
  unfold Instructions.XOR_LOCK_MEMb_GPR8
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.reg8 d _ _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d m next can (computesXor (.inl rfl) x y) hs (.inl rfl) true

def form30 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.XOR_GPR8_GPR8_30 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.XOR_LOCK_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.XOR_MEMb_GPR8 (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode30 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_30 ip c).run s = (form30 ip c b).run t := by
  unfold form30
  split
  · rename_i md
    exact decodeLegacy0Opcode30_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode30_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode30_run_of_memory_lock s t ip c b md lock m f read

theorem case30 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form30 ip c b)) : PathReplay i s := by
  unfold form30 at form
  split at form
  · exact Acc.reg30 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem30 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock30 d extra _ _ _ hm form

theorem op30 (op : Opcode i s false c ip 0x30 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_30 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode30 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_30 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_30
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form30 ip c) (decode30 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case30 (op := op) d extra b form

theorem Acc.reg31 (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Acc op k (Instructions.XOR_GPRv_GPRv_31 (BitVec.add ip 2#64) c reg rm) := by
  have can := Canonical.next (op.low d) (k := 2) (by decide)
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.XOR_GPRv_GPRv_31
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.gpr d _ _ ?_
  intro y m
  refine Acc.guard d _ _ ?_
  exact regFinish d m _ can (computesXor size x y) (by intro _; exact .wide _ size _)

theorem Acc.mem31 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.XOR_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.XOR_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d m next can (computesXor size x y) hs size false

theorem Acc.lock31 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.XOR_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c mod reg rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.XOR_LOCK_MEMv_GPRv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  refine Acc.gpr d _ _ ?_
  intro y m
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d m next can (computesXor size x y) hs size true

def form31 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.XOR_GPRv_GPRv_31 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else cond c.lock_prefix_present
    (Instructions.XOR_LOCK_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))
    (Instructions.XOR_MEMv_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3))

theorem decode31 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_31 ip c).run s = (form31 ip c b).run t := by
  unfold form31
  split
  · rename_i md
    exact decodeLegacy0Opcode31_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy0Opcode31_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy0Opcode31_run_of_memory_lock s t ip c b md lock m f read

theorem case31 (d : DecoderState inst i s) (extra : OperandState s) (b : BitVec 8)
    (form : op.RunsForm k (form31 ip c b)) : PathReplay i s := by
  unfold form31 at form
  split at form
  · exact Acc.reg31 d _ _ form
  · rename_i hm
    cases lock : c.lock_prefix_present
    · rw [lock] at form
      exact Acc.mem31 d extra _ _ _ hm form
    · rw [lock] at form
      exact Acc.lock31 d extra _ _ _ hm form

theorem op31 (op : Opcode i s false c ip 0x31 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_31 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode31 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_0_Opcode_31 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_0_Opcode_31
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (form31 ip c) (decode31 ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact case31 (op := op) d extra b form

end Kernel.Proofs.Direct.UserInstr.AluDest

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.aluDestination [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x00,0x01,0x08,0x09,0x10,0x11,0x18,0x19,0x20,0x21,0x28,0x29,0x30,0x31]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact AluDest.op00 op d extra
  · exact AluDest.op01 op d extra
  · exact AluDest.op08 op d extra
  · exact AluDest.op09 op d extra
  · exact AluDest.op10 op d extra
  · exact AluDest.op11 op d extra
  · exact AluDest.op18 op d extra
  · exact AluDest.op19 op d extra
  · exact AluDest.op20 op d extra
  · exact AluDest.op21 op d extra
  · exact AluDest.op28 op d extra
  · exact AluDest.op29 op d extra
  · exact AluDest.op30 op d extra
  · exact AluDest.op31 op d extra

end Kernel.Proofs.Direct.UserInstr
