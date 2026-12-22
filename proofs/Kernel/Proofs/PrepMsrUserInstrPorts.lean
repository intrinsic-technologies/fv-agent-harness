import Kernel.Proofs.PrepMsrUserInstrPortForms

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

namespace Ports

def immediate : List (BitVec 8) := [0xe4,0xe5,0xe6,0xe7]
def register : List (BitVec 8) := [0xec,0xed,0xee,0xef]

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {n j k : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

theorem dispatchImm (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (io : PortBitmap s.external.ram) (member : x ∈ immediate) (v : Prefix.Variant i s z)
    {r : Result (BitVec 8)} (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) =
      (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (fetched r (afterFetches z k) (BitVec.add ip 1#64) c) := by
  have mode := d.mode.after v j
  have h := guarded d io v k
  have rex := op.legacy.1.1.2.1
  change (Decode_Legacy_0 ip c).run _ = _
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v),
    partialSpecM_liftTotal_bind_run _ _ mode]
  simp only [immediate,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact congrArg some (decodeE4 ip c mode h read)
  · exact congrArg some (decodeE5 ip c mode h read)
  · exact congrArg some (decodeE6 ip c mode h read)
  · exact congrArg some (decodeE7 ip c mode h read)

theorem dispatchDX (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (io : PortBitmap s.external.ram) (member : x ∈ register) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some (result (afterFetches z j) (BitVec.add ip 1#64) c) := by
  have mode := d.mode.after v j
  have h := guarded d io v j
  have rex := op.legacy.1.1.2.1
  change (Decode_Legacy_0 ip c).run _ = _
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v),
    partialSpecM_liftTotal_bind_run _ _ mode]
  simp only [register,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact congrArg some (decodeEC ip c mode h)
  · exact congrArg some (decodeED ip c mode h)
  · exact congrArg some (decodeEE ip c mode h)
  · exact congrArg some (decodeEF ip c mode h)

end Ports

def portPrimary := Ports.immediate ++ Ports.register

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

theorem Opcode.ports (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (_extra : OperandState s) (ports : PortBitmap s.external.ram)
    (member : x ∈ portPrimary) : PathReplay i s := by
  rcases List.mem_append.mp member with imm|dx
  · let a := BitVec.add ip 1#64
    obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) a
    cases r with
    | error e =>
      exact op.fetchError d k (f e rfl) fun z v =>
        Ports.dispatchImm op d ports imm v (read z v)
    | ok b =>
      exact Ports.replay op d k (BitVec.add a 1#64) fun z v =>
        Ports.dispatchImm op d ports imm v (read z v)
  · exact Ports.replay op d j (BitVec.add ip 1#64) fun _ v => Ports.dispatchDX op d ports dx v

end Kernel.Proofs.Direct.UserInstr
