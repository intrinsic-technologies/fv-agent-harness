import Kernel.Proofs.UserRunAluRead
import Kernel.Proofs.UserInstrBswap
import Kernel.Proofs.UserInstrMemory
import Kernel.Proofs.UserInstrModRM

namespace Kernel.Proofs.Direct.UserInstr.AluImm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j w : Nat} {keep : Bool}

private theorem complete (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (next : Canonical a) (out : Result w)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (.ok (),out.commit (afterFetches z k) a)) : PathReplay i s := by
  have confined : UserAccess.Confined i [] := by
    intro _ hit
    contradiction
  cases out with
  | write value bits =>
    let effect : MemEffect := ⟨oracleSkip (afterFetches s k).oracle bits,[],[]⟩
    let regs := {Regs.linear s a (value.2.store s.RFLAGS) with
      regs := (writeOutputs s (.reg 0) value bits a).GPR}
    refine (op.memory d regs (.status _ value.2) effect confined (.straight rfl next) ?_).path
    intro z v
    rw [run z v]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  | flags value bits =>
    let effect : MemEffect := ⟨oracleSkip (afterFetches s k).oracle bits,[],[]⟩
    let regs := Regs.linear s a (value.store s.RFLAGS)
    refine (op.memory d regs (.status _ value) effect confined (.straight rfl next) ?_).path
    intro z v
    rw [run z v]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

private theorem replay (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (kind : Kind) (width len : Nat) (size : len = 8 ∨ len = 16 ∨ len = 32)
    (body : Prefix.SM Unit) (form : op.RunsForm j body)
    (bad : ∀ {z t e}, Blocked c (BitVec.add ip 1#64) len z t e → body.run z = (.error e,t))
    (ok : ∀ {z t} {imm : BitVec len}, c.lock_prefix_present = false →
      (Mem_Fetch (BitVec.add ip 1#64) len).run z = (.ok imm,t) →
      body.run z = (.ok (),(kind.result width imm z t).commit t
        (BitVec.add (BitVec.add ip 1#64) (BitVec.ofNat 64 (len/8))))) : PathReplay i s := by
  let a := BitVec.add ip 1#64
  obtain ⟨r,k,f,read⟩ := d.fetch (n := j) a len (by omega)
  cases r with
  | error err =>
    refine op.fetchError d k (f err rfl) ?_
    intro z v
    rw [form z v,bad (.inl (read z v))]
  | ok imm =>
    cases lock : c.lock_prefix_present
    · have next : Canonical (a + BitVec.ofNat 64 (len/8)) := by
        have h := Canonical.next (op.low d) (k := 1 + len/8) (by omega)
        rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
        exact h
      refine complete op d k _ next (kind.result width imm s (afterFetches s k)) ?_
      intro z v
      rw [form z v,ok lock (read z v)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine op.locked d k ?_
      intro z v
      rw [form z v,bad (.inr ⟨imm,read z v,lock,rfl⟩)]

theorem byte (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (kind : Kind) (form : op.RunsForm j (kind.byteForm (BitVec.add ip 1#64) c)) :
    PathReplay i s := by
  have rx := op.legacy.1.1.2.1
  exact replay op d kind 8 8 (.inl rfl) _ form
    (fun h => kind.byteBlocked rx h) (fun free rd => kind.byteOK rx free rd)

theorem wide (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (kind : Kind) (form : op.RunsForm j (kind.wideForm (BitVec.add ip 1#64) c)) :
    PathReplay i s := by
  have rx := op.legacy.1.1.2.1
  have bad {len : Int} (eq : Std.Integer.Min c.operand_size 32 = len) {z t e}
      (h : Blocked c (BitVec.add ip 1#64) len z t e) :
      (kind.wideForm (BitVec.add ip 1#64) c).run z = (.error e,t) :=
    kind.wideBlocked rx op.legacy.operand (eq.symm ▸ h)
  rcases op.legacy.operand with size | size | size
  · exact replay op d kind 16 16 (.inr (.inl rfl)) _ form
      (fun h => bad (by rw [size]; rfl) h) (fun free rd => kind.wordOK rx size free rd)
  · exact replay op d kind 32 32 (.inr (.inr rfl)) _ form
      (fun h => bad (by rw [size]; rfl) h)
      (fun free rd => kind.wideOK rx (w := 32) (.inr rfl) size free rd)
  · exact replay op d kind 64 32 (.inr (.inr rfl)) _ form
      (fun h => bad (by rw [size]; rfl) h)
      (fun free rd => kind.wideOK rx (w := 64) (.inl rfl) size free rd)

end Kernel.Proofs.Direct.UserInstr.AluImm
