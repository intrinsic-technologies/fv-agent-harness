import Kernel.Proofs.UserInstrVectorMove
import Kernel.Proofs.PrepPciSimdMod
import Kernel.Proofs.PrepCopySimdRegs
import X86Proofs.Step.Escape
import X86Proofs.Instructions.Psll.Operation
import X86Proofs.Instructions.Psrl.Operation
import X86Proofs.Instructions.Psra.Operation
import X86Proofs.Instructions.Pslldq.Operation
import X86Proofs.Instructions.Psrldq.Operation

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "packed_fetch_error" dispatch:ident action:ident : tactic => `(tactic| (
  rw [$dispatch _ _ ip c op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
  apply congrArg some
  unfold $action
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_run_error _ _ read))

theorem packedFetchError (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ [0x71,0x72,0x73]) (v : Prefix.Variant i s z)
    {err : Prefix.Error} (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) =
      (.error err,afterFetches z k)) :
    (decoder true ip c).run (afterFetches z n) = some (.error err,afterFetches z k) := by
  change (Decode_Legacy_1 ip c).run _ = _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · packed_fetch_error decodeLegacy1_run_of_opcode71 Decode_Legacy_1_Opcode_71
  · packed_fetch_error decodeLegacy1_run_of_opcode72 Decode_Legacy_1_Opcode_72
  · packed_fetch_error decodeLegacy1_run_of_opcode73 Decode_Legacy_1_Opcode_73

theorem Opcode.packedMod (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ [0x71,0x72,0x73]) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    refine .inl (op.fetchError d k (fault e rfl) ?_)
    intro z v
    exact packedFetchError op d member v (read z v)

namespace FxMove
variable {op : Opcode i s true c ip x n j keep}

omit inst in
theorem psRegCases (r : BitVec 3) :
    r = 0#3 ∨ r = 1#3 ∨ r = 2#3 ∨ r = 3#3 ∨ r = 4#3 ∨ r = 5#3 ∨ r = 6#3 ∨ r = 7#3 := by
  revert r
  decide

omit inst in
theorem psCanonical {ip : Addr} (low : ip.toNat < 2^46) :
    Canonical (BitVec.add (BitVec.add ip 2#64) 1#64) := by
  change Canonical (ip + 2#64 + 1#64)
  rw [BitVec.add_assoc]
  exact Canonical.next low (k := 3) (by decide)

theorem psImm (d : DecoderState inst i s) (a : Addr) {f : BitVec 8 → Fx.Action Unit}
    (cont : ∀ y l, Selected op l (f y)) : Selected op k (Mem_Fetch a 8 >>= f) := by
  intro decode
  obtain ⟨r,l,fault,read⟩ := d.fetch (n := k) a 8 (.inl rfl)
  cases r with
  | error e =>
    refine op.fetchError d l (fault e rfl) ?_
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run_error _ f (read z v)))
  | ok y =>
    apply cont y l
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run _ f (read z v)))

theorem psSext (y : BitVec 8) {f : BitVec 8 → Fx.Action Unit}
    (cont : Selected op k (f (y.signExtend 8))) :
    Selected op k (Std.Bits.Sign_Extend (source_size := 8) y 8 >>= f) :=
  Selected.step _ (fun _ _ => by rw [stdSignExtend_eq_pure (n := 8) y (by decide) (by decide)]; rfl) cont

theorem psRegAt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    {target : Addr} (canon : Canonical target) {act : Fx.Action Unit}
    (sets : Fx.Sets target act) : Selected op k act :=
  fun decode => sets.replay op d canon k decode

omit inst in
theorem psLiftThen {α : Type} {ip : Addr} {a : Except (Runtime.Error Empty) α} {v : α}
    (h : a = .ok v) {f : α → Fx.Action Unit} (cont : Fx.Sets ip (f v)) :
    Fx.Sets ip (liftM a >>= f) := by
  intro t ht
  obtain ⟨p,r,u,q,pc,run⟩ := cont t ht
  exact ⟨p,r,u,q,pc,fun w => (specM_bind_run _ _ (liftM_run_of_ok h _)).trans (run w)⟩

set_option maxHeartbeats 2000000 in
omit inst in
theorem psSelect71 (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok 1 ∨
    (Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok 3 ∨
    (Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok 5 ∨
    (Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_71 c true mmx sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2
  · rcases psRegCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h <;>
      cases osz : c.osz_prefix_present <;> cases mmx <;> cases sse2 <;>
      simp [Select_Legacy_1_Opcode_71,x86_runtime,pure,Except.pure,md,h,osz,
        HAnd.hAnd,AndOp.and,strictAnd]
  · simp [Select_Legacy_1_Opcode_71,x86_runtime,pure,Except.pure,md,
      HAnd.hAnd,AndOp.and,strictAnd]

set_option maxHeartbeats 2000000 in
omit inst in
theorem psSelect72 (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok 1 ∨
    (Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok 3 ∨
    (Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok 5 ∨
    (Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_72 c true mmx sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2
  · rcases psRegCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h <;>
      cases osz : c.osz_prefix_present <;> cases mmx <;> cases sse2 <;>
      simp [Select_Legacy_1_Opcode_72,x86_runtime,pure,Except.pure,md,h,osz,
        HAnd.hAnd,AndOp.and,strictAnd]
  · simp [Select_Legacy_1_Opcode_72,x86_runtime,pure,Except.pure,md,
      HAnd.hAnd,AndOp.and,strictAnd]

set_option maxHeartbeats 2000000 in
omit inst in
theorem psSelect73 (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok 1 ∨
    (Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok 3 ∨
    (Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok 5 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_73 c true mmx sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2
  · rcases psRegCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h <;>
      cases osz : c.osz_prefix_present <;> cases mmx <;> cases sse2 <;>
      simp [Select_Legacy_1_Opcode_73,x86_runtime,pure,Except.pure,md,h,osz,
        HAnd.hAnd,AndOp.and,strictAnd]
  · simp [Select_Legacy_1_Opcode_73,x86_runtime,pure,Except.pure,md,
      HAnd.hAnd,AndOp.and,strictAnd]

end FxMove

end Kernel.Proofs.Direct.UserInstr
