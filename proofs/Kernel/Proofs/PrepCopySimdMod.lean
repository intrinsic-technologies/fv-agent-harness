import Kernel.Proofs.FxStateUserInstrMod
import Kernel.Proofs.FxStateUserInstrOut
import Kernel.Proofs.UserInstrAddress
import Kernel.Proofs.UserInstrMemory

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

def fxMove : List (BitVec 8) :=
  [0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x28,0x29,0x2A,0x2B,0x7E,0x7F]

namespace FxMove

set_option hygiene false in
local macro "move_fetch_error" dispatch:ident action:ident : tactic => `(tactic| (
  rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
  apply congrArg some
  unfold $action
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_run_error _ _ read))

private theorem failed (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ fxMove) (v : Prefix.Variant i s z)
    {err : Prefix.Error} (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) =
      (.error err,afterFetches z k)) :
    (decoder true ip c).run (afterFetches z n) = some (.error err,afterFetches z k) := by
  change (Decode_Legacy_1 ip c).run _ = _
  simp only [fxMove,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · move_fetch_error decodeLegacy1_run_of_opcode10 Decode_Legacy_1_Opcode_10
  · move_fetch_error decodeLegacy1_run_of_opcode11 Decode_Legacy_1_Opcode_11
  · move_fetch_error decodeLegacy1_run_of_opcode12 Decode_Legacy_1_Opcode_12
  · move_fetch_error decodeLegacy1_run_of_opcode13 Decode_Legacy_1_Opcode_13
  · move_fetch_error decodeLegacy1_run_of_opcode14 Decode_Legacy_1_Opcode_14
  · move_fetch_error decodeLegacy1_run_of_opcode15 Decode_Legacy_1_Opcode_15
  · move_fetch_error decodeLegacy1_run_of_opcode16 Decode_Legacy_1_Opcode_16
  · move_fetch_error decodeLegacy1_run_of_opcode17 Decode_Legacy_1_Opcode_17
  · move_fetch_error decodeLegacy1_run_of_opcode28 Decode_Legacy_1_Opcode_28
  · move_fetch_error decodeLegacy1_run_of_opcode29 Decode_Legacy_1_Opcode_29
  · move_fetch_error decodeLegacy1_run_of_opcode2A Decode_Legacy_1_Opcode_2A
  · move_fetch_error decodeLegacy1_run_of_opcode2B Decode_Legacy_1_Opcode_2B
  · move_fetch_error decodeLegacy1_run_of_opcode7E Decode_Legacy_1_Opcode_7E
  · move_fetch_error decodeLegacy1_run_of_opcode7F Decode_Legacy_1_Opcode_7F

def Selected (_op : Opcode i s true c ip x n j keep) (k : Nat) (act : Fx.Action Unit) : Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder true ip c).run (afterFetches z n) = some (act.run (afterFetches z k))) →
  PathReplay i s

theorem reg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    {act : Fx.Action Unit} (sets : Fx.Sets (BitVec.add ip 2#64) act) : Selected op k act :=
  sets.replay op d (Canonical.next (op.low d) (k := 2) (by decide)) k

theorem gap (op : Opcode i s true c ip x n j keep) (msg : String)
    (tag : ("unimplemented feature: " ++ msg).startsWith "unimplemented feature: ") :
    Selected op k (Unimplemented_Feature msg false true) := by
  intro decode
  refine (FullReplay.gap tag k ?_).path
  intro z v
  apply op.error v
  rw [decode z v]
  rfl

theorem stops (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) {msg : String}
    (tag : msg.startsWith "unimplemented feature: " = true) {act : Fx.Action Unit}
    (h : Prefix.Stops i s k msg act) : Selected op k act :=
  fun decode => (op.stopsTotal d.ready tag h decode).path

theorem features (d : DecoderState inst i s) (k : Nat) :
    ∃ a b f : Bool, ∀ z, Prefix.Variant i s z →
      (CPUID_SSE.run (afterFetches z k) = (.ok a,afterFetches z k)) ∧
      (CPUID_SSE2.run (afterFetches z k) = (.ok b,afterFetches z k)) ∧
      (CPUID_MMX.run (afterFetches z k) = (.ok f,afterFetches z k)) := by
  obtain ⟨a,h⟩ := d.hardware.machine.env.features s CPUID_SSE_Encoding
  obtain ⟨b,g⟩ := d.hardware.machine.env.features s CPUID_SSE2_Encoding
  obtain ⟨f,r⟩ := d.hardware.machine.env.features s CPUID_MMX_Encoding
  refine ⟨a,b,f,fun z v => ⟨?_,?_,?_⟩⟩
  · unfold CPUID_SSE
    exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls (v.same k) h)
  · unfold CPUID_SSE2
    exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls (v.same k) g)
  · unfold CPUID_MMX
    exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls (v.same k) r)

end FxMove

theorem Opcode.fxMoveMod (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ fxMove) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fault e rfl
    refine .inl (FullReplay.path (.fault d.ready k info (vec.imp_right Or.inl) ?_))
    intro z v
    exact op.error v (FxMove.failed op d member v (read z v))

end Kernel.Proofs.Direct.UserInstr
