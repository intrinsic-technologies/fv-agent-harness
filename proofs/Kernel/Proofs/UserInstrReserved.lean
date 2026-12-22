import Kernel.Proofs.UserInstrOpcode
import Kernel.Proofs.UserInstrUnselected

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

def reservedPrimary : List (BitVec 8) :=
  [0x06,0x07,0x0e,0x16,0x17,0x1e,0x1f,0x27,0x2f,0x37,0x3f,0x60,0x61,0x9a,0xce,0xd4,0xea,0x82]
def reservedEscape : List (BitVec 8) :=
  [0x04,0x0a,0x0c,0x24,0x25,0x26,0x27,0x36,0x39,0x3b,0x3c,0x3d,0x3e,0x3f,0x7a,0x7b,0xa6,0xa7]
def omittedPrimary : List (BitVec 8) :=
  [0x0f,0x26,0x2e,0x36,0x3e,0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47,0x48,0x49,0x4a,0x4b,
   0x4c,0x4d,0x4e,0x4f,0x62,0x64,0x65,0x66,0x67,0x9e,0x9f,0xc4,0xc5,0xd5,0xf0,0xf2,0xf3]
def omittedEscape : List (BitVec 8) :=
  [0x0e,0x0f,0x33,0x34,0x35,0x37,0x38,0x3a,0x78,0x79,0xaa]
def guardedEscape : List (BitVec 8) := [0x7c,0x7d,0xb8,0xd0,0xf0]

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {x : BitVec 8} {keep esc : Bool}

set_option hygiene false in
local macro "read_op" d:ident : tactic => `(tactic| (
  intro z v
  have rex := op.legacy.1.1.2.1
  change ($d ip c).run (afterFetches z n) = _
  unfold $d
  rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ (mode.after v j)]))

theorem Opcode.reserved0 (op : Opcode i s false c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (sel : x ∈ reservedPrimary) : FullReplay i s := by
  apply op.ud h
  read_op Decode_Legacy_0
  simp only [reservedPrimary,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Opcode.reserved1 (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (sel : x ∈ reservedEscape) : FullReplay i s := by
  apply op.ud h
  read_op Decode_Legacy_1
  simp only [reservedEscape,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Opcode.stops (op : Opcode i s esc c ip x n j keep) (h : FullReady s) {msg : String}
    (tag : msg.startsWith "unimplemented feature: " = true) {b : Prefix.PM Unit}
    (stops : Prefix.PStops i s j msg b)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = b.run (afterFetches z j)) :
    FullReplay i s := by
  obtain ⟨e,l,stop,ends⟩ := stops
  have fetch (z : BusCpu) (v : Prefix.Variant i s z) :=
    op.error v ((run z v).trans (ends z v))
  rcases stop with ⟨info,rfl,ve⟩ | rfl | rfl
  · exact .fault h l info (ve.imp_right Or.inl) fetch
  · exact .fault h l ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fetch
  · exact .gap tag l fetch

theorem Opcode.stopsTotal (op : Opcode i s esc c ip x n j keep) (h : FullReady s) {msg : String}
    (tag : msg.startsWith "unimplemented feature: " = true) {l : Nat} {b : Prefix.SM Unit}
    (stops : Prefix.Stops i s l msg b)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (b.run (afterFetches z l))) :
    FullReplay i s := by
  obtain ⟨e,m,stop,ends⟩ := stops
  have fetch (z : BusCpu) (v : Prefix.Variant i s z) :=
    op.error v ((run z v).trans (congrArg some (ends z v)))
  rcases stop with ⟨info,rfl,ve⟩ | rfl | rfl
  · exact .fault h m info (ve.imp_right Or.inl) fetch
  · exact .fault h m ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fetch
  · exact .gap tag m fetch

theorem Opcode.omitted0 (op : Opcode i s false c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst) (sel : x ∈ omittedPrimary) :
    FullReplay i s := by
  refine op.stops h (msg := "unimplemented feature: unselected legacy map 0 instruction")
    (by decide +kernel)
    (Prefix.PStops.lift _ _ (Prefix.unselected0 env mode ip c x)
      fun _ _ => Prefix.PStops.report _ fun _ => rfl) ?_
  read_op Decode_Legacy_0
  simp only [omittedPrimary,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem escapeStops (mode : Prefix.Mode s) (env : Walk.PlatformControls inst)
    (mem : Prefix.Bytes i s) :
    Prefix.PStops i s j "unimplemented feature: unselected legacy map 1 instruction"
      (do
        Runtime.liftTotal (Fault_Legacy_1_Unselected_1 ip c x)
        Runtime.liftTotal (Fault_Legacy_1_Unselected_2 ip c x)
        Runtime.liftTotal (Unimplemented_Feature "unselected legacy map 1 instruction" false true) :
        Prefix.PM Unit) :=
  Prefix.PStops.lift _ _ (Prefix.unselected1 env mode mem ip c x) fun _ _ =>
    Prefix.PStops.lift _ _ (Prefix.unselected1' env mode mem ip c x) fun _ _ =>
      Prefix.PStops.report _ fun _ => rfl

theorem Opcode.omitted1 (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst) (mem : Prefix.Bytes i s)
    (sel : x ∈ omittedEscape) : FullReplay i s := by
  refine op.stops h (by decide +kernel) (escapeStops (ip := ip) (c := c) (x := x) mode env mem) ?_
  read_op Decode_Legacy_1
  simp only [omittedEscape,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Opcode.guarded (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst) (mem : Prefix.Bytes i s)
    (sel : x ∈ guardedEscape) : FullReplay i s := by
  simp only [guardedEscape,List.mem_cons,List.not_mem_nil,or_false] at sel
  cases compare : (!c.osz_prefix_present && c.rep_prefix == 0) with
  | true =>
    apply op.ud h
    read_op Decode_Legacy_1
    revert compare
    rcases sel with rfl|rfl|rfl|rfl|rfl <;>
      cases c.osz_prefix_present <;> cases (c.rep_prefix == 0) <;> intro compare <;>
        first | contradiction | rfl
  | false =>
    refine op.stops h (by decide +kernel) (escapeStops (ip := ip) (c := c) (x := x) mode env mem) ?_
    read_op Decode_Legacy_1
    revert compare
    rcases sel with rfl|rfl|rfl|rfl|rfl <;>
      cases c.osz_prefix_present <;> cases (c.rep_prefix == 0) <;> intro compare <;>
        first | contradiction | rfl

end Kernel.Proofs.Direct.UserInstr
