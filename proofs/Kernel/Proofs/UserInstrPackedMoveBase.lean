import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.PrepCopySimdRegs
import Kernel.Proofs.PrepCopySimdAccess
import Kernel.Proofs.PrepCopySimdMmx
import Kernel.Proofs.FxStateUserInstrRead
import Kernel.Proofs.FxStateUserInstrVector
import Kernel.Proofs.ColdGuardFillSimdTags
import Kernel.Proofs.ColdGuardFillSimdFeatures
import Kernel.Proofs.UserInstrImmByte
import X86Proofs.Instructions.Pshufw.Operation
import X86Proofs.Instructions.Pshufd.Operation

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

section steps
variable {op : Opcode i s true c ip x n j keep}

theorem Selected.imm (d : DecoderState inst i s) (a : Addr) {f : BitVec 8 → Fx.Action Unit}
    (cont : ∀ b l, Selected op l (f b)) : Selected op k (Mem_Fetch a 8 >>= f) := by
  obtain ⟨r,l,fault,read⟩ := d.bytes.fetch (n := k) a
  intro decode
  cases r with
  | error e =>
    exact op.fetchError d l (fault e rfl) fun z v =>
      (decode z v).trans (congrArg some (specM_bind_run_error _ f (read z v)))
  | ok b =>
    apply cont b l
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run _ f (read z v)))

theorem Selected.addAt (a : Addr) (amount : Int) {f : Addr → Fx.Action Unit}
    (cont : Selected op k (f (BitVec.add a (BitVec.ofInt 64 amount)))) :
    Selected op k (liftM (Std.Bits.Add_int (n := 64) a amount) >>= f) :=
  Selected.step _ (fun _ _ => rfl) cont

theorem Selected.addressImm (d : DecoderState inst i s) {m : BitVec 2} {rm : BitVec 3}
    (hm : m ≠ 3) {f : Prefix.AddressResult → Fx.Action Unit}
    (cont : ∀ off seg next rip rsp l, Canonical (BitVec.add next (BitVec.ofInt 64 1)) →
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) →
      Selected op l (f (off,seg,next,rip,rsp))) :
    Selected op k (Effective_Address c.address_size c m rm 1 (BitVec.add ip 2#64) >>= f) := by
  intro decode
  obtain ⟨r,l,fail,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) m rm 1 hm
  cases r with
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fail e rfl
    refine (FullReplay.fault d.ready l info (vec.imp_right Or.inl) ?_).path
    intro z v
    apply op.error v
    rw [decode z v]
    exact congrArg some (specM_bind_run_error _ f (run z v))
  | ok val =>
    obtain ⟨off,seg,next,rip,rsp⟩ := val
    obtain ⟨which,p,bound,adv⟩ := ok off seg next rip rsp rfl
    have canon : Canonical (BitVec.add next (BitVec.ofInt 64 1)) := by
      rw [adv]
      change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 p + BitVec.ofNat 64 1)
      rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
      exact Canonical.next (op.low d) (by omega)
    apply cont off seg next rip rsp l canon which
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run _ f (run z v)))

theorem sseOn (d : DecoderState inst i s) (v : Prefix.Variant i s z) (k : Nat) :
    Prelude.CR0.SSEEnabled (afterFetches z k).CR0 := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  change Prelude.CR0.SSEEnabled s.CR0
  rw [d.hardware.machine.cr0]
  exact ⟨rfl,rfl⟩

theorem Selected.em (d : DecoderState inst i s) {act : Fx.Action Unit}
    (cont : Selected op k act) :
    Selected op k (do
      if ((← CR0.EM) == 1#1) then liftM Report_Invalid_Opcode
      act) := by
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  apply congrArg some
  spec_bind_with (cr0EM_run_of_cr0 (sseOn d v k))
  rfl

theorem Selected.ts (d : DecoderState inst i s) {act : Fx.Action Unit}
    (cont : Selected op k act) :
    Selected op k (do
      if ((← CR0.TS) == 1#1) then liftM Report_Not_Available_Exception
      act) := by
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  apply congrArg some
  spec_bind_with (cr0TS_run_of_cr0 (sseOn d v k))
  rfl

end steps

theorem regAt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    {target : Addr} (canon : Canonical target) {act : Fx.Action Unit}
    (sets : Fx.Sets target act) : Selected op k act :=
  sets.replay op d canon k

theorem canon1 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    Canonical (BitVec.add ip 1#64) :=
  Canonical.next (op.low d) (k := 1) (by decide)

theorem canon3 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    Canonical (BitVec.add (BitVec.add ip 2#64) (BitVec.ofInt 64 1)) := by
  have h : BitVec.add (BitVec.add ip 2#64) (BitVec.ofInt 64 1) = ip + BitVec.ofNat 64 3 := by
    change ip + 2#64 + 1#64 = ip + 3#64
    exact BitVec.add_assoc ip 2#64 1#64
  rw [h]
  exact Canonical.next (op.low d) (by decide)

omit inst in
theorem setsAdd {t : Addr} (a : Addr) (amount : Int) {f : Addr → Fx.Action Unit}
    (h : Fx.Sets t (f (BitVec.add a (BitVec.ofInt 64 amount)))) :
    Fx.Sets t (liftM (Std.Bits.Add_int (n := 64) a amount) >>= f) := by
  intro s hs
  obtain ⟨b,r,u,p,pc,run⟩ := h s hs
  exact ⟨b,r,u,p,pc,fun z => (specM_bind_run _ f rfl).trans (run z)⟩

def PSelected (_op : Opcode i s true c ip x n j keep) (k : Nat) (act : Prefix.PM Unit) : Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder true ip c).run (afterFetches z n) = act.run (afterFetches z k)) → PathReplay i s

def Total {α : Type} (p : Prefix.PM α) (a : Fx.Action α) : Prop :=
  ∀ s, p.run s = some (a.run s)

section bridge
variable {op : Opcode i s true c ip x n j keep}

theorem PSelected.dispatch {act : Prefix.PM Unit}
    (run : ∀ z, Prefix.Variant i s z →
      (Decode_Legacy_1 ip c).run (afterFetches z n) = act.run (afterFetches z j))
    (cont : PSelected op j act) : PathReplay i s := cont run

theorem PSelected.step {α : Type} {act : Fx.Action α} {f : α → Prefix.PM Unit} {l : Nat}
    (value : α)
    (run : ∀ z, Prefix.Variant i s z →
      act.run (afterFetches z k) = (.ok value,afterFetches z l))
    (cont : PSelected op l (f value)) : PSelected op k (Runtime.liftTotal act >>= f) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (partialSpecM_liftTotal_bind_run _ _ (run z v))

theorem PSelected.lift {α : Type} {e : Except (Runtime.Error Empty) α} {value : α}
    (eq : e = .ok value) {f : α → Prefix.PM Unit} (cont : PSelected op k (f value)) :
    PSelected op k (liftM e >>= f) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (partialSpecM_bind_run _ _ (partialSpecM_liftM_run_of_ok eq _))

theorem PSelected.add (amount : Int) {f : Addr → Prefix.PM Unit}
    (cont : PSelected op k (f (BitVec.add ip (BitVec.ofInt 64 amount)))) :
    PSelected op k (liftM (Std.Bits.Add_int (n := 64) ip amount) >>= f) :=
  PSelected.lift rfl cont

theorem PSelected.unitTotal {a : Fx.Action Unit} (cont : Selected op k a) :
    PSelected op k (Runtime.liftTotal a >>= fun _ => pure ()) := fun decode =>
  cont fun z v => (decode z v).trans (partialSpecM_liftTotal_bind_pure_unit_run a _)

theorem PSelected.unitPartial {p : Prefix.PM Unit} {a : Fx.Action Unit} (h : Total p a)
    (cont : Selected op k a) : PSelected op k (p >>= fun _ => pure ()) := fun decode =>
  cont fun z v => ((decode z v).trans (partialSpecM_bind_pure_unit_run p _)).trans (h _)

theorem PSelected.last {a : Fx.Action Unit} (cont : Selected op k a) :
    PSelected op k (Runtime.liftTotal a) := fun decode =>
  cont fun z v => decode z v

end bridge

section twins
omit inst

theorem Total.lift {α : Type} (a : Fx.Action α) : Total (Runtime.liftTotal a) a :=
  fun _ => rfl

theorem Total.ret {α : Type} (v : α) : Total (pure v) (pure v) :=
  fun _ => rfl

theorem Total.exc {α : Type} (e : Except (Runtime.Error Empty) α) :
    Total (liftM e) (liftM e) := by
  intro s
  cases e <;> rfl

theorem Total.res {α : Type} (e : X86.Result α) : Total (liftM e) (liftM e) := by
  intro s
  cases e <;> rfl

theorem Total.zero16 : Total (Std.Bits.Zero 16) (Std.Bits.Zero 16) :=
  fun _ => rfl

theorem Total.bind {α β : Type} {p : Prefix.PM α} {a : Fx.Action α}
    {f : α → Prefix.PM β} {g : α → Fx.Action β}
    (h : Total p a) (k : ∀ v, Total (f v) (g v)) : Total (p >>= f) (a >>= g) := by
  intro s
  rcases ha : a.run s with ⟨e | v, t⟩
  · rw [partialSpecM_bind_run_error _ _ ((h s).trans (congrArg some ha)),
      specM_bind_run_error _ _ ha]
  · rw [partialSpecM_bind_run _ _ ((h s).trans (congrArg some ha)),
      specM_bind_run _ _ ha]
    exact k v t

theorem Total.ite {α : Type} {q : Prop} [Decidable q] {p p' : Prefix.PM α}
    {a a' : Fx.Action α} (h : Total p a) (h' : Total p' a') :
    Total (if q then p else p') (if q then a else a') := by
  by_cases hq : q
  · simp only [hq,↓reduceIte]
    exact h
  · simp only [hq,↓reduceIte]
    exact h'

theorem Total.shufw (a : BitVec 64) (imm : BitVec 8) :
    Total (liftM (Instructions.Operations.SHUF 16 64 a imm)) (pure (pshufwSpec a imm)) :=
  fun s => partialResult_lift_run (pshufw_operation a imm) s

theorem Total.shufd (a : BitVec 128) (imm : BitVec 8) :
    Total (liftM (Instructions.Operations.SHUF_lanes 32 128 a imm)) (pure (pshufdSpec a imm)) :=
  fun s => partialResult_lift_run (pshufd_operation a imm) s

end twins

syntax "total_step" : tactic
macro_rules
  | `(tactic| total_step) => `(tactic| first
      | dsimp only
      | exact Total.lift _
      | exact Total.ret _
      | exact Total.exc _
      | exact Total.res _
      | exact Total.zero16
      | exact Total.shufw _ _
      | exact Total.shufd _ _
      | refine Total.ite ?_ ?_
      | refine Total.bind ?_ (fun ⟨_,_,_,_,_⟩ => ?_)
      | refine Total.bind ?_ (fun _ => ?_))

end Kernel.Proofs.Direct.UserInstr.FxMove
