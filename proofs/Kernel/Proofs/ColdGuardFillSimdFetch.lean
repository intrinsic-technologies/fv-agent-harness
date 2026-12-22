import Kernel.Proofs.FxStateUserInstrPure
import Kernel.Proofs.UserInstrImmByte

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open Fx (Action)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {x : BitVec 8} {n j : Nat} {keep : Bool}

def Dispatch (x : BitVec 8) (form : Addr → Instruction_Context → Action Unit) : Prop :=
  ∀ (s t : BusCpu) (ip : Addr) (c : Instruction_Context),
    c.rex2_prefix_present = false → In64BitMode t → (Mem_Fetch ip 8).run s = (.ok x,t) →
    (Decode_Legacy_1 ip c).run s = some ((form ip c).run t)

def getMod (body : Addr → Instruction_Context → BitVec 8 → Action Unit)
    (ip : Addr) (c : Instruction_Context) : Action Unit := do
  let b ← Mem_Fetch (← Std.Bits.Add_int (n := 64) ip 1) 8
  body ip c b

def SelectedRun (i : Fin 16) (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (n k : Nat) (a : Action Unit) : Prop :=
  ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
    some (a.run (afterFetches z k))

theorem Dispatch.fetch (body : Addr → Instruction_Context → BitVec 8 → Action Unit)
    (dispatch : Dispatch x (getMod body)) (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, SelectedRun i s ip c n k (body ip c b) := by
  have run : SelectedRun i s ip c n j (getMod body ip c) := fun z v =>
    dispatch _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | error e =>
    refine .inl (op.fetchError d k (fault e rfl) ?_)
    intro z v
    rw [run z v]
    apply congrArg some
    unfold getMod
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)
  | ok b =>
    refine .inr ⟨b,k,?_⟩
    intro z v
    rw [run z v]
    apply congrArg some
    unfold getMod
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run _ _ (read z v)

end Kernel.Proofs.Direct.UserInstr.Packed
