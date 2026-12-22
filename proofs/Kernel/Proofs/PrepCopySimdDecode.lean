import Kernel.Proofs.PrepCopySimdAddress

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

namespace FxMove
variable {op : Opcode i s true c ip x n j keep}

theorem Selected.dispatch {act : Fx.Action Unit}
    (run : ∀ z, Prefix.Variant i s z →
      (Decode_Legacy_1 ip c).run (afterFetches z n) = some (act.run (afterFetches z j)))
    (cont : Selected op j act) : PathReplay i s := cont run

theorem Selected.modRM (read : Fx.ModByte i s ip j k b)
    {f : BitVec 8 → Fx.Action Unit} (cont : Selected op k (f b)) :
    Selected op j (Mem_Fetch (BitVec.add ip 1#64) 8 >>= f) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (congrArg some (specM_bind_run _ f (read z v)))

theorem Selected.mode (d : DecoderState inst i s)
    {f : Bool → Fx.Action Unit} (cont : Selected op k (f true)) :
    Selected op k (In_64Bit_Mode >>= f) :=
  Selected.step true (fun _ v => d.mode.after v k) cont

theorem Selected.lift {α : Type} {act : Except (Runtime.Error Empty) α}
    {v : α} {f : α → Fx.Action Unit} (eq : act = .ok v) (cont : Selected op k (f v)) :
    Selected op k (liftM act >>= f) :=
  Selected.step v (fun _ _ => liftM_run_of_ok eq _) cont

theorem Selected.add (amount : Int) {f : Addr → Fx.Action Unit}
    (cont : Selected op k (f (BitVec.add ip (BitVec.ofInt 64 amount)))) :
    Selected op k (liftM (Std.Bits.Add_int (n := 64) ip amount) >>= f) :=
  Selected.step _ (fun _ _ => rfl) cont

theorem Selected.unit {act : Fx.Action Unit} (cont : Selected op k act) :
    Selected op k (act >>= fun _ => pure ()) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (congrArg some (specM_bind_pure_unit_run act _))

end FxMove
end Kernel.Proofs.Direct.UserInstr
