import Kernel.Proofs.ChildVectorPacked
import Kernel.Proofs.ChildVectorWrite
import Kernel.Proofs.ProcessPipeCallReadFrame

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open SlotModel.VectorIO
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {z a : PlatformState} {i : Fin 16} {t ret : Addr} {x y v : View}
  {m m' : Ram} {entries : List Iovec}

theorem Packed.frame (packed : Packed m (t+64) entries)
    (small : entries.length ≤ 16) (env : Env i t x) (fr : Frame (Kept56 t) m m') :
    Packed m' (t+64) entries := by
  intro k hk
  have lo := env.lo
  have hi := env.hi
  let q := t+64 + bump (16*k)
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bq : q.toNat = t.toNat + 64 + 16*k := by
    unfold q bump
    rw [addr_sum _ _ (by omega),b64]
  have b8 : (q+8).toNat = q.toNat + 8 := addr_sum _ 8 (by omega)
  have ptr : Inside (Kept56 t) q (64/8) :=
    ⟨by omega,by omega,fun _ _ _ => env.kept56 (by omega) (by omega)⟩
  have len : Inside (Kept56 t) (q+8) (64/8) :=
    ⟨by omega,by omega,fun _ _ _ => env.kept56 (by omega) (by omega)⟩
  change (memLoad m' q 64,memLoad m' (q+8) 64) = _
  rw [fr.load ptr,fr.load len]
  exact packed k hk

theorem copiedTable (orig : Original i z a)
    (caller : Writev.Caller t ret (view a)) (env : Env i t (view a))
    (small : (view a).regs[1].toNat ≤ 16) (copy : Writev.AtCopy t (view a) y)
    (result : UserCopy.Bulk.Result false i (view a).regs[2] (t+64)
      ((view a).regs[1] <<< 4) (t-16) 0x2029ff y v)
    (ok : v.regs[0] = 0) :
    Table z i (unpack v.ram (t+64) (view a).regs[1].toNat) := by
  have hi := env.hi
  have prologue := Writev.copyFrame caller env copy
  have tables : Frame (c6iMetalLayout.slotTables i).contains z.cpu.external y.ram := by
    refine (ProcessPipeCall.readsTables orig.kept).trans (prologue.mono ?_)
    intro p hp win
    have := UserState.slot_tables hp
    unfold Window at win
    omega
  have slots : Frame (c6iMetalLayout.slotRange i).contains (view a).ram y.ram := by
    refine prologue.mono ?_
    intro p hp win
    have := UserState.slot_high hp
    unfold Window at win
    omega
  refine ⟨by rw [unpack_length,orig.len],by rw [unpack_length]; exact small,?_⟩
  intro k hk
  have bound := hk
  rw [encoded_length,unpack_length] at bound
  obtain ⟨p,addr,fromUser⟩ := result.bytes ok k (by rw [shiftLen small]; omega)
  rw [orig.ptr] at addr
  have old := (ProcessPipeCall.addressKeep orig.tree tables).mpr addr
  have inSlot := userByteAddress_in_slot old
  have present := env.ctx.backed p inSlot
  refine ⟨true,p,old,?_⟩
  rw [unpack_bytes _ _ _ k hk]
  change peek v.ram (t+64 + bump k) = peek y.ram p at fromUser
  change peek z.cpu.external p = some ((peek v.ram (t+64 + bump k)).getD 0)
  rw [fromUser,slots p inSlot,← orig.kept p (.inl inSlot)]
  cases eq : peek (view a).ram p with
  | none => rw [eq] at present; contradiction
  | some b => exact eq

theorem retainedTable (orig : Original i z a)
    (caller : Writev.Caller t ret (view a)) (env : Env i t (view a))
    (small : (view a).regs[1].toNat ≤ 16) (copy : Writev.AtCopy t (view a) y)
    (result : UserCopy.Bulk.Result false i (view a).regs[2] (t+64)
      ((view a).regs[1] <<< 4) (t-16) 0x2029ff y v)
    (ok : v.regs[0] = 0) (mem : Frame Inputs v.ram m) :
    ∃ entries, Table z i entries ∧ Packed m (t+64) entries := by
  have table := copiedTable orig caller env small copy result ok
  refine ⟨_,table,unpack_packed.frame table.small env (mem.mono ?_)⟩
  intro p hp
  have := env.lo
  exact stackInput (by have := hp.1.1; omega) hp.1.2

end Kernel.Proofs.Direct.ChildVector
