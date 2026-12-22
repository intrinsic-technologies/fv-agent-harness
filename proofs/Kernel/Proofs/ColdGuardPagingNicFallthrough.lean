import Kernel.Proofs.ColdGuardPagingNicAddress

namespace Kernel.Proofs.Direct.NicBar
open X86Proofs Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxHeartbeats 350000

private theorem preceding :
    ∀ k : Fin 10, pinnedByte (0x3305+k.val) ≠ 0xc7 ∧ pinnedByte (0x3305+k.val) ≠ 0x89 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem opcode {pc : Addr} {ext : Bool} {am : AddrMode} {src : Source}
    (bytes : Encoded pc (encoding ext am src)) :
    let off := pc.toNat - 0x1ff000 + (prefixes ext).length
    pinnedByte off = 0xc7 ∨ pinnedByte off = 0x89 := by
  have lt : (prefixes ext).length < (List.range (encoding ext am src).length).length := by
    cases ext <;> cases src <;> simp [prefixes,encoding]
  have atOp := congrArg (fun bs : List UInt8 => bs[(prefixes ext).length]?) bytes.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_range,Option.map_some] at atOp
  have tag : (encoding ext am src)[(prefixes ext).length]? = some 0xc7 ∨
      (encoding ext am src)[(prefixes ext).length]? = some 0x89 := by
    cases ext <;> cases src <;> simp [prefixes,encoding]
  exact tag.imp (fun h => Option.some.inj (atOp.trans h)) (fun h => Option.some.inj (atOp.trans h))

theorem At.nextNotExec {pc next base : Addr} {reg : BitVec 5} {off : Nat} {src : Source}
    (site : At pc next reg base off src) : next ≠ KernelLinkMap.pinned.execCloexecPc := by
  rintro rfl
  obtain ⟨ext,am,store,advance,_⟩ := site
  have bounds : (prefixes ext).length + 2 ≤ (encoding ext am src).length ∧
      (encoding ext am src).length ≤ (prefixes ext).length + 11 := by
    have := am.tail_length_le
    cases src <;> simp only [encoding,List.length_append,List.length_cons,immBytes_length] <;> omega
  have low := store.bytes.1.1
  have high := store.bytes.2.1
  have finish : pc.toNat + (encoding ext am src).length = 0x202310 := by
    change pc + BitVec.ofNat 64 (encoding ext am src).length = 0x202310 at advance
    have e := congrArg BitVec.toNat advance
    have small : (encoding ext am src).length < 2^64 := by omega
    have total : pc.toNat + (encoding ext am src).length < 2^64 := by omega
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt total] at e
    exact e
  let offset := pc.toNat - 0x1ff000 + (prefixes ext).length
  let k : Fin 10 := ⟨offset - 0x3305,by unfold offset; omega⟩
  have addr : 0x3305 + k.val = offset := by unfold k offset; dsimp only; omega
  have no := preceding k
  rw [addr] at no
  exact (opcode store.bytes).elim no.1 no.2

end Kernel.Proofs.Direct.NicBar
