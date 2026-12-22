import Harness.Proofs.Controller.Frame
import Harness.Proofs.Transfer.Sound

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ]

class UniqueCells (σ : Type) [PhysicalMemory σ] [MemoryLayout σ] : Prop where
  addr : ∀ {m : σ} {x : Word} {s : Word → Prop} {c : MemoryLayout.Cell σ},
    MemoryLayout.Touches m (· = x) c → MemoryLayout.Touches m s c → s x

theorem pushRange (b : Bank s (n+1) vs) :
    floor ≤ (pushAddr s).toNat ∧ (pushAddr s).toNat + 8 = (stackPtr s).toNat := by
  have lo : floor+8 ≤ (stackPtr s).toNat := b.free.1
  have pos : (8 : Word) ≤ stackPtr s := by change 8 ≤ (stackPtr s).toNat; omega
  have eq : (pushAddr s).toNat = (stackPtr s).toNat-8 := BitVec.toNat_sub_of_le pos
  omega

theorem transferRoom [UniqueCells σ] (p : FrameAt img s 0xb00 1 (pcAt i::vs))
    (small : i < 4096) : StackSpace s := by
  have band := pushRange p.bank
  refine ⟨p.bank.room,p.bank.free.2.2.1,p.bank.used.1,?_,?_⟩
  · rw [p.bank.top]
    apply Nat.lt_of_lt_of_le _ p.wide
    change (0x100000000#64 + BitVec.ofNat 64 i).toNat < 0x100100000
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  intro x hx cell atCode op hop atStack
  obtain ⟨r,rfl⟩ := (mem_codeRange_iff ..).mp hx
  have covered := UniqueCells.addr atCode atStack
  rw [pushR64Effect_components] at hop
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact covered
  · obtain ⟨j,hj,eq⟩ := covered
    have hi : r.val < 124 := CoreTransfer.size ▸ r.isLt
    have no := congrArg BitVec.toNat eq
    change (0x100000b00#64 + BitVec.ofNat 64 r.val).toNat =
      (pushAddr s + BitVec.ofNat 64 j).toNat at no
    have lim := (stackPtr s).isLt
    have low := band.1
    unfold floor at low
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at no
    omega
  · exact covered

theorem spillChange [Separate σ] (b : Bank s (n+1) vs)
    (mem : t.external = memStore s.external (pushAddr s) v) :
    Binary.Change s t (pushAddr s).toNat (stackPtr s).toNat := by
  have eq := (pushRange b).2
  have lim := (stackPtr s).isLt
  exact (store mem (by change (pushAddr s).toNat + 8 ≤ 2^64; omega)).expand
    (Nat.le_refl _) (Nat.le_of_eq eq)

end JobChannel.Controller
