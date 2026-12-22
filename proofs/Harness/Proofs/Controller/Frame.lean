import Harness.Proofs.Controller.Placed
import Harness.Proofs.Broker.Pop
import Harness.Proofs.Broker.Push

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

structure FrameAt (img : ByteArray) (s : X86.State σ) (i n : Nat) (vs : List Word) : Prop
    extends Placed img s i where
  bank : Bank s n vs

theorem FrameAt.move (h : FrameAt img s i n vs) (path : Compiled.Cursor code s t j)
    (same : stackPtr t = stackPtr s) : FrameAt img t j n vs :=
  ⟨h.toPlaced.advance path,h.bank.same same path.mem⟩

theorem FrameAt.popped (p : FrameAt img s i n (v::vs)) (r : ReadyToStep t)
    (ip : t.RIP = pcAt j) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s + 8) : FrameAt img t j 0 vs :=
  ⟨p.toPlaced.same mem r ip,p.bank.pop sp (.still (lo := 0) mem) (Nat.zero_le _)⟩

theorem FrameAt.afterPop {r : Reg} (h : FrameAt img s i n (v::vs))
    (ready : ReadyToStep t) (ip : t.RIP = pcAt j) (restore : Compiled.Restored s t r (stackTop s)) :
    FrameAt img t j 0 vs ∧ Compiled.Restored s t r v :=
  ⟨h.popped ready ip restore.mem restore.rsp,h.bank.top ▸ restore⟩

variable [Separate σ]

theorem FrameAt.updated (h : FrameAt img s i n vs) (ch : Binary.Change s t lo hi)
    (above : 0x100001000 ≤ lo) (below : hi ≤ (stackPtr s).toNat)
    (ready : ReadyToStep t) (ip : t.RIP = pcAt j) (same : stackPtr t = stackPtr s) :
    FrameAt img t j n vs :=
  ⟨h.toPlaced.modified ch above ready ip,h.bank.next same ch below⟩

theorem FrameAt.afterPush (h : FrameAt img s i (n+1) vs) (go : Compiled.Pushed s t j v) :
    FrameAt img t j n (v::vs) :=
  ⟨h.toPlaced.modified (saved_change h.bank go.mem) (by decide) go.ready go.rip,
    h.bank.push go.mem go.sp go.slot⟩

theorem down (h : FrameAt img s i (n+1) vs) (go : Compiled.Pushed s t j v) :
    (stackPtr t).toNat + 8 = (stackPtr s).toNat ∧
    Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat := by
  have low : floor+8 ≤ (stackPtr s).toNat := h.bank.free.1
  have off : (8 : Word) ≤ stackPtr s := by change 8 ≤ (stackPtr s).toNat; omega
  have eq : (pushAddr s).toNat+8 = (stackPtr s).toNat := by
    rw [pushAddr,BitVec.toNat_sub_of_le off]
    change (stackPtr s).toNat - 8 + 8 = _
    omega
  rw [go.sp]
  have small := (stackPtr s).isLt
  refine ⟨eq,?_⟩
  apply (store go.mem (by change (pushAddr s).toNat+8 ≤ 2^64; omega)).expand (Nat.le_refl _)
  exact Nat.le_of_eq eq

end JobChannel.Controller
