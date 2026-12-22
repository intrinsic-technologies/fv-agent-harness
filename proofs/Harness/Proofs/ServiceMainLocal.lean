import Harness.Proofs.ServiceMainData
import Harness.Proofs.ServiceMainEncode
import Harness.Spec.Service.Main
import Harness.Spec.Service.MainHeader
import Harness.Spec.Service.HistoryModel
import Harness.Proofs.ServiceHistoryPolicy
import Harness.Spec.Service.HistoryField
import Harness.Spec.Service.Http

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}

theorem Context.address (c : Context root s key book) (small : d ≤ 80) :
    (gpr s 5 + -BitVec.ofNat 64 d).toNat = (stackPtr s).toNat + (80-d) := by
  have := c.stack
  rw [c.base.offset small,History.Machine.addr _ _ (by omega)]

theorem Context.storeLow (c : Context root s key book) (small : d ≤ 80) :
    textEnd ≤ (gpr s 5 + -BitVec.ofNat 64 d).toNat := by
  have := c.base.high
  have : textEnd ≤ srcEnd := by decide
  rw [c.address small]; omega

theorem Context.store [Separate σ] {v : BitVec n}
    (c : Context root s key book) (here : At t i)
    (st : PutBlock s t i (gpr s 5 + -BitVec.ofNat 64 d) v)
    (within : 40 + n/8 ≤ d ∧ d ≤ 80) : Context root t key book := by
  have low := c.base.high
  have addr := c.address within.2
  have dist := c.base.dist
  exact c.stackWrite st.change here.mapped (congrFun st.regs 4) (congrFun st.regs 5)
    (by omega) (by omega)

theorem Context.kept {regs : List Reg} (c : Context root s key book)
    (h : Path s t i) (fixed : Keep s t regs) (sp : 4 ∉ regs) (bp : 5 ∉ regs) :
    Context root t key book :=
  c.path h (fixed _ sp) (fixed _ bp)

theorem Context.readHead (c : Context root s key book)
    (r : Port.Result env .requestHead s a b t bs)
    (lt : Port.requestHead.used s < 5) : Context root t key book := by
  have high := c.base.high
  have dist := c.base.dist
  have cap : bs.length ≤ 5 - Port.requestHead.used s := r.room.2
  have addr : (Port.requestHead.base s).toNat = (stackPtr s).toNat + 34 := c.base.header
  have bound := (stackPtr s + 40).isLt
  have eq := History.Machine.addr (Port.requestHead.base s) (Port.requestHead.used s) (by omega)
  exact c.stackWrite r.change r.atNext.mapped (r.fixed _ (by decide)) (r.fixed _ (by decide))
    (by omega) (by rw [ite_eq_left (by rfl : Port.requestHead.fd = 0)]; omega)

theorem Context.readBody (c : Context root s key book)
    (r : Port.Result env .requestData s a b t bs)
    (ptr : gpr s 15 = 0x100de7db0)
    (lt : Port.requestData.used s < (dword s 12).toNat)
    (max : (dword s 12).toNat ≤ 0x200000) :
    Context root t key book ∧
      ∀ x : Word, 0x103ef1000 ≤ x.toNat → PhysicalMemory.read t.external x =
        PhysicalMemory.read s.external x := by
  have addr : (Port.requestData.base s).toNat = 0x100de7db0 := by
    change (gpr s 15).toNat = _; rw [ptr]; rfl
  have cap : bs.length ≤ (dword s 12).toNat - Port.requestData.used s := r.room.2
  have eq := History.Machine.addr (Port.requestData.base s) (Port.requestData.used s) (by omega)
  have ch := r.change
  rw [ite_eq_left (by rfl : Port.requestData.fd = 0)] at ch
  have high := c.stack
  have dist := c.base.dist
  have start : dstEnd = 0x100de7db0 := rfl
  have page : srcAddr.toNat = 0x103ef0000 := rfl
  exact ⟨c.move ch r.atNext.mapped (r.fixed _ (by decide)) (r.fixed _ (by decide))
    (by omega) (by omega) (.inl (by omega)),fun x h => ch.other x (.inr (by omega))⟩

theorem Port.Result.unchanged {p : Port} (r : Result env p s a b t bs)
    (write : p.fd = 1) :
    Binary.Change s t srcEnd 0 ∧ ∀ x, PhysicalMemory.read t.external x =
      PhysicalMemory.read s.external x := by
  have ch := r.change
  rw [write,ite_eq_right (by decide : (1 : Word) ≠ 0), Nat.add_zero] at ch
  have same : ∀ x, PhysicalMemory.read t.external x = PhysicalMemory.read s.external x :=
    fun x => ch.other x (by omega)
  exact ⟨⟨ch.rights,fun x _ => same x⟩,same⟩

theorem Context.write {p : Port} (c : Context root s key book)
    (r : Port.Result env p s a b t bs) (write : p.fd = 1) : Context root t key book :=
  c.stackWrite (r.unchanged write).1 r.atNext.mapped
    (r.fixed _ (by cases p <;> decide)) (r.fixed _ (by cases p <;> decide))
    (Nat.le_refl _) (Nat.zero_le _)

end JobChannel.HTTPS.Agent.ServiceElf.Code
