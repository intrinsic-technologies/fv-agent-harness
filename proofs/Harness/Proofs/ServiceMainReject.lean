import Harness.Proofs.ServiceMainContinue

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

variable {ret : Nat} {o : X86.State σ}

def ClearPage (s : X86.State σ) :=
  Launch.Machine.Contains s.external srcAddr 4096 (fun _ => 0)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem ClearPage.move (h : ClearPage s)
    (same : ∀ x : Word, 0x103ef0000 ≤ x.toNat → x.toNat < 0x103ef1000 →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x) : ClearPage t := by
  intro i lt
  have eq := History.Machine.addr srcAddr i (by change 0x103ef0000 + _ < _; omega)
  change (bump srcAddr i).toNat = 0x103ef0000 + i at eq
  rw [same _ (by omega) (by omega)]; exact h i lt

structure Exit (s : X86.State σ) (rc : Nat) : Prop where
  site : At s 0x1b
  nr : gpr s 0 = 25
  status : gpr s 7 = (BitVec.ofNat 32 rc).signExtend 64
  zero : Resident s.external access (List.replicate accessSize 0)
  page : ClearPage s
  arena : Secure.ZeroArena s.external

namespace Failure

structure Caller (root origin o s : X86.State σ) (ret : Nat) : Prop where
  base : Base root origin
  erase : WritableRange origin access accessSize
  returnTo : (ret = 0x4bfb ∧ gpr origin 13 = 1) ∨ ret = 0x4c02
  call : Invoke origin o 0x4c0f ret 5
  keep : Keep origin o [4]
  pending : Pending o s (pcAt ret)
  delta : Binary.Change origin s 0 (stackPtr origin).toNat
  page : ClearPage s
  high : srcEnd + 32 ≤ (pushAddr o).toNat
  arena : Secure.ZeroArena s.external

structure Sending (root origin o s : X86.State σ) (ret : Nat) : Prop
    extends Caller root origin o s ret where
  here : At s Port.failure.top
  ready : Port.failure.ready s
  lt : Port.failure.used s < 5

theorem Caller.next (h : Caller root origin o s ret) (r : Port.Result env .failure s a b t bs) :
    Caller root origin o t ret := by
  obtain ⟨ch,same⟩ := r.unchanged rfl
  exact ⟨h.base,h.erase,h.returnTo,h.call,h.keep,(h.pending.next r).1,
    h.delta.then (ch.expand (Nat.zero_le _) (Nat.zero_le _)),h.page.move (fun x _ _ => same x),h.high,
    fun i lt => (same _).trans (h.arena i lt)⟩

end Failure

end JobChannel.HTTPS.Agent.ServiceElf.Code
