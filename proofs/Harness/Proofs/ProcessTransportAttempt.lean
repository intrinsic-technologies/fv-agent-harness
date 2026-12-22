import Harness.Proofs.ProcessTransportCheck
import Harness.Proofs.ProcessTransportRetry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u a b : X86.State σ} {n : Nat} {vs : List Word} {f : ByteArray}

def txTarget (ret len : Word) (count : Nat) : Nat :=
  if ret = len then 0x722 else if count < 1000000 ∧ ret = -11 then 0x6d6 else 0x709

theorem TxFrame.issued [StackModel σ] [Separate σ] (q : TxFrame s t 0x6e4 n vs f) :
    ∃ a, TxIssue t a (n+6) [] ∧ At a 0xef3 ∧ gpr a 0 = 34 ∧ gpr a 7 = txf ∧
      (gpr a 6).toNat = f.size ∧ Resident a.external txf f.data.toList := by
  obtain ⟨a,j⟩ := txIssue (n := n+6) q.frame
  exact ⟨a,j,j.packet q.wire⟩

theorem TxFrame.attempt [StackModel σ] [Separate σ] {env : Secure.Environment σ}
    (q : TxFrame s t 0x6e4 n vs f) (issue : TxIssue t a (n+6) [])
    (edge : env.syscall a b) (ready : ReadyToStep b) (ip : b.RIP = pcAt 0xef5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b) (memory : Binary.Change a b 0 0) :
    ∃ u, CertWalk b u ∧
      TxFrame s u (txTarget (gpr b 0) (gpr a 6) (dword t 3).toNat) n vs f ∧
      gpr u 0 = gpr b 0 ∧
      Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat ∧
      (gpr b 0 ≠ gpr a 6 → gpr b 0 = -11 → (dword t 3).toNat < 1000000 →
        (dword u 3).toNat = (dword t 3).toNat + 1) := by
  obtain ⟨v,r⟩ := issue.resume q.frame edge ready ip sp saved memory
  have d : Binary.Change t v ((stackPtr t).toNat-64) (stackPtr t).toNat :=
    r.delta.expand (by omega) (Nat.le_refl _)
  have pv : At v 0x6f4 := ⟨r.frame.mapped,r.frame.ready,r.frame.wide,r.frame.rip⟩
  have cv := q.next pv r.sp (r.saved 5 (by decide)) (r.saved 15 (by decide))
    (r.saved 14 (by decide)) d
  obtain ⟨x,px,gx⟩ := txResult pv
  have len : gpr v 14 = gpr a 6 := (r.saved 14 (by decide)).trans issue.length.symm
  rw [r.result,len] at px
  have dx : Binary.Change t x ((stackPtr t).toNat-64) (stackPtr t).toNat :=
    d.then (.still px.mem)
  have ans : gpr x 0 = gpr b 0 := (congrFun gx 0).trans r.result
  unfold txTarget
  by_cases ok : gpr b 0 = gpr a 6
  · rw [ite_eq_left ok] at px ⊢
    exact ⟨x,r.cert.join px.walk,cv.same px gx,ans,dx,fun ne => False.elim (ne ok)⟩
  rw [ite_eq_right ok] at px ⊢
  have cx := cv.same px gx
  have count : dword x 3 = dword t 3 := by unfold dword; rw [gx,r.saved 3 (by decide)]
  obtain ⟨u,pu,keep,inc⟩ := failedTx px.toAt
  rw [count,ans] at pu inc
  exact ⟨u,(r.cert.join px.walk).join pu.walk,
    cx.next pu.toAt (keep 4 (by decide)) (keep 5 (by decide)) (keep 15 (by decide))
      (keep 14 (by decide)) (.still pu.mem),
    (keep 0 (by decide)).trans ans,dx.then (.still pu.mem),fun _ => inc⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
