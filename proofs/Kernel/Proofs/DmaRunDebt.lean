import Kernel.Proofs.DmaRunRead
import Kernel.Proofs.DmaRunTxCq
import Kernel.Proofs.DmaRunFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {d x z : Ena.Device} {tail id : Nat}
  {q : IoQueue} {f : ByteArray}

structure TxHeld (d z : Ena.Device) : Prop where
  pending : z.ctrl.txPending = d.ctrl.txPending
  count : z.ctrl.txCompleted = d.ctrl.txCompleted
  tail : ∀ t, z.ctrl.txTail = some t → d.ctrl.txTail = some t ∧ z.tx = d.tx

omit [Kernel.Proofs.NetworkConfig] in
theorem TxHeld.refl (d : Ena.Device) : TxHeld d d :=
  ⟨rfl,rfl,fun _ h => ⟨h,rfl⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem TxHeld.trans (a : TxHeld d x) (b : TxHeld x z) : TxHeld d z := by
  refine ⟨b.pending.trans a.pending,b.count.trans a.count,?_⟩
  intro t ht
  obtain ⟨mid,eq⟩ := b.tail t ht
  exact ⟨(a.tail t mid).1,eq.trans (a.tail t mid).2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem RxFrame.held (h : RxFrame d z) : TxHeld d z :=
  ⟨congrArg (fun v => v.ctrl.txPending) h.same,congrArg (fun v => v.ctrl.txCompleted) h.same,
    fun _ ht => ⟨(congrArg (fun v => v.ctrl.txTail) h.same).symm.trans ht,
      by have same := congrArg Ena.Device.tx h.same; exact same⟩⟩

def KeepsTx (cfg : Ena.Config) (d : Ena.Device) (m n : Ram) : Prop :=
  ∀ p id f, d.checkedOwedTx cfg m = .unfetched ⟨p,id⟩ f →
    id < 32 ∧ f.size ≤ 2048 ∧ Frame (TxBytes p id f.size) m n

omit [Kernel.Proofs.NetworkConfig] in
theorem keeps_self (sources : EgressRun.TxSources cfg d m) : KeepsTx cfg d m m := by
  intro p j frame owed
  obtain ⟨_,bound,size⟩ := sources _ _ _ owed
  exact ⟨bound,size,.refl _⟩

theorem keep_change {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat}
    (change : DmaChange w e sig b k (steppedWith e sig b k) n)
    (debt : ∀ p id f,
      let a := steppedWith e sig b k
      a.nic.dev.checkedOwedTx a.nic.cfg a.cpu.external = .unfetched ⟨p,id⟩ f →
      ∃ j, Kernel.Proofs.Checked.Tx.owed KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) j k p ∧
        Tx.publication KernelLinkMap.pinned pin w
          (traceWith e sig b) (obsWith e sig b) j p id f) :
    let a := steppedWith e sig b k
    KeepsTx a.nic.cfg a.nic.dev a.cpu.external n := by
  intro a p id f h
  obtain ⟨j,owe,pub⟩ := debt p id f h
  have zero : id = 0 := pub.2.2.2.2.2.1
  have len : f.size ≤ 1514 := pub.2.2.2.2.2.2.1
  exact ⟨by omega,by omega,tx_change change owe pub⟩

def Fetched (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop :=
  d.ctrl.txPending = [] ∨
  ∃ id, d.ctrl.txPending = [id] ∧ d.checkedOwedTx cfg m = .fetched ⟨d.ctrl.txCompleted,id⟩

structure Unfetched (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (tail : Nat)
    (q : IoQueue) (id : Nat) (f : ByteArray) : Prop where
  queue : d.tx = some q
  count : advance q.head tail q.depth = some 1
  empty : d.ctrl.txPending = []
  producer : q.head = d.ctrl.txCompleted
  read : readTx cfg d m q = some (id,f)
  owed : d.checkedOwedTx cfg m = .unfetched ⟨q.head,id⟩ f

private def classified (d : Ena.Device) : TxOwed :=
  match d.ctrl.txPending with
  | [] => .idle
  | [id] => if id < 32 then .fetched ⟨d.ctrl.txCompleted,id⟩ else .invalid
  | _ => .invalid

omit [Kernel.Proofs.NetworkConfig] in
private theorem pending_only (valid : d.checkedOwedTx cfg m ≠ .invalid)
    (eq : d.checkedOwedTx cfg m = classified d) : Fetched cfg d m := by
  unfold classified at eq
  split at eq
  · exact .inl (by assumption)
  · rename_i id ids
    split at eq
    · exact .inr ⟨id,ids,eq⟩
    · exact False.elim (valid eq)
  · exact False.elim (valid eq)

omit [Kernel.Proofs.NetworkConfig] in
theorem debt_at_tail (valid : d.checkedOwedTx cfg m ≠ .invalid) (live : d.ctrl.txTail = some tail) :
    (Fetched cfg d m ∧ ∃ q, d.tx = some q ∧ advance q.head tail q.depth = some 0) ∨
    ∃ q id f, Unfetched cfg d m tail q id f := by
  generalize eq : d.checkedOwedTx cfg m = status at valid
  have inspect := eq.symm
  simp only [Device.checkedOwedTx,Id.run,pure,live] at inspect
  split at inspect
  · rename_i q hq
    split at inspect
    · rename_i n hn
      split at inspect
      · split at inspect
        · exact False.elim (valid inspect)
        · rename_i guard
          simp only [Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true,not_or] at guard
          split at inspect
          · rename_i id f hit
            have one : n = 1 := Classical.byContradiction guard.1.1.1
            have empty : d.ctrl.txPending = [] := by
              cases h : d.ctrl.txPending with
              | nil => rfl
              | cons => simp [h] at guard
            exact .inr ⟨q,id,f,hq,one ▸ hn,empty,Classical.byContradiction guard.1.2,hit,eq.trans inspect⟩
          · exact False.elim (valid inspect)
      · rename_i nz
        have zero : n = 0 := by simpa using nz
        have debt : Fetched cfg d m :=
          pending_only (fun bad => valid (eq.symm.trans bad)) (eq.trans inspect)
        exact .inl ⟨debt,q,hq,zero ▸ hn⟩
    · exact False.elim (valid inspect)
  · exact False.elim (valid inspect)

omit [Kernel.Proofs.NetworkConfig] in
theorem pending_or_fetched (valid : d.checkedOwedTx cfg m ≠ .invalid) : Fetched cfg d m := by
  cases live : d.ctrl.txTail with
  | none =>
    apply pending_only valid
    simp only [Device.checkedOwedTx,Id.run,pure,live,classified]
    rcases d.ctrl.txPending with _ | ⟨_,_ | _⟩ <;> rfl
  | some t =>
    rcases debt_at_tail valid live with h | ⟨_,_,_,u⟩
    · exact h.1
    · exact .inl u.empty

omit [Kernel.Proofs.NetworkConfig] in
theorem Unfetched.sq (h : Unfetched cfg d m tail q id f) : q.sqBase.isNone = false := by
  have read := h.read
  unfold readTx at read
  obtain ⟨base,hb,_⟩ := RxPost.selected read
  rw [hb]
  rfl

end Kernel.Proofs.Direct.DmaRun
