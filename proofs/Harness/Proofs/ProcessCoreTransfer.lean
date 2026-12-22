import Harness.Proofs.ProcessCoreHistoryVisit
import Harness.Proofs.ProcessCoreTransferPath
import Harness.Proofs.ProcessCoreTransferReply

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller
open JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Proofs.ProcessSlotTransport
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

namespace Transfer
variable {r : KernelRun} {k n i j m len : Nat} {s t origin : CPU} {d : Pipe}
  {x v : BitVec 64} {xs : Bytes}
  {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}

def Result (r : KernelRun) (k n : Nat) (origin : CPU) (d : Pipe) (i : Nat) (s : CPU) : Prop :=
  ∃ j z back payload, i ≤ j ∧ j ≤ n ∧
    (∀ left : List Signal, (back = false → left = []) → ∃ used : List Signal,
      Core.Visit (Pipes.processTape r k) origin d i s (used ++ left) j z left back payload) ∧
    ((j = n ∧ ReadsWrites r k n) ∨ (back = true ∧ Position r k n j z ∧ z.RIP = stackTop origin))

theorem Result.before (caller : CoreTransfer.Caller origin) (path : Path s t m)
    (more : Result r k n origin d i t) : Result r k n origin d i s := by
  induction path with
  | nil => exact more
  | cons step _ ih =>
    obtain ⟨user,pc⟩ := internalSafe caller step
    obtain ⟨j,z,back,payload,lo,hi,visits,stop⟩ := ih more
    refine ⟨j,z,back,payload,lo,hi,?_,stop⟩
    intro left allow
    obtain ⟨used,visit⟩ := visits left allow
    exact ⟨used,.cpu user pc step.step visit⟩

private theorem stopped (idle : Core.Unobserved (Pipes.processTape r k) i n)
    (history : ReadsWrites r k n) (stop : s.RIP = stackTop origin ∨ TrapPc s.RIP) :
    Result r k n origin d i s := by
  rcases stop with pc | pc
  · exact ⟨n,s,true,[],idle.1,Nat.le_refl _,fun left _ => ⟨[],.ret pc idle⟩,.inl ⟨rfl,history⟩⟩
  · refine ⟨n,s,false,[],idle.1,Nat.le_refl _,?_,.inl ⟨rfl,history⟩⟩
    intro left allow
    rw [allow rfl]
    exact ⟨[],.wait pc idle⟩

private theorem cut (caller : CoreTransfer.Caller origin) (block : Block origin d x len s)
    (idle : Core.Unobserved (Pipes.processTape r k) i n) (history : ReadsWrites r k n) :
    Result r k n origin d i s := by
  obtain ⟨t,m,path,stop⟩ := block
  apply Result.before caller path
  apply stopped idle history
  rcases stop with pc | ⟨_,_,_,req⟩
  · exact .inl pc
  · exact .inr req.trap.pc_is_call

private theorem reply (pc : TrapPc s.RIP) (resp : Core.Return d s t v xs)
    (lt : i < j) (contact : Core.Contact (Pipes.processTape r k) i j d xs)
    (more : Result r k n origin d j t) : Result r k n origin d i s := by
  obtain ⟨l,z,back,payload,lo,hi,visits,stop⟩ := more
  refine ⟨l,z,back,xs ++ payload,Nat.le_trans (Nat.le_of_lt lt) lo,hi,?_,stop⟩
  intro left allow
  obtain ⟨used,visit⟩ := visits left allow
  exact ⟨.reply v :: used,.reply pc resp contact visit⟩

theorem run (trace : Scheduled r k n) (transport : SlotTransportFor forms)
    (supported : Supported r forms) (caller : CoreTransfer.Caller origin)
    (bank : JobChannel.Broker.Linked.Binary.Bank origin 1 [v]) (dead : Compiled.incoming (stackTop origin) = 0)
    (sp : Window.Span Slot2.pages x.toNat len)
    (sep : d.writes = false → Virtual.Separate origin x len)
    (pos : Position r k n i s) (saved : Saved origin s) (block : Block origin d x len s)
    (fuel : Nat) (bound : n - i ≤ fuel) : Result r k n origin d i s := by
  induction fuel generalizing i s with
  | zero =>
    have eq : i = n := Nat.le_antisymm pos.hi (by omega)
    have history : ReadsWrites r k n := by rw [← eq]; exact pos.before
    exact cut caller block ⟨pos.hi,fun _ lo hi => False.elim (by omega)⟩ history
  | succ fuel ih =>
    obtain ⟨t,m,path,stop⟩ := block
    rcases follow trace transport supported caller bank dead pos saved path with
      done | ⟨j,idle,z⟩
    · exact cut (x := x) (len := len) caller ⟨t,m,path,stop⟩
        (done.unobserved trace (.inr pos.user) (Nat.le_refl _)) (pos.before.silent done)
    apply Result.before caller path
    have gap := idle.unobserved trace (.inr pos.user) z.hi
    rcases stop with pc | ⟨pre,b,size,req⟩
    · exact ⟨j,t,true,[],idle.1,z.hi,fun left _ => ⟨[],.ret pc gap⟩,.inr ⟨rfl,z,pc⟩⟩
    have span : Window.Span Slot2.pages x.toNat (pre.length + b.length) := by rw [size]; exact sp
    have apart : d.writes = false → Virtual.Separate origin x (pre.length + b.length) := by
      rw [size]; exact sep
    rcases z.exchangeHistory trace req span apart with
      ⟨quiet,history⟩ | ⟨l,u,word,raw,lt,hi,contact,resp,last⟩
    · exact stopped (blank_join gap quiet) history (.inr req.trap.pc_is_call)
    apply reply req.trap.pc_is_call resp (Nat.lt_of_le_of_lt idle.1 lt) (contact_prepend gap contact)
    obtain ⟨next,frame,ip⟩ := after_reply caller req span apart resp
    rw [size] at next
    rcases last with ⟨eq,history⟩ | resumed
    · exact cut caller next ⟨hi,fun _ lo upper => False.elim (by omega)⟩ history
    · have before := idle.1
      exact ih resumed (Saved.resumed frame ip) next (by omega)

end Transfer

theorem transferHistories : ControllerTransferHistories := by
  intro r k n ed forms trace transport supported i off ret caller a d x data pos inv sp sep flags
  have block := Transfer.block_of_script (inv.checked []).plain rfl
  rw [List.length_nil,Nat.zero_add] at block
  have dead : Compiled.incoming (stackTop a) = 0 := by rw [inv.enter.bank.top]; exact flags
  have start : a.RIP = CoreTransfer.pc 0 := inv.enter.rip
  obtain ⟨j,z,back,payload,lo,hi,visits,last⟩ :=
    Transfer.run trace transport supported inv.caller inv.enter.bank dead sp sep pos
      (Transfer.Saved.start start) block n (Nat.sub_le _ _)
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst j
    rcases last with ⟨cut,history⟩ | ⟨_,resumed,pc⟩
    · exact .inl ⟨⟨hi,fun _ low upper => False.elim (by omega)⟩,history⟩
    · have same := pos.matched.ip.symm.trans resumed.matched.ip
      exact (inv.caller.1 0 (by decide) (start.symm.trans (same.trans pc))).elim
  refine .inr ⟨j,z,back,payload,lt,hi,visits,?_⟩
  exact last.imp_right fun h => ⟨h.1,h.2.1⟩

theorem transferVisits : ControllerTransfers := by
  intro r k n ed forms trace transport supported
  exact @TransferVisitsWith.forget r k n ed (ReadsWrites r k n)
    (@transferHistories r k n ed (@forms) trace transport supported)

end JobChannel.HTTPS.Agent.ProcessCore
