import Kernel.Proofs.DmaRunDebt
import Kernel.Proofs.DmaRunAcq
import Kernel.Proofs.DmaRunTeardownWire
import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.EgressRunTxProgrammed
import Kernel.Proofs.DmaRunRxReady

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}

structure EventHeld (d z : Ena.Device) : Prop where
  groups : z.ctrl.groups = d.ctrl.groups
  disabled : z.ctrl.disabled = d.ctrl.disabled
  pending : z.ctrl.pendingEvents = d.ctrl.pendingEvents
  produced : z.ctrl.produced = d.ctrl.produced
  credits : z.ctrl.credits = d.ctrl.credits
  link : z.ctrl.link = d.ctrl.link

theorem EventHeld.refl (d : Ena.Device) : EventHeld d d := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure AdminHeld (d z : Ena.Device) : Prop where
  held : TxHeld d z
  event : EventHeld d z
  read : z.ctrl.readRequest = d.ctrl.readRequest
  tail : z.ctrl.adminTail = d.ctrl.adminTail
  resetting : z.resetting = d.resetting
  rss : z.ctrl.rss = d.ctrl.rss
  queue : (∀ q, d.tx = some q → q.cqBase = enaTxCqBase ∧ q.depth = 256) →
    ∀ q, z.tx = some q → q.cqBase = enaTxCqBase ∧ q.depth = 256
  latch : z.ctrl.txCqBase = d.ctrl.txCqBase ∧ z.ctrl.txDepth = d.ctrl.txDepth
  stopped : (d.ctrl.txSqDestroyed = true → d.ctrl.txTail = none) →
    z.ctrl.txSqDestroyed = true → z.ctrl.txTail = none
  rx : (∀ q, d.rx = some q → q.cqId = 1) →
    z.rx = d.rx ∧ z.ctrl.pendingRx = d.ctrl.pendingRx ∧
      z.ctrl.rxBacklog = d.ctrl.rxBacklog ∧ z.ctrl.rxPool = d.ctrl.rxPool

theorem AdminHeld.refl (d : Ena.Device) : AdminHeld d d :=
  ⟨.refl d,.refl d,rfl,rfl,rfl,rfl,id,⟨rfl,rfl⟩,id,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem AdminHeld.geometry (h : AdminHeld d z) (tx : TxGeometry d)
    (latch : d.ctrl.txPending ≠ [] → d.ctrl.txCqBase = enaTxCqBase ∧ d.ctrl.txDepth = 256) :
    TxGeometry z := by
  refine ⟨h.queue tx.queue,fun _ pending => ?_⟩
  rw [h.held.pending] at pending
  rw [h.latch.1,h.latch.2]
  exact latch pending

theorem AdminHeld.receiver (h : AdminHeld d z) (ready : RxReady d) : RxReady z := by
  obtain ⟨queue,pending,backlog,pool⟩ := h.rx ready.cqId
  refine ⟨ready.toProgrammed.keep pool queue,?_,?_⟩
  · rw [pending,backlog]
    exact ready.ids
  · rw [queue]
    exact ready.cqId

private structure Update (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  dev : AdminHeld s.nic t.nic
  log : t.journal = s.journal
  tx : t.txFrames = s.txFrames

private theorem Update.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Update s s := ⟨.refl _,rfl,rfl⟩

private theorem choose {p : Prop} [Decidable p] {a b : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (x : Update s a.1) (y : Update s b.1) :
    Update s (if p then a else b).1 := by split <;> assumption

private theorem destroy_sq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray)
    (idx : field cmd 4 2 = 0) (dir : field cmd 6 1 = 32) :
    Update s (destroySq s cmd).1 := by
  simp [destroySq,Id.run,pure,dir,idx,queue]
  split
  · rename_i q hq
    split
    · exact .refl _
    · refine ⟨⟨⟨rfl,rfl,fun _ h => by cases h⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
        ?_,⟨rfl,rfl⟩,fun _ _ => rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
      intro layout j eq
      change some {q with sqBase := none} = some j at eq
      cases Option.some.inj eq
      exact layout q hq
  · exact .refl _

private theorem destroy_cq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray)
    (idx : field cmd 4 2 = 0) (gone : s.nic.ctrl.txTail = none) :
    Update s (destroyCq s cmd).1 := by
  simp only [destroyCq,Id.run,pure,idx]
  split
  rename_i q hq
  split
  · split
    · refine ⟨⟨⟨rfl,rfl,fun _ h => by cases h⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
        ?_,⟨rfl,rfl⟩,fun _ _ => rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
      intro layout j eq
      change some {q with cqLive := false} = some j at eq
      cases Option.some.inj eq
      exact layout q hq
    · refine ⟨⟨⟨rfl,rfl,?_⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
        (fun _ _ h => by cases h),⟨rfl,rfl⟩,id,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
      intro tail eq
      change s.nic.ctrl.txTail = some tail at eq
      rw [gone] at eq
      contradiction
  all_goals
    split
    rename_i q hq
    split
    · rename_i live
      have no : ¬ ∀ j, s.nic.rx = some j → j.cqId = 1 := by
        intro ids
        rw [ids q hq] at live
        contradiction
      split <;> exact ⟨⟨⟨rfl,rfl,fun _ h => ⟨h,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
        id,⟨rfl,rfl⟩,id,fun ids => (no ids).elim⟩,rfl,rfl⟩
  all_goals
    split
    · exact ⟨⟨⟨rfl,rfl,fun _ h => ⟨h,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
        id,⟨rfl,rfl⟩,id,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
    · exact .refl _

private theorem destroy_operation (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat)
    {c : DestroyCommand} (fields : DestroyFields c cmd) (gone : c = .cq → s.nic.ctrl.txTail = none) :
    Update s (adminCommand s cmd out).1 := by
  cases c
  · obtain ⟨op,idx,dir⟩ := fields
    simp only [adminCommand,op]
    exact destroy_sq s cmd idx dir
  · obtain ⟨op,idx⟩ := fields
    simp only [adminCommand,op]
    exact destroy_cq s cmd idx (gone rfl)

private theorem Update.failed (r : Update s t) (p : Bool) :
    Update s (if p then withCtrl t {t.nic.ctrl with failed := true} else t) := by
  split
  · exact ⟨⟨⟨r.dev.held.pending,r.dev.held.count,r.dev.held.tail⟩,
      ⟨r.dev.event.groups,r.dev.event.disabled,r.dev.event.pending,r.dev.event.produced,
        r.dev.event.credits,r.dev.event.link⟩,r.dev.read,r.dev.tail,r.dev.resetting,r.dev.rss,
      r.dev.queue,r.dev.latch,r.dev.stopped,r.dev.rx⟩,r.log,r.tx⟩
  · exact r

structure Reply (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  dev : AdminHeld s.nic t.nic
  tx : t.txFrames = s.txFrames
  head : t.nic.adminHead = s.nic.adminHead + 1
  log : Burst s t .other (Dma.adminAddresses s.nic.adminHead (i.adminExtended != 0))

private theorem publish (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (lt : s.nic.adminHead < 32)
    (id code owner : Nat) (v : Kernel.Proofs.Checked.Ena.Step cfg m)
    (edit : Update (putField s (enaAcqBase + 64*s.nic.adminHead + 4) 60 0) v) :
    Reply s i (acqReply v (enaAcqBase + 64*s.nic.adminHead) s.nic.adminHead id code owner
      i.adminExtended) := by
  let out := enaAcqBase + 64*s.nic.adminHead
  have lo : 0x1602000 ≤ out := Nat.le_add_right _ _
  have hi : out + 64 ≤ 0x1602800 := by
    change 0x1602000 + 64*s.nic.adminHead + 64 ≤ 0x1602800
    omega
  have zero := stored_field s (a := out+4) (n := 60) 0 .other
    (fun j hj => target dma (by omega))
  have before : Burst s v .other (cleared out) := by
    obtain ⟨ws,log,addr,cause⟩ := zero.log
    exact ⟨ws,edit.log.trans log,addr,cause⟩
  have dev : AdminHeld s.nic v.nic := by rw [← zero.nic]; exact edit.dev
  obtain ⟨log,nic,tx⟩ := acq_reply dma lt id code owner i.adminExtended before
  refine ⟨?_,tx.trans (edit.tx.trans zero.tx),by rw [nic],log⟩
  rw [nic]
  exact ⟨⟨dev.held.pending,dev.held.count,dev.held.tail⟩,
    ⟨dev.event.groups,dev.event.disabled,dev.event.pending,dev.event.produced,
     dev.event.credits,dev.event.link⟩,dev.read,dev.tail,dev.resetting,dev.rss,
    dev.queue,dev.latch,dev.stopped,dev.rx⟩

theorem teardown_one (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    {tail : Nat} (request : TeardownAt s tail) :
    Upon (Reply s i) (adminOne i enaAqBase enaAcqBase 32 32 s) := by
  obtain ⟨c,cmd,head,_,rd,fields,gone⟩ := request.entry
  have lt : s.nic.adminHead < 32 := by rw [head]; cases c <;> decide
  let out := enaAcqBase + 64*s.nic.adminHead
  have addr : ringEntry enaAcqBase 32 64 s.nic.adminHead = out := by
    unfold ringEntry out
    rw [Nat.mod_eq_of_lt lt,Nat.mul_comm _ 64]
  simp only [adminOne,addr]
  apply Upon.checked
  intro _
  apply Upon.input
  intro wire hit
  rw [head,rd] at hit
  cases Option.some.inj hit
  let a := putField s (out+4) 60 0
  have op := destroy_operation a cmd out fields (by
    dsimp only [a]
    rw [RunService.field_nic]
    exact gone)
  have result := choose (p := (i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (a := (a,i.adminError.toNat)) (.refl _) op
  apply Upon.some
  apply publish s i dma lt
  exact result.failed _

theorem teardown (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (request : TeardownAt s tail) :
    let t := adminNotify i s tail
    t = s ∨ Reply s i t := by
  rw [request.notify i dma]
  exact ((teardown_one s i dma request).mono
    (R := fun t => t = s ∨ Reply s i t) (fun _ reply => .inr reply)).getD (.inl rfl)

theorem teardown_held (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (request : TeardownAt s tail) :
    AdminHeld s.nic (adminNotify i s tail).nic := by
  rcases teardown s i tail dma request with unchanged | reply
  · rw [unchanged]
    exact .refl _
  · exact reply.dev

end Kernel.Proofs.Direct.DmaRun
