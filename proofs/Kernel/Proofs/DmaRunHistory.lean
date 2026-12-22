import Kernel.Proofs.DmaRunPassive
import Kernel.Proofs.DmaRunResult
import Kernel.Proofs.DmaRunDestroyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {s : TraceStates} {o : TraceEvents} {k : Nat} {w : InitialWorld}
  {cfg : Ena.Config} {d z : Ena.Device} {m : Ram} {i : Ena.Input}
  {ws : List DmaWrite} {fs : List ByteArray}
  {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {t : BusCpu}

def AdminOrigin (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop :=
  ∀ tail, (s k).nic.dev.ctrl.adminTail = some tail →
    ∃ cmd, Tx.owedDestroyAt KernelLinkMap.pinned s o k cmd

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminOrigin.waiting (origin : AdminOrigin (traceWith e sig b) (obsWith e sig b) k) :
    let a := steppedWith e sig b k
    Waiting a.nic.cfg a.nic.dev a.cpu.external := by
  change Waiting (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg
    (raiseSignal (sig k) (traceWith e sig b k)).nic.dev
    (raiseSignal (sig k) (traceWith e sig b k)).cpu.external
  rw [(raised_fields _ _).1,(raised_fields _ _).2.2.2.2.1]
  intro tail live
  obtain ⟨cmd,_,_,head,door,owed⟩ := origin tail live
  exact ⟨cmd,head,Option.some.inj (live.symm.trans door),owed⟩

def Unanswered (o : TraceEvents) (r k h : Nat) : Prop :=
  ∀ t, r ≤ t → t < k → ∀ x ∈ (o t).deviceJournal, ¬ Dma.within x (enaAcqBase + 64*h) 64

def NoOther (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop :=
  ∀ t < k, (s t).cpu.CPL = 3 → Dma.otherWrites (o t).deviceJournal = []

def AdminHistory (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop :=
  ∀ tail, (s k).nic.dev.ctrl.adminTail = some tail → ∃ cmd,
    Tx.owedDestroyAt KernelLinkMap.pinned s o k cmd ∧
    (∃ r < k, Tx.destroyCommand KernelLinkMap.pinned s o r cmd.index ∧
      Unanswered o r k cmd.index) ∧ NoOther s o k

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminHistory.origin (h : AdminHistory s o k) : AdminOrigin s o k := by
  intro tail live
  obtain ⟨cmd,owe,_⟩ := h tail live
  exact ⟨cmd,owe⟩

def EventHistory (s : TraceStates) (_o : TraceEvents) (k : Nat) : Prop :=
  let d := (s k).nic.dev
  d.ctrl.pendingEvents ≠ [] → d.ctrl.disabled = true ∧ EventBudget d

def PriorTx (o : TraceEvents) (k next : Nat) : Prop :=
  ∀ t < k, ∀ x ∈ (o t).deviceJournal, ∀ id p flag, x.cause = .txCq id p flag → p < next

structure History (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop where
  read : (s k).nic.dev.ctrl.readRequest = none
  groups : (s k).nic.dev.ctrl.groups = 0
  event : EventHistory s o k
  admin : AdminHistory s o k
  tx : PriorTx o k (s k).nic.dev.ctrl.txCompleted

structure UserHistory (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop where
  read : (s k).nic.dev.ctrl.readRequest = none
  muted : Muted (s k).nic.dev
  event : EventHistory s o k
  admin : AdminHistory s o k
  tx : PriorTx o k (s k).nic.dev.ctrl.txCompleted

omit [Kernel.Proofs.NetworkConfig] in
theorem History.userHistory (h : History s o k) : UserHistory s o k :=
  ⟨h.read,.inl h.groups,h.event,h.admin,h.tx⟩

theorem UserHistory.service (h : UserHistory (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b)
    (arm : let a := steppedWith e sig b k
           Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external)
    (hw : let x := traceWith e sig b k
          UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k))
    (bus : BusStep e (steppedWith e sig b k) t)
    (frame : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (traceWith e sig b k).cpu.external t.external.ram) :
    RunIngress.ServiceAt e (steppedWith e sig b k) := by
  let x := traceWith e sig b k
  let a := steppedWith e sig b k
  have nic : a.nic = x.nic := (raised_fields (sig k) x).1
  have ram : a.cpu.external = x.cpu.external := (raised_fields (sig k) x).2.2.2.2.1
  obtain ⟨dma,base⟩ := config hb sig k
  exact user_service (x := a) (w := w) bus dma base arm
    (by rw [nic]; exact h.read) (by rw [nic]; exact h.muted) h.admin.origin.waiting
    (by rw [nic,ram]; exact hw) (debt.raised (sig k)).readsTx (by rw [ram]; exact frame)

omit [Kernel.Proofs.NetworkConfig] in
theorem Returned.admin (h : Returned cfg d m i z ws)
    (dma : cfg.dma = c6iMetalLayout.nicDma)
    (nic : (s k).nic = ⟨cfg,d⟩) (ram : (s k).cpu.external = m)
    (history : AdminHistory s o k) (regs : d.ctrl.adminTail ≠ none → NicBar.AdminRegs cfg m) :
    Kernel.Proofs.Checked.Dma.adminReply KernelLinkMap.pinned s o k d z i ws := by
  rcases h with none | ⟨cmd,head,door,owed,ready,done,empty,addr,log⟩
  · exact .inl none
  have live : (s k).nic.dev.ctrl.adminTail = some (cmd.index+1) := by rw [nic]; exact door
  obtain ⟨active,owe,⟨r,lt,issued,past⟩,prior⟩ := history _ live
  have selected := owe.2.2.2.2
  rw [nic,ram] at selected
  obtain rfl := Option.some.inj (owed.symm.trans selected)
  right
  refine ⟨r,_,lt,issued,owe.1,head,door,ready,done,empty,addr,?_,prior,cmd,?_⟩
  · rw [Nat.mod_eq_of_lt (show cmd.index < 32 by cases cmd <;> decide)]
    exact past
  rw [nic,ram]
  exact ⟨dma,Service.bar_base cfg,rfl,owed,
    log.trans (destroyJournal_eq dma (regs (by simp [door])) head door owed ready)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Control.residual (h : Control cfg d m i z ws)
    (dev : (s k).nic.dev = d) (muted : Muted d)
    (history : EventHistory s o k) : Dma.aenqResidual d z i ws := by
  dsimp only [EventHistory] at history
  rw [dev] at history
  rcases h.event.result with none | ⟨ev,rest,old,_⟩
  · exact .inl none.2.2.2
  · have pend : d.ctrl.pendingEvents ≠ [] := by simp [old]
    obtain ⟨off,paid⟩ := history pend
    have groups := muted.resolve_right (fun cold => pend cold.2.1)
    exact h.event.residual off groups (h.disabled.trans off) (h.groups.trans groups) paid

theorem Discharged.tx (h : Discharged cfg d m z fs ws)
    (config : (s k).nic.cfg = cfg) (ram : (s k).cpu.external = m)
    (frames : (o k).txFrames = fs)
    (prior : PriorTx o k d.ctrl.txCompleted)
    (old : ∀ p id, d.checkedOwedTx cfg m = .fetched ⟨p,id⟩ →
      ∃ j f r, Tx.publication KernelLinkMap.pinned pin w s o j p id f ∧
        j < r ∧ r < k ∧ Tx.destroyCommand KernelLinkMap.pinned s o r 11 ∧
        Tx.nicOffline KernelLinkMap.pinned (s k) ∧ Tx.publishedCount o k = p+1 ∧
        Tx.emittedCount o k = p+1)
    (new : ∀ p id f, d.checkedOwedTx cfg m = .unfetched ⟨p,id⟩ f →
      ∃ j, Kernel.Proofs.Checked.Tx.owed KernelLinkMap.pinned s o j k p ∧
        Tx.publication KernelLinkMap.pinned pin w s o j p id f) :
    Kernel.Proofs.Checked.Dma.txCompletion KernelLinkMap.pinned pin w s o k d z ws := by
  rcases h with empty | ⟨id,flag,advance,drained,addr,tag,source⟩
  · exact .inl empty
  have fresh : ∀ t < k, ∀ x ∈ (o t).deviceJournal, ∀ a b,
      x.cause ≠ .txCq a d.ctrl.txCompleted b := by
    intro t lt x hx a b eq
    exact Nat.lt_irrefl _ (prior t lt x hx a _ b eq)
  right
  rcases source with ⟨pending,fetched⟩ | ⟨f,unfetched,tx⟩
  · obtain ⟨j,f,r,pub,jr,rk,destroy,offline,count,emit⟩ := old _ _ fetched
    refine ⟨j,_,id,f,r,flag,pub,jr,rk,destroy,offline,count,rfl,advance,drained,
      .inl ⟨pending,emit⟩,addr,tag,fresh,.inl ?_⟩
    rw [config,ram]
    exact fetched
  · obtain ⟨j,owe,pub⟩ := new _ _ _ unfetched
    obtain ⟨r,jr,rk,destroy⟩ := owe.2.2.2.2.1
    refine ⟨j,_,id,f,r,flag,pub,jr,rk,destroy,owe.2.1,owe.2.2.1,rfl,advance,drained,
      .inr ⟨owe,frames.trans tx⟩,addr,tag,fresh,.inr ?_⟩
    rw [config,ram]
    exact unfetched

end Kernel.Proofs.Direct.DmaRun
