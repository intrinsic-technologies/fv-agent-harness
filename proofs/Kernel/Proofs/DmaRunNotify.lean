import Kernel.Proofs.DmaRunAdmin
import Kernel.Proofs.DmaRunServiceTargets
import Kernel.Proofs.DmaRunUserReady

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open NicBar (readPhase adminPhase)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {i : Ena.Input} {ws : List DmaWrite}

def Waiting (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop :=
  ∀ tail, d.ctrl.adminTail = some tail → ∃ cmd : DestroyCommand,
    d.adminHead = cmd.index ∧ tail = cmd.index + 1 ∧ d.owedDestroy cfg m = some cmd

def Muted (d : Ena.Device) : Prop :=
  d.ctrl.groups = 0 ∨ (d.ctrl.aenqConfigured = false ∧ d.ctrl.pendingEvents = [] ∧
    d.ctrl.adminTail = none)

def Returned (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (z : Ena.Device) (ws : List DmaWrite) : Prop :=
  Dma.otherWrites ws = [] ∨ ∃ cmd : DestroyCommand,
    d.adminHead = cmd.index ∧ d.ctrl.adminTail = some (cmd.index + 1) ∧
    d.owedDestroy cfg m = some cmd ∧ i.adminReady = true ∧ z.adminHead = cmd.index + 1 ∧
    z.ctrl.adminTail = none ∧
    (Dma.otherWrites ws).map (fun x => x.addr.toNat) =
      Dma.adminAddresses cmd.index (i.adminExtended != 0) ∧
    Dma.otherWrites ws = d.checkedDestroyJournal cfg m i

structure Notified (d : Ena.Device) (i : Ena.Input) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  held : TxHeld d s.nic
  stopped : (d.ctrl.txSqDestroyed = true → d.ctrl.txTail = none) →
    s.nic.ctrl.txSqDestroyed = true → s.nic.ctrl.txTail = none
  events : EventHeld d s.nic
  geometry : TxGeometry s.nic
  receiver : RxReady s.nic
  tx : s.txFrames = []
  noTx : Dma.txCompletionWrites s.journal = []
  noEvent : Dma.aenqWrites s.journal = []
  other : Returned cfg d m i s.nic s.journal

theorem Notified.start (i : Ena.Input) (hw : UserReady cfg d m) :
    Notified d i (beginStep cfg d m) :=
  ⟨.refl _,id,.refl _,hw.tx,hw.rx,rfl,rfl,rfl,.inl rfl⟩

private theorem classified {xs : List Nat} (burst : Burst s t .other xs)
    (empty : s.journal = []) :
    Dma.txCompletionWrites t.journal = [] ∧ Dma.aenqWrites t.journal = [] ∧
    Dma.otherWrites t.journal = t.journal ∧ t.journal.map (fun x => x.addr.toNat) = xs := by
  obtain ⟨vs,eq,addr,tag⟩ := burst
  rw [eq,empty,List.nil_append]
  refine ⟨?_,?_,?_,addr⟩
  · apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [tag x hx]
    exact Bool.false_ne_true
  · apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [tag x hx]
    exact Bool.false_ne_true
  · apply List.filter_eq_self.mpr
    intro x hx
    rw [tag x hx]
    rfl

theorem notified (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (hw : UserReady cfg d m)
    (wait : Waiting cfg d m) {tail : Nat}
    (live : d.ctrl.adminTail = some tail) (ready : i.adminReady = true) :
    let a := withCtrl (beginStep cfg d m) {d.ctrl with adminTail := none}
    Notified d i (adminNotify i a tail) := by
  let a := withCtrl (beginStep cfg d m) {d.ctrl with adminTail := none}
  obtain ⟨cmd,head,rfl,owed⟩ := wait tail live
  have live' : d.ctrl.adminTail ≠ none := by simp [live]
  have request : TeardownAt a (cmd.index+1) :=
    TeardownAt.ofOwed (beginStep cfg d m) dma (hw.admin live') head rfl owed (hw.stopped live')
  have txq : TxGeometry a.nic := ⟨hw.tx.queue,hw.tx.saved⟩
  have rxq : RxReady a.nic := ⟨⟨hw.rx.wires,hw.rx.queue⟩,hw.rx.ids,hw.rx.cqId⟩
  let t := adminNotify i a (cmd.index + 1)
  change Notified d i t
  have before : TxHeld d a.nic := ⟨rfl,rfl,fun _ h => ⟨h,rfl⟩⟩
  have stable : EventHeld d a.nic := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rcases teardown a i (cmd.index + 1) dma request with same | reply
  · change t = a at same
    rw [same]
    exact ⟨before,id,stable,txq,rxq,rfl,rfl,rfl,.inl rfl⟩
  · obtain ⟨tx,ev,all,addr⟩ := classified reply.log rfl
    have evt := reply.dev.event
    refine ⟨before.trans reply.dev.held,reply.dev.stopped,⟨evt.groups,evt.disabled,evt.pending,evt.produced,
      evt.credits,evt.link⟩,reply.dev.geometry txq hw.latch,reply.dev.receiver rxq,
      reply.tx,tx,ev,.inr ⟨cmd,head,live,owed,ready,
      reply.head.trans (congrArg Nat.succ head),reply.dev.tail,?_,?_⟩⟩
    · rw [all,addr]
      exact congrArg (fun k => Dma.adminAddresses k (i.adminExtended != 0)) head
    · rw [all,Device.checkedDestroyJournal,owed,ready]
      rfl

theorem control_cut (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (read : d.ctrl.readRequest = none) (muted : Muted d)
    (wait : Waiting cfg d m) (hw : UserReady cfg d m) :
    let s := beginStep cfg d m
    let u := adminPhase s i
    ControlTargets s i ∧ Notified d i u ∧ EventPhase u (serviceControl s i) i := by
  let s := beginStep cfg d m
  let u := adminPhase s i
  have rd : readPhase s i = s := by
    have no : s.nic.ctrl.readRequest = none := read
    simp only [readPhase,no]
  have acq : AcqTarget s := by
    by_cases empty : d.ctrl.adminTail = none
    · exact .inl empty
    · have regs := hw.admin empty
      exact .inr ⟨regs.acq,by change regWord cfg m Reg.acqCaps 4 % 65536 = 32; rw [regs.acqCaps]⟩
  have done : Notified d i u := by
    dsimp only [u,adminPhase]
    split
    · rename_i tail live
      split
      · exact notified i dma hw wait live (by assumption)
      · exact .start i hw
    · exact .start i hw
  have off : u.nic.ctrl.groups = 0 ∨ u.nic.ctrl.aenqConfigured = false := by
    rcases muted with groups | ⟨cold,_,empty⟩
    · exact .inl (done.events.groups.trans groups)
    · have idle : s.nic.ctrl.adminTail = none := empty
      right
      simp only [u,adminPhase,idle]
      exact cold
  have addr : AenqTarget u := by
    by_cases clear : d.ctrl.pendingEvents = []
    · exact .inr ⟨done.events.pending.trans clear,off⟩
    · exact .inl ((hw.event clear).beforeService
        ((acq_writes s i acq).bar (by intro a ha; omega)))
  refine ⟨⟨.inl read,by rw [rd]; exact acq,by rw [rd]; exact addr⟩,done,?_⟩
  rw [NicBar.control_split,rd,NicBar.eventSuffix,NicBar.offerEvent_disabled _ _ off]
  rcases addr with regs | ⟨empty,_⟩
  · exact send_event u i dma regs
  · left
    change NicBar.sendEvent u i = u
    simp only [NicBar.sendEvent,empty]

theorem user_targets (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (quiet : barEvents cfg m = []) (read : d.ctrl.readRequest = none) (muted : Muted d)
    (wait : Waiting cfg d m) (hw : UserReady cfg d m) :
    ServiceTargets cfg d m i := by
  let s := beginStep cfg d m
  let u := adminPhase s i
  obtain ⟨targets,done,event⟩ := control_cut i dma read muted wait hw
  have geom : TxGeometry (serviceControl s i).nic ∧ RxPost.Programmed (serviceControl s i).nic := by
    change EventPhase u (serviceControl s i) i at event
    rcases event with same | ⟨_,_,_,_,_,_,eq,_⟩
    · rw [same]
      exact ⟨done.geometry,done.receiver.toProgrammed⟩
    · rw [eq]
      exact ⟨⟨done.geometry.queue,done.geometry.saved⟩,
        done.receiver.toProgrammed.keep rfl rfl⟩
  have capture : captureStep cfg d m = s := by simp only [s,captureStep,quiet,List.foldl_nil]
  apply ServiceTargets.ofControl dma
  · rw [capture]
    exact targets
  · rw [capture]
    exact geom.1
  · rw [capture]
    exact geom.2

end Kernel.Proofs.Direct.DmaRun
