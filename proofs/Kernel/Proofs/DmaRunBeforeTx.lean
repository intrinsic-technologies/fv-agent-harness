import Kernel.Proofs.DmaRunWatch
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.DmaRunPrepareWrites

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open RunService (Stores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {n : Nat} {safe : Prop}

structure BeforeTx (n : Nat) (safe : Prop) (d : Ena.Device) : Prop where
  count : d.ctrl.txCompleted = n
  pending : d.ctrl.adminTail.isSome = true → safe

def Watch (n : Nat) (safe : Prop) (s : Kernel.Proofs.Checked.Ena.Step cfg m) :=
  Stores (BeforeTx n safe) (fun w => Early w ∧ (safe → Above w)) s

namespace Watch

private theorem ctrl (h : Watch n safe s) (v : ControllerState)
    (count : v.txCompleted = s.nic.ctrl.txCompleted)
    (tail : v.adminTail = s.nic.ctrl.adminTail) : Watch n safe (withCtrl s v) :=
  ⟨⟨count.trans h.dev.count,by change v.adminTail.isSome = true → safe; rw [tail]; exact h.dev.pending⟩,
    h.log⟩

private theorem rx (h : Watch n safe s) (q : IoQueue) :
    Watch n safe (withQueue s false q) :=
  ⟨⟨h.dev.count,h.dev.pending⟩,h.log⟩

private theorem storeField (h : Watch n safe s) {a len : Nat} (v : Nat) (c : DmaCause)
    (kind : ∀ i p flag, c ≠ .txCq i p flag)
    (lo : 0x1603000 ≤ a) (hi : a + len ≤ 2^64) :
    Watch n safe (putField s a len v c) := by
  apply Stores.scalar h
  intro j hj b
  refine ⟨kind,fun _ => ?_⟩
  change 0x1603000 ≤ (BitVec.ofNat 64 (a+j)).toNat
  rw [addr_nat (by omega)]
  omega

theorem pending (h : Watch n safe s) (_dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (target : RxCqTarget s.nic) : Watch n safe (finishRx s i) := by
  simp only [finishRx]
  split
  · rename_i c q hc hq
    split
    · obtain ⟨base,depth⟩ := target c q hc hq
      dsimp only [writeRxCq]
      apply Watch.rx
      unfold ringEntry
      rw [base,depth]
      have cq : enaRxCqBase = 0x1605000 := rfl
      rw [cq]
      repeat' with_reducible apply Watch.storeField
      all_goals first | exact h.ctrl _ rfl rfl | (intro _ _ _ bad; cases bad) | omega
    · exact h
  · exact h

theorem repair (h : Watch n safe s) {off : Nat} (hi : off + 4 ≤ barSize) :
    Watch n safe (Service.Shadow.repair s off) := by
  unfold Service.Shadow.repair
  split
  · exact h
  · exact Stores.scalar h _ _ _ _ fun _ hj b =>
      ⟨fun _ _ _ eq => by contradiction,fun _ => bar_above cfg hi hj b⟩

private theorem tags_empty (tags : Stores (BeforeTx n safe) Early s) :
    Dma.txCompletionWrites s.journal = [] := by
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨c,a,v⟩ hx
  have no := tags.log _ (List.mem_reverse.mp hx)
  cases c <;> first | exact Bool.false_ne_true | exact False.elim (no _ _ _ rfl)

theorem eventTags (h : Watch n safe s) (i : Ena.Input) :
    Stores (BeforeTx n safe) Early (NicBar.eventSuffix s i) := by
  let a := NicBar.offerEvent s i
  have pre : Stores (BeforeTx n safe) Early a := by
    simp only [a,NicBar.offerEvent]
    repeat' split
    all_goals exact ⟨⟨h.dev.count,h.dev.pending⟩,fun w hw => (h.log w hw).1⟩
  change Stores _ _ (NicBar.sendEvent a i)
  dsimp only [NicBar.sendEvent]
  split
  · rename_i data _ _
    split
    · let c := a.nic.ctrl
      let ev := ByteArray.mk data
      let depth := regWord cfg a.ram Reg.aenqCaps 4 % 65536
      let dst := ringEntry (regWord cfg a.ram Reg.aenqBase 8) depth 64 c.produced
      let kind := DmaCause.aenq c.produced
      have first := pre.bytes dst (ev.extract 0 4) kind (by intro _ _ _ _ _ _ bad; cases bad)
      have second := first.bytes (dst+5) (ev.extract 5 64) kind
        (by intro _ _ _ _ _ _ bad; cases bad)
      have last := second.scalar (dst+4) 1 (field ev 4 1 / 2 * 2 + phase c.produced depth)
        kind (by intro _ _ _ _ _ _ bad; cases bad)
      exact ⟨⟨pre.dev.count,pre.dev.pending⟩,last.log⟩
    · exact pre
  · exact pre

end Watch

theorem Initial.admin (h : Initial n s) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (pending : TeardownPending s) : ∃ safe, Watch n safe (NicBar.adminPhase s i) := by
  have start : Watch n True s :=
    ⟨⟨h.dev.count,fun _ => trivial⟩,fun w hw => ⟨(h.log w hw).1,fun _ => (h.log w hw).2⟩⟩
  dsimp only [NicBar.adminPhase]
  split
  · rename_i tail live
    split
    · have clear : Accepted n (withCtrl s {s.nic.ctrl with adminTail := none}) :=
        ⟨⟨h.dev.count,rfl,h.dev.groups⟩,fun w hw => (h.log w hw).1⟩
      have admin := clear.notify i tail dma (pending tail live)
      exact ⟨False,⟨⟨admin.dev.count,by rw [admin.dev.empty]; intro e; contradiction⟩,
        fun w hw => ⟨admin.log w hw,False.elim⟩⟩⟩
    · exact ⟨True,start⟩
  · exact ⟨True,start⟩

theorem Initial.control (h : Initial n s) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (pending : TeardownPending s) (target : AenqTarget (NicBar.adminPhase s i)) :
    ∃ safe, Watch n safe (serviceControl s i) := by
  have rd : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,h.dev.read]
  rw [NicBar.control_split,rd]
  obtain ⟨safe,pre⟩ := h.admin i dma pending
  have tags := pre.eventTags i
  obtain ⟨xs,log,bound⟩ := event_writes _ i dma target
  refine ⟨safe,tags.dev,fun w hw => ⟨tags.log w hw,fun ok => ?_⟩⟩
  have atEnd : w ∈ (NicBar.eventSuffix (NicBar.adminPhase s i) i).journal :=
    List.mem_reverse.mpr hw
  rw [log] at atEnd
  rcases List.mem_append.mp atEnd with old | added
  · exact (pre.log w (List.mem_reverse.mp old)).2 ok
  · exact Nat.le_trans (by decide : 0x1603000 ≤ 0x1607000) (bound w added).1

theorem watch (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (read : d.ctrl.readRequest = none) (groups : d.ctrl.groups = 0) (head : 11 ≤ d.adminHead)
    (events : ∀ e ∈ barEvents cfg m, Door e) (pending : TeardownPending (captureStep cfg d m))
    (targets : PrepareTargets cfg d m i) :
    ∃ safe, Watch d.ctrl.txCompleted safe (prepareService cfg d m i (barEvents cfg m)) := by
  have start : Initial d.ctrl.txCompleted (captureStep cfg d m) := initial d read groups head events
  have rd : NicBar.readPhase (captureStep cfg d m) i = captureStep cfg d m := by
    simp only [NicBar.readPhase,start.dev.read]
  have target := targets.control.event
  rw [rd] at target
  obtain ⟨safe,control⟩ := start.control i dma pending target
  have ver := (control.pending dma i targets.rx).repair (off := Reg.ver) (by decide)
  have ctrlVer := ver.repair (off := Reg.ctrlVer) (by decide)
  have cap := ctrlVer.repair (off := Reg.caps) (by decide)
  have sts := cap.repair (off := Reg.devSts) (by decide)
  exact ⟨safe,sts.repair (off := Reg.acqTail) (by decide)⟩

theorem prepared_fields (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (read : d.ctrl.readRequest = none) (groups : d.ctrl.groups = 0) (head : 11 ≤ d.adminHead)
    (events : ∀ e ∈ barEvents cfg m, Door e) (pending : TeardownPending (captureStep cfg d m)) :
    let t := prepareService cfg d m i (barEvents cfg m)
    t.nic.ctrl.txCompleted = d.ctrl.txCompleted ∧ Dma.txCompletionWrites t.journal = [] := by
  let a := captureStep cfg d m
  let b := serviceControl a i
  let r := finishRx b i
  have start : Initial d.ctrl.txCompleted a := initial d read groups head events
  obtain ⟨safe,admin⟩ := start.admin i dma pending
  have ctrl : Stores (BeforeTx d.ctrl.txCompleted safe) Early b := by
    have rd : NicBar.readPhase a i = a := by simp only [NicBar.readPhase,start.dev.read]
    unfold b
    rw [NicBar.control_split,rd]
    exact admin.eventTags i
  have rx := finish_receive b i
  have count : r.nic.ctrl.txCompleted = b.nic.ctrl.txCompleted :=
    congrArg (fun x => x.ctrl.txCompleted) rx.dev.same
  have fix := repaired r [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]
  exact ⟨(congrArg (fun x => x.ctrl.txCompleted) fix.1).trans (count.trans ctrl.dev.count),
    fix.2.2.2.trans (rx.log.tx.trans (Watch.tags_empty ctrl))⟩

end Kernel.Proofs.Direct.DmaRun
