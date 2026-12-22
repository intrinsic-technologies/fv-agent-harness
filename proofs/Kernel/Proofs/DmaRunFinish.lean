import Kernel.Proofs.DmaRunEvent
import Kernel.Proofs.RxPost
import Kernel.Proofs.ServiceTailActive

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}
  {d z y : Ena.Device} {i : Ena.Input} {ws vs : List DmaWrite}

def core (d : Ena.Device) : Ena.Device :=
  {d with rx := none, ctrl := {d.ctrl with pendingRx := none, rxBacklog := [], rxPool := []}}

structure RxFrame (d z : Ena.Device) : Prop where
  same : core z = core d
  queue : ∀ q, d.rx = some q → ∃ head, z.rx = some {q with head}

theorem RxFrame.refl (d : Ena.Device) : RxFrame d d :=
  ⟨rfl,fun q h => ⟨q.head,h⟩⟩

theorem RxFrame.trans (a : RxFrame d z) (b : RxFrame z y) : RxFrame d y := by
  refine ⟨b.same.trans a.same,?_⟩
  intro q hq
  obtain ⟨j,hj⟩ := a.queue q hq
  exact b.queue {q with head := j} hj

theorem BootIdle.frame (idle : BootIdle d) (h : RxFrame d z) : BootIdle z :=
  ⟨(congrArg (fun a => a.ctrl.readRequest) h.same).trans idle.read,
   (congrArg (fun a => a.ctrl.adminTail) h.same).trans idle.admin,
   (congrArg (fun a => a.ctrl.txTail) h.same).trans idle.tail,
   (congrArg (fun a => a.ctrl.txPending) h.same).trans idle.pending⟩

theorem EventStep.frame (ev : EventStep d z i ws) (h : RxFrame z y)
    (log : Dma.aenqWrites vs = Dma.aenqWrites ws) : EventStep d y i vs := by
  have credit : y.ctrl.credits = z.ctrl.credits := congrArg (fun a => a.ctrl.credits) h.same
  have pending : y.ctrl.pendingEvents = z.ctrl.pendingEvents :=
    congrArg (fun a => a.ctrl.pendingEvents) h.same
  have count : y.ctrl.produced = z.ctrl.produced := congrArg (fun a => a.ctrl.produced) h.same
  have link : y.ctrl.link = z.ctrl.link := congrArg (fun a => a.ctrl.link) h.same
  refine ⟨credit.trans ev.credits,?_⟩
  rw [pending,count,link,log]
  exact ev.result

structure SameLogs (ws vs : List DmaWrite) : Prop where
  event : Dma.aenqWrites vs = Dma.aenqWrites ws
  tx : Dma.txCompletionWrites vs = Dma.txCompletionWrites ws
  other : Dma.otherWrites vs = Dma.otherWrites ws

theorem SameLogs.refl (ws : List DmaWrite) : SameLogs ws ws := ⟨rfl,rfl,rfl⟩

theorem async_logs (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (f : Option ByteArray)
    (i : Ena.Input) (ws : List DmaWrite) :
    SameLogs ws (ws ++ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i).journal) := by
  let log := (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i).journal
  have empty (test : DmaWrite → Bool)
      (miss : ∀ x ∈ log, test x = false) : (ws ++ log).filter test = ws.filter test := by
    have no : log.filter test = [] := List.filter_eq_nil_iff.mpr
      (fun x hx => Bool.eq_false_iff.mp (miss x hx))
    rw [List.filter_append,no,List.append_nil]
  constructor
  all_goals
    apply empty
    rintro ⟨c,a,v⟩ hx
    have orig := RxPost.tag (cfg := cfg) (d := d) (m := m) (frame := f) (i := i) hx
    cases c <;> first | rfl | cases orig

structure Receive (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  dev : RxFrame s.nic t.nic
  log : SameLogs s.journal t.journal
  tx : t.txFrames = s.txFrames

theorem Receive.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Receive s s :=
  ⟨.refl _,.refl _,rfl⟩

theorem Receive.trans (a : Receive s t) (b : Receive t u) : Receive s u :=
  ⟨a.dev.trans b.dev,⟨b.log.event.trans a.log.event,b.log.tx.trans a.log.tx,
    b.log.other.trans a.log.other⟩,b.tx.trans a.tx⟩

private theorem Receive.byte (h : Receive s t) (a : Nat) (v : UInt8) (p id j : Nat) :
    Receive s (putByte t a v (.rxCq p id j)) := by
  dsimp only [putByte]
  split
  · refine h.trans ⟨.refl _,?_,rfl⟩
    constructor <;> simp [Dma.aenqWrites,Dma.txCompletionWrites,Dma.otherWrites,
      Kernel.Proofs.Checked.Ena.Step.journal,List.filter_append]
  · exact h

private theorem Receive.field (h : Receive s t) (a n val p id j : Nat) :
    Receive s (putField t a n val (.rxCq p id j)) := by
  unfold putField
  induction (List.range n) generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (h.byte _ _ _ _ _)

private theorem finish_rx_completion (s : Kernel.Proofs.Checked.Ena.Step cfg m) (c : RxCompletion) (q : IoQueue)
    (hq : s.nic.rx = some q) :
    let v := withCtrl s {s.nic.ctrl with
      pendingRx := s.nic.ctrl.rxBacklog.head?, rxBacklog := s.nic.ctrl.rxBacklog.drop 1}
    Receive s (writeRxCq v q c) := by
  let v := withCtrl s {s.nic.ctrl with
    pendingRx := s.nic.ctrl.rxBacklog.head?, rxBacklog := s.nic.ctrl.rxBacklog.drop 1}
  have initial : Receive s v := ⟨⟨rfl,(RxFrame.refl s.nic).queue⟩,.refl _,rfl⟩
  have advance (a : Kernel.Proofs.Checked.Ena.Step cfg m) (h : Receive s a) :
      Receive s (withQueue a false {q with head := q.head + 1}) := by
    refine ⟨⟨h.dev.same,?_⟩,h.log,h.tx⟩
    intro r hr
    obtain rfl := Option.some.inj (hr.symm.trans hq)
    exact ⟨_,rfl⟩
  dsimp only [writeRxCq]
  apply advance
  repeat' apply Receive.field
  exact initial

theorem finish_receive (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Receive s (finishRx s i) := by
  simp only [finishRx]
  split
  · rename_i c q _ hq
    split
    · exact finish_rx_completion s c q hq
    · exact .refl _
  · exact .refl _

theorem repaired (s : Kernel.Proofs.Checked.Ena.Step cfg m) (offs : List Nat) :
    let t := offs.foldl Service.Shadow.repair s
    t.nic = s.nic ∧ t.txFrames = s.txFrames ∧ Dma.aenqWrites t.journal = Dma.aenqWrites s.journal ∧
      Dma.txCompletionWrites t.journal = Dma.txCompletionWrites s.journal := by
  let same := fun t : Kernel.Proofs.Checked.Ena.Step cfg m =>
    t.nic = s.nic ∧ t.txFrames = s.txFrames ∧ Dma.aenqWrites t.journal = Dma.aenqWrites s.journal ∧
      Dma.txCompletionWrites t.journal = Dma.txCompletionWrites s.journal
  have store {t : Kernel.Proofs.Checked.Ena.Step cfg m} (h : same t) (a : Nat) (v : UInt8) :
      same (putByte t a v .other) := by
    dsimp only [putByte]
    split
    · simpa [same,Dma.aenqWrites,Dma.txCompletionWrites,Kernel.Proofs.Checked.Ena.Step.journal,List.filter_append]
        using h
    · exact h
  have fold {α : Type} {t : Kernel.Proofs.Checked.Ena.Step cfg m} (h : same t) (l : List α)
      (f : Kernel.Proofs.Checked.Ena.Step cfg m → α → Kernel.Proofs.Checked.Ena.Step cfg m)
      (keep : ∀ t, same t → ∀ x, same (f t x)) : same (l.foldl f t) := by
    induction l generalizing t with
    | nil => exact h
    | cons _ _ ih => exact ih (keep t h _)
  apply fold (t := s) ⟨rfl,rfl,rfl,rfl⟩
  intro t h off
  dsimp only [Service.Shadow.repair]
  split
  · exact h
  · exact fold h _ _ (fun _ hh _ => store hh _ _)

theorem boot_io (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (quiet : barEvents cfg m = [])
    (groups : d.ctrl.groups = 0) (idle : BootIdle d) (regs : NicBar.AenqRegs cfg m) :
    let out := applyBar0Writes cfg d m i
    BootIdle out.nic ∧ EventStep d out.nic i out.journal ∧
    ∃ z, (z = d ∨ ∃ up, z = drained d up) ∧ RxFrame z out.nic := by
  let s := beginStep cfg d m
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  let offs := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]
  let r := offs.foldl Service.Shadow.repair rx
  have phase : EventPhase s ctl i := control_event s i dma idle.read idle.admin groups regs
  have event := phase.result rfl
  have front : BootIdle ctl.nic ∧ (ctl.nic = d ∨ ∃ up, ctl.nic = drained d up) := by
    rcases phase with eq | ⟨ev,rest,up,_,_,_,eq,_⟩
    · rw [eq]
      exact ⟨idle,.inl rfl⟩
    · rw [eq]
      exact ⟨⟨idle.read,idle.admin,idle.tail,idle.pending⟩,.inr ⟨up,rfl⟩⟩
  have pending := finish_receive ctl i
  have fixed := repaired rx offs
  have same : r.nic = rx.nic := fixed.1
  have after : RxFrame ctl.nic r.nic := by rw [same]; exact pending.dev
  have clean := front.1.frame after
  have unchanged : serviceTx r i = r := by
    simp only [serviceTx,clean.tail,completeTx,clean.pending]
  dsimp only [applyBar0Writes]
  rw [quiet]
  change BootIdle (serviceTx r i).nic ∧ EventStep d (serviceTx r i).nic i (serviceTx r i).journal ∧
    ∃ z, (z = d ∨ ∃ up, z = drained d up) ∧ RxFrame z (serviceTx r i).nic
  rw [unchanged]
  exact ⟨clean,event.frame after (fixed.2.2.1.trans pending.log.event),ctl.nic,front.2,after⟩

end Kernel.Proofs.Direct.DmaRun
