import Kernel.Proofs.RunServicePending
import Kernel.Proofs.RunServiceRxEmpty
import Kernel.Proofs.RunSecurityBus
import Kernel.Proofs.RxPost

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d x : Ena.Device}

namespace Deferred

theorem byte (h : Deferred d s) (a : Nat) (v : UInt8) {c : DmaCause}
    (ok : NonRx c) : Deferred d (putByte s a v c) := by
  dsimp only [putByte]
  split
  · refine ⟨h.progress,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | old
    · exact NonRx.ok ok
    · exact h.log w old
  · exact h

theorem scalar (h : Deferred d s) (a len v : Nat) {c : DmaCause}
    (ok : NonRx c) : Deferred d (putField s a len v c) := by
  unfold putField
  apply List.foldlRecOn (motive := Deferred d) _ _ h
  intro t ht j _
  exact ht.byte _ _ ok

theorem repair (h : Deferred d s) (offs : List Nat) :
    Deferred d (offs.foldl (fun t off => if regCurrent t off then t else setReg t off (readReg t off)) s) := by
  apply List.foldlRecOn (motive := Deferred d) _ _ h
  intro t ht off _
  split
  · exact ht
  · exact ht.scalar _ _ _ (c := .other) trivial

theorem fetch (h : Deferred d s) : Upon (Deferred d) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨id,frame⟩ _
  exact .some ⟨⟨h.progress.posted,h.progress.queue,h.progress.subset⟩,h.log⟩

theorem notify (h : Deferred d s) (tail : Nat) :
    Deferred d (ioNotify s true tail) := by
  simp only [ioNotify,Id.run,pure,↓reduceIte]
  split
  · split
    · exact h
    · split
      · exact Upon.loop (P := Deferred d) (fun _ ht => ht.fetch) h _
      · exact h
  · exact h

theorem complete (h : Deferred d s) (ready : Bool) : Deferred d (Kernel.Proofs.Checked.Ena.completeTx s ready) := by
  simp only [Kernel.Proofs.Checked.Ena.completeTx]
  split
  · exact h
  · split
    · rename_i id ids _ _
      let cause := DmaCause.txCq id s.nic.ctrl.txCompleted s.nic.txFenced
      let base := (s.nic.tx.map (·.cqBase)).getD s.nic.ctrl.txCqBase
      let depth := (s.nic.tx.map (·.depth)).getD s.nic.ctrl.txDepth
      let out := ringEntry base depth 8 s.nic.ctrl.txCompleted
      let a := putField s out 2 id cause
      let b := putField a (out + 2) 1 0 cause
      let c := putField b (out + 4) 4 0 cause
      let u := putByte c (out + 3) (phase s.nic.ctrl.txCompleted depth).toUInt8 cause
      have hu : Deferred d u := by
        apply byte
        · iterate 3 apply scalar
          all_goals first | exact h | exact trivial
        · trivial
      have same : u.nic = s.nic := by simp only [u,c,b,a,byte_nic,field_nic]

      refine ⟨?_,?_⟩
      · change Progress d {u.nic with ctrl := {s.nic.ctrl with txPending := ids, txCompleted := s.nic.ctrl.txCompleted + 1}}
        rw [same]
        exact ⟨h.progress.posted,h.progress.queue,h.progress.subset⟩
      · change ∀ w ∈ u.journalRev, Valid d u.nic.rx w
        exact hu.log
    · exact h

theorem transmit (h : Deferred d s) (i : Ena.Input) : Deferred d (serviceTx s i) := by
  simp only [serviceTx]
  apply complete
  split
  · exact h
  · split
    · apply notify
      exact ⟨⟨h.progress.posted,h.progress.queue,h.progress.subset⟩,h.log⟩
    · exact h

end Deferred

theorem io (dma : cfg.dma = c6iMetalLayout.nicDma) (idle : barEvents cfg m = [])
    (d : Ena.Device) (i : Ena.Input) (ready : DmaRun.RxReady d) :
    Deferred d (applyBar0Writes cfg d m i) := by
  have tick := ((Before.init cfg d m).control i).finish dma i ready
  have done := (tick.repair [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).transmit i
  simp only [applyBar0Writes,prepareService,idle,List.foldl_nil]
  exact ⟨done.progress,done.log⟩

theorem Progress.published (h : Progress d x) {pos id : Nat}
    (p : RxPost.Published x pos id) : RxPost.Published d pos id := by
  have ok := h.posted _ _ p.posted
  refine ⟨?_,ok⟩
  obtain ⟨hid,_,⟨data,mem,len,lo,hi⟩,_⟩ := ok
  exact List.any_eq_true.mpr ⟨_,mem,beq_iff_eq.mpr (descriptor_id hid len lo hi)⟩

theorem Progress.origin (h : Progress d x) {P : Prop} {rx : Option IoQueue}
    {cause : DmaCause} {a : Addr} (src : RxPost.Origin cfg x P rx cause a) :
    RxPost.Origin cfg d P rx cause a := by
  cases src with
  | scratch pub len => exact .scratch (h.published pub) len
  | payload pub len ok => exact .payload (h.published pub) len ok
  | completion pub len adv ok =>
    obtain ⟨q,r,hq,hr,lo,hi,post⟩ := adv
    obtain ⟨start,old,head,posted,_⟩ := h.queue q hq (by omega)
    exact .completion (h.published pub) len
      ⟨start,r,old,hr,Nat.le_trans head lo,hi,posted.symm ▸ post⟩ ok

theorem Progress.targets_of_write (h : Progress d x) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (ready : RxPost.Programmed d) {f : Option ByteArray} {i : Ena.Input} {w : DmaWrite}
    (rx : w ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg x m f i).journal) : RxPost.Targets cfg x := by
  refine ⟨ready.wires.subset h.subset,?_⟩
  intro _ q hq
  have pos : 0 < q.posted := by
    apply Nat.pos_of_ne_zero
    intro zero
    have no : ∀ q', x.rx = some q' → ∀ rank, selectPost cfg x q' rank = none := by
      intro q' hq' rank
      have same := Option.some.inj (hq.symm.trans hq')
      subst q'
      cases hp : selectPost cfg x q rank with
      | none => rfl
      | some p =>
        have lt := ((RxPost.Pool.refl x).lookup hq hp).2.1
        omega
    rw [rx_unavailable_async no] at rx
    change w ∈ ([] : List DmaWrite) at rx
    contradiction
  obtain ⟨start,old,_,_,base,depth⟩ := h.queue q hq pos
  refine ⟨?_,?_⟩
  · rw [Config.dmaBase,dma]; rfl
  · rw [← base,← depth]; exact ready.queue start old

theorem journal (dma : cfg.dma = c6iMetalLayout.nicDma) (idle : barEvents cfg m = [])
    (d : Ena.Device) (i : Ena.Input) (f : Option ByteArray) (ready : DmaRun.RxReady d) :
    let t := applyBar0Writes cfg d m i
    let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg t.nic t.ram f i
    ∀ w ∈ Kernel.Proofs.Checked.Ena.deviceJournal cfg d m f i, Dma.receiveWrite d u.nic w := by
  let t := applyBar0Writes cfg d m i
  have first := io dma idle d i ready
  intro t' u w hw
  rcases List.mem_append.mp hw with control | rx
  · exact first.log w (List.mem_reverse.mp control) u.nic (async cfg t.nic t.ram f i).queue
  · have targets := first.progress.targets_of_write dma ready.toProgrammed rx
    exact (first.progress.origin (RxPost.origin targets rx)).receiveWrite dma w.value

theorem receive (e : PlatformEnv) (a : PlatformState)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (idle : barEvents a.nic.cfg a.cpu.external = []) (ready : DmaRun.RxReady a.nic.dev) :
    ∀ x ∈ Kernel.Proofs.Checked.Platform.scheduledWrites e a, Dma.receiveWrite a.nic.dev
      (RunSecurity.service e a a.cpu.external).nic.dev x :=
  journal dma idle a.nic.dev (e.nicInput a.stepNum) (e.rxFrames a.stepNum) ready

end Kernel.Proofs.Direct.RunService
