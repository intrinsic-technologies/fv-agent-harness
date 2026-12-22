import Kernel.Proofs.DmaRunPoll
import Kernel.Proofs.DmaRunServiceTargets
import Kernel.Proofs.DmaRunAsyncFrame

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Service.Shadow (Upon)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m r : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

def AcqKept (r : Ram) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop := Frame AcqArea r s.ram

theorem acq_above (s : Kernel.Proofs.Checked.Ena.Step cfg m) (above : ∀ w ∈ s.journal, 0x1603000 ≤ w.addr.toNat) :
    AcqKept m s := by
  apply JournalAway.step (P := AcqArea) (s := s)
  intro w hw hit
  have lo := above w hw
  have hi : w.addr.toNat < 0x1602800 := hit.2
  omega

namespace AcqKept

theorem start (s : Kernel.Proofs.Checked.Ena.Step cfg m) : AcqKept s.ram s := Frame.refl _

theorem byte (h : AcqKept r s) {a : Nat} (v : UInt8) (c : DmaCause)
    (lo : 0x1603000 ≤ a) (hi : a < 2^64) : AcqKept r (putByte s a v c) := by
  dsimp only [putByte]
  split
  · apply Frame.trans h
    apply Frame.write
    intro hp
    have lt : (BitVec.ofNat 64 a).toNat < 0x1602800 := hp.2
    rw [addr_nat hi] at lt
    omega
  · exact h

private theorem put (h : AcqKept r s) {a n : Nat} (f : Nat → UInt8) (c : DmaCause)
    (lo : 0x1603000 ≤ a) (hi : a+n ≤ 2^64) :
    AcqKept r ((List.range n).foldl (fun t j => putByte t (a+j) (f j) c) s) := by
  apply List.foldlRecOn (motive := AcqKept r) _ _ h
  intro t ht j hj
  have := List.mem_range.mp hj
  exact ht.byte _ _ (by omega) (by omega)

theorem field (h : AcqKept r s) {a n : Nat} (v : Nat) (c : DmaCause)
    (lo : 0x1603000 ≤ a) (hi : a+n ≤ 2^64) : AcqKept r (putField s a n v c) :=
  h.put (Service.Shadow.octets v) c lo hi

theorem pending (h : AcqKept r s) (_dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (layout : RxCqTarget s.nic) : AcqKept r (finishRx s i) := by
  refine Frame.trans h ((deferred_writes s i layout).frame ?_)
  intro p inside hit
  have hi : p.toNat < 0x1602800 := hit.2
  omega

theorem transmit (h : AcqKept r s) (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (layout : TxGeometry s.nic) : AcqKept r (serviceTx s i) := by
  refine Frame.trans h ((transmit_writes s i dma layout).frame ?_)
  intro p inside hit
  have hi : p.toNat < 0x1602800 := hit.2
  omega

end AcqKept

private theorem txOne_view (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    Upon (fun t => adminView t.nic = adminView s.nic) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨id,frame⟩ _
  exact .some rfl

private theorem txNotify_view (s : Kernel.Proofs.Checked.Ena.Step cfg m) (tail : Nat) :
    adminView (ioNotify s true tail).nic = adminView s.nic := by
  simp only [ioNotify,Id.run,pure,ite_true]
  split
  · split
    · rfl
    split
    · refine Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => adminView t.nic = adminView s.nic)
        ?_ rfl _
      intro t ht
      rw [← ht]
      exact txOne_view t
    · rfl
  · rfl

private theorem transmit_view (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    adminView (serviceTx s i).nic = adminView s.nic := by
  have pre : adminView (fetch s i).nic = adminView s.nic := by
    dsimp only [fetch]
    split
    · rfl
    split
    · exact txNotify_view (withCtrl s {s.nic.ctrl with txTail := none}) _
    · rfl
  change adminView (completeTx (fetch s i) i.txReady).nic = adminView s.nic
  rcases completion_state (fetch s i) i.txReady with eq | ⟨_,_,_,eq⟩ <;> rw [eq] <;> exact pre

theorem acq_suffix (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (f : Option ByteArray) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : ServiceTargets cfg d m i) :
    let s := (barEvents cfg m).foldl handle (beginStep cfg d m)
    let ctl := serviceControl s i
    let io := applyBar0Writes cfg d m i
    let z := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    adminView z.nic = adminView ctl.nic ∧ Frame AcqArea ctl.ram z.ram := by
  let s := (barEvents cfg m).foldl handle (beginStep cfg d m)
  let ctl := serviceControl s i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have pending := (AcqKept.start ctl).pending dma i targets.prepare.rx
  have fixed : AcqKept ctl.ram pre := by
    refine Frame.trans pending ((repair_writes (finishRx ctl i)).frame ?_)
    intro p bar hit
    have hi : p.toNat < 0x1602800 := hit.2
    unfold BarStore at bar
    omega
  have rx : AcqKept io.ram (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i) := by
    apply acq_above
    intro w hw
    have := async_writes dma targets.asyncRx hw
    omega
  have mem : Frame AcqArea ctl.ram io.ram := fixed.transmit dma i targets.tx
  refine ⟨?_,mem.trans rx⟩
  have eq : pre.nic = (finishRx ctl i).nic :=
    (repaired (finishRx ctl i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have extra := congrArg adminView (async_frame cfg io.nic io.ram f i).same
  have done := congrArg adminView (finish_receive ctl i).dev.same
  have fin : adminView (finishRx ctl i).nic = adminView ctl.nic := done
  have frx : adminView (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic = adminView io.nic := extra
  exact frx.trans ((transmit_view pre i).trans ((congrArg adminView eq).trans fin))

end Kernel.Proofs.Direct.DmaRun
