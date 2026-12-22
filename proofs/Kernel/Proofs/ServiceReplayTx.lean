import Kernel.Proofs.ServiceReplay
import Kernel.Proofs.DmaRunInspect
import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.EgressRunPostedTx

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {cfg : Config} {m : Ram}

private theorem txNotify (s : Step cfg m) {t : Nat} (tail : s.nic.ctrl.txTail = some t)
    (valid : s.nic.checkedOwedTx cfg s.ram ≠ .invalid) :
    let u := withCtrl s {s.nic.ctrl with txTail := none}
    Physical.ioNotify (erase u) true t = erase (ioNotify u true t) := by
  intro u
  cases hq : s.nic.tx with
  | none => simp [Device.checkedOwedTx,tail,hq] at valid
  | some q =>
    have queueAt : u.nic.tx = some q := hq
    simp only [Physical.ioNotify,ioNotify,nic,queue,Id.run,pure,ite_true,queueAt]
    split
    · rfl
    cases hn : advance q.head t q.depth with
    | none => rfl
    | some k =>
      cases k with
      | zero => rfl
      | succ k =>
        have ne : (k+1 != 0) = true := by simp
        simp only [Device.checkedOwedTx,Id.run,pure,tail,hq,hn,ne,ite_true] at valid
        split at valid
        · exact (valid rfl).elim
        rename_i good
        simp only [Bool.or_eq_true,bne_iff_ne,not_or] at good
        have zero : k = 0 := by omega
        subst k
        cases hit : readTx cfg s.nic s.ram q with
        | none => rw [hit] at valid; exact (valid rfl).elim
        | some v =>
          obtain ⟨id,f⟩ := v
          have rd : readTx cfg u.nic u.ram q = some (id,f) := hit
          simp only [consume,Physical.txOne,txOne,nic,ram,queueAt,bind,Option.bind_some,
            rd,DmaRun.readTx_of_checked rd]
          rfl

private theorem txCompletion (s : Step cfg m) (ready : Bool)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (layout : DmaRun.TxTarget s.nic) :
    Kernel.Spec.Ena.completeTx (erase s) ready = erase (completeTx s ready) := by
  cases pending : s.nic.ctrl.txPending with
  | nil => simp only [Kernel.Spec.Ena.completeTx,completeTx,nic,pending]
  | cons id ids =>
    obtain ⟨base,depth⟩ := layout (by rw [pending]; exact List.cons_ne_nil _ _)
    have ok : cfg.inDma enaTxCqBase (256 * 8) = true := by
      unfold Config.inDma Config.dmaEnd Config.dmaBase
      rw [dma]
      decide
    simp only [Kernel.Spec.Ena.completeTx,completeTx,nic,pending,base,depth,
      ring (depth := 256) (stride := 8) ok]
    split
    · let p := s.nic.ctrl.txCompleted
      let a := ringEntry enaTxCqBase 256 8 p
      let c := DmaCause.txCq id p s.nic.txFenced
      have lo : 0x1603000 ≤ a := Nat.le_add_right _ _
      have hi : a + 8 ≤ 0x1603800 := by
        change 0x1603000 + (p % 256) * 8 + 8 ≤ 0x1603800
        omega
      let x := putField s a 2 id c
      let y := putField x (a+2) 1 0 c
      let z := putField y (a+4) 4 0 c
      rw [scalar s a 2 id c (fun j hj => (DmaRun.target dma (by omega)).2),
          scalar x (a+2) 1 0 c (fun j hj => (DmaRun.target dma (by omega)).2),
          scalar y (a+4) 4 0 c (fun j hj => (DmaRun.target dma (by omega)).2),
          byte z (a+3) (phase p 256).toUInt8 c (DmaRun.target dma (by omega)).2]
      rfl
    · rfl

theorem transmit (s : Step cfg m) (i : Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (tx : DmaRun.TxGeometry s.nic ∨ (s.nic.ctrl.txTail = none ∧ s.nic.ctrl.txPending = []))
    (reads : i.txFetchReady → EgressRun.ReadsTx cfg s.nic s.ram) :
    Kernel.Spec.Ena.serviceTx (erase s) i = erase (serviceTx s i) := by
  rcases tx with layout | ⟨tail,pending⟩
  · have done := txCompletion (DmaRun.fetch s i) i.txReady dma (layout.fetch i).target
    refine Eq.trans ?_ done
    unfold Kernel.Spec.Ena.serviceTx
    apply congrArg (fun v => Kernel.Spec.Ena.completeTx v i.txReady)
    cases tail : s.nic.ctrl.txTail with
    | none => simp only [DmaRun.fetch,nic,tail]
    | some t =>
      simp only [DmaRun.fetch,nic,tail]
      split
      · rename_i ready
        rw [ctrl]
        exact txNotify s tail (reads ready).valid
      · rfl
  · simp only [Kernel.Spec.Ena.serviceTx,serviceTx,nic,tail,
      Kernel.Spec.Ena.completeTx,completeTx,pending]

end Kernel.Proofs.Direct.Service.Replay
