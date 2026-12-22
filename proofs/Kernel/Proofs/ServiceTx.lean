import Kernel.Proofs.ServicePair

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

openEnaInternals

theorem Memory.tx_read (h : Memory cfg m n) (d : Ena.Device) (q : IoQueue) :
    readTx cfg d m q = readTx cfg d n q := by
  unfold readTx
  apply congrArg (Option.bind q.sqBase)
  funext base
  cases hv : ringValid cfg base q.depth 16 with
  | false => rfl
  | true =>
    rw [h.ring hv]
    apply congrArg (Option.bind _)
    funext _
    apply congrArg (Option.bind _)
    funext desc
    dsimp only
    cases hin : cfg.inDma (field desc 8 6) (field desc 0 4 % 65536) with
    | false =>
      simp only [Bool.and_false]
      rfl
    | true => rw [h.dma hin]

theorem Memory.owedTx (h : Memory cfg m n) (d : Ena.Device) :
    d.checkedOwedTx cfg m = d.checkedOwedTx cfg n := by
  simp only [Device.checkedOwedTx,h.tx_read]

namespace Pair

theorem fetched (h : Pair s t) (frame : ByteArray) :
    Pair {s with txFrames := frame :: s.txFrames} {t with txFrames := frame :: t.txFrames} :=
  ⟨h.nic,h.mmio,congrArg (List.cons frame) h.tx,h.rx,h.log,h.support,h.mem⟩

theorem tx_request (h : Pair s t) :
    Both Pair (txOne s) (txOne t) := by
  simp only [txOne,h.nic,h.mem.tx_read]
  apply Both.common
  intro q
  apply Both.common
  rintro ⟨id,frame⟩
  exact .some (((h.ctrl _).fetched frame).setQueue _ _)

theorem tx_cq (h : Pair s t) (ready : Bool) :
    Pair (completeTx s ready) (completeTx t ready) := by
  simp only [completeTx,h.nic]
  split
  · exact h
  · split
    · apply Pair.ctrl
      apply Pair.byte
      repeat' apply Pair.scalar
      exact h
    · exact h

theorem notify (h : Pair s t) (tx : Bool) (tail : Nat) :
    Pair (ioNotify s tx tail) (ioNotify t tx tail) := by
  simp only [ioNotify,h.nic,Id.run,pure]
  split
  · rename_i q _
    split
    · exact h
    · split
      · split
        · exact Pair.consume (fun _ _ hp => hp.tx_request) h _
        · exact h
      · split
        · split
          · exact h
          · split
            · rename_i base _
              cases hv : ringValid cfg base q.depth 16 with
              | false => exact h
              | true =>
                simp only [h.mem.ring hv]
                split
                · exact h
                · split
                  · split
                    · exact h
                    · exact (h.setQueue _ _).ctrl _
                  · exact h
            · exact h
        · exact h
  · exact h

theorem transmit (h : Pair s t) (i : Ena.Input) : Pair (serviceTx s i) (serviceTx t i) := by
  simp only [serviceTx,h.nic]
  apply Pair.tx_cq
  split
  · exact h
  · split
    · exact (h.ctrl _).notify _ _
    · exact h

end Pair

end Kernel.Proofs.Direct.Service
