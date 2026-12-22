import Kernel.Proofs.EgressRunCqRing
import Kernel.Proofs.RunServiceRam
import Kernel.Proofs.DmaRunTxCq

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open scoped Service
open Service.Shadow (octets)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device} {p q i : Nat}

def cqWrite (m : Ram) (p : Nat) : Ram :=
  let a := cqEntry p
  let x := put m a 2 (octets 0)
  let y := put x (a+2) 1 (octets 0)
  let r := put y (a+4) 4 (octets 0)
  put r (a+3) 1 (fun _ => (phase p 256).toUInt8)

private theorem different (m : Ram) (lo : p < q) (hi : q < p+256) (small : i < 8) :
    peek (cqWrite m p) (cqPtr q + bump i) = peek m (cqPtr q + bump i) := by
  have bound : cqEntry p + 8 ≤ 0x1603800 := by unfold cqEntry; omega
  have apart : cqEntry p + 8 ≤ cqEntry q ∨ cqEntry q + 8 ≤ cqEntry p := by
    unfold cqEntry
    omega
  have addr : (cqPtr q + bump i).toNat = cqEntry q + i := by
    unfold cqPtr
    rw [bump_add]
    exact addr_nat (by unfold cqEntry; omega)
  dsimp only [cqWrite]
  repeat' rw [peek_put _ _ _ _ _ (by omega),ite_eq_right (by omega)]

private theorem written (m : Ram) (p : Nat) (small : i < 8) :
    peek (cqWrite m p) (cqPtr p + bump i) = some (cqByte (p+256) i) := by
  have bound : cqEntry p + 8 ≤ 0x1603800 := by unfold cqEntry; omega
  have owner : phase p 256 = (p+256) / 256 % 2 := by unfold phase; omega
  dsimp only [cqWrite,cqByte,cqPtr]
  rw [bump_add]
  repeat' rw [peek_put _ _ _ _ _ (by omega)]
  unfold bump
  rw [addr_nat (by omega),owner]
  by_cases phaseByte : i = 3
  · rw [ite_eq_left (by omega),ite_eq_left phaseByte]
  · rw [ite_eq_right (show ¬ (cqEntry p + 3 ≤ cqEntry p + i ∧
        cqEntry p + i < cqEntry p + 3 + 1) by omega),ite_eq_right phaseByte]
    split
    · simp [octets]
    · split
      · simp [octets]
      · rw [ite_eq_left (by omega)]
        simp [octets]

theorem CqRing.advance (h : CqRing d m) (inc : z.ctrl.txCompleted = d.ctrl.txCompleted + 1) :
    CqRing z (cqWrite m d.ctrl.txCompleted) := by
  intro q lo hi i small
  by_cases wrap : q = d.ctrl.txCompleted + 256
  · rw [wrap,cq_wrap]
    exact written m _ small
  · rw [different m (by omega) (by omega) small]
    exact h q (by omega) (by omega) i small

private theorem field_ram (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (a n : Nat) (cause : DmaCause) (lo : 0x1603000 ≤ a) (hi : a+n ≤ 0x1603800) :
    (putField s a n 0 cause).ram = put s.ram a n (octets 0) := by
  apply RunService.store_ram
  intro j hj
  exact (DmaRun.target dma (a := a+j) (by omega)).2

private theorem owner_ram (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (a : Nat) (v : UInt8) (cause : DmaCause) (lo : 0x1603000 ≤ a) (hi : a < 0x1603800) :
    (putByte s a v cause).ram = put s.ram a 1 (fun _ => v) := by
  have ok := (DmaRun.target dma (a := a) (by omega)).2
  dsimp only [putByte]
  rw [dite_eq_left ok,put_succ]
  rfl

private theorem write_ram (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (p : Nat) (cause : DmaCause) :
    let a := ringEntry enaTxCqBase 256 8 p
    let x := putField s a 2 0 cause
    let y := putField x (a+2) 1 0 cause
    let r := putField y (a+4) 4 0 cause
    (putByte r (a+3) (phase p 256).toUInt8 cause).ram = cqWrite s.ram p := by
  have addr : ringEntry enaTxCqBase 256 8 p = cqEntry p := by
    unfold ringEntry cqEntry
    rw [Nat.mul_comm (p%256)]
    rfl
  have lo : 0x1603000 ≤ cqEntry p := Nat.le_add_right _ _
  have hi : cqEntry p + 8 ≤ 0x1603800 := by unfold cqEntry; omega
  dsimp only
  rw [addr,owner_ram dma _ _ _ _ (by omega) (by omega)]
  iterate 3 rw [field_ram dma _ _ _ _ (by omega) (by omega)]
  rfl

theorem CqRing.complete (h : CqRing s.nic s.ram) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (pending : s.nic.ctrl.txPending = [0]) (ready : Bool) (target : DmaRun.TxTarget s.nic) :
    CqRing (completeTx s ready).nic (completeTx s ready).ram := by
  obtain ⟨base,depth⟩ := target (by simp [pending])
  simp only [completeTx,pending,base,depth]
  split
  · dsimp only [withCtrl]
    rw [write_ram dma]
    exact h.advance rfl
  · exact h

end Kernel.Proofs.Direct.EgressRun
