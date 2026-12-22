import Kernel.Proofs.IngressIoAdmin
import Kernel.Proofs.IngressIoTx
import Kernel.Proofs.NicBarEventSplit
import Kernel.Proofs.ServiceTailTx
import Kernel.Proofs.RunServiceFields

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Service (Both)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

namespace IoPair

theorem word (h : IoPair s t) {off : Nat} (hi : off + 4 ≤ barSize) :
    readReg s off = readReg t off := by
  simp only [readReg,status,h.resetting,h.mem.reg hi]

theorem current (h : IoPair s t) {off : Nat} (hi : off + 4 ≤ barSize) :
    regCurrent s off = regCurrent t off := by
  simp only [regCurrent,h.mem.reg hi,h.word hi]

theorem repair (h : IoPair s t) {off : Nat} (hi : off + 4 ≤ barSize) :
    IoPair (if regCurrent s off then s else setReg s off (readReg s off))
      (if regCurrent t off then t else setReg t off (readReg t off)) := by
  rw [h.current hi,h.word hi]
  exact branch h (h.reg _ _)

theorem reset_device (h : IoPair s t) (v : Nat) : IoPair (reset s v) (reset t v) := by
  simp only [reset]
  rw [h.restore]
  dsimp only
  split
  · apply reg
    apply List.foldl_rel (r := IoPair)
    · exact h.device _
    · exact fun _ _ _ _ h' => h'.reg _ _
  · split
    · exact (h.device _).reg _ _
    · exact h

theorem read_request (h : IoPair s t) (value : Nat) :
    IoPair (readless s value) (readless t value) := by
  simp only [readless,h.mem.reg (off := Reg.mmioResp) (len := 8) (by decide)]
  split
  · rename_i hv
    have bound : value / 65536 - value / 65536 % 4 + 4 ≤ barSize := by
      simp only [Bool.and_eq_true] at hv
      have readable := hv.2
      simp only [readlessReadable,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
        at readable
      change _ ≤ 8192
      omega
    rw [h.word bound]
    iterate 3 apply scalar
    exact h
  · exact h

theorem trigger (h : IoPair s t) (e : MmioWriteEvent)
    (layout : e.offset = Reg.rxSqDb → RxSqLayout s.nic) :
    IoPair (handle s e) (handle t e) := by
  have r := h.reg e.offset sentinel.toNat
  have armed (hit : (e.offset == Reg.rxSqDb) = true) :
      RxSqLayout (setReg s e.offset sentinel.toNat).nic := by
    rw [setReg,RunService.field_nic]
    exact layout (beq_iff_eq.mp hit)
  simp only [handle,r.mem.reg (off := Reg.aenqCaps) (len := 4) (by decide)]
  rw [r.restore]
  dsimp only
  repeat' first
    | with_reducible exact r
    | with_reducible exact r.reset_device _
    | (with_reducible apply r.ctrlPair; simp only [ctrlView,r.pending,r.backlog])
    | (with_reducible apply r.notify; exact armed (by assumption))
    | split

private theorem offer (h : IoPair s t) (i : Ena.Input) :
    IoPair (NicBar.offerEvent s i) (NicBar.offerEvent t i) := by
  dsimp only [NicBar.offerEvent]
  rw [h.restore]
  dsimp only
  split
  · apply branch
    · apply branch
      · apply h.ctrlPair
        simp only [ctrlView,h.pending,h.backlog]
      · exact h
    · exact h
  · exact h

private theorem send (h : IoPair s t) (i : Ena.Input) :
    IoPair (NicBar.sendEvent s i) (NicBar.sendEvent t i) := by
  simp only [NicBar.sendEvent,h.mem.reg (off := Reg.aenqBase) (len := 8) (by decide),
    h.mem.reg (off := Reg.aenqCaps) (len := 4) (by decide)]
  rw [h.restore]
  dsimp only
  split
  · apply branch
    · apply ctrlPair
      · exact ((h.bytes _ _ _).bytes _ _ _).scalar _ _ _ _
      · simp only [ctrlView,h.pending,h.backlog]
    · exact h
  · exact h

private theorem runAdmin (h : IoPair s t) (i : Ena.Input)
    (layout : s.nic.ctrl.adminTail.isSome → i.adminReady → AqLayout cfg s.ram) :
    IoPair (NicBar.adminPhase s i) (NicBar.adminPhase t i) := by
  simp only [NicBar.adminPhase,← h.adminTail]
  split
  · rename_i tail ht
    split
    · rename_i ready
      exact (h.ctrl (fun z => {z with adminTail := none}) (fun _ => rfl)).admin i tail
        (layout (by rw [ht]; rfl) ready)
    · exact h
  · exact h

private theorem runRead (h : IoPair s t) (i : Ena.Input) :
    IoPair (NicBar.readPhase s i) (NicBar.readPhase t i) := by
  simp only [NicBar.readPhase,h.readRequest]
  split
  · apply branch
    · exact (h.ctrl (fun z => {z with readRequest := none}) (fun _ => rfl)).read_request _
    · exact h
  · exact h

private theorem reg_eq (keep : Frame cfg.bar0Range.contains m n) {off len : Nat}
    (bound : off + len ≤ barSize) : regWord cfg n off len = regWord cfg m off len := by
  have eq : readBytes n (cfg.mmioBase.toNat + off) len =
      readBytes m (cfg.mmioBase.toNat + off) len := by
    apply Service.read_agree
    intro j hj
    rw [Nat.add_assoc]
    exact keep _ (Service.bar_inside cfg (by omega))
  unfold regWord
  rw [eq]

private theorem afterRead (i : Ena.Input)
    (layout : s.nic.ctrl.adminTail.isSome → i.adminReady → AqLayout cfg s.ram) :
    (NicBar.readPhase s i).nic.ctrl.adminTail.isSome → i.adminReady →
      AqLayout cfg (NicBar.readPhase s i).ram := by
  unfold NicBar.readPhase
  split
  · rename_i req _
    split
    · let v := withCtrl s {s.nic.ctrl with readRequest := none}
      intro tail ready
      have nic : (readless v req).nic = v.nic := by
        simp only [readless]
        split
        · simp only [RunService.field_nic]
        · rfl
      rw [nic] at tail
      have regs := layout tail ready
      have keep := ((Service.Shadow.Stage.refl v).read_request req).bar
      unfold AqLayout
      rw [reg_eq keep (off := Reg.aqBase) (len := 8) (by decide),
        reg_eq keep (off := Reg.aqCaps) (len := 4) (by decide)]
      exact regs
    · exact layout
  · exact layout

theorem control (h : IoPair s t) (i : Ena.Input)
    (layout : s.nic.ctrl.adminTail.isSome → i.adminReady → AqLayout cfg s.ram) :
    IoPair (serviceControl s i) (serviceControl t i) := by
  rw [NicBar.control_split,NicBar.control_split]
  exact (((h.runRead i).runAdmin i (afterRead i layout)).offer i).send i

end IoPair

end Kernel.Proofs.Direct.RunIngress
