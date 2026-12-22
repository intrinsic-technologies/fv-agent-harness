import Kernel.Proofs.ServiceTx
import Kernel.Proofs.ServiceRx
import Kernel.Proofs.ServiceAdmin

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

openEnaInternals

namespace Pair

theorem word (h : Pair s t) {off : Nat} (hi : off + 4 ≤ barSize) :
    readReg s off = readReg t off := by
  simp only [readReg,h.nic,h.mem.reg hi]

theorem current (h : Pair s t) {off : Nat} (hi : off + 4 ≤ barSize) :
    regCurrent s off = regCurrent t off := by
  simp only [regCurrent,h.mem.reg hi,h.word hi]

theorem repair (h : Pair s t) {off : Nat} (hi : off + 4 ≤ barSize) :
    Pair (if regCurrent s off then s else setReg s off (readReg s off))
      (if regCurrent t off then t else setReg t off (readReg t off)) := by
  rw [h.current hi,h.word hi]
  split
  · exact h
  · exact h.reg _ _

theorem reset_device (h : Pair s t) (v : Nat) : Pair (reset s v) (reset t v) := by
  simp only [reset,h.nic]
  split
  · apply Pair.reg
    apply List.foldl_rel (r := Pair)
    · exact h.device _
    · exact fun _ _ _ _ h' => h'.reg _ _
  · split
    · exact (h.device _).reg _ _
    · exact h

theorem read_request (h : Pair s t) (value : Nat) : Pair (readless s value) (readless t value) := by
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
    apply Pair.scalar
    apply Pair.scalar
    exact h.scalar _ _ _ _
  · exact h

theorem trigger (h : Pair s t) (e : MmioWriteEvent) :
    Pair (handle s e) (handle t e) := by
  have r := h.reg e.offset sentinel.toNat
  simp only [handle,r.nic,
    r.mem.reg (off := Reg.aenqCaps) (len := 4) (by decide)]
  repeat' first
    | with_reducible apply branch
    | with_reducible exact r
    | with_reducible exact r.reset_device _
    | with_reducible exact r.ctrl _
    | with_reducible exact r.notify _ _
    | split

theorem control (h : Pair s t) (i : Ena.Input) :
    Pair (serviceControl s i) (serviceControl t i) := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i left doneL sendL offerL runL oldL right doneR sendR offerR runR oldR
  have send {a : Kernel.Proofs.Checked.Ena.Step cfg m} {b : Kernel.Proofs.Checked.Ena.Step cfg n} (p : Pair a b) :
      Pair (sendL () a) (sendR () b) := by
    simp only [sendL,sendR,doneL,doneR,pure,p.nic,
      p.mem.reg (off := Reg.aenqBase) (len := 8) (by decide),
      p.mem.reg (off := Reg.aenqCaps) (len := 4) (by decide)]
    split
    · apply branch
      · exact (((p.bytes _ _ _).bytes _ _ _).scalar _ _ _ _).ctrl _
      · exact p
    · exact p
  have offer {a : Kernel.Proofs.Checked.Ena.Step cfg m} {b : Kernel.Proofs.Checked.Ena.Step cfg n} (p : Pair a b) :
      Pair (offerL () a) (offerR () b) := by
    simp only [offerL,offerR,p.nic]
    split
    · rename_i event _
      apply branch
      · apply branch
        · exact send (p.ctrl {b.nic.ctrl with
            pendingEvents := b.nic.ctrl.pendingEvents ++ [event.data]})
        · exact send p
      · exact send p
    · exact send p
  have run {a : Kernel.Proofs.Checked.Ena.Step cfg m} {b : Kernel.Proofs.Checked.Ena.Step cfg n} (p : Pair a b) :
      Pair (runL () a) (runR () b) := by
    simp only [runL,runR,p.nic]
    split
    · apply branch
      · exact offer ((p.ctrl _).admin _ _)
      · exact offer p
    · exact offer p
  simp only [oldL,oldR,left,right,h.nic]
  split
  · apply branch
    · exact run ((h.ctrl _).read_request _)
    · exact run h
  · exact run h

end Pair

theorem preparation (d : Ena.Device) (i : Ena.Input) (events : List MmioWriteEvent)
    (h : Memory cfg m n) :
    Pair (prepareService cfg d m i events) (prepareService cfg d n i events) := by
  have folded : Pair (events.foldl handle (beginStep cfg d m))
      (events.foldl handle (beginStep cfg d n)) :=
    List.foldl_rel (r := Pair) (Pair.begin_pair d h) (fun _ _ _ _ hs => hs.trigger _)
  have deferred := (folded.control i).pending i
  unfold prepareService
  apply List.foldl_rel (r := Pair) deferred
  intro off ho s t hs
  apply hs.repair
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide

theorem operation (d : Ena.Device) (i : Ena.Input) (h : Memory cfg m n) :
    Pair (applyBar0Writes cfg d m i) (applyBar0Writes cfg d n i) := by
  have staged := (preparation d i (barEvents cfg n) h).transmit i
  unfold applyBar0Writes
  rw [h.events]
  exact ⟨staged.nic,rfl,congrArg List.reverse staged.tx,staged.rx,staged.log,staged.support,staged.mem⟩

end Kernel.Proofs.Direct.Service
