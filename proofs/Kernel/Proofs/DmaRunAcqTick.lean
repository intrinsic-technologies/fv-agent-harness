import Kernel.Proofs.DmaRunAcqControl

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {n : Nat}

private structure BeforeAdmin (n : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  bound : s.nic.adminHead ≤ n
  mem : AcqKept m s

namespace BeforeAdmin

private theorem reg (h : BeforeAdmin n s) {off : Nat} (v : Nat)
    (bound : off + 4 ≤ barSize) : BeforeAdmin n (setReg s off v) := by
  have lo : 0xa8000000 ≤ cfg.mmioBase.toNat := cfg.inPciHole.1
  have top := Service.bar_bound cfg
  refine ⟨?_,h.mem.field _ _ (by omega) (by omega)⟩
  rw [(Service.Shadow.write _ bound _).1]
  exact h.bound

private theorem clear (h : BeforeAdmin n s) (xs : List Nat)
    (ok : ∀ off ∈ xs, off + 4 ≤ barSize) :
    BeforeAdmin n (xs.foldl (fun a off => setReg a off 0) s) := by
  apply List.foldlRecOn (motive := BeforeAdmin n) _ _ h
  exact fun _ ht off hx => ht.reg _ (ok off hx)

private theorem reset_event (h : BeforeAdmin n s) (v : Nat) : BeforeAdmin n (reset s v) := by
  simp only [reset]
  split
  · apply reg
    · apply clear
      · exact ⟨Nat.zero_le _,h.mem⟩
      · decide
    · decide
  split
  · apply reg
    · exact ⟨Nat.zero_le _,h.mem⟩
    · decide
  · exact h

private theorem receive (h : BeforeAdmin n s) (v : Nat) :
    BeforeAdmin n (ioNotify s false v) := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible exact h
    | exact ⟨h.bound,h.mem⟩
    | split

private theorem ctrl (h : BeforeAdmin n s) (v : ControllerState) : BeforeAdmin n (withCtrl s v) :=
  ⟨h.bound,h.mem⟩

private theorem event (h : BeforeAdmin n s) (x : MmioWriteEvent)
    (hit : x.offset ∈ triggers) : BeforeAdmin n (handle s x) := by
  have armed := h.reg sentinel.toNat (Service.Shadow.trigger_bound hit).1
  simp only [handle]
  split
  · exact armed.reset_event _
  repeat' first
    | with_reducible exact armed
    | with_reducible exact armed.ctrl _
    | with_reducible exact armed.receive _
    | split

end BeforeAdmin

theorem acq_bar (cfg : Ena.Config) (d : Ena.Device) (m : Ram) :
    let t := (barEvents cfg m).foldl handle (beginStep cfg d m)
    t.nic.adminHead ≤ d.adminHead ∧ Frame AcqArea m t.ram := by
  have h : BeforeAdmin d.adminHead ((barEvents cfg m).foldl handle (beginStep cfg d m)) := by
    have init : BeforeAdmin d.adminHead (beginStep cfg d m) :=
      ⟨Nat.le_refl _,AcqKept.start (beginStep cfg d m)⟩
    apply List.foldlRecOn (motive := BeforeAdmin d.adminHead) _ _ init
    intro a ha x hx
    obtain ⟨k,hk,cap⟩ := List.mem_filterMap.mp hx
    exact ha.event x (by rw [Service.Shadow.captured_at cap]; exact hk)
  exact ⟨h.bound,h.mem⟩

theorem acq_tick (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (d : Ena.Device) (m : Ram) (targets : ServiceTargets cfg d m i) :
    let s := (barEvents cfg m).foldl handle (beginStep cfg d m)
    let io := applyBar0Writes cfg d m i
    let z := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    ∃ a t : Kernel.Proofs.Checked.Ena.Step cfg m,
      a.nic.adminHead ≤ d.adminHead ∧ adminView a.nic = adminView s.nic ∧
      Frame AcqArea m a.ram ∧ Notifying a i t ∧
      adminView z.nic = adminView t.nic ∧ Frame AcqArea t.ram z.ram ∧
      Frame InputByte m a.ram ∧ Frame NicBar.ConfigBytes s.ram a.ram ∧ AcqTarget a := by
  let s := (barEvents cfg m).foldl handle (beginStep cfg d m)
  obtain ⟨le,bar⟩ := acq_bar cfg d m
  obtain ⟨a,t,before,notify,after,inputs,regs,target⟩ :=
    acq_control s i dma targets.prepare.control
  obtain ⟨same,fr⟩ := acq_suffix cfg d m i f dma targets
  have head : a.nic.adminHead = s.nic.adminHead := by
    have eq := congrArg Ena.Device.adminHead before.view
    exact eq
  exact ⟨a,t,Nat.le_trans (Nat.le_of_eq head) le,before.view,bar.trans before.mem,notify,
    same.trans after.view,after.mem.trans fr,((capture_inputs cfg d m).2.trans inputs),regs,target⟩

end Kernel.Proofs.Direct.DmaRun
