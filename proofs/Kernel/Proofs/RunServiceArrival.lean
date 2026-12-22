import Kernel.Proofs.RunServicePart

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
open RunService (Extended Ring History frontier)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {h lo : Nat} {live : List RxCompletion} {m : Ram}
  {d : Ena.Device} {P : History} {cfg : Ena.Config} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

theorem RunService.whole_slice (f : ByteArray) (first len : Nat)
    (flags : (if first == 0 then 0x04000000 else 0) +
      (if first + len == f.size then 0x08000000 else 0) = 0x0c000000) :
    f.extract first (first + len) = f := by
  simp only [beq_iff_eq] at flags
  split at flags
  · rename_i zero
    split at flags
    · rename_i full
      rw [full,zero]
      simp
    · omega
  · split at flags <;> omega

theorem RunService.Extended.part (ext : Extended P h live lo s.nic s.ram)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (f : ByteArray) (first : Nat) (part : RxPart) (delay : Bool)
    (source : part.metadata.status.toNat &&& 0x0c000000 = 0x0c000000 →
      P (frontier s.nic) (f.extract first (first + part.len))) :
    Upon (fun u => Extended P h live lo u.nic u.ram)
      (receivePart s f first part delay) := by
  obtain ⟨le,tail,ring⟩ := ext
  apply (ring.part dma f first part delay source).mono
  rintro u ⟨advance,more,next⟩
  exact ⟨Nat.le_trans (Nat.le_succ_of_le le) advance,tail ++ more,
    by rw [← List.append_assoc]; exact next⟩

theorem RunService.Extended.fragments (ext : Extended P h live lo s.nic s.ram)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (f : ByteArray) (parts : List RxPart) (delay : Bool)
    (source : ∀ p, lo ≤ p → P p f) :
    Upon (fun u => Extended P h live lo u.nic u.ram)
      (receiveParts s f parts delay) := by
  let State := fun y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat => Extended P h live lo y.1.nic y.1.ram
  simp only [receiveParts]
  apply Upon.checked
  intro _
  apply Upon.bind (P := State)
  · apply Upon.each (P := State) (a := (s,0)) ext
    rintro part ⟨u,first⟩ before
    apply Upon.checked
    intro guard
    have onEnds : part.metadata.status.toNat &&& 0x0c000000 = 0x0c000000 →
        P (frontier u.nic) (f.extract first (first + part.len)) := by
      intro ends
      rw [RunService.whole_slice _ _ _ ((beq_iff_eq.mp guard).symm.trans ends)]
      exact source _ before.1
    apply (RunService.Extended.part (s := u) before dma f first part delay onEnds).bind
    intro y hy
    exact .some (.yield hy)
  · rintro ⟨u,j⟩ out
    apply Upon.checked
    intro _
    exact .some out

theorem rx_ring_arrival (inv : Ring P h live s.nic s.ram)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (f : ByteArray) (i : Ena.Input)
    (source : ∀ p, lo ≤ p → P p f) (bound : lo ≤ frontier s.nic) :
    Upon (fun u => Extended P h live lo u.nic u.ram) (receive i s f) := by
  have ext := inv.extended bound
  simp only [receive]
  apply Upon.checked
  intro _
  cases i.rxAction f with
  | ignore => exact .some ext
  | bufferOnly first count =>
    apply Upon.checked
    intro _
    apply Upon.some
    apply (inv.write dma _).extended
    rw [RunService.scratch_nic]
    exact bound
  | deliver =>
    apply (ext.part dma f 0 _ _ (fun _ => by simpa using source _ bound)).bind
    exact fun _ hu => .some hu
  | fragments parts =>
    apply (ext.fragments dma f parts _ source).bind
    exact fun _ hu => .some hu

theorem RunService.Ring.asynchronous (inv : Ring P h live d m)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (frame : Option ByteArray) (i : Ena.Input)
    (source : ∀ f, frame = some f → ∀ p, frontier d ≤ p → P p f) :
    let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i
    Extended P h live (frontier d) u.nic u.ram := by
  let t := i.rxWrites.foldl writeRxBuffer (start cfg d m)
  have scratch : Ring P h live t.nic t.ram :=
    RunService.Ring.writes (s := start cfg d m) inv dma i.rxWrites
  have same : t.nic = d := RunService.scratches_nic _ _
  have bound : frontier d ≤ frontier t.nic := by rw [same]; exact Nat.le_refl _
  have init := scratch.extended bound
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  cases frame with
  | none => exact init
  | some f => exact (rx_ring_arrival scratch dma f i (source f rfl) bound).getD init

end Kernel.Proofs.Direct
