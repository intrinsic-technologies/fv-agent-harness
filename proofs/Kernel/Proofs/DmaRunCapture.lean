import Kernel.Proofs.DmaRunTaggedWrites

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {off : Nat}

def BarStore (a : Nat) : Prop := 0xa8000000 ≤ a ∧ a < 0xa8002000

theorem BarStore.disjoint (p : Addr) (hp : BarStore p.toNat) : ¬ InputByte p := by
  unfold BarStore at hp
  unfold InputByte
  omega

theorem TaggedWrites.reg (h : TaggedWrites s t .other BarStore) (v : Nat) (bound : off + 4 ≤ barSize) :
    TaggedWrites s (setReg t off v) .other BarStore := by
  have lo : 0xa8000000 ≤ cfg.mmioBase.toNat := cfg.inPciHole.1
  have hi : cfg.mmioBase.toNat + 8192 ≤ 0xa8002000 := cfg.inPciHole.2
  change off + 4 ≤ 8192 at bound
  exact h.field _ (by omega) (fun _ _ => by unfold BarStore; omega)

private theorem clear_regs (h : TaggedWrites s t .other BarStore) (offsets : List Nat)
    (small : ∀ k ∈ offsets, k + 4 ≤ barSize) :
    TaggedWrites s (offsets.foldl (fun a k => setReg a k 0) t) .other BarStore := by
  apply List.foldlRecOn (motive := fun a => TaggedWrites s a .other BarStore) _ _ h
  exact fun _ prev k hk => prev.reg _ (small _ hk)

theorem TaggedWrites.reset_regs (h : TaggedWrites s t .other BarStore) (v : Nat) :
    TaggedWrites s (reset t v) .other BarStore := by
  simp only [reset]
  split
  · refine TaggedWrites.reg ?_ _ (by decide)
    refine clear_regs ?_ _ (by decide)
    exact h
  split
  · refine TaggedWrites.reg ?_ _ (by decide)
    exact h
  · exact h

private theorem publish_rx (h : TaggedWrites s t .other BarStore) (v : Nat) :
    TaggedWrites s (ioNotify t false v) .other BarStore := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible exact h
    | with_reducible apply TaggedWrites.ctrl
    | with_reducible apply TaggedWrites.queue
    | split

private theorem handle_bar (h : TaggedWrites s t .other BarStore)
    (x : MmioWriteEvent) (hit : x.offset ∈ triggers) :
    TaggedWrites s (handle t x) .other BarStore := by
  have small : ∀ k ∈ triggers, k + 4 ≤ barSize := by decide
  have armed := h.reg sentinel.toNat (small _ hit)
  simp only [handle]
  split
  · exact armed.reset_regs _
  repeat' first
    | with_reducible exact armed
    | with_reducible exact armed.ctrl _
    | with_reducible exact publish_rx armed _
    | split

private theorem capture_offset {x : MmioWriteEvent} (h : capture cfg m off = some x) :
    x.offset = off := by
  unfold capture at h
  cases hr : readBytes m (cfg.mmioBase.toNat + off) 4 with
  | none => rw [hr] at h; cases h
  | some b =>
    rw [hr] at h
    simp only [bind,Option.bind_some,guard] at h
    split at h
    · cases h
      rfl
    · cases h

abbrev captureStep (cfg : Ena.Config) (d : Ena.Device) (m : Ram) :=
  (barEvents cfg m).foldl handle (beginStep cfg d m)

theorem capture_tagged (cfg : Ena.Config) (d : Ena.Device) (m : Ram) :
    TaggedWrites (beginStep cfg d m) (captureStep cfg d m) .other BarStore := by
  apply List.foldlRecOn (motive := fun t => TaggedWrites (beginStep cfg d m) t .other BarStore) _ _ (.refl _)
  intro t prev x hx
  obtain ⟨off,trigger,eq⟩ := List.mem_filterMap.mp hx
  exact handle_bar prev x ((capture_offset eq).symm ▸ trigger)

theorem WritesIn.reg (h : WritesIn s t BarStore) (v : Nat) (bound : off + 4 ≤ barSize) :
    WritesIn s (setReg t off v) BarStore :=
  h.trans ((TaggedWrites.refl t).reg v bound).writes

theorem capture_writes (cfg : Ena.Config) (d : Ena.Device) (m : Ram) :
    WritesIn (beginStep cfg d m) (captureStep cfg d m) BarStore :=
  (capture_tagged cfg d m).writes

theorem capture_inputs (cfg : Ena.Config) (d : Ena.Device) (m : Ram) :
    JournalAway InputByte (captureStep cfg d m).journal ∧
    Frame InputByte m (captureStep cfg d m).ram := by
  have clean := (capture_writes cfg d m).away .nil BarStore.disjoint
  exact ⟨clean,clean.step⟩

theorem repair_tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    TaggedWrites s ([Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail].foldl
      (fun t k => if regCurrent t k then t else setReg t k (readReg t k)) s) .other BarStore := by
  have small : ∀ k ∈ [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail],
      k + 4 ≤ barSize := by decide
  apply List.foldlRecOn (motive := fun t => TaggedWrites s t .other BarStore) _ _ (.refl _)
  exact fun _ prev k hk => prev.branch (prev.reg _ (small k hk))

theorem repair_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    WritesIn s ([Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail].foldl
      (fun t k => if regCurrent t k then t else setReg t k (readReg t k)) s) BarStore :=
  (repair_tagged s).writes

end Kernel.Proofs.Direct.DmaRun
