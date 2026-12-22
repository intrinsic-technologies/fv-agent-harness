import Kernel.Proofs.ProcessFilesOpenEffectFields
import Kernel.Proofs.ProcessFilesPublished
import Kernel.Proofs.ProcessFilesClosePhysical
import Kernel.Proofs.FsSyscallOpenPlanKeep

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.SymbolRegions (blkBitmapRegion)
open SlotModel.FsRun.Open
open SlotModel.FsRun.SysOpen (frameOfWrites ofileNat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m n : Ram} {i j k count : Nat} {x y z : View}
  {p : Fin 16} {d : Fin 32} {rs : Direct.ProcessRun.Regs} {c : PlatformState}

private theorem field {ws : List Prelude.MemoryRegion} {off bits : Nat}
    (hi : i < 256) (bound : off + bits / 8 ≤ 8296) (fr : RamWriteFrame m n ws)
    (sep : ∀ w ∈ ws, (inodeAddr i).toNat + off + bits / 8 ≤ w.start ∨
      w.start + w.size ≤ (inodeAddr i).toNat + off) :
    memLoad m (inodeAddr i + BitVec.ofNat 64 off) bits =
      memLoad n (inodeAddr i + BitVec.ofNat 64 off) bits := by
  have := inodeAddr_bounds hi
  have addr := fieldAddr_toNat hi (c := off) (by omega)
  let area := Window ((inodeAddr i).toNat + off) (bits / 8)
  have frame : Frame area m n := by
    refine frameOfWrites fr ?_
    intro q hq r hr
    have := sep r hr
    unfold area Window at hq
    omega
  exact (frame.load (a := inodeAddr i + BitVec.ofNat 64 off) (n := bits)
    ⟨by omega,by omega,fun _ lo high => by unfold area Window; omega⟩).symm

theorem assigned (hi : i < 256) (hk : k < 128) (h : Mode.After x i (some k) y) :
    Kept x.ram y.ram := by
  intro j hj off bits ok
  have := inodeAddr_bounds hj
  refine field hj (by omega) (h.frame hi) ?_
  intro w hw
  simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; rw [ofileNat hk]; omega
  · dsimp only
    by_cases eq : i = j
    · subst j; omega
    have := inodeAddr_apart hi hj eq
    omega

theorem exhausted (hi : i < 256) (h : Mode.After x i none y) : Kept x.ram y.ram := by
  apply Kept.table
  refine frameOfWrites (h.frame hi) ?_
  intro q hq r hr
  unfold Window at hq
  simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> dsimp only <;> omega

theorem routed (hi : i < 256) (h : Route.Ready x count i y) :
    Rest x.ram y.ram i ∧ Header x.ram y.ram i := by
  constructor
  · intro j hj ne
    have := inodeAddr_bounds hj
    have := inodeAddr_apart hi hj ne
    refine Fields.of_slot hj (frameOfWrites h.frame ?_)
    intro q hq r hr
    unfold Window at hq
    simp only [Route.writes,Truncate.changes,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only [blkBitmapRegion] <;> omega
  · intro off bits ok
    have := inodeAddr_bounds hi
    refine field hi (by omega) h.frame ?_
    intro w hw
    simp only [Route.writes,Truncate.changes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only [blkBitmapRegion] <;> omega

theorem actual (vm : Matches z (view c)) : Kept z.ram c.cpu.external :=
  .table (vm.mem.mono fun _ hp => inodeInput hp)

theorem released (hi : i < 256) (h : Mode.Failed rs x count i z)
    (vm : Matches z (view c)) : Rest x.ram c.cpu.external i ∧
    (inoId c.cpu.external i ≠ 0 → inoSize x.ram i = inoSize c.cpu.external i) := by
  obtain ⟨t,v,af,roll,ret⟩ := h
  have first := exhausted hi af
  have last : Kept v.ram c.cpu.external := by rw [← ret.ram]; exact actual vm
  constructor
  · refine first.rest.trans (Rest.trans ?_ last.rest)
    intro j hj ne
    have := inodeAddr_bounds hj
    have := inodeAddr_apart hi hj ne
    refine Fields.of_slot hj (frameOfWrites (roll.frame hi) ?_)
    intro q hq r hr
    unfold Window at hq
    simp only [Rollback.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only [blkBitmapRegion] <;> omega
  intro live
  have use : inoId v.ram i ≠ 0 := fun e => live ((last i hi).id.symm.trans e)
  have keep := Survive.release roll.effects hi Ofile.stack roll.ram i hi (.inr use)
  have middle : inoSize (Rollback.entry t.ram i) i = inoSize t.ram i := by
    have := inodeAddr_bounds hi
    have := Rollback.links hi
    have stack : (0x123fec8 : Addr).toNat = 0x123fec8 := rfl
    have addr : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
      fieldAddr_toNat hi (c := 8) (by decide)
    unfold inoSize Rollback.entry pushed Rollback.unlinked
    rw [read_past _ _ _ _ _ (by unfold Separate; omega),
      read_past _ _ _ _ _ (by unfold Separate; omega)]
  exact ((first i hi 8 64 (by decide)).trans middle.symm).trans
    ((join keep (last i hi)) 8 64 (by decide))

theorem installed (hi : i < 256) (post : Mode.Success rs x count i p d k z)
    (vm : Matches z (view c)) :
    Rest x.ram c.cpu.external i ∧ Header x.ram c.cpu.external i ∧
    (if Route.Need x.ram i x.regs[3] x.regs[13] then inoSize c.cpu.external i = 0
     else Fields x.ram c.cpu.external i) := by
  obtain ⟨t,af,hk,t2,rdy,cpl⟩ := post
  have first := assigned hi hk af
  have last : Kept t2.ram c.cpu.external := by
    refine Kept.trans ?_ (actual vm)
    rw [cpl.ram]
    apply Kept.table
    refine frameOfWrites (Publish.frame _ _ _ _ _) ?_
    intro q hq r hr
    have := Publish.low p d r hr
    unfold Window at hq
    omega
  obtain ⟨rest,head⟩ := routed hi rdy
  refine ⟨first.rest.trans (rest.trans last.rest),
    (Header.ofFields (first i hi)).trans (head.trans (.ofFields (last i hi))),?_⟩
  have modeEq : inoMode x.ram i = inoMode t.ram i := first i hi 16 32 (by decide)
  have effect := rdy.effects
  unfold Route.Need Mode.bits at effect ⊢
  rw [af.flags,af.created,← modeEq] at effect
  split at effect
  · rename_i need
    rw [ite_eq_left need]
    have len : inoSize t2.ram i = inoSize c.cpu.external i := last i hi 8 64 (by decide)
    exact len.symm.trans effect.size
  · rename_i skip
    rw [ite_eq_right skip]
    rw [effect] at last
    exact join (first i hi) (last i hi)

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
