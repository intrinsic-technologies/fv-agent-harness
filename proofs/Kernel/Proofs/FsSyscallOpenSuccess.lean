import Kernel.Proofs.FsSyscallPipe2Posts
import Kernel.Proofs.FsSyscallOpenTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe Linked ForkTables
open Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Direct.FsRun (RuntimeTables Balanced Ends BootState WorkIndex Metadata WorkDir)
open Kernel.Proofs.Direct.SlotModel.FsRun.Open
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {x y z : View} {i words k : Nat}
  {rs : Direct.ProcessRun.Regs} {p : Fin 16} {d : Fin 32}

theorem stackSlots (x : View) (p : Fin 16) (fd : Fin 32) :
    slotNumber (Mode.stack x) p fd = slotNumber x.ram p fd := by
  unfold slotNumber
  apply field_frame (Mode.frame x)
  · simp only [procsRegion]; omega
  · intro r hr
    simp only [Mode.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
    subst hr
    left
    simp only [procsRegion]
    omega

theorem successFiles (rt : RuntimeTables w x.ram) (hi : i < 256)
    (key : Mode.bits x.ram i ≠ 0x4000 → i ≠ 2) (work : Mode.bits x.ram i ≠ 0x4000 → i ≠ 3)
    (out : Mode.Success rs x words i p d k z) : FdTables z.ram := by
  obtain ⟨y,g,hk,u,r,c⟩ := out
  obtain ⟨e,ent,eff⟩ := g.effect
  have t0 : PreservesTables x.ram e.ram := by
    rw [ent.ram]
    exact FsRecovery.Close.tables_high (Mode.frame x) (by decide)
  have t1 := eff.tables hi (ent.valid hi key work rt.boot.key)
  have t2 := r.tables hi
  have t3 := Publish.tables u.ram p d ⟨k,hk⟩ u.regs[3]
  rw [c.ram]
  exact t3.1 (t2.1 (t1.1 (t0.1 rt.files)))

theorem successBalanced (rt : RuntimeTables w x.ram) (hi : i < 256)
    (free : slotNumber x.ram p d = 0)
    (out : Mode.Success rs x words i p d k z) : Balanced z.ram := by
  obtain ⟨y,g,hk,u,r,c⟩ := out
  obtain ⟨e,ent,eff⟩ := g.effect
  have rte : RuntimeTables w e.ram := by
    rw [ent.ram]
    exact runtime_high rt (Mode.frame x) (by decide)
  have pend := r.pending hi (eff.pending hi (j := ⟨k,hk⟩))
  have fe : slotNumber e.ram p d = 0 := by rw [ent.ram,stackSlots]; exact free
  rw [c.ram]
  exact Publish.balanced rte.balanced pend fe u.regs[3]

theorem endsShared {m n : Ram} (h : Ends m) (f : Frame Pipe2.Shared m n) : Ends n :=
  h.keep (fun j => by rw [Pipe2.open_of_frame f Pipe2.shared_file j]; exact ⟨Iff.rfl,rfl,rfl⟩)
    (fun q => by rw [Pipe2.header_of_frame f Pipe2.shared_pipe q]; exact ⟨rfl,rfl,rfl⟩)

theorem successEnds (rt : RuntimeTables w x.ram) (hi : i < 256)
    (out : Mode.Success rs x words i p d k z) : Ends z.ram := by
  obtain ⟨y,g,hk,u,r,c⟩ := out
  obtain ⟨e,ent,eff⟩ := g.effect
  have rte : RuntimeTables w e.ram := by
    rw [ent.ram]
    exact runtime_high rt (Mode.frame x) (by decide)
  have e1 := eff.ends hi ent.kind rte.ends
  have e2 : Ends u.ram := endsShared e1 (frameOfWrites r.frame fun q hq w hw =>
    .inl (by have := (Route.range hi w hw).1; unfold Pipe2.Shared at hq; omega))
  rw [c.ram]
  exact endsShared e2 (frameOfWrites (Publish.frame u.ram p d ⟨k,hk⟩ _) fun q hq w hw =>
    .inr (by have := Publish.low p d w hw; unfold Pipe2.Shared at hq; omega))

theorem afterApart (hi : i < 256) (hk : k < 128) {q : Addr}
    (far : q.toNat < 0x123fe00) (lowIno : q.toNat < (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 32 ∨
      (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 36 ≤ q.toNat)
    (lowRow : q.toNat < 0x211d60 + 24*k ∨ 0x211d60 + 24*(k+1) ≤ q.toNat) :
    ∀ r ∈ Mode.writes ++ (⟨0x123fec0,8⟩ :: Ofile.changes i (some k)),
      q.toNat + 1 ≤ r.start ∨ r.start + r.size ≤ q.toNat := by
  intro r hr
  have := Kernel.Proofs.KernelObjects.Ramfs.inodeAddr_bounds hi
  have := ofileAddr_nat k hk
  simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem readyApart (hi : i < 256) {q : Addr} (far : q.toNat < 0x123fe00)
    (outIno : q.toNat < (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 8 ∨
      (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 16 ≤ q.toNat ∧
        q.toNat < (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 104 ∨
      (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 8296 ≤ q.toNat)
    (outMap : q.toNat < 0x429300 ∨ 0x629300 ≤ q.toNat) :
    ∀ r ∈ Route.writes i, q.toNat + 1 ≤ r.start ∨ r.start + r.size ≤ q.toNat := by
  have := Kernel.Proofs.KernelObjects.Ramfs.inodeAddr_bounds hi
  intro r hr
  simp only [Route.writes,Truncate.changes,blkBitmapRegion,List.mem_cons,List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem successBoot (rt : RuntimeTables w x.ram) (hi : i < 256)
    (key : Mode.bits x.ram i ≠ 0x4000 → i ≠ 2) (work : Mode.bits x.ram i ≠ 0x4000 → i ≠ 3)
    (out : Mode.Success rs x Kernel.Proofs.Direct.FsRun.poolWords i p d k z) : BootState w z.ram := by
  have files := successFiles rt hi key work out
  obtain ⟨y,g,hk,u,r,c⟩ := out
  obtain ⟨e,ent,eff⟩ := g.effect
  have bounds := Kernel.Proofs.KernelObjects.Ramfs.inodeAddr_bounds hi
  have rowB := ofileAddr_nat k hk
  have secE : Kernel.Proofs.Direct.FsRun.Protected w e.ram := by
    rw [ent.ram]
    exact rt.boot.key.frame_high (Mode.frame x) (by decide)
  have secY := eff.secret hi (ent.valid hi key work rt.boot.key) secE
  have fy : Frame (fun q : Addr => q.toNat < 0x123fe00 ∧
      (q.toNat < (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 32 ∨
        (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 36 ≤ q.toNat) ∧
      (q.toNat < 0x211d60 + 24*k ∨ 0x211d60 + 24*(k+1) ≤ q.toNat)) x.ram y.ram :=
    frameOfWrites (g.frame hi) fun q hq => afterApart hi hk hq.1 hq.2.1 hq.2.2
  have modeAddr : (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i + 16).toNat =
      (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 16 :=
    Kernel.Proofs.KernelObjects.Ramfs.fieldAddr_toNat hi (c := 16) (by decide)
  have bitsY : Mode.bits y.ram i = Mode.bits x.ram i := by
    unfold Mode.bits Kernel.Proofs.KernelObjects.Ramfs.inoMode
    rw [fy.load (n := 32) ⟨by omega,by omega,fun q lo up => ⟨by omega,.inl (by omega),
      .inr (by omega)⟩⟩]
  have secU := r.secret (by rw [bitsY]; exact key) secY
  have fsU := r.inv (g.inv hi rt.boot.fs)
  have fu : Frame (fun q : Addr => q.toNat < 0x222ae0 ∨ (0x4292e0 ≤ q.toNat ∧ q.toNat < 0x429300))
      y.ram u.ram :=
    frameOfWrites r.frame fun q hq => readyApart hi (by omega)
      (by rcases hq with hq | hq <;> omega) (by rcases hq with hq | hq <;> omega)
  have workU : WorkIndex u.ram := by
    refine rt.boot.work.frame ((fy.mono fun q hq => ?_).trans (fu.mono fun q hq => ?_))
    · unfold Window at hq
      exact ⟨by omega,.inr (by omega),.inr (by omega)⟩
    · unfold Window at hq
      exact .inr ⟨by omega,by omega⟩
  have poolU : Kernel.Proofs.KernelObjects.Ramfs.poolBase u.ram = 0x100000000 := by
    have base : Inside (fun q : Addr => q.toNat < 0x211d60) 0x20d000 8 :=
      ⟨by decide,by decide,fun q lo up => by simp only [BitVec.reduceToNat] at lo up; omega⟩
    unfold Kernel.Proofs.KernelObjects.Ramfs.poolBase
    rw [(fu.mono fun q hq => .inl (by omega)).load (n := 64) base,
      (fy.mono fun q hq => ⟨by omega,.inl (by omega),.inl (by omega)⟩).load (n := 64) base]
    exact rt.boot.pool
  have bootU : BootState w u.ram := ⟨fsU,secU,workU,poolU⟩
  rw [c.ram]
  rw [c.ram] at files
  refine bootU.tables (frameOfWrites (Publish.frame u.ram p d ⟨k,hk⟩ _) fun q hq r hr => ?_) files
  simp only [Publish.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst hr
  have := FsRecovery.descriptor_nat p d
  have := p.isLt
  have := d.isLt
  dsimp only
  unfold Metadata Window at hq
  omega

theorem afterBits {y : View} (hi : i < 256) (hk : k < 128) (g : Mode.After x i (some k) y) :
    Mode.bits y.ram i = Mode.bits x.ram i := by
  have bounds := Kernel.Proofs.KernelObjects.Ramfs.inodeAddr_bounds hi
  have rowB := ofileAddr_nat k hk
  have fy : Frame (fun q : Addr => q.toNat < 0x123fe00 ∧
      (q.toNat < (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 32 ∨
        (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 36 ≤ q.toNat) ∧
      (q.toNat < 0x211d60 + 24*k ∨ 0x211d60 + 24*(k+1) ≤ q.toNat)) x.ram y.ram :=
    frameOfWrites (g.frame hi) fun q hq => afterApart hi hk hq.1 hq.2.1 hq.2.2
  have modeAddr : (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i + 16).toNat =
      (Kernel.Proofs.KernelObjects.Ramfs.inodeAddr i).toNat + 16 :=
    Kernel.Proofs.KernelObjects.Ramfs.fieldAddr_toNat hi (c := 16) (by decide)
  unfold Mode.bits Kernel.Proofs.KernelObjects.Ramfs.inoMode
  rw [fy.load (n := 32) ⟨by omega,by omega,fun q lo up => ⟨by omega,.inl (by omega),
    .inr (by omega)⟩⟩]

theorem successDir (rt : RuntimeTables w x.ram) (hi : i < 256)
    (work : Mode.bits x.ram i ≠ 0x4000 → i ≠ 3)
    (out : Mode.Success rs x words i p d k z) : WorkDir z.ram := by
  obtain ⟨y,g,hk,u,r,c⟩ := out
  have ia := Kernel.Proofs.KernelObjects.Ramfs.inodeAddr_toNat hi
  have rowB := ofileAddr_nat k hk
  have fy : Frame (Window 0x228c18 32) x.ram y.ram :=
    frameOfWrites (g.frame hi) fun q hq => by
      unfold Window at hq
      exact afterApart hi hk (by omega) (by omega) (by omega)
  have fu : Frame (Window 0x228c18 32) y.ram u.ram := by
    have e := r.effects
    by_cases need : Route.Need y.ram i y.regs[3] y.regs[13]
    · have i3 : i ≠ 3 := work (by rw [← afterBits hi hk g]; exact need.2.2)
      exact frameOfWrites r.frame fun q hq => by
        unfold Window at hq
        exact readyApart hi (by omega) (by omega) (by omega)
    · rw [ite_eq_right need] at e
      rw [e]
      exact Frame.refl _
  have fz : Frame (Window 0x228c18 32) u.ram z.ram := by
    rw [c.ram]
    refine frameOfWrites (Publish.frame u.ram p d ⟨k,hk⟩ _) fun q hq r hr => ?_
    simp only [Publish.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
    subst hr
    have := FsRecovery.descriptor_nat p d
    have := p.isLt
    have := d.isLt
    dsimp only
    unfold Window at hq
    omega
  exact rt.dir.frame (fy.trans (fu.trans fz))

theorem successTables (rt : RuntimeTables w x.ram) (hi : i < 256)
    (key : Mode.bits x.ram i ≠ 0x4000 → i ≠ 2) (work : Mode.bits x.ram i ≠ 0x4000 → i ≠ 3)
    (free : slotNumber x.ram p d = 0)
    (out : Mode.Success rs x Kernel.Proofs.Direct.FsRun.poolWords i p d k z) :
    RuntimeTables w z.ram :=
  ⟨successBoot rt hi key work out,successDir rt hi work out,successFiles rt hi key work out,
    successBalanced rt hi free out,successEnds rt hi out⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
